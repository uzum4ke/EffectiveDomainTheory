import EffectiveDomainTheory.SubstitutionMonad

/-!
# Structural recursion on finite descriptions (Proposition 40.4)

Proof of Proposition 40.4 (i): "Relabelling and substitution copy literals and recurse on children,
supplying their trackers." This module supplies the structural recursion of the finite trees of
Construction 40.3 into an arbitrary model of the signature, and its trackers.

* `Syn.foldM M φ`: **tree recursion** into a model `M`. A variable `x ∈ V_s` returns `φ_s(x)`, a
  literal its value in `M`, and a constructor applies its operation to the values of its children.
  Substitution is the recursion into the trees themselves (`Syn.bind_eq_foldM`). Recursion after a
  substitution recurses into the substituted trees (`Syn.foldM_bind`), and a map of models commutes
  with recursion (`Syn.foldM_hom`).
* **Tagged sums** of named carriers are named by their tag and the name of the summand, with
  tracked injections and case distinction (`tracked_inl`, `tracked_inr`, `Tracked.sumElim`).
* `uniformlyTracked_foldM`: tree recursion has **one tracker for all sorts**, when the model has
  trackers uniform in the rules and indices and the variable clause has one tracker for all sorts.
* `Relative.tracked_foldM`: for a family of rules and indices with selectable codes, tree recursion
  is **tracked at every sort** from trackers of the operations at each rule, of the literals at each
  index, and of the variable clause at each sort. A variable leaf is kept unprocessed until the
  constructor above it, which knows the sorts of its children (`deferModel`). The trees carry their
  labels, and their names need not record sorts.
* `Relative.tracked_synBind`, `Relative.tracked_synMap`: substitution and relabelling are tracked at
  every sort from trackers at each sort.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v w w' w'' w₂ w₃ w₄ w₅

namespace EffectiveDomainTheory

open EffectiveTopos.Computability

/-! ## Tree recursion into a model -/

section Fold

variable {I : Type} {R : Type w₃} {G : TreeSignature I R} {P : I → Type w₂}
variable {V : G.Srt → Type w} {W : G.Srt → Type w'}

mutual

/-- **Tree recursion** into a model `M` with the variable clause `φ`: a variable returns `φ(x)`, a
literal its value in `M`, and a constructor applies its operation to the values of its children. -/
def Syn.foldM (M : TreeModel.{w₂, w₃, w₄} G P) (φ : ∀ s, V s → M.V s) :
    {s : G.Srt} → Syn G P V s → M.V s
  | _, .var x => φ _ x
  | _, .lit i x => M.lit i x
  | _, .node r ts => M.op r (Syns.foldM M φ ts)

/-- Tree recursion on a tuple of trees. -/
def Syns.foldM (M : TreeModel.{w₂, w₃, w₄} G P) (φ : ∀ s, V s → M.V s) :
    {ss : List G.Srt} → Syns G P V ss → Env M.V ss
  | _, .nil => PUnit.unit
  | _, .cons t ts => (Syns.foldM M φ ts, Syn.foldM M φ t)

end

section

variable (M : TreeModel.{w₂, w₃, w₄} G P) (φ : ∀ s, V s → M.V s)

@[simp] theorem Syn.foldM_var {s : G.Srt} (x : V s) : Syn.foldM M φ (.var x) = φ s x := rfl

@[simp] theorem Syn.foldM_lit (i : I) (x : P i) :
    Syn.foldM M φ (.lit i x : Syn G P V _) = M.lit i x := rfl

@[simp] theorem Syn.foldM_node (r : R) (ts : Syns G P V (G.dom r)) :
    Syn.foldM M φ (.node r ts) = M.op r (Syns.foldM M φ ts) := rfl

end

/-- The tuple of trees of an environment of trees. -/
def Syns.ofEnv : {ss : List G.Srt} → Env (Syn G P W) ss → Syns G P W ss
  | [], _ => .nil
  | _ :: _, e => .cons e.2 (Syns.ofEnv e.1)

/-- Recursion on the tuple of an environment recurses entrywise. -/
theorem Syns.foldM_ofEnv (M : TreeModel.{w₂, w₃, w₄} G P) (φ : ∀ s, W s → M.V s) :
    {ss : List G.Srt} → (e : Env (Syn G P W) ss) →
      Syns.foldM M φ (Syns.ofEnv e) = Env.map (fun _ t => Syn.foldM M φ t) ss e
  | [], _ => rfl
  | _ :: ss, e => by
    change (Syns.foldM M φ (Syns.ofEnv e.1), Syn.foldM M φ e.2) =
      (Env.map (fun _ t => Syn.foldM M φ t) ss e.1, Syn.foldM M φ e.2)
    rw [Syns.foldM_ofEnv M φ e.1]

variable (G P W) in
/-- The trees as a model of the signature: their own constructors. -/
def synModel : TreeModel.{w₂, w₃, max w' w₂ w₃} G P where
  V := Syn G P W
  op r e := .node r (Syns.ofEnv e)
  lit i x := .lit i x

mutual

/-- **Substitution is tree recursion into the trees.** -/
theorem Syn.bind_eq_foldM (σ : ∀ s, V s → Syn G P W s) : {s : G.Srt} → (t : Syn G P V s) →
    Syn.bind σ t = Syn.foldM (synModel G P W) σ t
  | _, .var _ => rfl
  | _, .lit _ _ => rfl
  | _, .node r ts => by
    change Syn.node r (Syns.bind σ ts) =
      Syn.node r (Syns.ofEnv (Syns.foldM (synModel G P W) σ ts))
    rw [Syns.bind_eq_foldM σ ts]

/-- Substitution in a tuple is tree recursion into the trees. -/
theorem Syns.bind_eq_foldM (σ : ∀ s, V s → Syn G P W s) : {ss : List G.Srt} →
    (ts : Syns G P V ss) → Syns.bind σ ts = Syns.ofEnv (Syns.foldM (synModel G P W) σ ts)
  | _, .nil => rfl
  | _, .cons t ts => by
    change Syns.cons (Syn.bind σ t) (Syns.bind σ ts) =
      Syns.cons (Syn.foldM (synModel G P W) σ t) (Syns.ofEnv (Syns.foldM (synModel G P W) σ ts))
    rw [Syn.bind_eq_foldM σ t, Syns.bind_eq_foldM σ ts]

end

section

variable {U : G.Srt → Type w''} (M : TreeModel.{w₂, w₃, w₄} G P)

mutual

/-- Recursion after a substitution recurses into the substituted trees. -/
theorem Syn.foldM_bind (φ : ∀ s, W s → M.V s) (σ : ∀ s, V s → Syn G P W s) :
    {s : G.Srt} → (t : Syn G P V s) →
      Syn.foldM M φ (Syn.bind σ t) = Syn.foldM M (fun s x => Syn.foldM M φ (σ s x)) t
  | _, .var _ => rfl
  | _, .lit _ _ => rfl
  | _, .node r ts => by
    change M.op r (Syns.foldM M φ (Syns.bind σ ts)) = M.op r (Syns.foldM M _ ts)
    rw [Syns.foldM_bind φ σ ts]

/-- Recursion after a substitution in a tuple. -/
theorem Syns.foldM_bind (φ : ∀ s, W s → M.V s) (σ : ∀ s, V s → Syn G P W s) :
    {ss : List G.Srt} → (ts : Syns G P V ss) →
      Syns.foldM M φ (Syns.bind σ ts) = Syns.foldM M (fun s x => Syn.foldM M φ (σ s x)) ts
  | _, .nil => rfl
  | _, .cons t ts => by
    change (Syns.foldM M φ (Syns.bind σ ts), Syn.foldM M φ (Syn.bind σ t)) =
      (Syns.foldM M _ ts, Syn.foldM M _ t)
    rw [Syns.foldM_bind φ σ ts, Syn.foldM_bind φ σ t]

end

/-- Recursion after a relabelling. -/
theorem Syn.foldM_map (φ : ∀ s, W s → M.V s) (u : ∀ s, V s → W s) {s : G.Srt}
    (t : Syn G P V s) : Syn.foldM M φ (Syn.map u t) = Syn.foldM M (fun s x => φ s (u s x)) t :=
  Syn.foldM_bind M φ _ t

variable {M} (M' : TreeModel.{w₂, w₃, w₅} G P) (h : ∀ s, M.V s → M'.V s)

mutual

/-- **A map of models commutes with tree recursion.** -/
theorem Syn.foldM_hom (hop : ∀ r e, h _ (M.op r e) = M'.op r (Env.map h _ e))
    (hlit : ∀ i x, h _ (M.lit i x) = M'.lit i x) (φ : ∀ s, V s → M.V s) :
    {s : G.Srt} → (t : Syn G P V s) →
      h s (Syn.foldM M φ t) = Syn.foldM M' (fun s x => h s (φ s x)) t
  | _, .var _ => rfl
  | _, .lit i x => hlit i x
  | _, .node r ts => by
    change h _ (M.op r (Syns.foldM M φ ts)) = M'.op r (Syns.foldM M' _ ts)
    rw [hop, Syns.foldM_hom hop hlit φ ts]

/-- A map of models commutes with tree recursion on tuples. -/
theorem Syns.foldM_hom (hop : ∀ r e, h _ (M.op r e) = M'.op r (Env.map h _ e))
    (hlit : ∀ i x, h _ (M.lit i x) = M'.lit i x) (φ : ∀ s, V s → M.V s) :
    {ss : List G.Srt} → (ts : Syns G P V ss) →
      Env.map h ss (Syns.foldM M φ ts) = Syns.foldM M' (fun s x => h s (φ s x)) ts
  | _, .nil => rfl
  | _, .cons t ts => by
    change (Env.map h _ (Syns.foldM M φ ts), h _ (Syn.foldM M φ t)) =
      (Syns.foldM M' _ ts, Syn.foldM M' _ t)
    rw [Syns.foldM_hom hop hlit φ ts, Syn.foldM_hom hop hlit φ t]

end

end

/-! ### Deferred variable leaves -/

/-- The model in which a variable leaf is kept until the constructor above it: a value is either
already computed, or a variable leaf still to be given its clause. -/
def deferModel (M : TreeModel.{w₂, w₃, w₄} G P) (φ : ∀ s, V s → M.V s) :
    TreeModel.{w₂, w₃, max w₄ w} G P where
  V s := M.V s ⊕ V s
  op r e := .inl (M.op r (Env.map (fun s => Sum.elim id (φ s)) _ e))
  lit i x := .inl (M.lit i x)

section

variable (M : TreeModel.{w₂, w₃, w₄} G P) (φ : ∀ s, V s → M.V s)

mutual

/-- The deferred recursion gives the recursion, once a remaining variable leaf at the root is given
its clause. -/
theorem foldM_defer : {s : G.Srt} → (t : Syn G P V s) →
    Sum.elim id (φ s) (Syn.foldM (deferModel M φ) (fun _ x => .inr x) t) = Syn.foldM M φ t
  | _, .var _ => rfl
  | _, .lit _ _ => rfl
  | _, .node r ts => by
    change M.op r (Env.map (fun s => Sum.elim id (φ s)) _
      (Syns.foldM (deferModel M φ) (fun _ x => .inr x) ts)) = M.op r (Syns.foldM M φ ts)
    rw [foldsM_defer ts]

/-- The deferred recursion on tuples. -/
theorem foldsM_defer : {ss : List G.Srt} → (ts : Syns G P V ss) →
    Env.map (fun s => Sum.elim id (φ s)) ss
      (Syns.foldM (deferModel M φ) (fun _ x => .inr x) ts) = Syns.foldM M φ ts
  | _, .nil => rfl
  | _, .cons t ts => by
    change (Env.map (fun s => Sum.elim id (φ s)) _
        (Syns.foldM (deferModel M φ) (fun _ x => .inr x) ts),
      Sum.elim id (φ _) (Syn.foldM (deferModel M φ) (fun _ x => .inr x) t)) =
        (Syns.foldM M φ ts, Syn.foldM M φ t)
    rw [foldsM_defer ts, foldM_defer t]

end

end

end Fold

/-! ## Tagged sums of named carriers -/

namespace Programs

variable {A : Type u} {p : RelativePCA A}
variable {X : Type w} {Y : Type w'} {Z : Type w''} [Named p X] [Named p Y] [Named p Z]

/-- A tagged sum is named by the numeral of its summand and the name of its element. -/
instance : Named p (X ⊕ Y) :=
  ⟨fun z => match z with
    | .inl x => p.pair (numeral p 0) (name p x)
    | .inr y => p.pair (numeral p 1) (name p y)⟩

theorem name_inl (x : X) : name p (Sum.inl x : X ⊕ Y) = p.pair (numeral p 0) (name p x) := rfl

theorem name_inr (y : Y) : name p (Sum.inr y : X ⊕ Y) = p.pair (numeral p 1) (name p y) := rfl

theorem tracked_inl : Tracked p (Sum.inl : X → X ⊕ Y) :=
  (Realized.pair (Realized.const (numeral_mem p 0)) Realized.name).congr fun x => by
    rw [Part.bind_some, Part.map_some]; rfl

theorem tracked_inr : Tracked p (Sum.inr : Y → X ⊕ Y) :=
  (Realized.pair (Realized.const (numeral_mem p 1)) Realized.name).congr fun y => by
    rw [Part.bind_some, Part.map_some]; rfl

/-- The tag of a summand. -/
def sumTag : X ⊕ Y → ℕ
  | .inl _ => 0
  | .inr _ => 1

/-- The name of the element of a summand. -/
def sumPayload : X ⊕ Y → Raw p
  | .inl x => name p x
  | .inr y => name p y

omit [Named p Z] in
theorem tracked_sumTag : Tracked p (sumTag : X ⊕ Y → ℕ) :=
  Tracked.of_code (t := p.first) (by permitted) fun z => by
    cases z <;> exact p.first_pair _ _

omit [Named p Z] in
theorem tracked_sumPayload : Tracked p (sumPayload : X ⊕ Y → Raw p) :=
  Tracked.of_code (t := p.second) (by permitted) fun z => by
    cases z <;> exact p.second_pair _ _

/-- **Case distinction on a tagged sum is tracked.** -/
theorem Tracked.sumElim {f : X → Z} {g : Y → Z} (hf : Tracked p f) (hg : Tracked p g) :
    Tracked p (Sum.elim f g) := by
  obtain ⟨tf, htf, ef⟩ := hf
  obtain ⟨tg, htg, eg⟩ := hg
  have h₁ : Realized p fun z : X ⊕ Y => p.app tf (name p (sumPayload z)) :=
    Realized.call (f := fun _ => (tf : Raw p)) (Realized.const htf) tracked_sumPayload
  have h₂ : Realized p fun z : X ⊕ Y => p.app tg (name p (sumPayload z)) :=
    Realized.call (f := fun _ => (tg : Raw p)) (Realized.const htg) tracked_sumPayload
  refine (Realized.ite (tracked_isZero.comp tracked_sumTag) h₁ h₂).congr fun z => ?_
  cases z with
  | inl x => exact ef x
  | inr y => exact eg y

end Programs

/-! ## Trackers of tree recursion -/

section Trackers

variable {A : Type u} {p : RelativePCA A}

open Programs

variable {I : Type} {R : Type w₃} {G : TreeSignature I R} {P : I → Type w₂}
variable {V : G.Srt → Type w} {W : G.Srt → Type w'}
variable [Named p I] [∀ i, Named p (P i)] [Named p R] [∀ s, Named p (V s)]
variable [∀ s, Named p (W s)]

omit [∀ s, Named p (V s)] in
/-- The tuple of an environment of trees has the name of the environment. -/
theorem name_ofEnv : {ss : List G.Srt} → (e : Env (Syn G P W) ss) →
    name p (Syns.ofEnv e) = name p e
  | [], _ => rfl
  | _ :: _, e => by
    change p.pair p.falsehood (p.pair (name p e.2) (name p (Syns.ofEnv e.1))) = _
    rw [name_ofEnv e.1]
    rfl

omit [∀ s, Named p (V s)] in
theorem tracked_ofEnv {ss : List G.Srt} :
    Tracked p (Syns.ofEnv : Env (Syn G P W) ss → Syns G P W ss) :=
  Tracked.of_code (t := p.identity) (by permitted) fun e => by
    rw [p.app_identity, name_ofEnv]

omit [∀ s, Named p (W s)] in
/-- Variable insertion is tracked at each sort. -/
theorem tracked_synVar (s : G.Srt) : Tracked p (fun x : V s => (Syn.var x : Syn G P V s)) := by
  obtain ⟨t, ht, e⟩ := (uniformlyTracked_var (G := G) (P := P) (V := V) (p := p)).exists
  exact ⟨t, ht, fun x => e s x⟩

variable {M : TreeModel.{w₂, w₃, w₄} G P} [∀ s, Named p (M.V s)]

/-- The supplied index of a literal leaf of the encoding. -/
private def litIndex : (Σ j, SynLit G P V j) → Raw p
  | ⟨none, _⟩ => p.k
  | ⟨some i, _⟩ => name p i

omit [Named p R] [∀ s, Named p (W s)] [∀ s, Named p (M.V s)] in
private theorem tracked_litIndex : Tracked p (litIndex (G := G) (P := P) (V := V) (p := p)) :=
  Tracked.of_code (t := p.compose p.second p.first) (by permitted) fun ⟨j, x⟩ => by
    rw [name_sigma, p.app_compose, p.first_pair, Part.bind_some]
    cases j with
    | none => exact p.second_pair _ _
    | some i => exact p.second_pair _ _

omit [∀ s, Named p (W s)] in
/-- **Tree recursion has one tracker for all sorts**, when the operations and literals of the model
have trackers uniform in the rules and indices and the variable clause has one tracker for all
sorts. -/
theorem uniformlyTracked_foldM (h : TrackedModel p M) {φ : ∀ s, V s → M.V s}
    (hφ : UniformlyTracked p φ) :
    UniformlyTracked p (fun s (t : Syn G P V s) => Syn.foldM M φ t) := by
  obtain ⟨⟨tₒ, mo, eo⟩, ⟨tl, ml, el⟩⟩ := h
  obtain ⟨u, hu, eu⟩ := hφ.exists
  have h₁ : Realized p fun z : Unit × (Σ j, SynLit G P V j) => p.app u (name p z.2.2) :=
    Realized.call (f := fun _ => (u : Raw p)) (Realized.const hu)
      (tracked_synPayload.comp Tracked.snd)
  have h₂ : Realized p fun z : Unit × (Σ j, SynLit G P V j) =>
      p.app tl (name p (litIndex z.2, (name p z.2.2 : Raw p))) :=
    Realized.call (f := fun _ => (tl : Raw p)) (Realized.const ml)
      ((tracked_litIndex.comp Tracked.snd).pair (tracked_synPayload.comp Tracked.snd))
  obtain ⟨tℓ, mℓ, eℓ⟩ := Realized.ite (tracked_synOptTag.comp Tracked.snd) h₁ h₂
  obtain ⟨r, hr, e₀, e₁, e₂⟩ := exists_treeCode (p := p) (P := SynLit G P V) (K := R)
    (S := Unit) (b := fun _ => []) (d := fun z => z.1) Tracked.fst tracked_nilArity
    (tv := p.k) (tl := tℓ) (tn := p.compose tₒ p.second) p.k_mem mℓ (by permitted)
  have key : ∀ {s : G.Srt} (t : Syn G P V s), p.app r (name p ((), t.toRaw)) =
      Part.some (name p (Syn.foldM M φ t)) := by
    intro s t
    refine Syn.rec (motive_1 := fun s t => p.app r (name p ((), t.toRaw)) =
        Part.some (name p (Syn.foldM M φ t)))
      (motive_2 := fun ss ts => ∀ ns, ∃ ys : List A,
        Calls p (fun z : Unit × ℕ => z.1) r () ns ts.toRaw ys ∧
          listName p ys = name p (Syns.foldM M φ ts)) ?_ ?_ ?_ ?_ ?_ t
    · intro s x
      exact (e₁ () none ⟨⟨s, x⟩⟩).trans ((eℓ ((), ⟨none, ⟨⟨s, x⟩⟩⟩)).trans (eu s x))
    · intro i x
      exact (e₁ () (some i) ⟨x⟩).trans ((eℓ ((), ⟨some i, ⟨x⟩⟩)).trans (el i x))
    · intro c ts ih
      obtain ⟨ys, hc, hn⟩ := ih []
      refine (e₂ () c ts.toRaw ys hc).trans ?_
      rw [p.app_compose, p.second_pair, Part.bind_some, hn]
      exact eo c _
    · intro ns
      exact ⟨[], .nil ns, rfl⟩
    · intro s ss t ts ht hts ns
      obtain ⟨ys, hc, hn⟩ := hts ns.tail
      refine ⟨name p (Syn.foldM M φ t) :: ys, .cons ht hc, ?_⟩
      change _ = name p (X := Env M.V (s :: ss)) (Syns.foldM M φ ts, Syn.foldM M φ t)
      rw [name_env_cons, ← hn]
      rfl
  refine Tracked.of_code (t := p.compose r (p.fanout (p.kApply p.k) p.identity)) (by permitted)
    fun z => ?_
  rw [p.app_compose, p.app_fanout, p.app_kApply, p.app_identity]
  simp only [Part.bind_some, Part.map_some]
  exact key z.val

end Trackers

/-! ## Tracked at every sort, for selectable rules and indices -/

namespace Relative

variable {A : Type u} {p : RelativePCA A}

open Programs

variable {I : Type} {R : Type (max u v)} {G : TreeSignature I R} {P : I → Type (max u v)}
variable [Named p I] [∀ i, Named p (P i)] [Named p R]
variable {V : G.Srt → Type (max u v)} {W : G.Srt → Type (max u v)}
variable [∀ s, Named p (V s)] [∀ s, Named p (W s)]

instance {M : TreeModel.{max u v, max u v, max u v} G P} [∀ s, Named p (M.V s)]
    {φ : ∀ s, V s → M.V s} (s : G.Srt) : Named p ((deferModel M φ).V s) :=
  inferInstanceAs (Named p (M.V s ⊕ V s))

variable [Selectable p R] [Selectable p I]

omit [∀ s, Named p (W s)] in
/-- **Tree recursion is tracked at every sort** from trackers of the operations at each rule, of
the literals at each index, and of the variable clause at each sort. A variable leaf is kept until
the constructor above it, which knows the sorts of its children; the codes at the rules and
indices are selected uniformly. -/
theorem tracked_foldM (M : TreeModel.{max u v, max u v, max u v} G P) [∀ s, Named p (M.V s)]
    (ho : ∀ r, Tracked p (M.op r)) (hl : ∀ i, Tracked p (M.lit i)) {φ : ∀ s, V s → M.V s}
    (hφ : ∀ s, Tracked p (φ s)) (s : G.Srt) :
    Tracked p (fun t : Syn G P V s => Syn.foldM M φ t) := by
  have hE : ∀ s, Tracked p (Sum.elim id (φ s) : M.V s ⊕ V s → M.V s) :=
    fun s => Tracked.sumElim Tracked.id (hφ s)
  have hD : TrackedModel p (deferModel M φ) := trackedModel_of_selectable (deferModel M φ)
    (fun r => tracked_inl.comp ((ho r).comp (tracked_envMap hE _)))
    (fun i => tracked_inl.comp (hl i))
  have hv : UniformlyTracked p (fun s (x : V s) => (Sum.inr x : (deferModel M φ).V s)) :=
    (Realized.pair (Realized.const (numeral_mem p 1)) Realized.name).congr fun z => by
      rw [Part.bind_some, Part.map_some]; rfl
  obtain ⟨t, ht, e⟩ := (uniformlyTracked_foldM hD hv).exists
  exact ((hE s).comp (f := fun t : Syn G P V s =>
    Syn.foldM (deferModel M φ) (fun _ x => .inr x) t) ⟨t, ht, fun x => e s x⟩).congr
      (foldM_defer M φ)

omit [∀ s, Named p (W s)] [Selectable p I] in
/-- The constructor of a rule is tracked. -/
theorem tracked_synNodeAt (r : R) :
    Tracked p (fun ts : Syns G P V (G.dom r) => (Syn.node r ts : Syn G P V (G.cod r))) :=
  (Realized.pair (Realized.const (c := nodeTag p r)
    (RelativePCA.pair_mem (numeral_mem p 2) (Selectable.mem r))) Realized.name).congr fun ts => by
      rw [Part.bind_some, Part.map_some, name_synNode]

omit [∀ s, Named p (W s)] [Selectable p R] in
/-- The literal constructor of an index is tracked. -/
theorem tracked_synLitAt (i : I) :
    Tracked p (fun x : P i => (Syn.lit i x : Syn G P V (G.litSort i))) :=
  (Realized.pair (Realized.const (c := litTag p (some i))
    (RelativePCA.pair_mem (numeral_mem p 1) (RelativePCA.pair_mem (numeral_mem p 1)
      (Selectable.mem i)))) Realized.name).congr fun x => by
        rw [Part.bind_some, Part.map_some]; rfl

instance (s : G.Srt) : Named p ((synModel G P W).V s) :=
  inferInstanceAs (Named p (Syn G P W s))

omit [∀ s, Named p (V s)] [Selectable p I] in
/-- The constructors of the trees are tracked at each rule. -/
theorem tracked_synModel_op (r : R) : Tracked p ((synModel G P W).op r) :=
  (tracked_synNodeAt r).comp tracked_ofEnv

/-- **Substitution is tracked at every sort**, from trackers at each sort. -/
theorem tracked_synBind {σ : ∀ s, V s → Syn G P W s} (hσ : ∀ s, Tracked p (σ s)) (s : G.Srt) :
    Tracked p (fun t : Syn G P V s => Syn.bind σ t) :=
  (tracked_foldM (synModel G P W) tracked_synModel_op (fun i => tracked_synLitAt i) hσ s).congr
    fun t => (Syn.bind_eq_foldM σ t).symm

/-- **Relabelling is tracked at every sort**, from trackers at each sort. -/
theorem tracked_synMap {u : ∀ s, V s → W s} (hu : ∀ s, Tracked p (u s)) (s : G.Srt) :
    Tracked p (fun t : Syn G P V s => Syn.map u t) :=
  tracked_synBind (fun s => (tracked_synVar s).comp (hu s)) s

end Relative

end EffectiveDomainTheory
