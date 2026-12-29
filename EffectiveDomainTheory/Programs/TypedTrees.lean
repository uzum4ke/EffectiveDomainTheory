import EffectiveDomainTheory.Programs.FiniteTrees
import EffectiveDomainTheory.Realizers.Signatures

/-!
# Well-typed trees, interpretation and quotation (Proposition 40.3)

For a many-sorted signature the raw tree carrier precedes well-formedness. `TreeSignature I R` has
sorts, literal families `i : I` with their sorts, and a presented family `R` of formation rules with
premise sorts and a conclusion sort.

* `Deriv G P Γ s`: derivations that a tree has sort `s` in the context `Γ`. Their names are the
  names of finite trees over the rules, so they form a partitioned assembly. `Deriv.raw tag` is the
  raw tree, where `tag : R → K` is the raw constructor of a rule, and `tracked_raw` its tracker.
  `HasSort` is the resulting predicate on raw trees. It is not assumed to be decided by a program.
* `TreeModel`: carriers for the sorts, the operations, and the specified presentation of literals.
  `TreeModel.eval` is the interpretation of a derivation. `exists_evalCode`: **one code in `B`**
  evaluates all derivations, when the operations of the family have a common tracker.
  `exists_finiteCase`: this is automatic for a finite fragment.
* `Deriv.subst`, `raw_subst`, `eval_subst`: **the substitution equation**, by induction on the
  typing derivation. `Deriv.weaken`, `raw_weaken`, `eval_weaken`: the shift equation.
* `TreeModel.Hom`: maps of models commute with evaluation.
* **Quotation.** `dataSignature` is the data extension, with sorts for indices, literals, finite
  lists and trees, and the tree constructors as operations. `quote t` is a closed tree-valued
  derivation. `quote_tracked`, `sub_quote` (closedness), `eval_quote`: its interpretation is `t`.
  `dataModel_tracked`, `exists_unquote`: the data operations have a tracker, and one code in `B`
  interprets every quotation.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u w w₂ w₃ w₄ w₅

namespace EffectiveDomainTheory

open EffectiveTopos.Computability
open CoherentSignature (Var)

/-- A finitary many-sorted signature. `I` indexes the literal families and `R` the formation
rules. -/
structure TreeSignature (I : Type) (R : Type w₃) where
  /-- The sorts. -/
  Srt : Type
  /-- The premise sorts of a rule. -/
  dom : R → List Srt
  /-- The conclusion sort of a rule. -/
  cod : R → Srt
  /-- The sort of a literal family. -/
  litSort : I → Srt

variable {I : Type} {R : Type w₃} (G : TreeSignature I R) (P : I → Type w₂)

mutual

/-- A derivation that a finite tree has a sort in a context. -/
inductive Deriv (Γ : List G.Srt) : G.Srt → Type (max w₂ w₃)
  | var {s : G.Srt} (v : Var Γ s) : Deriv Γ s
  | lit (i : I) (x : P i) : Deriv Γ (G.litSort i)
  | node (r : R) (ds : Derivs Γ (G.dom r)) : Deriv Γ (G.cod r)

/-- A tuple of derivations. -/
inductive Derivs (Γ : List G.Srt) : List G.Srt → Type (max w₂ w₃)
  | nil : Derivs Γ []
  | cons {s : G.Srt} {ss : List G.Srt} (d : Deriv Γ s) (ds : Derivs Γ ss) : Derivs Γ (s :: ss)

end

/-- The position of a variable. -/
def varIndex {S : Type} : {Γ : List S} → {s : S} → Var Γ s → ℕ
  | _, _, .zero => 0
  | _, _, .succ v => varIndex v + 1

/-- Tuples of elements of the sorts of a context. -/
def Env {S : Type} (V : S → Type w₄) : List S → Type w₄
  | [] => PUnit
  | s :: Γ => Env V Γ × V s

/-- The value of a variable. -/
def Env.get {S : Type} {V : S → Type w₄} :
    {Γ : List S} → {s : S} → Var Γ s → Env V Γ → V s
  | _, _, .zero, ρ => ρ.2
  | _, _, .succ v, ρ => Env.get v ρ.1

/-- Apply a family of functions to a tuple. -/
def Env.map {S : Type} {V : S → Type w₄} {V' : S → Type w₅} (h : ∀ s, V s → V' s) :
    (Γ : List S) → Env V Γ → Env V' Γ
  | [], _ => PUnit.unit
  | s :: Γ, ρ => (Env.map h Γ ρ.1, h s ρ.2)

theorem Env.get_map {S : Type} {V : S → Type w₄} {V' : S → Type w₅} (h : ∀ s, V s → V' s) :
    {Γ : List S} → {s : S} → (v : Var Γ s) → (ρ : Env V Γ) →
      Env.get v (Env.map h Γ ρ) = h s (Env.get v ρ)
  | _, _, .zero, _ => rfl
  | _, _, .succ v, ρ => Env.get_map h v ρ.1

variable {G P} {K : Type w₃} {Γ Δ : List G.Srt}

mutual

/-- The raw tree of a derivation, with the raw constructor `tag r` of each rule. -/
def Deriv.raw (tag : R → K) : {s : G.Srt} → Deriv G P Γ s → RawTree P K
  | _, .var v => .var (varIndex v)
  | _, .lit i x => .lit i x
  | _, .node r ds => .node (tag r) (Derivs.raw tag ds)

/-- The raw trees of a tuple of derivations. -/
def Derivs.raw (tag : R → K) : {ss : List G.Srt} → Derivs G P Γ ss → List (RawTree P K)
  | _, .nil => []
  | _, .cons d ds => Deriv.raw tag d :: Derivs.raw tag ds

end

/-- The raw tree `t` is well typed of sort `s` in the context `Γ`. -/
def HasSort (G : TreeSignature I R) (tag : R → K) (Γ : List G.Srt) (t : RawTree P K)
    (s : G.Srt) : Prop :=
  ∃ d : Deriv G P Γ s, d.raw tag = t

/-! ### Substitution -/

/-- The derivation at a variable. -/
def Derivs.get : {Γ : List G.Srt} → {s : G.Srt} → Var Γ s → Derivs G P Δ Γ → Deriv G P Δ s
  | _, _, .zero, .cons d _ => d
  | _, _, .succ v, .cons _ ds => Derivs.get v ds

mutual

/-- Substitution of a tuple of derivations. -/
def Deriv.subst (σ : Derivs G P Δ Γ) : {s : G.Srt} → Deriv G P Γ s → Deriv G P Δ s
  | _, .var v => Derivs.get v σ
  | _, .lit i x => .lit i x
  | _, .node r ds => .node r (Derivs.subst σ ds)

/-- Substitution in a tuple. -/
def Derivs.subst (σ : Derivs G P Δ Γ) : {ss : List G.Srt} → Derivs G P Γ ss → Derivs G P Δ ss
  | _, .nil => .nil
  | _, .cons d ds => .cons (Deriv.subst σ d) (Derivs.subst σ ds)

end

theorem raw_get (tag : R → K) (m : ℕ) : {Γ : List G.Srt} → {s : G.Srt} → (v : Var Γ s) →
    (σ : Derivs G P Δ Γ) → (Derivs.get v σ).raw tag = RawTree.at' m (σ.raw tag) (varIndex v)
  | _, _, .zero, .cons _ _ => by simp [Derivs.get, Derivs.raw, varIndex, RawTree.at']
  | _, _, .succ v, .cons _ ds => by
    simpa [Derivs.get, Derivs.raw, varIndex, RawTree.at'] using raw_get tag m v ds

mutual

/-- Substitution of derivations is substitution of raw trees. The signature binds no variables. -/
theorem raw_subst (tag : R → K) (m : ℕ) (σ : Derivs G P Δ Γ) :
    {s : G.Srt} → (d : Deriv G P Γ s) → (Deriv.subst σ d).raw tag =
      RawTree.sub (fun _ => []) (RawTree.Subst.fn (σ.raw tag, m)) (d.raw tag)
  | _, .var v => by rw [Deriv.subst, Deriv.raw, RawTree.sub_at_var]; exact raw_get tag m v σ
  | _, .lit i x => by rw [Deriv.subst, Deriv.raw, Deriv.raw, RawTree.sub_at_lit]
  | _, .node r ds => by
    rw [Deriv.subst, Deriv.raw, Deriv.raw, RawTree.sub_at_node _ _ (by simp),
      raws_subst tag m σ ds]

theorem raws_subst (tag : R → K) (m : ℕ) (σ : Derivs G P Δ Γ) :
    {ss : List G.Srt} → (ds : Derivs G P Γ ss) → (Derivs.subst σ ds).raw tag =
      (ds.raw tag).map (RawTree.sub (fun _ => []) (RawTree.Subst.fn (σ.raw tag, m)))
  | _, .nil => by rw [Derivs.subst, Derivs.raw, Derivs.raw, List.map_nil]
  | _, .cons d ds => by
    rw [Derivs.subst, Derivs.raw, Derivs.raw, List.map_cons, raw_subst tag m σ d,
      raws_subst tag m σ ds]

end

/-- Well-typed trees are closed under substitution of well-typed tuples. -/
theorem HasSort.subst {tag : R → K} {t : RawTree P K} {s : G.Srt} (h : HasSort G tag Γ t s)
    (σ : Derivs G P Δ Γ) (m : ℕ) :
    HasSort G tag Δ (RawTree.subst (fun _ => []) (σ.raw tag, m) t) s := by
  obtain ⟨d, rfl⟩ := h
  exact ⟨Deriv.subst σ d, by rw [raw_subst tag m, RawTree.subst_eq_sub]⟩

mutual

/-- Weakening by one variable. -/
def Deriv.weaken (t : G.Srt) : {s : G.Srt} → Deriv G P Γ s → Deriv G P (t :: Γ) s
  | _, .var v => .var v.succ
  | _, .lit i x => .lit i x
  | _, .node r ds => .node r (Derivs.weaken t ds)

/-- Weakening of a tuple. -/
def Derivs.weaken (t : G.Srt) : {ss : List G.Srt} → Derivs G P Γ ss → Derivs G P (t :: Γ) ss
  | _, .nil => .nil
  | _, .cons d ds => .cons (Deriv.weaken t d) (Derivs.weaken t ds)

end

mutual

/-- Weakening of derivations is the shift of raw trees. -/
theorem raw_weaken (tag : R → K) (t : G.Srt) : {s : G.Srt} → (d : Deriv G P Γ s) →
    (d.weaken t).raw tag = RawTree.sub (fun _ => []) (fun j => .var (j + 1)) (d.raw tag)
  | _, .var v => by rw [Deriv.weaken, Deriv.raw, Deriv.raw, RawTree.sub_at_var]; rfl
  | _, .lit i x => by rw [Deriv.weaken, Deriv.raw, Deriv.raw, RawTree.sub_at_lit]
  | _, .node r ds => by
    rw [Deriv.weaken, Deriv.raw, Deriv.raw, RawTree.sub_at_node _ _ (by simp),
      raws_weaken tag t ds]

theorem raws_weaken (tag : R → K) (t : G.Srt) : {ss : List G.Srt} → (ds : Derivs G P Γ ss) →
    (ds.weaken t).raw tag =
      (ds.raw tag).map (RawTree.sub (fun _ => []) fun j => .var (j + 1))
  | _, .nil => by rw [Derivs.weaken, Derivs.raw, Derivs.raw, List.map_nil]
  | _, .cons d ds => by
    rw [Derivs.weaken, Derivs.raw, Derivs.raw, List.map_cons, raw_weaken tag t d,
      raws_weaken tag t ds]

end

/-- Weakening is the finite variable shift of raw trees. -/
theorem raw_weaken_eq_shift (tag : R → K) (t : G.Srt) {s : G.Srt} (d : Deriv G P Γ s) :
    (d.weaken t).raw tag = RawTree.shift (fun _ => []) 1 0 (d.raw tag) := by
  rw [raw_weaken, RawTree.shift_zero_cutoff, RawTree.rename_eq_sub]

/-! ### Interpretation -/

/-- A model of the signature: carriers, operations, and the specified presentation of literals. -/
structure TreeModel (G : TreeSignature I R) (P : I → Type w₂) where
  /-- The carrier of a sort. -/
  V : G.Srt → Type w₄
  /-- The operation of a rule. -/
  op : ∀ r, Env V (G.dom r) → V (G.cod r)
  /-- The interpretation of a literal. -/
  lit : ∀ i, P i → V (G.litSort i)

namespace TreeModel

variable (M : TreeModel.{w₂, w₃, w₄} G P)

mutual

/-- The interpretation of a derivation, by the operations of the model. -/
def eval : {s : G.Srt} → Deriv G P Γ s → Env M.V Γ → M.V s
  | _, .var v, ρ => Env.get v ρ
  | _, .lit i x, _ => M.lit i x
  | _, .node r ds, ρ => M.op r (evals ds ρ)

/-- The interpretation of a tuple. -/
def evals : {ss : List G.Srt} → Derivs G P Γ ss → Env M.V Γ → Env M.V ss
  | _, .nil, _ => PUnit.unit
  | _, .cons d ds, ρ => (evals ds ρ, eval d ρ)

end

theorem eval_get (δ : Env M.V Δ) : {Γ : List G.Srt} → {s : G.Srt} → (v : Var Γ s) →
    (σ : Derivs G P Δ Γ) → M.eval (Derivs.get v σ) δ = Env.get v (M.evals σ δ)
  | _, _, .zero, .cons _ _ => by rw [Derivs.get, evals]; rfl
  | _, _, .succ v, .cons _ ds => by rw [Derivs.get, evals]; exact eval_get δ v ds

mutual

/-- **The substitution equation**, by induction on the typing derivation. -/
theorem eval_subst (σ : Derivs G P Δ Γ) (δ : Env M.V Δ) : {s : G.Srt} → (d : Deriv G P Γ s) →
    M.eval (Deriv.subst σ d) δ = M.eval d (M.evals σ δ)
  | _, .var v => by rw [Deriv.subst, eval]; exact M.eval_get δ v σ
  | _, .lit i x => by rw [Deriv.subst, eval, eval]
  | _, .node r ds => by rw [Deriv.subst, eval, eval, evals_subst σ δ ds]

theorem evals_subst (σ : Derivs G P Δ Γ) (δ : Env M.V Δ) : {ss : List G.Srt} →
    (ds : Derivs G P Γ ss) → M.evals (Derivs.subst σ ds) δ = M.evals ds (M.evals σ δ)
  | _, .nil => by rw [Derivs.subst, evals, evals]
  | _, .cons d ds => by rw [Derivs.subst, evals, evals, eval_subst σ δ d, evals_subst σ δ ds]

end

mutual

/-- **The shift equation** for the interpretation. -/
theorem eval_weaken (t : G.Srt) (ρ : Env M.V Γ) (x : M.V t) : {s : G.Srt} →
    (d : Deriv G P Γ s) → M.eval (d.weaken t) ((ρ, x) : Env M.V (t :: Γ)) = M.eval d ρ
  | _, .var v => by rw [Deriv.weaken, eval, eval]; rfl
  | _, .lit i x => by rw [Deriv.weaken, eval, eval]
  | _, .node r ds => by rw [Deriv.weaken, eval, eval, evals_weaken t ρ x ds]

theorem evals_weaken (t : G.Srt) (ρ : Env M.V Γ) (x : M.V t) : {ss : List G.Srt} →
    (ds : Derivs G P Γ ss) → M.evals (ds.weaken t) ((ρ, x) : Env M.V (t :: Γ)) = M.evals ds ρ
  | _, .nil => by rw [Derivs.weaken, evals, evals]
  | _, .cons d ds => by rw [Derivs.weaken, evals, evals, eval_weaken t ρ x d,
      evals_weaken t ρ x ds]

end

/-- A map of models. -/
structure Hom (M : TreeModel.{w₂, w₃, w₄} G P) (N : TreeModel.{w₂, w₃, w₅} G P) where
  /-- The maps of carriers. -/
  map : ∀ s, M.V s → N.V s
  map_op : ∀ r x, map _ (M.op r x) = N.op r (Env.map map _ x)
  map_lit : ∀ i x, map _ (M.lit i x) = N.lit i x

variable {M} {N : TreeModel.{w₂, w₃, w₅} G P} (h : M.Hom N)

mutual

/-- Maps of models commute with the interpretation. -/
theorem Hom.map_eval (ρ : Env M.V Γ) : {s : G.Srt} → (d : Deriv G P Γ s) →
    h.map s (M.eval d ρ) = N.eval d (Env.map h.map Γ ρ)
  | _, .var v => by rw [eval, eval]; exact (Env.get_map h.map v ρ).symm
  | _, .lit i x => by rw [eval, eval]; exact h.map_lit i x
  | _, .node r ds => by rw [eval, eval, h.map_op, Hom.map_evals ρ ds]

theorem Hom.map_evals (ρ : Env M.V Γ) : {ss : List G.Srt} → (ds : Derivs G P Γ ss) →
    Env.map h.map ss (M.evals ds ρ) = N.evals ds (Env.map h.map Γ ρ)
  | _, .nil => by rw [evals]; rfl
  | _, .cons d ds => by
    rw [evals, evals, ← Hom.map_eval ρ d, ← Hom.map_evals ρ ds]
    rfl

end

end TreeModel

/-! ## Names and trackers -/

namespace Programs

variable {A : Type u} {p : RelativePCA A}

instance {n : ℕ} : Named p (Fin n) := ⟨fun i => numeral p i⟩

instance {X : Type w} [Named p X] : Named p (ULift.{w₄} X) := ⟨fun x => name p x.down⟩

instance : Named p PUnit.{w + 1} := ⟨fun _ => p.k⟩

/-- **A finite fragment has one tracker**: a numeral selects one of finitely many permitted
codes. -/
theorem exists_finiteCase {n : ℕ} (c : Fin n → A) (hc : ∀ i, c i ∈ p.permitted) :
    ∃ t ∈ p.permitted, ∀ (i : Fin n) (a : A),
      p.app t (p.pair (name p i) a) = p.app (c i) a := by
  induction n with
  | zero => exact ⟨p.k, p.k_mem, fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨t, ht, h⟩ := ih (fun i => c i.succ) fun i => hc _
    have h₀ : Realized p fun a : Raw p => p.app (c 0) a :=
      Realized.call (f := fun _ => (c 0 : Raw p)) (Realized.const (hc 0)) Tracked.id
    have h₁ : Realized p fun z : Raw p × ℕ => p.app t (name p (z.2, z.1)) :=
      Realized.call (f := fun _ => (t : Raw p)) (Realized.const ht) (Tracked.snd.pair Tracked.fst)
    obtain ⟨r, hr, e⟩ := (Realized.natCases h₀ h₁).comp (X := ℕ × Raw p)
      (f := fun z => (z.2, z.1)) (Tracked.snd.pair Tracked.fst)
    refine ⟨r, hr, fun i a => (e (i.1, a)).trans ?_⟩
    obtain ⟨i, hi⟩ := i
    cases i with
    | zero => rfl
    | succ i => exact h ⟨i, Nat.lt_of_succ_lt_succ hi⟩ a

variable [Named p I] [∀ i, Named p (P i)] [Named p R] [Named p K]

/-- The name of a derivation is the name of the finite tree of its rules. -/
instance {s : G.Srt} : Named p (Deriv G P Γ s) := ⟨fun d => name p (d.raw id)⟩

instance {ss : List G.Srt} : Named p (Derivs G P Γ ss) := ⟨fun d => name p (d.raw id)⟩

theorem name_deriv_node (r : R) (ds : Derivs G P Γ (G.dom r)) :
    name p (Deriv.node r ds) = p.pair (nodeTag p r) (name p ds) := by
  change name p (Deriv.raw id (Deriv.node r ds)) = _
  rw [Deriv.raw, name_node]
  rfl

section Endpoint

/-- The recursion that replaces the rules of a tree by their raw constructors. -/
def tagAlg (tag : R → K) : RawTree.Alg P R Unit (RawTree P K) where
  var _ j := .var j
  lit _ i x := .lit i x
  node _ r l := .node (tag r) l
  down _ _ := ()

/-- Replace the rules of a tree by their raw constructors. -/
def mapTags (tag : R → K) (t : RawTree P R) : RawTree P K :=
  RawTree.fold (fun _ => []) (tagAlg tag) () t

omit [Named p I] [∀ i, Named p (P i)] [Named p R] [Named p K] in
theorem mapTags_raw (tag : R → K) {s : G.Srt} (d : Deriv G P Γ s) :
    mapTags tag (d.raw id) = d.raw tag := by
  refine Deriv.rec (motive_1 := fun s d => mapTags tag (d.raw id) = d.raw tag)
    (motive_2 := fun ss ds => ∀ ns, RawTree.foldList (fun _ => []) (tagAlg tag) () ns
      (ds.raw id) = ds.raw tag) ?_ ?_ ?_ ?_ ?_ d
  · intro s v; rw [Deriv.raw, Deriv.raw]; rfl
  · intro i x; rw [Deriv.raw, Deriv.raw]; rfl
  · intro r ds ih
    rw [Deriv.raw, Deriv.raw]
    exact congrArg (RawTree.node (tag r)) (ih [])
  · intro ns; rw [Derivs.raw, Derivs.raw]; rfl
  · intro s ss d ds hd hds ns
    rw [Derivs.raw, Derivs.raw, RawTree.foldList, hds]
    exact congrArg (· :: _) hd

theorem tracked_nilArity {X : Type w} [Named p X] : Tracked p (fun _ : X => ([] : List ℕ)) :=
  tracked_nil

/-- **The endpoint map is tracked**: the raw tree of a derivation is computed in `B`. -/
theorem tracked_raw {tag : R → K} (ht : Tracked p tag) {s : G.Srt} :
    Tracked p (fun d : Deriv G P Γ s => d.raw tag) := by
  have h : Tracked p (fun z : Unit × RawTree P R => mapTags tag z.2) := by
    refine Tracked.fold tracked_nilArity (tracked_var.comp Tracked.snd)
      (Tracked.comp (g := fun z : Σ i, P i => (.lit z.1 z.2 : RawTree P K)) tracked_lit
        Tracked.snd) ?_ Tracked.fst
    exact Tracked.comp (g := fun z : K × List (RawTree P K) => RawTree.node z.1 z.2) tracked_node
      (f := fun z : Unit × (R × List (RawTree P K)) => (tag z.2.1, z.2.2))
      ((ht.comp (Tracked.fst.comp Tracked.snd)).pair (Tracked.snd.comp Tracked.snd))
  have h' : Tracked p (fun d : Deriv G P Γ s => (d.raw id : RawTree P R)) :=
    Realized.name (X := Deriv G P Γ s)
  exact (Tracked.comp h ((Tracked.const (y := ()) p.k_mem).pair h')).congr fun d =>
    mapTags_raw tag d

end Endpoint

/-! ### Evaluation with one tracker -/

section Evaluation

variable {S : Type} {V : S → Type w₄} [∀ s, Named p (V s)]

variable (p) in
/-- The names of the entries of a tuple. -/
def envNames : (Γ : List S) → Env V Γ → List (Raw p)
  | [], _ => []
  | _ :: Γ, ρ => name p ρ.2 :: envNames Γ ρ.1

/-- A tuple is named by the finite list of the names of its entries. -/
instance {Γ : List S} : Named p (Env V Γ) := ⟨fun ρ => name p (envNames p Γ ρ)⟩

theorem name_env_cons {s : S} {Γ : List S} (ρ : Env V Γ) (x : V s) :
    name p (X := Env V (s :: Γ)) (ρ, x) = p.pair p.falsehood (p.pair (name p x) (name p ρ)) := rfl

/-- The entry of a list of names, with a default value. -/
def entry : List (Raw p) → ℕ → Raw p
  | [], _ => p.k
  | a :: _, 0 => a
  | _ :: l, j + 1 => entry l j

theorem tracked_entry : Tracked p (fun z : List (Raw p) × ℕ => entry z.1 z.2) := by
  have h : Tracked p (fun z : ℕ × List (Raw p) => entry z.2 z.1) := by
    refine Tracked.listRec (z := fun _ => (p.k : Raw p))
      (c := fun w => if (w.1.1 == 0) then w.1.2 else w.2) (d := fun w => w.1.pred)
      (Realized.const p.k_mem) (Tracked.ite (tracked_isZero.comp (Tracked.fst.comp Tracked.fst))
        (Tracked.snd.comp Tracked.fst) Tracked.snd) (Tracked.pred.comp Tracked.fst)
      (fun _ => rfl) ?_
    rintro (_ | j) a l <;> rfl
  exact Tracked.comp (g := fun z : ℕ × List (Raw p) => entry z.2 z.1) h
    (Tracked.snd.pair Tracked.fst)

theorem entry_envNames : {Γ : List S} → {s : S} → (v : Var Γ s) → (ρ : Env V Γ) →
    entry (envNames p Γ ρ) (varIndex v) = name p (Env.get v ρ)
  | _, _, .zero, _ => rfl
  | _, _, .succ v, ρ => entry_envNames v ρ.1

/-- The operations of the family have a common tracker in `B`, and so do the literals. -/
structure TrackedModel (p : RelativePCA A) [Named p I] [∀ i, Named p (P i)] [Named p R]
    (M : TreeModel.{w₂, w₃, w₄} G P) [∀ s, Named p (M.V s)] : Prop where
  op : ∃ t ∈ p.permitted, ∀ r (x : Env M.V (G.dom r)),
    p.app t (p.pair (name p r) (name p x)) = Part.some (name p (M.op r x))
  lit : ∃ t ∈ p.permitted, ∀ i (x : P i),
    p.app t (p.pair (name p i) (name p x)) = Part.some (name p (M.lit i x))

variable {M : TreeModel.{w₂, w₃, w₄} G P} [∀ s, Named p (M.V s)]

/-- **Interpretation of well-typed finite trees has one tracker in `B`**, for all contexts, sorts,
derivations and argument tuples. It uses the trackers of the constructors already implemented. -/
theorem exists_evalCode (h : TrackedModel p M) :
    ∃ e ∈ p.permitted, ∀ {Γ : List G.Srt} {s : G.Srt} (d : Deriv G P Γ s) (ρ : Env M.V Γ),
      p.app e (p.pair (name p ρ) (name p d)) = Part.some (name p (M.eval d ρ)) := by
  obtain ⟨⟨tₒ, mo, eo⟩, ⟨tl, ml, el⟩⟩ := h
  obtain ⟨tv, mv, ev⟩ := tracked_entry (p := p)
  obtain ⟨r, hr, e₀, e₁, e₂⟩ := exists_treeCode (p := p) (P := P) (K := R) (S := List (Raw p))
    (b := fun _ => []) (d := fun z => z.1) Tracked.fst tracked_nilArity
    (tv := tv) (tl := p.compose tl p.second) (tn := p.compose tₒ p.second) mv
    (by permitted) (by permitted)
  refine ⟨r, hr, fun {Γ s} d ρ => ?_⟩
  refine Deriv.rec (motive_1 := fun s d => p.app r (p.pair (name p ρ) (name p d)) =
      Part.some (name p (M.eval d ρ)))
    (motive_2 := fun ss ds => ∀ ns, ∃ ys : List A,
      Calls p (fun z : List (Raw p) × ℕ => z.1) r (envNames p Γ ρ) ns (ds.raw id) ys ∧
        listName p ys = name p (M.evals ds ρ)) ?_ ?_ ?_ ?_ ?_ d
  · intro s v
    refine (e₀ (envNames p Γ ρ) (varIndex v)).trans ((ev (envNames p Γ ρ, varIndex v)).trans ?_)
    rw [TreeModel.eval]
    exact congrArg Part.some (entry_envNames v ρ)
  · intro i x
    refine (e₁ (envNames p Γ ρ) i x).trans ?_
    rw [TreeModel.eval]
    change p.app (p.compose tl p.second) (p.pair (name p (envNames p Γ ρ))
      (p.pair (name p i) (name p x))) = _
    rw [p.app_compose, p.second_pair, Part.bind_some, el]
  · intro c ds ih
    obtain ⟨ys, hc, hn⟩ := ih []
    refine (e₂ (envNames p Γ ρ) c (ds.raw id) ys hc).trans ?_
    rw [TreeModel.eval, p.app_compose, p.second_pair, Part.bind_some, hn, eo]
  · intro ns
    exact ⟨[], .nil ns, by rw [TreeModel.evals]; rfl⟩
  · intro s ss d ds hd hds ns
    obtain ⟨ys, hc, hn⟩ := hds ns.tail
    refine ⟨name p (M.eval d ρ) :: ys, .cons hd hc, ?_⟩
    rw [TreeModel.evals, name_env_cons, ← hn]
    rfl

end Evaluation

end Programs

/-! ## Quotation -/

/-- The sorts of the data extension: finite indices, the literal carriers, finite lists, trees. -/
inductive DataSort (I : Type) : Type
  | index
  | lit (i : I)
  | list
  | tree

/-- The constructors of the data extension. -/
inductive DataCon (I : Type) (K : Type w₃) : Type w₃
  | zero
  | succ
  | var
  | lit (i : I)
  | con (c : K)
  | nil
  | cons

variable (I K) in
/-- **The data extension of the signature**, with the tree constructors as operations. -/
def dataSignature : TreeSignature I (DataCon I K) where
  Srt := DataSort I
  dom
    | .zero => []
    | .succ => [.index]
    | .var => [.index]
    | .lit i => [.lit i]
    | .con _ => [.list]
    | .nil => []
    | .cons => [.tree, .list]
  cod
    | .zero => .index
    | .succ => .index
    | .var => .tree
    | .lit _ => .tree
    | .con _ => .tree
    | .nil => .list
    | .cons => .list
  litSort := .lit

variable (P K) in
/-- The carriers of the data sorts. -/
def DataCarrier : DataSort I → Type (max w₂ w₃)
  | .index => ULift ℕ
  | .lit i => ULift.{w₃} (P i)
  | .list => List (RawTree P K)
  | .tree => RawTree P K

variable (P K) in
/-- The standard interpretation of the data extension, on the actual finite trees. -/
def dataModel : TreeModel.{w₂, w₃, max w₂ w₃} (dataSignature I K) P where
  V := DataCarrier P K
  op
    | .zero, _ => (⟨0⟩ : ULift ℕ)
    | .succ, x => (⟨(x.2 : ULift ℕ).down + 1⟩ : ULift ℕ)
    | .var, x => (.var (x.2 : ULift ℕ).down : RawTree P K)
    | .lit i, x => (.lit i (x.2 : ULift.{w₃} (P i)).down : RawTree P K)
    | .con c, x => (.node c (x.2 : List (RawTree P K)) : RawTree P K)
    | .nil, _ => ([] : List (RawTree P K))
    | .cons, x => ((x.2 : RawTree P K) :: (x.1.2 : List (RawTree P K)))
  lit _ x := (⟨x⟩ : ULift.{w₃} (P _))

/-- Closed data expressions. -/
abbrev DataExpr (P : I → Type w₂) (K : Type w₃) (s : DataSort I) : Type (max w₂ w₃) :=
  Deriv (dataSignature I K) P [] s

/-- A finite index as a data expression. -/
def quoteIndex : ℕ → DataExpr P K .index
  | 0 => Deriv.node (G := dataSignature I K) .zero .nil
  | n + 1 => Deriv.node (G := dataSignature I K) .succ (.cons (quoteIndex n) .nil)

/-- A finite list of tree expressions as a data expression. -/
def quoteList : List (DataExpr P K .tree) → DataExpr P K .list
  | [] => Deriv.node (G := dataSignature I K) .nil .nil
  | d :: ds => Deriv.node (G := dataSignature I K) .cons (.cons d (.cons (quoteList ds) .nil))

/-- The recursion of quotation. A variable of the original tree becomes variable data, a supplied
literal is copied, and a compound node applies its data constructor to the quoted children. -/
def quoteAlg : RawTree.Alg P K Unit (DataExpr P K .tree) where
  var _ j := Deriv.node (G := dataSignature I K) .var (.cons (quoteIndex j) .nil)
  lit _ i x := Deriv.node (G := dataSignature I K) (.lit i)
    (.cons (Deriv.lit (G := dataSignature I K) i x) .nil)
  node _ c l := Deriv.node (G := dataSignature I K) (.con c) (.cons (quoteList l) .nil)
  down _ _ := ()

/-- **Quotation of a supplied finite tree**: a closed tree-valued data expression. -/
def quote (t : RawTree P K) : DataExpr P K .tree := RawTree.fold (fun _ => []) quoteAlg () t

/-- The value of a closed data expression. -/
def value {s : DataSort I} (d : DataExpr P K s) : DataCarrier P K s :=
  (dataModel P K).eval (Γ := []) d PUnit.unit

/-- The finite tree denoted by a closed data expression of the sort of trees. -/
def treeValue (d : DataExpr P K .tree) : RawTree P K := value d

theorem eval_quoteIndex (n : ℕ) :
    value (quoteIndex n : DataExpr P K .index) = (⟨n⟩ : ULift ℕ) := by
  induction n with
  | zero => rw [value, quoteIndex, TreeModel.eval]; rfl
  | succ n ih =>
    rw [value, quoteIndex, TreeModel.eval, TreeModel.evals]
    exact congrArg (fun m : ULift ℕ => (⟨m.down + 1⟩ : ULift ℕ)) ih

theorem eval_quoteList (l : List (DataExpr P K .tree)) :
    value (quoteList l) =
      (l.map treeValue : List (RawTree P K)) := by
  induction l with
  | nil => rw [value, quoteList, TreeModel.eval]; rfl
  | cons d l ih =>
    rw [value, quoteList, TreeModel.eval, TreeModel.evals, TreeModel.evals]
    exact congrArg (fun l : List (RawTree P K) => treeValue d :: l) ih

/-- **The interpretation of the quotation is the original tree.** -/
theorem eval_quote (t : RawTree P K) :
    treeValue (quote t) = t := by
  induction t using RawTree.induct with
  | var j =>
    change treeValue (Deriv.node (G := dataSignature I K) .var _) = _
    rw [treeValue, value, TreeModel.eval, TreeModel.evals]
    exact congrArg (fun m : ULift ℕ => (.var m.down : RawTree P K)) (eval_quoteIndex j)
  | lit i x =>
    change treeValue (Deriv.node (G := dataSignature I K) (.lit i) _) = _
    rw [treeValue, value, TreeModel.eval, TreeModel.evals, TreeModel.eval]
    rfl
  | node c ts ih =>
    have key : ∀ (ts : List (RawTree P K)) (ns : List ℕ),
        (∀ t ∈ ts, treeValue (quote t) = t) →
          (RawTree.foldList (fun _ => []) quoteAlg () ns ts).map treeValue = ts := by
      intro ts
      induction ts with
      | nil => intros; rfl
      | cons t ts iht =>
        intro ns hs
        rw [RawTree.foldList, List.map_cons, iht _ fun t' ht' => hs t' (List.mem_cons_of_mem _ ht')]
        exact congrArg (· :: ts) (hs t List.mem_cons_self)
    change treeValue (Deriv.node (G := dataSignature I K) (.con c) (.cons
      (quoteList (RawTree.foldList (fun _ => []) quoteAlg () [] ts)) .nil)) = _
    rw [treeValue, value, TreeModel.eval, TreeModel.evals]
    exact congrArg (fun l : List (RawTree P K) => RawTree.node c l)
      ((eval_quoteList _).trans (key ts _ ih))

mutual

/-- Every derivation in the empty context is closed: substitution fixes its raw tree. -/
theorem sub_raw_closed (tag : R → K) (σ : ℕ → RawTree P K) : {s : G.Srt} →
    (d : Deriv G P [] s) → RawTree.sub (fun _ => []) σ (d.raw tag) = d.raw tag
  | _, .var v => nomatch v
  | _, .lit i x => by rw [Deriv.raw, RawTree.sub_at_lit]
  | _, .node r ds => by
    rw [Deriv.raw, RawTree.sub_at_node _ _ (by simp), subs_raw_closed tag σ ds]

theorem subs_raw_closed (tag : R → K) (σ : ℕ → RawTree P K) : {ss : List G.Srt} →
    (ds : Derivs G P [] ss) → (ds.raw tag).map (RawTree.sub (fun _ => []) σ) = ds.raw tag
  | _, .nil => by rw [Derivs.raw, List.map_nil]
  | _, .cons d ds => by
    rw [Derivs.raw, List.map_cons, sub_raw_closed tag σ d, subs_raw_closed tag σ ds]

end

/-- **The quotation is closed.** The variables of the original tree are data in it. -/
theorem sub_quote (σ : ℕ → RawTree P (DataCon I K)) (t : RawTree P K) :
    RawTree.sub (fun _ => []) σ ((quote t).raw id) = (quote t).raw id :=
  sub_raw_closed id σ _

namespace Programs

variable {A : Type u} {p : RelativePCA A} [Named p I] [∀ i, Named p (P i)] [Named p K]

instance : Named p (DataCon I K) where
  name
    | .zero => p.pair (numeral p 0) p.k
    | .succ => p.pair (numeral p 1) p.k
    | .var => p.pair (numeral p 2) p.k
    | .lit i => p.pair (numeral p 3) (name p i)
    | .con c => p.pair (numeral p 4) (name p c)
    | .nil => p.pair (numeral p 5) p.k
    | .cons => p.pair (numeral p 6) p.k

section

variable {X : Type w} [Named p X]

/-- A data constructor applied to tracked raw children is tracked. -/
theorem tracked_dataNode {f : X → DataCon I K} {g : X → List (RawTree P (DataCon I K))}
    (hf : Tracked p f) (hg : Tracked p g) : Tracked p (fun x => RawTree.node (f x) (g x)) :=
  Tracked.comp (g := fun z : DataCon I K × List (RawTree P (DataCon I K)) =>
    RawTree.node z.1 z.2) tracked_node (f := fun x => (f x, g x)) (hf.pair hg)

theorem tracked_constCon {c : DataCon I K} (hc : name p c ∈ p.permitted) :
    Tracked p (fun _ : X => c) := Tracked.const hc

end

theorem tracked_conLit : Tracked p (fun i : I => (.lit i : DataCon I K)) :=
  (Realized.pair (Realized.const (numeral_mem p 3)) Realized.name).congr fun i => by
    rw [Part.bind_some, Part.map_some]; rfl

theorem tracked_conCon : Tracked p (fun c : K => (.con c : DataCon I K)) :=
  (Realized.pair (Realized.const (numeral_mem p 4)) Realized.name).congr fun i => by
    rw [Part.bind_some, Part.map_some]; rfl

theorem tracked_quoteIndex :
    Tracked p (fun n : ℕ => ((quoteIndex n : DataExpr P K .index).raw id)) := by
  have h : Tracked p (fun z : Unit × ℕ => ((quoteIndex z.2 : DataExpr P K .index).raw id)) := by
    refine Tracked.natRec (z := fun _ => RawTree.node .zero [])
      (c := fun w => RawTree.node .succ [w.2]) (d := fun w => w.1)
      (tracked_dataNode (tracked_constCon (RelativePCA.pair_mem (numeral_mem p 0) p.k_mem))
        tracked_nil)
      (tracked_dataNode (tracked_constCon (RelativePCA.pair_mem (numeral_mem p 1) p.k_mem))
        (Tracked.snd.cons tracked_nil)) Tracked.fst (fun _ => ?_) fun _ n => ?_
    · rw [quoteIndex, Deriv.raw, Derivs.raw]; rfl
    · rw [quoteIndex, Deriv.raw, Derivs.raw, Derivs.raw]; rfl
  exact Tracked.comp h ((Tracked.const (y := ()) p.k_mem).pair Tracked.id)

/-- The raw tree of a quoted list. -/
def rawList : List (RawTree P (DataCon I K)) → RawTree P (DataCon I K)
  | [] => .node .nil []
  | t :: l => .node .cons [t, rawList l]

theorem raw_quoteList (l : List (DataExpr P K .tree)) :
    (quoteList l).raw id = rawList (l.map fun d => d.raw id) := by
  induction l with
  | nil => rw [quoteList, Deriv.raw, Derivs.raw]; rfl
  | cons d l ih => rw [quoteList, Deriv.raw, Derivs.raw, Derivs.raw, Derivs.raw, ih]; rfl

theorem tracked_rawList :
    Tracked p (rawList : List (RawTree P (DataCon I K)) → RawTree P (DataCon I K)) := by
  have h : Tracked p (fun z : Unit × List (RawTree P (DataCon I K)) => rawList z.2) :=
    Tracked.listRec (z := fun _ => RawTree.node .nil [])
      (c := fun w => RawTree.node .cons [w.1.2, w.2]) (d := fun w => w.1)
      (tracked_dataNode (tracked_constCon (RelativePCA.pair_mem (numeral_mem p 5) p.k_mem))
        tracked_nil)
      (tracked_dataNode (tracked_constCon (RelativePCA.pair_mem (numeral_mem p 6) p.k_mem))
        ((Tracked.snd.comp Tracked.fst).cons (Tracked.snd.cons tracked_nil))) Tracked.fst
      (fun _ => rfl) fun _ _ _ => rfl
  exact Tracked.comp h ((Tracked.const (y := ()) p.k_mem).pair Tracked.id)

/-- The recursion of quotation on raw trees. -/
def rawQuoteAlg : RawTree.Alg P K Unit (RawTree P (DataCon I K)) where
  var _ j := .node .var [(quoteIndex j : DataExpr P K .index).raw id]
  lit _ i x := .node (.lit i) [.lit i x]
  node _ c l := .node (.con c) [rawList l]
  down _ _ := ()

theorem raw_quote (t : RawTree P K) :
    (quote t).raw id = RawTree.fold (fun _ => []) rawQuoteAlg () t := by
  induction t using RawTree.induct with
  | var j =>
    change Deriv.raw id (Deriv.node (G := dataSignature I K) .var _) = _
    rw [Deriv.raw, Derivs.raw, Derivs.raw]; rfl
  | lit i x =>
    change Deriv.raw id (Deriv.node (G := dataSignature I K) (.lit i) _) = _
    rw [Deriv.raw, Derivs.raw, Derivs.raw, Deriv.raw]; rfl
  | node c ts ih =>
    have key : ∀ (ts : List (RawTree P K)) (ns : List ℕ),
        (∀ t ∈ ts, (quote t).raw id = RawTree.fold (fun _ => []) rawQuoteAlg () t) →
          (RawTree.foldList (fun _ => []) quoteAlg () ns ts).map (fun d => d.raw id) =
            RawTree.foldList (fun _ => []) rawQuoteAlg () ns ts := by
      intro ts
      induction ts with
      | nil => intros; rfl
      | cons t ts iht =>
        intro ns hs
        rw [RawTree.foldList, RawTree.foldList, List.map_cons,
          iht _ fun t' ht' => hs t' (List.mem_cons_of_mem _ ht')]
        exact congrArg (· :: _) (hs t List.mem_cons_self)
    change Deriv.raw id (Deriv.node (G := dataSignature I K) (.con c) (.cons
      (quoteList (RawTree.foldList (fun _ => []) quoteAlg () [] ts)) .nil)) = _
    rw [Deriv.raw, Derivs.raw, Derivs.raw, raw_quoteList, key ts _ ih]
    rfl

/-- **Quotation of a supplied finite tree has a tracker in `B`.** -/
theorem quote_tracked : Tracked p (quote : RawTree P K → DataExpr P K .tree) := by
  have h : Tracked p (fun z : Unit × RawTree P K =>
      RawTree.fold (fun _ => []) rawQuoteAlg z.1 z.2) := by
    refine Tracked.fold tracked_nilArity ?_ ?_ ?_ Tracked.fst
    · exact tracked_dataNode (tracked_constCon (RelativePCA.pair_mem (numeral_mem p 2) p.k_mem))
        ((tracked_quoteIndex.comp Tracked.snd).cons tracked_nil)
    · have hi : Tracked p (fun z : Σ i, P i => z.1) :=
        ⟨p.first, by permitted, fun z => p.first_pair _ _⟩
      exact tracked_dataNode (tracked_conLit.comp (hi.comp Tracked.snd))
        ((Tracked.comp (g := fun z : Σ i, P i => (.lit z.1 z.2 : RawTree P (DataCon I K)))
          tracked_lit Tracked.snd).cons tracked_nil)
    · exact tracked_dataNode (tracked_conCon.comp (Tracked.fst.comp Tracked.snd))
        ((tracked_rawList.comp (Tracked.snd.comp Tracked.snd)).cons tracked_nil)
  have h' : Tracked p (fun t : RawTree P K => ((quote t).raw id)) :=
    (Tracked.comp h ((Tracked.const (y := ()) p.k_mem).pair Tracked.id)).congr fun t =>
      (raw_quote t).symm
  exact h'

/-! ### The data operations have one tracker -/

instance : ∀ s : DataSort I, Named p (DataCarrier P K s)
  | .index => inferInstanceAs (Named p (ULift ℕ))
  | .lit i => inferInstanceAs (Named p (ULift.{w₃} (P i)))
  | .list => inferInstanceAs (Named p (List (RawTree P K)))
  | .tree => inferInstanceAs (Named p (RawTree P K))

instance (s : DataSort I) : Named p ((dataModel P K).V s) :=
  inferInstanceAs (Named p (DataCarrier P K s))

/-- The names of a tuple with one entry. -/
private abbrev One (X : Type w) := Bool × (X × (Bool × Bool))

/-- **The data extension is an implemented signature**: its operations have one tracker in `B`. -/
theorem dataModel_tracked : TrackedModel p (dataModel P K) := by
  obtain ⟨c₁, m₁, e₁⟩ : Tracked p (fun z : Raw p × One ℕ => z.2.2.1.succ) :=
    Tracked.succ.comp (Tracked.fst.comp (Tracked.snd.comp Tracked.snd))
  obtain ⟨c₂, m₂, e₂⟩ : Tracked p (fun z : Raw p × One ℕ => (.var z.2.2.1 : RawTree P K)) :=
    tracked_var.comp (Tracked.fst.comp (Tracked.snd.comp Tracked.snd))
  obtain ⟨c₃, m₃, e₃⟩ := Realized.bindCode (p := p) (X := Raw p × One (Raw p))
    (φ := fun z => Part.some (name p (z.1, z.2.2.1))) (g := fun z => z.1)
    (Tracked.fst.pair (Tracked.fst.comp (Tracked.snd.comp Tracked.snd))) Tracked.fst
    (t := p.compose (tracked_lit (p := p) (P := P) (K := K)).choose p.second)
    (RelativePCA.compose_mem (tracked_lit (p := p) (P := P) (K := K)).choose_spec.1
      RelativePCA.second_mem)
  obtain ⟨c₄, m₄, e₄⟩ : Tracked p (fun z : K × One (List (RawTree P K)) =>
      RawTree.node z.1 z.2.2.1) :=
    Tracked.comp (g := fun z : K × List (RawTree P K) => RawTree.node z.1 z.2) tracked_node
      (f := fun z : K × One (List (RawTree P K)) => (z.1, z.2.2.1))
      (Tracked.fst.pair (Tracked.fst.comp (Tracked.snd.comp Tracked.snd)))
  obtain ⟨c₆, m₆, e₆⟩ : Tracked p (fun z : Raw p × (Bool × (RawTree P K ×
      One (List (RawTree P K)))) => z.2.2.1 :: z.2.2.2.2.1) :=
    (Tracked.fst.comp (Tracked.snd.comp Tracked.snd)).cons (Tracked.fst.comp (Tracked.snd.comp
      (Tracked.snd.comp (Tracked.snd.comp Tracked.snd))))
  let c : ℕ → A := fun k => match k with
    | 0 => p.kApply (numeral p 0)
    | 1 => c₁
    | 2 => c₂
    | 3 => c₃
    | 4 => c₄
    | 5 => p.kApply (p.pair p.k p.k)
    | _ => c₆
  have hc : ∀ k, c k ∈ p.permitted := by
    intro k
    match k with
    | 0 => exact RelativePCA.kApply_mem (numeral_mem p 0)
    | 1 => exact m₁
    | 2 => exact m₂
    | 3 => exact m₃
    | 4 => exact m₄
    | 5 => exact RelativePCA.kApply_mem (RelativePCA.pair_mem p.k_mem p.k_mem)
    | _ + 6 => exact m₆
  obtain ⟨t, ht, h⟩ := exists_finiteCase (p := p) (n := 7) (fun i => c i) fun i => hc i
  obtain ⟨s, hs, e⟩ : Tracked p (fun z : (Raw p × Raw p) × Raw p => (z.1.1, (z.1.2, z.2))) :=
    (Tracked.fst.comp Tracked.fst).pair ((Tracked.snd.comp Tracked.fst).pair Tracked.snd)
  have key (k : ℕ) (hk : k < 7) (a x : A) :
      p.app (p.compose t s) (p.pair (p.pair (numeral p k) a) x) = p.app (c k) (p.pair a x) := by
    rw [p.app_compose]
    refine (congrArg (fun o => Part.bind o (p.app t)) (e ((numeral p k, a), x))).trans ?_
    rw [Part.bind_some]
    exact h ⟨k, hk⟩ (p.pair a x)
  refine ⟨⟨p.compose t s, by permitted, fun r x => ?_⟩, ⟨p.second, by permitted,
    fun i x => p.second_pair _ _⟩⟩
  cases r with
  | zero => exact (key 0 (by omega) _ _).trans (p.app_kApply _ _)
  | succ => exact (key 1 (by omega) _ _).trans (e₁ (p.k, (false, ((x.2 : ULift ℕ).down,
      (true, true)))))
  | var => exact (key 2 (by omega) _ _).trans (e₂ (p.k, (false, ((x.2 : ULift ℕ).down,
      (true, true)))))
  | lit i =>
    refine (key 3 (by omega) _ _).trans ((e₃ (name p i, (false,
      (name p (x.2 : ULift.{w₃} (P i)).down, (true, true))))).trans ?_)
    refine (Part.bind_some _ _).trans ?_
    rw [p.app_compose, p.second_pair, Part.bind_some]
    exact (tracked_lit (p := p) (P := P) (K := K)).choose_spec.2 ⟨i, (x.2 : ULift.{w₃} (P i)).down⟩
  | con k => exact (key 4 (by omega) _ _).trans (e₄ (k, (false, ((x.2 : List (RawTree P K)),
      (true, true)))))
  | nil => exact (key 5 (by omega) _ _).trans (p.app_kApply _ _)
  | cons => exact (key 6 (by omega) _ _).trans (e₆ (p.k, (false, ((x.2 : RawTree P K), (false,
      ((x.1.2 : List (RawTree P K)), (true, true)))))))

variable (p P K) in
/-- **One code in `B` interprets every quotation**, and its value is the original tree. -/
theorem exists_unquote : ∃ e ∈ p.permitted, ∀ t : RawTree P K,
    p.app e (name p (quote t)) = Part.some (name p t) := by
  obtain ⟨e, he, h⟩ := exists_evalCode (p := p) (dataModel_tracked (p := p) (P := P) (K := K))
  refine ⟨p.compose e (p.sApply (p.sApply (p.kApply (p.curryPair p.identity))
    (p.kApply (p.pair p.k p.k))) p.identity), by permitted, fun t => ?_⟩
  have k := h (Γ := []) (quote t) PUnit.unit
  rw [show (dataModel P K).eval (Γ := []) (quote t) PUnit.unit = t from eval_quote t] at k
  refine Eq.trans ?_ k
  simp [p.app_sApply]
  rfl

end Programs

end EffectiveDomainTheory
