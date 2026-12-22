import EffectiveDomainTheory.TreeInterpretation

/-!
# Finite descriptions with variable carriers (Construction 40.3, Proposition 40.4)

Construction 40.3: "For a family `V = (V_s)_{s∈S}`, let `Syn(V)` be the family of finite
well-sorted trees with variable leaves in `V`, the fixed supplied literal leaves, and the specified
constructor nodes. A map `u : V → W` relabels variable leaves and fixes literals and operation
symbols. There are maps `η_V : V → Syn(V)`, `μ_V : Syn(Syn(V)) → Syn(V)`, given by variable
insertion and substitution of the inner tree at an outer variable leaf. For partitioned variable
and literal carriers, a tree's name is the tagged finite tree of their supplied names. Carrier
labels remain in the tree itself."

* `Syn G P V s`, `Syns G P V ss`: well-sorted trees and tuples of trees over the signature
  `G : TreeSignature I R` with literal carriers `P`. `Syn.bind σ` substitutes `σ_s(x)` at every
  variable leaf `x ∈ V_s` and fixes literals and constructors; `Syn.map u` relabels, `Syn.join` is
  `μ`, and `Syn.var` is `η`.
* **Laws** on the carriers, by the three tree clauses: `Syn.bind_var` (right unit),
  `Syn.bind_bind` (associativity of substitution), `Syn.map_id`, `Syn.map_map`, the naturality of
  `η` and `μ` (`Syn.map_join`), and the monad equations `Syn.join_var`, `Syn.join_map_var`,
  `Syn.join_join`. `Syn.bind_eq_join_map` writes `σ^# = μ ∘ Syn(σ)`.
* **Names.** A tree is encoded as a raw finite tree (`Syn.toRaw`), whose literal leaves are the
  supplied literals and whose variable leaves are tagged by the fresh literal index `none`. The name
  of a tree is the name of its encoding: a literal `x ∈ Pᵢ` is named `⟨litᵢ, ε(x)⟩`, a variable its
  tag with its supplied name, a compound node its constructor name with the list of the names of
  its children (`name_synVar`, `name_synLit`, `name_synNode`). The labels stay in the tree.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u w w' w'' w₂ w₃

namespace EffectiveDomainTheory

open EffectiveTopos.Computability

/-! ## Construction 40.3: the trees -/

section Syntax

variable {I : Type} {R : Type w₃} (G : TreeSignature I R) (P : I → Type w₂)

mutual

/-- **Construction 40.3**: the finite well-sorted trees with variable leaves in `V`, the fixed
supplied literal leaves, and the specified constructor nodes. -/
inductive Syn (V : G.Srt → Type w) : G.Srt → Type (max w w₂ w₃)
  | var {s : G.Srt} (x : V s) : Syn V s
  | lit (i : I) (x : P i) : Syn V (G.litSort i)
  | node (r : R) (ts : Syns V (G.dom r)) : Syn V (G.cod r)

/-- Tuples of trees. -/
inductive Syns (V : G.Srt → Type w) : List G.Srt → Type (max w w₂ w₃)
  | nil : Syns V []
  | cons {s : G.Srt} {ss : List G.Srt} (t : Syn V s) (ts : Syns V ss) : Syns V (s :: ss)

end

variable {G P}
variable {V : G.Srt → Type w} {W : G.Srt → Type w'} {U : G.Srt → Type w''}

mutual

/-- Substitution `σ^#`: the tree `σ_s(x)` at every variable leaf `x ∈ V_s`. Literals and
constructors are fixed. -/
def Syn.bind (σ : ∀ s, V s → Syn G P W s) : {s : G.Srt} → Syn G P V s → Syn G P W s
  | _, .var x => σ _ x
  | _, .lit i x => .lit i x
  | _, .node r ts => .node r (Syns.bind σ ts)

/-- Substitution in a tuple. -/
def Syns.bind (σ : ∀ s, V s → Syn G P W s) : {ss : List G.Srt} → Syns G P V ss → Syns G P W ss
  | _, .nil => .nil
  | _, .cons t ts => .cons (Syn.bind σ t) (Syns.bind σ ts)

end

/-- Relabelling `Syn(u)` of the variable leaves. -/
def Syn.map (u : ∀ s, V s → W s) {s : G.Srt} (t : Syn G P V s) : Syn G P W s :=
  Syn.bind (fun s x => .var (u s x)) t

/-- `μ`: substitution of the inner tree at every outer variable leaf. -/
def Syn.join {s : G.Srt} (t : Syn G P (Syn G P V) s) : Syn G P V s :=
  Syn.bind (fun _ t => t) t

@[simp] theorem Syn.bind_var_apply (σ : ∀ s, V s → Syn G P W s) {s : G.Srt} (x : V s) :
    Syn.bind σ (.var x) = σ s x := rfl

@[simp] theorem Syn.bind_lit (σ : ∀ s, V s → Syn G P W s) (i : I) (x : P i) :
    Syn.bind σ (.lit i x : Syn G P V _) = .lit i x := rfl

@[simp] theorem Syn.bind_node (σ : ∀ s, V s → Syn G P W s) (r : R) (ts : Syns G P V (G.dom r)) :
    Syn.bind σ (.node r ts) = .node r (Syns.bind σ ts) := rfl

@[simp] theorem Syns.bind_nil (σ : ∀ s, V s → Syn G P W s) :
    Syns.bind σ (.nil : Syns G P V []) = .nil := rfl

@[simp] theorem Syns.bind_cons (σ : ∀ s, V s → Syn G P W s) {s : G.Srt} {ss : List G.Srt}
    (t : Syn G P V s) (ts : Syns G P V ss) :
    Syns.bind σ (.cons t ts) = .cons (Syn.bind σ t) (Syns.bind σ ts) := rfl

/-! ### The laws, by the three tree clauses -/

mutual

/-- Substituting every variable by itself is the identity. -/
theorem Syn.bind_var : {s : G.Srt} → (t : Syn G P V s) → Syn.bind (fun _ x => .var x) t = t
  | _, .var _ => rfl
  | _, .lit _ _ => rfl
  | _, .node r ts => congrArg (Syn.node r) (Syns.bind_var ts)

theorem Syns.bind_var : {ss : List G.Srt} → (ts : Syns G P V ss) →
    Syns.bind (fun _ x => .var x) ts = ts
  | _, .nil => rfl
  | _, .cons t ts => by rw [Syns.bind_cons, Syn.bind_var t, Syns.bind_var ts]

end

mutual

/-- **Associativity of substitution**: `τ^# ∘ σ^# = (τ^# ∘ σ)^#`. -/
theorem Syn.bind_bind (σ : ∀ s, V s → Syn G P W s) (τ : ∀ s, W s → Syn G P U s) :
    {s : G.Srt} → (t : Syn G P V s) →
      Syn.bind τ (Syn.bind σ t) = Syn.bind (fun s x => Syn.bind τ (σ s x)) t
  | _, .var _ => rfl
  | _, .lit _ _ => rfl
  | _, .node r ts => congrArg (Syn.node r) (Syns.bind_bind σ τ ts)

theorem Syns.bind_bind (σ : ∀ s, V s → Syn G P W s) (τ : ∀ s, W s → Syn G P U s) :
    {ss : List G.Srt} → (ts : Syns G P V ss) →
      Syns.bind τ (Syns.bind σ ts) = Syns.bind (fun s x => Syn.bind τ (σ s x)) ts
  | _, .nil => rfl
  | _, .cons t ts => by
    rw [Syns.bind_cons, Syns.bind_cons, Syns.bind_cons, Syn.bind_bind σ τ t,
      Syns.bind_bind σ τ ts]

end

mutual

/-- Substitution depends only on the values of the assignment. -/
theorem Syn.bind_congr {σ σ' : ∀ s, V s → Syn G P W s} (h : ∀ s x, σ s x = σ' s x) :
    {s : G.Srt} → (t : Syn G P V s) → Syn.bind σ t = Syn.bind σ' t
  | _, .var x => h _ x
  | _, .lit _ _ => rfl
  | _, .node r ts => congrArg (Syn.node r) (Syns.bind_congr h ts)

theorem Syns.bind_congr {σ σ' : ∀ s, V s → Syn G P W s} (h : ∀ s x, σ s x = σ' s x) :
    {ss : List G.Srt} → (ts : Syns G P V ss) → Syns.bind σ ts = Syns.bind σ' ts
  | _, .nil => rfl
  | _, .cons t ts => by
    rw [Syns.bind_cons, Syns.bind_cons, Syn.bind_congr h t, Syns.bind_congr h ts]

end

@[simp] theorem Syn.map_var (u : ∀ s, V s → W s) {s : G.Srt} (x : V s) :
    Syn.map u (.var x : Syn G P V s) = .var (u s x) := rfl

@[simp] theorem Syn.map_lit (u : ∀ s, V s → W s) (i : I) (x : P i) :
    Syn.map u (.lit i x : Syn G P V _) = .lit i x := rfl

/-- `Syn(id) = id`. -/
theorem Syn.map_id {s : G.Srt} (t : Syn G P V s) : Syn.map (fun _ x => x) t = t :=
  Syn.bind_var t

/-- `Syn(v ∘ u) = Syn(v) ∘ Syn(u)`. -/
theorem Syn.map_map (u : ∀ s, V s → W s) (v : ∀ s, W s → U s) {s : G.Srt} (t : Syn G P V s) :
    Syn.map v (Syn.map u t) = Syn.map (fun s x => v s (u s x)) t :=
  Syn.bind_bind _ _ t

theorem Syn.bind_map (u : ∀ s, V s → W s) (σ : ∀ s, W s → Syn G P U s) {s : G.Srt}
    (t : Syn G P V s) : Syn.bind σ (Syn.map u t) = Syn.bind (fun s x => σ s (u s x)) t :=
  Syn.bind_bind _ _ t

theorem Syn.map_bind (σ : ∀ s, V s → Syn G P W s) (u : ∀ s, W s → U s) {s : G.Srt}
    (t : Syn G P V s) : Syn.map u (Syn.bind σ t) = Syn.bind (fun s x => Syn.map u (σ s x)) t :=
  Syn.bind_bind _ _ t

/-- `σ^# = μ ∘ Syn(σ)`. -/
theorem Syn.bind_eq_join_map (σ : ∀ s, V s → Syn G P W s) {s : G.Srt} (t : Syn G P V s) :
    Syn.bind σ t = Syn.join (Syn.map σ t) :=
  (Syn.bind_map σ (fun _ t => t) t).symm

/-- Naturality of `η`. -/
theorem Syn.map_comp_var (u : ∀ s, V s → W s) {s : G.Srt} (x : V s) :
    Syn.map u (Syn.var (G := G) (P := P) x) = .var (u s x) := rfl

/-- Naturality of `μ`: `Syn(u) ∘ μ = μ ∘ Syn(Syn(u))`. -/
theorem Syn.map_join (u : ∀ s, V s → W s) {s : G.Srt} (t : Syn G P (Syn G P V) s) :
    Syn.map u (Syn.join t) = Syn.join (Syn.map (fun _ => Syn.map u) t) := by
  rw [Syn.join, Syn.map_bind, Syn.join, Syn.bind_map]

/-- The unit equation `μ ∘ η = id`. -/
@[simp] theorem Syn.join_var {s : G.Srt} (t : Syn G P V s) :
    Syn.join (Syn.var (G := G) (P := P) t) = t := rfl

/-- The unit equation `μ ∘ Syn(η) = id`. -/
theorem Syn.join_map_var {s : G.Srt} (t : Syn G P V s) :
    Syn.join (Syn.map (fun _ x => (.var x : Syn G P V _)) t) = t := by
  rw [Syn.join, Syn.bind_map]
  exact Syn.bind_var t

/-- Associativity `μ ∘ μ = μ ∘ Syn(μ)`. -/
theorem Syn.join_join {s : G.Srt} (t : Syn G P (Syn G P (Syn G P V)) s) :
    Syn.join (Syn.join t) = Syn.join (Syn.map (fun _ => Syn.join) t) := by
  rw [Syn.join, Syn.join, Syn.bind_bind, Syn.join, Syn.bind_map]
  rfl

/-! ### Finite variable shifts and weakening into an extended context

With numeral variable indices, a context extended by `k` fresh variables puts the fresh ones at
`0, …, k-1` and shifts the old ones by `k`. Weakening a substitution fixes the fresh variables and
weakens the old replacements, and `(τ^# σ)^{+Δ} = (τ^{+Δ})^# σ^{+Δ}`. -/

/-- **The finite variable shift** by `k` on numeral variable indices. -/
def Syn.shift (k : ℕ) {s : G.Srt} (t : Syn G P (fun _ => ℕ) s) : Syn G P (fun _ => ℕ) s :=
  Syn.map (fun _ n => n + k) t

/-- **Weakening a substitution** into the context extended by `k` fresh variables. -/
def Syn.weaken (k : ℕ) (σ : ∀ s, ℕ → Syn G P (fun _ => ℕ) s) (s : G.Srt) (n : ℕ) :
    Syn G P (fun _ => ℕ) s :=
  if n < k then .var n else Syn.shift k (σ s (n - k))

/-- `(τ^# σ)^{+Δ} = (τ^{+Δ})^# σ^{+Δ}`. -/
theorem Syn.weaken_bind (k : ℕ) (σ τ : ∀ s, ℕ → Syn G P (fun _ => ℕ) s) (s : G.Srt) (n : ℕ) :
    Syn.weaken k (fun s n => Syn.bind τ (σ s n)) s n =
      Syn.bind (Syn.weaken k τ) (Syn.weaken k σ s n) := by
  by_cases h : n < k
  · simp [Syn.weaken, h]
  · simp only [Syn.weaken, h, ite_false, Syn.shift]
    rw [Syn.map_bind, Syn.bind_map]
    refine Syn.bind_congr (fun s m => ?_) _
    simp [Syn.weaken, Syn.shift]

end Syntax

/-! ## Names: the tagged finite tree of the supplied names -/

section Names

variable {A : Type u} {p : RelativePCA A}

open Programs

/-- An element of some member of a family, named by its own name: the family as one named
carrier. A map of families with one tracker for all sorts is a tracked map of these. -/
structure SortedPoint {S : Type} (V : S → Type w) where
  /-- The sort. -/
  sort : S
  /-- The element. -/
  val : V sort

instance {S : Type} {V : S → Type w} [∀ s, Named p (V s)] : Named p (SortedPoint V) :=
  ⟨fun z => name p z.val⟩

@[simp] theorem name_sortedPoint {S : Type} {V : S → Type w} [∀ s, Named p (V s)] {s : S}
    (x : V s) : name p (⟨s, x⟩ : SortedPoint V) = name p x := rfl

variable (p) in
/-- A family of maps with **one tracker for all sorts**. -/
def UniformlyTracked {S : Type} {V : S → Type w} {W : S → Type w'} [∀ s, Named p (V s)]
    [∀ s, Named p (W s)] (f : ∀ s, V s → W s) : Prop :=
  Tracked p (fun z : SortedPoint V => (⟨z.sort, f z.sort z.val⟩ : SortedPoint W))

theorem UniformlyTracked.exists {S : Type} {V : S → Type w} {W : S → Type w'}
    [∀ s, Named p (V s)] [∀ s, Named p (W s)] {f : ∀ s, V s → W s} (h : UniformlyTracked p f) :
    ∃ t ∈ p.permitted, ∀ s x, p.app t (name p x) = Part.some (name p (f s x)) := by
  obtain ⟨t, ht, e⟩ := h
  exact ⟨t, ht, fun s x => e ⟨s, x⟩⟩

theorem UniformlyTracked.id {S : Type} {V : S → Type w} [∀ s, Named p (V s)] :
    UniformlyTracked p (fun (s : S) (x : V s) => x) := Tracked.id

theorem UniformlyTracked.comp {S : Type} {V : S → Type w} {W : S → Type w'}
    {U : S → Type w''} [∀ s, Named p (V s)] [∀ s, Named p (W s)] [∀ s, Named p (U s)]
    {f : ∀ s, V s → W s} {g : ∀ s, W s → U s} (hf : UniformlyTracked p f)
    (hg : UniformlyTracked p g) : UniformlyTracked p (fun s x => g s (f s x)) :=
  Tracked.comp hg hf

/-- The literal index of the encoding: `none` tags a variable leaf. -/
instance {I : Type} [Named p I] : Named p (Option I) :=
  ⟨fun j => match j with
    | none => p.pair (numeral p 0) p.k
    | some i => p.pair (numeral p 1) (name p i)⟩

variable {I : Type} {R : Type w₃} {G : TreeSignature I R} {P : I → Type w₂}
variable {V : G.Srt → Type w} {W : G.Srt → Type w'}

variable (G P V) in
/-- The literal leaves of the encoding: the supplied literals, and the variable leaves. -/
def SynLit : Option I → Type (max w w₂)
  | none => ULift.{w₂} (SortedPoint V)
  | some i => ULift.{w} (P i)

mutual

/-- The encoding of a tree as a raw finite tree. -/
def Syn.toRaw : {s : G.Srt} → Syn G P V s → RawTree (SynLit G P V) R
  | s, .var x => .lit none ⟨⟨s, x⟩⟩
  | _, .lit i x => .lit (some i) ⟨x⟩
  | _, .node r ts => .node r (Syns.toRaw ts)

/-- The encoding of a tuple. -/
def Syns.toRaw : {ss : List G.Srt} → Syns G P V ss → List (RawTree (SynLit G P V) R)
  | _, .nil => []
  | _, .cons t ts => Syn.toRaw t :: Syns.toRaw ts

end

variable [Named p I] [∀ i, Named p (P i)] [Named p R] [∀ s, Named p (V s)]
variable [∀ s, Named p (W s)]

instance : ∀ j, Named p (SynLit G P V j)
  | none => inferInstanceAs (Named p (ULift (SortedPoint V)))
  | some i => inferInstanceAs (Named p (ULift (P i)))

/-- **The name of a tree is the tagged finite tree of the supplied names.** -/
instance {s : G.Srt} : Named p (Syn G P V s) := ⟨fun t => name p t.toRaw⟩

instance {ss : List G.Srt} : Named p (Syns G P V ss) := ⟨fun ts => name p ts.toRaw⟩

/-- The tag of a variable leaf. -/
def synVarTag (p : RelativePCA A) (I : Type) [Named p I] : A := litTag p (none : Option I)

/-- A variable leaf `x` has the name `⟨var, ε(x)⟩`. -/
theorem name_synVar {s : G.Srt} (x : V s) :
    name p (Syn.var x : Syn G P V s) = p.pair (synVarTag p I) (name p x) := rfl

/-- A literal `x ∈ Pᵢ` has the name `⟨litᵢ, ε(x)⟩`. -/
theorem name_synLit (i : I) (x : P i) :
    name p (Syn.lit i x : Syn G P V _) = p.pair (litTag p (some i)) (name p x) := rfl

/-- A compound node has its constructor name paired with the list of the names of its
children. -/
theorem name_synNode (r : R) (ts : Syns G P V (G.dom r)) :
    name p (Syn.node r ts) = p.pair (nodeTag p r) (name p ts) :=
  name_node r _

theorem name_syns_nil : name p (Syns.nil : Syns G P V []) = p.pair p.k p.k := rfl

theorem name_syns_cons {s : G.Srt} {ss : List G.Srt} (t : Syn G P V s) (ts : Syns G P V ss) :
    name p (Syns.cons t ts) = p.pair p.falsehood (p.pair (name p t) (name p ts)) := rfl

/-! ### Substitution on the encoding -/

variable (σ : ∀ s, V s → Syn G P W s)

/-- Substitution on the encoding: a variable leaf becomes the encoding of its tree. -/
def bindAlg : RawTree.Alg (SynLit G P V) R Unit (RawTree (SynLit G P W) R) where
  var _ j := .var j
  lit _ j x := match j, x with
    | none, x => (σ x.down.sort x.down.val).toRaw
    | some i, x => .lit (some i) ⟨x.down⟩
  node _ c ys := .node c ys
  down _ _ := ()

mutual

theorem fold_bindAlg : {s : G.Srt} → (t : Syn G P V s) →
    RawTree.fold (fun _ => []) (bindAlg σ) () t.toRaw = (Syn.bind σ t).toRaw
  | _, .var _ => rfl
  | _, .lit _ _ => rfl
  | _, .node r ts => by
    change RawTree.node r (RawTree.foldList (fun _ => []) (bindAlg σ) () [] ts.toRaw) =
      RawTree.node r (Syns.bind σ ts).toRaw
    rw [foldList_bindAlg ts]

theorem foldList_bindAlg : {ss : List G.Srt} → (ts : Syns G P V ss) →
    RawTree.foldList (fun _ => []) (bindAlg σ) () [] ts.toRaw = (Syns.bind σ ts).toRaw
  | _, .nil => rfl
  | _, .cons t ts => by
    change RawTree.fold (fun _ => []) (bindAlg σ) () t.toRaw ::
        RawTree.foldList (fun _ => []) (bindAlg σ) () [] ts.toRaw = _
    rw [fold_bindAlg t, foldList_bindAlg ts]
    rfl

end

/-- The tag of a literal index. -/
def synOptTag : Option I → ℕ
  | none => 0
  | some _ => 1

omit [Named p R] in
/-- A literal leaf of the encoding is told apart from a variable leaf by its tag. -/
theorem tracked_synOptTag :
    Tracked p (fun z : Σ j, SynLit G P V j => decide (synOptTag z.1 < 1)) := by
  have h : Tracked p (fun z : Σ j, SynLit G P V j => synOptTag z.1) :=
    Tracked.of_code (t := p.compose p.first p.first) (by permitted) fun ⟨j, x⟩ => by
      rw [name_sigma, p.app_compose, p.first_pair, Part.bind_some]
      cases j with
      | none => exact p.first_pair _ _
      | some i => exact p.first_pair _ _
  exact Tracked.lt.comp ((Tracked.const (y := 1) (numeral_mem p 1)).pair h)

omit [Named p R] in
/-- The supplied name carried by a leaf of the encoding. -/
theorem tracked_synPayload :
    Tracked p (fun z : Σ j, SynLit G P V j => (name p z.2 : Raw p)) :=
  Tracked.of_code (t := p.second) (by permitted) fun ⟨j, x⟩ => by
    rw [name_sigma, p.second_pair]; rfl

/-- **Substitution has one tracker for all sorts**, when `σ` has. -/
theorem uniformlyTracked_bind (hσ : UniformlyTracked p σ) :
    UniformlyTracked p (fun s (t : Syn G P V s) => Syn.bind σ t) := by
  obtain ⟨u, hu, eu⟩ := hσ.exists
  have hl : Tracked p (fun z : Unit × (Σ j, SynLit G P V j) =>
      (bindAlg σ).lit z.1 z.2.1 z.2.2) := by
    have h₁ : Realized p fun z : Unit × (Σ j, SynLit G P V j) =>
        p.app u (name p z.2.2) :=
      Realized.call (f := fun _ => (u : Raw p)) (Realized.const hu)
        (tracked_synPayload.comp Tracked.snd)
    have h₂ : Realized p fun z : Unit × (Σ j, SynLit G P V j) =>
        Part.some (name p (RawTree.lit z.2.1 z.2.2 : RawTree (SynLit G P V) R)) :=
      tracked_lit.comp Tracked.snd
    refine (Realized.ite (tracked_synOptTag.comp Tracked.snd) h₁ h₂).congr ?_
    rintro ⟨_, ⟨j, x⟩⟩
    cases j with
    | none => exact eu x.down.sort x.down.val
    | some i => rfl
  have hF := Tracked.fold (S := Unit) tracked_nilArity
    (tracked_var.comp Tracked.snd) hl (tracked_node.comp Tracked.snd)
    (Tracked.const (y := ()) p.k_mem) (α := bindAlg σ)
  obtain ⟨t, ht, e⟩ := hF
  refine Tracked.of_code (t := p.compose t (p.fanout (p.kApply p.k) p.identity)) (by permitted)
    fun z => ?_
  have k := e ((), z.val.toRaw)
  rw [p.app_compose, p.app_fanout, p.app_kApply, p.app_identity]
  simp only [Part.bind_some, Part.map_some]
  change p.app t (name p ((), z.val.toRaw)) = _
  rw [k]
  change Part.some (name p (RawTree.fold (fun _ => []) (bindAlg σ) () z.val.toRaw)) = _
  rw [fold_bindAlg σ z.val]
  rfl

end Names

/-! ## Proposition 40.4: uniform trackers -/

section Trackers

variable {A : Type u} {p : RelativePCA A}

open Programs

variable {I : Type} {R : Type w₃} {G : TreeSignature I R} {P : I → Type w₂}
variable {V : G.Srt → Type w} {W : G.Srt → Type w'}
variable [Named p I] [∀ i, Named p (P i)] [Named p R] [∀ s, Named p (V s)]
variable [∀ s, Named p (W s)]

/-- **Variable insertion `η` has one tracker**, `a ↦ ⟨var, a⟩`. -/
theorem uniformlyTracked_var :
    UniformlyTracked p (fun s (x : V s) => (Syn.var x : Syn G P V s)) :=
  (Realized.pair (Realized.const (c := synVarTag p I)
    (RelativePCA.pair_mem (numeral_mem p 1) (RelativePCA.pair_mem (numeral_mem p 0) p.k_mem)))
    Realized.name).congr fun z => by rw [Part.bind_some, Part.map_some]; rfl

/-- **Relabelling `Syn(u)` has one tracker**, when `u` has. -/
theorem uniformlyTracked_map {u : ∀ s, V s → W s} (hu : UniformlyTracked p u) :
    UniformlyTracked p (fun s (t : Syn G P V s) => Syn.map u t) :=
  uniformlyTracked_bind _ (hu.comp uniformlyTracked_var)

/-- **Substitution of the inner trees `μ` has one tracker.** -/
theorem uniformlyTracked_join :
    UniformlyTracked p (fun s (t : Syn G P (Syn G P V) s) => Syn.join t) :=
  uniformlyTracked_bind _ UniformlyTracked.id

omit [Named p I] [∀ i, Named p (P i)] [Named p R] [∀ s, Named p (V s)] [∀ s, Named p (W s)] in
/-- The shift `n ↦ n + k` of numerals is tracked. -/
theorem tracked_addNat (k : ℕ) : Tracked p (fun n : ℕ => n + k) := by
  induction k with
  | zero => exact Tracked.id
  | succ k ih => exact Tracked.succ.comp ih

omit [∀ s, Named p (V s)] [∀ s, Named p (W s)] in
/-- **Finite variable shifts are tracked**: on numeral variable indices the shift by `k` has one
tracker for all sorts. -/
theorem uniformlyTracked_shift (k : ℕ) :
    UniformlyTracked p (fun s (t : Syn G P (fun _ => ℕ) s) => Syn.shift k t) := by
  refine uniformlyTracked_map ?_
  obtain ⟨t, ht, e⟩ := tracked_addNat (p := p) k
  exact ⟨t, ht, fun z => e z.val⟩

/-- The literal constructors have one tracker. -/
theorem tracked_synLit :
    Tracked p (fun z : Σ i, P i =>
      (⟨G.litSort z.1, .lit z.1 z.2⟩ : SortedPoint (Syn G P V))) :=
  (Realized.pair (Realized.pair (Realized.const (numeral_mem p 1))
    (Realized.pair (Realized.const (numeral_mem p 1))
      (Realized.call (f := fun _ => (p.first : Raw p)) (Realized.const RelativePCA.first_mem)
        Tracked.id))) (Realized.call (f := fun _ => (p.second : Raw p))
          (Realized.const RelativePCA.second_mem) Tracked.id)).congr fun ⟨i, x⟩ => by
    simp [name_synLit, litTag]
    rfl

/-- The compound constructors have one tracker, for all rules. -/
theorem tracked_synNode :
    Tracked p (fun z : Σ r, Syns G P V (G.dom r) =>
      (⟨G.cod z.1, .node z.1 z.2⟩ : SortedPoint (Syn G P V))) :=
  (Realized.pair (Realized.pair (Realized.const (numeral_mem p 2))
    (Realized.call (f := fun _ => (p.first : Raw p)) (Realized.const RelativePCA.first_mem)
      Tracked.id)) (Realized.call (f := fun _ => (p.second : Raw p))
        (Realized.const RelativePCA.second_mem) Tracked.id)).congr fun ⟨r, ts⟩ => by
    simp [name_synNode, nodeTag]

/-- **Quotation**: the encoding of a supplied tree is quoted into the tree-data extension by a
tracked map, and the quoted expression evaluates to it (`Programs.quote_tracked`, `eval_quote`). -/
theorem tracked_synQuote :
    Tracked p (fun z : SortedPoint (Syn G P V) =>
      (quote z.val.toRaw : DataExpr (SynLit G P V) R .tree)) ∧
      ∀ {s : G.Srt} (t : Syn G P V s), treeValue (quote t.toRaw) = t.toRaw :=
  ⟨Tracked.of_code (Programs.quote_tracked.choose_spec.1) fun z =>
    Programs.quote_tracked.choose_spec.2 z.val.toRaw, fun _ => eval_quote _⟩

end Trackers

/-! ## Proposition 40.4: the monad on partitioned assembly families -/

section Family

universe ℓ

variable {A : Type u} (p : RelativePCA A)

open Programs CategoryTheory

/-- A family of partitioned assemblies, given by named carriers. -/
structure NamedFamily (S : Type) where
  /-- The carriers. -/
  V : S → Type ℓ
  /-- The naming maps. -/
  named : ∀ s, Named p (V s)

attribute [instance] NamedFamily.named

variable {p} {S : Type}

/-- A map of families: carrier maps with one tracker for all sorts. -/
@[ext]
structure NamedFamily.Hom (X Y : NamedFamily.{u, ℓ} p S) where
  /-- The carrier maps. -/
  toFun : ∀ s, X.V s → Y.V s
  tracked : UniformlyTracked p toFun

/-- **The ordinary category of partitioned assembly families and tracked carrier maps, with
equality of carrier functions.** -/
instance : Category (NamedFamily.{u, ℓ} p S) where
  Hom := NamedFamily.Hom
  id X := ⟨fun _ x => x, UniformlyTracked.id⟩
  comp f g := ⟨fun s x => g.toFun s (f.toFun s x), f.tracked.comp g.tracked⟩

@[simp] theorem NamedFamily.id_toFun (X : NamedFamily.{u, ℓ} p S) (s : S) (x : X.V s) :
    NamedFamily.Hom.toFun (𝟙 X) s x = x := rfl

@[simp] theorem NamedFamily.comp_toFun {X Y Z : NamedFamily.{u, ℓ} p S} (f : X ⟶ Y) (g : Y ⟶ Z)
    (s : S) (x : X.V s) : NamedFamily.Hom.toFun (f ≫ g) s x = g.toFun s (f.toFun s x) := rfl

theorem NamedFamily.hom_ext {X Y : NamedFamily.{u, ℓ} p S} {f g : X ⟶ Y}
    (h : ∀ s x, f.toFun s x = g.toFun s x) : f = g :=
  NamedFamily.Hom.ext (funext fun s => funext (h s))

variable {I : Type} {R : Type ℓ} (G : TreeSignature I R) (P : I → Type ℓ)
variable [Named p I] [∀ i, Named p (P i)] [Named p R]

/-- The family of trees, `Syn(V)`. -/
def NamedFamily.syn (X : NamedFamily.{u, ℓ} p G.Srt) : NamedFamily.{u, ℓ} p G.Srt :=
  ⟨fun s => Syn G P X.V s, fun _ => inferInstance⟩

/-- **Proposition 40.4**: the substitution monad on the category of partitioned assembly
families and tracked carrier maps. Relabelling, insertion and substitution have one tracker for
all sorts (`uniformlyTracked_map`, `uniformlyTracked_var`, `uniformlyTracked_join`), and the
equations hold as equalities of carrier maps. -/
def synMonad : Monad (NamedFamily.{u, ℓ} p G.Srt) where
  obj X := NamedFamily.syn G P X
  map f := ⟨fun _ t => Syn.map f.toFun t, uniformlyTracked_map f.tracked⟩
  map_id _ := NamedFamily.hom_ext fun _ t => Syn.map_id t
  map_comp f g := NamedFamily.hom_ext fun _ t => (Syn.map_map f.toFun g.toFun t).symm
  η :=
    { app _ := ⟨fun _ x => .var x, uniformlyTracked_var⟩
      naturality _ _ _ := NamedFamily.hom_ext fun _ _ => rfl }
  μ :=
    { app _ := ⟨fun _ t => Syn.join t, uniformlyTracked_join⟩
      naturality _ _ f := NamedFamily.hom_ext fun _ t => (Syn.map_join f.toFun t).symm }
  assoc _ := NamedFamily.hom_ext fun _ t => (Syn.join_join t).symm
  left_unit _ := NamedFamily.hom_ext fun _ t => Syn.join_var t
  right_unit _ := NamedFamily.hom_ext fun _ t => Syn.join_map_var t

end Family

end EffectiveDomainTheory
