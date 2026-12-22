import EffectiveDomainTheory.TypedTrees
import Mathlib.CategoryTheory.Monoidal.Closed.Basic
import Mathlib.CategoryTheory.Pi.Basic

/-!
# Finite descriptions as a free term monad on families (Construction 40.3, Proposition 40.4)

> For a family `V = (V_s)_{s ∈ S}`, let `Syn(V)` be the family of finite well-sorted trees with
> variable leaves in `V`, the fixed supplied literal leaves, and the specified constructor nodes.
> A map `u : V → W` relabels variable leaves and fixes literals and operation symbols. There are
> maps `η^Syn_V : V → Syn(V)`, `μ^Syn_V : Syn(Syn(V)) → Syn(V)`, given by variable insertion and
> substitution of the inner tree at an outer variable leaf.

This module states what a construction of the finite trees *in a category* provides, and derives
the monad from it, so that the ordinary carriers of `SubstitutionMonad` and the realizability
objects of `SyntaxEff` give the same structure.

* `TreeAlgebra G Lit Y Z`: the three tree clauses with values in a family `Z`: a variable of sort
  `s` from `Y_s`, a literal of `Lit_i`, and a constructor `r` on the product of its premises.
* `TermAlgebra G Lit`: for every family `Y`, a family `obj Y` with the constructors
  `var`, `lit`, `node`, and **tree recursion** `fold`: the unique family of maps satisfying the
  three clauses (`fold_var`, `fold_lit`, `fold_node`, `fold_unique`). This is the finite-tree
  construction "with the same clauses and equations" (proof of Proposition 40.4).
* `TermAlgebra.map u`: relabelling `Syn(u)`; `TermAlgebra.bind σ`: substitution `σ^#`;
  `TermAlgebra.join`: `μ^Syn`. Naturality, both unit laws, associativity and the Kleisli laws
  (`bind_var`, `var_bind`, `bind_bind`, `bind_eq_join_map`) are equalities of maps, proved from
  the uniqueness of tree recursion, clause by clause as in the manuscript.
* `TermAlgebra.functor`, `TermAlgebra.monad`: the monad on families `S → C`.
* **Parameter contexts.** In a cartesian closed category the recursion holds with a parameter
  `Γ`: `pfold` is the unique family `Γ × Syn(Y)_s → Z_s` satisfying the clauses in context
  (`pfold_var`, `pfold_lit`, `pfold_node`, `pfold_unique`). It is obtained by recursion into the
  exponentials `Z_s^Γ`. `pfold_reindex` is the change of parameter along `Γ' → Γ`. `pbind` is
  substitution in context, with its Kleisli laws (`pbind_var`, `var_pbind`, `pbind_pbind`) and
  its change of parameter (`pbind_reindex`). This is the construction in the slice over `Γ`
  for the pulled-back family `Γ × Y`: pullback preserves the finite-tree clauses.
-/

noncomputable section

universe u v w₃

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open PositiveGeometric (Var ctx ctxMap tuple ctx_hom_ext ctxMap_proj ctxMap_comp ctxMap_id
  tuple_proj comp_tuple)

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
variable {I : Type} {R : Type w₃} (G : TreeSignature I R) (Lit : I → C)

/-- The clauses of a tree recursion with values in `Z` and variables from `Y`. -/
structure TreeAlgebra (Y Z : G.Srt → C) where
  /-- The value at a variable leaf. -/
  var : ∀ s, Y s ⟶ Z s
  /-- The value at a literal leaf. -/
  lit : ∀ i, Lit i ⟶ Z (G.litSort i)
  /-- The value at a constructor node, from the values of its premises. -/
  node : ∀ r, ctx Z (G.dom r) ⟶ Z (G.cod r)

/-- The clauses of a recursion in the context `Γ`. -/
structure ParamAlgebra (Γ : C) (Y Z : G.Srt → C) where
  /-- The value at a variable leaf. -/
  var : ∀ s, Γ ⊗ Y s ⟶ Z s
  /-- The value at a literal leaf. -/
  lit : ∀ i, Γ ⊗ Lit i ⟶ Z (G.litSort i)
  /-- The value at a constructor node. -/
  node : ∀ r, Γ ⊗ ctx Z (G.dom r) ⟶ Z (G.cod r)

/-- **Finite well-sorted trees** in a category with finite products: the constructors, and tree
recursion as the unique family of maps satisfying the three clauses. -/
structure TermAlgebra where
  /-- `Syn(Y)`: the trees with variable leaves in `Y`. -/
  obj : (G.Srt → C) → G.Srt → C
  /-- Variable insertion `η^Syn`. -/
  var : ∀ Y s, Y s ⟶ obj Y s
  /-- The literal leaves. -/
  lit : ∀ Y i, Lit i ⟶ obj Y (G.litSort i)
  /-- The constructor nodes. -/
  node : ∀ Y r, ctx (obj Y) (G.dom r) ⟶ obj Y (G.cod r)
  /-- Tree recursion. -/
  fold : ∀ {Y Z : G.Srt → C}, TreeAlgebra G Lit Y Z → ∀ s, obj Y s ⟶ Z s
  fold_var : ∀ {Y Z : G.Srt → C} (α : TreeAlgebra G Lit Y Z) (s : G.Srt),
    var Y s ≫ fold α s = α.var s
  fold_lit : ∀ {Y Z : G.Srt → C} (α : TreeAlgebra G Lit Y Z) (i : I),
    lit Y i ≫ fold α _ = α.lit i
  fold_node : ∀ {Y Z : G.Srt → C} (α : TreeAlgebra G Lit Y Z) (r : R),
    node Y r ≫ fold α _ = ctxMap (fold α) _ ≫ α.node r
  fold_unique : ∀ {Y Z : G.Srt → C} (α : TreeAlgebra G Lit Y Z) (g : ∀ s, obj Y s ⟶ Z s),
    (∀ s, var Y s ≫ g s = α.var s) → (∀ i, lit Y i ≫ g _ = α.lit i) →
      (∀ r, node Y r ≫ g _ = ctxMap g _ ≫ α.node r) → ∀ s, g s = fold α s

namespace TermAlgebra

variable {G Lit} (T : TermAlgebra G Lit)
variable {V W U Y Z : G.Srt → C}

attribute [reassoc (attr := simp)] fold_var fold_lit fold_node

/-- Two families satisfying the same clauses are equal. -/
theorem fold_ext (α : TreeAlgebra G Lit Y Z) {g h : ∀ s, T.obj Y s ⟶ Z s}
    (gv : ∀ s, T.var Y s ≫ g s = α.var s) (gl : ∀ i, T.lit Y i ≫ g _ = α.lit i)
    (gn : ∀ r, T.node Y r ≫ g _ = ctxMap g _ ≫ α.node r)
    (hv : ∀ s, T.var Y s ≫ h s = α.var s) (hl : ∀ i, T.lit Y i ≫ h _ = α.lit i)
    (hn : ∀ r, T.node Y r ≫ h _ = ctxMap h _ ≫ α.node r) (s : G.Srt) : g s = h s :=
  (T.fold_unique α g gv gl gn s).trans (T.fold_unique α h hv hl hn s).symm

/-- The constructors of `Syn(Y)` as an algebra. -/
def constructors (Y : G.Srt → C) (σ : ∀ s, V s ⟶ T.obj Y s) : TreeAlgebra G Lit V (T.obj Y) :=
  ⟨σ, T.lit Y, T.node Y⟩

/-- The constructors themselves recurse to the identity. -/
theorem fold_constructors (Y : G.Srt → C) (s : G.Srt) :
    T.fold (T.constructors Y (T.var Y)) s = 𝟙 _ :=
  (T.fold_unique _ (fun _ => 𝟙 _) (fun _ => Category.comp_id _) (fun _ => Category.comp_id _)
    (fun r => by simp [constructors, ctxMap_id]) s).symm

/-! ### Substitution, relabelling and flattening -/

/-- **Substitution** `σ^#`: replace each variable by the tree `σ` assigns to it. -/
def bind (σ : ∀ s, V s ⟶ T.obj W s) (s : G.Srt) : T.obj V s ⟶ T.obj W s :=
  T.fold (T.constructors W σ) s

/-- **Relabelling** `Syn(u)`: the variable leaves are relabelled, literals and operation symbols
are fixed. -/
def map (u : ∀ s, V s ⟶ W s) (s : G.Srt) : T.obj V s ⟶ T.obj W s :=
  T.bind (fun s => u s ≫ T.var W s) s

/-- **Flattening** `μ^Syn`: substitution of the inner tree at an outer variable leaf. -/
def join (Y : G.Srt → C) (s : G.Srt) : T.obj (T.obj Y) s ⟶ T.obj Y s :=
  T.bind (fun s => 𝟙 (T.obj Y s)) s

@[reassoc (attr := simp)]
theorem var_bind (σ : ∀ s, V s ⟶ T.obj W s) (s : G.Srt) : T.var V s ≫ T.bind σ s = σ s :=
  T.fold_var _ s

@[reassoc (attr := simp)]
theorem lit_bind (σ : ∀ s, V s ⟶ T.obj W s) (i : I) : T.lit V i ≫ T.bind σ _ = T.lit W i :=
  T.fold_lit _ i

@[reassoc (attr := simp)]
theorem node_bind (σ : ∀ s, V s ⟶ T.obj W s) (r : R) :
    T.node V r ≫ T.bind σ _ = ctxMap (T.bind σ) _ ≫ T.node W r :=
  T.fold_node _ r

/-- Substitution is the unique map with the three clauses. -/
theorem eq_bind (σ : ∀ s, V s ⟶ T.obj W s) (g : ∀ s, T.obj V s ⟶ T.obj W s)
    (hv : ∀ s, T.var V s ≫ g s = σ s) (hl : ∀ i, T.lit V i ≫ g _ = T.lit W i)
    (hn : ∀ r, T.node V r ≫ g _ = ctxMap g _ ≫ T.node W r) (s : G.Srt) : g s = T.bind σ s :=
  T.fold_unique (T.constructors W σ) g hv hl hn s

/-- Substituting variables for variables is the identity. -/
theorem bind_var (V : G.Srt → C) (s : G.Srt) : T.bind (T.var V) s = 𝟙 _ :=
  T.fold_constructors V s

/-- **Associativity of substitution.** -/
theorem bind_bind (σ : ∀ s, V s ⟶ T.obj W s) (τ : ∀ s, W s ⟶ T.obj U s) (s : G.Srt) :
    T.bind σ s ≫ T.bind τ s = T.bind (fun s => σ s ≫ T.bind τ s) s :=
  T.eq_bind _ (fun s => T.bind σ s ≫ T.bind τ s) (fun _ => by simp) (fun _ => by simp)
    (fun r => by rw [node_bind_assoc, node_bind, ctxMap_comp, Category.assoc]) s

@[reassoc (attr := simp)]
theorem var_map (u : ∀ s, V s ⟶ W s) (s : G.Srt) : T.var V s ≫ T.map u s = u s ≫ T.var W s :=
  T.var_bind _ s

@[reassoc (attr := simp)]
theorem lit_map (u : ∀ s, V s ⟶ W s) (i : I) : T.lit V i ≫ T.map u _ = T.lit W i :=
  T.lit_bind _ i

@[reassoc (attr := simp)]
theorem node_map (u : ∀ s, V s ⟶ W s) (r : R) :
    T.node V r ≫ T.map u _ = ctxMap (T.map u) _ ≫ T.node W r :=
  T.node_bind _ r

theorem map_id (V : G.Srt → C) (s : G.Srt) : T.map (fun s => 𝟙 (V s)) s = 𝟙 _ := by
  rw [map]; simp only [Category.id_comp]; exact T.bind_var V s

theorem map_comp (u : ∀ s, V s ⟶ W s) (u' : ∀ s, W s ⟶ U s) (s : G.Srt) :
    T.map (fun s => u s ≫ u' s) s = T.map u s ≫ T.map u' s := by
  simp only [map]
  rw [bind_bind]
  congr 1
  funext s
  simp

theorem map_bind (σ : ∀ s, V s ⟶ T.obj W s) (u : ∀ s, W s ⟶ U s) (s : G.Srt) :
    T.bind σ s ≫ T.map u s = T.bind (fun s => σ s ≫ T.map u s) s :=
  T.bind_bind _ _ s

theorem bind_map (u : ∀ s, V s ⟶ W s) (σ : ∀ s, W s ⟶ T.obj U s) (s : G.Srt) :
    T.map u s ≫ T.bind σ s = T.bind (fun s => u s ≫ σ s) s := by
  rw [map, bind_bind]
  congr 1
  funext s
  simp

/-- Substitution is relabelling followed by flattening. -/
theorem bind_eq_join_map (σ : ∀ s, V s ⟶ T.obj W s) (s : G.Srt) :
    T.bind σ s = T.map σ s ≫ T.join W s := by
  rw [join, bind_map]; simp

@[reassoc (attr := simp)]
theorem var_join (Y : G.Srt → C) (s : G.Srt) : T.var (T.obj Y) s ≫ T.join Y s = 𝟙 _ :=
  T.var_bind _ s

/-- The second unit law `μ ∘ Syn(η) = id`. -/
theorem map_var_join (Y : G.Srt → C) (s : G.Srt) : T.map (T.var Y) s ≫ T.join Y s = 𝟙 _ := by
  rw [join, bind_map]; simp only [Category.comp_id]; exact T.bind_var Y s

/-- Naturality of `μ`. -/
theorem join_natural (u : ∀ s, V s ⟶ W s) (s : G.Srt) :
    T.join V s ≫ T.map u s = T.map (T.map u) s ≫ T.join W s := by
  rw [join, map_bind, join, bind_map]; simp

/-- **Associativity** `μ ∘ μ = μ ∘ Syn(μ)`. -/
theorem join_join (Y : G.Srt → C) (s : G.Srt) :
    T.join (T.obj Y) s ≫ T.join Y s = T.map (T.join Y) s ≫ T.join Y s := by
  simp only [join]
  rw [bind_bind, bind_map]
  simp [join]

/-! ### The monad on families -/

/-- Relabelling as an endofunctor of families. -/
@[simps]
def functor : (G.Srt → C) ⥤ (G.Srt → C) where
  obj := T.obj
  map u := T.map u
  map_id V := funext (T.map_id V)
  map_comp u u' := funext (T.map_comp u u')

/-- **Proposition 40.4**: the finite trees form a monad on families, with unit the variable
insertion and multiplication the flattening. -/
@[simps!]
def monad : Monad (G.Srt → C) where
  toFunctor := T.functor
  η := { app := T.var, naturality := fun _ _ u => funext fun s => (T.var_map u s).symm }
  μ := { app := T.join, naturality := fun _ _ u => funext fun s => (T.join_natural u s).symm }
  assoc Y := funext fun s => (T.join_join Y s).symm
  left_unit Y := funext fun s => T.var_join Y s
  right_unit Y := funext fun s => T.map_var_join Y s

/-! ### Recursion with a parameter -/

section Parameter

variable {Γ : C}

/-- The values of a family of maps in context, at the premises of a node. -/
def pctx {X : G.Srt → C} (g : ∀ s, Γ ⊗ X s ⟶ Z s) (Δ : List G.Srt) : Γ ⊗ ctx X Δ ⟶ ctx Z Δ :=
  tuple Δ fun t v => (Γ ◁ v.proj) ≫ g t

@[reassoc (attr := simp)]
theorem pctx_proj {X : G.Srt → C} (g : ∀ s, Γ ⊗ X s ⟶ Z s) {Δ : List G.Srt} {t : G.Srt}
    (v : Var Δ t) : pctx g Δ ≫ v.proj = (Γ ◁ v.proj) ≫ g t :=
  tuple_proj _ v

@[reassoc (attr := simp)]
theorem whiskerLeft_lift_fst {X Y Y' : C} (g : X ⟶ Y) (f : Γ ⊗ Y ⟶ Y') :
    (Γ ◁ g) ≫ lift (fst _ _) f = lift (fst _ _) ((Γ ◁ g) ≫ f) := by
  rw [comp_lift, whiskerLeft_fst]

@[reassoc (attr := simp)]
theorem lift_fst_whiskerLeft {X Y Y' : C} (f : Γ ⊗ X ⟶ Y) (h : Y ⟶ Y') :
    lift (fst _ _) f ≫ (Γ ◁ h) = lift (fst _ _) (f ≫ h) :=
  lift_whiskerLeft _ _ _

theorem lift_fst_pctx {X Y : G.Srt → C} (k : ∀ s, Γ ⊗ X s ⟶ Y s) (g : ∀ s, Γ ⊗ Y s ⟶ Z s)
    (Δ : List G.Srt) :
    lift (fst _ _) (pctx k Δ) ≫ pctx g Δ = pctx (fun s => lift (fst _ _) (k s) ≫ g s) Δ :=
  ctx_hom_ext fun t v => by simp

/-- A recursion that does not use its parameter. -/
def _root_.EffectiveDomainTheory.ParamAlgebra.const (α : TreeAlgebra G Lit Y Z) :
    ParamAlgebra G Lit Γ Y Z :=
  ⟨fun s => snd _ _ ≫ α.var s, fun i => snd _ _ ≫ α.lit i, fun r => snd _ _ ≫ α.node r⟩

/-- **Change of parameter** along `h : Γ' → Γ`. -/
def _root_.EffectiveDomainTheory.ParamAlgebra.reindex {Γ' : C} (h : Γ' ⟶ Γ)
    (α : ParamAlgebra G Lit Γ Y Z) : ParamAlgebra G Lit Γ' Y Z :=
  ⟨fun s => (h ▷ _) ≫ α.var s, fun i => (h ▷ _) ≫ α.lit i, fun r => (h ▷ _) ≫ α.node r⟩

variable [MonoidalClosed C]

open MonoidalClosed in
/-- The recursion into the exponentials `Z_s^Γ`. -/
def curryAlgebra (α : ParamAlgebra G Lit Γ Y Z) :
    TreeAlgebra G Lit Y fun s => (ihom Γ).obj (Z s) where
  var s := curry (α.var s)
  lit i := curry (α.lit i)
  node r := curry (lift (fst _ _) (pctx (fun s => (ihom.ev Γ).app (Z s)) _) ≫ α.node r)

/-- **Tree recursion in the context `Γ`.** -/
def pfold (α : ParamAlgebra G Lit Γ Y Z) (s : G.Srt) : Γ ⊗ T.obj Y s ⟶ Z s :=
  MonoidalClosed.uncurry (T.fold (curryAlgebra α) s)

open MonoidalClosed in
private theorem uncurry_ctx (k : ∀ s, Y s ⟶ (ihom Γ).obj (Z s)) (Δ : List G.Srt) :
    (Γ ◁ ctxMap k Δ) ≫ pctx (fun s => (ihom.ev Γ).app (Z s)) Δ =
      pctx (fun s => uncurry (k s)) Δ :=
  ctx_hom_ext fun t v => by
    simp only [Category.assoc, pctx_proj, ← MonoidalCategory.whiskerLeft_comp_assoc,
      ctxMap_proj, uncurry_eq]

@[reassoc (attr := simp)]
theorem pfold_var (α : ParamAlgebra G Lit Γ Y Z) (s : G.Srt) :
    (Γ ◁ T.var Y s) ≫ T.pfold α s = α.var s := by
  rw [pfold, ← MonoidalClosed.uncurry_natural_left, fold_var]
  exact MonoidalClosed.uncurry_curry (α.var s)

@[reassoc (attr := simp)]
theorem pfold_lit (α : ParamAlgebra G Lit Γ Y Z) (i : I) :
    (Γ ◁ T.lit Y i) ≫ T.pfold α _ = α.lit i := by
  rw [pfold, ← MonoidalClosed.uncurry_natural_left, fold_lit]
  exact MonoidalClosed.uncurry_curry (α.lit i)

@[reassoc]
theorem pfold_node (α : ParamAlgebra G Lit Γ Y Z) (r : R) :
    (Γ ◁ T.node Y r) ≫ T.pfold α _ = lift (fst _ _) (pctx (T.pfold α) _) ≫ α.node r := by
  rw [pfold, ← MonoidalClosed.uncurry_natural_left, fold_node,
    MonoidalClosed.uncurry_natural_left]
  change (Γ ◁ ctxMap (T.fold (curryAlgebra α)) _) ≫ MonoidalClosed.uncurry
    (MonoidalClosed.curry _) = _
  rw [MonoidalClosed.uncurry_curry, ← Category.assoc, comp_lift, whiskerLeft_fst,
    uncurry_ctx]
  rfl

/-- **Uniqueness of recursion in context.** -/
theorem pfold_unique (α : ParamAlgebra G Lit Γ Y Z) (g : ∀ s, Γ ⊗ T.obj Y s ⟶ Z s)
    (hv : ∀ s, (Γ ◁ T.var Y s) ≫ g s = α.var s) (hl : ∀ i, (Γ ◁ T.lit Y i) ≫ g _ = α.lit i)
    (hn : ∀ r, (Γ ◁ T.node Y r) ≫ g _ = lift (fst _ _) (pctx g _) ≫ α.node r) (s : G.Srt) :
    g s = T.pfold α s := by
  have k := T.fold_unique (curryAlgebra α) (fun s => MonoidalClosed.curry (g s))
    (fun s => by rw [← MonoidalClosed.curry_natural_left, hv]; rfl)
    (fun i => by rw [← MonoidalClosed.curry_natural_left, hl]; rfl)
    (fun r => by
      rw [← MonoidalClosed.curry_natural_left, hn]
      change _ = _ ≫ MonoidalClosed.curry _
      rw [← MonoidalClosed.curry_natural_left, ← Category.assoc, comp_lift, whiskerLeft_fst,
        uncurry_ctx]
      simp only [MonoidalClosed.uncurry_curry]) s
  rw [pfold, ← k, MonoidalClosed.uncurry_curry]

theorem pfold_ext (α : ParamAlgebra G Lit Γ Y Z) {g h : ∀ s, Γ ⊗ T.obj Y s ⟶ Z s}
    (gv : ∀ s, (Γ ◁ T.var Y s) ≫ g s = α.var s) (gl : ∀ i, (Γ ◁ T.lit Y i) ≫ g _ = α.lit i)
    (gn : ∀ r, (Γ ◁ T.node Y r) ≫ g _ = lift (fst _ _) (pctx g _) ≫ α.node r)
    (hv : ∀ s, (Γ ◁ T.var Y s) ≫ h s = α.var s) (hl : ∀ i, (Γ ◁ T.lit Y i) ≫ h _ = α.lit i)
    (hn : ∀ r, (Γ ◁ T.node Y r) ≫ h _ = lift (fst _ _) (pctx h _) ≫ α.node r) (s : G.Srt) :
    g s = h s :=
  (T.pfold_unique α g gv gl gn s).trans (T.pfold_unique α h hv hl hn s).symm

/-- A recursion that does not use its parameter is the recursion after the projection. -/
theorem pfold_const (α : TreeAlgebra G Lit Y Z) (s : G.Srt) :
    T.pfold (ParamAlgebra.const (Γ := Γ) α) s = snd _ _ ≫ T.fold α s := by
  refine (T.pfold_unique _ (fun s => snd _ _ ≫ T.fold α s) (fun s => ?_) (fun i => ?_)
    (fun r => ?_) s).symm
  · rw [whiskerLeft_snd_assoc, fold_var]; rfl
  · rw [whiskerLeft_snd_assoc, fold_lit]; rfl
  · change _ = _ ≫ snd _ _ ≫ α.node r
    rw [whiskerLeft_snd_assoc, fold_node, lift_snd_assoc, ← Category.assoc]
    congr 1
    exact ctx_hom_ext fun t v => by simp

/-- **Change of parameter**: recursion in context commutes with reindexing along `Γ' → Γ`. -/
theorem pfold_reindex {Γ' : C} (h : Γ' ⟶ Γ) (α : ParamAlgebra G Lit Γ Y Z) (s : G.Srt) :
    (h ▷ T.obj Y s) ≫ T.pfold α s = T.pfold (α.reindex h) s := by
  refine T.pfold_unique _ (fun s => (h ▷ T.obj Y s) ≫ T.pfold α s) (fun s => ?_) (fun i => ?_)
    (fun r => ?_) s
  · rw [whisker_exchange_assoc, pfold_var]; rfl
  · rw [whisker_exchange_assoc, pfold_lit]; rfl
  · rw [whisker_exchange_assoc, pfold_node]
    change _ = _ ≫ (h ▷ _) ≫ α.node r
    rw [← Category.assoc, ← Category.assoc]
    congr 1
    refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
    simp only [Category.assoc, lift_snd, whiskerRight_snd]
    exact ctx_hom_ext fun t v => by
      simp only [Category.assoc, pctx_proj]
      rw [whisker_exchange_assoc]

/-- **Substitution in context**: `σ : Γ × V → Syn(W)` extended to trees. -/
def pbind (σ : ∀ s, Γ ⊗ V s ⟶ T.obj W s) (s : G.Srt) : Γ ⊗ T.obj V s ⟶ T.obj W s :=
  T.pfold ⟨σ, fun i => snd _ _ ≫ T.lit W i, fun r => snd _ _ ≫ T.node W r⟩ s

@[reassoc (attr := simp)]
theorem var_pbind (σ : ∀ s, Γ ⊗ V s ⟶ T.obj W s) (s : G.Srt) :
    (Γ ◁ T.var V s) ≫ T.pbind σ s = σ s :=
  T.pfold_var _ s

@[reassoc (attr := simp)]
theorem lit_pbind (σ : ∀ s, Γ ⊗ V s ⟶ T.obj W s) (i : I) :
    (Γ ◁ T.lit V i) ≫ T.pbind σ _ = snd _ _ ≫ T.lit W i :=
  T.pfold_lit _ i

@[reassoc]
theorem node_pbind (σ : ∀ s, Γ ⊗ V s ⟶ T.obj W s) (r : R) :
    (Γ ◁ T.node V r) ≫ T.pbind σ _ = pctx (T.pbind σ) _ ≫ T.node W r := by
  rw [pbind, pfold_node, lift_snd_assoc]; rfl

/-- **Change of parameter** for substitution in context. -/
theorem pbind_reindex {Γ' : C} (h : Γ' ⟶ Γ) (σ : ∀ s, Γ ⊗ V s ⟶ T.obj W s) (s : G.Srt) :
    (h ▷ T.obj V s) ≫ T.pbind σ s = T.pbind (fun s => (h ▷ V s) ≫ σ s) s := by
  rw [pbind, pfold_reindex, pbind]
  congr 1
  simp only [ParamAlgebra.reindex, whiskerRight_snd_assoc]

/-- Substitution in context is the unique map with the three clauses. -/
theorem eq_pbind (σ : ∀ s, Γ ⊗ V s ⟶ T.obj W s) (g : ∀ s, Γ ⊗ T.obj V s ⟶ T.obj W s)
    (hv : ∀ s, (Γ ◁ T.var V s) ≫ g s = σ s)
    (hl : ∀ i, (Γ ◁ T.lit V i) ≫ g _ = snd _ _ ≫ T.lit W i)
    (hn : ∀ r, (Γ ◁ T.node V r) ≫ g _ = pctx g _ ≫ T.node W r) (s : G.Srt) :
    g s = T.pbind σ s :=
  T.pfold_unique _ g hv hl (fun r => by rw [hn, lift_snd_assoc]) s

/-- Substituting variables for variables in context is the projection. -/
theorem pbind_var (V : G.Srt → C) (s : G.Srt) :
    T.pbind (fun s => snd Γ (V s) ≫ T.var V s) s = snd _ _ :=
  (T.eq_pbind _ (fun s => snd _ _) (fun s => whiskerLeft_snd _ _)
    (fun i => whiskerLeft_snd _ _) (fun r => by
      rw [whiskerLeft_snd]
      congr 1
      exact (ctx_hom_ext fun t v => by simp)) s).symm

/-- **Associativity of substitution in context.** -/
theorem pbind_pbind (σ : ∀ s, Γ ⊗ V s ⟶ T.obj W s) (τ : ∀ s, Γ ⊗ W s ⟶ T.obj U s)
    (s : G.Srt) :
    lift (fst _ _) (T.pbind σ s) ≫ T.pbind τ s =
      T.pbind (fun s => lift (fst _ _) (σ s) ≫ T.pbind τ s) s := by
  refine T.eq_pbind _ (fun s => lift (fst _ _) (T.pbind σ s) ≫ T.pbind τ s) (fun s => ?_)
    (fun i => ?_) (fun r => ?_) s
  · rw [whiskerLeft_lift_fst_assoc, var_pbind]
  · rw [whiskerLeft_lift_fst_assoc, lit_pbind]
    rw [show lift (fst Γ (Lit i)) (snd _ _ ≫ T.lit W i) = (Γ ◁ T.lit W i) by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp, lit_pbind]
  · rw [whiskerLeft_lift_fst_assoc, node_pbind]
    rw [show lift (fst _ _) (pctx (T.pbind σ) _ ≫ T.node W r) = lift (fst _ _)
        (pctx (T.pbind σ) _) ≫ (Γ ◁ T.node W r) by rw [lift_fst_whiskerLeft]]
    rw [Category.assoc, node_pbind, ← Category.assoc, lift_fst_pctx]

end Parameter

end TermAlgebra

end EffectiveDomainTheory
