import Mathlib.CategoryTheory.Monad.Basic
import EffectiveDomainTheory.DomainTheory.LiftOrder

/-!
# Terms over a displayed family of sorts (Proposition 40.3)

Section 40.2: "We regard a sorted family as a displayed carrier `V → S`. A tracked family map is a
map over `S` with one tracker on the supplied sorted names. The name of an operation supplies its
sorting data and the selected implementation." Here the sorts, the constructor names and their
argument positions are objects of the category, so that one arrow serves all constructor names.

* `TermSignature B`: an object `Op` of constructor names, an object `Pos → Op` of argument
  positions, the sort of each position and the sort of each constructor, over the object `B` of
  sorts. `children r` is the object of the argument positions of the constructors `r : T → Op`.
* `Alg S Λ Z`: an algebra on the family `Z → B`: the literals `Λ → Z`, and an operation which takes
  a constructor `r : T → Op` and a tuple `children r → Z` of the right sorts to an element
  `T → Z`, naturally in the stage `T`. `IsHom` is a map of families which respects both.
* `Terms S Λ`: the free algebras: for each family `Y` an algebra `Syn(Y)` with the insertion
  `Y → Syn(Y)`, and tree recursion with its uniqueness.
* `Terms.monad`: **the term monad on families**, that is on the slice over `B`, with relabelling
  `map`, insertion `var` and flattening `join`. `bind` is substitution.
* `Terms.eval A v = α_A ∘ Syn(v)` for an algebra `A` (`eval_eq_map_interp`). `var_interp` and
  `join_interp` are the algebra equations (40.2), `eval_bind` is the substitution equation (40.3),
  and `eval_hom` carries evaluation along a map of algebras.
* `Terms.relabel`: the change of the literal leaves along `Λ → Λ'`, used for common labels.
* **Parameter contexts.** `Alg.power Γ` is the algebra of the `Γ`-indexed families, and
  `Terms.peval A v : Γ × Syn(Y) → Z` is recursion in the context `Γ`, with its clauses, its
  uniqueness, substitution (`peval_pbind`) and change of parameter (`peval_reindex`).
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe v u

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory

variable {C : Type u} [Category.{v} C] [HasPullbacks C]

/-- A finitary many-sorted signature over the object `B` of sorts: constructor names, their
argument positions, the sorts of the positions and the sort of a constructor. -/
structure TermSignature (B : C) where
  /-- The constructor names. -/
  Op : C
  /-- The argument positions. -/
  Pos : C
  /-- The constructor of a position. -/
  ar : Pos ⟶ Op
  /-- The sort of a position. -/
  srt : Pos ⟶ B
  /-- The sort of a constructor. -/
  cod : Op ⟶ B

namespace TermSignature

variable {B : C} (S : TermSignature B) {T T' T'' : C}

/-- The argument positions of the constructors `r`. -/
abbrev children (r : T ⟶ S.Op) : C := pullback r S.ar

/-- The sorts of the argument positions of `r`. -/
def childSort (r : T ⟶ S.Op) : S.children r ⟶ B := pullback.snd r S.ar ≫ S.srt

/-- Change of stage on argument positions. -/
def childMap (e : T' ⟶ T) {r : T ⟶ S.Op} {r' : T' ⟶ S.Op} (h : r' = e ≫ r) :
    S.children r' ⟶ S.children r :=
  pullback.lift (pullback.fst _ _ ≫ e) (pullback.snd _ _) (by
    rw [Category.assoc, ← h, pullback.condition])

@[reassoc (attr := simp)]
theorem childMap_fst (e : T' ⟶ T) {r : T ⟶ S.Op} {r' : T' ⟶ S.Op} (h : r' = e ≫ r) :
    S.childMap e h ≫ pullback.fst _ _ = pullback.fst _ _ ≫ e := pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem childMap_snd (e : T' ⟶ T) {r : T ⟶ S.Op} {r' : T' ⟶ S.Op} (h : r' = e ≫ r) :
    S.childMap e h ≫ pullback.snd _ _ = pullback.snd _ _ := pullback.lift_snd _ _ _

@[reassoc (attr := simp)]
theorem childMap_sort (e : T' ⟶ T) {r : T ⟶ S.Op} {r' : T' ⟶ S.Op} (h : r' = e ≫ r) :
    S.childMap e h ≫ S.childSort r = S.childSort r' := by
  rw [childSort, childMap_snd_assoc, childSort]

@[reassoc]
theorem childMap_comp (e : T' ⟶ T) (e' : T'' ⟶ T') {r : T ⟶ S.Op} {r' : T' ⟶ S.Op}
    {r'' : T'' ⟶ S.Op} (h : r' = e ≫ r) (h' : r'' = e' ≫ r') (h'' : r'' = (e' ≫ e) ≫ r) :
    S.childMap e' h' ≫ S.childMap e h = S.childMap (e' ≫ e) h'' :=
  pullback.hom_ext (by simp) (by simp)

theorem childMap_id {r r' : T ⟶ S.Op} (h : r' = 𝟙 T ≫ r) (e : r' = r) :
    S.childMap (𝟙 T) h = eqToHom (by rw [e]) := by
  subst e
  exact pullback.hom_ext (by simp) (by simp)

/-- The positions at a new stage are the pullback of the positions. -/
theorem childMap_isPullback (e : T' ⟶ T) {r : T ⟶ S.Op} {r' : T' ⟶ S.Op} (h : r' = e ≫ r) :
    IsPullback (S.childMap e h) (pullback.fst r' S.ar) (pullback.fst r S.ar) e := by
  refine IsPullback.of_right (h₁₂ := pullback.snd r S.ar) (h₂₂ := r) (v₁₃ := S.ar) ?_
    (S.childMap_fst e h) (IsPullback.of_hasPullback r S.ar).flip
  rw [childMap_snd, ← h]
  exact (IsPullback.of_hasPullback r' S.ar).flip

end TermSignature

open TermSignature

section Algebras

variable {B : C} (S : TermSignature B) (Λ : Over B) {T T' : C}

/-- An algebra on a family `Z` over the sorts: the literals, and an operation on constructors and
tuples of arguments of the right sorts, natural in the stage. -/
structure Alg (Z : Over B) where
  /-- The literals. -/
  lit : Λ ⟶ Z
  /-- The constructor nodes. -/
  node : ∀ {T : C} (r : T ⟶ S.Op) (z : S.children r ⟶ Z.left), z ≫ Z.hom = S.childSort r →
    (T ⟶ Z.left)
  node_sort : ∀ {T : C} (r : T ⟶ S.Op) (z : S.children r ⟶ Z.left) (h : z ≫ Z.hom = S.childSort r),
    node r z h ≫ Z.hom = r ≫ S.cod
  node_comp : ∀ {T T' : C} (e : T' ⟶ T) (r : T ⟶ S.Op) (r' : T' ⟶ S.Op) (hr : r' = e ≫ r)
    (z : S.children r ⟶ Z.left) (h : z ≫ Z.hom = S.childSort r)
    (h' : (S.childMap e hr ≫ z) ≫ Z.hom = S.childSort r'),
    e ≫ node r z h = node r' (S.childMap e hr ≫ z) h'

variable {S Λ} {Y Z Z' Z'' : Over B}

theorem Alg.node_congr (A : Alg S Λ Z) {r : T ⟶ S.Op} {z z' : S.children r ⟶ Z.left}
    (e : z = z') (h : z ≫ Z.hom = S.childSort r) (h' : z' ≫ Z.hom = S.childSort r) :
    A.node r z h = A.node r z' h' := by subst e; rfl

omit [HasPullbacks C] in
theorem sort_comp (f : Z ⟶ Z') {T : C} {b : T ⟶ B} {z : T ⟶ Z.left} (h : z ≫ Z.hom = b) :
    (z ≫ f.left) ≫ Z'.hom = b := by rw [Category.assoc, Over.w f, h]

/-- A map of families is a map of algebras when it respects literals and nodes. -/
structure IsHom (A : Alg S Λ Z) (A' : Alg S Λ Z') (f : Z ⟶ Z') : Prop where
  lit : A.lit ≫ f = A'.lit
  node : ∀ {T : C} (r : T ⟶ S.Op) (z : S.children r ⟶ Z.left) (h : z ≫ Z.hom = S.childSort r),
    A.node r z h ≫ f.left = A'.node r (z ≫ f.left) (sort_comp f h)

theorem IsHom.id (A : Alg S Λ Z) : IsHom A A (𝟙 Z) where
  lit := Category.comp_id _
  node _ z _ := (Category.comp_id _).trans (A.node_congr (Category.comp_id z).symm _ _)

theorem IsHom.comp {A : Alg S Λ Z} {A' : Alg S Λ Z'} {A'' : Alg S Λ Z''} {f : Z ⟶ Z'}
    {g : Z' ⟶ Z''} (hf : IsHom A A' f) (hg : IsHom A' A'' g) : IsHom A A'' (f ≫ g) where
  lit := by rw [← Category.assoc, hf.lit, hg.lit]
  node r z h := by
    refine (Category.assoc ..).symm.trans ?_
    rw [hf.node, hg.node]
    exact A''.node_congr (Category.assoc ..) _ _

/-- The literals of an algebra may be relabelled. -/
def Alg.relabel {Λ' : Over B} (g : Λ ⟶ Λ') (A : Alg S Λ' Z) : Alg S Λ Z where
  lit := g ≫ A.lit
  node := A.node
  node_sort := A.node_sort
  node_comp := A.node_comp

theorem IsHom.relabel {Λ' : Over B} (g : Λ ⟶ Λ') {A : Alg S Λ' Z} {A' : Alg S Λ' Z'} {f : Z ⟶ Z'}
    (hf : IsHom A A' f) : IsHom (A.relabel g) (A'.relabel g) f where
  lit := (Category.assoc ..).trans (congrArg (g ≫ ·) hf.lit)
  node := hf.node

variable (S Λ) in
/-- **The families of terms**: the free algebras, with tree recursion and its uniqueness. -/
structure Terms where
  /-- The family of terms with variable leaves in a family. -/
  obj : Over B → Over B
  /-- Literal leaves and constructor nodes. -/
  alg : ∀ Y, Alg S Λ (obj Y)
  /-- Variable leaves. -/
  var : ∀ Y, Y ⟶ obj Y
  /-- Tree recursion. -/
  fold : ∀ {Y Z : Over B}, Alg S Λ Z → (Y ⟶ Z) → (obj Y ⟶ Z)
  fold_hom : ∀ {Y Z : Over B} (A : Alg S Λ Z) (φ : Y ⟶ Z), IsHom (alg Y) A (fold A φ)
  var_fold : ∀ {Y Z : Over B} (A : Alg S Λ Z) (φ : Y ⟶ Z), var Y ≫ fold A φ = φ
  fold_unique : ∀ {Y Z : Over B} (A : Alg S Λ Z) (φ : Y ⟶ Z) (g : obj Y ⟶ Z),
    IsHom (alg Y) A g → var Y ≫ g = φ → g = fold A φ

end Algebras

namespace Terms

attribute [reassoc (attr := simp)] Terms.var_fold

variable {B : C} {S : TermSignature B} {Λ : Over B} (𝕋 : Terms S Λ)
variable {U V W Y Z Z' : Over B}

theorem hom_ext {A : Alg S Λ Z} {g h : 𝕋.obj Y ⟶ Z} (hg : IsHom (𝕋.alg Y) A g)
    (hh : IsHom (𝕋.alg Y) A h) (e : 𝕋.var Y ≫ g = 𝕋.var Y ≫ h) : g = h :=
  (𝕋.fold_unique A _ g hg e).trans (𝕋.fold_unique A _ h hh rfl).symm

theorem fold_var (Y : Over B) : 𝕋.fold (𝕋.alg Y) (𝕋.var Y) = 𝟙 _ :=
  (𝕋.fold_unique _ _ _ (IsHom.id _) (Category.comp_id _)).symm

/-- Recursion followed by a map of algebras is recursion. -/
@[reassoc]
theorem fold_comp {A : Alg S Λ Z} {A' : Alg S Λ Z'} {q : Z ⟶ Z'} (hq : IsHom A A' q)
    (φ : Y ⟶ Z) : 𝕋.fold A φ ≫ q = 𝕋.fold A' (φ ≫ q) :=
  𝕋.fold_unique _ _ _ ((𝕋.fold_hom A φ).comp hq) (by rw [var_fold_assoc])

/-! ### Substitution and the monad -/

/-- Substitution `σ^#`. -/
def bind (σ : V ⟶ 𝕋.obj W) : 𝕋.obj V ⟶ 𝕋.obj W := 𝕋.fold (𝕋.alg W) σ

/-- Relabelling `Syn(u)`. -/
def map (u : V ⟶ W) : 𝕋.obj V ⟶ 𝕋.obj W := 𝕋.bind (u ≫ 𝕋.var W)

/-- Flattening `μ : Syn(Syn(Y)) → Syn(Y)`. -/
def join (Y : Over B) : 𝕋.obj (𝕋.obj Y) ⟶ 𝕋.obj Y := 𝕋.bind (𝟙 _)

theorem bind_hom (σ : V ⟶ 𝕋.obj W) : IsHom (𝕋.alg V) (𝕋.alg W) (𝕋.bind σ) := 𝕋.fold_hom _ _

theorem map_hom (u : V ⟶ W) : IsHom (𝕋.alg V) (𝕋.alg W) (𝕋.map u) := 𝕋.fold_hom _ _

@[reassoc (attr := simp)]
theorem var_bind (σ : V ⟶ 𝕋.obj W) : 𝕋.var V ≫ 𝕋.bind σ = σ := 𝕋.var_fold _ _

@[reassoc (attr := simp)]
theorem var_map (u : V ⟶ W) : 𝕋.var V ≫ 𝕋.map u = u ≫ 𝕋.var W := 𝕋.var_fold _ _

theorem bind_var (V : Over B) : 𝕋.bind (𝕋.var V) = 𝟙 _ := 𝕋.fold_var V

/-- Substitution is associative. -/
@[reassoc]
theorem bind_bind (σ : U ⟶ 𝕋.obj V) (τ : V ⟶ 𝕋.obj W) :
    𝕋.bind σ ≫ 𝕋.bind τ = 𝕋.bind (σ ≫ 𝕋.bind τ) := 𝕋.fold_comp (𝕋.bind_hom τ) σ

@[reassoc]
theorem map_bind (u : U ⟶ V) (τ : V ⟶ 𝕋.obj W) : 𝕋.map u ≫ 𝕋.bind τ = 𝕋.bind (u ≫ τ) := by
  rw [map, bind_bind, Category.assoc, var_bind]

/-- `σ^# = μ ∘ Syn(σ)`. -/
theorem bind_eq_map_join (σ : V ⟶ 𝕋.obj W) : 𝕋.bind σ = 𝕋.map σ ≫ 𝕋.join W := by
  rw [join, map_bind, Category.comp_id]

theorem map_id (V : Over B) : 𝕋.map (𝟙 V) = 𝟙 _ := by rw [map, Category.id_comp, bind_var]

theorem map_comp (u : U ⟶ V) (w : V ⟶ W) : 𝕋.map (u ≫ w) = 𝕋.map u ≫ 𝕋.map w := by
  rw [map, map, map, bind_bind, Category.assoc, Category.assoc, var_bind]

/-- **Proposition 40.3: the term monad on families**, that is on the slice over the sorts. -/
def monad : Monad (Over B) where
  obj := 𝕋.obj
  map := 𝕋.map
  map_id := 𝕋.map_id
  map_comp := 𝕋.map_comp
  η := { app := 𝕋.var, naturality := fun _ _ u => (𝕋.var_map u).symm }
  μ :=
    { app := 𝕋.join
      naturality := fun U V u => by
        change 𝕋.map (𝕋.map u) ≫ 𝕋.join V = 𝕋.join U ≫ 𝕋.map u
        rw [← bind_eq_map_join, join, map, bind_bind, Category.id_comp] }
  assoc Y := by
    change 𝕋.map (𝕋.join Y) ≫ 𝕋.join Y = 𝕋.join (𝕋.obj Y) ≫ 𝕋.join Y
    rw [← bind_eq_map_join, join, join, bind_bind, Category.id_comp]
  left_unit Y := by
    change 𝕋.var (𝕋.obj Y) ≫ 𝕋.join Y = 𝟙 _
    rw [join, var_bind]
  right_unit Y := by
    change 𝕋.map (𝕋.var Y) ≫ 𝕋.join Y = 𝟙 _
    rw [← bind_eq_map_join, bind_var]

/-! ### Evaluation in an algebra -/

/-- `α_A : Syn(Z) → Z`, the interpretation of terms in an algebra. -/
def interp (A : Alg S Λ Z) : 𝕋.obj Z ⟶ Z := 𝕋.fold A (𝟙 Z)

/-- Evaluation of terms in an environment `v : V → Z`. -/
def eval (A : Alg S Λ Z) (v : V ⟶ Z) : 𝕋.obj V ⟶ Z := 𝕋.fold A v

theorem eval_isHom (A : Alg S Λ Z) (v : V ⟶ Z) : IsHom (𝕋.alg V) A (𝕋.eval A v) := 𝕋.fold_hom _ _

@[reassoc (attr := simp)]
theorem var_eval (A : Alg S Λ Z) (v : V ⟶ Z) : 𝕋.var V ≫ 𝕋.eval A v = v := 𝕋.var_fold _ _

@[reassoc]
theorem map_eval (A : Alg S Λ Z) (u : U ⟶ V) (v : V ⟶ Z) :
    𝕋.map u ≫ 𝕋.eval A v = 𝕋.eval A (u ≫ v) := by
  rw [map, bind, eval, 𝕋.fold_comp (𝕋.fold_hom A v), Category.assoc, var_fold, eval]

/-- `eval_v = α_A ∘ Syn(v)`. -/
theorem eval_eq_map_interp (A : Alg S Λ Z) (v : V ⟶ Z) : 𝕋.eval A v = 𝕋.map v ≫ 𝕋.interp A := by
  change _ = 𝕋.map v ≫ 𝕋.eval A (𝟙 Z)
  rw [map_eval, Category.comp_id]

/-- **(40.2), the unit equation** `α ∘ η = id`. -/
theorem var_interp (A : Alg S Λ Z) : 𝕋.var Z ≫ 𝕋.interp A = 𝟙 Z := 𝕋.var_fold _ _

/-- **(40.3), the substitution equation** `eval_v σ^# = eval_{eval_v σ}`. -/
@[reassoc]
theorem eval_bind (A : Alg S Λ Z) (σ : V ⟶ 𝕋.obj W) (v : W ⟶ Z) :
    𝕋.bind σ ≫ 𝕋.eval A v = 𝕋.eval A (σ ≫ 𝕋.eval A v) := 𝕋.fold_comp (𝕋.fold_hom A v) σ

/-- **(40.2), the multiplication equation** `α ∘ μ = α ∘ Syn(α)`. -/
theorem join_interp (A : Alg S Λ Z) :
    𝕋.join Z ≫ 𝕋.interp A = 𝕋.map (𝕋.interp A) ≫ 𝕋.interp A := by
  rw [← eval_eq_map_interp]
  change 𝕋.bind (𝟙 _) ≫ 𝕋.eval A (𝟙 Z) = _
  rw [eval_bind, Category.id_comp]
  rfl

/-- An algebra of the signature is an algebra of the term monad. -/
def toMonadAlgebra (A : Alg S Λ Z) : 𝕋.monad.Algebra where
  A := Z
  a := 𝕋.interp A
  unit := 𝕋.var_interp A
  assoc := 𝕋.join_interp A

/-- Evaluation is carried along maps of algebras. -/
@[reassoc]
theorem eval_hom {A : Alg S Λ Z} {A' : Alg S Λ Z'} {q : Z ⟶ Z'} (hq : IsHom A A' q)
    (v : V ⟶ Z) : 𝕋.eval A v ≫ q = 𝕋.eval A' (v ≫ q) := 𝕋.fold_comp hq v

/-! ### Relabelling the literals -/

section Relabel

variable {Λ' Λ'' : Over B} (𝕋' : Terms S Λ') (𝕋'' : Terms S Λ'')

/-- The projection `R_V` which replaces the literal labels along `g : Λ → Λ'`. -/
def relabel (g : Λ ⟶ Λ') (V : Over B) : 𝕋.obj V ⟶ 𝕋'.obj V :=
  𝕋.fold ((𝕋'.alg V).relabel g) (𝕋'.var V)

@[reassoc (attr := simp)]
theorem var_relabel (g : Λ ⟶ Λ') (V : Over B) : 𝕋.var V ≫ 𝕋.relabel 𝕋' g V = 𝕋'.var V :=
  𝕋.var_fold _ _

/-- Evaluation after the change of labels is evaluation with the relabelled literals. -/
@[reassoc]
theorem relabel_eval (g : Λ ⟶ Λ') (A : Alg S Λ' Z) (v : V ⟶ Z) :
    𝕋.relabel 𝕋' g V ≫ 𝕋'.eval A v = 𝕋.eval (A.relabel g) v := by
  refine (𝕋.fold_comp ((𝕋'.fold_hom A v).relabel g) _).trans ?_
  rw [var_fold]
  rfl

/-- The change of labels commutes with substitution. -/
theorem bind_relabel (g : Λ ⟶ Λ') (σ : V ⟶ 𝕋.obj W) :
    𝕋.bind σ ≫ 𝕋.relabel 𝕋' g W = 𝕋.relabel 𝕋' g V ≫ 𝕋'.bind (σ ≫ 𝕋.relabel 𝕋' g W) := by
  rw [bind, relabel, 𝕋.fold_comp (𝕋.fold_hom _ _)]
  exact (𝕋.relabel_eval 𝕋' g (𝕋'.alg W) _).symm

theorem relabel_id (V : Over B) : 𝕋.relabel 𝕋 (𝟙 Λ) V = 𝟙 _ := by
  have h : IsHom (𝕋.alg V) ((𝕋.alg V).relabel (𝟙 Λ)) (𝟙 (𝕋.obj V)) :=
    ⟨(Category.comp_id _).trans (Category.id_comp _).symm, (IsHom.id (𝕋.alg V)).node⟩
  exact (𝕋.fold_unique _ _ _ h (Category.comp_id _)).symm

theorem relabel_comp (g : Λ ⟶ Λ') (g' : Λ' ⟶ Λ'') (V : Over B) :
    𝕋.relabel 𝕋' g V ≫ 𝕋'.relabel 𝕋'' g' V = 𝕋.relabel 𝕋'' (g ≫ g') V := by
  refine 𝕋.fold_unique _ _ _ ?_ (by rw [var_relabel_assoc, var_relabel])
  have h := (𝕋.fold_hom ((𝕋'.alg V).relabel g) (𝕋'.var V)).comp
    ((𝕋'.fold_hom ((𝕋''.alg V).relabel g') (𝕋''.var V)).relabel g)
  exact ⟨h.lit.trans (Category.assoc ..).symm, h.node⟩

end Relabel

/-- Two choices of the term families are isomorphic, by relabelling along the identity. -/
def uniqueIso (𝕋' : Terms S Λ) (V : Over B) : 𝕋.obj V ≅ 𝕋'.obj V where
  hom := 𝕋.relabel 𝕋' (𝟙 Λ) V
  inv := 𝕋'.relabel 𝕋 (𝟙 Λ) V
  hom_inv_id := by rw [relabel_comp, Category.comp_id, relabel_id]
  inv_hom_id := by rw [relabel_comp, Category.comp_id, relabel_id]

/-! ### Arbitrary families of literals -/

section Literals

variable {Λ₀ : Over B} (𝕋₀ : Terms S Λ₀) (h₀ : IsInitial Λ₀) [HasBinaryCoproducts (Over B)]

/-- The algebra with other literals. -/
def _root_.EffectiveDomainTheory.Alg.withLit {Λ Λ' Z : Over B} (A : Alg S Λ Z) (g : Λ' ⟶ Z) :
    Alg S Λ' Z := { A with lit := g }

variable (Λ) in
/-- **The terms with an arbitrary family of literals**, from the terms without literals: a literal
is a leaf of `Y ⨿ Λ`, and recursion interprets it by the algebra. -/
def withLiterals : Terms S Λ where
  obj Y := 𝕋₀.obj (Y ⨿ Λ)
  alg Y := (𝕋₀.alg (Y ⨿ Λ)).withLit (coprod.inr ≫ 𝕋₀.var _)
  var Y := coprod.inl ≫ 𝕋₀.var _
  fold A φ := 𝕋₀.fold (A.withLit (h₀.to _)) (coprod.desc φ A.lit)
  fold_hom A φ :=
    { lit := by
        change (coprod.inr ≫ 𝕋₀.var _) ≫ _ = A.lit
        rw [Category.assoc, var_fold, coprod.inr_desc]
      node := (𝕋₀.fold_hom (A.withLit (h₀.to _)) (coprod.desc φ A.lit)).node }
  var_fold A φ := by rw [Category.assoc, var_fold, coprod.inl_desc]
  fold_unique {Y Z} A φ g hg e := by
    refine 𝕋₀.fold_unique _ _ _ ⟨h₀.hom_ext _ _, hg.node⟩ (coprod.hom_ext ?_ ?_)
    · rw [← Category.assoc, e, coprod.inl_desc]
    · rw [coprod.inr_desc, ← Category.assoc]
      exact hg.lit

end Literals

end Terms

/-! ## Parameter contexts -/

section Contexts

variable [CartesianMonoidalCategory C] {B : C} {S : TermSignature B} {Λ : Over B}
variable (Γ : C) {Γ' T : C} {U V W Y Z Z' : Over B}

/-- The family `Γ × V` over the sorts of `V`. -/
abbrev inContext (V : Over B) : Over B := Over.mk (snd Γ V.left ≫ V.hom)

/-- The projection `Γ × V → V`. -/
def contextProj (V : Over B) : inContext Γ V ⟶ V := Over.homMk (snd Γ V.left)

/-- A map in the context `Γ`, together with the parameter. -/
def withContext {Γ : C} (f : inContext Γ V ⟶ W) : inContext Γ V ⟶ inContext Γ W :=
  Over.homMk (lift (fst Γ V.left) f.left) (by
    change _ ≫ snd Γ W.left ≫ W.hom = _
    rw [lift_snd_assoc]
    exact Over.w f)

/-- The change of parameter. -/
def reindexContext {Γ : C} (h : Γ' ⟶ Γ) (V : Over B) : inContext Γ' V ⟶ inContext Γ V :=
  Over.homMk (h ▷ V.left) (by
    change _ ≫ snd Γ V.left ≫ V.hom = snd Γ' V.left ≫ V.hom
    rw [whiskerRight_snd_assoc])

variable {Γ}

omit [HasPullbacks C] in
theorem lift_sort {γ : T ⟶ Γ} {x : T ⟶ V.left} (f : inContext Γ V ⟶ W) {b : T ⟶ B}
    (h : x ≫ V.hom = b) : (lift γ x ≫ f.left) ≫ W.hom = b := by
  rw [Category.assoc, Over.w f]
  change lift γ x ≫ snd Γ V.left ≫ V.hom = b
  rw [lift_snd_assoc, h]

/-- A map `Γ × Y → Z` respects the algebras in the second variable. -/
structure IsHomIn (A : Alg S Λ Y) (A' : Alg S Λ Z) (f : inContext Γ Y ⟶ Z) : Prop where
  lit : (Γ ◁ A.lit.left) ≫ f.left = snd Γ Λ.left ≫ A'.lit.left
  node : ∀ {T : C} (γ : T ⟶ Γ) (r : T ⟶ S.Op) (z : S.children r ⟶ Y.left)
    (h : z ≫ Y.hom = S.childSort r), lift γ (A.node r z h) ≫ f.left =
      A'.node r (lift (pullback.fst _ _ ≫ γ) z ≫ f.left) (lift_sort f h)

theorem IsHomIn.comp {A : Alg S Λ Y} {A' : Alg S Λ Z} {A'' : Alg S Λ Z'} {f : inContext Γ Y ⟶ Z}
    {q : Z ⟶ Z'} (hf : IsHomIn A A' f) (hq : IsHom A' A'' q) : IsHomIn A A'' (f ≫ q) where
  lit := by
    have e := congrArg Over.Hom.left hq.lit
    rw [Over.comp_left] at e
    rw [Over.comp_left, ← Category.assoc, hf.lit, Category.assoc, e]
  node γ r z h := by
    refine (Category.assoc ..).symm.trans ?_
    rw [hf.node, hq.node]
    exact A''.node_congr (Category.assoc ..) _ _

theorem IsHomIn.withContext_comp {A : Alg S Λ Y} {A' : Alg S Λ Z} {A'' : Alg S Λ Z'}
    {f : inContext Γ Y ⟶ Z} {g : inContext Γ Z ⟶ Z'} (hf : IsHomIn A A' f)
    (hg : IsHomIn A' A'' g) : IsHomIn A A'' (withContext f ≫ g) where
  lit := by
    change (Γ ◁ A.lit.left) ≫ lift (fst Γ Y.left) f.left ≫ g.left = _
    rw [← Category.assoc, comp_lift, hf.lit, whiskerLeft_fst, ← hg.lit]
    congr 1
    ext <;> simp
  node γ r z h := by
    change lift γ (A.node r z h) ≫ lift (fst Γ Y.left) f.left ≫ g.left = _
    rw [← Category.assoc, comp_lift, lift_fst, hf.node, hg.node]
    refine A''.node_congr ?_ _ _
    change _ = lift (pullback.fst r S.ar ≫ γ) z ≫ lift (fst Γ Y.left) f.left ≫ g.left
    rw [← Category.assoc (lift _ z), comp_lift, lift_fst]

theorem IsHomIn.reindex {A : Alg S Λ Y} {A' : Alg S Λ Z} {f : inContext Γ Y ⟶ Z}
    (hf : IsHomIn A A' f) (h : Γ' ⟶ Γ) : IsHomIn A A' (reindexContext h Y ≫ f) where
  lit := by
    change (Γ' ◁ A.lit.left) ≫ (h ▷ Y.left) ≫ f.left = _
    rw [← Category.assoc, whisker_exchange, Category.assoc, hf.lit, whiskerRight_snd_assoc]
  node γ r z k := by
    change lift γ (A.node r z k) ≫ (h ▷ Y.left) ≫ f.left = _
    rw [← Category.assoc, lift_whiskerRight, hf.node]
    refine A'.node_congr ?_ _ _
    change _ = lift (pullback.fst r S.ar ≫ γ) z ≫ (h ▷ Y.left) ≫ f.left
    rw [← Category.assoc (lift _ z), lift_whiskerRight, Category.assoc]

theorem IsHom.inContext {A : Alg S Λ Y} {A' : Alg S Λ Z} {f : Y ⟶ Z} (hf : IsHom A A' f) :
    IsHomIn A A' (contextProj Γ Y ≫ f) where
  lit := by
    have e := congrArg Over.Hom.left hf.lit
    rw [Over.comp_left] at e
    change (Γ ◁ A.lit.left) ≫ snd Γ Y.left ≫ f.left = _
    rw [whiskerLeft_snd_assoc, e]
  node γ r z h := by
    change lift γ (A.node r z h) ≫ snd Γ Y.left ≫ f.left = _
    rw [lift_snd_assoc, hf.node]
    refine A'.node_congr ?_ _ _
    change _ = lift (pullback.fst r S.ar ≫ γ) z ≫ snd Γ Y.left ≫ f.left
    rw [lift_snd_assoc]

variable [MonoidalClosed C]

variable (Γ) in
/-- The family `Z^Γ` over the sorts: at a sort `b`, the maps from `Γ` to the fibre of `Z`. -/
def power (Z : Over B) : Over B :=
  Over.mk (pullback.snd ((ihom Γ).map Z.hom) (MonoidalClosed.curry (snd Γ B)))

/-- The value of an element of `Z^Γ`. -/
def powerVal (x : T ⟶ (power Γ Z).left) : Γ ⊗ T ⟶ Z.left :=
  MonoidalClosed.uncurry (x ≫ pullback.fst _ _)

theorem powerVal_comp (e : T ⟶ Γ') (x : Γ' ⟶ (power Γ Z).left) :
    powerVal (e ≫ x) = (Γ ◁ e) ≫ powerVal x := by
  rw [powerVal, Category.assoc, MonoidalClosed.uncurry_natural_left, powerVal]

theorem powerVal_sort (x : T ⟶ (power Γ Z).left) :
    powerVal x ≫ Z.hom = snd Γ T ≫ x ≫ (power Γ Z).hom := by
  change MonoidalClosed.uncurry (x ≫ pullback.fst _ _) ≫ Z.hom = snd Γ T ≫ x ≫ pullback.snd _ _
  rw [← MonoidalClosed.uncurry_natural_right, Category.assoc, pullback.condition,
    ← Category.assoc, MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
    whiskerLeft_snd]

/-- An element of `Z^Γ` from its value. -/
def powerMk (b : T ⟶ B) (f : Γ ⊗ T ⟶ Z.left) (h : f ≫ Z.hom = snd Γ T ≫ b) :
    T ⟶ (power Γ Z).left :=
  pullback.lift (MonoidalClosed.curry f) b (by
    rw [← MonoidalClosed.curry_natural_right, h, ← MonoidalClosed.curry_natural_left,
      whiskerLeft_snd])

@[simp] theorem powerVal_mk (b : T ⟶ B) (f : Γ ⊗ T ⟶ Z.left) (h : f ≫ Z.hom = snd Γ T ≫ b) :
    powerVal (powerMk b f h) = f := by
  rw [powerVal, powerMk, pullback.lift_fst, MonoidalClosed.uncurry_curry]

@[simp] theorem powerMk_sort (b : T ⟶ B) (f : Γ ⊗ T ⟶ Z.left) (h : f ≫ Z.hom = snd Γ T ≫ b) :
    powerMk b f h ≫ (power Γ Z).hom = b := pullback.lift_snd _ _ _

theorem power_ext {x y : T ⟶ (power Γ Z).left} (h : powerVal x = powerVal y)
    (h' : x ≫ (power Γ Z).hom = y ≫ (power Γ Z).hom) : x = y :=
  pullback.hom_ext (MonoidalClosed.uncurry_injective h) h'

/-- The transpose of a map of families in the context `Γ`. -/
def powerHom (v : inContext Γ V ⟶ Z) : V ⟶ power Γ Z :=
  Over.homMk (powerMk V.hom v.left (Over.w v)) (powerMk_sort _ _ _)

theorem powerVal_hom (v : inContext Γ V ⟶ Z) : powerVal (powerHom v).left = v.left :=
  powerVal_mk _ _ (Over.w v)

/-- The arguments of a node in the context `Γ`, from arguments in `Z^Γ`. -/
def powerArgs {r : T ⟶ S.Op} (z : S.children r ⟶ (power Γ Z).left) :
    S.children (snd Γ T ≫ r) ⟶ Z.left :=
  lift (pullback.fst _ _ ≫ fst Γ T) (S.childMap (snd Γ T) rfl) ≫ powerVal z

theorem powerArgs_sort {r : T ⟶ S.Op} {z : S.children r ⟶ (power Γ Z).left}
    (h : z ≫ (power Γ Z).hom = S.childSort r) :
    powerArgs z ≫ Z.hom = S.childSort (snd Γ T ≫ r) := by
  rw [powerArgs, Category.assoc, powerVal_sort, lift_snd_assoc, h, childMap_sort]

variable (Γ) in
/-- **The algebra of `Γ`-indexed families**, with the operations at each parameter. -/
def Alg.power (A : Alg S Λ Z) : Alg S Λ (power Γ Z) where
  lit := powerHom (contextProj Γ Λ ≫ A.lit)
  node r z h := powerMk (r ≫ S.cod) (A.node (snd Γ _ ≫ r) (powerArgs z) (powerArgs_sort h)) (by
    rw [A.node_sort, Category.assoc])
  node_sort _ _ _ := powerMk_sort _ _ _
  node_comp {T T'} e r r' hr z h h' := by
    refine power_ext ?_ (by rw [Category.assoc, powerMk_sort, powerMk_sort, hr, Category.assoc])
    rw [powerVal_comp, powerVal_mk, powerVal_mk]
    have hq : snd Γ T' ≫ r' = (Γ ◁ e) ≫ snd Γ T ≫ r := by rw [whiskerLeft_snd_assoc, hr]
    have key : powerArgs (S.childMap e hr ≫ z) = S.childMap (Γ ◁ e) hq ≫ powerArgs z := by
      rw [powerArgs, powerArgs, powerVal_comp, ← Category.assoc, ← Category.assoc,
        lift_whiskerLeft, comp_lift, childMap_fst_assoc, whiskerLeft_fst,
        S.childMap_comp e (snd Γ T') hr rfl (by rw [hr, Category.assoc]),
        S.childMap_comp (snd Γ T) (Γ ◁ e) rfl hq (by rw [hq, Category.assoc])]
      congr 2
      exact pullback.hom_ext (by simp) (by simp)
    rw [A.node_comp (Γ ◁ e) _ _ hq _ (powerArgs_sort h) (by
      rw [Category.assoc, powerArgs_sort h, childMap_sort])]
    exact A.node_congr key.symm _ _

theorem Alg.power_node_val (A : Alg S Λ Z) (r : T ⟶ S.Op)
    (z : S.children r ⟶ (EffectiveDomainTheory.power Γ Z).left)
    (h : z ≫ (EffectiveDomainTheory.power Γ Z).hom = S.childSort r) :
    powerVal ((A.power Γ).node r z h) =
      A.node (snd Γ T ≫ r) (powerArgs z) (powerArgs_sort h) :=
  powerVal_mk _ _ (by rw [A.node_sort, Category.assoc])

namespace Terms

variable (𝕋 : Terms S Λ)

/-- **Evaluation in a parameter context**: `eval_v : Γ × Syn(V) → Z` for `v : Γ × V → Z`. -/
def peval (A : Alg S Λ Z) (v : inContext Γ V ⟶ Z) : inContext Γ (𝕋.obj V) ⟶ Z :=
  Over.homMk (powerVal (𝕋.fold (A.power Γ) (powerHom v)).left) (by
    rw [powerVal_sort, Over.w]; rfl)

theorem peval_left (A : Alg S Λ Z) (v : inContext Γ V ⟶ Z) :
    (𝕋.peval A v).left = powerVal (𝕋.fold (A.power Γ) (powerHom v)).left := rfl

theorem var_peval (A : Alg S Λ Z) (v : inContext Γ V ⟶ Z) :
    (Γ ◁ (𝕋.var V).left) ≫ (𝕋.peval A v).left = v.left := by
  rw [peval_left, ← powerVal_comp, ← Over.comp_left, var_fold, powerVal_hom]

theorem peval_isHomIn (A : Alg S Λ Z) (v : inContext Γ V ⟶ Z) :
    IsHomIn (𝕋.alg V) A (𝕋.peval A v) where
  lit := by
    rw [peval_left, ← powerVal_comp, ← Over.comp_left, (𝕋.fold_hom _ _).lit]
    exact powerVal_hom _
  node {T} γ r z h := by
    have hr : r = lift γ (𝟙 T) ≫ snd Γ T ≫ r := by rw [lift_snd_assoc, Category.id_comp]
    have e : lift γ ((𝕋.alg V).node r z h) = lift γ (𝟙 T) ≫ (Γ ◁ (𝕋.alg V).node r z h) := by
      rw [lift_whiskerLeft, Category.id_comp]
    change _ ≫ powerVal _ = _
    rw [e, Category.assoc, ← powerVal_comp, (𝕋.fold_hom (A.power Γ) _).node,
      Alg.power_node_val, A.node_comp (lift γ (𝟙 T)) _ r hr _ _ (by
        rw [Category.assoc, powerArgs_sort (sort_comp _ h), childMap_sort])]
    refine A.node_congr ?_ _ _
    have hr' : r = (lift γ (𝟙 T) ≫ snd Γ T) ≫ r := by rw [lift_snd, Category.id_comp]
    have k' : S.childMap (lift γ (𝟙 T) ≫ snd Γ T) hr' = 𝟙 _ :=
      pullback.hom_ext (by simp) (by simp)
    rw [powerArgs, powerVal_comp, ← Category.assoc, ← Category.assoc, comp_lift,
      childMap_fst_assoc, lift_fst, S.childMap_comp (snd Γ T) (lift γ (𝟙 T)) rfl hr hr', k',
      lift_whiskerLeft, Category.id_comp, peval_left]

/-- Tree recursion in a context has one solution. -/
theorem peval_unique (A : Alg S Λ Z) (v : inContext Γ V ⟶ Z) (g : inContext Γ (𝕋.obj V) ⟶ Z)
    (hg : IsHomIn (𝕋.alg V) A g) (hv : (Γ ◁ (𝕋.var V).left) ≫ g.left = v.left) :
    g = 𝕋.peval A v := by
  have h : powerHom g = 𝕋.fold (A.power Γ) (powerHom v) := by
    refine 𝕋.fold_unique _ _ _ ⟨?_, fun {T} r z h => ?_⟩ ?_
    · refine Over.OverMorphism.ext (power_ext ?_ (by rw [Over.w, Over.w]))
      rw [Over.comp_left, powerVal_comp, powerVal_hom, hg.lit]
      exact (powerVal_hom (contextProj Γ Λ ≫ A.lit)).symm
    · refine power_ext ?_ (by rw [Category.assoc, Over.w, Alg.node_sort, Alg.node_sort])
      have hs := (𝕋.alg V).node_comp (snd Γ T) r _ rfl z h (by
        rw [Category.assoc, h, childMap_sort])
      have e : (Γ ◁ (𝕋.alg V).node r z h) = lift (fst Γ T) (snd Γ T ≫ (𝕋.alg V).node r z h) := by
        ext <;> simp
      rw [powerVal_comp, powerVal_hom, Alg.power_node_val, e, hs, hg.node]
      refine A.node_congr ?_ _ _
      rw [powerArgs, powerVal_comp, powerVal_hom, ← Category.assoc, lift_whiskerLeft]
    · refine Over.OverMorphism.ext (power_ext ?_ (by rw [Over.w, Over.w]))
      rw [Over.comp_left, powerVal_comp, powerVal_hom, powerVal_hom, hv]
  refine Over.OverMorphism.ext ?_
  rw [peval_left, ← h, powerVal_hom]

/-- Substitution in a context. -/
def pbind (σ : inContext Γ V ⟶ 𝕋.obj W) : inContext Γ (𝕋.obj V) ⟶ 𝕋.obj W :=
  𝕋.peval (𝕋.alg W) σ

/-- Evaluation in a context is carried along maps of algebras. -/
theorem peval_hom {A : Alg S Λ Z} {A' : Alg S Λ Z'} {q : Z ⟶ Z'} (hq : IsHom A A' q)
    (v : inContext Γ V ⟶ Z) : 𝕋.peval A v ≫ q = 𝕋.peval A' (v ≫ q) :=
  𝕋.peval_unique _ _ _ ((𝕋.peval_isHomIn A v).comp hq) (by
    rw [Over.comp_left, ← Category.assoc, var_peval, Over.comp_left])

/-- **The substitution equation (40.3) in a parameter context.** -/
theorem peval_pbind (A : Alg S Λ Z) (σ : inContext Γ V ⟶ 𝕋.obj W) (v : inContext Γ W ⟶ Z) :
    withContext (𝕋.pbind σ) ≫ 𝕋.peval A v = 𝕋.peval A (withContext σ ≫ 𝕋.peval A v) :=
  𝕋.peval_unique _ _ _ ((𝕋.peval_isHomIn _ σ).withContext_comp (𝕋.peval_isHomIn A v)) (by
    change _ ≫ lift (fst _ _) (𝕋.pbind σ).left ≫ _ = lift (fst _ _) σ.left ≫ _
    rw [← Category.assoc, comp_lift, whiskerLeft_fst]
    congr 2
    exact 𝕋.var_peval _ σ)

/-- Evaluation respects the change of parameter. -/
theorem peval_reindex (A : Alg S Λ Z) (h : Γ' ⟶ Γ) (v : inContext Γ V ⟶ Z) :
    reindexContext h (𝕋.obj V) ≫ 𝕋.peval A v = 𝕋.peval A (reindexContext h V ≫ v) :=
  𝕋.peval_unique _ _ _ ((𝕋.peval_isHomIn A v).reindex h) (by
    change _ ≫ (h ▷ _) ≫ _ = (h ▷ _) ≫ _
    rw [← Category.assoc, whisker_exchange, Category.assoc, var_peval])

/-- Without dependence on the parameter, evaluation in a context is evaluation. -/
theorem peval_const (A : Alg S Λ Z) (v : V ⟶ Z) :
    𝕋.peval A (contextProj Γ V ≫ v) = contextProj Γ (𝕋.obj V) ≫ 𝕋.eval A v :=
  (𝕋.peval_unique _ _ _ (𝕋.eval_isHom A v).inContext (by
    change _ ≫ snd _ _ ≫ _ = snd _ _ ≫ _
    rw [whiskerLeft_snd_assoc, ← Over.comp_left, var_eval])).symm

/-- Evaluation in a context is relabelling in the context followed by `α_A`. -/
theorem peval_eq (A : Alg S Λ Z) (v : inContext Γ V ⟶ Z) :
    𝕋.peval A v = 𝕋.pbind (v ≫ 𝕋.var Z) ≫ 𝕋.interp A := by
  refine Eq.trans ?_ (𝕋.peval_hom (𝕋.fold_hom A (𝟙 Z)) (v ≫ 𝕋.var Z)).symm
  rw [Category.assoc, var_fold, Category.comp_id]

/-- Evaluation in a context respects the change of literal labels. -/
theorem relabel_peval {Λ' : Over B} (𝕋' : Terms S Λ') (g : Λ ⟶ Λ') (A : Alg S Λ' Z)
    (v : inContext Γ V ⟶ Z) :
    withContext (contextProj Γ (𝕋.obj V) ≫ 𝕋.relabel 𝕋' g V) ≫ 𝕋'.peval A v =
      𝕋.peval (A.relabel g) v := by
  refine 𝕋.peval_unique _ _ _ ?_ ?_
  · have h₁ := (𝕋.fold_hom ((𝕋'.alg V).relabel g) (𝕋'.var V)).inContext (Γ := Γ)
    have h₂ := 𝕋'.peval_isHomIn A v
    refine h₁.withContext_comp ⟨?_, h₂.node⟩
    change (Γ ◁ (g.left ≫ (𝕋'.alg V).lit.left)) ≫ _ = snd Γ Λ.left ≫ g.left ≫ A.lit.left
    rw [whiskerLeft_comp, Category.assoc, h₂.lit, whiskerLeft_snd_assoc]
  · change (Γ ◁ _) ≫ lift (fst _ _) (snd _ _ ≫ (𝕋.relabel 𝕋' g V).left) ≫ _ = _
    rw [← Category.assoc, comp_lift, whiskerLeft_fst, whiskerLeft_snd_assoc, ← Over.comp_left,
      var_relabel, ← 𝕋'.var_peval A v]
    congr 1
    ext <;> simp

end Terms

end Contexts

end EffectiveDomainTheory
