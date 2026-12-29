import EffectiveDomainTheory.PartialFunctions.Recursion.InteractionFeedback
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided

/-!
# The interaction category of a coproduct trace (Corollary 34.27)

Let `K` be a category with finite coproducts and an iteration operator `I`.

* `Interaction I` is `Int(K)` for the coproduct trace of `I`. An object is a pair `(A⁺, A⁻)`, an
  arrow `(A⁺, A⁻) → (B⁺, B⁻)` is an arrow `A⁺ + B⁻ → B⁺ + A⁻` of `K` (34.13), and composition
  connects the `B⁺` and `B⁻` interfaces and traces out the shared interface.
* It is symmetric monoidal, with the tensor induced by the coproduct on both components and the
  unit `(0, 0)`.
* **It is compact closed**, with dual `(A⁺, A⁻)* = (A⁻, A⁺)` (`Interaction.dual`,
  `Interaction.exactPairing`, `Interaction.rigid`).
* `Interaction.trace` is its trace, which is the canonical trace of the duals
  (`Interaction.trace_eq_canonical`).
* **`A ↦ (A, 0)` is fully faithful, symmetric monoidal and preserves the trace**
  (`Interaction.embedding`, `Interaction.embeddingFullyFaithful`, `Interaction.embeddingBraided`,
  `Interaction.embedding_trace`).
-/

universe v u

namespace EffectiveDomainTheory

open CategoryTheory

variable {K : Type u} [Category.{v} K] {S : ChosenCoproducts K}

/-- **The objects `(A⁺, A⁻)` of the interaction category.** -/
structure Interaction (I : IterationOperator S) where
  /-- The positive interface `A⁺`. -/
  pos : K
  /-- The negative interface `A⁻`. -/
  neg : K

namespace Interaction

open MonoidalCategory

variable {I : IterationOperator S}

/-- **The interaction category `Int(K)`**, with the arrows (34.13). -/
instance category : Category (Interaction I) where
  Hom A B := S.sum A.pos B.neg ⟶ S.sum B.pos A.neg
  id A := 𝟙 (S.sum A.pos A.neg)
  comp f g := I.link f g
  id_comp f := I.link_id_left f
  comp_id f := I.link_id_right f
  assoc f g h := I.link_assoc f g h

/-- (34.13). -/
theorem hom_def (A B : Interaction I) :
    (A ⟶ B) = (S.sum A.pos B.neg ⟶ S.sum B.pos A.neg) := rfl

/-- Composition connects the interfaces `B⁺` and `B⁻` and traces them out. -/
theorem comp_def {A B D : Interaction I} (f : A ⟶ B) (g : B ⟶ D) : f ≫ g =
    I.tr (S.sum B.neg B.pos) (S.plug A.pos D.neg B.neg B.pos ≫
      S.map (X := S.sum A.pos B.neg) (Y := S.sum B.pos D.neg) f g ≫
        S.unplug B.pos A.neg D.pos B.neg) := rfl

/-! ## Wires -/

/-- The pair of wires of two arrows of `K`. -/
def diag {A B : Interaction I} (φ : A.pos ⟶ B.pos) (ψ : B.neg ⟶ A.neg) : A ⟶ B := S.map φ ψ

theorem diag_comp {A B D : Interaction I} (φ : A.pos ⟶ B.pos) (ψ : B.neg ⟶ A.neg)
    (φ' : B.pos ⟶ D.pos) (ψ' : D.neg ⟶ B.neg) :
    (diag φ ψ : A ⟶ B) ≫ (diag φ' ψ' : B ⟶ D) = diag (φ ≫ φ') (ψ' ≫ ψ) :=
  I.link_diag_diag φ ψ φ' ψ'

theorem diag_id (A : Interaction I) : (diag (𝟙 A.pos) (𝟙 A.neg) : A ⟶ A) = 𝟙 A :=
  S.map_id_id _ _

/-- The isomorphism of two isomorphisms of `K`. -/
def diagIso {A B : Interaction I} (e : A.pos ≅ B.pos) (e' : B.neg ≅ A.neg) : A ≅ B where
  hom := diag e.hom e'.hom
  inv := diag e.inv e'.inv
  hom_inv_id := by rw [diag_comp, e.hom_inv_id, e'.inv_hom_id, diag_id]
  inv_hom_id := by rw [diag_comp, e.inv_hom_id, e'.hom_inv_id, diag_id]

/-! ## The symmetric monoidal structure -/

/-- The tensor is the coproduct on both components; the unit is `(0, 0)`. -/
instance monoidalStruct : MonoidalCategoryStruct (Interaction I) where
  tensorObj A B := ⟨S.sum A.pos B.pos, S.sum A.neg B.neg⟩
  whiskerLeft A _ _ f := S.tens (𝟙 (S.sum A.pos A.neg)) f
  whiskerRight f B := S.tens f (𝟙 (S.sum B.pos B.neg))
  tensorHom f g := S.tens f g
  tensorUnit := ⟨S.zero, S.zero⟩
  associator A B D := diagIso (S.assocIso A.pos B.pos D.pos) (S.assocIso A.neg B.neg D.neg).symm
  leftUnitor A := diagIso (S.leftIso A.pos) (S.leftIso A.neg).symm
  rightUnitor A := diagIso (S.rightIso A.pos) (S.rightIso A.neg).symm

instance monoidal : MonoidalCategory (Interaction I) := .ofTensorHom
  (id_tensorHom_id := fun A B => S.tens_id A.pos A.neg B.pos B.neg)
  (id_tensorHom := fun _ _ _ _ => rfl)
  (tensorHom_id := fun _ _ => rfl)
  (tensorHom_comp_tensorHom := fun f g f' g' => I.link_tens f g f' g')
  (associator_naturality := fun f g h => I.link_assoc_natural f g h)
  (leftUnitor_naturality := fun f => I.link_left_natural f)
  (rightUnitor_naturality := fun f => I.link_right_natural f)
  (pentagon := fun A B D E =>
    I.link_pentagon A.pos A.neg B.pos B.neg D.pos D.neg E.pos E.neg)
  (triangle := fun A B => I.link_triangle A.pos A.neg B.pos B.neg)

instance symmetric : SymmetricCategory (Interaction I) where
  braiding A B := diagIso (S.swapIso A.pos B.pos) (S.swapIso B.neg A.neg)
  braiding_naturality_right A _ _ g := I.link_swap_natural (𝟙 (S.sum A.pos A.neg)) g
  braiding_naturality_left f B := I.link_swap_natural f (𝟙 (S.sum B.pos B.neg))
  hexagon_forward A B D := I.link_hexagon A.pos A.neg B.pos B.neg D.pos D.neg
  hexagon_reverse A B D := I.link_hexagon' A.pos A.neg B.pos B.neg D.pos D.neg
  symmetry A B := (diagIso (A := A ⊗ B) (B := B ⊗ A) (S.swapIso A.pos B.pos)
    (S.swapIso B.neg A.neg)).hom_inv_id

theorem tensor_pos (A B : Interaction I) : (A ⊗ B).pos = S.sum A.pos B.pos := rfl

theorem tensor_neg (A B : Interaction I) : (A ⊗ B).neg = S.sum A.neg B.neg := rfl

theorem unit_eq : 𝟙_ (Interaction I) = ⟨S.zero, S.zero⟩ := rfl

/-! ## Duals -/

/-- **The dual `(A⁺, A⁻)* = (A⁻, A⁺)`.** -/
def dual (A : Interaction I) : Interaction I := ⟨A.neg, A.pos⟩

theorem dual_dual (A : Interaction I) : dual (dual A) = A := rfl

/-- **The evaluation and coevaluation are the identity wires with the indicated polarities**; their
triangle equations are yanking. -/
instance exactPairing (A : Interaction I) : ExactPairing A (dual A) where
  coevaluation' := S.coev A.pos A.neg
  evaluation' := S.ev A.pos A.neg
  coevaluation_evaluation' := I.link_coev_ev A.pos A.neg
  evaluation_coevaluation' := I.link_ev_coev A.pos A.neg

/-- Every object has the dual `(A⁻, A⁺)`. -/
instance rightRigid : RightRigidCategory (Interaction I) where
  rightDual A := { rightDual := dual A, exact := exactPairing A }

/-- **Corollary 34.27: the interaction category is compact closed**: it is symmetric monoidal and
every object has a dual. -/
instance rigid : RigidCategory (Interaction I) :=
  BraidedCategory.rigidCategoryOfRightRigidCategory

theorem rightDual_eq (A : Interaction I) : (Aᘁ) = ⟨A.neg, A.pos⟩ := rfl

/-! ## The trace -/

/-- **The trace of the interaction category.** -/
def trace : SymmetricTrace (Interaction I) where
  trace U f := I.loop U.pos U.neg f
  tighten_left g f := I.loop_tighten_left g f
  tighten_right f h := I.loop_tighten_right f h
  sliding f g := I.loop_slide f g
  vanishing_unit f := I.loop_unit f
  vanishing_tensor f := I.loop_tensor f
  superposing {_ _ U} Z f := I.loop_superpose (U := U.pos) (U' := U.neg) Z.pos Z.neg f
  yanking U := I.loop_yank U.pos U.neg

/-- **It is the canonical trace of the compact closed structure.** -/
theorem trace_eq_canonical {A B U : Interaction I} (f : A ⊗ U ⟶ B ⊗ U) :
    (trace (I := I)).trace U f = (ρ_ A).inv ≫ A ◁ η_ U (dual U) ≫ (α_ A U (dual U)).inv ≫
      f ▷ dual U ≫ (α_ B U (dual U)).hom ≫ B ◁ (β_ U (dual U)).hom ≫ B ◁ ε_ U (dual U) ≫
        (ρ_ B).hom :=
  I.loop_eq_canonical f

/-! ## The embedding `A ↦ (A, 0)` -/

variable (I) in
/-- **The functor `A ↦ (A, 0)`.** -/
def embedding : K ⥤ Interaction I where
  obj A := ⟨A, S.zero⟩
  map f := S.map f (𝟙 S.zero)
  map_id A := S.map_id_id A S.zero
  map_comp f g := ((I.link_diag_diag f (𝟙 S.zero) g (𝟙 S.zero)).trans
    (congrArg (S.map (f ≫ g)) (Category.comp_id _))).symm

variable (S) in
/-- The arrow `A → B` of an arrow `A + 0 → B + 0`. -/
def unembed {A B : K} (g : S.sum A S.zero ⟶ S.sum B S.zero) : A ⟶ B :=
  S.inl A S.zero ≫ g ≫ (S.rightIso B).hom

variable (S) in
theorem map_unembed {A B : K} (g : S.sum A S.zero ⟶ S.sum B S.zero) :
    S.map (unembed S g) (𝟙 S.zero) = g := by
  rw [unembed]
  wires

variable (S) in
theorem unembed_map {A B : K} (f : A ⟶ B) : unembed S (S.map f (𝟙 S.zero)) = f := by
  rw [unembed]
  wire_simp

variable (I) in
/-- **The embedding is fully faithful**, by (34.13) at `(A, 0)`. -/
def embeddingFullyFaithful : (embedding I).FullyFaithful where
  preimage g := unembed S g
  map_preimage g := map_unembed S g
  preimage_map f := unembed_map S f

instance : (embedding I).Full := (embeddingFullyFaithful I).full

instance : (embedding I).Faithful := (embeddingFullyFaithful I).faithful

theorem tens_embed {A A' B B' : K} (f : A ⟶ A') (g : B ⟶ B') :
    I.link (S.tens (S.map f (𝟙 S.zero)) (S.map g (𝟙 S.zero)))
      (S.map (𝟙 (S.sum A' B')) (S.leftIso S.zero).inv) =
      I.link (S.map (𝟙 (S.sum A B)) (S.leftIso S.zero).inv) (S.map (S.map f g) (𝟙 S.zero)) := by
  rw [S.tens_map, I.link_diag_diag, I.link_diag_diag]
  wires

theorem embed_assoc (A B D : K) :
    I.link (S.tens (S.map (𝟙 (S.sum A B)) (S.leftIso S.zero).inv) (𝟙 (S.sum D S.zero)))
      (I.link (S.map (𝟙 (S.sum (S.sum A B) D)) (S.leftIso S.zero).inv)
        (S.map (S.assocIso A B D).hom (𝟙 S.zero))) =
      I.link (S.map (S.assocIso A B D).hom (S.assocIso S.zero S.zero S.zero).inv)
        (I.link (S.tens (𝟙 (S.sum A S.zero)) (S.map (𝟙 (S.sum B D)) (S.leftIso S.zero).inv))
          (S.map (𝟙 (S.sum A (S.sum B D))) (S.leftIso S.zero).inv)) := by
  rw [S.tens_map_id, S.tens_id_map, I.link_diag_diag, I.link_diag_diag, I.link_diag_diag,
    I.link_diag_diag]
  wires

theorem embed_left (A : K) : S.map (S.leftIso A).hom (S.leftIso S.zero).inv =
    I.link (S.tens (𝟙 (S.sum S.zero S.zero)) (𝟙 (S.sum A S.zero)))
      (I.link (S.map (𝟙 (S.sum S.zero A)) (S.leftIso S.zero).inv)
        (S.map (S.leftIso A).hom (𝟙 S.zero))) := by
  rw [S.tens_id, I.link_id_left, I.link_diag_diag]
  wires

theorem embed_right (A : K) : S.map (S.rightIso A).hom (S.rightIso S.zero).inv =
    I.link (S.tens (𝟙 (S.sum A S.zero)) (𝟙 (S.sum S.zero S.zero)))
      (I.link (S.map (𝟙 (S.sum A S.zero)) (S.leftIso S.zero).inv)
        (S.map (S.rightIso A).hom (𝟙 S.zero))) := by
  rw [S.tens_id, I.link_id_left, I.link_diag_diag]
  wires

theorem embed_swap (A B : K) :
    I.link (S.map (𝟙 (S.sum A B)) (S.leftIso S.zero).inv)
      (S.map (S.swapIso A B).hom (𝟙 S.zero)) =
      I.link (S.map (S.swapIso A B).hom (S.swapIso S.zero S.zero).hom)
        (S.map (𝟙 (S.sum B A)) (S.leftIso S.zero).inv) := by
  rw [I.link_diag_diag, I.link_diag_diag]
  wires

variable (I) in
/-- `(A, 0) ⊗ (B, 0) ≅ (A + B, 0)`. -/
def embeddingTensor (A B : K) :
    (embedding I).obj A ⊗ (embedding I).obj B ≅ (embedding I).obj (S.sum A B) :=
  diagIso (Iso.refl (S.sum A B)) (S.leftIso S.zero).symm

variable (I) in
/-- The embedding is strong monoidal. -/
def embeddingCoreMonoidal : letI := S.monoidal; (embedding I).CoreMonoidal :=
  letI := S.monoidal
  { εIso := Iso.refl _
    μIso := embeddingTensor I
    μIso_hom_natural_left := fun {_ B} f D =>
      (congrArg (fun t => I.link (S.tens (S.map f (𝟙 S.zero)) t)
        (S.map (𝟙 (S.sum B D)) (S.leftIso S.zero).inv)) (S.map_id_id D S.zero).symm).trans
          (tens_embed f (𝟙 D))
    μIso_hom_natural_right := fun {_ B} D f =>
      (congrArg (fun t => I.link (S.tens t (S.map f (𝟙 S.zero)))
        (S.map (𝟙 (S.sum D B)) (S.leftIso S.zero).inv)) (S.map_id_id D S.zero).symm).trans
          (tens_embed (𝟙 D) f)
    associativity := fun A B D => embed_assoc A B D
    left_unitality := fun A => embed_left A
    right_unitality := fun A => embed_right A }

variable (I) in
/-- **The embedding is symmetric monoidal.** -/
@[instance_reducible]
def embeddingBraided : letI := S.monoidal; letI := S.symmetric; (embedding I).Braided :=
  letI := S.monoidal
  letI := S.symmetric
  { (embeddingCoreMonoidal I).toMonoidal with
    braided := fun A B => embed_swap A B }

/-- **The embedding preserves the trace**: for `f : X + U → Y + U` the trace over `(U, 0)` of
`(X, 0) ⊗ (U, 0) ≅ (X + U, 0) → (Y + U, 0) ≅ (Y, 0) ⊗ (U, 0)` is `(Tr^U(f), 0)`. -/
theorem embedding_trace {X Y U : K} (f : S.sum X U ⟶ S.sum Y U) :
    (trace (I := I)).trace ((embedding I).obj U) ((embeddingTensor I X U).hom ≫
      (embedding I).map f ≫ (embeddingTensor I Y U).inv) = (embedding I).map (I.tr U f) :=
  I.loop_positive f

end Interaction

end EffectiveDomainTheory
