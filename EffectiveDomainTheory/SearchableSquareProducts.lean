import EffectiveDomainTheory.SearchableSquare
import EffectiveDomainTheory.ApproximationModels
import EffectiveDomainTheory.LiftedPresentation
import EffectiveDomainTheory.EffectiveLimits
import Mathlib.CategoryTheory.Monad.Limits

/-!
# Finite products in the adequacy square (Theorem 5.22; Appendix C.4)

The square of Theorem 5.22 preserves finite products. Products of searchable presentations use
the product carrier and the conjunction of the approximation relations (Appendix C.4). The
empty product is the one-point basis.

* `ApproximationPresentation.unit`: the one-point presentation `(1, y)`. It is searchable
  (`IsSearchable.unit`), and its rounded ideals form a subterminal object
  (`unit_rounded_ext`), since the only ideal of `1` is principal.
* `SearchablePresentation.unitIsTerminal`: the one-point presentation is terminal. The unique
  arrow is the full relation, since every rounded relation into `1` relates everything.
* `SearchablePresentation.prodIsLimit`: the product presentation with the two projection
  matrices is a binary product. Proposition C.4.1 gives the product of completions in
  `EDcpoΣ`, and completion is fully faithful (Theorem 4.46), so it reflects the product.
* `D_(-)` preserves both: `effectiveProdIsLimit'`, and `unitEffectiveIsTerminal` identifies
  `D_1` with the terminal effective dcpo. A map into `D_1` is unique because the carrier is
  subterminal, and the constant map is effective because each observation of `D_1` takes a
  `Σ`-value at the point.
* `PtΣ` preserves all limits: it is a right adjoint up to the monadic forgetful functor, which
  reflects limits (`pointComparison_preservesLimits`). Hence Kleisli splitting, which is
  `D_(-) ⋙ PtΣ` up to the comparison isomorphism, preserves them too.
* On presentations with basis in a class `M` closed under finite products, the full
  subcategory `ApOf hD M` has finite products. Its inclusion, `D_(-)` and Kleisli splitting
  preserve them (`ApOf.preservesFiniteProducts_semantic`,
  `ApOf.preservesFiniteProducts_splitting`).
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality IndexedLogic InternalLogic

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω Γ : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}

namespace ApproximationPresentation

/-! ## The one-point presentation -/

variable (ρ) in
/-- The one-point presentation `(1, y_1)`. -/
abbrev unit : ApproximationPresentation ρ where
  B := OmegaCat.unitCategory ρ
  r := Ideal.yoneda _
  le_yoneda := le_rfl
  idempotent := Ideal.yoneda_extend _

theorem unit_approx (a b : Γ ⟶ (unit ρ).B.carrier) : (unit ρ).Approx a b := by
  change Ideal.Mem _ a (b ≫ (Ideal.yoneda _).arrow)
  rw [Ideal.mem_yoneda]
  exact OmegaCat.unitCategory_relates _ _

theorem unit_relation : (unit ρ).relation = ⊤ := by
  apply Matrix.eq_of_pairs
  intro T a b
  exact iff_of_true ((relation_holds _ a b).mpr (unit_approx a b)) (holds_top _)

/-- The one-point presentation is searchable. -/
theorem IsSearchable.unit (hD : IsDominance ρ σ) : (unit ρ).IsSearchable σ where
  overt := overt_unit
  classified := by
    rw [unit_relation]
    exact hD.total _

/-- The rounded ideals of the one-point presentation form a subterminal object. -/
theorem unit_rounded_ext {T : C} (I J : T ⟶ (unit ρ).rounded.carrier) : I = J := by
  have hI := Ideal.unit_ideal_eq (I ≫ (unit ρ).locus.arrow)
  have hJ := Ideal.unit_ideal_eq (J ≫ (unit ρ).locus.arrow)
  exact (cancel_mono (unit ρ).locus.arrow).mp (hI.trans hJ.symm)

/-- The point `r(∗)` of `D_1`. -/
abbrev unitPoint : 𝟙_ C ⟶ (unit ρ).rounded.carrier := (unit ρ).basic.arrow

/-- `D_1` has the carrier of the one-point dcpo. -/
def unitCarrierIso : (Ideal.terminalDcpo ρ).A ≅ (unit ρ).completion.A where
  hom := (unit ρ).basic
  inv := OmegaFunctor.ofArrow (toUnit _) (fun _ _ _ _ => OmegaCat.unitCategory_relates ..)
  hom_inv_id := OmegaFunctor.ext (isTerminalTensorUnit.hom_ext _ _)
  inv_hom_id := OmegaFunctor.ext (unit_rounded_ext _ _)

variable (hD : IsDominance ρ σ)

/-- Each observation of `D_1` is `Σ`-valued at the point. -/
theorem unit_obs_admissible {T : C} {V : T ⟶ (Upper.obj (unit ρ).rounded).carrier}
    (hV : ((unit ρ).obs σ).Factors V) :
    Admissible ρ σ (Points.value _ (toUnit T ≫ unitPoint) V) := by
  have h := (Positive.factors_uppers_iff _).mp ((factors_obs_iff _ V).mp hV).2 (𝟙 T) (toUnit T)
  have e : Points.value _ (toUnit T) (𝟙 T ≫ V ≫ (unit ρ).traceMap.arrow) =
      Points.value _ (toUnit T ≫ unitPoint) V :=
    eq_of_holds fun _ k => by
      rw [Points.factors_value, Points.factors_value, Category.id_comp, ← Category.assoc,
        mem_traceMap, Category.assoc]
  rwa [e] at h

/-- The constant map of an effective dcpo to `D_1`. -/
def toUnitHom (X : ObservedDcpo ρ σ) : X ⟶ (unit ρ).observed hD where
  map := Ideal.toTerminalDcpo X.dcpo ≫ (Ideal.algebraIsoOfIso unitCarrierIso).hom
  preserves T V hV := by
    obtain ⟨s, hs⟩ := (admissible_iff_factor ρ σ _).mp (unit_obs_admissible hV)
    have e : V ≫ Upper.comap (Ideal.toTerminalDcpo X.dcpo ≫
        (Ideal.algebraIsoOfIso unitCarrierIso).hom).f = s ≫ σ.arrow ≫ Upper.constant X.dcpo.A := by
      apply Upper.ext
      intro T' e p
      have hp : p ≫ (Ideal.toTerminalDcpo X.dcpo ≫
          (Ideal.algebraIsoOfIso unitCarrierIso).hom).f.arrow = e ≫ toUnit T ≫ unitPoint :=
        unit_rounded_ext _ _
      rw [← Category.assoc e, Upper.mem_comap, ← Category.assoc, ← Category.assoc,
        Upper.mem_constant, Category.assoc e s, hs, hp]
      exact ((Truth.holds_name ρ _ e).trans (Points.factors_value _ _ e)).symm
    rw [e]
    exact (holds_globalFamily ..).mp (X.isObservation.constant (toUnit T) s)

/-- Maps into `D_1` are unique. -/
theorem hom_ext_unit {X : ObservedDcpo ρ σ} (f g : X ⟶ (unit ρ).observed hD) : f = g :=
  ObservedDcpo.Hom.ext (Monad.Algebra.Hom.ext (OmegaFunctor.ext (unit_rounded_ext _ _)))

/-- `D_1` is the terminal effective dcpo. -/
def unitObservedIsTerminal : IsTerminal ((unit ρ).observed hD) :=
  IsTerminal.ofUniqueHom (fun X => toUnitHom hD X) fun _ _ => hom_ext_unit hD _ _

/-- `D_1` is the terminal object of `EDcpoΣ`. -/
def unitEffectiveIsTerminal : IsTerminal ((unit ρ).effective hD) :=
  haveI : (EffectiveDcpo.ofObservedDcpo (ρ := ρ) (σ := σ)).IsEquivalence :=
    EffectiveDcpo.equivObservedDcpo.isEquivalence_inverse
  (unitObservedIsTerminal hD).isTerminalObj EffectiveDcpo.ofObservedDcpo

end ApproximationPresentation

/-! ## `PtΣ` preserves limits -/

universe w w'

/-- `PtΣ : EDcpoΣ → AΣ` preserves limits. Followed by the forgetful functor of `JΣ`-algebras,
which reflects limits, it is the right adjoint of `FΣ ⊣ PtΣ` (Theorem 4.32). -/
theorem pointComparison_preservesLimits (hD : IsDominance ρ σ) :
    PreservesLimitsOfSize.{w, w'} (pointComparison hD) := by
  have e : pointComparison hD ⋙ Monad.forget (Admitted.monad ρ σ) ≅ effectivePoints ρ σ :=
    NatIso.ofComponents (fun _ => Iso.refl _) fun _ => by
      simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
      rfl
  have : PreservesLimitsOfSize.{w, w'} (effectivePoints ρ σ) :=
    (effectivePointAdj hD).rightAdjoint_preservesLimits
  have : PreservesLimitsOfSize.{w, w'} (pointComparison hD ⋙ Monad.forget _) :=
    preservesLimits_of_natIso e.symm
  exact preservesLimits_of_reflects_of_preserves _ (Monad.forget _)

namespace SearchablePresentation

open ApproximationPresentation

variable (hD : IsDominance ρ σ)

/-! ## The terminal presentation -/

/-- The one-point searchable presentation. -/
abbrev unit : SearchablePresentation hD := ⟨ApproximationPresentation.unit ρ, IsSearchable.unit hD⟩

/-- The one-point presentation is terminal: completion is fully faithful (Theorem 4.46), so it
reflects the terminal object `D_1`. -/
def unitIsTerminal : IsTerminal (unit hD) :=
  IsTerminal.isTerminalOfObj (toEffective hD) _ (unitEffectiveIsTerminal hD)

/-! ## The product presentation -/

variable (P Q : SearchablePresentation hD)

/-- The product of searchable presentations (Appendix C.4). -/
abbrev product : SearchablePresentation hD :=
  ⟨P.pres.prod Q.pres, IsSearchable.prod hD P.searchable Q.searchable⟩

/-- The first projection matrix `(b, c) ↦ r(b)`. -/
def productFst : product hD P Q ⟶ P :=
  ⟨P.pres.fstMatrix Q.pres, fstMatrix_isRoundedArrow, fstMatrix_admissible P.searchable⟩

/-- The second projection matrix `(b, c) ↦ s(c)`. -/
def productSnd : product hD P Q ⟶ Q :=
  ⟨P.pres.sndMatrix Q.pres, sndMatrix_isRoundedArrow, sndMatrix_admissible Q.searchable⟩

/-- **Proposition C.4.1**: the completion of the product presentation, with the completed
projections, is a product in `EDcpoΣ`. -/
def effectiveProductIsLimit :
    IsLimit (BinaryFan.mk ((toEffective hD).map (productFst hD P Q))
      ((toEffective hD).map (productSnd hD P Q))) :=
  effectiveProdIsLimit hD P.searchable Q.searchable

/-- The product presentation is a binary product of searchable presentations, since completion
is fully faithful. -/
def productIsLimit : IsLimit (BinaryFan.mk (productFst hD P Q) (productSnd hD P Q)) :=
  isLimitOfReflectsOfMapIsLimit (toEffective hD) _ _ (effectiveProductIsLimit hD P Q)

instance : HasTerminal (SearchablePresentation hD) := (unitIsTerminal hD).hasTerminal

instance : HasBinaryProducts (SearchablePresentation hD) :=
  @hasBinaryProducts_of_hasLimit_pair _ _ fun {P Q} =>
    HasLimit.mk ⟨_, productIsLimit hD P Q⟩

instance : HasFiniteProducts (SearchablePresentation hD) :=
  hasFiniteProducts_of_has_binary_and_terminal

/-! ## Completion and Kleisli splitting preserve finite products -/

instance : PreservesLimit (pair P Q) (toEffective hD) :=
  preservesLimit_of_preserves_limit_cone (productIsLimit hD P Q)
    ((isLimitMapConeBinaryFanEquiv _ _ _).symm (effectiveProductIsLimit hD P Q))

instance : PreservesLimitsOfShape (Discrete WalkingPair) (toEffective hD) where
  preservesLimit {K} := preservesLimit_of_iso_diagram _ (diagramIsoPair K).symm

instance : PreservesLimitsOfShape (Discrete.{0} PEmpty) (toEffective hD) where
  preservesLimit {K} := by
    have : PreservesLimit (Functor.empty.{0} (SearchablePresentation hD)) (toEffective hD) :=
      preservesLimit_of_preserves_limit_cone (unitIsTerminal hD)
        ((isLimitMapConeEmptyConeEquiv _ _).symm (unitEffectiveIsTerminal hD))
    exact preservesLimit_of_iso_diagram _ (Functor.emptyExt (Functor.empty.{0} _) K)

/-- **Theorem 5.22**, finite products: completion `D_(-)` preserves finite products. -/
instance preservesFiniteProducts_toEffective : PreservesFiniteProducts (toEffective hD) :=
  .of_preserves_binary_and_terminal _

instance : PreservesLimitsOfSize.{0, 0} (pointComparison hD) :=
  pointComparison_preservesLimits hD

instance : PreservesLimitsOfShape (Discrete WalkingPair) (kleisliSplitting hD) :=
  preservesLimitsOfShape_of_natIso (splittingComparison hD).symm

instance : PreservesLimitsOfShape (Discrete.{0} PEmpty) (kleisliSplitting hD) :=
  preservesLimitsOfShape_of_natIso (splittingComparison hD).symm

/-- **Theorem 5.22**, finite products: Kleisli splitting preserves finite products. -/
instance preservesFiniteProducts_kleisliSplitting :
    PreservesFiniteProducts (kleisliSplitting hD) :=
  .of_preserves_binary_and_terminal _

/-! ## Bases in a class closed under finite products -/

/-- A class of basis carriers containing `1` and closed under binary products. -/
structure ClosedUnderFiniteProducts (M : ObjectProperty C) : Prop where
  unit : M (𝟙_ C)
  tensor : ∀ {X Y : C}, M X → M Y → M (X ⊗ Y)

variable {M : ObjectProperty C} (hM : ClosedUnderFiniteProducts M)

namespace ApOf

include hM

/-- The one-point presentation, with basis in `M`. -/
abbrev unit : ApOf hD M := ⟨SearchablePresentation.unit hD, hM.unit⟩

/-- The one-point presentation is terminal in `Ap_Σ,M`. -/
def unitIsTerminal : IsTerminal (unit hD hM) :=
  IsTerminal.isTerminalOfObj (ObjectProperty.ι _) _ (SearchablePresentation.unitIsTerminal hD)

/-- The product presentation, with basis in `M`. -/
abbrev product (P Q : ApOf hD M) : ApOf hD M :=
  ⟨SearchablePresentation.product hD P.obj Q.obj, hM.tensor P.property Q.property⟩

/-- The product presentation is a binary product in `Ap_Σ,M`. -/
def productIsLimit (P Q : ApOf hD M) :
    IsLimit (BinaryFan.mk (P := product hD hM P Q)
      (ObjectProperty.homMk (productFst hD P.obj Q.obj))
      (ObjectProperty.homMk (productSnd hD P.obj Q.obj))) :=
  isLimitOfReflectsOfMapIsLimit (ObjectProperty.ι _) _ _
    (SearchablePresentation.productIsLimit hD P.obj Q.obj)

theorem hasFiniteProducts : HasFiniteProducts (ApOf hD M) := by
  have : HasTerminal (ApOf hD M) := (unitIsTerminal hD hM).hasTerminal
  have : HasBinaryProducts (ApOf hD M) :=
    @hasBinaryProducts_of_hasLimit_pair _ _ fun {P Q} =>
      HasLimit.mk ⟨_, productIsLimit hD hM P Q⟩
  exact hasFiniteProducts_of_has_binary_and_terminal

/-- The inclusion of `Ap_Σ,M` into searchable presentations preserves finite products. -/
theorem preservesFiniteProducts_ι :
    PreservesFiniteProducts (ObjectProperty.ι fun P : SearchablePresentation hD =>
      M P.pres.B.carrier) := by
  have := hasFiniteProducts hD hM
  have hpair : ∀ P Q : ApOf hD M, PreservesLimit (pair P Q) (ObjectProperty.ι _) := fun P Q =>
    preservesLimit_of_preserves_limit_cone (productIsLimit hD hM P Q)
      ((isLimitMapConeBinaryFanEquiv _ _ _).symm (SearchablePresentation.productIsLimit hD _ _))
  have : PreservesLimitsOfShape (Discrete WalkingPair)
      (ObjectProperty.ι fun P : SearchablePresentation hD => M P.pres.B.carrier) :=
    ⟨fun {K} => by
      have := hpair (K.obj ⟨.left⟩) (K.obj ⟨.right⟩)
      exact preservesLimit_of_iso_diagram _ (diagramIsoPair K).symm⟩
  have : PreservesLimitsOfShape (Discrete.{0} PEmpty)
      (ObjectProperty.ι fun P : SearchablePresentation hD => M P.pres.B.carrier) :=
    ⟨fun {K} => by
      have : PreservesLimit (Functor.empty.{0} (ApOf hD M)) (ObjectProperty.ι _) :=
        preservesLimit_of_preserves_limit_cone (unitIsTerminal hD hM)
          ((isLimitMapConeEmptyConeEquiv _ _).symm (SearchablePresentation.unitIsTerminal hD))
      exact preservesLimit_of_iso_diagram _ (Functor.emptyExt (Functor.empty.{0} _) K)⟩
  exact .of_preserves_binary_and_terminal _

/-- **Theorem 5.22**, finite products: on `Ap_Σ,M`, completion into `EDcpoΣ` preserves finite
products. -/
theorem preservesFiniteProducts_semantic :
    PreservesFiniteProducts (ObjectProperty.ι (fun P : SearchablePresentation hD =>
      M P.pres.B.carrier) ⋙ toEffective hD) := by
  have := preservesFiniteProducts_ι hD hM
  infer_instance

/-- **Theorem 5.22**, finite products: on `Ap_Σ,M`, Kleisli splitting into `AΣ` preserves finite
products. -/
theorem preservesFiniteProducts_splitting :
    PreservesFiniteProducts (ObjectProperty.ι (fun P : SearchablePresentation hD =>
      M P.pres.B.carrier) ⋙ kleisliSplitting hD) := by
  have := preservesFiniteProducts_ι hD hM
  infer_instance

/-- Finite products of `Search_Σ,M` are those of `EDcpoΣ`: its inclusion preserves them. -/
theorem preservesFiniteProducts_searchι :
    PreservesFiniteProducts (ObjectProperty.ι fun D : EffectiveDcpo ρ σ =>
      ∃ P : SearchablePresentation hD, M P.pres.B.carrier ∧
        Nonempty ((toEffective hD).obj P ≅ D)) := by
  have := preservesFiniteProducts_semantic hD hM
  have e : (semanticEquiv hD M).inverse ⋙
      (ObjectProperty.ι (fun P : SearchablePresentation hD => M P.pres.B.carrier) ⋙
        toEffective hD) ≅ ObjectProperty.ι _ :=
    Functor.isoWhiskerLeft _ (ObjectProperty.liftCompιIso _ _ _).symm ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (semanticEquiv hD M).counitIso _ ≪≫ Functor.leftUnitor _
  exact ⟨fun _ => preservesLimitsOfShape_of_natIso e⟩

/-- Finite products of `A_Σ,sp` are those of `AΣ`: its inclusion preserves them. -/
theorem preservesFiniteProducts_splitι :
    PreservesFiniteProducts (ObjectProperty.ι fun X : (Admitted.monad ρ σ).Algebra =>
      ∃ P : SearchablePresentation hD, M P.pres.B.carrier ∧
        Nonempty ((kleisliSplitting hD).obj P ≅ X)) := by
  have := preservesFiniteProducts_splitting hD hM
  have e : (splittingEquiv hD M).inverse ⋙
      (ObjectProperty.ι (fun P : SearchablePresentation hD => M P.pres.B.carrier) ⋙
        kleisliSplitting hD) ≅ ObjectProperty.ι _ :=
    Functor.isoWhiskerLeft _ (ObjectProperty.liftCompιIso _ _ _).symm ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (splittingEquiv hD M).counitIso _ ≪≫ Functor.leftUnitor _
  exact ⟨fun _ => preservesLimitsOfShape_of_natIso e⟩

end ApOf

end SearchablePresentation

end EffectiveDomainTheory
