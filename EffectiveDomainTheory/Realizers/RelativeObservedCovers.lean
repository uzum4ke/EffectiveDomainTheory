import EffectiveDomainTheory.Realizers.ObservedCoverModels
import EffectiveDomainTheory.Realizers.RelativeGeneralPresentation
import EffectiveDomainTheory.DomainTheory.CoverHomObjects

/-!
# Tracked observed directed-cover presentations (Theorem 26.5)

*Theorem 26.5.* In `RT(B, A)`, tracked observed directed-cover presentations and their
interpreted completion maps characterize all effective dcpos and effective Scott maps.
Empty-cover presentations characterize all algebraic effective dcpos. These comparisons
preserve and reflect equality of maps and commute with parameter substitution and refinement
of presentations.

A tracked presentation is a split external model of the observed directed-cover theory
`ocTheory` of §26.3, in the sense of Theorem 26.4 (`TrackedCovPresentation`). Its
interpretation (`interpretCov`) interprets the generating data by Theorem 26.4, takes the
internal observation closure, and forms the observed presentation
(`OCModel.toObservedPresentation`). Its arrows are the interpreted completion maps, the arrows
of `Cov_Σ` between the interpretations (`TrackedCov`). Completion (`trackedCompletion`) is an
equivalence onto the effective dcpos (`trackedCovEquiv`). It is fully faithful by Theorem 16.3
and essentially surjective by the canonical presentation of Theorem 16.4
(`ObservedCoverTheory.ofPresentation`) and Theorem 26.4.

*Arrows* (`TrackedCovArrow`). An arrow is presented by its map from the source generators into
the completed target, on projective covers (`TrackedLift`, Proposition 26.7). It comes with
tracked proof-name transformations (`TrackedLE`, Corollary 25.4) for monotonicity, cover
preservation and observation preservation (`monoRel`, `respectsRel`, `preservesRel`). Their
regular images give exactly the conditions of the universal property (Theorem 16.3).
Conversely every arrow restricts to such a map on generators and lifts with these proofs by
projectivity. Extension and restriction are inverse on arrows modulo equality of
interpretations (`TrackedCovArrow.interpretEquiv`).

*Empty covers* (`TrackedIsEmptyCover`). Without cover indices the completion is the free
algebra `T̂(P, O_P)`, so it is algebraic (Theorem 15.1). Conversely every algebraic effective
dcpo is presented without covers. Empty-cover tracked presentations are therefore equivalent
to `AlgED_Σ` (`emptyCoverEquiv`), and by Theorem 15.3 to the Kleisli category whose arrows are
the maps of (15.1) (`emptyCoverKleisliEquiv`).

*Parameters and refinement.* The comparison on arrows is Theorem 16.3 on internal hom-objects
(`trackedHomObjectIso`), natural in the target. It therefore holds for families over every
parameter and commutes with substitution (`trackedFamilyEquiv`, `trackedFamilyEquiv_subst`).
Refinements of a presentation, tracked isomorphisms of external models, preserve the
interpreted presentation up to isomorphism in `Cov_Σ` (`refinementIso`). The chosen covers
of the completed target do not matter (`TrackedCovArrow.coverIndependence`).
-/

noncomputable section

universe u v

namespace EffectiveDomainTheory.Relative

open EffectiveTopos EffectiveTopos.Computability EffectiveTopos.Realizability
open EffectiveTopos.RealizabilityObject
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory
open IndexedLogic InternalLogic
open CoherentSignature (Signature Theory Var ctx ctxMap tuple Structure Model)
open ObservedCoverTheory

variable {A : Type u} (p : RelativePCA A)

/-! ## Initial objects of `RT(B, A)` -/

section Initial

variable {p}

/-- The quotient of an empty partitioned assembly is initial: every map out of it lifts to
the unique assembly map out of the empty assembly. -/
def isInitial_quotientObject_of_isEmpty (E : Assembly.{u, max u v} p) [IsEmpty E]
    [Assembly.IsPartitioned E] : IsInitial (Assembly.quotientObject E) :=
  IsInitial.ofUniqueHom
    (fun Y => Assembly.quotientMap (emptyDesc E (CoverOf.nonempty Y).some.names) ≫
      (CoverOf.nonempty Y).some.cover)
    (fun Y m => by
      obtain ⟨g, hg⟩ := exists_lift_of_partitioned (CoverOf.nonempty Y).some.cover m
      obtain ⟨k, rfl⟩ := Assembly.embedding_full g
      rw [← hg]
      exact congrArg (· ≫ _) (congrArg Assembly.quotientMap
        (Assembly.Hom.ext fun x => isEmptyElim x)))

/-- A regular epimorphism out of an initial object has an initial target: initial objects
of `RT(B, A)` are strict, so every map out of the kernel pair agrees. -/
def isInitial_of_regularEpi {I Y : RealizabilityObject.{u, max u v} p} (e : I ⟶ Y)
    [IsRegularEpi e] (hI : IsInitial I) : IsInitial Y :=
  IsInitial.ofUniqueHom
    (fun Z => (exists_desc_of_regularEpi e (hI.to Z) fun a _ _ => by
      have : IsIso a := strict_initial hI a
      exact (hI.ofIso (asIso a).symm).hom_ext _ _).choose)
    (fun Z m => by
      apply (cancel_epi e).mp
      rw [(exists_desc_of_regularEpi e (hI.to Z) fun a _ _ => by
        have : IsIso a := strict_initial hI a
        exact (hI.ofIso (asIso a).symm).hom_ext _ _).choose_spec]
      exact hI.hom_ext _ _)

variable (p) in
/-- The empty assembly. -/
def emptyAssembly : Assembly.{u, max u v} p :=
  Assembly.restrict (Assembly.partitionedUnit p) fun _ => False

instance : IsEmpty (emptyAssembly.{u, v} p) := ⟨fun x => x.property⟩

instance : Assembly.IsPartitioned (emptyAssembly.{u, v} p) :=
  Assembly.isPartitioned_restrict _ _

variable (p) in
/-- An initial object of `RT(B, A)`. -/
def isInitialEmpty : IsInitial (Assembly.quotientObject (emptyAssembly.{u, v} p)) :=
  isInitial_quotientObject_of_isEmpty _

end Initial

/-! ## Tracked presentations and their completion -/

/-- **Tracked observed directed-cover presentations**: split external models of the observed
directed-cover theory, in the sense of Theorem 26.4. -/
abbrev TrackedCovPresentation := GenModel.{u, v} p ocTheory

/-- Observed presentations in `RT(B, A)`. -/
abbrev RTObservedPresentation :=
  ObservedPresentation (C := RealizabilityObject.{u, max u v} p) truthRepresentation
    (sigmaTruth.{u, v} p)

/-- Effective dcpos in `RT(B, A)`. -/
abbrev RTEffectiveDcpo :=
  EffectiveDcpo (C := RealizabilityObject.{u, max u v} p) truthRepresentation
    (sigmaTruth.{u, v} p)

/-- The interpreted observed presentation: interpret the generating data by Theorem 26.4, take
the internal observation closure and the directed-cover data. -/
def interpretCov (X : TrackedCovPresentation.{u, v} p) : RTObservedPresentation.{u, v} p :=
  OCModel.toObservedPresentation ((internalizeGen.{u, v} p ocTheory).obj X)

/-- The category of tracked presentations with their interpreted completion maps: an arrow
`X → Y` is an arrow of `Cov_Σ` between the interpretations, a monotone map from the generators
of `X` into the completion of `Y` respecting the covers and pulling observations back. -/
abbrev TrackedCov := InducedCategory (RTObservedPresentation.{u, v} p) (interpretCov.{u, v} p)

/-- The interpreted completion maps `X → Y`, the arrows of `TrackedCov`. -/
abbrev TrackedCovHom (X Y : TrackedCovPresentation.{u, v} p) : Type _ :=
  @Quiver.Hom (TrackedCov.{u, v} p) _ X Y

/-- The completion of tracked presentations. -/
def trackedCompletion : TrackedCov.{u, v} p ⥤ RTEffectiveDcpo.{u, v} p :=
  inducedFunctor _ ⋙ ObservedPresentation.covEquivEffective.functor

instance : (trackedCompletion.{u, v} p).Full := by
  unfold trackedCompletion; infer_instance

/-- The comparison preserves and reflects equality of maps. -/
instance : (trackedCompletion.{u, v} p).Faithful := by
  unfold trackedCompletion; infer_instance

/-- Every effective dcpo is the completion of a tracked presentation: take its canonical
presentation (Theorem 16.4), regard it as an internal model of `ocTheory`, and present that
model externally (Theorem 26.4). -/
instance : (trackedCompletion.{u, v} p).EssSurj where
  mem_essImage D := by
    let X₀ := ObservedPresentation.covEquivEffective.inverse.obj D
    let F := internalizeGen.{u, v} p ocTheory
    let G := F.objPreimage (ofPresentation X₀)
    exact ⟨G, ⟨ObservedPresentation.covEquivEffective.functor.mapIso
      (OCModel.isoOfIso (F.objObjPreimageIso (ofPresentation X₀)) ≪≫ ofPresentationIso X₀) ≪≫
        ObservedPresentation.covEquivEffective.counitIso.app D⟩⟩

instance : (trackedCompletion.{u, v} p).IsEquivalence where

/-- **Theorem 26.5.** Tracked observed directed-cover presentations and their interpreted
completion maps are equivalent to the effective dcpos and effective Scott maps. -/
def trackedCovEquiv : TrackedCov.{u, v} p ≌ RTEffectiveDcpo.{u, v} p :=
  (trackedCompletion.{u, v} p).asEquivalence

variable {p} in
/-- The equivalence is locally ordered. -/
theorem trackedCompletion_order {X Y : TrackedCov.{u, v} p} (f g : X ⟶ Y) :
    (trackedCompletion p).map f ≤ (trackedCompletion p).map g ↔ f.hom ≤ g.hom :=
  ObservedPresentation.covEquivEffective_order f.hom g.hom

/-! ## Empty-cover presentations -/

section EmptyCovers

variable {p}

/-- An assembly whose quotient object maps to an initial object is empty: the composite into
the empty assembly is an assembly map. -/
theorem isEmpty_of_quotientObject {E : Assembly.{u, max u v} p}
    {I : RealizabilityObject.{u, max u v} p} (f : Assembly.quotientObject E ⟶ I)
    (hI : IsInitial I) : IsEmpty E := by
  obtain ⟨g, -⟩ := Assembly.embedding_full
    (f ≫ hI.to (Assembly.quotientObject (emptyAssembly.{u, v} p)))
  exact ⟨fun x => (g.toFun x).property⟩

variable (p) in
/-- **Empty-cover tracked presentations**: presentations without cover-index names. -/
def TrackedIsEmptyCover (X : TrackedCovPresentation.{u, v} p) : Prop :=
  IsEmpty (X.sorts OCSort.idx).names

/-- A tracked presentation has no cover-index names exactly when its interpreted presentation
has no covers. -/
theorem trackedIsEmptyCover_iff (X : TrackedCovPresentation.{u, v} p) :
    TrackedIsEmptyCover p X ↔ (interpretCov p X).IsEmptyCover := by
  constructor
  · intro h
    have : IsEmpty (X.sorts OCSort.idx).names := h
    have hI : IsInitial (X.sorts OCSort.idx).eq.quotient :=
      isInitial_of_regularEpi (X.sorts OCSort.idx).eq.projection
        (isInitial_quotientObject_of_isEmpty (X.sorts OCSort.idx).names)
    exact ⟨hI⟩
  · rintro ⟨hI⟩
    exact isEmpty_of_quotientObject (X.sorts OCSort.idx).eq.projection hI

/-- A model isomorphism restricts to isomorphisms of carriers. -/
def modelCarrierIso {M N : InternalModel.{u, v} p ocTheory} (e : M ≅ N) (s : OCSort) :
    M.carrier s ≅ N.carrier s where
  hom := e.hom.map s
  inv := e.inv.map s
  hom_inv_id := OCModel.map_hom_inv e s
  inv_hom_id := OCModel.map_inv_hom e s

variable (p) in
/-- Empty-cover tracked presentations with their interpreted completion maps, a full
subcategory of tracked presentations. -/
abbrev EmptyCoverTrackedCov :=
  ObjectProperty.FullSubcategory fun X : TrackedCov.{u, v} p => TrackedIsEmptyCover p X

variable (p) in
/-- `AlgED_Σ` in `RT(B, A)`. -/
abbrev RTAlgebraicEffectiveDcpo :=
  AlgebraicEffectiveDcpo (C := RealizabilityObject.{u, max u v} p) truthRepresentation
    (sigmaTruth.{u, v} p)

variable (p) in
/-- Completion of empty-cover presentations: algebraic by Theorem 15.1. -/
def emptyCoverCompletion : EmptyCoverTrackedCov.{u, v} p ⥤ RTAlgebraicEffectiveDcpo.{u, v} p :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ trackedCompletion.{u, v} p) fun X =>
    ObservedPresentation.isAlgebraic_of_isEmptyCover
      ((trackedIsEmptyCover_iff (p := p) X.obj).mp X.property)

instance : (emptyCoverCompletion.{u, v} p).Full := by
  have h₃ : ((ObjectProperty.ι fun X : TrackedCov.{u, v} p => TrackedIsEmptyCover p X) ⋙
    trackedCompletion.{u, v} p).Full := inferInstance
  exact ObjectProperty.instFullFullSubcategoryLift _ _ _

/-- The comparison preserves and reflects equality of maps. -/
instance : (emptyCoverCompletion.{u, v} p).Faithful := by
  have h₃ : ((ObjectProperty.ι fun X : TrackedCov.{u, v} p => TrackedIsEmptyCover p X) ⋙
    trackedCompletion.{u, v} p).Faithful := inferInstance
  exact ObjectProperty.instFaithfulFullSubcategoryLift _ _ _

/-- Every algebraic effective dcpo is the completion of an empty-cover tracked presentation:
present it without covers (Theorem 15.1), present that model externally (Theorem 26.4), and
transport initiality of the index carrier along the model isomorphism. -/
instance : (emptyCoverCompletion.{u, v} p).EssSurj where
  mem_essImage D := by
    obtain ⟨X, ⟨hX⟩, ⟨φ⟩⟩ :=
      ObservedPresentation.exists_emptyCover (isInitialEmpty.{u, v} p) D.obj D.property
    let F := internalizeGen.{u, v} p ocTheory
    let e := F.objObjPreimageIso (ofPresentation X)
    have hG : TrackedIsEmptyCover p (F.objPreimage (ofPresentation X)) :=
      (trackedIsEmptyCover_iff _).mpr ⟨hX.ofIso (modelCarrierIso e OCSort.idx).symm⟩
    exact ⟨⟨F.objPreimage (ofPresentation X), hG⟩, ⟨ObjectProperty.isoMk _
      (ObservedPresentation.covEquivEffective.functor.mapIso
        (OCModel.isoOfIso e ≪≫ ofPresentationIso X) ≪≫ φ)⟩⟩

instance : (emptyCoverCompletion.{u, v} p).IsEquivalence where

variable (p) in
/-- **Theorem 26.5**, algebraic clause: empty-cover tracked presentations are equivalent to the
algebraic effective dcpos. -/
def emptyCoverEquiv : EmptyCoverTrackedCov.{u, v} p ≌ RTAlgebraicEffectiveDcpo.{u, v} p :=
  (emptyCoverCompletion.{u, v} p).asEquivalence

/-- The algebraic equivalence is locally ordered. -/
theorem emptyCoverCompletion_order {X Y : EmptyCoverTrackedCov.{u, v} p} (f g : X ⟶ Y) :
    (emptyCoverCompletion p).map f ≤ (emptyCoverCompletion p).map g ↔ f.hom.hom ≤ g.hom.hom :=
  trackedCompletion_order f.hom g.hom

variable (p) in
/-- **Theorem 26.5** with Theorem 15.3: empty-cover tracked presentations are equivalent to the
Kleisli category of the observed ideal completion, whose arrows are the maps of (15.1). -/
def emptyCoverKleisliEquiv : EmptyCoverTrackedCov.{u, v} p ≌
    ObservedKleisli (C := RealizabilityObject.{u, max u v} p) truthRepresentation
      (sigmaTruth.{u, v} p) :=
  (emptyCoverEquiv.{u, v} p).trans algebraicEquiv.symm

end EmptyCovers

/-! ## Tracked inclusions (Corollary 25.4) -/

section TrackedInclusions

variable {p}

/-- A tracked inclusion of a proof-covered relation `R` into a relation `S` over the same
names: proof names for `S` and a tracked proof-name transformation commuting with the
endpoints (Corollary 25.4). -/
structure TrackedLE {P : Assembly.{u, max u v} p} {Z : RealizabilityObject.{u, max u v} p}
    {q : Assembly.quotientObject P ⟶ Z} {R : Subobject Z} (N : ProofCover q R)
    (S : Subobject Z) where
  /-- The proof names of `S`. -/
  proofs : ProofCover q S
  /-- The proof-name transformation. -/
  transform : N.obj ⟶ proofs.obj
  transform_endpoint : transform ≫ proofs.endpoint = N.endpoint

namespace TrackedLE

variable {P : Assembly.{u, max u v} p} {Z : RealizabilityObject.{u, max u v} p}
  {q : Assembly.quotientObject P ⟶ Z} [IsRegularEpi q] {R : Subobject Z} {N : ProofCover q R}
  {S : Subobject Z}

/-- The regular image of a tracked inclusion is the inclusion (Corollary 25.4). -/
theorem le (t : TrackedLE N S) : R ≤ S :=
  (N.le_iff t.proofs).mpr ⟨t.transform, t.transform_endpoint⟩

variable (N S) in
/-- Every inclusion is tracked, with any proof names (Corollary 25.4). -/
theorem nonempty_iff : Nonempty (TrackedLE N S) ↔ R ≤ S := by
  refine ⟨fun ⟨t⟩ => t.le, fun h => ?_⟩
  obtain ⟨M⟩ := ProofCover.nonempty q S
  obtain ⟨t, ht⟩ := (N.le_iff M).mp h
  exact ⟨⟨M, t, ht⟩⟩

end TrackedLE

end TrackedInclusions

/-! ## Tracked arrows -/

section Arrows

variable {p}

/-- The generator names of a tracked presentation, covering its interpreted generators. -/
def genCoverOf (X : TrackedCovPresentation.{u, v} p) :
    CoverOf (interpretCov p X).pres.base.carrier where
  names := (X.sorts OCSort.gen).names
  cover := (X.sorts OCSort.gen).eq.projection
  regularEpi := (inferInstance : IsRegularEpi (X.sorts OCSort.gen).eq.projection)

/-- The completed target `D_C(P)` of a tracked presentation. -/
abbrev completedDcpo (Y : TrackedCovPresentation.{u, v} p) := (interpretCov p Y).completion

variable (X Y : TrackedCovPresentation.{u, v} p)

/-- Monotonicity, as a relation on the order context: the pairs `(a, b)` of generators with
`f(a) ≤ f(b)` in the completed target. -/
def monoRel (f : (interpretCov p X).pres.base.carrier ⟶ (completedDcpo Y).dcpo.A.carrier) :
    Subobject ((𝟙_ _ ⊗ (interpretCov p X).pres.base.carrier) ⊗
      (interpretCov p X).pres.base.carrier) :=
  pull (lift (fst _ _ ≫ snd _ _ ≫ f) (snd _ _ ≫ f)) (completedDcpo Y).dcpo.A.matrix

/-- Cover preservation, as a relation on cover indices: `f(ℓ(c)) ≤ ⊔ f(I_c)`. -/
def respectsRel (f : (interpretCov p X).pres.base ⟶ (completedDcpo Y).dcpo.A) :
    Subobject (interpretCov p X).pres.index :=
  pull (lift ((interpretCov p X).pres.endpoint ≫ f.arrow)
      ((interpretCov p X).pres.cover ≫
        (Ideal.completionFunctor.map f ≫ (completedDcpo Y).dcpo.a).arrow))
    (completedDcpo Y).dcpo.A.matrix

/-- Observation preservation, as a relation on observations of the completed target: those
whose pullback `V f` lies in the source observation closure. -/
def preservesRel (f : (interpretCov p X).pres.base ⟶ (completedDcpo Y).dcpo.A) :
    Subobject ((completedDcpo Y).obs : RealizabilityObject.{u, max u v} p) :=
  pull ((completedDcpo Y).obs.arrow ≫ Upper.comap f) (interpretCov p X).obs

variable {X Y}

/-- The order proofs of the source map into `monoRel` exactly when `f` is monotone. -/
theorem le_monoRel_iff
    (f : (interpretCov p X).pres.base.carrier ⟶ (completedDcpo Y).dcpo.A.carrier) :
    X.rel OCRel.le ≤ monoRel X Y f ↔
      ∀ ⦃T : RealizabilityObject.{u, max u v} p⦄ {x y : T ⟶ (interpretCov p X).pres.base.carrier},
        (interpretCov p X).pres.base.relates x y →
          (completedDcpo Y).dcpo.A.relates (x ≫ f) (y ≫ f) := by
  constructor
  · intro h T x y hxy
    have h₁ : (X.rel OCRel.le).Factors (lift (lift (toUnit T) x) y) :=
      (OCModel.relates_base ((internalizeGen.{u, v} p ocTheory).obj X) x y).mp hxy
    have h₂ : (monoRel X Y f).Factors (lift (lift (toUnit T) x) y) :=
      Subobject.factors_of_le _ h h₁
    have h₃ := (holds_pull _ _ _).mp h₂
    have e : (lift (lift (toUnit T) x) y ≫ lift (fst _ _ ≫ snd _ _ ≫ f) (snd _ _ ≫ f) :
        T ⟶ _) = lift (x ≫ f) (y ≫ f) := by
      simp
    exact (Iff.of_eq (congrArg (completedDcpo Y).dcpo.A.matrix.Factors e)).mp h₃
  · intro h
    have key : ∀ ⦃T : RealizabilityObject.{u, max u v} p⦄
        (c : T ⟶ (𝟙_ _ ⊗ (interpretCov p X).pres.base.carrier) ⊗
          (interpretCov p X).pres.base.carrier),
        (X.rel OCRel.le).Factors c → (monoRel X Y f).Factors c := by
      intro T c hc
      have eta : (lift (lift (toUnit T) (c ≫ fst _ _ ≫ snd _ _)) (c ≫ snd _ _) :
          T ⟶ (𝟙_ _ ⊗ (interpretCov p X).pres.base.carrier) ⊗
            (interpretCov p X).pres.base.carrier) = c := by
        apply CartesianMonoidalCategory.hom_ext
        · rw [lift_fst]
          apply CartesianMonoidalCategory.hom_ext
          · exact toUnit_unique _ _
          · rw [lift_snd, Category.assoc]
        · rw [lift_snd]
      have hxy : (interpretCov p X).pres.base.relates (c ≫ fst _ _ ≫ snd _ _) (c ≫ snd _ _) :=
        (OCModel.relates_base ((internalizeGen.{u, v} p ocTheory).obj X) _ _).mpr
          ((Iff.of_eq (congrArg (X.rel OCRel.le).Factors eta)).mpr hc)
      refine (holds_pull _ _ _).mpr ?_
      rw [comp_lift]
      simpa only [Category.assoc] using h hxy
    exact le_iff_holds.mpr fun T c hc => key c hc

/-- The cover indices all have proofs exactly when `f` respects the covers. -/
theorem top_le_respectsRel_iff (f : (interpretCov p X).pres.base ⟶ (completedDcpo Y).dcpo.A) :
    ⊤ ≤ respectsRel X Y f ↔ (interpretCov p X).pres.Respects (D := (completedDcpo Y).dcpo) f := by
  constructor
  · intro h T c
    have h₁ := (holds_pull _ _ _).mp (Subobject.factors_of_le c h (holds_top c))
    rw [comp_lift] at h₁
    exact h₁
  · intro h
    refine le_iff_holds.mpr fun T c _ => (holds_pull _ _ _).mpr ?_
    rw [comp_lift]
    exact h c

/-- The target observations all have proofs exactly when `f` pulls observations back into the
source observation closure. -/
theorem top_le_preservesRel_iff
    (f : (interpretCov p X).pres.base ⟶ (completedDcpo Y).dcpo.A) :
    ⊤ ≤ preservesRel X Y f ↔
      ∀ ⦃T : RealizabilityObject.{u, max u v} p⦄
        (V : T ⟶ (Upper.obj (completedDcpo Y).dcpo.A).carrier),
        (completedDcpo Y).obs.Factors V → (interpretCov p X).obs.Factors (V ≫ Upper.comap f) := by
  constructor
  · intro h T V hV
    have h₁ := (holds_pull _ _ _).mp
      (Subobject.factors_of_le _ h (holds_top (Subobject.factorThru _ V hV)))
    rw [← Category.assoc, Subobject.factorThru_arrow] at h₁
    exact h₁
  · intro h
    refine le_iff_holds.mpr fun T e _ => (holds_pull _ _ _).mpr ?_
    rw [← Category.assoc]
    exact h _ (Subobject.factors_comp_arrow e)

variable (X Y) in
/-- **Tracked arrows** of tracked presentations (Theorem 26.5), relative to chosen covers `PD`
of the completed target and `PO` of its observations. A tracked arrow presents its map from
the source generators into the completed target on projective covers (`TrackedLift`,
Proposition 26.7). It also carries tracked proof-name transformations (Corollary 25.4) for
monotonicity, cover preservation and observation preservation. These express the actual
relations in the completed target and its observation object. -/
structure TrackedCovArrow (PD : CoverOf (completedDcpo Y).dcpo.A.carrier)
    (PO : CoverOf ((completedDcpo Y).obs : RealizabilityObject.{u, max u v} p)) where
  /-- The tracked map of source generator names into the completed target. -/
  lift : TrackedLift (genCoverOf X) PD
  /-- Monotonicity: source order proofs to order proofs in the completed target. -/
  monotone : TrackedLE (X.relCover OCRel.le) (monoRel X Y lift.interpret)
  /-- Cover preservation: cover-index names to proofs of `f(ℓ(c)) ≤ ⊔ f(I_c)`. -/
  respects : TrackedLE (ProofCover.top (X.sorts OCSort.idx).eq.projection)
    (respectsRel X Y (OmegaFunctor.ofArrow lift.interpret ((le_monoRel_iff _).mp monotone.le)))
  /-- Observation preservation: target observation names to proofs that their pullbacks are
  source observations. -/
  preserves : TrackedLE (ProofCover.top PO.cover)
    (preservesRel X Y (OmegaFunctor.ofArrow lift.interpret ((le_monoRel_iff _).mp monotone.le)))

namespace TrackedCovArrow

variable {PD : CoverOf (completedDcpo Y).dcpo.A.carrier}
  {PO : CoverOf ((completedDcpo Y).obs : RealizabilityObject.{u, max u v} p)}

/-- The monotone map of a tracked arrow, from the source generators to the completed target. -/
def map (a : TrackedCovArrow X Y PD PO) :
    (interpretCov p X).pres.base ⟶ (completedDcpo Y).dcpo.A :=
  OmegaFunctor.ofArrow a.lift.interpret ((le_monoRel_iff _).mp a.monotone.le)

/-- The regular images of the proof-name transformations are the conditions of the universal
property (Theorem 16.3). -/
theorem isObsMap (a : TrackedCovArrow X Y PD PO) :
    (interpretCov p X).IsObsMap (completedDcpo Y) a.map :=
  ⟨(top_le_respectsRel_iff a.map).mp a.respects.le,
    (top_le_preservesRel_iff a.map).mp a.preserves.le⟩

/-- The interpretation of a tracked arrow: its arrow of `Cov_Σ`, whose completion is the
interpreted completion map. -/
def interpret (a : TrackedCovArrow X Y PD PO) : TrackedCovHom p X Y :=
  InducedCategory.homMk ⟨a.map, a.isObsMap⟩

@[simp] theorem interpret_arrow (a : TrackedCovArrow X Y PD PO) :
    a.interpret.hom.val.arrow = a.lift.interpret := rfl

variable (PD PO) in
/-- Every interpreted completion map is tracked: restrict it to the generators, lift it on
the projective covers, and lift its three conditions to proof names by projectivity
(Corollary 25.4). -/
theorem exists_interpret (g : TrackedCovHom p X Y) :
    ∃ a : TrackedCovArrow X Y PD PO, a.interpret = g := by
  obtain ⟨l, hl⟩ := TrackedLift.exists_interpret_eq (genCoverOf X) PD g.hom.val.arrow
  have hm : X.rel OCRel.le ≤ monoRel X Y l.interpret :=
    (le_monoRel_iff _).mpr (by rw [hl]; exact fun _ _ _ h => g.hom.val.map_rel h)
  obtain ⟨m⟩ := (TrackedLE.nonempty_iff (X.relCover OCRel.le) _).mpr hm
  have hmap : (OmegaFunctor.ofArrow l.interpret ((le_monoRel_iff _).mp m.le) :
      (interpretCov p X).pres.base ⟶ (completedDcpo Y).dcpo.A) = g.hom.val :=
    OmegaFunctor.ext hl
  obtain ⟨r⟩ := (TrackedLE.nonempty_iff (ProofCover.top (X.sorts OCSort.idx).eq.projection)
    (respectsRel X Y (OmegaFunctor.ofArrow l.interpret ((le_monoRel_iff _).mp m.le)))).mpr
    ((top_le_respectsRel_iff _).mpr (by rw [hmap]; exact g.hom.property.respects))
  obtain ⟨o⟩ := (TrackedLE.nonempty_iff (ProofCover.top PO.cover)
    (preservesRel X Y (OmegaFunctor.ofArrow l.interpret ((le_monoRel_iff _).mp m.le)))).mpr
    ((top_le_preservesRel_iff _).mpr (by rw [hmap]; exact g.hom.property.preserves))
  exact ⟨⟨l, m, r, o⟩, InducedCategory.hom_ext (Subtype.ext hmap)⟩

/-- Two tracked arrows have the same interpretation iff their generator maps agree after the
target quotient (Proposition 26.7). -/
theorem interpret_eq_iff (a b : TrackedCovArrow X Y PD PO) :
    a.interpret = b.interpret ↔
      Assembly.quotientMap a.lift.val ≫ PD.cover = Assembly.quotientMap b.lift.val ≫ PD.cover := by
  rw [← TrackedLift.interpret_eq_iff]
  constructor
  · intro h
    exact congrArg (fun g : TrackedCovHom p X Y => g.hom.val.arrow) h
  · intro h
    exact InducedCategory.hom_ext (Subtype.ext (OmegaFunctor.ext h))

/-- Equality of interpretations is witnessed by tracked proof names of the kernel pair of the
target cover (Proposition 26.7). -/
theorem interpret_eq_iff_proofNames (E : ProofCover (𝟙 _) (TrackedLift.kernelRelation PD))
    (a b : TrackedCovArrow X Y PD PO) :
    a.interpret = b.interpret ↔ ∃ t : (X.sorts OCSort.gen).names ⟶ E.obj,
      t ≫ E.endpoint = Assembly.pairLift a.lift.val b.lift.val := by
  rw [interpret_eq_iff, ← TrackedLift.interpret_eq_iff]
  exact TrackedLift.interpret_eq_iff_proofNames E a.lift b.lift

variable (X Y PD PO) in
/-- Tracked arrows modulo equality of their generator maps after the target quotient. -/
def setoid : Setoid (TrackedCovArrow X Y PD PO) where
  r a b := Assembly.quotientMap a.lift.val ≫ PD.cover = Assembly.quotientMap b.lift.val ≫ PD.cover
  iseqv := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩

variable (X Y PD PO) in
/-- **Theorem 26.5**, arrows: extension and restriction are inverse correspondences between
tracked arrows modulo equality and the interpreted completion maps. -/
def interpretEquiv : Quotient (setoid X Y PD PO) ≃ (TrackedCovHom p X Y) where
  toFun := Quotient.lift interpret fun a b h => (interpret_eq_iff a b).mpr h
  invFun g := Quotient.mk _ (exists_interpret PD PO g).choose
  left_inv := by
    rintro ⟨a⟩
    apply Quotient.sound
    change Assembly.quotientMap _ ≫ PD.cover = _
    exact (interpret_eq_iff _ _).mp (exists_interpret PD PO a.interpret).choose_spec
  right_inv g := (exists_interpret PD PO g).choose_spec

/-- The chosen covers of the completed target do not matter: every tracked arrow over one
choice is equally interpreted by one over any other. -/
theorem coverIndependence (PD' : CoverOf (completedDcpo Y).dcpo.A.carrier)
    (PO' : CoverOf ((completedDcpo Y).obs : RealizabilityObject.{u, max u v} p))
    (a : TrackedCovArrow X Y PD PO) :
    ∃ a' : TrackedCovArrow X Y PD' PO', a'.interpret = a.interpret :=
  exists_interpret PD' PO' a.interpret

end TrackedCovArrow

end Arrows

/-! ## Parameters and refinement -/

section Parameters

variable {p}

variable (X Y : TrackedCovPresentation.{u, v} p) in
/-- **Theorem 26.5**, parameters: the comparison on arrows holds on internal hom-objects
(Theorem 16.3), so it holds for families of arrows over every parameter and commutes with
substitution. -/
def trackedHomObjectIso :
    ObservedDcpo.homObject (interpretCov p X).completion (interpretCov p Y).completion ≅
      ObservedPresentation.obsCoverHomObject (interpretCov p X) (interpretCov p Y).completion :=
  ObservedPresentation.obsCoverHomIso _ _

variable (X Y : TrackedCovPresentation.{u, v} p) in
/-- Families of interpreted completion maps over a parameter `Γ` are families of arrows of
`Cov_Σ` over `Γ`. -/
def trackedFamilyEquiv (Γ : RealizabilityObject.{u, max u v} p) :
    (Γ ⟶ (ObservedDcpo.homObject (interpretCov p X).completion
      (interpretCov p Y).completion).carrier) ≃
    (Γ ⟶ (ObservedPresentation.obsCoverHomObject (interpretCov p X)
      (interpretCov p Y).completion).carrier) where
  toFun φ := φ ≫ (trackedHomObjectIso X Y).hom.arrow
  invFun ψ := ψ ≫ (trackedHomObjectIso X Y).inv.arrow
  left_inv φ := by
    dsimp only
    rw [Category.assoc, ← OmegaFunctor.arrow_comp, Iso.hom_inv_id, OmegaFunctor.arrow_id,
      Category.comp_id]
  right_inv ψ := by
    dsimp only
    rw [Category.assoc, ← OmegaFunctor.arrow_comp, Iso.inv_hom_id, OmegaFunctor.arrow_id,
      Category.comp_id]

/-- The family comparison commutes with parameter substitution. -/
theorem trackedFamilyEquiv_subst (X Y : TrackedCovPresentation.{u, v} p)
    {Γ Δ : RealizabilityObject.{u, max u v} p} (s : Δ ⟶ Γ)
    (φ : Γ ⟶ (ObservedDcpo.homObject (interpretCov p X).completion
      (interpretCov p Y).completion).carrier) :
    trackedFamilyEquiv X Y Δ (s ≫ φ) = s ≫ trackedFamilyEquiv X Y Γ φ :=
  Category.assoc s φ (trackedHomObjectIso X Y).hom.arrow

/-- The hom-object comparison is natural in the target. -/
theorem trackedHomObjectIso_naturality (X : TrackedCovPresentation.{u, v} p)
    {Y Y' : TrackedCov.{u, v} p} (k : Y ⟶ Y') :
    ObservedDcpo.homPost (interpretCov p X).completion
        (ObservedPresentation.completionFunctor.map k.hom) ≫
      (trackedHomObjectIso X Y').hom =
    (trackedHomObjectIso X Y).hom ≫ ObservedPresentation.obsCoverPost (interpretCov p X)
        (ObservedPresentation.completionFunctor.map k.hom) :=
  ObservedPresentation.obsCoverHomIso_naturality _

/-- **Theorem 26.5**, refinement: a refinement of a tracked presentation, a tracked isomorphism
of external models, preserves the interpreted presentation up to isomorphism in `Cov_Σ`. -/
def refinementIso {X X' : TrackedCovPresentation.{u, v} p} (e : X ≅ X') :
    @Iso (TrackedCov.{u, v} p) _ X X' :=
  InducedCategory.isoMk (OCModel.isoOfIso ((internalizeGen.{u, v} p ocTheory).mapIso e))

end Parameters

end EffectiveDomainTheory.Relative
