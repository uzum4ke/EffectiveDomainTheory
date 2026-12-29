import EffectiveDomainTheory.Realizers.ApproximationModels
import EffectiveDomainTheory.Realizers.RelativePresentationTheorem
import EffectiveDomainTheory.Semidecidability.RelativeDominance

/-!
# Tracked effective bases (§26.4, §26.5, Theorem 29.1)

*The categories.* `ApMod p` is `Ap_Σ,mod`: effective bases in `RT(B, A)`
whose basis is modest, with the semidecidable approximable matrices as arrows. `ApTrk p` is
`Ap_trk`. Its objects are split external models of the approximation signature (`approxTheory`) in
the sense of Theorem 26.1. These carry PER presentations of the carrier, proof names for the order,
a saturated stream for the approximation relation, tracked witnesses of the sequents of §26.4,
and a split search operation. Its arrows are the interpreted approximable matrices.

*Objects.* Internalization identifies the tracked presentations with the internal ones
(`trackedApproxEquiv`). Full faithfulness holds by construction. Essential surjectivity applies
Theorem 26.1 to the model of a presentation (`ApModel.ofDiagram`).

*Approximable relations.* A tracked approximable relation from `X` to `Y` (`TrackedApproximableRel`)
is the external data of the rounded-map signature (`approximableMapTheory`) over `X` and `Y`. It
consists of a saturated stream for `m(b, c)` on pairs of names, together with tracked proof-name
transformations for the sequents of §26.5. The order and approximation sequents of the source
and target are those of `X` and `Y` (`pairData`). Its interpretation is the approximable matrix
classified by the stream (`TrackedApproximableRel.interpret`).
-/

noncomputable section

universe u v

namespace EffectiveDomainTheory.Relative

open EffectiveTopos EffectiveTopos.Computability EffectiveTopos.Realizability
open EffectiveTopos.RealizabilityObject
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality IndexedLogic InternalLogic
open CoherentSignature (Signature Theory Var ctx ctxMap tuple Structure Model)
open ApproximationTheory

variable {A : Type u} (p : RelativePCA A)

/-! ## The signatures -/

/-- The approximation signature of §26.4: one carrier, no edges. -/
abbrev approxTheory : Theory := apTheory (S := Unit) (E := Empty) Empty.elim Empty.elim

/-- The rounded-map signature of §26.5: a source carrier `false`, a target carrier `true`, and
one edge between them. -/
abbrev approximableMapTheory : Theory :=
  apTheory (S := Bool) (E := Unit) (fun _ => false) (fun _ => true)

/-! ## The categories `Ap_Σ,mod` and `Ap_trk` -/

/-- Effective bases in `RT(B, A)`. -/
abbrev RTEffectiveBasis := EffectiveBasis (rosoliniDominance.{u, v} (p := p))

/-- **`Ap_Σ,mod`**: effective bases with a modest basis, and their
semidecidable approximable matrices. -/
abbrev ApMod :=
  ObjectProperty.FullSubcategory fun P : RTEffectiveBasis.{u, v} p =>
    IsModestObject P.pres.B.carrier

/-- **tracked modest effective bases**: split external models of the
approximation signature (Theorem 26.1). -/
abbrev TrackedApprox := ExtModel.{u, v} p approxTheory

/-- The interpreted presentation of a tracked presentation. -/
def interpretAp (X : TrackedApprox.{u, v} p) : RTEffectiveBasis.{u, v} p :=
  ApModel.toEffectiveBasis X.toModel (rosoliniDominance.{u, v} (p := p)) ()

/-- **`Ap_trk`**: tracked presentations, with the interpreted approximable matrices as arrows. -/
abbrev ApTrk := InducedCategory (RTEffectiveBasis.{u, v} p) (interpretAp.{u, v} p)

/-- The arrows of `Ap_trk`. -/
abbrev ApTrkHom (X Y : TrackedApprox.{u, v} p) : Type _ := @Quiver.Hom (ApTrk.{u, v} p) _ X Y

/-- Internalization of tracked presentations. -/
def trackedApprox : ApTrk.{u, v} p ⥤ ApMod.{u, v} p :=
  ObjectProperty.lift _ (inducedFunctor (interpretAp.{u, v} p))
    fun X => perCarrier_modest X.per ()

instance : (trackedApprox.{u, v} p).Full := by
  have : (inducedFunctor (interpretAp.{u, v} p)).Full := inferInstance
  exact ObjectProperty.instFullFullSubcategoryLift _ _ _

instance : (trackedApprox.{u, v} p).Faithful := by
  have : (inducedFunctor (interpretAp.{u, v} p)).Faithful := inferInstance
  exact ObjectProperty.instFaithfulFullSubcategoryLift _ _ _

/-- Every modest effective basis is the interpretation of a tracked one: regard it as
an internal model of the approximation signature and present that externally (Theorem 26.1). -/
instance : (trackedApprox.{u, v} p).EssSurj where
  mem_essImage P := by
    let K : InternalModel.{u, v} p approxTheory :=
      ApModel.ofDiagram (fun _ : Unit => P.obj) (fun e => e.elim)
    have hK : ∀ s, IsModestObject (K.carrier s) := fun _ => P.property
    obtain ⟨X, ⟨φ⟩⟩ := exists_extModel K hK
    have e₁ := ApModel.presentationIso (rosoliniDominance.{u, v} (p := p)) φ ()
    have e₂ := ApModel.ofDiagramIso (src := (Empty.elim : Empty → Unit)) (tgt := Empty.elim)
      (fun _ : Unit => P.obj) (fun e => e.elim) ()
    exact ⟨X, ⟨ObjectProperty.isoMk _ (e₁ ≪≫ e₂)⟩⟩

instance : (trackedApprox.{u, v} p).IsEquivalence where

/-- **Theorem 29.1**, upper equivalence on objects: tracked modest effective
bases are equivalent to the internal ones. -/
def trackedApproxEquiv : ApTrk.{u, v} p ≌ ApMod.{u, v} p :=
  (trackedApprox.{u, v} p).asEquivalence

/-! ## Tracked approximable relations -/

section Rounded

variable {p}

/-- The PERs of the source carrier `false` and the target carrier `true`. -/
def pairPer (X Y : TrackedApprox.{u, v} p) : Bool → PER A
  | false => X.per ()
  | true => Y.per ()

variable (X Y : TrackedApprox.{u, v} p)

/-- A saturated stream on pairs of names `(b, c)`. -/
def IsSaturated (θ : ctxNames.{u, v} p (pairPer X Y) [true, false] ⟶ streams.{u, v} p) : Prop :=
  ∀ a b, ctxQuot p (pairPer X Y) [true, false] a = ctxQuot p (pairPer X Y) [true, false] b →
    a ∈ Hit θ → b ∈ Hit θ

/-- The external data of the rounded-map signature over `X` and `Y`: the order proof names,
approximation streams and search operations of the source and target, and a saturated stream
`θ` for `m(b, c)`. -/
def pairData (θ : ctxNames.{u, v} p (pairPer X Y) [true, false] ⟶ streams.{u, v} p)
    (hθ : IsSaturated X Y θ) : ExtData.{u, v} p approximableMapTheory where
  per := pairPer X Y
  opName ω := ω.elim
  op_ext ω := ω.elim
  relNames
    | .le false => X.relNames (.le ())
    | .le true => Y.relNames (.le ())
  relNames_partitioned
    | .le false => X.relNames_partitioned (.le ())
    | .le true => Y.relNames_partitioned (.le ())
  relEndpoint
    | .le false => X.relEndpoint (.le ())
    | .le true => Y.relEndpoint (.le ())
  transport
    | .le false => X.transport (.le ())
    | .le true => Y.transport (.le ())
  posStream
    | .approx false => X.posStream (.approx ())
    | .approx true => Y.posStream (.approx ())
    | .edge () => θ
  pos_saturated
    | .approx false => X.pos_saturated (.approx ())
    | .approx true => Y.pos_saturated (.approx ())
    | .edge () => hθ
  search
    | false, _ => X.search () trivial
    | true, _ => Y.search () trivial

variable {X Y} (θ : ctxNames.{u, v} p (pairPer X Y) [true, false] ⟶ streams.{u, v} p)
  (hθ : IsSaturated X Y θ)

/-! The source and target of `pairData` are `X` and `Y`. -/

theorem le_pair_false {T : RealizabilityObject.{u, max u v} p} (a b : T ⟶ X.toModel.carrier ()) :
    ApStructure.Le (pairData X Y θ hθ).toStructure false a b ↔
      ApStructure.Le X.toModel.toStructure () a b :=
  Iff.rfl

theorem le_pair_true {T : RealizabilityObject.{u, max u v} p} (a b : T ⟶ Y.toModel.carrier ()) :
    ApStructure.Le (pairData X Y θ hθ).toStructure true a b ↔
      ApStructure.Le Y.toModel.toStructure () a b :=
  Iff.rfl

theorem ap_pair_false {T : RealizabilityObject.{u, max u v} p} (a b : T ⟶ X.toModel.carrier ()) :
    ApStructure.Ap (pairData X Y θ hθ).toStructure false a b ↔
      ApStructure.Ap X.toModel.toStructure () a b :=
  Iff.rfl

theorem ap_pair_true {T : RealizabilityObject.{u, max u v} p} (a b : T ⟶ Y.toModel.carrier ()) :
    ApStructure.Ap (pairData X Y θ hθ).toStructure true a b ↔
      ApStructure.Ap Y.toModel.toStructure () a b :=
  Iff.rfl

/-- The interpreted relation `m(b, c)`, a family of target elements over source elements. -/
abbrev pairRelation :
    Subobject ((interpretAp p Y).pres.B.carrier ⊗ (interpretAp p X).pres.B.carrier) :=
  ApStructure.edgeMatrix (pairData X Y θ hθ).toStructure ()

theorem relates_source {T : RealizabilityObject.{u, max u v} p}
    (a b : T ⟶ (interpretAp p X).pres.B.carrier) :
    (interpretAp p X).pres.B.relates a b ↔
      ApStructure.Le (pairData X Y θ hθ).toStructure false a b :=
  (ApStructure.relates_base (ApModel.isEffective X.toModel).sortLaws () a b).trans
    (le_pair_false θ hθ a b).symm

theorem relates_target {T : RealizabilityObject.{u, max u v} p}
    (a b : T ⟶ (interpretAp p Y).pres.B.carrier) :
    (interpretAp p Y).pres.B.relates a b ↔
      ApStructure.Le (pairData X Y θ hθ).toStructure true a b :=
  (ApStructure.relates_base (ApModel.isEffective Y.toModel).sortLaws () a b).trans
    (le_pair_true θ hθ a b).symm

theorem approx_source {T : RealizabilityObject.{u, max u v} p}
    (a b : T ⟶ (interpretAp p X).pres.B.carrier) :
    (interpretAp p X).pres.Approx a b ↔
      ApStructure.Ap (pairData X Y θ hθ).toStructure false a b :=
  (ApStructure.approx_toPresentation (ApModel.isEffective X.toModel).sortLaws () a b).trans
    (ap_pair_false θ hθ a b).symm

theorem approx_target {T : RealizabilityObject.{u, max u v} p}
    (a b : T ⟶ (interpretAp p Y).pres.B.carrier) :
    (interpretAp p Y).pres.Approx a b ↔
      ApStructure.Ap (pairData X Y θ hθ).toStructure true a b :=
  (ApStructure.approx_toPresentation (ApModel.isEffective Y.toModel).sortLaws () a b).trans
    (ap_pair_true θ hθ a b).symm

theorem holds_pairRelation {T : RealizabilityObject.{u, max u v} p}
    (c : T ⟶ (interpretAp p Y).pres.B.carrier) (b : T ⟶ (interpretAp p X).pres.B.carrier) :
    Family.Holds (pairRelation θ hθ) c b ↔
      ApStructure.Edge (pairData X Y θ hθ).toStructure () b c :=
  ApStructure.factors_edgeMatrix (M := (pairData X Y θ hθ).toStructure) () c b

/-- The sequents of §26.5 hold for the combined data exactly when the interpreted relation is an
approximable relation from the presentation of `X` to that of `Y`. -/
theorem edgeLaws_iff_isApproximableRelation :
    ApStructure.EdgeLaws (pairData X Y θ hθ).toStructure ↔
      (interpretAp p X).pres.IsApproximableRelation (interpretAp p Y).pres (pairRelation θ hθ) := by
  constructor
  · intro EL
    exact
      { inhabited := fun _ b => (EL.inhabited () b).map fun _ _ ⟨c, hc⟩ =>
          ⟨c, (holds_pairRelation θ hθ _ _).mpr hc⟩
        lower := fun _ _ _ _ hc hcc => (holds_pairRelation θ hθ _ _).mpr
          (EL.lower () ((holds_pairRelation θ hθ _ _).mp hc) ((relates_target θ hθ _ _).mp hcc))
        directed := fun _ _ _ _ hc hc' => (EL.directed () ((holds_pairRelation θ hθ _ _).mp hc)
          ((holds_pairRelation θ hθ _ _).mp hc')).map fun _ _ ⟨d, hd, h₁, h₂⟩ =>
            ⟨d, (holds_pairRelation θ hθ _ _).mpr hd, (relates_target θ hθ _ _).mpr h₁,
              (relates_target θ hθ _ _).mpr h₂⟩
        mono := fun _ _ _ _ hbb hc => (holds_pairRelation θ hθ _ _).mpr
          (EL.mono () ((relates_source θ hθ _ _).mp hbb) ((holds_pairRelation θ hθ _ _).mp hc))
        round := fun _ _ _ hc => (EL.round () ((holds_pairRelation θ hθ _ _).mp hc)).map
          fun _ _ ⟨a, d, hab, had, hcd⟩ => ⟨a, d, (approx_source θ hθ _ _).mpr hab,
            (holds_pairRelation θ hθ _ _).mpr had, (approx_target θ hθ _ _).mpr hcd⟩ }
  · intro h
    exact
      { inhabited := fun _ _ b => (h.inhabited b).map fun _ _ ⟨c, hc⟩ =>
          ⟨c, (holds_pairRelation θ hθ _ _).mp hc⟩
        lower := fun _ _ _ _ _ hc hcc => (holds_pairRelation θ hθ _ _).mp
          (h.lower ((holds_pairRelation θ hθ _ _).mpr hc) ((relates_target θ hθ _ _).mpr hcc))
        directed := fun _ _ _ _ _ hc hc' => (h.directed ((holds_pairRelation θ hθ _ _).mpr hc)
          ((holds_pairRelation θ hθ _ _).mpr hc')).map fun _ _ ⟨d, hd, h₁, h₂⟩ =>
            ⟨d, (holds_pairRelation θ hθ _ _).mp hd, (relates_target θ hθ _ _).mp h₁,
              (relates_target θ hθ _ _).mp h₂⟩
        mono := fun _ _ _ _ _ hbb hc => (holds_pairRelation θ hθ _ _).mp
          (h.mono ((relates_source θ hθ _ _).mpr hbb) ((holds_pairRelation θ hθ _ _).mpr hc))
        round := fun _ _ _ _ hc => (h.round ((holds_pairRelation θ hθ _ _).mpr hc)).map
          fun _ _ ⟨a, d, hab, had, hcd⟩ => ⟨a, d, (approx_source θ hθ _ _).mp hab,
            (holds_pairRelation θ hθ _ _).mp had, (approx_target θ hθ _ _).mp hcd⟩
        unround := fun _ _ _ _ _ _ hab had hcd => (holds_pairRelation θ hθ _ _).mp
          (h.lower (h.mono (AbstractBasis.Approx.le
              ((approx_source θ hθ _ _).mpr hab)) ((holds_pairRelation θ hθ _ _).mpr had))
            (AbstractBasis.Approx.le ((approx_target θ hθ _ _).mpr hcd))) }

/-- **Corollary 25.4** for the sequents of §26.5: they hold for the combined data exactly when
they have tracked proof-name transformations. -/
theorem edgeLaws_iff_proofs :
    ApStructure.EdgeLaws (pairData X Y θ hθ).toStructure ↔ ∀ a : EdgeAxiom,
      ∃ t : ((pairData X Y θ hθ).translate
            (approximableMapTheory.premise (.edge a ()))).proofCover.obj ⟶
          ((pairData X Y θ hθ).translate
            (approximableMapTheory.conclusion (.edge a ()))).proofCover.obj,
        t ≫ ((pairData X Y θ hθ).translate
            (approximableMapTheory.conclusion (.edge a ()))).proofCover.endpoint =
          ((pairData X Y θ hθ).translate
            (approximableMapTheory.premise (.edge a ()))).proofCover.endpoint := by
  constructor
  · intro EL a
    rw [← Formula.sequent_valid_iff, ExtData.interp_translate, ExtData.interp_translate]
    exact ApStructure.valid_of_edgeLaws EL a ()
  · intro h
    refine ApStructure.edgeLaws_of_valid fun a e => ?_
    have hv := (Formula.sequent_valid_iff _ _).mpr (h a)
    rw [ExtData.interp_translate, ExtData.interp_translate] at hv
    exact hv

variable (X Y) in
/-- **Tracked approximable relations** from `X` to `Y` (§26.5): a saturated stream for `m(b, c)` on
pairs of names, and tracked proof-name transformations (Corollary 25.4) for the sequents of
§26.5 over the data of `X`, `Y` and the stream. Inhabitedness selects a target name from a
source name, directedness combines two target witnesses, and roundedness returns the
intermediate source and target names. -/
structure TrackedApproximableRel where
  /-- The stream of `m(b, c)`. -/
  stream : ctxNames.{u, v} p (pairPer X Y) [true, false] ⟶ streams.{u, v} p
  saturated : IsSaturated X Y stream
  /-- The tracked proof-name transformations of the sequents of §26.5. -/
  proof : ∀ a : EdgeAxiom,
    ((pairData X Y stream saturated).translate
        (approximableMapTheory.premise (.edge a ()))).proofCover.obj ⟶
      ((pairData X Y stream saturated).translate
        (approximableMapTheory.conclusion (.edge a ()))).proofCover.obj
  proof_endpoint : ∀ a, proof a ≫ ((pairData X Y stream saturated).translate
      (approximableMapTheory.conclusion (.edge a ()))).proofCover.endpoint =
    ((pairData X Y stream saturated).translate
      (approximableMapTheory.premise (.edge a ()))).proofCover.endpoint

namespace TrackedApproximableRel

variable (t : TrackedApproximableRel X Y)

/-- The interpreted relation of a tracked approximable relation is rounded. -/
theorem isApproximableRelation :
    (interpretAp p X).pres.IsApproximableRelation (interpretAp p Y).pres
      (pairRelation t.stream t.saturated) :=
  (edgeLaws_iff_isApproximableRelation _ _).mp
    ((edgeLaws_iff_proofs _ _).mpr fun a => ⟨t.proof a, t.proof_endpoint a⟩)

/-- The interpreted relation is `Σ`-classified (Theorem 4.14). -/
theorem admissible : Admissible truthRepresentation (sigmaTruth.{u, v} p)
    (pairRelation t.stream t.saturated) :=
  admissible_pullback _ _ _
    ((pairData X Y t.stream t.saturated).pos_semidecidable (ApPos.edge ()))

/-- The interpretation of a tracked approximable relation: the semidecidable approximable matrix
classified by its stream. -/
def interpret : ApTrkHom p X Y :=
  InducedCategory.homMk (EffectiveBasis.homOfRelation t.isApproximableRelation t.admissible)

@[simp] theorem relation_interpret :
    EffectiveBasis.relation t.interpret.hom = pairRelation t.stream t.saturated :=
  EffectiveBasis.relation_homOfRelation t.isApproximableRelation t.admissible

end TrackedApproximableRel

/-- Every approximable matrix between interpreted presentations is tracked: lift its classifier on
the pairs of names to a stream (Theorem 4.14), and extract the proof-name transformations from
validity (Corollary 25.4). -/
theorem TrackedApproximableRel.exists_interpret (f : ApTrkHom p X Y) :
    ∃ t : TrackedApproximableRel X Y, t.interpret = f := by
  let F := EffectiveBasis.relation f.hom
  let G : Subobject (ctx (perCarrier p (pairPer X Y)) [true, false]) :=
    pull (lift (snd _ _) (fst _ _ ≫ snd _ _) :
      ctx (perCarrier p (pairPer X Y)) [true, false] ⟶ _) F
  have hG : Semidecidable p G := admissible_pullback _ _ _ f.hom.property.2
  obtain ⟨θ, hθeq⟩ := exists_stream_of_semidecidable
    ((Subobject.pullback (ctxCover.{u, v} p (pairPer X Y) [true, false])).obj G)
    (semidecidable_pullback _ hG)
  have hθ : IsSaturated X Y θ := hit_saturated_of_eq (ctxQuot p _ _) _ _ (by
    rw [hθeq, ctxCover_eq, Subobject.pullback_comp])
  have hpos : (pairData X Y θ hθ).toStructure.pos (ApPos.edge ()) = G := by
    change (Subobject.«exists» (ctxCover.{u, v} p (pairPer X Y) [true, false])).obj
      (streamClassifier θ) = G
    rw [hθeq, exists_pullback_cover]
  have hrel : pairRelation θ hθ = F := by
    unfold pairRelation ApStructure.edgeMatrix
    rw [hpos]
    have key : ∀ {T A B : RealizabilityObject.{u, max u v} p} (b : T ⟶ A) (c : T ⟶ B),
        (lift c b ≫ lift (lift (toUnit (B ⊗ A)) (snd B A)) (fst B A)) ≫
          lift (snd (𝟙_ _ ⊗ A) B) (fst (𝟙_ _ ⊗ A) B ≫ snd (𝟙_ _) A) = lift c b := by
      intros
      simp
    refine Family.eq_of_holds_iff fun T c b => ?_
    refine (holds_pull _ _ _).trans ((holds_pull _ _ _).trans (Iff.of_eq ?_))
    congr 1
    exact key b c
  have hR :
      (interpretAp p X).pres.IsApproximableRelation (interpretAp p Y).pres (pairRelation θ hθ) := by
    rw [hrel]
    exact EffectiveBasis.isApproximableRelation_relation f.hom
  choose pf hpf using (edgeLaws_iff_proofs θ hθ).mp
    ((edgeLaws_iff_isApproximableRelation θ hθ).mpr hR)
  refine ⟨⟨θ, hθ, pf, hpf⟩, InducedCategory.hom_ext ?_⟩
  apply EffectiveBasis.hom_ext_relation
  rw [TrackedApproximableRel.relation_interpret]
  exact hrel

namespace TrackedApproximableRel

/-- Two tracked approximable relations are identified when their interpreted matrices agree. -/
theorem interpret_eq_iff (t t' : TrackedApproximableRel X Y) :
    t.interpret = t'.interpret ↔
      pairRelation t.stream t.saturated = pairRelation t'.stream t'.saturated := by
  constructor
  · intro h
    rw [← relation_interpret, ← relation_interpret, h]
  · intro h
    exact InducedCategory.hom_ext (EffectiveBasis.hom_ext_relation (by
      rw [relation_interpret, relation_interpret, h]))

variable (X Y) in
/-- Equality of interpreted matrices. -/
def setoid : Setoid (TrackedApproximableRel X Y) where
  r t t' := t.interpret = t'.interpret
  iseqv := ⟨fun _ => rfl, fun h => h.symm, fun h h' => h.trans h'⟩

variable (X Y) in
/-- **Theorem 29.1**, upper equivalence on arrows: tracked approximable relations modulo equality of
their interpreted matrices are exactly the arrows of `Ap_trk`, the semidecidable approximable
matrices between the interpreted presentations. -/
def interpretEquiv : Quotient (setoid X Y) ≃ ApTrkHom p X Y :=
  Equiv.ofBijective (Quotient.lift interpret fun _ _ h => h) ⟨by
    rintro ⟨t⟩ ⟨t'⟩ h
    exact Quotient.sound h, fun f => by
    obtain ⟨t, ht⟩ := exists_interpret f
    exact ⟨⟦t⟧, ht⟩⟩

end TrackedApproximableRel

end Rounded

end EffectiveDomainTheory.Relative
