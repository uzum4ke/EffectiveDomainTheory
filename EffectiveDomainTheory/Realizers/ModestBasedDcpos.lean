import EffectiveDomainTheory.Realizers.BasedDcpos
import EffectiveDomainTheory.Realizers.RelativeApproximation

/-!
# Numerical presentations of a modest basis (Theorem B(3))

Let `D` be a continuous dcpo with an effective basis `κ : B → D` in `RT(B, A)` (`BasedDcpo`). When
`B` is modest, `D` is given by data on names. This file states that part of Theorem B(3) for `D`
itself, from the presentation theorems of §§26.4–26.5.

* `NumericalBasis X` consists of a tracked presentation (`TrackedApprox`) and an isomorphism of its
  carrier with `B`, under which the presented order and approximation are `κa ≤ κb` and `κa ≪ κb`.
  A tracked presentation contains a partial equivalence relation for the carrier, proof names for
  the order, a tracked stream for approximation, tracked witnesses of the laws and a split search.
  Such a presentation exists exactly when `B` is modest (`nonempty_numericalBasis_iff`).
* On names, the order is the image of the proof names (`TrackedApprox.pullback_order`) and
  approximation is the domain semidecided by the stream (`TrackedApprox.pullback_approx`).
* Between two such domains, every map `f : D → E` of effective dcpos is given by a tracked
  approximable relation, whose stream semidecides `κc ≪ f(κb)` (`NumericalBasis.exists_tracked`).
  Conversely each tracked approximable relation is the relation of exactly one map
  (`NumericalBasis.existsUnique_map`).
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality IndexedLogic InternalLogic
open AbstractBasis

namespace EffectiveBasis

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω Γ : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}
variable {hD : IsDominance ρ σ} {P Q R : EffectiveBasis hD}

/-- Precomposition with the arrow of a carrier isomorphism substitutes along the isomorphism. -/
theorem holds_isoHom_comp {φ : P.pres.B.carrier ≅ Q.pres.B.carrier}
    (hle : ∀ ⦃T : C⦄ (a b : T ⟶ P.pres.B.carrier),
      P.pres.B.relates a b ↔ Q.pres.B.relates (a ≫ φ.hom) (b ≫ φ.hom))
    (hap : ∀ ⦃T : C⦄ (a b : T ⟶ P.pres.B.carrier),
      P.pres.Approx a b ↔ Q.pres.Approx (a ≫ φ.hom) (b ≫ φ.hom))
    (m : Q ⟶ R) (d : Γ ⟶ R.pres.B.carrier) (b : Γ ⟶ P.pres.B.carrier) :
    Family.Holds (relation (isoHom hle hap ≫ m)) d b ↔
      Family.Holds (relation m) d (b ≫ φ.hom) := by
  have h : Family.Holds (relation (𝟙 Q ≫ m)) d (b ≫ φ.hom) ↔
      Family.Holds (relation m) d (b ≫ φ.hom) := by rw [Category.id_comp]
  rw [← h, holds_relation_comp, holds_relation_comp, relation_isoHom]
  constructor
  · refine fun h => h.map fun T x ⟨c, h₁, h₂⟩ => ⟨c, ?_, h₂⟩
    rw [holds_relation_id, ← Category.assoc]
    exact (holds_isoRelation φ _ _).mp h₁
  · refine fun h => h.map fun T x ⟨c, h₁, h₂⟩ => ⟨c, ?_, h₂⟩
    rw [holds_relation_id, ← Category.assoc] at h₁
    exact (holds_isoRelation φ _ _).mpr h₁

/-- Postcomposition with the arrow of a carrier isomorphism substitutes along its inverse. -/
theorem holds_comp_isoHom {φ : Q.pres.B.carrier ≅ R.pres.B.carrier}
    (hle : ∀ ⦃T : C⦄ (a b : T ⟶ Q.pres.B.carrier),
      Q.pres.B.relates a b ↔ R.pres.B.relates (a ≫ φ.hom) (b ≫ φ.hom))
    (hap : ∀ ⦃T : C⦄ (a b : T ⟶ Q.pres.B.carrier),
      Q.pres.Approx a b ↔ R.pres.Approx (a ≫ φ.hom) (b ≫ φ.hom))
    (m : P ⟶ Q) (d : Γ ⟶ R.pres.B.carrier) (b : Γ ⟶ P.pres.B.carrier) :
    Family.Holds (relation (m ≫ isoHom hle hap)) d b ↔
      Family.Holds (relation m) (d ≫ φ.inv) b := by
  have h : Family.Holds (relation (m ≫ 𝟙 Q)) (d ≫ φ.inv) b ↔
      Family.Holds (relation m) (d ≫ φ.inv) b := by rw [Category.comp_id]
  have key : ∀ {T : C} (x : T ⟶ Γ) (c : T ⟶ Q.pres.B.carrier),
      Family.Holds (isoRelation φ) (x ≫ d) c ↔ Q.pres.Approx (x ≫ d ≫ φ.inv) c := by
    intro T x c
    rw [holds_isoRelation, hap]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← h, holds_relation_comp, holds_relation_comp, relation_isoHom]
  constructor
  · refine fun h => h.map fun T x ⟨c, h₁, h₂⟩ => ⟨c, h₁, ?_⟩
    rw [holds_relation_id]
    exact (key x c).mp h₂
  · refine fun h => h.map fun T x ⟨c, h₁, h₂⟩ => ⟨c, h₁, ?_⟩
    rw [holds_relation_id] at h₂
    exact (key x c).mpr h₂

end EffectiveBasis

end EffectiveDomainTheory

namespace EffectiveDomainTheory.Relative

open EffectiveTopos EffectiveTopos.Computability EffectiveTopos.Realizability
open EffectiveTopos.RealizabilityObject
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality IndexedLogic InternalLogic
open CoherentSignature (Signature Theory Var ctx ctxMap tuple Structure Model)
open ApproximationTheory EffectiveBasis

variable {A : Type u} {p : RelativePCA A}

/-! ## The data on names -/

namespace TrackedApprox

variable (Y : TrackedApprox.{u, v} p)

/-- The order of the presented basis. -/
abbrev order : Subobject (ctx (perCarrier p Y.per) [(), ()]) := Y.rel (ApRel.le ())

/-- The approximation relation of the presented basis. -/
abbrev approx : Subobject (ctx (perCarrier p Y.per) [(), ()]) := Y.pos (ApPos.approx ())

theorem relates_iff {T : RealizabilityObject.{u, max u v} p}
    (a b : T ⟶ (interpretAp p Y).pres.B.carrier) :
    (interpretAp p Y).pres.B.relates a b ↔
      (order Y).Factors (lift (lift (toUnit T) a) b : T ⟶ ctx (perCarrier p Y.per) [(), ()]) :=
  ApStructure.relates_base (ApModel.isEffective Y.toModel).sortLaws () a b

theorem approx_iff {T : RealizabilityObject.{u, max u v} p}
    (a b : T ⟶ (interpretAp p Y).pres.B.carrier) :
    (interpretAp p Y).pres.Approx a b ↔
      (approx Y).Factors (lift (lift (toUnit T) a) b : T ⟶ ctx (perCarrier p Y.per) [(), ()]) :=
  ApStructure.approx_toPresentation (ApModel.isEffective Y.toModel).sortLaws () a b

/-- **Theorem B(3)**: proof names present the order. On pairs of names it is the image of the
endpoint map of the proof names. -/
theorem pullback_order :
    (Subobject.pullback (ctxCover p Y.per [(), ()])).obj (order Y) =
      imageSubobject (Assembly.quotientMap (Y.relEndpoint (ApRel.le ()))) :=
  Y.pullback_rel (ApRel.le ())

/-- **Theorem B(3)**: a tracked stream semidecides approximation. On pairs of names approximation
is the domain on which the stream has a hit. -/
theorem pullback_approx :
    (Subobject.pullback (ctxCover p Y.per [(), ()])).obj (approx Y) =
      streamClassifier (Y.posStream (ApPos.approx ())) :=
  Y.pullback_pos (ApPos.approx ())

end TrackedApprox

/-! ## Numerical presentations of a based dcpo -/

set_option hygiene false in
local notation "ρᵣ" => truthRepresentation.{u, v} (p := p)
set_option hygiene false in
local notation "σᵣ" => sigmaTruth.{u, v} p
set_option hygiene false in
local notation "hDᵣ" => rosoliniDominance.{u, v} (p := p)

/-- A numerical presentation of the basis `κ : B → D`: a tracked presentation and an isomorphism of
its carrier with `B` which identifies the presented order with `κa ≤ κb` and the presented
approximation with `κa ≪ κb`. -/
structure NumericalBasis (X : BasedDcpo ρᵣ σᵣ) where
  /-- The data on names. -/
  names : TrackedApprox.{u, v} p
  /-- The partial equivalence relation presents the carrier. -/
  carrierIso : (interpretAp p names).pres.B.carrier ≅ X.basis
  relates_iff : ∀ ⦃T : RealizabilityObject.{u, max u v} p⦄
    (a b : T ⟶ (interpretAp p names).pres.B.carrier),
    (interpretAp p names).pres.B.relates a b ↔
      (X.toBasis hDᵣ).pres.B.relates (a ≫ carrierIso.hom) (b ≫ carrierIso.hom)
  approx_iff : ∀ ⦃T : RealizabilityObject.{u, max u v} p⦄
    (a b : T ⟶ (interpretAp p names).pres.B.carrier),
    (interpretAp p names).pres.Approx a b ↔
      (X.toBasis hDᵣ).pres.Approx (a ≫ carrierIso.hom) (b ≫ carrierIso.hom)

/-- A modest basis has a numerical presentation. -/
theorem exists_numericalBasis (X : BasedDcpo ρᵣ σᵣ) (hX : IsModestObject X.basis) :
    Nonempty (NumericalBasis X) := by
  let K : InternalModel.{u, v} p approxTheory :=
    ApModel.ofDiagram (fun _ : Unit => X.toBasis hDᵣ) (fun e => e.elim)
  have hK : ∀ s, IsModestObject (K.carrier s) := fun _ => hX
  obtain ⟨Y, ⟨φ⟩⟩ := exists_extModel K hK
  refine ⟨⟨Y, ApModel.carrierIso φ (), fun T a b => ?_, fun T a b => ?_⟩⟩
  · refine (ApStructure.relates_base (ApModel.isEffective Y.toModel).sortLaws () a b).trans ?_
    exact (ApModel.le_iff_of_iso φ a b).trans (ApStructure.le_ofDiagram _ _ _ _)
  · refine (ApStructure.approx_toPresentation (ApModel.isEffective Y.toModel).sortLaws
      () a b).trans ?_
    exact (ApModel.ap_iff_of_iso φ a b).trans (ApStructure.ap_ofDiagram _ _ _ _)

/-- **Theorem B(3)**: the bases with a numerical presentation are the modest ones. -/
theorem nonempty_numericalBasis_iff (X : BasedDcpo ρᵣ σᵣ) :
    Nonempty (NumericalBasis X) ↔ IsModestObject X.basis :=
  ⟨fun ⟨N⟩ => (perCarrier_modest N.names.per ()).of_iso N.carrierIso, exists_numericalBasis X⟩

namespace NumericalBasis

variable {X X' : BasedDcpo ρᵣ σᵣ} (N : NumericalBasis X) (N' : NumericalBasis X')

/-- The basic points `κ : B → D`, on the presented carrier. -/
def incl : (interpretAp p N.names).pres.B.carrier ⟶ X.dcpo.A.carrier :=
  N.carrierIso.hom ≫ X.incl

/-- The presented effective basis is the basis of `D`. -/
def basisIso : interpretAp p N.names ≅ X.toBasis hDᵣ :=
  isoOfCarrierIso N.relates_iff N.approx_iff

/-- `D` is the completion of its presented basis. -/
def effectiveIso : (toEffective hDᵣ).obj (interpretAp p N.names) ≅ X.effective hDᵣ :=
  (toEffective hDᵣ).mapIso N.basisIso ≪≫ (X.basisIso hDᵣ).symm

theorem order_iff ⦃T : RealizabilityObject.{u, max u v} p⦄
    (a b : T ⟶ (interpretAp p N.names).pres.B.carrier) :
    (interpretAp p N.names).pres.B.relates a b ↔
      X.dcpo.A.relates (a ≫ N.incl) (b ≫ N.incl) := by
  refine (N.relates_iff a b).trans ((X.dcpo.A.induced_relates X.incl _ _).trans ?_)
  rw [Category.assoc, Category.assoc]
  rfl

theorem approx_iff_wayBelow ⦃T : RealizabilityObject.{u, max u v} p⦄
    (a b : T ⟶ (interpretAp p N.names).pres.B.carrier) :
    (interpretAp p N.names).pres.Approx a b ↔
      (Ideal.wayBelow X.dcpo).Holds (a ≫ N.incl) (b ≫ N.incl) := by
  refine (N.approx_iff a b).trans ?_
  refine (IsScottBasis.presentation_approx X.continuous X.isBasis _ _).trans ?_
  rw [Category.assoc, Category.assoc]
  rfl

/-- The arrow of presented bases of a map `f : D → E`. -/
def basisMap (f : X.effective hDᵣ ⟶ X'.effective hDᵣ) :
    interpretAp p N.names ⟶ interpretAp p N'.names :=
  N.basisIso.hom ≫ BasedDcpo.basisMap f ≫ N'.basisIso.inv

theorem holds_basisMap (f : X.effective hDᵣ ⟶ X'.effective hDᵣ)
    {T : RealizabilityObject.{u, max u v} p}
    (c : T ⟶ (interpretAp p N'.names).pres.B.carrier)
    (b : T ⟶ (interpretAp p N.names).pres.B.carrier) :
    Family.Holds (relation (N.basisMap N' f)) c b ↔
      (Ideal.wayBelow X'.dcpo).Holds (c ≫ N'.incl) (b ≫ N.incl ≫ f.f.map.arrow) := by
  have h₁ := holds_isoHom_comp N.relates_iff N.approx_iff
    (BasedDcpo.basisMap f ≫ N'.basisIso.inv) c b
  have h₂ := holds_comp_isoHom (isoHom_relates_symm N'.relates_iff)
    (isoHom_approx_symm N'.approx_iff) (BasedDcpo.basisMap f) c (b ≫ N.carrierIso.hom)
  have h₃ := BasedDcpo.holds_mapRelation f (c ≫ N'.carrierIso.hom) (b ≫ N.carrierIso.hom)
  refine (h₁.trans (h₂.trans h₃)).trans ?_
  simp only [incl, Category.assoc]

theorem basisMap_injective {f g : X.effective hDᵣ ⟶ X'.effective hDᵣ}
    (h : N.basisMap N' f = N.basisMap N' g) : f = g := by
  have e : BasedDcpo.basisMap f = BasedDcpo.basisMap g := by
    have h' := congrArg (fun k => N.basisIso.inv ≫ k ≫ N'.basisIso.hom) h
    simpa only [basisMap, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      Iso.inv_hom_id_assoc] using h'
  rw [← BasedDcpo.ofBasisMap_basisMap f, e, BasedDcpo.ofBasisMap_basisMap]

theorem exists_basisMap (m : interpretAp p N.names ⟶ interpretAp p N'.names) :
    ∃ f : X.effective hDᵣ ⟶ X'.effective hDᵣ, N.basisMap N' f = m := by
  refine ⟨BasedDcpo.ofBasisMap (N.basisIso.inv ≫ m ≫ N'.basisIso.hom), ?_⟩
  rw [basisMap, BasedDcpo.basisMap_ofBasisMap]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc]

/-- **Theorem B(3)**: every map of effective dcpos is given by a tracked approximable relation,
whose stream semidecides `κc ≪ f(κb)`. -/
theorem exists_tracked (f : X.effective hDᵣ ⟶ X'.effective hDᵣ) :
    ∃ t : TrackedApproximableRel N.names N'.names,
      ∀ ⦃T : RealizabilityObject.{u, max u v} p⦄
        (c : T ⟶ (interpretAp p N'.names).pres.B.carrier)
        (b : T ⟶ (interpretAp p N.names).pres.B.carrier),
        Family.Holds (pairRelation t.stream t.saturated) c b ↔
          (Ideal.wayBelow X'.dcpo).Holds (c ≫ N'.incl) (b ≫ N.incl ≫ f.f.map.arrow) := by
  obtain ⟨t, ht⟩ := TrackedApproximableRel.exists_interpret
    (InducedCategory.homMk (N.basisMap N' f) : ApTrkHom p N.names N'.names)
  refine ⟨t, fun T c b => ?_⟩
  rw [← TrackedApproximableRel.relation_interpret, ht]
  exact N.holds_basisMap N' f c b

/-- **Theorem B(3)**: a tracked approximable relation is the relation of exactly one map. -/
theorem existsUnique_map (t : TrackedApproximableRel N.names N'.names) :
    ∃! f : X.effective hDᵣ ⟶ X'.effective hDᵣ,
      ∀ ⦃T : RealizabilityObject.{u, max u v} p⦄
        (c : T ⟶ (interpretAp p N'.names).pres.B.carrier)
        (b : T ⟶ (interpretAp p N.names).pres.B.carrier),
        Family.Holds (pairRelation t.stream t.saturated) c b ↔
          (Ideal.wayBelow X'.dcpo).Holds (c ≫ N'.incl) (b ≫ N.incl ≫ f.f.map.arrow) := by
  obtain ⟨f, hf⟩ := N.exists_basisMap N' t.interpret.hom
  have key : relation (N.basisMap N' f) = pairRelation t.stream t.saturated := by
    rw [hf, TrackedApproximableRel.relation_interpret]
  refine ⟨f, fun T c b => ?_, fun g hg => ?_⟩
  · rw [← key]
    exact N.holds_basisMap N' f c b
  · apply N.basisMap_injective N'
    apply hom_ext_relation
    rw [key]
    exact Family.eq_of_holds_iff fun T c b => (N.holds_basisMap N' g c b).trans (hg c b).symm

end NumericalBasis

end EffectiveDomainTheory.Relative
