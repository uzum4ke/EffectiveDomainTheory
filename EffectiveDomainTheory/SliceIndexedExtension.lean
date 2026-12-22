import EffectiveDomainTheory.SliceIndexedLift
import EffectiveDomainTheory.ChuRepresentation

/-!
# The extension theorem under reindexing (§33.2, Proposition 33.3)

The extension theorem (Theorem 31.3) commutes with the comparison isomorphisms
`u* P_S D ≅ P_T(u* D)` and `u* O_S D ≅ O_T(u* D)`.

As in the proof of Proposition 33.3, the argument is applied to the presentations from which
the extension is built. A searchable presentation `(B, r)` over `S` is carried to the
presentation `(u* B, u* r)` over `T` (`presObj`), with `u* r` read through
`u* Idl_S(B) ≅ Idl_T(u* B)`:
* its approximation relation is the reindexed relation (`presObj_relation`), so it is again
  `Σ`-classified; overtness is stable under reindexing (`overt_reindex`); hence the reindexed
  presentation is searchable (`presObj_isSearchable`);
* its rounded ideals are the reindexed rounded ideals (`presRoundedIso`), compatibly with the
  basic points (`basic_roundedIso`);
* Scott openness and `Σ`-valuedness of traces are read over `S` (`isScott_upS_iff`,
  `factors_uppers_upS`), so the observed completion commutes with reindexing
  (`observedCompletionIso`).

Hence `u*` preserves searchable effective domains (`isSearchable_observedObj`). For searchable
`D`, `E` over `S`:
* a pair `(f, g)` making (31.2) commute over `S` is carried by the comparisons to a pair making
  (31.2) commute over `T` (`square_comparison`);
* the extension of the transported point map is the reindexed extension `u* F`
  (`extension_comparison`), and its transpose is `(u* F)* = u*(F*)` (`obsMap_observedMap`).
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v
namespace EffectiveDomainTheory.Slice
open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality IndexedLogic InternalLogic

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [∀ S : C, MonoidalClosed (Over S)]
variable {Ω : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω} {S T : C} {u : T ⟶ S}

section Presentation

/-- Kleisli extension commutes with `u* Idl_S ≅ Idl_T u*`. -/
theorem idealIso_extend {P Q : OmegaCat (rho ρ S)} (f : P ⟶ Ideal.obj Q) :
    omegaMap u (Ideal.extend f) ≫ (idealIso u Q).hom =
      (idealIso u P).hom ≫ Ideal.extend (omegaMap u f ≫ (idealIso u Q).hom) := by
  apply OmegaFunctor.ext
  apply Ideal.ext
  intro W e q
  simp only [OmegaFunctor.arrow_comp, omegaMap_arrow, ← Category.assoc]
  rw [mem_idealIso, toS_comp_map, Ideal.mem_extend, Ideal.mem_extend]
  symm
  apply locally_push_iff
  intro V d
  rw [exists_elt]
  refine exists_congr fun p => and_congr ?_ ?_
  · rw [← Category.assoc, mem_idealIso, toS_comp]
  · rw [OmegaFunctor.arrow_comp, omegaMap_arrow, ← Category.assoc, mem_idealIso, toS_comp,
      toS_comp_map]

variable (u) in
/-- **The reindexed approximation presentation** `(u* B, u* r)`, with `u* r` read through
`u* Idl_S(B) ≅ Idl_T(u* B)`. -/
def presObj (R : ApproximationPresentation (rho ρ S)) : ApproximationPresentation (rho ρ T) where
  B := omegaObj u R.B
  r := omegaMap u R.r ≫ (idealIso u R.B).hom
  le_yoneda := by
    rw [← yoneda_idealIso]
    exact OmegaFunctor.comp_mono (omegaMap_mono R.le_yoneda) le_rfl
  idempotent := by
    rw [Category.assoc, ← idealIso_extend, ← omegaMap_comp_assoc, R.idempotent]

variable (R : ApproximationPresentation (rho ρ S))

@[simp] theorem presObj_B : (presObj u R).B = omegaObj u R.B := rfl

theorem presObj_r : (presObj u R).r = omegaMap u R.r ≫ (idealIso u R.B).hom := rfl

/-- `ρ'(a, b) ⇔ ρ(a, b)`, read over `S`. -/
theorem presObj_approx_iff {W : Over T} (a b : W ⟶ (reindex u).obj R.B.carrier) :
    (presObj u R).Approx a b ↔ R.Approx (toS a) (toS b) := by
  change Ideal.Mem (omegaObj u R.B) a (b ≫ (omegaMap u R.r ≫ (idealIso u R.B).hom).arrow) ↔ _
  rw [OmegaFunctor.arrow_comp, omegaMap_arrow, ← Category.assoc, mem_idealIso, toS_comp_map]

theorem presObj_relation : (presObj u R).relation = pbProd u R.relation :=
  eq_of_holds fun _ x => by
    rw [← lift_comp_fst_snd x, ApproximationPresentation.relation_holds, factors_pbProd,
      ApproximationPresentation.relation_holds, presObj_approx_iff]

omit [∀ S : C, MonoidalClosed (Over S)] in
theorem admissible_pbProd {X Y : Over S} {M : Subobject (X ⊗ Y)}
    (h : Admissible (rho ρ S) (sigma σ S) M) : Admissible (rho ρ T) (sigma σ T) (pbProd u M) := by
  rw [admissible_iff, pbProd, lower_raise]
  exact admissible_pullback ρ σ _ ((admissible_iff _).mp h)

omit [∀ S : C, MonoidalClosed (Over S)] in
/-- **Overtness is stable under reindexing.** -/
theorem overt_reindex {X : Over S} (h : Overt (rho ρ S) (sigma σ S) X) :
    Overt (rho ρ T) (sigma σ T) ((reindex u).obj X) := by
  intro W
  rw [preservesPositive_iff_left, ← famLeft_snd]
  exact (preservesPositive_iso (famLeft u X W)).comp
    ((preservesPositive_iff_left _).mp (h ((push u).obj W)))

variable {R} in
/-- **Searchability of a presentation is stable under reindexing.** -/
theorem presObj_isSearchable (hR : R.IsSearchable (sigma σ S)) :
    (presObj u R).IsSearchable (sigma σ T) where
  overt := overt_reindex hR.overt
  classified := by
    rw [presObj_relation]
    exact admissible_pbProd hR.classified

/-- `r'♯ = u*(r♯)` under `u* Idl_S ≅ Idl_T u*`. -/
theorem presObj_ext :
    (presObj u R).ext = (idealIso u R.B).inv ≫ omegaMap u R.ext ≫ (idealIso u R.B).hom := by
  rw [Iso.eq_inv_comp]
  exact (idealIso_extend R.r).symm

/-- An ideal of `u* B` is rounded iff it is so over `S`. -/
theorem factors_presObj_locus {W : Over T} (I : W ⟶ (Ideal.obj (omegaObj u R.B)).carrier) :
    (presObj u R).locus.Factors I ↔ R.locus.Factors (idlS u I) := by
  rw [ApproximationPresentation.factors_locus, ApproximationPresentation.factors_locus,
    presObj_ext, OmegaFunctor.arrow_comp, OmegaFunctor.arrow_comp, omegaMap_arrow, idlS,
    ← toS_comp_map]
  constructor
  · intro h
    apply congrArg toS
    rw [← cancel_mono (idealIso u R.B).hom.arrow]
    simpa only [Category.assoc, idealIso_inv_hom_arrow, Category.comp_id] using h
  · intro h
    have h' := toS_injective h
    calc I ≫ (idealIso u R.B).inv.arrow ≫ (reindex u).map R.ext.arrow ≫
          (idealIso u R.B).hom.arrow =
        ((I ≫ (idealIso u R.B).inv.arrow) ≫ (reindex u).map R.ext.arrow) ≫
          (idealIso u R.B).hom.arrow := by simp only [Category.assoc]
      _ = I := by rw [h', Category.assoc, idealIso_inv_hom_arrow, Category.comp_id]

theorem presObj_locus_eq_mk :
    (presObj u R).locus =
      Subobject.mk ((reindex u).map R.locus.arrow ≫ (idealIso u R.B).hom.arrow) :=
  eq_of_holds fun _ I => by
    rw [factors_presObj_locus, idlS, ← factors_pb, pb_eq_mk, mk_factors_iff', mk_factors_iff']
    constructor
    · rintro ⟨y, hy⟩
      exact ⟨y, by rw [← Category.assoc, hy, Category.assoc, idealIso_inv_hom_arrow,
        Category.comp_id]⟩
    · rintro ⟨y, hy⟩
      refine ⟨y, ?_⟩
      rw [← hy, Category.assoc, Category.assoc, idealIso_hom_inv_arrow]
      exact congrArg (y ≫ ·) (Category.comp_id _).symm

variable (u) in
/-- `u*` of the object of rounded ideals is the object of rounded ideals of `u* R`. -/
def roundedCarrierIso : (reindex u).obj (R.locus : Over S) ≅ ((presObj u R).locus : Over T) :=
  (Subobject.isoOfEqMk _ _ (presObj_locus_eq_mk R)).symm

@[reassoc (attr := simp)] theorem roundedCarrierIso_hom_arrow :
    (roundedCarrierIso u R).hom ≫ (presObj u R).locus.arrow =
      (reindex u).map R.locus.arrow ≫ (idealIso u R.B).hom.arrow :=
  Subobject.ofMkLE_arrow ..

theorem rounded_relates_iff {W : Over T} (x y : W ⟶ (reindex u).obj (R.locus : Over S)) :
    (presObj u R).rounded.relates (x ≫ (roundedCarrierIso u R).hom)
        (y ≫ (roundedCarrierIso u R).hom) ↔
      R.rounded.relates (toS x) (toS y) := by
  refine (OmegaCat.induced_relates _ _ _ _).trans
    (Iff.trans ?_ (OmegaCat.induced_relates _ _ _ _).symm)
  rw [Category.assoc, Category.assoc, roundedCarrierIso_hom_arrow, ← Category.assoc,
    ← Category.assoc, ← toS_comp_map, ← toS_comp_map]
  exact (relates_iso_iff (idealIso u R.B) _ _).trans (relates_omegaObj _ _ _)

variable (u) in
/-- **`u* D_r ≅ D_{u* r}`**: the rounded ideals of the reindexed presentation. -/
def presRoundedIso : omegaObj u R.rounded ≅ (presObj u R).rounded :=
  omegaIso (roundedCarrierIso u R) fun _ x y =>
    (rounded_relates_iff R x y).trans (relates_omegaObj R.rounded x y).symm

@[simp] theorem presRoundedIso_hom_arrow :
    (presRoundedIso u R).hom.arrow = (roundedCarrierIso u R).hom :=
  rfl

/-- The comparison carries basic points to basic points. -/
theorem basic_roundedIso : omegaMap u R.basic ≫ (presRoundedIso u R).hom = (presObj u R).basic := by
  apply OmegaFunctor.ext
  rw [← cancel_mono (presObj u R).locus.arrow]
  have h1 : (presObj u R).basic.arrow ≫ (presObj u R).locus.arrow = (presObj u R).r.arrow :=
    congrArg OmegaFunctor.arrow (presObj u R).basic_incl
  have h0 : R.basic.arrow ≫ R.locus.arrow = R.r.arrow :=
    congrArg OmegaFunctor.arrow R.basic_incl
  rw [h1, OmegaFunctor.arrow_comp, Category.assoc, presRoundedIso_hom_arrow,
    roundedCarrierIso_hom_arrow, omegaMap_arrow, ← Functor.map_comp_assoc, h0, presObj_r,
    OmegaFunctor.arrow_comp, omegaMap_arrow]

end Presentation

/-! ## The observed completion under reindexing -/

section Observed

/-- **Scott openness over `T` is Scott openness over `S`.** -/
theorem isScott_upS_iff {D : Ideal.Algebra (rho ρ S)} {W : Over T}
    (V : W ⟶ (Upper.obj (omegaObj u D.A)).carrier) :
    Upper.IsScott D (upS u V) ↔ Upper.IsScott (dcpoObj u D) V := by
  refine ⟨isScott_of_upS, fun h => ?_⟩
  unfold Upper.IsScott at h ⊢
  change V ≫ Upper.comap (dcpoObj u D).a = V ≫ Upper.dagger (omegaObj u D.A) at h
  apply upper_ext
  intro W' k a
  have hT := Iff.of_eq (congrArg (fun U => Upper.Mem (Ideal.obj (omegaObj u D.A))
    (a ≫ (idealIso u D.A).hom.arrow) (k ≫ U)) h)
  have e1 : (a ≫ (idealIso u D.A).hom.arrow) ≫ (dcpoObj u D).a.arrow =
      a ≫ (reindex u).map D.a.arrow := by
    rw [dcpoObj_a, OmegaFunctor.arrow_comp, omegaMap_arrow, Category.assoc,
      idealIso_hom_inv_arrow_assoc]
  simp only at hT
  rw [← Category.assoc, ← Category.assoc, Upper.mem_comap, e1, Upper.mem_dagger] at hT
  rw [← Category.assoc, ← Category.assoc, upS_comp, Upper.mem_comap, ← toS_comp_map, mem_upS,
    Upper.mem_dagger]
  refine hT.trans ?_
  apply locally_push_iff
  intro V' d
  rw [exists_elt]
  refine exists_congr fun p => and_congr ?_ ?_
  · rw [← Category.assoc, mem_idealIso, toS_comp]
  · rw [upS_comp, mem_upS]

/-- **Σ-valued upper sets over `T` are Σ-valued upper sets over `S`.** -/
theorem factors_uppers_upS {P : OmegaCat (rho ρ S)} {W : Over T}
    (V : W ⟶ (Upper.obj (omegaObj u P)).carrier) :
    (Positive.uppers (sigma σ S) P).Factors (upS u V) ↔
      (Positive.uppers (sigma σ T) (omegaObj u P)).Factors V := by
  rw [Positive.factors_uppers_iff, Positive.factors_uppers_iff]
  refine (forall_push (Φ := fun _ e => ∀ p : _ ⟶ P.carrier,
    Admissible (rho ρ S) (sigma σ S) (Points.value P p (e ≫ upS u V)))).trans ?_
  refine forall_congr' fun W' => forall_congr' fun k => ?_
  rw [forall_elt]
  refine forall_congr' fun x => ?_
  rw [upS_comp, admissible_iff, admissible_iff, lower_value]

variable (R : ApproximationPresentation (rho ρ S))

omit [∀ S : C, MonoidalClosed (Over S)] in
theorem traceMap_arrow {X : C} [MonoidalClosed (Over X)] (R : ApproximationPresentation (rho ρ X)) :
    R.traceMap.arrow = Upper.comap R.basic :=
  rfl

/-- Traces along basic points correspond. -/
theorem trace_upS {W : Over T} (V : W ⟶ (Upper.obj (presObj u R).rounded).carrier) :
    upS u (V ≫ Upper.comap (presRoundedIso u R).hom) ≫ R.traceMap.arrow =
      upS u (V ≫ (presObj u R).traceMap.arrow) := by
  rw [traceMap_arrow, traceMap_arrow, ← upS_comap, Category.assoc, ← Upper.comap_comp,
    basic_roundedIso]

variable (u) in
/-- `u* D_r ≅ D_{u* r}` as dcpos. -/
def presCompletionIso : dcpoObj u R.completion ≅ (presObj u R).completion :=
  Ideal.isoOfIso (presRoundedIso u R)

theorem obs_presObj_hom {W : Over T} (V : W ⟶ (Upper.obj (presObj u R).rounded).carrier)
    (h : ((presObj u R).obs (sigma σ T)).Factors V) :
    (R.obs (sigma σ S)).Factors (upS u (V ≫ Upper.comap (presRoundedIso u R).hom)) := by
  rw [ApproximationPresentation.factors_obs_iff] at h ⊢
  refine ⟨(isScott_upS_iff _).mpr (Upper.IsScott.invImage (presCompletionIso u R).hom h.1), ?_⟩
  rw [trace_upS]
  exact (factors_uppers_upS _).mpr h.2

theorem obs_presObj_inv {W : Over T} (V : W ⟶ (Upper.obj (omegaObj u R.rounded)).carrier)
    (h : (R.obs (sigma σ S)).Factors (upS u V)) :
    ((presObj u R).obs (sigma σ T)).Factors (V ≫ Upper.comap (presRoundedIso u R).inv) := by
  rw [ApproximationPresentation.factors_obs_iff] at h ⊢
  refine ⟨Upper.IsScott.invImage (presCompletionIso u R).inv (isScott_of_upS h.1), ?_⟩
  refine (factors_uppers_upS (P := R.B) _).mp ?_
  rw [← trace_upS, Category.assoc, ← Upper.comap_comp, Iso.hom_inv_id, Upper.comap_id,
    Category.comp_id]
  exact h.2

variable (hD : IsDominance ρ σ)

variable (u) in
/-- **The observed completion commutes with reindexing**:
`u* (D_r, O_r) ≅ (D_{u* r}, O_{u* r})`. -/
def observedCompletionIso :
    observedObj u (R.observed (isDominance hD S)) ≅ (presObj u R).observed (isDominance hD T) where
  hom := ⟨(presCompletionIso u R).hom, fun _ V hV =>
    (factors_obsT _ _).mpr (obs_presObj_hom R V hV)⟩
  inv := ⟨(presCompletionIso u R).inv, fun _ V hV =>
    obs_presObj_inv R V ((factors_obsT _ _).mp hV)⟩
  hom_inv_id := ObservedDcpo.hom_ext (by exact (presRoundedIso u R).hom_inv_id)
  inv_hom_id := ObservedDcpo.hom_ext (by exact (presRoundedIso u R).inv_hom_id)

variable {R}

/-- **Searchability is stable under reindexing.** -/
theorem isSearchable_observedObj {D : ObservedDcpo (rho ρ S) (sigma σ S)}
    (hDs : ObservedDcpo.IsSearchable (isDominance hD S) D) :
    ObservedDcpo.IsSearchable (isDominance hD T) (observedObj u D) := by
  obtain ⟨R, hR, ⟨iD⟩⟩ := hDs
  exact ⟨presObj u R, presObj_isSearchable hR,
    ⟨(observedFunctor ρ σ u).mapIso iD ≪≫ observedCompletionIso u R hD⟩⟩

end Observed

/-! ## The extension theorem under reindexing -/

section Extension

open ObservedDcpo ObservedPreorder

variable (hD : IsDominance ρ σ) {D E : ObservedDcpo (rho ρ S) (sigma σ S)}

variable (u) in
/-- A map of effective points transported along `u* P_S ≅ P_T u*`. -/
def ptTransport (f : ((underlying D).points : Over S) ⟶ ((underlying E).points : Over S)) :
    ((underlying (observedObj u D)).points : Over T) ⟶ ((underlying (observedObj u E)).points :
      Over T) :=
  (ptIso u D).inv ≫ (reindex u).map f ≫ (ptIso u E).hom

variable (u) in
/-- A map of observations transported along `u* O_S ≅ O_T u*`. -/
def obsTransport (g : (E.obs : Over S) ⟶ (D.obs : Over S)) :
    ((observedObj u E).obs : Over T) ⟶ ((observedObj u D).obs : Over T) :=
  (obsIsoD u E).inv ≫ (reindex u).map g ≫ (obsIsoD u D).hom

/-- `P(u* F) = u*(P F)` under the point comparisons. -/
theorem ptMap_observedMap (F : D ⟶ E) : ptMap' (observedMap u F) = ptTransport u (ptMap' F) := by
  rw [ptTransport, ptIso_natural, Iso.inv_hom_id_assoc]

/-- `(u* F)* = u*(F*)` under the observation comparisons. -/
theorem obsMap_observedMap (F : D ⟶ E) : obsMap (observedMap u F) = obsTransport u (obsMap F) := by
  rw [obsTransport, obsIsoD_natural, Iso.inv_hom_id_assoc]

/-- **The extension criterion commutes with the comparisons**: if `(f, g)` makes (31.2)
commute over `S`, then the transported pair makes (31.2) commute over `T`. -/
theorem square_comparison (hDs : IsSearchable (isDominance hD S) D)
    (hEs : IsSearchable (isDominance hD S) E)
    {f : ((underlying D).points : Over S) ⟶ ((underlying E).points : Over S)}
    {g : (E.obs : Over S) ⟶ (D.obs : Over S)}
    (hsq : g ≫ restrictObs (underlying D) = restrictObs (underlying E) ≫ Code.pre f) :
    obsTransport u g ≫ restrictObs (underlying (observedObj u D)) =
      restrictObs (underlying (observedObj u E)) ≫ Code.pre (ptTransport u f) := by
  obtain ⟨F, rfl⟩ := (extends_iff hDs hEs f).mpr ⟨g, hsq⟩
  rw [eq_obsMap_of_square hDs F hsq, ← obsMap_observedMap, ← ptMap_observedMap]
  exact restrictObs_naturality (toObservedPreorder.map (observedMap u F))

/-- **The extension theorem commutes with the comparisons**: the extension of the transported
point map is the reindexed extension `u* F`, and its transpose is `(u* F)* = u*(F*)`. -/
theorem extension_comparison (hDs : IsSearchable (isDominance hD S) D) (F : D ⟶ E)
    (F' : observedObj u D ⟶ observedObj u E) :
    ptMap' F' = ptTransport u (ptMap' F) ↔ F' = observedMap u F := by
  constructor
  · intro h
    exact eq_of_ptMap_eq (isSearchable_observedObj hD hDs) (h.trans (ptMap_observedMap F).symm)
  · rintro rfl
    exact ptMap_observedMap F

end Extension

end EffectiveDomainTheory.Slice
