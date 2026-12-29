import EffectiveDomainTheory.PartialFunctions.Slices.SliceIdeals
import EffectiveDomainTheory.DomainTheory.EffectiveDcpos

/-!
# Observations and effective dcpos under reindexing (§33.2, Proposition 33.3)

Truth values over `T` at a stage `W` are truth values over `S` at `Σ_u W`: both are maps
`W → Ω` in the ambient topos, and they hold and lie in `Σ` together. Relative overtness of a
map over `S` is relative overtness of its underlying map, because pullbacks, admissible
subobjects and images over `S` are computed in the ambient topos. In particular a family
over `S` is overt exactly when its reindexing is.

Under the comparison `u* Up_S(P) ≅ Up_T(u* P)` the Σ-constants, the top, binary meets,
unions of families and inverse images along Ω-functors correspond. Hence the reindexing of
an observation structure is an observation structure, the reindexing of a Scott open is
Scott open, and `u*` carries effective dcpos over `S` (dcpos with an observation structure of
Scott opens) to effective dcpos over `T`, and effective maps to effective maps. The object
of observations is preserved: `u* O_S(D) ≅ O_T(u* D)`.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory.Slice

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality IndexedLogic InternalLogic

variable {C : Type u} [Category.{v} C] [Regular C]
variable {Ω : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω} {S T : C} {u : T ⟶ S}

/-! ## Overtness over a slice -/

section Overt

/-- Images over `S` are computed in `E`. -/
theorem lower_exists {X Y : Over S} (f : X ⟶ Y) (P : Subobject X) :
    lower ((Subobject.exists f).obj P) = (Subobject.exists f.left).obj (lower P) := by
  have key (Q : Subobject Y.left) :
      lower ((Subobject.exists f).obj P) ≤ Q ↔ (Subobject.exists f.left).obj (lower P) ≤ Q := by
    rw [(Subobject.existsPullbackAdj f.left).gc.le_iff_le]
    change subobjectEquiv Y _ ≤ Q ↔ _
    rw [← OrderIso.le_symm_apply, (Subobject.existsPullbackAdj f).gc.le_iff_le,
      ← (subobjectEquiv X).le_iff_le]
    change lower P ≤ lower (pull f (raise Q)) ↔ _
    rw [lower_pull, lower_raise]
  exact le_antisymm ((key _).mpr le_rfl) ((key _).mp le_rfl)

variable [CartesianMonoidalCategory C]

theorem preservesSemidecidable_iff_left {X Y : Over S} (f : X ⟶ Y) :
    PreservesSemidecidable (rho ρ S) (sigma σ S) f ↔ PreservesSemidecidable ρ σ f.left := by
  constructor
  · intro h P hP
    have := h (raise P) (by rw [admissible_iff, lower_raise]; exact hP)
    rwa [admissible_iff, lower_exists, lower_raise] at this
  · intro h P hP
    rw [admissible_iff, lower_exists]
    exact h _ ((admissible_iff _).mp hP)

/-- **Relative overtness over `S` is relative overtness in `E`.** -/
theorem relativelyOvert_iff_left {X Y : Over S} (f : X ⟶ Y) :
    RelativelyOvert (rho ρ S) (sigma σ S) f ↔ RelativelyOvert ρ σ f.left := by
  constructor
  · intro h U V a b g sq
    let V' : Over S := Over.mk (g ≫ Y.hom)
    let U' : Over S := Over.mk (b ≫ g ≫ Y.hom)
    let a' : U' ⟶ X := Over.homMk a (by
      change a ≫ X.hom = b ≫ g ≫ Y.hom
      rw [← Over.w f, ← Category.assoc, sq.w, Category.assoc])
    let b' : U' ⟶ V' := Over.homMk b
    let g' : V' ⟶ Y := Over.homMk g
    have sq' : IsPullback a' b' f g' :=
      IsPullback.of_map (Over.forget S) (Over.OverMorphism.ext sq.w) sq
    exact (preservesSemidecidable_iff_left b').mp (h sq')
  · intro h U V a b g sq
    exact (preservesSemidecidable_iff_left b).mpr (h (sq.map (Over.forget S)))

omit [CartesianMonoidalCategory C] in
theorem relativelyOvert_iso_comp {X' X Y : C} (e : X' ⟶ X) [IsIso e] (f : X ⟶ Y) :
    RelativelyOvert ρ σ (e ≫ f) ↔ RelativelyOvert ρ σ f :=
  ⟨fun h => RelativelyOvert.of_cover e h,
    fun h => RelativelyOvert.of_isPullback
      (IsPullback.of_horiz_isIso (fst := e) (snd := e ≫ f) (f := f) (g := 𝟙 Y) ⟨by simp⟩) h⟩

omit [CartesianMonoidalCategory C] in
theorem relativelyOvert_pull_iso {A A' Z : C} (k : A' ⟶ A) [IsIso k] (Q : Subobject A)
    (s : A ⟶ Z) :
    RelativelyOvert ρ σ ((pull k Q).arrow ≫ k ≫ s) ↔ RelativelyOvert ρ σ (Q.arrow ≫ s) := by
  have sq := Subobject.isPullback k Q
  have : IsIso (Subobject.pullbackπ k Q) := sq.isIso_fst_of_isIso
  rw [← Category.assoc, ← sq.w, Category.assoc, relativelyOvert_iso_comp]

theorem overtFamily_iff_lower {A Γ : Over S} (F : Subobject (A ⊗ Γ)) :
    OvertFamily (rho ρ S) (sigma σ S) F ↔
      RelativelyOvert ρ σ ((lower F).arrow ≫ (snd A Γ).left) := by
  unfold OvertFamily
  rw [relativelyOvert_iff_left]
  change _ ↔ RelativelyOvert ρ σ ((Subobject.mk F.arrow.left).arrow ≫ _)
  rw [← Subobject.underlyingIso_hom_comp_eq_mk, Category.assoc, relativelyOvert_iso_comp]
  rfl

instance (X : Over S) (B : Over T) : IsIso (famLeft u X B) :=
  ⟨famInv u X B, famLeft_famInv X B, famInv_famLeft X B⟩

omit [CartesianMonoidalCategory C] in
@[reassoc (attr := simp)] theorem famLeft_snd (X : Over S) (B : Over T) :
    famLeft u X B ≫ (snd X ((push u).obj B)).left = (snd ((reindex u).obj X) B).left := by
  simp [famLeft]

/-- A family over `S` is overt exactly when its reindexing over `T` is. -/
theorem overtFamily_pbFam_iff {X : Over S} {B : Over T} (F : Subobject (X ⊗ (push u).obj B)) :
    OvertFamily (rho ρ T) (sigma σ T) (pbFam u F) ↔ OvertFamily (rho ρ S) (sigma σ S) F := by
  rw [overtFamily_iff_lower, overtFamily_iff_lower, pbFam, lower_raise, ← famLeft_snd,
    relativelyOvert_pull_iso]

theorem overtFamily_pull_iso {A A' Γ : Over T} (e : A' ⟶ A) [IsIso e] (F : Subobject (A ⊗ Γ)) :
    OvertFamily (rho ρ T) (sigma σ T) (pull (e ▷ Γ) F) ↔ OvertFamily (rho ρ T) (sigma σ T) F := by
  unfold OvertFamily
  rw [← whiskerRight_snd e Γ, relativelyOvert_pull_iso]

end Overt

variable [CartesianMonoidalCategory C]

instance {P Q : OmegaCat (rho ρ T)} (e : P ≅ Q) : IsIso e.hom.arrow :=
  ⟨e.inv.arrow, congrArg OmegaFunctor.arrow e.hom_inv_id,
    congrArg OmegaFunctor.arrow e.inv_hom_id⟩

/-! ## Truth values -/

section Truth

theorem holds_rho_iff {X : Over S} (t : X ⟶ omega Ω S) :
    Truth.Holds (rho ρ S) t ↔ (ρ.homEquiv (𝟙 Ω)).Factors (toOmegaEquiv X t) := by
  change ((rho ρ S).homEquiv (𝟙 _)).Factors t ↔ _
  rw [factors_rho_homEquiv, toOmegaEquiv_apply, Over.id_left, Category.id_comp]
  have h : ρ.homEquiv (snd S Ω) = pull (snd S Ω) (ρ.homEquiv (𝟙 Ω)) := by
    simpa only [Category.comp_id] using classified_comp ρ (snd S Ω) (𝟙 Ω)
  change (ρ.homEquiv (snd S Ω)).Factors t.left ↔ (ρ.homEquiv (𝟙 Ω)).Factors (t.left ≫ snd S Ω)
  rw [h, holds_pull]

variable (u) in
/-- A truth value over `T` at `W`, as a truth value over `S` at `Σ_u W`. -/
def truthS {W : Over T} (t : W ⟶ omega Ω T) : (push u).obj W ⟶ omega Ω S :=
  (toOmegaEquiv _).symm (toOmegaEquiv W t)

omit [Regular C] in
@[simp] theorem toOmegaEquiv_truthS {W : Over T} (t : W ⟶ omega Ω T) :
    toOmegaEquiv _ (truthS u t) = toOmegaEquiv W t :=
  Equiv.apply_symm_apply _ _

theorem holds_truthS {W : Over T} (t : W ⟶ omega Ω T) :
    Truth.Holds (rho ρ S) (truthS u t) ↔ Truth.Holds (rho ρ T) t := by
  rw [holds_rho_iff, holds_rho_iff, toOmegaEquiv_truthS]

theorem factors_sigma_truthS {W : Over T} (t : W ⟶ omega Ω T) :
    (sigma σ S).Factors (truthS u t) ↔ (sigma σ T).Factors t := by
  rw [factors_sigma, factors_sigma]
  exact Iff.of_eq (congrArg σ.Factors (toOmegaEquiv_truthS t))

omit [Regular C] in
theorem truthS_comp {V W : Over T} (k : V ⟶ W) (t : W ⟶ omega Ω T) :
    (push u).map k ≫ truthS u t = truthS u (k ≫ t) := by
  apply (toOmegaEquiv _).injective
  rw [toOmegaEquiv_comp, toOmegaEquiv_truthS, toOmegaEquiv_truthS, toOmegaEquiv_comp]
  rfl

end Truth

variable [MonoidalClosed (Over S)] [MonoidalClosed (Over T)]

/-! ## Upper sets -/

section Upper

variable {P : OmegaCat (rho ρ S)}

variable (u) in
/-- An upper set of `u* P` at `W`, as an upper set of `P` at `Σ_u W`. -/
def upS {W : Over T} (V : W ⟶ (Upper.obj (omegaObj u P)).carrier) :
    (push u).obj W ⟶ (Upper.obj P).carrier :=
  toS (V ≫ (upperIso u P).inv.arrow)

theorem mem_upS {W : Over T} (a : W ⟶ (reindex u).obj P.carrier)
    (V : W ⟶ (Upper.obj (omegaObj u P)).carrier) :
    Upper.Mem P (toS a) (upS u V) ↔ Upper.Mem (omegaObj u P) a V :=
  mem_upperIso_inv P a V

theorem upS_comp {W' W : Over T} (k : W' ⟶ W) (V : W ⟶ (Upper.obj (omegaObj u P)).carrier) :
    (push u).map k ≫ upS u V = upS u (k ≫ V) := by
  rw [upS, upS, ← toS_comp, Category.assoc]

theorem upS_ofS {W : Over T} (U : W ⟶ (reindex u).obj (Upper.obj P).carrier) :
    upS u (U ≫ (upperIso u P).hom.arrow) = toS U := by
  rw [upS, Category.assoc]
  change toS (U ≫ ((upperIso u P).hom ≫ (upperIso u P).inv).arrow) = _
  rw [Iso.hom_inv_id]
  exact congrArg toS (Category.comp_id U)

omit [MonoidalClosed (Over T)] in
/-- Upper sets of `P` at `Σ_u W` are determined by their members at stages over `T`. -/
theorem upper_ext {W : Over T} {U U' : (push u).obj W ⟶ (Upper.obj P).carrier}
    (h : ∀ ⦃W' : Over T⦄ (k : W' ⟶ W) (a : W' ⟶ (reindex u).obj P.carrier),
      Upper.Mem P (toS a) ((push u).map k ≫ U) ↔ Upper.Mem P (toS a) ((push u).map k ≫ U')) :
    U = U' := by
  apply Upper.ext
  refine forall_push.mpr fun W' k => ?_
  rw [forall_elt]
  exact h k

theorem upS_constant {W : Over T} (t : W ⟶ omega Ω T) :
    upS u (t ≫ Upper.constant (omegaObj u P)) = truthS u t ≫ Upper.constant P := by
  apply upper_ext
  intro W' k a
  rw [upS_comp, mem_upS, ← Category.assoc, Upper.mem_constant, ← Category.assoc,
    Upper.mem_constant, truthS_comp, holds_truthS]

theorem upS_top {W : Over T} :
    upS u (toUnit W ≫ Upper.top (omegaObj u P)) = toUnit _ ≫ Upper.top P := by
  apply upper_ext
  intro W' k a
  rw [upS_comp, mem_upS, ← Category.assoc, ← Category.assoc]
  exact iff_of_true (Upper.mem_top _ _ _) (Upper.mem_top _ _ _)

theorem upS_meet {W : Over T} (U V : W ⟶ (Upper.obj (omegaObj u P)).carrier) :
    upS u (lift U V ≫ Upper.meet (omegaObj u P)) = lift (upS u U) (upS u V) ≫ Upper.meet P := by
  apply upper_ext
  intro W' k a
  rw [upS_comp, mem_upS, ← Category.assoc, comp_lift, Upper.mem_meet, ← Category.assoc,
    comp_lift, Upper.mem_meet, upS_comp, upS_comp, mem_upS, mem_upS]

theorem upS_comap {Q : OmegaCat (rho ρ S)} (f : P ⟶ Q) {W : Over T}
    (V : W ⟶ (Upper.obj (omegaObj u Q)).carrier) :
    upS u (V ≫ Upper.comap (omegaMap u f)) = upS u V ≫ Upper.comap f := by
  apply upper_ext
  intro W' k a
  rw [upS_comp, mem_upS, ← Category.assoc, Upper.mem_comap, ← Category.assoc, Upper.mem_comap,
    upS_comp, omegaMap_arrow, ← toS_comp_map, mem_upS]

omit [CartesianMonoidalCategory C] [MonoidalClosed (Over S)] [MonoidalClosed (Over T)] in
theorem holds_unpbFam {X : Over S} {B V : Over T} (G : Subobject ((reindex u).obj X ⊗ B))
    (a : V ⟶ (reindex u).obj X) (j : V ⟶ B) :
    Family.Holds (unpbFam u G) (toS a) ((push u).map j) ↔ Family.Holds G a j := by
  rw [← holds_pbFam', pbFam_unpbFam]

variable (u) in
/-- A family of upper sets of `u* P` parametrized by `W`, as a family of upper sets of `P`
parametrized by `Σ_u W`. -/
def famUp {W : Over T} (F : Subobject ((Upper.obj (omegaObj u P)).carrier ⊗ W)) :
    Subobject ((Upper.obj P).carrier ⊗ (push u).obj W) :=
  unpbFam u (pull ((upperIso u P).hom.arrow ▷ W) F)

theorem holds_famUp {W V : Over T} (F : Subobject ((Upper.obj (omegaObj u P)).carrier ⊗ W))
    (U : V ⟶ (reindex u).obj (Upper.obj P).carrier) (j : V ⟶ W) :
    Family.Holds (famUp u F) (toS U) ((push u).map j) ↔
      Family.Holds F (U ≫ (upperIso u P).hom.arrow) j := by
  rw [famUp, holds_unpbFam]
  change (pull _ F).Factors _ ↔ _
  rw [holds_pull, lift_whiskerRight]

theorem overtFamily_famUp {W : Over T} {F : Subobject ((Upper.obj (omegaObj u P)).carrier ⊗ W)}
    (h : OvertFamily (rho ρ T) (sigma σ T) F) :
    OvertFamily (rho ρ S) (sigma σ S) (famUp u F) := by
  rw [famUp, ← overtFamily_pbFam_iff, pbFam_unpbFam, overtFamily_pull_iso]
  exact h

theorem upS_union {W : Over T} (F : Subobject ((Upper.obj (omegaObj u P)).carrier ⊗ W)) :
    upS u (Upper.union (omegaObj u P) F) = Upper.union P (famUp u F) := by
  apply upper_ext
  intro W' k a
  rw [upS_comp, mem_upS, Upper.mem_union, Upper.mem_union]
  apply locally_push_iff
  intro V e
  rw [exists_elt]
  constructor
  · rintro ⟨U, hU, ha⟩
    refine ⟨U ≫ (upperIso u P).inv.arrow, ?_, ?_⟩
    · rw [← CategoryTheory.Functor.map_comp, holds_famUp, Category.assoc,
        ← OmegaFunctor.arrow_comp, Iso.inv_hom_id, OmegaFunctor.arrow_id, Category.comp_id]
      exact hU
    · rw [← toS_comp]
      exact (mem_upS (e ≫ a) U).mpr ha
  · rintro ⟨U, hU, ha⟩
    refine ⟨U ≫ (upperIso u P).hom.arrow, ?_, ?_⟩
    · rwa [← CategoryTheory.Functor.map_comp, holds_famUp] at hU
    · rw [← mem_upS, upS_ofS, toS_comp]
      exact ha

end Upper

/-! ## Observation structures -/

section Observation

variable {P : OmegaCat (rho ρ S)}

variable (u) in
/-- The reindexed observation structure, transported along `u* Up_S(P) ≅ Up_T(u* P)`. -/
def obsT (O : Subobject (Upper.obj P).carrier) :
    Subobject (Upper.obj (omegaObj u P)).carrier :=
  pull (upperIso u P).inv.arrow (pb u O)

theorem factors_obsT (O : Subobject (Upper.obj P).carrier) {W : Over T}
    (V : W ⟶ (Upper.obj (omegaObj u P)).carrier) :
    (obsT u O).Factors V ↔ O.Factors (upS u V) := by
  rw [obsT, holds_pull, factors_pb]
  rfl

/-- **The reindexing of an observation structure is an observation structure.** -/
theorem isObservationStructure_obsT {O : Subobject (Upper.obj P).carrier}
    (h : IsObservationStructure (sigma σ S) P O) :
    IsObservationStructure (sigma σ T) (omegaObj u P) (obsT u O) where
  constant j s := by
    rw [holds_globalFamily, factors_obsT, ← Category.assoc, upS_constant]
    have hs : (sigma σ S).Factors (truthS u (s ≫ (sigma σ T).arrow)) :=
      (factors_sigma_truthS _).mpr (Subobject.factors_comp_arrow s)
    have hc := h.constant (toUnit _) ((sigma σ S).factorThru _ hs)
    rw [holds_globalFamily, ← Category.assoc, Subobject.factorThru_arrow] at hc
    exact hc
  top j := by
    rw [holds_globalFamily, factors_obsT, upS_top]
    exact (holds_globalFamily ..).mp (h.top (toUnit _))
  meet j U V hU hV := by
    rw [holds_globalFamily, factors_obsT] at hU hV ⊢
    rw [upS_meet]
    exact (holds_globalFamily ..).mp (h.meet (toUnit _)
      ((holds_globalFamily ..).mpr hU) ((holds_globalFamily ..).mpr hV))
  union j F hF ho := by
    rw [holds_globalFamily, factors_obsT, upS_union]
    refine (holds_globalFamily ..).mp (h.union (toUnit _) (famUp u F) ?_ (overtFamily_famUp ho))
    refine forall_push.mpr fun W' k => ?_
    rw [forall_elt]
    intro U hU
    rw [holds_famUp] at hU
    have hm := (holds_globalFamily ..).mp (hF k _ hU)
    rw [factors_obsT, upS_ofS] at hm
    exact (holds_globalFamily ..).mpr hm

/-- **The reindexing of a Scott open is Scott open.** -/
theorem isScott_of_upS {D : Ideal.Algebra (rho ρ S)} {W : Over T}
    {V : W ⟶ (Upper.obj (omegaObj u D.A)).carrier} (h : Upper.IsScott D (upS u V)) :
    Upper.IsScott (dcpoObj u D) V := by
  unfold Upper.IsScott at h ⊢
  change V ≫ Upper.comap ((idealIso u D.A).inv ≫ omegaMap u D.a) =
    V ≫ Upper.dagger (omegaObj u D.A)
  apply Upper.ext
  intro W' e I
  simp only [← Category.assoc]
  rw [Upper.mem_comap, Upper.mem_dagger, ← mem_upS, OmegaFunctor.arrow_comp,
    omegaMap_arrow, ← Category.assoc, toS_comp_map, ← upS_comp, ← Upper.mem_comap,
    Category.assoc, h, ← Category.assoc, Upper.mem_dagger]
  symm
  apply locally_push_iff
  intro V' d
  rw [exists_elt]
  refine exists_congr fun p => and_congr ?_ ?_
  · rw [← toS_comp, ← Category.assoc, mem_idealIso_inv]
  · rw [← CategoryTheory.Functor.map_comp_assoc, upS_comp, mem_upS, Category.assoc]

end Observation

/-! ## Effective dcpos -/

section Effective

variable (u) in
/-- **`u*` on effective dcpos**: the reindexed dcpo with the reindexed observations. -/
def observedObj (X : ObservedDcpo (rho ρ S) (sigma σ S)) : ObservedDcpo (rho ρ T) (sigma σ T) where
  dcpo := dcpoObj u X.dcpo
  obs := obsT u X.obs
  isObservation := isObservationStructure_obsT X.isObservation
  scott _ V hV := isScott_of_upS (X.scott _ ((factors_obsT _ V).mp hV))

@[simp] theorem observedObj_dcpo (X : ObservedDcpo (rho ρ S) (sigma σ S)) :
    (observedObj u X).dcpo = dcpoObj u X.dcpo := rfl

@[simp] theorem observedObj_obs (X : ObservedDcpo (rho ρ S) (sigma σ S)) :
    (observedObj u X).obs = obsT u X.obs := rfl

variable (u) in
/-- `u*` on effective maps. -/
def observedMap {X Y : ObservedDcpo (rho ρ S) (sigma σ S)} (f : X ⟶ Y) :
    observedObj u X ⟶ observedObj u Y :=
  ⟨dcpoMap u f.map, fun _ V hV => by
    change (obsT u Y.obs).Factors V at hV
    change (obsT u X.obs).Factors (V ≫ Upper.comap (omegaMap u f.map.f))
    rw [factors_obsT] at hV ⊢
    rw [upS_comap]
    exact f.preserves _ hV⟩

@[simp] theorem observedMap_map {X Y : ObservedDcpo (rho ρ S) (sigma σ S)} (f : X ⟶ Y) :
    (observedMap u f).map = dcpoMap u f.map := rfl

variable (ρ σ u) in
/-- **Reindexing of effective dcpos**, `u* : EDcpoΣ(E/S) → EDcpoΣ(E/T)`. -/
def observedFunctor : ObservedDcpo (rho ρ S) (sigma σ S) ⥤ ObservedDcpo (rho ρ T) (sigma σ T) where
  obj := observedObj u
  map := observedMap u
  map_id X := ObservedDcpo.hom_ext (omegaMap_id X.dcpo.A)
  map_comp f g := ObservedDcpo.hom_ext (omegaMap_comp f.map.f g.map.f)

end Effective

end EffectiveDomainTheory.Slice
