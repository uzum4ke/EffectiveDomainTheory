import EffectiveDomainTheory.Programs.PartialCoveredSpans
import EffectiveDomainTheory.Realizers.ModestPartialMaps
import EffectiveDomainTheory.Semidecidability.EffectiveToposModel
import EffectiveDomainTheory.Semidecidability.RelativeNative

/-!
# Partial maps on a refinement of all source names (Theorem 38.5)

"Every semantic partial map has a canonical representative and also an implementation on a
regular-epimorphic refinement of all of `C`." Let `q : C ↠ X` and `r : D ↠ Y` be name presentations
and let `f̄ : X → LY` classify a partial map. The refinement is the pullback
`C′ = C ×_{LY} LD` of `q ≫ f̄` along `Lr`, with projections `π : C′ → C` and `h̄ : C′ → LD`.

* **`π` is epic.** `Relative.exists_refinedDomainLift` is the construction of the proof. Let `P` be
  partitioned names, `S ≤ P` semidecidable and `v : S → Y`. A stream `θ` classifies `S`, and
  `j : T ↠ H_θ` is a cover on which the value `v` has names in `D`. A program `b` for the totality
  of `j` computes from a name of a hit a name of some `t` above it. The refinement `P′`
  (`Relative.retained`) keeps over a point `x` of the hit support all `t` over its first hit which
  `b` computes there, and one dummy over every other point. Its names are the names of `x`. So the
  identity code lifts names, and `P′ ↠ P` is a cover (`Relative.retainedProj_cover`). On the hit
  support, first-hit search followed by `b` computes `t` (`Relative.retainedValue`). The case
  distinction on membership in the hit support is external. No representative is selected in any
  fibre.
* **`L` preserves regular epimorphisms** (`Relative.isRegularEpi_lifting_map`; in `Eff`,
  `EffectiveToposModel.eff_isRegularEpi_lifting_map`). It is the case `C = X = LY`, `q = 1`,
  `f̄ = 1`. The general projection `π` is its pullback (`isRegularEpi_refinedLeg`).
* **Implementations on a refinement.** Let `h : C' ⇀ D` implement `f̄` on names `π : C' → C`. Its
  domain is the inverse image of the domain of `f̄` (`domainOf_implementation`). When `π` is a
  cover, the restriction of `h` to its domain is a span which represents `f̄`
  (`represents_implementation`).
* **The refined implementation.** `refinedOut` interprets `f̄` (`refinedOut_map`), and its domain is
  exactly the inverse image of the domain of `f̄` (`domainOf_refinedOut`). Restricted to that domain
  it is a span that represents `f̄` (`represents_refined`), so its class is the class of the
  canonical span (`mk_refined`).
* **Substitution.** The defining pullback commutes with a change of names `c : N → C`
  (`isPullback_refinedSubst`).
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open EffectiveTopos EffectiveTopos.Computability EffectiveTopos.RealizabilityObject
open EffectiveTopos.Partiality

namespace Relative

open Programs

variable {A : Type u} {p : RelativePCA A}

/-! ## The refinement of the names -/

section Retained

variable {P T : Assembly.{u, max u v} p} (θ : P ⟶ streams.{u, v} p) (j : T ⟶ hitAssembly θ)
  (b : A)

/-- The points retained over `x`. If `x` is in the hit support, these are the `t` over its first hit
such that `b` computes a name of `t` from each name of the hit. Otherwise there is one dummy. -/
def Retained (x : P) (z : Option T) : Prop :=
  (∀ hx : x ∈ Hit θ, ∃ t, z = some t ∧ (j t).val = (x, ULift.up (Nat.find hx)) ∧
    ∀ a, P.realizes a x → ∃ c ∈ p.app b (p.pair a (numeral p (Nat.find hx))), T.realizes c t) ∧
  (x ∉ Hit θ → z = none)

/-- The refinement `P′` over `P`. Every point over `x` has the names of `x`. -/
def retained : Assembly.{u, max u v} p where
  Carrier := {z : P × Option T // Retained θ j b z.1 z.2}
  realizes a z := P.realizes a z.val.1
  inhabited z := P.inhabited z.val.1

instance [Assembly.IsPartitioned P] : Assembly.IsPartitioned (retained θ j b) where
  unique_realizer z := Assembly.IsPartitioned.unique_realizer z.val.1

/-- The projection `P′ → P`, tracked by the identity. -/
def retainedProj : retained θ j b ⟶ P where
  toFun z := z.val.1
  tracked := ⟨p.identity, RelativePCA.identity_mem, fun a _ ha => ⟨a, by simp, ha⟩⟩

variable {b} in
/-- **Theorem 38.5**: every fibre of `P′ → P` is inhabited and the identity lifts names. -/
theorem retainedProj_cover [Assembly.IsPartitioned P]
    (hb : ∀ d h, (hitAssembly θ).realizes d h → ∃ t c, j t = h ∧ c ∈ p.app b d ∧ T.realizes c t) :
    Assembly.Cover (retainedProj θ j b) := by
  refine ⟨p.identity, RelativePCA.identity_mem, fun a x ha => ?_⟩
  suffices h : ∃ z, Retained θ j b x z by
    obtain ⟨z, hz⟩ := h
    exact ⟨⟨(x, z), hz⟩, a, rfl, by simp, ha⟩
  by_cases hx : x ∈ Hit θ
  · obtain ⟨t, c, ht, hc, hct⟩ := hb (p.pair a (numeral p (Nat.find hx)))
      ⟨(x, ULift.up (Nat.find hx)), Nat.find_spec hx⟩ ⟨a, rfl, ha⟩
    refine ⟨some t, fun hx' => ⟨t, rfl, congrArg Subtype.val ht, fun a' ha' => ?_⟩,
      fun h => absurd hx h⟩
    rw [Assembly.IsPartitioned.unique_realizer x a' a ha' ha]
    exact ⟨c, hc, hct⟩
  · exact ⟨none, fun h => absurd h hx, fun _ => rfl⟩

theorem retained_isSome (z : retained θ j b) (hz : z ∈ Hit (retainedProj θ j b ≫ θ)) :
    z.val.2.isSome := by
  obtain ⟨t, ht, -⟩ := z.property.1 hz
  rw [ht]
  rfl

variable {b} in
/-- The retained point over the hit support, computed by first-hit search and `b`. -/
def retainedValue (hbm : b ∈ p.permitted) :
    Assembly.restrict (retained θ j b) (fun z => z ∈ Hit (retainedProj θ j b ≫ θ)) ⟶ T where
  toFun z := z.val.val.2.get (retained_isSome θ j b z.val z.property)
  tracked := by
    obtain ⟨t, ht, hts⟩ := stream_family_name θ
    refine ⟨firstHitCode p t b, firstHitCode_mem ht hbm, fun a z ha => ?_⟩
    obtain ⟨d, hd, hds⟩ := hts a z.val.val.1 ha
    obtain ⟨t', ht', -, hc⟩ := z.val.property.1 z.property
    obtain ⟨c, hc, hct⟩ := hc a ha
    refine ⟨c, ?_, ?_⟩
    · rw [app_firstHitCode hd hds z.property]
      exact hc
    · have e : z.val.val.2.get (retained_isSome θ j b z.val z.property) = t' :=
        Option.get_of_eq_some _ ht'
      change T.realizes c (z.val.val.2.get (retained_isSome θ j b z.val z.property))
      rw [e]
      exact hct

theorem retainedValue_spec (hbm : b ∈ p.permitted) :
    retainedValue θ j hbm ≫ j ≫ hitProj θ =
      Assembly.inclusion (retained θ j b) (fun z => z ∈ Hit (retainedProj θ j b ≫ θ)) ≫
        retainedProj θ j b := by
  refine Assembly.Hom.ext fun z => ?_
  obtain ⟨t', ht', hj, -⟩ := z.val.property.1 z.property
  have e : z.val.val.2.get (retained_isSome θ j b z.val z.property) = t' :=
    Option.get_of_eq_some _ ht'
  change (j (z.val.val.2.get _)).val.1 = z.val.val.1
  rw [e, hj]

end Retained

/-! ## Lifting a value over the refinement -/

section Lift

variable [Nontrivial A] {P : Assembly.{u, max u v} p} [Assembly.IsPartitioned P]
  {D Y : RealizabilityObject.{u, max u v} p} (r : D ⟶ Y) [IsRegularEpi r]

/-- **Theorem 38.5**, the construction of the refinement. On partitioned names `P`, a map
`v : S → Y` from a semidecidable subobject lifts through any cover `r : D ↠ Y` over a refinement
`π : P′ ↠ P` of all of `P`. -/
theorem exists_refinedDomainLift (S : Subobject (Assembly.quotientObject P))
    (hS : Semidecidable p S) (v : (S : RealizabilityObject.{u, max u v} p) ⟶ Y) :
    ∃ (P' : Assembly.{u, max u v} p) (_ : Assembly.IsPartitioned P') (π : P' ⟶ P),
      IsRegularEpi (Assembly.quotientMap π) ∧
        ∃ d : (((Subobject.pullback (Assembly.quotientMap π)).obj S :
              Subobject (Assembly.quotientObject P')) : RealizabilityObject.{u, max u v} p) ⟶ D,
          d ≫ r = Subobject.pullbackπ (Assembly.quotientMap π) S ≫ v := by
  obtain ⟨θ, hθ⟩ := ChoiceFree.exists_stream_of_semidecidable S hS
  have hfac : S.Factors (Assembly.quotientMap (hitProj θ)) := by
    rw [← hθ, ← hitProj_image]
    exact (Subobject.factors_iff _ _).mpr ⟨_, imageSubobject_arrow_comp _⟩
  let e := S.factorThru _ hfac
  have he : e ≫ S.arrow = Assembly.quotientMap (hitProj θ) := Subobject.factorThru_arrow _ _ _
  -- names of the value over the hits
  let F := pullback (e ≫ v) r
  obtain ⟨E⟩ := nonempty_equalityPrograms F
  have := isRegularEpi_equalityCoverMap F E
  obtain ⟨j, hj⟩ := Assembly.embedding.map_surjective
    (X := equalityCover F E) (Y := hitAssembly θ) (equalityCoverMap F E ≫ pullback.fst (e ≫ v) r)
  replace hj : Assembly.quotientMap j = equalityCoverMap F E ≫ pullback.fst (e ≫ v) r := hj
  have : IsRegularEpi (Assembly.quotientMap j) := by
    rw [hj]
    exact isRegularEpi_comp _ _
  obtain ⟨b, hbm, hb⟩ := Assembly.cover_of_quotientMap_regularEpi j
  let P' := retained θ j b
  let π : P' ⟶ P := retainedProj θ j b
  have hπ : IsRegularEpi (Assembly.quotientMap π) := by
    change IsRegularEpi (Assembly.embedding.map π)
    have := Assembly.isRegularEpi_of_cover π (retainedProj_cover θ j hb)
    infer_instance
  let S' := (Subobject.pullback (Assembly.quotientMap π)).obj S
  let m := Assembly.quotientMap (Assembly.inclusion P' (fun z => z ∈ Hit (π ≫ θ)))
  have : Mono m := Assembly.embedding.map_mono _
  have hSm : S' = Subobject.mk m := by
    rw [← imageSubobject_mono, ChoiceFree.imageSubobject_hitSupport, streamClassifier_comp, hθ]
  let J := Subobject.isoOfEq _ _ hSm ≪≫ Subobject.underlyingIso m
  have hJ : J.inv ≫ S'.arrow = m := by simp [J, Subobject.isoOfEq]
  refine ⟨P', inferInstance, π, hπ, J.hom ≫ Assembly.quotientMap (retainedValue θ j hbm) ≫
    equalityCoverMap F E ≫ pullback.snd (e ≫ v) r, ?_⟩
  have key : Assembly.quotientMap (retainedValue θ j hbm) ≫ Assembly.quotientMap j ≫ e =
      J.inv ≫ Subobject.pullbackπ (Assembly.quotientMap π) S := by
    apply (cancel_mono S.arrow).mp
    rw [Category.assoc, Category.assoc, Category.assoc, he, ← quotientMap_comp,
      ← quotientMap_comp, retainedValue_spec, quotientMap_comp,
      (Subobject.isPullback (Assembly.quotientMap π) S).w, reassoc_of% hJ]
  rw [Category.assoc, Category.assoc, Category.assoc, ← pullback.condition,
    ← reassoc_of% hj, reassoc_of% key, J.hom_inv_id_assoc]

variable (L : ∀ Y : RealizabilityObject.{u, max u v} p,
  PartialMapClassifier truthRepresentation (sigmaTruth.{u, v} p) Y)

/-- **Theorem 38.5**: over a refinement of all of the partitioned names `P`, a partial map has a
partial lift through any cover `r`, with exactly the pulled-back domain. -/
theorem exists_refined_adequate {X : RealizabilityObject.{u, max u v} p}
    (q : Assembly.quotientObject P ⟶ X) (U : X ⟶ (L Y).obj) :
    ∃ (P' : Assembly.{u, max u v} p) (_ : Assembly.IsPartitioned P') (π : P' ⟶ P)
      (_ : IsRegularEpi (Assembly.quotientMap π)) (u : Assembly.quotientObject P' ⟶ (L D).obj),
        Adequate ChoiceFree.rosoliniDominance L (Assembly.quotientMap π ≫ q) r U u := by
  let S := domainOf L (q ≫ U)
  have hS : Admissible truthRepresentation (sigmaTruth.{u, v} p) S := domainOf_admissible L _
  let v : (S : RealizabilityObject p) ⟶ Y :=
    Subobject.pullbackπ (q ≫ U) (Subobject.mk (L Y).defined) ≫
      (Subobject.underlyingIso (L Y).defined).hom
  have hv : IsPullback v S.arrow (L Y).defined (q ≫ U) :=
    (Subobject.isPullback (q ≫ U) (Subobject.mk (L Y).defined)).of_iso (Iso.refl _)
      (Subobject.underlyingIso (L Y).defined) (Iso.refl _) (Iso.refl _) (by simp [v])
      (by simp [S, domainOf]) (by simp) (by simp)
  obtain ⟨P', hP', π, hπ, d, hd⟩ := exists_refinedDomainLift r S hS v
  let S' := (Subobject.pullback (Assembly.quotientMap π)).obj S
  have hv' : IsPullback (Subobject.pullbackπ (Assembly.quotientMap π) S ≫ v) S'.arrow
      (L Y).defined (Assembly.quotientMap π ≫ q ≫ U) :=
    (Subobject.isPullback (Assembly.quotientMap π) S).paste_horiz hv
  have hS' : Admissible truthRepresentation (sigmaTruth.{u, v} p) (Subobject.mk S'.arrow) := by
    rw [Subobject.mk_arrow]
    exact admissible_pullback _ _ _ hS
  refine ⟨P', hP', π, hπ, (L _).name S'.arrow d hS', (L Y).hom_ext fun {T} n y => ?_⟩
  rw [← Category.assoc, lifting_map_value, Category.assoc (Assembly.quotientMap π),
    (L Y).value_iff hv']
  constructor
  · rintro ⟨e, he, rfl⟩
    obtain ⟨w, hw, rfl⟩ := ((L _).value_iff ((L _).name_pullback S'.arrow d hS') n e).mp he
    exact ⟨w, hw, by rw [← hd, Category.assoc]⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨w ≫ d, ((L _).value_iff ((L _).name_pullback S'.arrow d hS') _ _).mpr ⟨w, hw, rfl⟩,
      by rw [Category.assoc, hd]⟩

/-- **Theorem 38.5**: `L` preserves regular epimorphisms, without external choice. -/
theorem isRegularEpi_lifting_map (hD : IsDominance truthRepresentation (sigmaTruth.{u, v} p)) :
    IsRegularEpi ((PartialMapClassifier.liftingFunctor hD L).map r) := by
  obtain ⟨E⟩ := nonempty_equalityPrograms (L Y).obj
  have := isRegularEpi_equalityCoverMap (L Y).obj E
  obtain ⟨P', -, π, hπ, u, hu⟩ := exists_refined_adequate r L (equalityCoverMap (L Y).obj E) (𝟙 _)
  replace hu : u ≫ (PartialMapClassifier.liftingFunctor hD L).map r =
      (Assembly.quotientMap π ≫ equalityCoverMap (L Y).obj E) ≫ 𝟙 _ := hu
  have : IsRegularEpi (u ≫ (PartialMapClassifier.liftingFunctor hD L).map r) := by
    rw [hu, Category.comp_id]
    exact isRegularEpi_comp _ _
  exact isRegularEpi_of_comp u _

end Lift

end Relative

/-! ## The refinement of all source names -/

section Refined

open PartialMapClassifier (liftingFunctor)
open IndexedLogic InternalLogic

variable {C : Type u} [Category.{v} C] [Regular C] {Ω : C}
variable {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω} (hD : IsDominance ρ σ)
variable (L : ∀ A : C, PartialMapClassifier ρ σ A) {P Q : Pres C}
variable (F : P.base ⟶ (L Q.base).obj)

/-! ### Implementations on a refinement of the source names -/

section Implementation

variable {F} {C' : C} {π : C' ⟶ P.names} {h : C' ⟶ (L Q.names).obj}

include hD in
/-- An implementation `h : C' ⇀ D` of `F` on a refinement `π : C' → C` is defined exactly on the
inverse image of the domain. -/
theorem domainOf_implementation (e : h ≫ (liftingFunctor hD L).map Q.cover = π ≫ P.cover ≫ F) :
    domainOf L h = pull (π ≫ P.cover) (domainOf L F) := by
  refine eq_of_holds fun T x => ?_
  rw [holds_pull, factors_domainOf, factors_domainOf, Category.assoc, Category.assoc, ← e]
  constructor
  · rintro ⟨d, hd⟩
    exact ⟨d ≫ Q.cover, by
      rw [← Category.assoc]
      exact (lifting_map_value (hD := hD) L Q.cover _ _).mpr ⟨d, hd, rfl⟩⟩
  · rintro ⟨y, hy⟩
    rw [← Category.assoc] at hy
    obtain ⟨d, hd, -⟩ := (lifting_map_value (hD := hD) L Q.cover _ _).mp hy
    exact ⟨d, hd⟩

variable (h) in
/-- The value of a partial map on its domain. -/
def domainValue : (domainOf L h : C) ⟶ Q.names :=
  Subobject.pullbackπ h (Subobject.mk (L Q.names).defined) ≫
    (Subobject.underlyingIso (L Q.names).defined).hom

variable (h) in
theorem domainValue_defined : (domainOf L h).arrow ≫ h =
    domainValue L h ≫ (L Q.names).defined := by
  rw [domainValue, Category.assoc, Subobject.underlyingIso_hom_comp_eq_mk]
  exact (Subobject.isPullback h (Subobject.mk (L Q.names).defined)).w.symm

/-- Restricted to its domain, an implementation of `F` on a refinement of the source names is a span
which represents `F`. -/
theorem represents_implementation [IsRegularEpi π]
    (e : h ≫ (liftingFunctor hD L).map Q.cover = π ≫ P.cover ≫ F) :
    PartialSpan.Represents ((domainOf L h).arrow ≫ π) (domainValue L h) F where
  value := by
    rw [Category.assoc, ← e, reassoc_of% (domainValue_defined L h), ← Category.assoc]
    exact ((lifting_map_value (hD := hD) L Q.cover (domainValue L h ≫ (L Q.names).defined)
      (domainValue L h ≫ Q.cover)).mpr ⟨_, rfl, rfl⟩).trans (Category.assoc _ _ _)
  cover T c y hc := by
    let l := localRepresentative π c
    have h' : (domainOf L h).Factors l.representative := by
      rw [domainOf_implementation hD L e, holds_pull, factors_domainOf]
      refine ⟨l.cover ≫ y, ?_⟩
      rw [Category.assoc, Category.assoc π, reassoc_of% l.comm, ← Category.assoc c, hc,
        Category.assoc]
    exact ⟨l.context, l.cover, l.isRegularEpi, (domainOf L _).factorThru _ h', by
      rw [Subobject.factorThru_arrow_assoc, l.comm]⟩

end Implementation

/-! ### The canonical refinement -/

/-- **Theorem 38.5**: the refinement `C′ = C ×_{LY} LD` of the source names. -/
def refinedNames : C := pullback (P.cover ≫ F) ((liftingFunctor hD L).map Q.cover)

/-- The projection `π : C′ → C`. -/
def refinedLeg : refinedNames hD L F ⟶ P.names :=
  pullback.fst (P.cover ≫ F) ((liftingFunctor hD L).map Q.cover)

/-- The partial implementation `h̄ : C′ → LD`. -/
def refinedOut : refinedNames hD L F ⟶ (L Q.names).obj :=
  pullback.snd (P.cover ≫ F) ((liftingFunctor hD L).map Q.cover)

theorem isPullback_refined : IsPullback (refinedLeg hD L F) (refinedOut hD L F) (P.cover ≫ F)
    ((liftingFunctor hD L).map Q.cover) :=
  IsPullback.of_hasPullback _ _

/-- **Theorem 38.5**: `(Lr) h̄ = f̄ q π`. -/
theorem refinedOut_map : refinedOut hD L F ≫ (liftingFunctor hD L).map Q.cover =
    refinedLeg hD L F ≫ P.cover ≫ F :=
  (isPullback_refined hD L F).w.symm

/-- **Theorem 38.5**: `π` is the pullback of `Lr`, so it is a cover when `L` preserves covers. -/
theorem isRegularEpi_refinedLeg [IsRegularEpi ((liftingFunctor hD L).map Q.cover)] :
    IsRegularEpi (refinedLeg hD L F) :=
  Regular.regularEpiIsStableUnderBaseChange.of_isPullback (isPullback_refined hD L F).flip
    (inferInstanceAs (IsRegularEpi ((liftingFunctor hD L).map Q.cover)))

/-- **Theorem 38.5**: the implementation is defined exactly on the inverse image of the domain. -/
theorem domainOf_refinedOut : domainOf L (refinedOut hD L F) =
    pull (refinedLeg hD L F ≫ P.cover) (domainOf L F) :=
  domainOf_implementation hD L (refinedOut_map hD L F)

/-- The value of the implementation on its domain. -/
abbrev refinedValue : (domainOf L (refinedOut hD L F) : C) ⟶ Q.names :=
  domainValue L (refinedOut hD L F)

theorem refinedValue_defined : (domainOf L (refinedOut hD L F)).arrow ≫ refinedOut hD L F =
    refinedValue hD L F ≫ (L Q.names).defined :=
  domainValue_defined L (refinedOut hD L F)

/-- **Theorem 38.5**: restricted to its domain, the refined implementation represents the partial
map. -/
theorem represents_refined [IsRegularEpi ((liftingFunctor hD L).map Q.cover)] :
    PartialSpan.Represents ((domainOf L (refinedOut hD L F)).arrow ≫ refinedLeg hD L F)
      (refinedValue hD L F) F :=
  have := isRegularEpi_refinedLeg hD L F
  represents_implementation hD L (refinedOut_map hD L F)

variable {hD L} in
/-- **Theorem 38.5**: the refined implementation, restricted to its domain, has the span class of
the canonical representative. -/
theorem mk_refined {P Q : PCovPres hD L} (φ : P ⟶ Q)
    [IsRegularEpi ((liftingFunctor hD L).map Q.pres.cover)] :
    (⟦PartialSpan.ofRepresents _ _
      (represents_refined hD L (P := P.pres) (Q := Q.pres) (PCovPres.Hom.denote φ))⟧ :
        PCovPres.Hom P Q) = φ :=
  PCovPres.Hom.denote_injective (PartialSpan.denote_ofRepresents L _ _ _)

variable {P' : Pres C} (c : P'.names ⟶ P.names) (x : P'.base ⟶ P.base)

variable {c x} in
theorem refinedSubst_comm (hc : P'.cover ≫ x = c ≫ P.cover) :
    (refinedLeg hD L (P := P') (Q := Q) (x ≫ F) ≫ c) ≫ P.cover ≫ F =
      refinedOut hD L (P := P') (Q := Q) (x ≫ F) ≫ (liftingFunctor hD L).map Q.cover := by
  rw [Category.assoc, ← reassoc_of% hc]
  exact (refinedOut_map hD L (P := P') (Q := Q) (x ≫ F)).symm

/-- **Theorem 38.5**, substitution: a change of names `c : N → C` with interpretation
`q′ ≫ x = c ≫ q` acts on the refinements. -/
def refinedSubst (hc : P'.cover ≫ x = c ≫ P.cover) :
    refinedNames hD L (P := P') (Q := Q) (x ≫ F) ⟶ refinedNames hD L F :=
  pullback.lift (refinedLeg hD L (P := P') (Q := Q) (x ≫ F) ≫ c)
    (refinedOut hD L (P := P') (Q := Q) (x ≫ F)) (refinedSubst_comm hD L F hc)

/-- The implementation for `x ≫ f̄` is the substitution of the implementation for `f̄`. -/
theorem refinedSubst_out (hc : P'.cover ≫ x = c ≫ P.cover) :
    refinedSubst hD L F c x hc ≫ refinedOut hD L F =
      refinedOut hD L (P := P') (Q := Q) (x ≫ F) :=
  pullback.lift_snd _ _ _

theorem refinedSubst_leg (hc : P'.cover ≫ x = c ≫ P.cover) :
    refinedSubst hD L F c x hc ≫ refinedLeg hD L F =
      refinedLeg hD L (P := P') (Q := Q) (x ≫ F) ≫ c :=
  pullback.lift_fst _ _ _

/-- **Theorem 38.5**, substitution: the refinement for `x ≫ f̄` is the pullback of the refinement
for `f̄` along the change of names. -/
theorem isPullback_refinedSubst (hc : P'.cover ≫ x = c ≫ P.cover) :
    IsPullback (refinedSubst hD L F c x hc) (refinedLeg hD L (P := P') (Q := Q) (x ≫ F))
      (refinedLeg hD L F) c := by
  refine IsPullback.of_right (h₁₂ := refinedOut hD L F) (h₂₂ := P.cover ≫ F)
    (v₁₃ := (liftingFunctor hD L).map Q.cover) ?_ (refinedSubst_leg hD L F c x hc)
    (isPullback_refined hD L F).flip
  rw [refinedSubst_out, ← reassoc_of% hc]
  exact (isPullback_refined hD L (P := P') (Q := Q) (x ≫ F)).flip

end Refined

/-! ## The relative toposes and `Eff` -/

namespace Relative

open PartialMapClassifier (liftingFunctor)

variable {A : Type u} {p : RelativePCA A} [Nontrivial A]
  {σ : Subobject (truthValues.{u, v} p)}

/-- `L` preserves regular epimorphisms for every description of the dominance `Σ`. -/
theorem isRegularEpi_lifting_map_of_eq (hσ : σ = sigmaTruth.{u, v} p)
    (hD : IsDominance truthRepresentation σ)
    (L : ∀ Y : RealizabilityObject.{u, max u v} p, PartialMapClassifier truthRepresentation σ Y)
    {D Y : RealizabilityObject.{u, max u v} p} (r : D ⟶ Y) [IsRegularEpi r] :
    IsRegularEpi ((liftingFunctor hD L).map r) := by
  subst hσ
  exact isRegularEpi_lifting_map r L hD

end Relative

namespace EffectiveToposModel

open PartialMapClassifier (liftingFunctor)

/-- **Theorem 38.5** in `Eff`: `L` preserves regular epimorphisms. -/
theorem eff_isRegularEpi_lifting_map {D Y : E.{v}} (r : D ⟶ Y) [IsRegularEpi r] :
    IsRegularEpi ((liftingFunctor rosoliniDominance.{v} nativeClassifier).map r) :=
  Relative.isRegularEpi_lifting_map_of_eq NativeComparison.sigmaTruth_native.symm _ _ r

/-- **Theorem 38.5** in `Eff`: every partial map `f̄ : X → LY` between the bases of arbitrary name
presentations `q : C ↠ X` and `r : D ↠ Y` is implemented on the refinement
`π : C ×_{LY} LD ↠ C` of all of `C`. The implementation interprets `f̄`, its domain is the inverse
image of the domain of `f̄`, and its restriction to that domain is a representative of `f̄`. -/
theorem eff_refined_implementation {P Q : Pres E.{v}}
    (F : P.base ⟶ (nativeClassifier Q.base).obj) :
    IsRegularEpi (refinedLeg rosoliniDominance.{v} nativeClassifier F) ∧
      refinedOut rosoliniDominance nativeClassifier F ≫
          (liftingFunctor rosoliniDominance nativeClassifier).map Q.cover =
        refinedLeg rosoliniDominance nativeClassifier F ≫ P.cover ≫ F ∧
      domainOf nativeClassifier (refinedOut rosoliniDominance nativeClassifier F) =
        IndexedLogic.pull (refinedLeg rosoliniDominance nativeClassifier F ≫ P.cover)
          (domainOf nativeClassifier F) ∧
      PartialSpan.Represents
        ((domainOf nativeClassifier (refinedOut rosoliniDominance nativeClassifier F)).arrow ≫
          refinedLeg rosoliniDominance nativeClassifier F)
        (refinedValue rosoliniDominance nativeClassifier F) F := by
  have := eff_isRegularEpi_lifting_map Q.cover
  exact ⟨isRegularEpi_refinedLeg _ _ F, refinedOut_map _ _ F, domainOf_refinedOut _ _ F,
    represents_refined _ _ F⟩

end EffectiveToposModel

end EffectiveDomainTheory
