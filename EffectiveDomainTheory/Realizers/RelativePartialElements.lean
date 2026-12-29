import EffectiveDomainTheory.Realizers.RelativeFormulas
import EffectiveDomainTheory.Semidecidability.PartialMapClassifier

/-!
# Names for partial elements (§27.1, the presentation step of Theorem 27.1)

Over a partitioned parameter object `P`, a presentation of a map into `LΣ X_τ`
(`PartialPresentation τ P`) consists of a tracked stream `θ` and a tracked map
`v : H_θ → P_τ` satisfying `τ(v(p, n), v(p, m))` whenever `θ_p(n) = θ_p(m) = 1`. Its domain is
the hit support of the stream, regardless of where else a tracker happens to be defined.

* `PartialPresentation.toPartial L`: the map `P → LΣ X_τ` presented, for any partial map
  classifier `L` of `Σ`. Its extent is the stream classifier and its value descends along
  `H_θ ↠ D_θ` (`exists_desc_of_regularEpi`). The kernel pair of the hit cover is
  `H_θ ×_P H_θ`, so the displayed condition is exactly descent.
* `PartialPresentation.toPartial_eq_iff`: two presentations present the same map iff their hit
  supports agree and their values are `τ`-equivalent on pairs of hits over the same parameter.
* `PartialPresentation.toPartial_surjective`: every map `P → LΣ X_τ` is presented.
* `PartialPresentation.equiv`: the resulting bijection between presentation classes and maps
  `P → LΣ X_τ`.
* `PartialPresentation.toPartial_reindex`: the bijection is natural in the parameter.
  Reindexing along a tracked `f : P' → P` (the stream `f ; θ` and the value on reindexed hits,
  `hitReindex`) presents the composite `P' → P → LΣ X_τ`.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v

namespace EffectiveDomainTheory.Relative

open EffectiveTopos EffectiveTopos.Computability EffectiveTopos.Realizability
open EffectiveTopos.RealizabilityObject EffectiveTopos.Partiality
open CategoryTheory CategoryTheory.Limits

variable {A : Type u} {p : RelativePCA A}

/-- Descent along a regular epimorphism of a map that is constant on its kernel pair. -/
theorem exists_desc_of_regularEpi {C : Type*} [Category C] {E U Z : C} (e : E ⟶ U)
    [IsRegularEpi e] (g : E ⟶ Z) (h : ∀ {K : C} (a b : K ⟶ E), a ≫ e = b ≫ e → a ≫ g = b ≫ g) :
    ∃ f : U ⟶ Z, e ≫ f = g := by
  obtain ⟨r⟩ := IsRegularEpi.regularEpi (f := e)
  obtain ⟨f, hf⟩ := Cofork.IsColimit.desc' r.isColimit g (h _ _ r.w)
  exact ⟨f, hf⟩

variable (τ : PER A) (P : Assembly.{u, max u v} p)

/-- §27.1: a presentation of a partial element of `X_τ` over `P`. A tracked stream `θ` gives
the domain and a tracked value `v : H_θ → P_τ` is `τ`-extensional on hits over the same
parameter. -/
structure PartialPresentation where
  /-- The domain stream `θ`. -/
  stream : P ⟶ streams.{u, v} p
  /-- The value on hits. -/
  value : hitAssembly stream ⟶ perCover.{u, v} (p := p) τ
  extensional : ∀ h h' : hitAssembly stream, h.val.1 = h'.val.1 →
    τ.rel (value h).down.val (value h').down.val

namespace PartialPresentation

variable {τ P}
variable (L : PartialMapClassifier truthRepresentation (sigmaTruth.{u, v} p)
  (Assembly.quotientObject (perAssembly.{u, v} (p := p) τ)))

/-- The value on hit names, in `X_τ`. -/
def hitValue (R : PartialPresentation τ P) :
    Assembly.quotientObject (hitAssembly R.stream) ⟶ Assembly.quotientObject (perAssembly τ) :=
  Assembly.quotientMap (R.value ≫ perQuotient τ)

theorem fiber_hitProj (θ : P ⟶ streams.{u, v} p) :
    Assembly.fiberFst (hitProj θ) (hitProj θ) ≫ hitProj θ =
      Assembly.fiberSnd (hitProj θ) (hitProj θ) ≫ hitProj θ :=
  Assembly.Hom.ext fun z => z.property

/-- The value is constant on the kernel pair of the hit cover. -/
theorem hitValue_extensional (R : PartialPresentation τ P) {K : RealizabilityObject p}
    (a b : K ⟶ Assembly.quotientObject (hitAssembly R.stream))
    (h : a ≫ Assembly.quotientMap (hitProj R.stream) =
      b ≫ Assembly.quotientMap (hitProj R.stream)) : a ≫ R.hitValue = b ≫ R.hitValue := by
  have sq := isPullback_quotientMap_fiber (hitProj R.stream) (hitProj R.stream)
  have key : Assembly.fiberFst (hitProj R.stream) (hitProj R.stream) ≫ R.value ≫ perQuotient τ =
      Assembly.fiberSnd (hitProj R.stream) (hitProj R.stream) ≫ R.value ≫ perQuotient τ :=
    Assembly.Hom.ext fun z => (perQuotient_eq_iff τ _ _).mpr (R.extensional _ _ z.property)
  obtain ⟨k, rfl, rfl⟩ : ∃ k, k ≫ Assembly.quotientMap
      (Assembly.fiberFst (hitProj R.stream) (hitProj R.stream)) = a ∧
      k ≫ Assembly.quotientMap (Assembly.fiberSnd (hitProj R.stream) (hitProj R.stream)) = b :=
    ⟨sq.lift a b h, sq.lift_fst _ _ _, sq.lift_snd _ _ _⟩
  rw [Category.assoc, Category.assoc, hitValue, ← quotientMap_comp, ← quotientMap_comp, key]

/-- The regular epic cover `H_θ ↠ D_θ` of the domain. -/
def domCover (R : PartialPresentation τ P) :
    Assembly.quotientObject (hitAssembly R.stream) ⟶ (streamClassifier R.stream : _) :=
  factorThruImageSubobject (Assembly.quotientMap (hitProj R.stream)) ≫
    (Subobject.isoOfEq _ _ (hitProj_image R.stream)).hom

instance (R : PartialPresentation τ P) : IsRegularEpi R.domCover := isRegularEpi_comp _ _

@[reassoc]
theorem domCover_arrow (R : PartialPresentation τ P) :
    R.domCover ≫ (streamClassifier R.stream).arrow = Assembly.quotientMap (hitProj R.stream) := by
  simp [domCover, Subobject.isoOfEq]

/-- The value on the domain, descended from the hit names. -/
def domValue (R : PartialPresentation τ P) :
    (streamClassifier R.stream : RealizabilityObject p) ⟶
      Assembly.quotientObject (perAssembly τ) :=
  (exists_desc_of_regularEpi R.domCover R.hitValue fun a b h => R.hitValue_extensional a b (by
    rw [← domCover_arrow, reassoc_of% h])).choose

@[reassoc]
theorem domCover_domValue (R : PartialPresentation τ P) :
    R.domCover ≫ R.domValue = R.hitValue :=
  (exists_desc_of_regularEpi R.domCover R.hitValue fun a b h => R.hitValue_extensional a b (by
    rw [← domCover_arrow, reassoc_of% h])).choose_spec

/-- The map `P → LΣ X_τ` presented. -/
def toPartial (R : PartialPresentation τ P) :
    Assembly.quotientObject P ⟶ L.obj :=
  L.name (streamClassifier R.stream).arrow R.domValue (by
    rw [Subobject.mk_arrow]
    exact streamClassifier_semidecidable _)

theorem toPartial_test (R : PartialPresentation τ P) {T : RealizabilityObject p}
    (x : T ⟶ Assembly.quotientObject P) (y : T ⟶ Assembly.quotientObject (perAssembly τ)) :
    x ≫ R.toPartial L = y ≫ L.defined ↔
      ∃ w : T ⟶ (streamClassifier R.stream : _),
        w ≫ (streamClassifier R.stream).arrow = x ∧ w ≫ R.domValue = y :=
  L.value_iff (L.name_pullback _ _ _) x y

/-- The extent of the presented map is the stream classifier. -/
theorem pullback_toPartial (R : PartialPresentation τ P) :
    (Subobject.pullback (R.toPartial L)).obj (Subobject.mk L.defined) =
      streamClassifier R.stream := by
  exact (Subobject.pullback_obj_mk (L.name_pullback _ _ _)).trans (Subobject.mk_arrow _)

/-- One direction of the comparison of two presentations with equal supports. -/
theorem test_transfer [Assembly.IsPartitioned P] (R R' : PartialPresentation τ P)
    (hHit : Hit R.stream = Hit R'.stream)
    (hval : ∀ (h : hitAssembly R.stream) (h' : hitAssembly R'.stream), h.val.1 = h'.val.1 →
      τ.rel (R.value h).down.val (R'.value h').down.val)
    {T : RealizabilityObject p} (x : T ⟶ Assembly.quotientObject P)
    (y : T ⟶ Assembly.quotientObject (perAssembly τ)) :
    x ≫ R.toPartial L = y ≫ L.defined → x ≫ R'.toPartial L = y ≫ L.defined := by
  have hle : streamClassifier R.stream ≤ streamClassifier R'.stream :=
    ((streamClassifier_eq_iff _ _).mpr hHit).le
  obtain ⟨k, hk⟩ := exists_lift_of_partitioned R'.domCover
    (R.domCover ≫ Subobject.ofLE _ _ hle)
  obtain ⟨k', rfl⟩ := Assembly.embedding_full k
  have hk' : k' ≫ hitProj R'.stream = hitProj R.stream := by
    apply Assembly.embedding.map_injective
    change Assembly.quotientMap _ = Assembly.quotientMap _
    rw [quotientMap_comp, ← domCover_arrow, ← domCover_arrow, ← Subobject.ofLE_arrow hle,
      ← reassoc_of% hk]
  have hdv : Subobject.ofLE _ _ hle ≫ R'.domValue = R.domValue := by
    apply (cancel_epi R.domCover).mp
    rw [← Category.assoc, ← hk, Category.assoc, domCover_domValue, domCover_domValue,
      hitValue, hitValue]
    change Assembly.quotientMap _ ≫ _ = _
    rw [← quotientMap_comp]
    congr 1
    exact Assembly.Hom.ext fun h => (perQuotient_eq_iff τ _ _).mpr
      (τ.symm (hval h (k' h) (congrArg (fun m => Assembly.Hom.toFun m h) hk').symm))
  rw [toPartial_test, toPartial_test]
  rintro ⟨w, hw₁, hw₂⟩
  exact ⟨w ≫ Subobject.ofLE _ _ hle, by rw [Category.assoc, Subobject.ofLE_arrow, hw₁],
    by rw [Category.assoc, hdv, hw₂]⟩

/-- **§27.1**: two presentations present the same partial element iff their hit supports
agree and their values are `τ`-equivalent on pairs of hits over the same parameter. -/
theorem toPartial_eq_iff [Assembly.IsPartitioned P] (R R' : PartialPresentation τ P) :
    R.toPartial L = R'.toPartial L ↔ Hit R.stream = Hit R'.stream ∧
      ∀ (h : hitAssembly R.stream) (h' : hitAssembly R'.stream), h.val.1 = h'.val.1 →
        τ.rel (R.value h).down.val (R'.value h').down.val := by
  constructor
  · intro he
    have hdom : streamClassifier R.stream = streamClassifier R'.stream := by
      rw [← pullback_toPartial L R, he, pullback_toPartial]
    refine ⟨(streamClassifier_eq_iff _ _).mp hdom, fun h h' hh => ?_⟩
    let f₁ := Assembly.fiberFst (hitProj R.stream) (hitProj R'.stream)
    let f₂ := Assembly.fiberSnd (hitProj R.stream) (hitProj R'.stream)
    have hF : f₁ ≫ hitProj R.stream = f₂ ≫ hitProj R'.stream :=
      Assembly.Hom.ext fun z => z.property
    have h₁ : Assembly.quotientMap (f₁ ≫ hitProj R.stream) ≫ R.toPartial L =
        Assembly.quotientMap (f₁ ≫ R.value ≫ perQuotient τ) ≫ L.defined :=
      (toPartial_test L R _ _).mpr ⟨Assembly.quotientMap f₁ ≫ R.domCover,
        by rw [Category.assoc, domCover_arrow, quotientMap_comp],
        by rw [Category.assoc, domCover_domValue, hitValue, ← quotientMap_comp]⟩
    rw [he, toPartial_test] at h₁
    obtain ⟨w, hw₁, hw₂⟩ := h₁
    have hw : w = Assembly.quotientMap f₂ ≫ R'.domCover := by
      apply (cancel_mono (streamClassifier R'.stream).arrow).mp
      rw [hw₁, Category.assoc, domCover_arrow, hF, quotientMap_comp]
    rw [hw, Category.assoc, domCover_domValue, hitValue, ← quotientMap_comp] at hw₂
    have key := congrArg (fun m => Assembly.Hom.toFun m
      (⟨(h, h'), hh⟩ : Assembly.fiber (hitProj R.stream) (hitProj R'.stream)))
      (Assembly.embedding.map_injective hw₂)
    exact τ.symm ((perQuotient_eq_iff τ _ _).mp key)
  · rintro ⟨hHit, hval⟩
    apply L.hom_ext
    intro T x y
    exact ⟨test_transfer L R R' hHit hval x y, test_transfer L R' R hHit.symm
      (fun h' h hh => τ.symm (hval h h' hh.symm)) x y⟩

/-- **§27.1**: every map `P → LΣ X_τ` from a partitioned `P` is presented. -/
theorem toPartial_surjective [Assembly.IsPartitioned P] :
    Function.Surjective (toPartial (τ := τ) (P := P) L) := by
  intro a
  let m := pullback.snd L.defined a
  let vm := pullback.fst L.defined a
  have sq : IsPullback vm m L.defined a := IsPullback.of_hasPullback L.defined a
  have hD : Semidecidable p (Subobject.mk m) := L.admissible_pullback_span sq
  obtain ⟨θ, hθ⟩ := exists_stream_of_semidecidable _ hD
  have hfac : (Subobject.mk m).Factors (Assembly.quotientMap (hitProj θ)) := by
    rw [← hθ, ← hitProj_image]
    exact (Subobject.factors_iff _ _).mpr ⟨_, imageSubobject_arrow_comp _⟩
  obtain ⟨e₀, he₀⟩ := (Subobject.mk_factors_iff m _).mp hfac
  replace he₀ : e₀ ≫ m = Assembly.quotientMap (hitProj θ) := he₀
  obtain ⟨l, hl⟩ := exists_lift_of_partitioned (Assembly.quotientMap (perQuotient τ)) (e₀ ≫ vm)
  obtain ⟨v, rfl⟩ := Assembly.embedding_full l
  have hl' : Assembly.quotientMap (v ≫ perQuotient τ) = e₀ ≫ vm := by
    rw [quotientMap_comp]; exact hl
  have hext : ∀ h h' : hitAssembly θ, h.val.1 = h'.val.1 →
      τ.rel (v h).down.val (v h').down.val := by
    intro h h' hh
    have h₁ : Assembly.quotientMap (Assembly.fiberFst (hitProj θ) (hitProj θ)) ≫ e₀ =
        Assembly.quotientMap (Assembly.fiberSnd (hitProj θ) (hitProj θ)) ≫ e₀ := by
      apply (cancel_mono m).mp
      rw [Category.assoc, Category.assoc, he₀, ← quotientMap_comp, ← quotientMap_comp,
        fiber_hitProj]
    have key : Assembly.fiberFst (hitProj θ) (hitProj θ) ≫ v ≫ perQuotient τ =
        Assembly.fiberSnd (hitProj θ) (hitProj θ) ≫ v ≫ perQuotient τ := by
      apply Assembly.embedding.map_injective
      change Assembly.quotientMap _ = Assembly.quotientMap _
      rw [quotientMap_comp, quotientMap_comp (Assembly.fiberSnd _ _), hl', reassoc_of% h₁]
    let z : Assembly.fiber (hitProj θ) (hitProj θ) := ⟨(h, h'), hh⟩
    exact (perQuotient_eq_iff τ _ _).mp (congrArg (fun k => Assembly.Hom.toFun k z) key)
  let R : PartialPresentation τ P := ⟨θ, v, hext⟩
  refine ⟨R, ?_⟩
  let J := Subobject.isoOfEq _ _ hθ ≪≫ Subobject.underlyingIso m
  have hJm : J.hom ≫ m = (streamClassifier θ).arrow := by
    simp [J, Subobject.isoOfEq]
  have hde : R.domCover ≫ J.hom = e₀ := by
    apply (cancel_mono m).mp
    rw [Category.assoc, hJm, he₀]
    exact domCover_arrow R
  have hJv : J.hom ≫ vm = R.domValue := by
    apply (cancel_epi R.domCover).mp
    rw [domCover_domValue, hitValue, hl', reassoc_of% hde]
  apply L.hom_ext
  intro T x y
  rw [toPartial_test, L.value_iff sq]
  constructor
  · rintro ⟨w, hw₁, hw₂⟩
    exact ⟨w ≫ J.hom, by rw [Category.assoc, hJm, hw₁], by rw [Category.assoc, hJv, hw₂]⟩
  · rintro ⟨w, hw₁, hw₂⟩
    refine ⟨w ≫ J.inv, ?_, ?_⟩
    · rw [Category.assoc, ← hJm, J.inv_hom_id_assoc, hw₁]
    · rw [Category.assoc, ← hJv, J.inv_hom_id_assoc, hw₂]

/-- **§27.1**: presentation classes over a partitioned parameter correspond to maps
`P → LΣ X_τ`. Two presentations are identified exactly when `toPartial_eq_iff` holds. -/
def equiv [Assembly.IsPartitioned P] :
    Quotient (Setoid.ker (toPartial (τ := τ) (P := P) L)) ≃
      (Assembly.quotientObject P ⟶ L.obj) :=
  Setoid.quotientKerEquivOfSurjective _ (toPartial_surjective L)

/-! ### Naturality in the parameter -/

section Naturality

variable {P' : Assembly.{u, max u v} p}

/-- Reindexing of hits along a tracked map of parameters: `(x', n) ↦ (f x', n)`. -/
def hitReindex (f : P' ⟶ P) (θ : P ⟶ streams.{u, v} p) :
    hitAssembly (f ≫ θ) ⟶ hitAssembly θ where
  toFun xn := ⟨(f xn.val.1, xn.val.2), xn.property⟩
  tracked := by
    obtain ⟨t, ht, htf⟩ := f.tracked
    refine ⟨p.fanout (p.compose t p.first) p.second, by permitted, ?_⟩
    rintro _ xn ⟨a, rfl, ha⟩
    obtain ⟨b, hb, hbx⟩ := htf a _ ha
    refine ⟨p.pair b (Programs.numeral p xn.val.2.down), ?_, b, rfl, hbx⟩
    rw [p.app_fanout, p.app_compose, p.first_pair, Part.bind_some, p.second_pair]
    exact Part.mem_bind_iff.mpr ⟨b, hb, Part.mem_map _ (Part.mem_some _)⟩

@[reassoc]
theorem hitReindex_proj (f : P' ⟶ P) (θ : P ⟶ streams.{u, v} p) :
    hitReindex f θ ≫ hitProj θ = hitProj (f ≫ θ) ≫ f := Assembly.Hom.ext fun _ => rfl

/-- Reindexing a presentation along a tracked map of parameters. -/
def reindex (f : P' ⟶ P) (R : PartialPresentation τ P) : PartialPresentation τ P' where
  stream := f ≫ R.stream
  value := hitReindex f R.stream ≫ R.value
  extensional _ _ hh := R.extensional _ _ (congrArg (fun x => f x) hh)

/-- **§27.1**: the correspondence is natural in the parameter. Reindexing a presentation
along `f : P' → P` presents the composite `P' → P → LΣ X_τ`. -/
theorem toPartial_reindex (f : P' ⟶ P) (R : PartialPresentation τ P) :
    (R.reindex f).toPartial L = Assembly.quotientMap f ≫ R.toPartial L := by
  have hD : streamClassifier (R.reindex f).stream = (Subobject.pullback
      (Assembly.quotientMap f)).obj (streamClassifier R.stream) :=
    streamClassifier_comp f R.stream
  let g : (streamClassifier (R.reindex f).stream : RealizabilityObject p) ⟶
      (streamClassifier R.stream : _) :=
    (Subobject.isoOfEq _ _ hD).hom ≫ Subobject.pullbackπ _ _
  have hg : g ≫ (streamClassifier R.stream).arrow =
      (streamClassifier (R.reindex f).stream).arrow ≫ Assembly.quotientMap f := by
    simp only [g, Category.assoc, (Subobject.isPullback _ _).w]
    simp [Subobject.isoOfEq]
  have hcov : (R.reindex f).domCover ≫ g =
      Assembly.quotientMap (hitReindex f R.stream) ≫ R.domCover := by
    apply (cancel_mono (streamClassifier R.stream).arrow).mp
    rw [Category.assoc, hg, domCover_arrow_assoc, Category.assoc, domCover_arrow,
      ← quotientMap_comp, ← quotientMap_comp]
    exact congrArg _ (hitReindex_proj f R.stream).symm
  have hval : g ≫ R.domValue = (R.reindex f).domValue := by
    apply (cancel_epi (R.reindex f).domCover).mp
    rw [domCover_domValue, reassoc_of% hcov, domCover_domValue, hitValue, hitValue,
      ← quotientMap_comp]
    exact congrArg _ (Category.assoc _ _ _).symm
  apply L.hom_ext
  intro T x y
  rw [toPartial_test, ← Category.assoc, toPartial_test]
  constructor
  · rintro ⟨w, hw₁, hw₂⟩
    exact ⟨w ≫ g, by rw [Category.assoc, hg, ← Category.assoc, hw₁],
      by rw [Category.assoc, hval, hw₂]⟩
  · rintro ⟨w, hw₁, hw₂⟩
    have hfac : (streamClassifier (R.reindex f).stream).Factors x := by
      rw [hD]
      exact pullback_factors _ _ _ ((Subobject.factors_iff _ _).mpr ⟨w, hw₁⟩)
    have hw' : (streamClassifier (R.reindex f).stream).factorThru x hfac ≫ g = w := by
      apply (cancel_mono (streamClassifier R.stream).arrow).mp
      rw [Category.assoc, hg, Subobject.factorThru_arrow_assoc, hw₁]
    exact ⟨_, Subobject.factorThru_arrow _ _ _, by rw [← hval, ← Category.assoc, hw', hw₂]⟩

end Naturality

end PartialPresentation

end EffectiveDomainTheory.Relative
