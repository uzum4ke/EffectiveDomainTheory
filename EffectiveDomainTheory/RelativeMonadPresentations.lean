import EffectiveDomainTheory.RelativeFlattening

/-!
# What the presentation-level monad equations present (Part I, §5.5.1)

The last paragraph of §5.5.1 gives the monad equations of `LΣ` explicit presentation-level
witnesses, "while their equality remains equality of represented partial elements".
`RelativeFlattening` constructs the witnesses. This module proves what each presentation in them
presents, at every partial element.

* `streamName`, `streamName_test`: a partial element whose extent is the classifier `D_θ` of a
  stream, tested on partitioned contexts through tracked hits.
* `NestedPresentation.toNested_unitOuter` and `toNested_unitInner`: over a presentation of
  `z : P → LΣ X_τ`, the constantly true outer stage presents `η ∘ z` and the constantly true
  inner stage presents `LΣ η ∘ z`.
* `TriplePresentation.toTriple`: the triply nested partial element `P → LΣ LΣ LΣ X_τ` of a triple
  presentation. Independence of the outer hit is exactly descent along `H_α ↠ D_α` (`descends`,
  `independent_of_descends`). Every such element is presented (`toTriple_surjective`).
* `TriplePresentation.toNested_flattenOuter` and `toNested_flattenInner`: flattening the outer two
  stages presents `μ ∘ t`, flattening the inner two presents `LΣ μ ∘ t`.
* `exists_unit_presentation` and `exists_assoc_presentation`: at every partial element, and at
  every triply nested one, the two sides of each monad equation are presented by guarded
  flattenings. They are related by the explicit witnesses `unitOuterWitness`, `unitInnerWitness`
  and `assocWitness`.

Here `η`, `μ` and the functor `LΣ` are those of `PartialMapClassifier.liftingMonad` for the
Rosolini dominance and a choice `Lf` of lifts.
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

/-! ### Partial elements with the domain of a stream -/

section StreamName

variable {P Q : Assembly.{u, max u v} p} {Y : RealizabilityObject.{u, max u v} p}
variable (LY : PartialMapClassifier truthRepresentation (sigmaTruth.{u, v} p) Y)

/-- The partial element `P → LΣ Y` with extent the stream classifier `D_θ` and value `g`. -/
def streamName (θ : P ⟶ streams.{u, v} p)
    (g : (streamClassifier θ : RealizabilityObject p) ⟶ Y) :
    Assembly.quotientObject P ⟶ LY.obj :=
  LY.name (streamClassifier θ).arrow g (by
    rw [Subobject.mk_arrow]
    exact streamClassifier_semidecidable _)

/-- The test of `streamName` on a partitioned context: `x ; streamName θ g` is defined with value
`y` iff `x` lifts to tracked hits `s`, at which `g` is `y`. -/
theorem streamName_test [Assembly.IsPartitioned Q] (θ : P ⟶ streams.{u, v} p)
    (g : (streamClassifier θ : RealizabilityObject p) ⟶ Y) (x : Q ⟶ P)
    (y : Assembly.quotientObject Q ⟶ Y) :
    Assembly.quotientMap x ≫ streamName LY θ g = y ≫ LY.defined ↔
      ∃ s : Q ⟶ hitAssembly θ, s ≫ hitProj θ = x ∧
        Assembly.quotientMap s ≫ hitCover θ ≫ g = y := by
  rw [streamName, LY.value_iff (LY.name_pullback _ _ _)]
  constructor
  · rintro ⟨w, hw₁, hw₂⟩
    obtain ⟨u₀, hu₀⟩ := exists_lift_of_partitioned (hitCover θ) w
    obtain ⟨s, rfl⟩ := Assembly.embedding_full u₀
    refine ⟨s, ?_, by rw [← Category.assoc, hu₀, hw₂]⟩
    apply Assembly.embedding.map_injective
    change Assembly.quotientMap _ = Assembly.quotientMap _
    rw [quotientMap_comp, ← hitCover_arrow, ← Category.assoc, hu₀, hw₁]
  · rintro ⟨s, rfl, rfl⟩
    exact ⟨Assembly.quotientMap s ≫ hitCover θ,
      by rw [Category.assoc, hitCover_arrow, quotientMap_comp], Category.assoc _ _ _⟩

end StreamName

variable {τ : PER A} {P : Assembly.{u, max u v} p} [Assembly.IsPartitioned P]

/-! ### Nested partial elements -/

namespace NestedPresentation

section Classifier

variable (L : PartialMapClassifier truthRepresentation (sigmaTruth.{u, v} p)
  (Assembly.quotientObject (perAssembly.{u, v} (p := p) τ)))
variable (L' : PartialMapClassifier truthRepresentation (sigmaTruth.{u, v} p) L.obj)

theorem toNested_eq_streamName (N : NestedPresentation τ P) :
    N.toNested L L' = streamName L' N.outer (N.outerValue L) := rfl

/-- The test of a nested partial element on a partitioned context: `x ; N` is defined with value
`y` iff `x` lifts to tracked outer hits `s` at which the inner presentation presents `y`. -/
theorem toNested_test_partitioned (N : NestedPresentation τ P) {Q : Assembly.{u, max u v} p}
    [Assembly.IsPartitioned Q] (x : Q ⟶ P) (y : Assembly.quotientObject Q ⟶ L.obj) :
    Assembly.quotientMap x ≫ N.toNested L L' = y ≫ L'.defined ↔
      ∃ s : Q ⟶ hitAssembly N.outer, s ≫ hitProj N.outer = x ∧
        Assembly.quotientMap s ≫ N.inner.toPartial L = y := by
  rw [toNested_eq_streamName, streamName_test]
  simp only [hitCover_outerValue]

/-- At an outer hit the nested element is defined, with value the inner partial element. -/
theorem hitProj_toNested (N : NestedPresentation τ P) :
    Assembly.quotientMap (hitProj N.outer) ≫ N.toNested L L' =
      N.inner.toPartial L ≫ L'.defined := by
  have hw : (streamClassifier N.outer).arrow ≫ N.toNested L L' =
      N.outerValue L ≫ L'.defined :=
    (L'.name_pullback _ _ _).w.symm
  rw [← hitCover_arrow, Category.assoc, hw, hitCover_outerValue_assoc]

/-- The extent of a nested partial element is the classifier of its outer stream. -/
theorem pullback_toNested (N : NestedPresentation τ P) :
    (Subobject.pullback (N.toNested L L')).obj (Subobject.mk L'.defined) =
      streamClassifier N.outer :=
  (Subobject.pullback_obj_mk (L'.name_pullback _ _ _)).trans (Subobject.mk_arrow _)

end Classifier

section Units

variable (Lf : ∀ Y : RealizabilityObject.{u, max u v} p,
  PartialMapClassifier truthRepresentation (sigmaTruth.{u, v} p) Y)

/-- **§5.5.1, left unit, semantically**: over a presentation `R` of `z : P → LΣ X_τ`, the
constantly true outer stage `unitOuter R` presents `η ∘ z : P → LΣ LΣ X_τ`. -/
theorem toNested_unitOuter (R : PartialPresentation τ P) :
    (unitOuter R).toNested (Lf _) (Lf _) =
      R.toPartial (Lf _) ≫ (PartialMapClassifier.liftingMonad rosoliniDominance Lf).η.app
        (Lf (Assembly.quotientObject (perAssembly.{u, v} (p := p) τ))).obj := by
  apply hom_ext_partitioned
  intro Q _ x y
  obtain ⟨x', rfl⟩ := Assembly.embedding_full x
  change _ ↔ _ ≫ R.toPartial (Lf _) ≫ (Lf (Lf _).obj).defined = _
  rw [toNested_test_partitioned, ← Category.assoc, cancel_mono]
  constructor
  · rintro ⟨s, rfl, rfl⟩
    change _ = Assembly.quotientMap s ≫ (R.reindex (hitProj _)).toPartial _
    rw [PartialPresentation.toPartial_reindex, ← Category.assoc, ← quotientMap_comp]
  · rintro rfl
    have hx : (x' ≫ trueHit P) ≫ hitProj (unitOuter R).outer = x' := Assembly.Hom.ext fun _ => rfl
    refine ⟨x' ≫ trueHit P, hx, ?_⟩
    change Assembly.quotientMap _ ≫ (R.reindex (hitProj _)).toPartial _ = _
    rw [PartialPresentation.toPartial_reindex, ← Category.assoc, ← quotientMap_comp, hx]

/-- **§5.5.1, right unit, semantically**: under a presentation `R` of `z : P → LΣ X_τ`, the
constantly true inner stage `unitInner R` presents `LΣ η ∘ z : P → LΣ LΣ X_τ`. -/
theorem toNested_unitInner (R : PartialPresentation τ P) :
    (unitInner R).toNested (Lf _) (Lf _) =
      R.toPartial (Lf _) ≫ (PartialMapClassifier.liftingMonad rosoliniDominance Lf).map
        ((PartialMapClassifier.liftingMonad rosoliniDominance Lf).η.app
          (Assembly.quotientObject (perAssembly.{u, v} (p := p) τ))) := by
  apply hom_ext_partitioned
  intro Q _ x y
  obtain ⟨x', rfl⟩ := Assembly.embedding_full x
  change _ ↔ _ ≫ R.toPartial (Lf _) ≫ PartialMapClassifier.bind rosoliniDominance Lf
    ((Lf _).defined ≫ (Lf (Lf _).obj).defined) = _
  rw [toNested_test_partitioned, ← Category.assoc, PartialMapClassifier.bind_value]
  constructor
  · rintro ⟨s, rfl, rfl⟩
    refine ⟨Assembly.quotientMap ((s ≫ R.value) ≫ perQuotient τ), ?_, ?_⟩
    · exact (PartialPresentation.test_iff _ R _ (s ≫ R.value)).mpr
        ⟨fun q => ⟨(s q).val.2.down, (s q).property⟩, fun h q hq => R.extensional _ _ hq⟩
    · change _ = (Assembly.quotientMap s ≫
        (PartialPresentation.total R.value).toPartial _) ≫ _
      have hq : Assembly.quotientMap ((s ≫ R.value) ≫ perQuotient τ) =
          Assembly.quotientMap s ≫ Assembly.quotientMap (R.value ≫ perQuotient τ) := by
        rw [← quotientMap_comp, Category.assoc]
      rw [PartialPresentation.toPartial_total, hq]
      simp only [Category.assoc]
  · rintro ⟨x₀, h₁, h₂⟩
    obtain ⟨w, rfl⟩ := ExtPartialMap.exists_perLift x₀
    obtain ⟨hθ, hval⟩ := (PartialPresentation.test_iff _ R x' w).mp h₁
    obtain ⟨s, hs⟩ : ∃ s : Q ⟶ hitAssembly R.stream, s ≫ hitProj R.stream = x' :=
      ⟨trueHit Q ≫ hitSearch (trueStreams Q) (x' ≫ R.stream) (fun q _ => hθ q) ≫
        PartialPresentation.hitReindex x' R.stream, Assembly.Hom.ext fun _ => rfl⟩
    refine ⟨s, hs, ?_⟩
    rw [← Category.assoc] at h₂
    rw [← (cancel_mono _).mp h₂]
    change Assembly.quotientMap s ≫ (PartialPresentation.total R.value).toPartial _ = _
    have hsv : s ≫ R.value ≫ perQuotient τ = w ≫ perQuotient τ :=
      Assembly.Hom.ext fun q => (perQuotient_eq_iff τ _ _).mpr
        (hval (s q) q (congrArg (fun k => Assembly.Hom.toFun k q) hs))
    rw [PartialPresentation.toPartial_total, ← Category.assoc, ← quotientMap_comp, hsv]

end Units

end NestedPresentation

/-! ### Triply nested partial elements -/

namespace TriplePresentation

section Classifier

variable (L : PartialMapClassifier truthRepresentation (sigmaTruth.{u, v} p)
  (Assembly.quotientObject (perAssembly.{u, v} (p := p) τ)))
variable (L' : PartialMapClassifier truthRepresentation (sigmaTruth.{u, v} p) L.obj)
variable (T : TriplePresentation τ P)

/-- Independence of the outer hit transfers the test of the nested element between outer hits
over the same parameters. A tracked hit of the second outer stage is found by search. -/
theorem toNested_transfer {Q : Assembly.{u, max u v} p} [Assembly.IsPartitioned Q]
    (a b : Q ⟶ hitAssembly T.outer) (hab : ∀ q, (a q).val.1 = (b q).val.1)
    (y : Assembly.quotientObject Q ⟶ L.obj)
    (h : Assembly.quotientMap a ≫ T.inner.toNested L L' = y ≫ L'.defined) :
    Assembly.quotientMap b ≫ T.inner.toNested L L' = y ≫ L'.defined := by
  rw [NestedPresentation.toNested_test_partitioned] at h ⊢
  obtain ⟨s, hs, rfl⟩ := h
  have hsa (q : Q) : (s q).val.1 = a q := congrArg (fun k => Assembly.Hom.toFun k q) hs
  have hb (q : Q) : b q ∈ Hit T.inner.outer :=
    (T.independent (a q) (b q) (hab q)).1.mp
      ⟨(s q).val.2.down, by rw [← hsa q]; exact (s q).property⟩
  obtain ⟨s', hs'⟩ : ∃ s' : Q ⟶ hitAssembly T.inner.outer, s' ≫ hitProj T.inner.outer = b :=
    ⟨trueHit Q ≫ hitSearch (trueStreams Q) (b ≫ T.inner.outer) (fun q _ => hb q) ≫
      PartialPresentation.hitReindex b T.inner.outer, Assembly.Hom.ext fun _ => rfl⟩
  have hsb (q : Q) : (s' q).val.1 = b q := congrArg (fun k => Assembly.Hom.toFun k q) hs'
  refine ⟨s', hs', ?_⟩
  rw [← PartialPresentation.toPartial_reindex, ← PartialPresentation.toPartial_reindex,
    PartialPresentation.toPartial_eq_iff]
  have key (q : Q) := (T.independent (a q) (b q) (hab q)).2 (s q) (s' q) (hsa q) (hsb q)
  refine ⟨Set.ext fun q => (key q).1.symm, ?_⟩
  rintro ⟨⟨q, n⟩, hn⟩ ⟨⟨q', m⟩, hm⟩ rfl
  exact τ.symm ((key q).2 ⟨(s q, m), hm⟩ ⟨(s' q, n), hn⟩ rfl rfl)

/-- Independence of the outer hit is descent: the nested element `H_α → LΣ LΣ X_τ` is constant on
`H_α ×_P H_α`. -/
theorem descends :
    Assembly.quotientMap (Assembly.fiberFst (hitProj T.outer) (hitProj T.outer)) ≫
        T.inner.toNested L L' =
      Assembly.quotientMap (Assembly.fiberSnd (hitProj T.outer) (hitProj T.outer)) ≫
        T.inner.toNested L L' := by
  apply hom_ext_partitioned
  intro Q _ x y
  obtain ⟨x', rfl⟩ := Assembly.embedding_full x
  rw [← Category.assoc, ← Category.assoc, ← quotientMap_comp, ← quotientMap_comp]
  exact ⟨T.toNested_transfer L L' _ _ (fun q => (x' q).property) y,
    T.toNested_transfer L L' _ _ (fun q => (x' q).property.symm) y⟩

/-- Conversely, descent of the nested element gives independence of the outer hit. -/
theorem independent_of_descends (outer : P ⟶ streams.{u, v} p)
    (inner : NestedPresentation τ (hitAssembly outer))
    (h : Assembly.quotientMap (Assembly.fiberFst (hitProj outer) (hitProj outer)) ≫
        inner.toNested L L' =
      Assembly.quotientMap (Assembly.fiberSnd (hitProj outer) (hitProj outer)) ≫
        inner.toNested L L') :
    ∀ h h' : hitAssembly outer, h.val.1 = h'.val.1 →
      (h ∈ Hit inner.outer ↔ h' ∈ Hit inner.outer) ∧
        ∀ k k' : hitAssembly inner.outer, k.val.1 = h → k'.val.1 = h' →
          (k ∈ Hit inner.inner.stream ↔ k' ∈ Hit inner.inner.stream) ∧
            ∀ l l' : hitAssembly inner.inner.stream, l.val.1 = k → l'.val.1 = k' →
              τ.rel (inner.inner.value l).down.val (inner.inner.value l').down.val := by
  -- the outer supports: pull back the extent of the nested element along both projections
  have hHit : Hit (Assembly.fiberFst (hitProj outer) (hitProj outer) ≫ inner.outer) =
      Hit (Assembly.fiberSnd (hitProj outer) (hitProj outer) ≫ inner.outer) := by
    rw [← streamClassifier_eq_iff, streamClassifier_comp, streamClassifier_comp,
      ← inner.pullback_toNested L L', ← Subobject.pullback_comp, ← Subobject.pullback_comp, h]
  -- the inner partial elements, on pairs of second-stage hits over the same parameter
  let g₁ := Assembly.fiberFst (hitProj inner.outer ≫ hitProj outer)
    (hitProj inner.outer ≫ hitProj outer)
  let g₂ := Assembly.fiberSnd (hitProj inner.outer ≫ hitProj outer)
    (hitProj inner.outer ≫ hitProj outer)
  have hq : Assembly.quotientMap (g₁ ≫ hitProj inner.outer) ≫
        Assembly.quotientMap (hitProj outer) =
      Assembly.quotientMap (g₂ ≫ hitProj inner.outer) ≫ Assembly.quotientMap (hitProj outer) := by
    rw [← quotientMap_comp, ← quotientMap_comp, Category.assoc, Category.assoc]
    exact congrArg _ (Assembly.Hom.ext fun z => z.property)
  have sq := isPullback_quotientMap_fiber (hitProj outer) (hitProj outer)
  obtain ⟨ℓ, hℓ₁, hℓ₂⟩ : ∃ ℓ, ℓ ≫ Assembly.quotientMap
      (Assembly.fiberFst (hitProj outer) (hitProj outer)) =
        Assembly.quotientMap (g₁ ≫ hitProj inner.outer) ∧
      ℓ ≫ Assembly.quotientMap (Assembly.fiberSnd (hitProj outer) (hitProj outer)) =
        Assembly.quotientMap (g₂ ≫ hitProj inner.outer) :=
    ⟨sq.lift _ _ hq, sq.lift_fst _ _ _, sq.lift_snd _ _ _⟩
  have hval : (inner.inner.reindex g₁).toPartial L = (inner.inner.reindex g₂).toPartial L := by
    rw [PartialPresentation.toPartial_reindex, PartialPresentation.toPartial_reindex]
    apply (cancel_mono L'.defined).mp
    rw [Category.assoc, Category.assoc, ← inner.hitProj_toNested L L', ← Category.assoc,
      ← Category.assoc, ← quotientMap_comp, ← quotientMap_comp, ← hℓ₁, ← hℓ₂, Category.assoc,
      Category.assoc, h]
  have : Assembly.IsPartitioned (hitAssembly inner.outer) :=
    instIsPartitionedHitAssembly inner.outer
  rw [PartialPresentation.toPartial_eq_iff] at hval
  obtain ⟨hHit₂, hval⟩ := hval
  intro h₁ h₂ e
  refine ⟨Set.ext_iff.mp hHit ⟨(h₁, h₂), e⟩, ?_⟩
  rintro k k' hk hk'
  have e' : (hitProj inner.outer ≫ hitProj outer) k =
      (hitProj inner.outer ≫ hitProj outer) k' := by
    change k.val.1.val.1 = k'.val.1.val.1
    rw [hk, hk']
    exact e
  let z : Assembly.fiber (hitProj inner.outer ≫ hitProj outer)
      (hitProj inner.outer ≫ hitProj outer) := ⟨(k, k'), e'⟩
  refine ⟨Set.ext_iff.mp hHit₂ z, ?_⟩
  rintro ⟨⟨l, n⟩, hn⟩ ⟨⟨l', m⟩, hm⟩ rfl rfl
  exact hval ⟨(z, n), hn⟩ ⟨(z, m), hm⟩ rfl

theorem exists_outerValue :
    ∃ g : (streamClassifier T.outer : RealizabilityObject p) ⟶ L'.obj,
      hitCover T.outer ≫ g = T.inner.toNested L L' := by
  refine exists_desc_of_regularEpi _ _ fun a b h => ?_
  obtain ⟨k, rfl, rfl⟩ := kernel_lift T.outer a b h
  rw [Category.assoc, Category.assoc, T.descends L L']

/-- The outer value `D_α → LΣ LΣ X_τ`, descended from the hit names. -/
def outerValue : (streamClassifier T.outer : RealizabilityObject p) ⟶ L'.obj :=
  (T.exists_outerValue L L').choose

@[reassoc]
theorem hitCover_outerValue :
    hitCover T.outer ≫ T.outerValue L L' = T.inner.toNested L L' :=
  (T.exists_outerValue L L').choose_spec

variable (L'' : PartialMapClassifier truthRepresentation (sigmaTruth.{u, v} p) L'.obj)

/-- **§5.5.1**: the triply nested partial element `P → LΣ LΣ LΣ X_τ` presented. Its extent is
the classifier `D_α` of the outer stream, and its value at an outer hit is the nested element
presented there. -/
def toTriple : Assembly.quotientObject P ⟶ L''.obj :=
  streamName L'' T.outer (T.outerValue L L')

theorem toTriple_test {W : RealizabilityObject.{u, max u v} p}
    (x : W ⟶ Assembly.quotientObject P) (y : W ⟶ L'.obj) :
    x ≫ T.toTriple L L' L'' = y ≫ L''.defined ↔
      ∃ w : W ⟶ (streamClassifier T.outer : _),
        w ≫ (streamClassifier T.outer).arrow = x ∧ w ≫ T.outerValue L L' = y := by
  rw [toTriple, streamName]
  exact L''.value_iff (L''.name_pullback _ _ _) x y

/-- The test of a triply nested element on a partitioned context: `x ; T` is defined with value
`y` iff `x` lifts to tracked outer hits `s` at which the nested presentation presents `y`. -/
theorem toTriple_test_partitioned {Q : Assembly.{u, max u v} p} [Assembly.IsPartitioned Q]
    (x : Q ⟶ P) (y : Assembly.quotientObject Q ⟶ L'.obj) :
    Assembly.quotientMap x ≫ T.toTriple L L' L'' = y ≫ L''.defined ↔
      ∃ s : Q ⟶ hitAssembly T.outer, s ≫ hitProj T.outer = x ∧
        Assembly.quotientMap s ≫ T.inner.toNested L L' = y := by
  rw [toTriple, streamName_test]
  simp only [hitCover_outerValue]

/-- **§5.5.1**: every triply nested partial element over a partitioned parameter is presented.
The proof classifies the extent by a stream and then the nested value over its hits. -/
theorem toTriple_surjective :
    Function.Surjective fun T : TriplePresentation τ P => T.toTriple L L' L'' := by
  intro z
  let m := pullback.snd L''.defined z
  let vm := pullback.fst L''.defined z
  have sq : IsPullback vm m L''.defined z := IsPullback.of_hasPullback L''.defined z
  have hD : Semidecidable p (Subobject.mk m) := L''.admissible_pullback_span sq
  obtain ⟨θ, hθ⟩ := exists_stream_of_semidecidable _ hD
  have hfac : (Subobject.mk m).Factors (Assembly.quotientMap (hitProj θ)) := by
    rw [← hθ, ← hitProj_image]
    exact (Subobject.factors_iff _ _).mpr ⟨_, imageSubobject_arrow_comp _⟩
  obtain ⟨e₀, he₀⟩ := (Subobject.mk_factors_iff m _).mp hfac
  replace he₀ : e₀ ≫ m = Assembly.quotientMap (hitProj θ) := he₀
  obtain ⟨N, hN⟩ := NestedPresentation.toNested_surjective L L' (e₀ ≫ vm)
  have hdesc : Assembly.quotientMap (Assembly.fiberFst (hitProj θ) (hitProj θ)) ≫
      N.toNested L L' =
      Assembly.quotientMap (Assembly.fiberSnd (hitProj θ) (hitProj θ)) ≫ N.toNested L L' := by
    have h₁ : Assembly.quotientMap (Assembly.fiberFst (hitProj θ) (hitProj θ)) ≫ e₀ =
        Assembly.quotientMap (Assembly.fiberSnd (hitProj θ) (hitProj θ)) ≫ e₀ := by
      apply (cancel_mono m).mp
      rw [Category.assoc, Category.assoc, he₀, ← quotientMap_comp, ← quotientMap_comp,
        PartialPresentation.fiber_hitProj]
    rw [hN, reassoc_of% h₁]
  let Tr : TriplePresentation τ P := ⟨θ, N, independent_of_descends L L' θ N hdesc⟩
  refine ⟨Tr, ?_⟩
  let J := Subobject.isoOfEq _ _ hθ ≪≫ Subobject.underlyingIso m
  have hJm : J.hom ≫ m = (streamClassifier θ).arrow := by
    simp [J, Subobject.isoOfEq]
  have hde : hitCover θ ≫ J.hom = e₀ := by
    apply (cancel_mono m).mp
    rw [Category.assoc, hJm, he₀]
    exact hitCover_arrow θ
  have hJv : J.hom ≫ vm = Tr.outerValue L L' := by
    apply (cancel_epi (hitCover θ)).mp
    rw [reassoc_of% hde]
    exact hN.symm.trans (Tr.hitCover_outerValue L L').symm
  apply L''.hom_ext
  intro W x y
  rw [toTriple_test, L''.value_iff sq]
  constructor
  · rintro ⟨w, hw₁, hw₂⟩
    exact ⟨w ≫ J.hom, by rw [Category.assoc, hJm, hw₁], by rw [Category.assoc, hJv, hw₂]⟩
  · rintro ⟨w, hw₁, hw₂⟩
    refine ⟨w ≫ J.inv, ?_, ?_⟩
    · rw [Category.assoc, ← hJm, J.inv_hom_id_assoc, hw₁]
    · rw [Category.assoc, ← hJv, J.inv_hom_id_assoc, hw₂]

end Classifier

section Monad

variable (T : TriplePresentation τ P)
variable (Lf : ∀ Y : RealizabilityObject.{u, max u v} p,
  PartialMapClassifier truthRepresentation (sigmaTruth.{u, v} p) Y)

/-- **§5.5.1, associativity, semantically**: flattening the outer two stages of a presentation
of `t : P → LΣ LΣ LΣ X_τ` presents `μ ∘ t`, with `μ` the multiplication at `LΣ X_τ`. -/
theorem toNested_flattenOuter :
    T.flattenOuter.toNested (Lf _) (Lf _) =
      T.toTriple (Lf _) (Lf _) (Lf _) ≫
        (PartialMapClassifier.liftingMonad rosoliniDominance Lf).μ.app
          (Lf (Assembly.quotientObject (perAssembly.{u, v} (p := p) τ))).obj := by
  apply hom_ext_partitioned
  intro Q _ x y
  obtain ⟨x', rfl⟩ := Assembly.embedding_full x
  change _ ↔ _ ≫ T.toTriple (Lf _) (Lf _) (Lf _) ≫
    PartialMapClassifier.bind rosoliniDominance Lf (𝟙 (Lf (Lf _).obj).obj) = _
  rw [NestedPresentation.toNested_test_partitioned, ← Category.assoc,
    PartialMapClassifier.bind_value]
  constructor
  · rintro ⟨s, rfl, rfl⟩
    refine ⟨_, ?_, Category.comp_id _⟩
    rw [T.toTriple_test_partitioned]
    refine ⟨s ≫ guardedHits T.outer T.inner.outer ≫ hitProj T.inner.outer,
      Assembly.Hom.ext fun _ => rfl, ?_⟩
    rw [T.inner.toNested_test_partitioned]
    refine ⟨s ≫ guardedHits T.outer T.inner.outer, Category.assoc _ _ _, ?_⟩
    change _ = Assembly.quotientMap s ≫
      (T.inner.inner.reindex (guardedHits T.outer T.inner.outer)).toPartial _
    rw [PartialPresentation.toPartial_reindex, quotientMap_comp, Category.assoc]
  · rintro ⟨x₁, h₁, h₂⟩
    rw [Category.comp_id] at h₂
    subst h₂
    obtain ⟨s₁, rfl, h₂⟩ := (T.toTriple_test_partitioned _ _ _ _ _).mp h₁
    obtain ⟨s₂, rfl, rfl⟩ := (T.inner.toNested_test_partitioned _ _ s₁ y).mp h₂
    refine ⟨s₂ ≫ guardedHitsInv T.outer T.inner.outer, Assembly.Hom.ext fun _ => rfl, ?_⟩
    change Assembly.quotientMap _ ≫
      (T.inner.inner.reindex (guardedHits T.outer T.inner.outer)).toPartial _ = _
    rw [PartialPresentation.toPartial_reindex, ← Category.assoc, ← quotientMap_comp,
      Category.assoc, guardedHitsInv_guardedHits, Category.comp_id]

/-- **§5.5.1, associativity, semantically**: flattening the inner two stages of a presentation
of `t : P → LΣ LΣ LΣ X_τ` presents `LΣ μ ∘ t`. -/
theorem toNested_flattenInner :
    T.flattenInner.toNested (Lf _) (Lf _) =
      T.toTriple (Lf _) (Lf _) (Lf _) ≫
        (PartialMapClassifier.liftingMonad rosoliniDominance Lf).map
          ((PartialMapClassifier.liftingMonad rosoliniDominance Lf).μ.app
            (Assembly.quotientObject (perAssembly.{u, v} (p := p) τ))) := by
  apply hom_ext_partitioned
  intro Q _ x y
  obtain ⟨x', rfl⟩ := Assembly.embedding_full x
  change _ ↔ _ ≫ T.toTriple (Lf _) (Lf _) (Lf _) ≫ PartialMapClassifier.bind rosoliniDominance Lf
    (PartialMapClassifier.bind rosoliniDominance Lf (𝟙 (Lf _).obj) ≫
      (Lf (Lf _).obj).defined) = _
  rw [NestedPresentation.toNested_test_partitioned, ← Category.assoc,
    PartialMapClassifier.bind_value]
  have hflat (s₁ : Q ⟶ hitAssembly T.outer) :
      Assembly.quotientMap s₁ ≫ T.flattenInner.inner.toPartial (Lf _) =
        Assembly.quotientMap s₁ ≫ T.inner.toNested (Lf _) (Lf _) ≫
          PartialMapClassifier.bind rosoliniDominance Lf (𝟙 (Lf _).obj) := by
    change Assembly.quotientMap s₁ ≫ T.inner.flatten.toPartial (Lf _) = _
    rw [NestedPresentation.toPartial_flatten]
  constructor
  · rintro ⟨s₁, rfl, rfl⟩
    refine ⟨Assembly.quotientMap s₁ ≫ T.inner.toNested (Lf _) (Lf _),
      (T.toTriple_test_partitioned _ _ _ _ _).mpr ⟨s₁, rfl, rfl⟩, ?_⟩
    rw [hflat]
    simp only [Category.assoc]
  · rintro ⟨x₁, h₁, h₂⟩
    obtain ⟨s₁, rfl, rfl⟩ := (T.toTriple_test_partitioned _ _ _ _ _).mp h₁
    refine ⟨s₁, rfl, ?_⟩
    rw [hflat, ← Category.assoc]
    exact (cancel_mono _).mp (by simpa only [Category.assoc] using h₂)

end Monad

end TriplePresentation

/-! ### The monad equations at every partial element -/

section Equations

variable (Lf : ∀ Y : RealizabilityObject.{u, max u v} p,
  PartialMapClassifier truthRepresentation (sigmaTruth.{u, v} p) Y)

/-- **§5.5.1, the unit equations**: every partial element `z : P → LΣ X_τ` has a presentation
`R` whose constantly true outer and inner stages present `η ∘ z` and `LΣ η ∘ z`. Their guarded
flattenings present `μ ∘ η ∘ z` and `μ ∘ LΣ η ∘ z`. Each is related to `R` itself by an explicit
presentation-level witness (`NestedPresentation.unitOuterWitness R` and
`NestedPresentation.unitInnerWitness R`), so both equal `z`. -/
theorem exists_unit_presentation
    (z : Assembly.quotientObject P ⟶
      (Lf (Assembly.quotientObject (perAssembly.{u, v} (p := p) τ))).obj) :
    ∃ R : PartialPresentation τ P, R.toPartial (Lf _) = z ∧
      (NestedPresentation.unitOuter R).toNested (Lf _) (Lf _) =
        z ≫ (PartialMapClassifier.liftingMonad rosoliniDominance Lf).η.app (Lf _).obj ∧
      (NestedPresentation.unitInner R).toNested (Lf _) (Lf _) =
        z ≫ (PartialMapClassifier.liftingMonad rosoliniDominance Lf).map
          ((PartialMapClassifier.liftingMonad rosoliniDominance Lf).η.app _) ∧
      (NestedPresentation.unitOuter R).flatten.toPartial (Lf _) = z ∧
      (NestedPresentation.unitInner R).flatten.toPartial (Lf _) = z := by
  obtain ⟨R, rfl⟩ := PartialPresentation.toPartial_surjective (Lf _) z
  exact ⟨R, rfl, NestedPresentation.toNested_unitOuter Lf R,
    NestedPresentation.toNested_unitInner Lf R,
    NestedPresentation.toPartial_flatten_unitOuter _ R,
    NestedPresentation.toPartial_flatten_unitInner _ R⟩

/-- **§5.5.1, the associativity equation**: every triply nested partial element
`t : P → LΣ LΣ LΣ X_τ` has a presentation `T` whose two guarded flattenings present `μ ∘ t` and
`LΣ μ ∘ t`. Flattening once more presents `μ ∘ μ ∘ t` and `μ ∘ LΣ μ ∘ t`, which are related by
the explicit presentation-level witness `TriplePresentation.assocWitness T`, so they are equal. -/
theorem exists_assoc_presentation
    (t : Assembly.quotientObject P ⟶
      (Lf (Lf (Lf (Assembly.quotientObject (perAssembly.{u, v} (p := p) τ))).obj).obj).obj) :
    ∃ T : TriplePresentation τ P, T.toTriple (Lf _) (Lf _) (Lf _) = t ∧
      T.flattenOuter.toNested (Lf _) (Lf _) =
        t ≫ (PartialMapClassifier.liftingMonad rosoliniDominance Lf).μ.app (Lf _).obj ∧
      T.flattenInner.toNested (Lf _) (Lf _) =
        t ≫ (PartialMapClassifier.liftingMonad rosoliniDominance Lf).map
          ((PartialMapClassifier.liftingMonad rosoliniDominance Lf).μ.app _) ∧
      T.flattenOuter.flatten.toPartial (Lf _) = T.flattenInner.flatten.toPartial (Lf _) := by
  obtain ⟨T, rfl⟩ := TriplePresentation.toTriple_surjective (Lf _) (Lf _) (Lf _) t
  exact ⟨T, rfl, T.toNested_flattenOuter Lf, T.toNested_flattenInner Lf,
    T.toPartial_assoc _⟩

end Equations

end EffectiveDomainTheory.Relative
