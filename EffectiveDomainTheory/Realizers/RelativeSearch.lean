import EffectiveDomainTheory.Realizers.RelativeExtraction
import EffectiveDomainTheory.Semidecidability.Overtness

/-!
# Search as a witnessed existential operation (Lemma 26.3)

Overtness of an object `X` is decided by the single universal family: the evaluation
`X × Σ^X → Σ`. In `RT(B, A)`, this universal family is presented on projective covers by a
stream, and overtness becomes the existence of a search stream with witness maps in both
directions.

* `universalExists`, `overt_iff_universal`: `X` is overt iff `∃_X ev ↪ Σ^X` is Σ-classified.
* `imageSubobject_le_iff_exists_lift`: on a projective source, inclusion of regular images is
  the existence of a lift. This is the projective extraction of the witness maps.
* `search_on_general_carrier`: **Lemma 26.3**. Choose a projective cover `V ↠ Σ^X`, a carrier
  cover `P_X ↠ X`, and a stream `α` presenting the pulled-back evaluation. Put
  `W = {(p, v, n) : α(p, v, n) = 1}`. Then `X` is overt iff there is a stream `S` on `V` with
  tracked maps `W → H_S` and `H_S → W` over `V`.
* `exists_presentsEvaluation`: such a stream `α` exists for every choice of covers.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v w w'

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality InternalLogic

section Generic

variable {C : Type w} [Category.{w'} C] [Regular C]

/-- On a projective source, inclusion of regular images is the existence of a lift. -/
theorem imageSubobject_le_iff_exists_lift {W H V : C} (hW : RegularProjective W) (a : W ⟶ V)
    (b : H ⟶ V) : imageSubobject a ≤ imageSubobject b ↔ ∃ l : W ⟶ H, l ≫ b = a := by
  constructor
  · intro h
    obtain ⟨l, hl⟩ := hW (factorThruImageSubobject b)
      (factorThruImageSubobject a ≫ Subobject.ofLE _ _ h)
    refine ⟨l, ?_⟩
    rw [← imageSubobject_arrow_comp b, reassoc_of% hl]
    simp
  · rintro ⟨l, rfl⟩
    exact imageSubobject_comp_le l b

omit [Regular C] in
theorem exists_imageSubobject [HasImages C] [HasPullbacks C] {X Y Z : C} (f : X ⟶ Y)
    (g : Y ⟶ Z) :
    (Subobject.«exists» g).obj (imageSubobject f) = imageSubobject (f ≫ g) := by
  have h {W : C} (k : X ⟶ W) : imageSubobject k = (Subobject.«exists» k).obj ⊤ := by
    rw [Subobject.top_eq_id, Subobject.exists_mk_eq_imageSubobject, Category.id_comp]
  rw [h, h, Subobject.exists_comp]

variable [CartesianMonoidalCategory C]

omit [Regular C] in
/-- Covering the left factor is stable under substitution. -/
theorem whiskerRight_pullback {X Y : C} (f : X ⟶ Y) (T : C) :
    IsPullback (f ▷ T) (fst X T) (fst Y T) f := by
  apply IsPullback.mk' (whiskerRight_fst _ _)
  · intro W a b h₁ h₂
    apply CartesianMonoidalCategory.hom_ext a b h₂
    simpa only [Category.assoc, whiskerRight_snd] using congrArg (· ≫ snd Y T) h₁
  · intro W a b h
    refine ⟨lift b (a ≫ snd Y T), ?_, lift_fst _ _⟩
    apply CartesianMonoidalCategory.hom_ext <;> simp [h]

instance isRegularEpi_whiskerRight {X Y : C} (f : X ⟶ Y) [IsRegularEpi f] (T : C) :
    IsRegularEpi (f ▷ T) :=
  Regular.regularEpiIsStableUnderBaseChange.of_isPullback (whiskerRight_pullback f T).flip
    (show IsRegularEpi f from inferInstance)

variable [MonoidalClosed C] {Ω : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}

variable (ρ σ) in
/-- The universal existential `∃_X ev ↪ Σ^X` of the evaluation family. -/
def universalExists (X : C) : Subobject ((ihom X).obj (σ : C)) :=
  (Subobject.«exists» (snd X ((ihom X).obj (σ : C)))).obj
    (ρ.homEquiv ((ihom.ev X).app (σ : C) ≫ σ.arrow))

/-- Every family `g : T → Σ^X` is a substitution instance of the universal family. -/
theorem pullback_universalExists {X T : C} (g : T ⟶ (ihom X).obj (σ : C)) :
    (Subobject.pullback g).obj (universalExists ρ σ X) =
      (Subobject.«exists» (snd X T)).obj
        (ρ.homEquiv (MonoidalClosed.uncurry g ≫ σ.arrow)) := by
  rw [universalExists, EffectiveTopos.subobject_exists_beckChevalley (projection_pullback X g)]
  congr 1
  rw [← classified_comp, MonoidalClosed.uncurry_eq, Category.assoc]

/-- `X` is overt iff the universal existential `∃_X ev` is Σ-classified. -/
theorem overt_iff_universal (X : C) :
    Overt ρ σ X ↔ Admissible ρ σ (universalExists ρ σ X) := by
  constructor
  · intro h
    exact h _ _ ⟨(ihom.ev X).app (σ : C), rfl⟩
  · rintro h T _ ⟨χ, rfl⟩
    have := pullback_universalExists (ρ := ρ) (σ := σ) (MonoidalClosed.curry χ)
    rw [MonoidalClosed.uncurry_curry] at this
    rw [← this]
    exact admissible_pullback ρ σ _ h

end Generic

namespace Relative

open EffectiveTopos EffectiveTopos.Computability EffectiveTopos.Realizability
open EffectiveTopos.RealizabilityObject

variable {A : Type u} {p : RelativePCA A}

/-- On a partitioned assembly, every Σ-classified subobject is the classifier of a stream family
on the assembly itself: lift the local stream through the projective cover. -/
theorem exists_stream_of_semidecidable {V : Assembly.{u, max u v} p} [Assembly.IsPartitioned V]
    (P : Subobject (Assembly.quotientObject V)) (h : Semidecidable p P) :
    ∃ θ : V ⟶ streams.{u, v} p, streamClassifier θ = P := by
  obtain ⟨T, q, hq, s, hs⟩ := (semidecidable_iff_locally_stream P).mp h
  obtain ⟨l, hl⟩ := regularProjective_quotientObject V q (𝟙 _)
  obtain ⟨θ, hθ⟩ := Assembly.embedding_full (l ≫ s)
  refine ⟨θ, ?_⟩
  change classifiedSubobject (Assembly.quotientMap θ ≫ streamObservation p) = P
  rw [show Assembly.quotientMap θ = l ≫ s from hθ, Category.assoc, classifiedSubobject_comp]
  change (Subobject.pullback l).obj (classifiedSubobject (s ≫ streamObservation p)) = P
  rw [hs, ← Subobject.pullback_comp, hl, Subobject.pullback_id]

/-- Inclusion of hit supports of assembly maps into a common base, as a tracked map. -/
theorem image_le_iff_exists_map {W H V : Assembly.{u, max u v} p} [Assembly.IsPartitioned W]
    (a : W ⟶ V) (b : H ⟶ V) :
    imageSubobject (Assembly.quotientMap a) ≤ imageSubobject (Assembly.quotientMap b) ↔
      ∃ f : W ⟶ H, f ≫ b = a := by
  rw [imageSubobject_le_iff_exists_lift (regularProjective_quotientObject W)]
  constructor
  · rintro ⟨l, hl⟩
    obtain ⟨f, rfl⟩ := Assembly.embedding_full l
    exact ⟨f, Assembly.embedding.map_injective (by rw [Functor.map_comp]; exact hl)⟩
  · rintro ⟨f, rfl⟩
    exact ⟨Assembly.quotientMap f, (Assembly.embedding.map_comp f b).symm⟩

section Search

variable {X : RealizabilityObject.{u, max u v} p} {V PX : Assembly.{u, max u v} p}
  (v : Assembly.quotientObject V ⟶ (ihom X).obj (sigmaObject.{u, v} p))
  (qX : Assembly.quotientObject PX ⟶ X)

/-- The evaluation pulled back to the carrier cover and the parameter cover. -/
def coverEvaluation : Assembly.quotientObject (Assembly.product PX V) ⟶ sigmaObject.{u, v} p :=
  (Assembly.productComparisonIso PX V).hom ≫ (qX ⊗ₘ v) ≫ (ihom.ev X).app (sigmaObject p)

/-- `α` presents the pulled-back evaluation. -/
def PresentsEvaluation (α : Assembly.product PX V ⟶ streams.{u, v} p) : Prop :=
  streamClassifier α = classifiedSubobject (coverEvaluation v qX ≫ (sigmaTruth p).arrow)

/-- A stream presenting the pulled-back evaluation exists for every choice of covers. -/
theorem exists_presentsEvaluation [Assembly.IsPartitioned V] [Assembly.IsPartitioned PX] :
    ∃ α : Assembly.product PX V ⟶ streams.{u, v} p, PresentsEvaluation v qX α :=
  exists_stream_of_semidecidable _ ⟨coverEvaluation v qX, rfl⟩

/-- The witness object `W = {(p, v, n) : α(p, v, n) = 1}` projected to the parameter names. -/
def witnessProj (α : Assembly.product PX V ⟶ streams.{u, v} p) : hitAssembly α ⟶ V :=
  hitProj α ≫ Assembly.snd PX V

theorem quotientMap_snd_eq (PX V : Assembly.{u, max u v} p) :
    (Assembly.productComparisonIso PX V).hom ≫
        snd (Assembly.quotientObject PX) (Assembly.quotientObject V) =
      Assembly.quotientMap (Assembly.snd PX V) :=
  RealizabilityObject.pairLift_snd _ _

/-- The existential image of the evaluation along the carrier cover is the image of `W`. -/
theorem pullback_universalExists_eq [IsRegularEpi qX]
    (α : Assembly.product PX V ⟶ streams.{u, v} p) (hα : PresentsEvaluation v qX α) :
    (Subobject.pullback v).obj (universalExists truthRepresentation (sigmaTruth p) X) =
      imageSubobject (Assembly.quotientMap (witnessProj α)) := by
  rw [pullback_universalExists]
  let e := qX ▷ Assembly.quotientObject V
  obtain ⟨Q, hQdef⟩ : ∃ Q : Subobject (X ⊗ Assembly.quotientObject V),
      Q = truthRepresentation.homEquiv (MonoidalClosed.uncurry v ≫ (sigmaTruth p).arrow) :=
    ⟨_, rfl⟩
  rw [← hQdef, ← exists_pullback_cover e Q, ← Subobject.exists_comp, whiskerRight_snd]
  let c := (Assembly.productComparisonIso PX V).hom
  rw [← exists_pullback_cover c ((Subobject.pullback e).obj Q), ← Subobject.exists_comp,
    quotientMap_snd_eq, ← Subobject.pullback_comp]
  have hQ : (Subobject.pullback (c ≫ e)).obj Q =
      imageSubobject (Assembly.quotientMap (hitProj α)) := by
    rw [hitProj_image, hα, hQdef, ← classified_comp]
    change truthRepresentation.homEquiv _ = truthRepresentation.homEquiv _
    congr 1
    simp only [coverEvaluation, MonoidalClosed.uncurry_eq, Category.assoc, e, c]
    rw [tensorHom_def_assoc]
  rw [hQ, exists_imageSubobject, witnessProj]
  rw [show Assembly.quotientMap (hitProj α ≫ Assembly.snd PX V) =
    Assembly.quotientMap (hitProj α) ≫ Assembly.quotientMap (Assembly.snd PX V) from
    Assembly.embedding.map_comp _ _]

/-- **Lemma 26.3** (Search on a general carrier). `X` is overt iff there is a stream `S` on the
parameter cover `V` with tracked maps `W → H_S` and `H_S → W` over `V`. -/
theorem search_on_general_carrier [Assembly.IsPartitioned V] [Assembly.IsPartitioned PX]
    [IsRegularEpi v] [IsRegularEpi qX] (α : Assembly.product PX V ⟶ streams.{u, v} p)
    (hα : PresentsEvaluation v qX α) :
    Overt truthRepresentation (sigmaTruth p) X ↔
      ∃ S : V ⟶ streams.{u, v} p,
        (∃ f : hitAssembly α ⟶ hitAssembly S, f ≫ hitProj S = witnessProj α) ∧
          ∃ g : hitAssembly S ⟶ hitAssembly α, g ≫ witnessProj α = hitProj S := by
  rw [overt_iff_universal]
  have key : Semidecidable p (universalExists truthRepresentation (sigmaTruth p) X) ↔
      Semidecidable p (imageSubobject (Assembly.quotientMap (witnessProj α))) := by
    rw [← pullback_universalExists_eq v qX α hα]
    exact ⟨semidecidable_pullback v, semidecidable_of_cover v _⟩
  change Semidecidable p _ ↔ _
  rw [key]
  constructor
  · intro h
    obtain ⟨S, hS⟩ := exists_stream_of_semidecidable _ h
    rw [← hitProj_image] at hS
    exact ⟨S, (image_le_iff_exists_map _ _).mp hS.ge, (image_le_iff_exists_map _ _).mp hS.le⟩
  · rintro ⟨S, hf, hg⟩
    have hS : imageSubobject (Assembly.quotientMap (hitProj S)) =
        imageSubobject (Assembly.quotientMap (witnessProj α)) :=
      le_antisymm ((image_le_iff_exists_map _ _).mpr hg) ((image_le_iff_exists_map _ _).mpr hf)
    rw [← hS, hitProj_image]
    exact streamClassifier_semidecidable S

end Search

end Relative

end EffectiveDomainTheory
