import EffectiveDomainTheory.Realizers.ModestProofCovers
import EffectiveDomainTheory.Realizers.RelativeEvaluator

/-!
# Split search with modest witnesses (Proposition 25.6)

In a nondegenerate algebra, the proof of Proposition 25.6 constructs its maps by Lemma 4.6.

* **Modesty.** A code `⟨t, a⟩` determines the whole stream family `σ` on valid inputs, so the
  universal evaluator `C_ρ` is modest as well as partitioned (`evaluators_isModest`). The
  retained evaluator, input and stage codes make `W_ρ` and every hit assembly `H_S` modest
  (`Assembly.IsModest.hitAssembly`).
* **Specialization.** A family on `P_ρ × Q` with partitioned parameter `Q` *tracked by `t`*
  specializes the evaluator by `q ↦ (σ_q, t, ε_Q q)` (`ChoiceFree.specialize`). Here `ε_Q q` is
  the unique name of `q` in the partitioned assembly `Q` (`uniqueName`), obtained by unique-value
  comprehension, and the tracker `t` is supplied with the family.
* **The evaluator covers `Σ^{X_ρ}`.** Every map from a partitioned parameter object factors
  through `C_ρ` (`ChoiceFree.exists_specialize_eq`): the classifier is lifted to a stream
  through the modest stream object by Lemma 4.6. Specializing at the canonical partitioned cover
  of `Σ^{X_ρ}` proves the evaluator regular epic (`ChoiceFree.isRegularEpi_evaluator`).
* **Search.** Inclusion of regular images from a partitioned source into a modest target is the
  existence of a lift (`ChoiceFree.image_le_iff_exists_map`, Lemma 4.6). So both maps of a split
  search presentation are constructed by Lemma 4.6 (`ChoiceFree.search_on_general_carrier`,
  `ChoiceFree.overt_iff_splitSearchPresentation`).
* The descended evaluation `evaluationMap ρ` is the unique map with its defining property
  (`existsUnique_evaluationMap`).
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v

namespace EffectiveDomainTheory.Relative

open EffectiveTopos EffectiveTopos.Computability EffectiveTopos.Realizability
open EffectiveTopos.RealizabilityObject EffectiveTopos.Partiality
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory
open Programs InternalLogic

variable {A : Type u} {p : RelativePCA A}

/-! ## Unique names in partitioned assemblies -/

theorem existsUnique_name (Q : Assembly.{u, v} p) [Assembly.IsPartitioned Q] (q : Q) :
    ∃! a, Q.realizes a q := by
  obtain ⟨a, ha⟩ := Q.inhabited q
  exact ⟨a, ha, fun b hb => Assembly.IsPartitioned.unique_realizer q b a hb ha⟩

/-- The unique name `ε_Q q` of an element of a partitioned assembly. -/
def uniqueName {Q : Assembly.{u, v} p} [Assembly.IsPartitioned Q] (q : Q) : A :=
  uniqueChoice (existsUnique_name Q q)

theorem uniqueName_spec {Q : Assembly.{u, v} p} [Assembly.IsPartitioned Q] (q : Q) :
    Q.realizes (uniqueName q) q :=
  uniqueChoice_spec (existsUnique_name Q q)

/-! ## Modesty of the universal evaluator -/

/-- In a nondegenerate algebra the universal evaluator is modest: `⟨t, a⟩` determines `σ`. -/
instance evaluators_isModest [Nontrivial A] (ρ : PER A) :
    (evaluators.{u, v} (p := p) ρ).IsModest where
  eq_of_realizes := by
    rintro r ⟨⟨σ, t, a, ht, hs, hi⟩⟩ ⟨⟨σ', t', a', ht', hs', hi'⟩⟩ hc hc'
    have he : p.pair t a = p.pair t' a' := (show r = _ from hc).symm.trans hc'
    obtain rfl : t = t' := Part.some_injective
      ((p.first_pair t a).symm.trans (he ▸ p.first_pair t' a'))
    obtain rfl : a = a' := Part.some_injective
      ((p.second_pair t a).symm.trans (he ▸ p.second_pair t a'))
    obtain rfl : σ = σ' := funext fun x => funext fun n =>
      bit_injective (p := p) (Part.some_injective ((hs x n).symm.trans (hs' x n)))
    rfl

/-! ## The descended evaluation is unique -/

/-- The descended evaluation is uniquely determined by its defining property, so the selection in
`evaluationMap` picks a uniquely determined map. -/
theorem existsUnique_evaluationMap (ρ : PER A) : ∃! f₀ : Assembly.quotientObject
      (Assembly.product (perAssembly.{u, v} (p := p) ρ) (evaluators.{u, v} ρ)) ⟶
        sigmaObject.{u, v} p,
    classifiedSubobject (Assembly.quotientMap (evalCover p ρ) ≫ f₀ ≫ (sigmaTruth p).arrow) =
      streamClassifier (evaluation ρ) := by
  obtain ⟨f₀, hf₀⟩ := exists_evaluationMap (p := p) ρ
  refine ⟨f₀, hf₀, fun f₁ hf₁ => ?_⟩
  have h : Assembly.quotientMap (evalCover p ρ) ≫ f₁ ≫ (sigmaTruth p).arrow =
      Assembly.quotientMap (evalCover p ρ) ≫ f₀ ≫ (sigmaTruth p).arrow :=
    truthRepresentation.homEquiv.injective (hf₁.trans hf₀.symm)
  exact (cancel_mono (sigmaTruth p).arrow).mp ((cancel_epi _).mp h)

/-! ## Specialization with a supplied tracker -/

namespace ChoiceFree

section Specialize

variable {ρ : PER A} {Q : Assembly.{u, max u v} p} [Assembly.IsPartitioned Q]

/-- A family `β` on `P_ρ × Q`, `Q` partitioned, tracked by the permitted code `t`, with
`ρ`-invariant hit support, specializes the universal evaluator: `q ↦ (β(-, q), t, ε_Q q)`. -/
def specialize (β : Assembly.product (perCover.{u, v} (p := p) ρ) Q ⟶ streams.{u, v} p)
    (t : A) (ht : t ∈ p.permitted)
    (hts : ∀ a z, (Assembly.product (perCover.{u, v} (p := p) ρ) Q).realizes a z →
      ∃ c, c ∈ p.app t a ∧ StreamName p c (streamBits p (β z)))
    (hβ : ∀ (x y : ρ.support) (q : Q), ρ.rel x.val y.val →
      (ULift.up x, q) ∈ Hit β → (ULift.up y, q) ∈ Hit β) :
    Q ⟶ evaluators.{u, v} ρ where
  toFun q := ULift.up
    { stream := fun x n => streamBits p (β (ULift.up x, q)) n
      code := specCode p t
      param := uniqueName q
      code_mem := specCode_mem ht
      spec := fun x n => by
        obtain ⟨c, hc, hcs⟩ := hts (p.pair x.val (uniqueName q)) (ULift.up x, q)
          ⟨x.val, _, rfl, rfl, uniqueName_spec q⟩
        rw [app_specCode, Part.eq_some_iff.mpr hc, Part.bind_some]
        exact hcs n
      invariant := fun x y hxy hx => hβ x y q hxy hx }
  tracked := ⟨p.fanout (p.kApply (specCode p t)) p.identity,
    RelativePCA.fanout_mem (RelativePCA.kApply_mem (specCode_mem ht)) RelativePCA.identity_mem,
    fun a q ha => ⟨p.pair (specCode p t) a, by simp [p.app_fanout, p.app_kApply],
      congrArg (p.pair _) (Assembly.IsPartitioned.unique_realizer q a _ ha
        (uniqueName_spec q))⟩⟩

/-- Specialization recovers the family. -/
theorem specialize_evaluation
    (β : Assembly.product (perCover.{u, v} (p := p) ρ) Q ⟶ streams.{u, v} p) (t ht hts hβ) :
    prodMap (𝟙 _) (specialize β t ht hts hβ) ≫ evaluation ρ = β :=
  Assembly.Hom.ext fun _ => Assembly.AmbientHom.ext fun _ => rfl

variable [Nontrivial A] (ρ)

/-- **Proposition 25.6 (ii)**. The universal evaluator covers `Σ^{X_ρ}`: every map from a
partitioned parameter object factors through it by specialization. The classifier is lifted to
a stream through the modest stream object by Lemma 4.6. -/
theorem exists_specialize_eq (c : Assembly.quotientObject Q ⟶
    (ihom (Assembly.quotientObject (perAssembly.{u, v} (p := p) ρ))).obj
      (sigmaObject.{u, v} p)) :
    ∃ s : Q ⟶ evaluators.{u, v} ρ, Assembly.quotientMap s ≫ evaluator ρ = c := by
  let qρ := Assembly.quotientMap (perQuotient.{u, v} (p := p) ρ)
  let πQ := prodMap (perQuotient.{u, v} (p := p) ρ) (𝟙 Q)
  let g₀ := (Assembly.productComparisonIso (perAssembly.{u, v} (p := p) ρ) Q).hom ≫
    MonoidalClosed.uncurry c
  have hT : Semidecidable p (classifiedSubobject (Assembly.quotientMap πQ ≫ g₀ ≫
      (sigmaTruth p).arrow)) := ⟨Assembly.quotientMap πQ ≫ g₀, by rw [Category.assoc]; rfl⟩
  obtain ⟨β, hβ⟩ := exists_stream_of_semidecidable _ hT
  obtain ⟨t, ht, hts⟩ := stream_family_name β
  have hβ' : streamClassifier β = (Subobject.pullback (Assembly.quotientMap πQ)).obj
      (classifiedSubobject (g₀ ≫ (sigmaTruth p).arrow)) := by
    rw [hβ, classifiedSubobject_comp]
  have hinv : ∀ (x y : ρ.support) (q : Q), ρ.rel x.val y.val →
      (ULift.up x, q) ∈ Hit β → (ULift.up y, q) ∈ Hit β := fun x y q hxy =>
    hit_invariant_of_pullback β πQ _ hβ' (Prod.ext
      ((perQuotient_eq_iff ρ (ULift.up x) (ULift.up y)).mpr hxy) rfl)
  refine ⟨specialize β t ht hts hinv, ?_⟩
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_left, evaluator, MonoidalClosed.uncurry_curry]
  apply (cancel_mono (sigmaTruth p).arrow).mp
  apply truthRepresentation.homEquiv.injective
  change classifiedSubobject _ = classifiedSubobject _
  let E := (Assembly.productComparisonIso (perCover.{u, v} (p := p) ρ) Q).hom ≫
    (qρ ▷ Assembly.quotientObject Q)
  have : IsRegularEpi E := isRegularEpi_comp _ _
  rw [← exists_pullback_cover E (classifiedSubobject _),
    ← exists_pullback_cover E (classifiedSubobject (MonoidalClosed.uncurry c ≫ _)),
    ← classifiedSubobject_comp, ← classifiedSubobject_comp]
  congr 1
  have hL : E ≫ ((Assembly.quotientObject (perAssembly ρ) ◁
      Assembly.quotientMap (specialize β t ht hts hinv)) ≫
        (Assembly.productComparisonIso (perAssembly ρ) (evaluators ρ)).inv ≫ evaluationMap ρ) ≫
          (sigmaTruth p).arrow =
      Assembly.quotientMap (prodMap (𝟙 _) (specialize β t ht hts hinv)) ≫
        Assembly.quotientMap (evalCover p ρ) ≫ evaluationMap ρ ≫ (sigmaTruth p).arrow := by
    simp only [E, qρ, Category.assoc]
    rw [← whisker_exchange_assoc,
      ← reassoc_of% (prodMap_comparison_left (perCover ρ) (specialize β t ht hts hinv)),
      ← reassoc_of% (prodMap_comparison_right (perQuotient ρ) (evaluators ρ)),
      Iso.hom_inv_id_assoc]
  have hR : E ≫ MonoidalClosed.uncurry c ≫ (sigmaTruth p).arrow =
      Assembly.quotientMap πQ ≫ g₀ ≫ (sigmaTruth p).arrow := by
    simp only [E, qρ, g₀, Category.assoc]
    rw [← reassoc_of% (prodMap_comparison_right (perQuotient ρ) Q)]
  rw [hL, hR, classifiedSubobject_comp, evaluationMap_spec, ← streamClassifier_comp,
    specialize_evaluation, hβ]

end Specialize

variable [Nontrivial A] (ρ : PER A)

/-- **Proposition 25.6 (ii)**. The universal evaluator is regular epic: specialize at the
canonical partitioned cover `{(c, n) : n ∈ E(c, c)}` of `Σ^{X_ρ}` (Remark 4.5). -/
theorem isRegularEpi_evaluator : IsRegularEpi (evaluator.{u, v} (p := p) ρ) := by
  let Y := (ihom (Assembly.quotientObject (perAssembly.{u, v} (p := p) ρ))).obj
    (sigmaObject.{u, v} p)
  obtain ⟨E⟩ := nonempty_equalityPrograms Y
  have := isRegularEpi_equalityCoverMap Y E
  obtain ⟨s, hs⟩ := exists_specialize_eq ρ (equalityCoverMap Y E)
  have : IsRegularEpi (Assembly.quotientMap s ≫ evaluator ρ) := by rw [hs]; infer_instance
  exact isRegularEpi_of_comp (Assembly.quotientMap s) (evaluator ρ)

end ChoiceFree

/-! ## Search with modest witnesses -/

namespace ChoiceFree

/-- Inclusion of regular images from a partitioned source into a modest target is the existence
of a lift over the base, constructed by Lemma 4.6. -/
theorem image_le_iff_exists_map {W H V : Assembly.{u, max u v} p} [Assembly.IsPartitioned W]
    [H.IsModest] (a : W ⟶ V) (b : H ⟶ V) :
    imageSubobject (Assembly.quotientMap a) ≤ imageSubobject (Assembly.quotientMap b) ↔
      ∃ f : W ⟶ H, f ≫ b = a := by
  constructor
  · intro h
    obtain ⟨f, hf⟩ := exists_modest_lift (factorThruImageSubobject (Assembly.quotientMap b))
      (factorThruImageSubobject (Assembly.quotientMap a) ≫ Subobject.ofLE _ _ h)
    refine ⟨f, Assembly.embedding.map_injective ?_⟩
    change Assembly.quotientMap (f ≫ b) = Assembly.quotientMap a
    rw [quotientMap_comp, ← imageSubobject_arrow_comp (Assembly.quotientMap b),
      reassoc_of% hf, Subobject.ofLE_arrow, imageSubobject_arrow_comp]
  · rintro ⟨f, rfl⟩
    rw [quotientMap_comp]
    exact imageSubobject_comp_le _ _

variable [Nontrivial A]

section Search

variable {X : RealizabilityObject.{u, max u v} p} {V PX : Assembly.{u, max u v} p}
  (v : Assembly.quotientObject V ⟶ (ihom X).obj (sigmaObject.{u, v} p))
  (qX : Assembly.quotientObject PX ⟶ X)

/-- Search on a general carrier, with modest names. If the parameter names `V` and the carrier
names `PX` are modest, both witness maps are constructed by Lemma 4.6, and the search stream by
lifting through the modest stream object. -/
theorem search_on_general_carrier [Assembly.IsPartitioned V] [Assembly.IsPartitioned PX]
    [V.IsModest] [PX.IsModest] (hv : IsRegularEpi v) [IsRegularEpi qX]
    (α : Assembly.product PX V ⟶ streams.{u, v} p) (hα : PresentsEvaluation v qX α) :
    Overt truthRepresentation (sigmaTruth p) X ↔
      ∃ S : V ⟶ streams.{u, v} p,
        (∃ f : hitAssembly α ⟶ hitAssembly S, f ≫ hitProj S = witnessProj α) ∧
          ∃ g : hitAssembly S ⟶ hitAssembly α, g ≫ witnessProj α = hitProj S := by
  have := hv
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

/-- **Proposition 25.6** (Split search and overtness), in a nondegenerate algebra. A modest object
`X_ρ` is Σ-overt iff it admits a split search presentation. Both maps of the presentation are
constructed by Lemma 4.6 into the modest witness and hit assemblies. -/
theorem overt_iff_splitSearchPresentation (ρ : PER A) :
    Overt truthRepresentation (sigmaTruth p)
        (Assembly.quotientObject (perAssembly.{u, v} (p := p) ρ)) ↔
      Nonempty (SplitSearchPresentation.{u, v} (p := p) ρ) := by
  rw [search_on_general_carrier (evaluator ρ) (Assembly.quotientMap (perQuotient ρ))
    (isRegularEpi_evaluator ρ) (evaluation ρ) (evaluator_presentsEvaluation ρ)]
  constructor
  · rintro ⟨S, ⟨f, hf⟩, g, hg⟩
    exact ⟨⟨S, f, hf, g, hg⟩⟩
  · rintro ⟨⟨S, f, hf, g, hg⟩⟩
    exact ⟨S, ⟨f, hf⟩, g, hg⟩

end ChoiceFree

end EffectiveDomainTheory.Relative
