import EffectiveDomainTheory.Realizers.RelativePresentationTheorem
import EffectiveDomainTheory.Realizers.RelativePartialMaps
import EffectiveTopos.ExactCompletion.Exact

/-!
# The general relative presentation theorem (§26.2: Theorem 26.4)

For an arbitrary carrier `X` choose a partitioned cover `q_X : P_X ↠ X` and a partitioned proof
cover `E_X ↠ P_X ×_X P_X`. Equality evidence keeps both endpoints and a proof name.
Reflexivity, symmetry and transitivity are tracked lifts of the kernel-pair operations
(`EqualityCover`).

Conversely such equality data on a partitioned carrier define an equivalence relation by
regular image (`EqualityCover.image`, `EqualityCover.rel`), and exactness supplies its quotient
(`EqualityCover.quotient`, `EqualityCover.projection`). The quotient is effective: two names
are identified exactly when tracked equality evidence joins them
(`EqualityCover.projection_eq_iff`).

Presented sorts (`GenSort`) and contexts (`genNames`, `genEq`, `genCover`) inherit
effectiveness (`genCover_eq_iff`). On them:

* equality of terms has the proof cover of equality evidence joining the evaluated names
  (`ProofCover.genEquality`);
* Proposition 25.1 holds with tracked transport along context evidence
  (`imageSubobject_eq_of_genTransport`);
* Theorem 4.14 holds for streams saturated along context evidence
  (`pullback_exists_streamClassifier_gen`);
* tracked extensional operations descend (`exists_genDesc`).

**Lemma 26.3** is packaged as witnessed-search data (`WitnessedSearch`, with `.overt` and
`nonempty_of_overt`).

**Theorem 26.4** consists of the following parts.

* `GenData` and `GenModel` are the general external models. `GenData.proofCover` builds the
  formula proof covers by recursion on syntax, and `GenModel.toModel` internalizes a model.
* `GenArrow` gives the arrows, modulo equality of interpreted carrier maps; with
  `GenModel.category` they form a category.
* `internalizeGen` is the internalization functor into *all* internal models.
* `internalizeGen_faithful` and `internalizeGen_full` (`exists_genArrow_of_hom`) give
  faithfulness and fullness.
* `internalizeGen_essSurj` gives essential surjectivity. It uses `exists_kernelCover` (a
  projective cover of the kernel pair with tracked reflexivity, symmetry and transitivity),
  `EqualityCover.nonempty_iso` and `exists_genModel`.
* `internalizeGen_isEquivalence` assembles these into the equivalence.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v

namespace EffectiveDomainTheory.Relative

open EffectiveTopos EffectiveTopos.Computability EffectiveTopos.Realizability
open EffectiveTopos.RealizabilityObject
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory
open IndexedLogic InternalLogic
open CoherentSignature (Signature Theory Var ctx ctxMap tuple Structure Model)

variable {A : Type u} {p : RelativePCA A}

/-! ### Equality proof covers -/

/-- A partitioned equality proof cover on partitioned names `P` (§26.2). Equality evidence
keeps both endpoints and a proof name. Reflexivity, symmetry and transitivity are tracked lifts
of the kernel-pair operations; the transitivity premise `E ×_P E` is already partitioned. -/
structure EqualityCover (P : Assembly.{u, max u v} p) where
  /-- The equality proof names `E`. -/
  obj : Assembly.{u, max u v} p
  [partitioned : Assembly.IsPartitioned obj]
  /-- The two endpoints. -/
  left : obj ⟶ P
  right : obj ⟶ P
  /-- Tracked reflexivity. -/
  refl : P ⟶ obj
  refl_left : refl ≫ left = 𝟙 P
  refl_right : refl ≫ right = 𝟙 P
  /-- Tracked symmetry. -/
  symm : obj ⟶ obj
  symm_left : symm ≫ left = right
  symm_right : symm ≫ right = left
  /-- Tracked transitivity. -/
  trans : Assembly.fiber right left ⟶ obj
  trans_left : trans ≫ left = Assembly.fiberFst right left ≫ left
  trans_right : trans ≫ right = Assembly.fiberSnd right left ≫ right

attribute [instance] EqualityCover.partitioned

namespace EqualityCover

variable {P : Assembly.{u, max u v} p} (E : EqualityCover P)

theorem refl_left_apply (x : P) : E.left (E.refl x) = x := congrArg (fun f => f x) E.refl_left

theorem refl_right_apply (x : P) : E.right (E.refl x) = x :=
  congrArg (fun f => f x) E.refl_right

theorem symm_left_apply (w : E.obj) : E.left (E.symm w) = E.right w :=
  congrArg (fun f => f w) E.symm_left

theorem symm_right_apply (w : E.obj) : E.right (E.symm w) = E.left w :=
  congrArg (fun f => f w) E.symm_right

theorem trans_left_apply (w : Assembly.fiber E.right E.left) :
    E.left (E.trans w) = E.left w.val.1 := congrArg (fun f => f w) E.trans_left

theorem trans_right_apply (w : Assembly.fiber E.right E.left) :
    E.right (E.trans w) = E.right w.val.2 := congrArg (fun f => f w) E.trans_right

/-- The regular image of the equality evidence: pairs of names joined by some evidence, named
by the names of their evidence. -/
def image : Assembly.{u, max u v} p where
  Carrier := {xy : P × P // ∃ w, E.left w = xy.1 ∧ E.right w = xy.2}
  realizes a xy := ∃ w, E.obj.realizes a w ∧ E.left w = xy.val.1 ∧ E.right w = xy.val.2
  inhabited xy := by
    obtain ⟨w, h₁, h₂⟩ := xy.property
    obtain ⟨a, ha⟩ := E.obj.inhabited w
    exact ⟨a, w, ha, h₁, h₂⟩

/-- The first endpoint on the image. -/
def imageLeft : E.image ⟶ P where
  toFun xy := xy.val.1
  tracked := by
    obtain ⟨r, hr, H⟩ := E.left.tracked
    refine ⟨r, hr, fun a xy ha => ?_⟩
    obtain ⟨w, hw, h₁, -⟩ := ha
    obtain ⟨b, hb, hbr⟩ := H a w hw
    exact ⟨b, hb, (congrArg (P.realizes b) h₁).mp hbr⟩

/-- The second endpoint on the image. -/
def imageRight : E.image ⟶ P where
  toFun xy := xy.val.2
  tracked := by
    obtain ⟨r, hr, H⟩ := E.right.tracked
    refine ⟨r, hr, fun a xy ha => ?_⟩
    obtain ⟨w, hw, -, h₂⟩ := ha
    obtain ⟨b, hb, hbr⟩ := H a w hw
    exact ⟨b, hb, (congrArg (P.realizes b) h₂).mp hbr⟩

/-- The cover of the image by the evidence. -/
def toImage : E.obj ⟶ E.image where
  toFun w := ⟨(E.left w, E.right w), w, rfl, rfl⟩
  tracked := ⟨p.identity, RelativePCA.identity_mem, fun a w ha => ⟨a, by simp, w, ha, rfl, rfl⟩⟩

theorem toImage_cover : Assembly.Cover E.toImage := by
  refine ⟨p.identity, RelativePCA.identity_mem, ?_⟩
  rintro b xy ⟨w, hb, h₁, h₂⟩
  exact ⟨w, b, Subtype.ext (Prod.ext h₁ h₂), by simp, hb⟩

@[simp] theorem toImage_left : E.toImage ≫ E.imageLeft = E.left := Assembly.Hom.ext fun _ => rfl

@[simp] theorem toImage_right : E.toImage ≫ E.imageRight = E.right :=
  Assembly.Hom.ext fun _ => rfl

/-- Reflexivity on the image. -/
def imageRefl : P ⟶ E.image where
  toFun x := ⟨(x, x), E.refl x, E.refl_left_apply x, E.refl_right_apply x⟩
  tracked := by
    obtain ⟨r, hr, H⟩ := E.refl.tracked
    refine ⟨r, hr, fun a x ha => ?_⟩
    obtain ⟨b, hb, hbr⟩ := H a x ha
    exact ⟨b, hb, E.refl x, hbr, E.refl_left_apply x, E.refl_right_apply x⟩

/-- Symmetry on the image. -/
def imageSymm : E.image ⟶ E.image where
  toFun xy := ⟨(xy.val.2, xy.val.1), by
    obtain ⟨w, h₁, h₂⟩ := xy.property
    exact ⟨E.symm w, (E.symm_left_apply w).trans h₂, (E.symm_right_apply w).trans h₁⟩⟩
  tracked := by
    obtain ⟨r, hr, H⟩ := E.symm.tracked
    refine ⟨r, hr, fun a xy ha => ?_⟩
    obtain ⟨w, hw, h₁, h₂⟩ := ha
    obtain ⟨b, hb, hbr⟩ := H a w hw
    exact ⟨b, hb, E.symm w, hbr, (E.symm_left_apply w).trans h₂,
      (E.symm_right_apply w).trans h₁⟩

/-- Transitivity on the image. -/
def imageTrans : Assembly.fiber E.imageRight E.imageLeft ⟶ E.image where
  toFun xyz := ⟨(xyz.val.1.val.1, xyz.val.2.val.2), by
    obtain ⟨w, h₁, h₂⟩ := xyz.val.1.property
    obtain ⟨w', h₁', h₂'⟩ := xyz.val.2.property
    have hm : E.right w = E.left w' := h₂.trans (xyz.property.trans h₁'.symm)
    exact ⟨E.trans ⟨(w, w'), hm⟩, (E.trans_left_apply _).trans h₁,
      (E.trans_right_apply _).trans h₂'⟩⟩
  tracked := by
    obtain ⟨r, hr, H⟩ := E.trans.tracked
    refine ⟨r, hr, fun a xyz ha => ?_⟩
    obtain ⟨c, d, rfl, ⟨w, hc, h₁, h₂⟩, ⟨w', hd, h₁', h₂'⟩⟩ := ha
    have hm : E.right w = E.left w' := h₂.trans (xyz.property.trans h₁'.symm)
    obtain ⟨b, hb, hbr⟩ := H (p.pair c d) ⟨(w, w'), hm⟩ ⟨c, d, rfl, hc, hd⟩
    exact ⟨b, hb, E.trans ⟨(w, w'), hm⟩, hbr, (E.trans_left_apply _).trans h₁,
      (E.trans_right_apply _).trans h₂'⟩

theorem image_ext {x y : E.image} (h₁ : E.imageLeft x = E.imageLeft y)
    (h₂ : E.imageRight x = E.imageRight y) : x = y :=
  Subtype.ext (Prod.ext h₁ h₂)

/-- The image is a relation: its two endpoints are jointly monic in `RT(B, A)`. -/
theorem jointlyMono : JointlyMono₂ (Assembly.quotientMap E.imageLeft)
    (Assembly.quotientMap E.imageRight) where
  right_cancellation := by
    intro Y f g h₁ h₂
    let m := Assembly.pairLift E.imageLeft E.imageRight
    have : Mono m := Assembly.mono_of_injective _ fun x y h =>
      E.image_ext (congrArg Prod.fst h) (congrArg Prod.snd h)
    have : Mono (Assembly.quotientMap m) := Assembly.embedding.map_mono m
    rw [← cancel_mono (Assembly.quotientMap m ≫ (Assembly.productComparisonIso P P).hom)]
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, quotientMap_fst_eq,
        ← quotientMap_comp, Assembly.pairLift_fst, h₁]
    · rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, quotientMap_snd_eq,
        ← quotientMap_comp, Assembly.pairLift_snd, h₂]

/-- The internal equivalence relation of the equality evidence. -/
def rel : CategoryTheory.EquivalenceRelation (Assembly.quotientMap E.imageLeft)
    (Assembly.quotientMap E.imageRight) where
  toJointlyMono₂ := E.jointlyMono
  r := Assembly.quotientMap E.imageRefl
  reflexivity₁ := by
    rw [← quotientMap_comp, show E.imageRefl ≫ E.imageLeft = 𝟙 P from
      Assembly.Hom.ext fun _ => rfl]
    exact Assembly.embedding.map_id P
  reflexivity₂ := by
    rw [← quotientMap_comp, show E.imageRefl ≫ E.imageRight = 𝟙 P from
      Assembly.Hom.ext fun _ => rfl]
    exact Assembly.embedding.map_id P
  s := Assembly.quotientMap E.imageSymm
  symmetry₁ := by
    rw [← quotientMap_comp]
    exact congrArg _ (Assembly.Hom.ext fun _ => rfl)
  symmetry₂ := by
    rw [← quotientMap_comp]
    exact congrArg _ (Assembly.Hom.ext fun _ => rfl)
  c := (isPullback_quotientMap_fiber E.imageRight E.imageLeft).cone
  isLimit := (isPullback_quotientMap_fiber E.imageRight E.imageLeft).isLimit
  t := Assembly.quotientMap E.imageTrans
  transitivity₁ := by
    change _ = Assembly.quotientMap (Assembly.fiberFst _ _) ≫ _
    rw [← quotientMap_comp, ← quotientMap_comp]
    exact congrArg _ (Assembly.Hom.ext fun _ => rfl)
  transitivity₂ := by
    change _ = Assembly.quotientMap (Assembly.fiberSnd _ _) ≫ _
    rw [← quotientMap_comp, ← quotientMap_comp]
    exact congrArg _ (Assembly.Hom.ext fun _ => rfl)

/-- The congruence presenting the quotient. -/
abbrev congruence : Congruence (Assembly.quotientObject P) := equivalenceCongruence E.rel

/-- The carrier presented by the equality cover: the exact quotient. -/
abbrev quotient : RealizabilityObject.{u, max u v} p := E.congruence.quotient

/-- The carrier cover `P ↠ X`. -/
def projection : Assembly.quotientObject P ⟶ E.quotient := E.congruence.projection

instance : IsRegularEpi E.projection := inferInstanceAs (IsRegularEpi E.congruence.projection)

theorem isKernelPair : IsKernelPair E.projection (Assembly.quotientMap E.imageLeft)
    (Assembly.quotientMap E.imageRight) :=
  equivalenceQuotient_isKernelPair E.rel

/-- Effectiveness: two families of names are identified in the quotient exactly when tracked
equality evidence joins them. -/
theorem projection_eq_iff {W : Assembly.{u, max u v} p} [Assembly.IsPartitioned W]
    (a b : W ⟶ P) :
    Assembly.quotientMap a ≫ E.projection = Assembly.quotientMap b ≫ E.projection ↔
      ∃ t : W ⟶ E.obj, t ≫ E.left = a ∧ t ≫ E.right = b := by
  constructor
  · intro h
    obtain ⟨l, hl₁, hl₂⟩ := E.isKernelPair.exists_lift _ _ h
    obtain ⟨l', rfl⟩ := Assembly.embedding_full l
    obtain ⟨t, ht⟩ := Assembly.exists_lift_of_partitioned E.toImage E.toImage_cover l'
    refine ⟨t, ?_, ?_⟩
    · rw [← E.toImage_left, ← Category.assoc, ht]
      exact Assembly.embedding.map_injective (by rw [Functor.map_comp]; exact hl₁)
    · rw [← E.toImage_right, ← Category.assoc, ht]
      exact Assembly.embedding.map_injective (by rw [Functor.map_comp]; exact hl₂)
  · rintro ⟨t, rfl, rfl⟩
    rw [← E.toImage_left, ← E.toImage_right, quotientMap_comp, quotientMap_comp,
      quotientMap_comp, quotientMap_comp, Category.assoc, Category.assoc, Category.assoc,
      Category.assoc, E.isKernelPair.w]

end EqualityCover

/-! ### Covering arguments -/

/-- An inclusion of subobjects of a projective name object is checked on partitioned
families of names. -/
theorem le_of_partitioned {P : Assembly.{u, max u v} p}
    (S T : Subobject (Assembly.quotientObject P))
    (h : ∀ (W : Assembly.{u, max u v} p) [Assembly.IsPartitioned W] (x : W ⟶ P),
      ⊤ ≤ (Subobject.pullback (Assembly.quotientMap x)).obj S →
        ⊤ ≤ (Subobject.pullback (Assembly.quotientMap x)).obj T) : S ≤ T := by
  obtain ⟨c⟩ := CoverOf.nonempty (S : RealizabilityObject.{u, max u v} p)
  obtain ⟨x, hx⟩ := Assembly.embedding_full (c.cover ≫ S.arrow)
  have hS : ⊤ ≤ (Subobject.pullback (Assembly.quotientMap x)).obj S := by
    have h₀ : ⊤ ≤ (Subobject.pullback S.arrow).obj S :=
      (imageSubobject_le_iff_top_le _ _).mp (by rw [imageSubobject_mono, Subobject.mk_arrow])
    rw [hx, Subobject.pullback_comp, ← Subobject.pullback_top c.cover]
    exact (Subobject.pullback _).monotone h₀
  have hT := h c.names x hS
  calc S = imageSubobject (c.cover ≫ S.arrow) := by
        rw [imageSubobject_comp_of_strongEpi, imageSubobject_mono, Subobject.mk_arrow]
    _ ≤ T := by rw [← hx]; exact (imageSubobject_le_iff_top_le _ _).mpr hT

theorem top_le_pullback_image_iff {W P D : Assembly.{u, max u v} p} [Assembly.IsPartitioned W]
    (x : W ⟶ P) (d : D ⟶ P) :
    ⊤ ≤ (Subobject.pullback (Assembly.quotientMap x)).obj
        (imageSubobject (Assembly.quotientMap d)) ↔ ∃ y : W ⟶ D, y ≫ d = x := by
  rw [← imageSubobject_le_iff_top_le, image_le_iff_exists_map]

theorem streamClassifier_trueStreams (W : Assembly.{u, max u v} p) :
    streamClassifier (trueStreams W) = ⊤ := by
  refine le_antisymm le_top ?_
  rw [← hitProj_image]
  calc (⊤ : Subobject (Assembly.quotientObject W)) =
        imageSubobject (Assembly.quotientMap (trueHit W ≫ hitProj _)) := by
        rw [trueHit_proj, show Assembly.quotientMap (𝟙 W) = 𝟙 _ from Assembly.embedding.map_id W,
          imageSubobject_mono, Subobject.top_eq_id]
    _ ≤ _ := by rw [quotientMap_comp]; exact imageSubobject_comp_le _ _

theorem top_le_streamClassifier_iff {W : Assembly.{u, max u v} p} (θ : W ⟶ streams.{u, v} p) :
    ⊤ ≤ streamClassifier θ ↔ ∀ w, w ∈ Hit θ := by
  rw [← streamClassifier_trueStreams, support_order]
  exact ⟨fun h w => h (mem_hit_trueStreams w), fun h w _ => h w⟩

/-! ### Presented sorts on arbitrary carriers -/

variable (p) in
/-- A presented sort on an arbitrary carrier: partitioned names with a partitioned equality
proof cover. Its carrier is the exact quotient. -/
structure GenSort where
  names : Assembly.{u, max u v} p
  [partitioned : Assembly.IsPartitioned names]
  eq : EqualityCover names

attribute [instance] GenSort.partitioned

section GenContexts

variable {S : Type} (sorts : S → GenSort.{u, v} p)

/-- The carrier of a presented sort. -/
abbrev genCarrier (s : S) : RealizabilityObject.{u, max u v} p := (sorts s).eq.quotient

/-- The names of a context. -/
def genNames : List S → Assembly.{u, max u v} p
  | [] => Assembly.partitionedUnit p
  | s :: Γ => Assembly.product (genNames Γ) (sorts s).names

instance genNames_partitioned : (Γ : List S) → Assembly.IsPartitioned (genNames sorts Γ)
  | [] => inferInstanceAs (Assembly.IsPartitioned (Assembly.partitionedUnit p))
  | _ :: Γ =>
    have := genNames_partitioned Γ
    inferInstanceAs (Assembly.IsPartitioned (Assembly.product _ _))

/-- The equality evidence of a context: tuples of equality evidence. -/
def genEq : List S → Assembly.{u, max u v} p
  | [] => Assembly.partitionedUnit p
  | s :: Γ => Assembly.product (genEq Γ) (sorts s).eq.obj

instance genEq_partitioned : (Γ : List S) → Assembly.IsPartitioned (genEq sorts Γ)
  | [] => inferInstanceAs (Assembly.IsPartitioned (Assembly.partitionedUnit p))
  | _ :: Γ =>
    have := genEq_partitioned Γ
    inferInstanceAs (Assembly.IsPartitioned (Assembly.product _ _))

/-- The first endpoints of context evidence. -/
def genLeft : (Γ : List S) → genEq sorts Γ ⟶ genNames sorts Γ
  | [] => 𝟙 _
  | s :: Γ => prodMap (genLeft Γ) (sorts s).eq.left

/-- The second endpoints of context evidence. -/
def genRight : (Γ : List S) → genEq sorts Γ ⟶ genNames sorts Γ
  | [] => 𝟙 _
  | s :: Γ => prodMap (genRight Γ) (sorts s).eq.right

/-- Symmetry of context evidence. -/
def genSymm : (Γ : List S) → genEq sorts Γ ⟶ genEq sorts Γ
  | [] => 𝟙 _
  | s :: Γ => prodMap (genSymm Γ) (sorts s).eq.symm

theorem genSymm_left : (Γ : List S) → genSymm sorts Γ ≫ genLeft sorts Γ = genRight sorts Γ
  | [] => rfl
  | s :: Γ => Assembly.Hom.ext fun w => Prod.ext
      (congrArg (fun f => f w.1) (genSymm_left Γ)) ((sorts s).eq.symm_left_apply w.2)

theorem genSymm_right : (Γ : List S) → genSymm sorts Γ ≫ genRight sorts Γ = genLeft sorts Γ
  | [] => rfl
  | s :: Γ => Assembly.Hom.ext fun w => Prod.ext
      (congrArg (fun f => f w.1) (genSymm_right Γ)) ((sorts s).eq.symm_right_apply w.2)

/-- The context cover. -/
def genCover : (Γ : List S) →
    Assembly.quotientObject (genNames sorts Γ) ⟶ ctx (genCarrier sorts) Γ
  | [] => toUnit _
  | s :: Γ => (Assembly.productComparisonIso _ _).hom ≫ (genCover Γ ⊗ₘ (sorts s).eq.projection)

instance genCover_regularEpi : (Γ : List S) → IsRegularEpi (genCover sorts Γ)
  | [] => by
    change IsRegularEpi (toUnit _)
    have : IsIso (toUnit (Assembly.quotientObject (genNames sorts []))) :=
      ⟨⟨RealizabilityObject.globalOneIsTerminal.from _,
        RealizabilityObject.globalOneIsTerminal.hom_ext _ _, toUnit_unique _ _⟩⟩
    infer_instance
  | s :: Γ => by
    have := genCover_regularEpi Γ
    change IsRegularEpi ((Assembly.productComparisonIso _ _).hom ≫ (genCover sorts Γ ⊗ₘ _))
    rw [tensorHom_def]
    have := isRegularEpi_comp (genCover sorts Γ ▷
      Assembly.quotientObject (sorts s).names)
      (ctx (genCarrier sorts) Γ ◁ (sorts s).eq.projection)
    exact isRegularEpi_comp _ _

theorem genCover_fst (s : S) (Γ : List S) :
    genCover sorts (s :: Γ) ≫ fst _ _ =
      Assembly.quotientMap (Assembly.fst (genNames sorts Γ) (sorts s).names) ≫
        genCover sorts Γ := by
  change ((Assembly.productComparisonIso _ _).hom ≫ (_ ⊗ₘ _)) ≫ fst _ _ = _
  rw [Category.assoc, tensorHom_fst, ← Category.assoc, quotientMap_fst_eq]

theorem genCover_snd (s : S) (Γ : List S) :
    genCover sorts (s :: Γ) ≫ snd _ _ =
      Assembly.quotientMap (Assembly.snd (genNames sorts Γ) (sorts s).names) ≫
        (sorts s).eq.projection := by
  change ((Assembly.productComparisonIso _ _).hom ≫ (_ ⊗ₘ _)) ≫ snd _ _ = _
  rw [Category.assoc, tensorHom_snd, ← Category.assoc, quotientMap_snd_eq]

/-- **Effectiveness on contexts**: two families of context names are identified exactly when
tracked context evidence joins them. -/
theorem genCover_eq_iff {W : Assembly.{u, max u v} p} [Assembly.IsPartitioned W] :
    (Γ : List S) → (a b : W ⟶ genNames sorts Γ) →
      (Assembly.quotientMap a ≫ genCover sorts Γ = Assembly.quotientMap b ≫ genCover sorts Γ ↔
        ∃ t : W ⟶ genEq sorts Γ, t ≫ genLeft sorts Γ = a ∧ t ≫ genRight sorts Γ = b)
  | [], a, b => by
    refine ⟨fun _ => ⟨Assembly.partitionedUnitIsTerminal.from W,
      Assembly.partitionedUnitIsTerminal.hom_ext _ _,
      Assembly.partitionedUnitIsTerminal.hom_ext _ _⟩, fun _ => toUnit_unique _ _⟩
  | s :: Γ, a, b => by
    have split : (Assembly.quotientMap a ≫ genCover sorts (s :: Γ) =
        Assembly.quotientMap b ≫ genCover sorts (s :: Γ)) ↔
        (Assembly.quotientMap (a ≫ Assembly.fst _ _) ≫ genCover sorts Γ =
          Assembly.quotientMap (b ≫ Assembly.fst _ _) ≫ genCover sorts Γ ∧
        Assembly.quotientMap (a ≫ Assembly.snd _ _) ≫ (sorts s).eq.projection =
          Assembly.quotientMap (b ≫ Assembly.snd _ _) ≫ (sorts s).eq.projection) := by
      rw [quotientMap_comp, quotientMap_comp, quotientMap_comp, quotientMap_comp,
        Category.assoc, Category.assoc, Category.assoc, Category.assoc, ← genCover_fst,
        ← genCover_snd]
      constructor
      · intro h
        exact ⟨by rw [← Category.assoc, h, Category.assoc],
          by rw [← Category.assoc, h, Category.assoc]⟩
      · rintro ⟨h₁, h₂⟩
        apply CartesianMonoidalCategory.hom_ext
        · simpa only [Category.assoc] using h₁
        · simpa only [Category.assoc] using h₂
    rw [split, genCover_eq_iff Γ, EqualityCover.projection_eq_iff]
    constructor
    · rintro ⟨⟨t₁, ht₁, ht₁'⟩, ⟨t₂, ht₂, ht₂'⟩⟩
      refine ⟨Assembly.pairLift t₁ t₂, Assembly.Hom.ext fun w => Prod.ext
        (congrArg (fun f => f w) ht₁) (congrArg (fun f => f w) ht₂),
        Assembly.Hom.ext fun w => Prod.ext
        (congrArg (fun f => f w) ht₁') (congrArg (fun f => f w) ht₂')⟩
    · rintro ⟨t, rfl, rfl⟩
      exact ⟨⟨t ≫ Assembly.fst _ _, rfl, rfl⟩, ⟨t ≫ Assembly.snd _ _, rfl, rfl⟩⟩

end GenContexts

/-! ### Terms on presented contexts -/

section GenTerms

variable {S : Type} (sorts : S → GenSort.{u, v} p)

/-- The name of a variable. -/
def genVar : {Γ : List S} → {s : S} → Var Γ s → (genNames sorts Γ ⟶ (sorts s).names)
  | _, _, .zero => Assembly.snd _ _
  | _ :: Γ, _, .succ v => Assembly.fst (genNames sorts Γ) (sorts _).names ≫ genVar v

/-- Tupling of names. -/
def genTuple {W : Assembly.{u, max u v} p} : (Δ : List S) →
    ((t : S) → Var Δ t → (W ⟶ (sorts t).names)) → (W ⟶ genNames sorts Δ)
  | [], _ => Assembly.partitionedUnitIsTerminal.from W
  | s :: Δ, f => Assembly.pairLift (genTuple Δ fun t v => f t v.succ) (f s .zero)

theorem genTuple_var {W : Assembly.{u, max u v} p} :
    {Δ : List S} → (f : (t : S) → Var Δ t → (W ⟶ (sorts t).names)) →
      {t : S} → (v : Var Δ t) → genTuple sorts Δ f ≫ genVar sorts v = f t v
  | _ :: _, _, _, .zero => Assembly.pairLift_snd _ _
  | s :: Δ, f, _, .succ v => by
    change genTuple sorts (s :: Δ) f ≫ Assembly.fst (genNames sorts Δ) (sorts s).names ≫
      genVar sorts v = _
    rw [← Category.assoc, genTuple, Assembly.pairLift_fst]
    exact genTuple_var (fun t v => f t v.succ) v

theorem genCover_var : {Γ : List S} → {s : S} → (v : Var Γ s) →
    genCover sorts Γ ≫ v.proj = Assembly.quotientMap (genVar sorts v) ≫ (sorts s).eq.projection
  | _ :: _, _, .zero => genCover_snd sorts _ _
  | s :: Γ, _, .succ v => by
    change genCover sorts (s :: Γ) ≫ fst _ _ ≫ v.proj = _
    rw [← Category.assoc, genCover_fst, Category.assoc, genCover_var v, ← Category.assoc,
      ← quotientMap_comp]
    rfl

theorem genTuple_cover {W : Assembly.{u, max u v} p} {Δ : List S}
    (f : (t : S) → Var Δ t → (W ⟶ (sorts t).names))
    (g : (t : S) → Var Δ t → (Assembly.quotientObject W ⟶ genCarrier sorts t))
    (h : ∀ t v, Assembly.quotientMap (f t v) ≫ (sorts t).eq.projection = g t v) :
    Assembly.quotientMap (genTuple sorts Δ f) ≫ genCover sorts Δ = tuple Δ g :=
  CoherentSignature.ctx_hom_ext fun t v => by
    rw [Category.assoc, genCover_var, CoherentSignature.tuple_proj, ← Category.assoc,
      ← quotientMap_comp, genTuple_var, h]

/-- Descent of a tracked operation with tracked extensionality evidence. -/
theorem exists_genDesc {Γ : List S} {s : S} (g : genNames sorts Γ ⟶ (sorts s).names)
    (ge : genEq sorts Γ ⟶ (sorts s).eq.obj)
    (hl : ge ≫ (sorts s).eq.left = genLeft sorts Γ ≫ g)
    (hr : ge ≫ (sorts s).eq.right = genRight sorts Γ ≫ g) :
    ∃ f : ctx (genCarrier sorts) Γ ⟶ genCarrier sorts s,
      genCover sorts Γ ≫ f = Assembly.quotientMap g ≫ (sorts s).eq.projection := by
  refine exists_desc_of_regularEpi _ _ fun {K} a b hab => ?_
  obtain ⟨c⟩ := CoverOf.nonempty K
  obtain ⟨a', ha'⟩ := Assembly.embedding_full (c.cover ≫ a)
  obtain ⟨b', hb'⟩ := Assembly.embedding_full (c.cover ≫ b)
  have h : Assembly.quotientMap a' ≫ genCover sorts Γ =
      Assembly.quotientMap b' ≫ genCover sorts Γ := by
    rw [ha', hb', Category.assoc, Category.assoc, hab]
  obtain ⟨t, rfl, rfl⟩ := (genCover_eq_iff sorts Γ a' b').mp h
  have h' : Assembly.quotientMap (t ≫ genLeft sorts Γ ≫ g) ≫ (sorts s).eq.projection =
      Assembly.quotientMap (t ≫ genRight sorts Γ ≫ g) ≫ (sorts s).eq.projection := by
    rw [← hl, ← hr]
    exact ((sorts s).eq.projection_eq_iff _ _).mpr ⟨t ≫ ge, rfl, rfl⟩
  rw [← cancel_epi c.cover, ← Category.assoc c.cover a, ← Category.assoc c.cover b, ← ha',
    ← hb', ← Category.assoc, ← Category.assoc (Assembly.quotientMap (t ≫ genRight sorts Γ)),
    ← quotientMap_comp, ← quotientMap_comp, Category.assoc t, Category.assoc t]
  exact h'

end GenTerms

/-! ### Formula covers on arbitrary carriers -/

section GenCovers

variable {S : Type} (sorts : S → GenSort.{u, v} p)

theorem top_le_equalizerSubobject_iff {C : Type*} [Category C] [HasEqualizers C]
    [HasPullbacks C] {X Y : C} (a b : X ⟶ Y) : ⊤ ≤ equalizerSubobject a b ↔ a = b := by
  constructor
  · intro h
    have hf := Subobject.factors_of_le (𝟙 X) h (Subobject.top_factors (𝟙 X))
    simpa using (equalizerSubobject_factors_iff a b (𝟙 X)).mp hf
  · intro h
    have hf : (equalizerSubobject a b).Factors (𝟙 X) :=
      (equalizerSubobject_factors_iff a b (𝟙 X)).mpr (by rw [h])
    rw [Subobject.top_eq_id]
    exact Subobject.mk_le_of_comm _ (Subobject.factorThru_arrow _ _ hf)

/-- Equality of two terms on arbitrary carriers: name tuples together with equality evidence
joining the two evaluated names. -/
def ProofCover.genEquality {Γ : List S} {s : S}
    (a b : ctx (genCarrier sorts) Γ ⟶ genCarrier sorts s) (f g : genNames sorts Γ ⟶ (sorts s).names)
    (hf : genCover sorts Γ ≫ a = Assembly.quotientMap f ≫ (sorts s).eq.projection)
    (hg : genCover sorts Γ ≫ b = Assembly.quotientMap g ≫ (sorts s).eq.projection) :
    ProofCover (genCover sorts Γ) (equalizerSubobject a b) where
  obj := Assembly.fiber (Assembly.pairLift f g)
    (Assembly.pairLift (sorts s).eq.left (sorts s).eq.right)
  partitioned := Assembly.isPartitioned_fiber _ _
  endpoint := Assembly.fiberFst _ _
  image_eq := by
    have hc := Assembly.fiber_condition (Assembly.pairLift f g)
      (Assembly.pairLift (sorts s).eq.left (sorts s).eq.right)
    have hc₁ : Assembly.fiberFst (Assembly.pairLift f g)
          (Assembly.pairLift (sorts s).eq.left (sorts s).eq.right) ≫ f =
        Assembly.fiberSnd (Assembly.pairLift f g)
          (Assembly.pairLift (sorts s).eq.left (sorts s).eq.right) ≫ (sorts s).eq.left := by
      have := hc =≫ Assembly.fst _ _
      simpa only [Category.assoc, Assembly.pairLift_fst] using this
    have hc₂ : Assembly.fiberFst (Assembly.pairLift f g)
          (Assembly.pairLift (sorts s).eq.left (sorts s).eq.right) ≫ g =
        Assembly.fiberSnd (Assembly.pairLift f g)
          (Assembly.pairLift (sorts s).eq.left (sorts s).eq.right) ≫ (sorts s).eq.right := by
      have := hc =≫ Assembly.snd _ _
      simpa only [Category.assoc, Assembly.pairLift_snd] using this
    have key : ∀ {W : Assembly.{u, max u v} p} (x : W ⟶ genNames sorts Γ),
        ⊤ ≤ (Subobject.pullback (Assembly.quotientMap x)).obj
          ((Subobject.pullback (genCover sorts Γ)).obj (equalizerSubobject a b)) ↔
        Assembly.quotientMap (x ≫ f) ≫ (sorts s).eq.projection =
          Assembly.quotientMap (x ≫ g) ≫ (sorts s).eq.projection := by
      intro W x
      rw [← Subobject.pullback_comp, pullback_equalizerSubobject,
        top_le_equalizerSubobject_iff, Category.assoc, Category.assoc, hf, hg,
        quotientMap_comp, quotientMap_comp, Category.assoc, Category.assoc]
    refine le_antisymm (le_of_partitioned _ _ fun W _ x hx => ?_)
      (le_of_partitioned _ _ fun W _ x hx => ?_)
    · obtain ⟨y, rfl⟩ := (top_le_pullback_image_iff x _).mp hx
      rw [key, Category.assoc y, Category.assoc y, hc₁, hc₂, ← Category.assoc y,
        ← Category.assoc y]
      exact ((sorts s).eq.projection_eq_iff _ _).mpr ⟨_, rfl, rfl⟩
    · obtain ⟨t, ht₁, ht₂⟩ := ((sorts s).eq.projection_eq_iff _ _).mp ((key x).mp hx)
      refine (top_le_pullback_image_iff x _).mpr
        ⟨Assembly.fiberLift x t (Assembly.Hom.ext fun w => Prod.ext
          (congrArg (fun k => k w) ht₁).symm (congrArg (fun k => k w) ht₂).symm), ?_⟩
      exact Assembly.Hom.ext fun _ => rfl

/-- **Proposition 25.1** on arbitrary carriers: with tracked transport along equality
evidence, the image of the proof-name endpoint is the pulled-back regular image. -/
theorem imageSubobject_eq_of_genTransport {Γ : List S} {D : Assembly.{u, max u v} p}
    [Assembly.IsPartitioned D] (d : D ⟶ genNames sorts Γ)
    (tr : Assembly.fiber d (genLeft sorts Γ) ⟶ D)
    (htr : tr ≫ d = Assembly.fiberSnd _ _ ≫ genRight sorts Γ) :
    imageSubobject (Assembly.quotientMap d) = (Subobject.pullback (genCover sorts Γ)).obj
      (imageSubobject (Assembly.quotientMap d ≫ genCover sorts Γ)) := by
  refine le_antisymm ?_ (le_of_partitioned _ _ fun W _ x hx => ?_)
  · rw [imageSubobject_le_iff_top_le, ← Subobject.pullback_comp]
    exact top_le_pullback_imageSubobject _
  · rw [← Subobject.pullback_comp, ← imageSubobject_le_iff_top_le,
      imageSubobject_le_iff_exists_lift (regularProjective_quotientObject W)] at hx
    obtain ⟨l, hl⟩ := hx
    obtain ⟨y, rfl⟩ := Assembly.embedding_full l
    rw [← Category.assoc, ← quotientMap_comp] at hl
    obtain ⟨t, ht₁, ht₂⟩ := (genCover_eq_iff sorts Γ _ _).mp hl
    refine (top_le_pullback_image_iff x d).mpr
      ⟨Assembly.fiberLift y t ht₁.symm ≫ tr, ?_⟩
    rw [Category.assoc, htr, ← Category.assoc]
    exact (congrArg (· ≫ genRight sorts Γ) (Assembly.Hom.ext fun _ => rfl)).trans ht₂

/-- **Theorem 4.14** on arbitrary carriers: a stream saturated along the equality evidence
classifies the pullback of its existential image. -/
theorem pullback_exists_streamClassifier_gen {Γ : List S}
    (θ : genNames sorts Γ ⟶ streams.{u, v} p)
    (hθ : ∀ w, genLeft sorts Γ w ∈ Hit θ → genRight sorts Γ w ∈ Hit θ) :
    (Subobject.pullback (genCover sorts Γ)).obj
      ((Subobject.«exists» (genCover sorts Γ)).obj (streamClassifier θ)) =
        streamClassifier θ := by
  refine le_antisymm (le_of_partitioned _ _ fun W _ x hx => ?_)
    (((Subobject.existsPullbackAdj _).gc _ _).mp le_rfl)
  rw [← hitProj_image, exists_imageSubobject, ← Subobject.pullback_comp,
    ← imageSubobject_le_iff_top_le,
    imageSubobject_le_iff_exists_lift (regularProjective_quotientObject W)] at hx
  obtain ⟨l, hl⟩ := hx
  obtain ⟨y, rfl⟩ := Assembly.embedding_full l
  rw [← Category.assoc, ← quotientMap_comp] at hl
  obtain ⟨t, ht₁, ht₂⟩ := (genCover_eq_iff sorts Γ _ _).mp hl
  rw [← streamClassifier_comp, top_le_streamClassifier_iff]
  intro w
  have h₁ : genLeft sorts Γ (t w) = hitProj θ (y w) := congrArg (fun k => k w) ht₁
  have h₂ : genRight sorts Γ (t w) = x w := congrArg (fun k => k w) ht₂
  have := hθ (t w) (h₁ ▸ ⟨_, (y w).property⟩)
  rw [h₂] at this
  exact this

end GenCovers

/-! ### Descent and name maps -/

namespace EqualityCover

variable {P : Assembly.{u, max u v} p} (E : EqualityCover P)

/-- Descent along the effective quotient: a map out of the names identifying the two endpoints
of every equality proof name factors through the quotient. -/
theorem exists_desc {Y : RealizabilityObject.{u, max u v} p} (g : Assembly.quotientObject P ⟶ Y)
    (hg : Assembly.quotientMap E.left ≫ g = Assembly.quotientMap E.right ≫ g) :
    ∃ f : E.quotient ⟶ Y, E.projection ≫ f = g := by
  refine exists_desc_of_regularEpi _ _ fun {K} a b hab => ?_
  obtain ⟨c⟩ := CoverOf.nonempty K
  obtain ⟨a', ha'⟩ := Assembly.embedding_full (c.cover ≫ a)
  obtain ⟨b', hb'⟩ := Assembly.embedding_full (c.cover ≫ b)
  obtain ⟨t, rfl, rfl⟩ := (E.projection_eq_iff a' b').mp (by
    rw [ha', hb', Category.assoc, Category.assoc, hab])
  rw [← cancel_epi c.cover, ← Category.assoc, ← Category.assoc, ← ha', ← hb',
    quotientMap_comp, quotientMap_comp, Category.assoc, Category.assoc, hg]

/-- The two endpoints of equality evidence are identified in the quotient. -/
theorem left_projection :
    Assembly.quotientMap E.left ≫ E.projection = Assembly.quotientMap E.right ≫ E.projection :=
  (E.projection_eq_iff _ _).mpr ⟨𝟙 _, Category.id_comp _, Category.id_comp _⟩

end EqualityCover

section GenNameMaps

variable {S : Type} {sorts₁ sorts₂ sorts₃ : S → GenSort.{u, v} p}

/-- The map of name tuples induced by name maps of the sorts. -/
def genNameMap (name : ∀ s, (sorts₁ s).names ⟶ (sorts₂ s).names) :
    (Γ : List S) → genNames sorts₁ Γ ⟶ genNames sorts₂ Γ
  | [] => 𝟙 _
  | s :: Γ => prodMap (genNameMap name Γ) (name s)

theorem genNameMap_var (name : ∀ s, (sorts₁ s).names ⟶ (sorts₂ s).names) :
    {Γ : List S} → {t : S} → (v : Var Γ t) →
      genNameMap name Γ ≫ genVar sorts₂ v = genVar sorts₁ v ≫ name t
  | _, _, .zero => Assembly.pairLift_snd _ _
  | s :: Γ, _, .succ v => by
    change prodMap (genNameMap name Γ) (name s) ≫ Assembly.fst (genNames sorts₂ Γ)
      (sorts₂ s).names ≫ genVar sorts₂ v =
        (Assembly.fst (genNames sorts₁ Γ) (sorts₁ s).names ≫ genVar sorts₁ v) ≫ _
    rw [← Category.assoc, prodMap, Assembly.pairLift_fst, Category.assoc, Category.assoc,
      genNameMap_var name v]

theorem genNameMap_id_apply : (Γ : List S) → (x : genNames sorts₁ Γ) →
    genNameMap (fun s => 𝟙 (sorts₁ s).names) Γ x = x
  | [], _ => rfl
  | _ :: Γ, x => Prod.ext (genNameMap_id_apply Γ x.1) rfl

theorem genNameMap_id (Γ : List S) : genNameMap (fun s => 𝟙 (sorts₁ s).names) Γ = 𝟙 _ :=
  Assembly.Hom.ext (genNameMap_id_apply Γ)

theorem genNameMap_comp_apply (f : ∀ s, (sorts₁ s).names ⟶ (sorts₂ s).names)
    (g : ∀ s, (sorts₂ s).names ⟶ (sorts₃ s).names) :
    (Γ : List S) → (x : genNames sorts₁ Γ) →
      genNameMap (fun s => f s ≫ g s) Γ x = genNameMap g Γ (genNameMap f Γ x)
  | [], _ => rfl
  | _ :: Γ, x => Prod.ext (genNameMap_comp_apply f g Γ x.1) rfl

theorem genNameMap_comp (f : ∀ s, (sorts₁ s).names ⟶ (sorts₂ s).names)
    (g : ∀ s, (sorts₂ s).names ⟶ (sorts₃ s).names) (Γ : List S) :
    genNameMap (fun s => f s ≫ g s) Γ = genNameMap f Γ ≫ genNameMap g Γ :=
  Assembly.Hom.ext (genNameMap_comp_apply f g Γ)

/-- Carrier maps presented by name maps commute with the context covers. -/
theorem genCover_ctxMap (name : ∀ s, (sorts₁ s).names ⟶ (sorts₂ s).names)
    (g : ∀ s, genCarrier sorts₁ s ⟶ genCarrier sorts₂ s)
    (hg : ∀ s, (sorts₁ s).eq.projection ≫ g s =
      Assembly.quotientMap (name s) ≫ (sorts₂ s).eq.projection) (Γ : List S) :
    genCover sorts₁ Γ ≫ ctxMap g Γ =
      Assembly.quotientMap (genNameMap name Γ) ≫ genCover sorts₂ Γ :=
  CoherentSignature.ctx_hom_ext fun t v => by
    rw [Category.assoc, CoherentSignature.ctxMap_proj, ← Category.assoc, genCover_var,
      Category.assoc, hg, Category.assoc, genCover_var, ← Category.assoc, ← Category.assoc,
      ← quotientMap_comp, ← quotientMap_comp, genNameMap_var]

end GenNameMaps

/-! ### Name contexts of presented contexts -/

section GenNameContexts

variable {S : Type} (sorts : S → GenSort.{u, v} p)

/-- The name context of a presented context. -/
def genCtx (Γ : List S) : NameContext.{u, v} p where
  names := genNames sorts Γ
  obj := ctx (genCarrier sorts) Γ
  cover := genCover sorts Γ

/-- The name context of a single presented sort. -/
def genSortCtx (s : S) : NameContext.{u, v} p where
  names := (sorts s).names
  obj := genCarrier sorts s
  cover := (sorts s).eq.projection

end GenNameContexts

/-! ### Witnessed search on a general carrier (Lemma 26.3) -/

/-- The witnessed-search data of **Lemma 26.3** for a presented sort: a projective cover of
`Σ^X`, a stream presenting the pulled-back evaluation, and a search stream on the parameter
names with tracked maps between the witness object and the hit object over the parameters. -/
structure WitnessedSearch (σ : GenSort.{u, v} p) where
  /-- The parameter names `V`. -/
  params : Assembly.{u, max u v} p
  [params_partitioned : Assembly.IsPartitioned params]
  /-- The projective cover `V ↠ Σ^X`. -/
  paramCover : Assembly.quotientObject params ⟶ (ihom σ.eq.quotient).obj (sigmaObject.{u, v} p)
  [paramCover_regularEpi : IsRegularEpi paramCover]
  /-- The stream `α` presenting the pulled-back evaluation. -/
  evaluation : Assembly.product σ.names params ⟶ streams.{u, v} p
  presents : PresentsEvaluation paramCover σ.eq.projection evaluation
  /-- The search stream `S` on `V`. -/
  stream : params ⟶ streams.{u, v} p
  /-- Witness to hit, over `V`. -/
  toHits : hitAssembly evaluation ⟶ hitAssembly stream
  toHits_proj : toHits ≫ hitProj stream = witnessProj evaluation
  /-- Hit to witness, over `V`. -/
  ofHits : hitAssembly stream ⟶ hitAssembly evaluation
  ofHits_proj : ofHits ≫ witnessProj evaluation = hitProj stream

attribute [instance] WitnessedSearch.params_partitioned WitnessedSearch.paramCover_regularEpi

/-- **Lemma 26.3**, sufficiency: a presented sort with witnessed search is overt. -/
theorem WitnessedSearch.overt {σ : GenSort.{u, v} p} (W : WitnessedSearch σ) :
    Overt truthRepresentation (sigmaTruth.{u, v} p) σ.eq.quotient :=
  (search_on_general_carrier W.paramCover σ.eq.projection W.evaluation W.presents).mpr
    ⟨W.stream, ⟨W.toHits, W.toHits_proj⟩, W.ofHits, W.ofHits_proj⟩

/-- **Lemma 26.3**, necessity: an overt presented sort has witnessed search, for a chosen
projective cover of `Σ^X`. -/
theorem WitnessedSearch.nonempty_of_overt (σ : GenSort.{u, v} p)
    (h : Overt truthRepresentation (sigmaTruth.{u, v} p) σ.eq.quotient) :
    Nonempty (WitnessedSearch σ) := by
  obtain ⟨c⟩ := CoverOf.nonempty ((ihom σ.eq.quotient).obj (sigmaObject.{u, v} p))
  obtain ⟨α, hα⟩ := exists_presentsEvaluation c.cover σ.eq.projection
  obtain ⟨S, ⟨f, hf⟩, g, hg⟩ := (search_on_general_carrier c.cover σ.eq.projection α hα).mp h
  exact ⟨⟨c.names, c.cover, α, hα, S, f, hf, g, hg⟩⟩

/-! ### General external models -/

section GenExternal

variable (p) (T : Theory)

/-- The data of a general external model of `T` (§26.2), apart from the axiom
transformations: partitioned carrier presentations with equality proof covers, tracked
extensional operations, relation proof covers with tracked equality transport, saturated
finite-hit streams for the semidecidable relations, and witnessed search (Lemma 26.3) for the
designated overt sorts. -/
structure GenData where
  /-- The presented sorts. -/
  sorts : T.Sorts → GenSort.{u, v} p
  /-- Tracked operations on names. -/
  opName : (ω : T.Op) → genNames sorts (T.opArity ω) ⟶ (sorts (T.opSort ω)).names
  /-- Tracked extensionality: context evidence maps to evidence of the outputs. -/
  op_ext : ∀ ω, ∃ t : genEq sorts (T.opArity ω) ⟶ (sorts (T.opSort ω)).eq.obj,
    t ≫ (sorts (T.opSort ω)).eq.left = genLeft sorts (T.opArity ω) ≫ opName ω ∧
      t ≫ (sorts (T.opSort ω)).eq.right = genRight sorts (T.opArity ω) ≫ opName ω
  /-- Proof names of an ordinary relation. -/
  relNames : T.Rel → Assembly.{u, max u v} p
  [relNames_partitioned : ∀ R, Assembly.IsPartitioned (relNames R)]
  /-- The proof-name endpoint. -/
  relEndpoint : (R : T.Rel) → relNames R ⟶ genNames sorts (T.relArity R)
  /-- Tracked equality transport of proof names along context evidence. -/
  relTransport : (R : T.Rel) →
    Assembly.fiber (relEndpoint R) (genLeft sorts (T.relArity R)) ⟶ relNames R
  relTransport_endpoint : ∀ R, relTransport R ≫ relEndpoint R =
    Assembly.fiberSnd (relEndpoint R) (genLeft sorts (T.relArity R)) ≫
      genRight sorts (T.relArity R)
  /-- The stream of a semidecidable relation. -/
  posStream : (R : T.PosRel) → genNames sorts (T.posArity R) ⟶ streams.{u, v} p
  /-- The streams are saturated along context evidence. -/
  pos_saturated : ∀ R w, genLeft sorts (T.posArity R) w ∈ Hit (posStream R) →
    genRight sorts (T.posArity R) w ∈ Hit (posStream R)
  /-- Witnessed search for the designated overt sorts. -/
  search : ∀ s, T.overtSort s → WitnessedSearch (sorts s)

attribute [instance] GenData.relNames_partitioned

namespace GenData

variable {p T} (D : GenData.{u, v} p T)

/-- The carriers: exact quotients of the equality proof covers. -/
abbrev carrier (s : T.Sorts) : RealizabilityObject.{u, max u v} p := genCarrier D.sorts s

theorem exists_op (ω : T.Op) :
    ∃ f : ctx D.carrier (T.opArity ω) ⟶ D.carrier (T.opSort ω),
      genCover D.sorts _ ≫ f =
        Assembly.quotientMap (D.opName ω) ≫ (D.sorts (T.opSort ω)).eq.projection := by
  obtain ⟨t, hl, hr⟩ := D.op_ext ω
  exact exists_genDesc D.sorts (D.opName ω) t hl hr

/-- The operations, internalized by descent. -/
def op (ω : T.Op) : ctx D.carrier (T.opArity ω) ⟶ D.carrier (T.opSort ω) :=
  (D.exists_op ω).choose

theorem cover_op (ω : T.Op) : genCover D.sorts _ ≫ D.op ω =
    Assembly.quotientMap (D.opName ω) ≫ (D.sorts (T.opSort ω)).eq.projection :=
  (D.exists_op ω).choose_spec

/-- The ordinary relations, internalized by regular images. -/
def rel (R : T.Rel) : Subobject (ctx D.carrier (T.relArity R)) :=
  imageSubobject (Assembly.quotientMap (D.relEndpoint R) ≫ genCover D.sorts _)

/-- The semidecidable relations, internalized as the images of the stream classifiers. -/
def pos (R : T.PosRel) : Subobject (ctx D.carrier (T.posArity R)) :=
  (Subobject.«exists» (genCover D.sorts _)).obj (streamClassifier (D.posStream R))

/-- The internal structure. -/
def toStructure : Structure T.toSignature (RealizabilityObject.{u, max u v} p) where
  carrier := D.carrier
  op := D.op
  rel := D.rel
  pos := D.pos

/-- Equality transport makes the relation images descend (Proposition 25.1). -/
theorem pullback_rel (R : T.Rel) :
    (Subobject.pullback (genCover D.sorts _)).obj (D.rel R) =
      imageSubobject (Assembly.quotientMap (D.relEndpoint R)) :=
  (imageSubobject_eq_of_genTransport D.sorts (D.relEndpoint R) (D.relTransport R)
    (D.relTransport_endpoint R)).symm

/-- The selected proof cover of an ordinary relation. -/
def relCover (R : T.Rel) : ProofCover (genCover D.sorts (T.relArity R)) (D.rel R) :=
  ⟨D.relNames R, inferInstance, D.relEndpoint R, (D.pullback_rel R).symm⟩

theorem pullback_pos (R : T.PosRel) :
    (Subobject.pullback (genCover D.sorts _)).obj (D.pos R) =
      streamClassifier (D.posStream R) :=
  pullback_exists_streamClassifier_gen D.sorts (D.posStream R) (D.pos_saturated R)

/-- **Theorem 4.14** on the selected projective carrier cover: a semidecidable relation given by a
saturated stream is `Σ`-classified. -/
theorem pos_semidecidable (R : T.PosRel) : Semidecidable p (D.pos R) :=
  semidecidable_of_cover (genCover D.sorts _) _ (by
    rw [pullback_pos]
    exact streamClassifier_semidecidable _)

/-- **Lemma 26.3**: a sort with witnessed search is overt. -/
theorem overt (s : T.Sorts) (hs : T.overtSort s) :
    Overt truthRepresentation (sigmaTruth.{u, v} p) (D.carrier s) :=
  (D.search s hs).overt

/-- The tracked evaluator of a term on names. -/
def nameEval {Γ : List T.Sorts} : {s : T.Sorts} → CoherentSignature.Term T.toSignature Γ s →
    (genNames D.sorts Γ ⟶ (D.sorts s).names)
  | _, .var v => genVar D.sorts v
  | _, .op ω args => genTuple D.sorts _ (fun t v => nameEval (args t v)) ≫ D.opName ω

/-- The tracked evaluator of an assignment of terms. -/
def nameArgs {Γ Δ : List T.Sorts} (args : CoherentSignature.Args T.toSignature Γ Δ) :
    genNames D.sorts Γ ⟶ genNames D.sorts Δ :=
  genTuple D.sorts Δ fun t v => D.nameEval (args t v)

/-- The evaluator of a term tracks its interpretation. -/
theorem cover_term {Γ : List T.Sorts} : {s : T.Sorts} →
    (t : CoherentSignature.Term T.toSignature Γ s) →
    genCover D.sorts Γ ≫ t.interp D.toStructure =
      Assembly.quotientMap (D.nameEval t) ≫ (D.sorts s).eq.projection
  | _, .var v => genCover_var D.sorts v
  | _, .op ω args => by
    change genCover D.sorts _ ≫ tuple _ (fun t v => (args t v).interp D.toStructure) ≫
      D.op ω = _
    rw [← Category.assoc, CoherentSignature.comp_tuple, ← genTuple_cover D.sorts
      (fun t v => D.nameEval (args t v)) _ (fun t v => (cover_term (args t v)).symm),
      Category.assoc, cover_op, ← Category.assoc, ← quotientMap_comp]
    rfl

theorem cover_args {Γ Δ : List T.Sorts} (args : CoherentSignature.Args T.toSignature Γ Δ) :
    Assembly.quotientMap (D.nameArgs args) ≫ genCover D.sorts Δ =
      genCover D.sorts Γ ≫ CoherentSignature.Args.interp D.toStructure args := by
  rw [nameArgs, genTuple_cover D.sorts _ _ (fun t v => (D.cover_term (args t v)).symm),
    CoherentSignature.comp_tuple]

/-- The proof-name objects of formulas over the presented contexts (§26.2): equality evidence
joining the evaluated names, substituted relation covers, hit objects of the streams,
products for conjunction, tagged sums for disjunction, and retained witness names for
existential quantification. -/
def proofCover : {Γ : List T.Sorts} → (φ : CoherentSignature.Formula T.toSignature Γ) →
    ProofCover (genCover D.sorts Γ) (φ.interp D.toStructure)
  | _, .eq a b => ProofCover.genEquality D.sorts (a.interp D.toStructure)
      (b.interp D.toStructure) (D.nameEval a) (D.nameEval b) (D.cover_term a) (D.cover_term b)
  | _, .rel R args => (D.relCover R).substitute (CoherentSignature.Args.interp D.toStructure args)
      (D.nameArgs args) (D.cover_args args)
  | _, .pos R args => ProofCover.ofStream (D.nameArgs args ≫ D.posStream R) (by
      rw [streamClassifier_comp, ← D.pullback_pos, ← Subobject.pullback_comp, D.cover_args,
        Subobject.pullback_comp]
      rfl)
  | Γ, .top => ProofCover.top (genCover D.sorts Γ)
  | Γ, .bot => ProofCover.bot (genCover D.sorts Γ)
  | _, .conj φ ψ => (proofCover φ).inf (proofCover ψ)
  | _, .disj φ ψ => (proofCover φ).sup (proofCover ψ)
  | Γ, .ex s φ => ProofCover.exists (Γ := genCtx D.sorts Γ) (S := genSortCtx D.sorts s)
      (proofCover φ)

end GenData

/-- A general external model of `T` (§26.2): general external data with tracked proof
transformations `P_φ → P_ψ` over the context names for the axioms `φ ⊢ ψ`. -/
structure GenModel extends GenData.{u, v} p T where
  axiomProof : ∀ a, (toGenData.proofCover (T.premise a)).obj ⟶
    (toGenData.proofCover (T.conclusion a)).obj
  axiomProof_endpoint : ∀ a, axiomProof a ≫ (toGenData.proofCover (T.conclusion a)).endpoint =
    (toGenData.proofCover (T.premise a)).endpoint

variable {p T} in
/-- **Theorem 26.4**, objects: internalization of a general external model. Axiom
transformations give validity by Corollary 25.4. -/
def GenModel.toModel (M : GenModel.{u, v} p T) : InternalModel.{u, v} p T where
  toStructure := M.toGenData.toStructure
  pos_admissible R := M.pos_semidecidable R
  overt s hs := M.overt s hs
  valid a := ((M.proofCover (T.premise a)).le_iff (M.proofCover (T.conclusion a))).mpr
    ⟨M.axiomProof a, M.axiomProof_endpoint a⟩

end GenExternal

/-! ### Arrows of general external models -/

theorem fiberLift_fst_eq {X Y Z W : Assembly.{u, max u v} p} {f : X ⟶ Z} {g : Y ⟶ Z}
    (a : W ⟶ X) (b : W ⟶ Y) (h : a ≫ f = b ≫ g) :
    Assembly.fiberLift a b h ≫ Assembly.fiberFst f g = a :=
  Assembly.Hom.ext fun _ => rfl

theorem fiberLift_snd_eq {X Y Z W : Assembly.{u, max u v} p} {f : X ⟶ Z} {g : Y ⟶ Z}
    (a : W ⟶ X) (b : W ⟶ Y) (h : a ≫ f = b ≫ g) :
    Assembly.fiberLift a b h ≫ Assembly.fiberSnd f g = b :=
  Assembly.Hom.ext fun _ => rfl

section GenArrows

variable {T : Theory}

/-- The tracked data of an arrow of general external models: tracked carrier maps on names
carrying equality evidence to equality evidence, operation preservation witnessed by tracked
equality evidence, proof transformations for the ordinary relations, and support inclusion
for the semidecidable relations. -/
structure GenArrow (M N : GenModel.{u, v} p T) where
  /-- The tracked carrier maps on names. -/
  name : ∀ s, (M.sorts s).names ⟶ (N.sorts s).names
  name_ext : ∀ s, ∃ t : (M.sorts s).eq.obj ⟶ (N.sorts s).eq.obj,
    t ≫ (N.sorts s).eq.left = (M.sorts s).eq.left ≫ name s ∧
      t ≫ (N.sorts s).eq.right = (M.sorts s).eq.right ≫ name s
  op : ∀ ω, ∃ t : genNames M.sorts (T.opArity ω) ⟶ (N.sorts (T.opSort ω)).eq.obj,
    t ≫ (N.sorts (T.opSort ω)).eq.left = M.opName ω ≫ name (T.opSort ω) ∧
      t ≫ (N.sorts (T.opSort ω)).eq.right = genNameMap name (T.opArity ω) ≫ N.opName ω
  /-- The proof transformations of the ordinary relations. -/
  relProof : ∀ R, M.relNames R ⟶ N.relNames R
  relProof_endpoint : ∀ R,
    relProof R ≫ N.relEndpoint R = M.relEndpoint R ≫ genNameMap name (T.relArity R)
  pos : ∀ R w, w ∈ Hit (M.posStream R) →
    genNameMap name (T.posArity R) w ∈ Hit (N.posStream R)

namespace GenArrow

variable {M N K : GenModel.{u, v} p T}

theorem exists_map (f : GenArrow M N) (s : T.Sorts) :
    ∃ g : M.carrier s ⟶ N.carrier s, (M.sorts s).eq.projection ≫ g =
      Assembly.quotientMap (f.name s) ≫ (N.sorts s).eq.projection := by
  obtain ⟨t, hl, hr⟩ := f.name_ext s
  refine (M.sorts s).eq.exists_desc _ ?_
  rw [← Category.assoc, ← Category.assoc, ← quotientMap_comp, ← quotientMap_comp, ← hl, ← hr]
  exact ((N.sorts s).eq.projection_eq_iff _ _).mpr ⟨t, rfl, rfl⟩

/-- The interpreted carrier maps, by descent along the effective quotients. -/
def map (f : GenArrow M N) (s : T.Sorts) : M.carrier s ⟶ N.carrier s :=
  (f.exists_map s).choose

theorem quotient_map (f : GenArrow M N) (s : T.Sorts) :
    (M.sorts s).eq.projection ≫ f.map s =
      Assembly.quotientMap (f.name s) ≫ (N.sorts s).eq.projection :=
  (f.exists_map s).choose_spec

theorem cover_ctxMap (f : GenArrow M N) (Γ : List T.Sorts) :
    genCover M.sorts Γ ≫ ctxMap f.map Γ =
      Assembly.quotientMap (genNameMap f.name Γ) ≫ genCover N.sorts Γ :=
  genCover_ctxMap f.name f.map f.quotient_map Γ

/-- **Theorem 26.4**, arrows: the internal homomorphism of an arrow. -/
def toHom (f : GenArrow M N) : Structure.Hom M.toModel.toStructure N.toModel.toStructure where
  map := f.map
  op ω := by
    rw [← cancel_epi (genCover M.sorts _)]
    change genCover M.sorts _ ≫ M.op ω ≫ f.map _ =
      genCover M.sorts _ ≫ ctxMap f.map _ ≫ N.op ω
    obtain ⟨t, hl, hr⟩ := f.op ω
    rw [← Category.assoc, M.cover_op, Category.assoc, f.quotient_map, ← Category.assoc,
      ← quotientMap_comp, ← Category.assoc, f.cover_ctxMap, Category.assoc, N.cover_op,
      ← Category.assoc, ← quotientMap_comp, ← hl, ← hr]
    exact ((N.sorts _).eq.projection_eq_iff _ _).mpr ⟨t, rfl, rfl⟩
  rel R := by
    change imageSubobject (Assembly.quotientMap (M.relEndpoint R) ≫ genCover M.sorts _) ≤
      (Subobject.pullback (ctxMap f.map _)).obj
        (imageSubobject (Assembly.quotientMap (N.relEndpoint R) ≫ genCover N.sorts _))
    rw [imageSubobject_le_iff_top_le, ← Subobject.pullback_comp, Category.assoc,
      f.cover_ctxMap, ← Category.assoc, ← quotientMap_comp, ← f.relProof_endpoint R,
      quotientMap_comp, Category.assoc, Subobject.pullback_comp,
      ← Subobject.pullback_top (Assembly.quotientMap (f.relProof R))]
    exact (Subobject.pullback _).monotone (top_le_pullback_imageSubobject _)
  pos R := by
    change (Subobject.«exists» (genCover M.sorts _)).obj (streamClassifier (M.posStream R)) ≤
      (Subobject.pullback (ctxMap f.map _)).obj (N.pos R)
    refine ((Subobject.existsPullbackAdj _).gc _ _).mpr ?_
    rw [← Subobject.pullback_comp, f.cover_ctxMap, Subobject.pullback_comp, N.pullback_pos,
      ← streamClassifier_comp, support_order]
    exact f.pos R

/-- The identity arrow: identity trackers, reflexivity evidence for the operations. -/
def id (M : GenModel.{u, v} p T) : GenArrow M M where
  name s := 𝟙 _
  name_ext s := ⟨𝟙 _, by rw [Category.id_comp, Category.comp_id],
    by rw [Category.id_comp, Category.comp_id]⟩
  op ω := ⟨M.opName ω ≫ (M.sorts (T.opSort ω)).eq.refl,
    by rw [Category.assoc, (M.sorts _).eq.refl_left], by
      rw [Category.assoc, (M.sorts _).eq.refl_right, Category.comp_id, genNameMap_id,
        Category.id_comp]⟩
  relProof R := 𝟙 _
  relProof_endpoint R := by
    rw [genNameMap_id, Category.id_comp, Category.comp_id]
  pos R w hw := by
    change genNameMap (fun s => 𝟙 (M.sorts s).names) _ w ∈ _
    rwa [genNameMap_id_apply]

/-- Composition of arrows; operation evidence composes by transitivity. -/
def comp (f : GenArrow M N) (g : GenArrow N K) : GenArrow M K where
  name s := f.name s ≫ g.name s
  name_ext s := by
    obtain ⟨t, hl, hr⟩ := f.name_ext s
    obtain ⟨t', hl', hr'⟩ := g.name_ext s
    exact ⟨t ≫ t', by rw [Category.assoc, hl', ← Category.assoc, hl, Category.assoc],
      by rw [Category.assoc, hr', ← Category.assoc, hr, Category.assoc]⟩
  op ω := by
    obtain ⟨t, hl, hr⟩ := f.op ω
    obtain ⟨t', hl', hr'⟩ := g.op ω
    obtain ⟨e, el, er⟩ := g.name_ext (T.opSort ω)
    have hc : (t ≫ e) ≫ (K.sorts (T.opSort ω)).eq.right =
        (genNameMap f.name _ ≫ t') ≫ (K.sorts (T.opSort ω)).eq.left := by
      rw [Category.assoc, er, ← Category.assoc, hr, Category.assoc, Category.assoc, hl']
    refine ⟨Assembly.fiberLift _ _ hc ≫ (K.sorts (T.opSort ω)).eq.trans, ?_, ?_⟩
    · rw [Category.assoc, (K.sorts _).eq.trans_left, ← Category.assoc, fiberLift_fst_eq,
        Category.assoc, el, ← Category.assoc, hl, Category.assoc]
    · change _ = genNameMap (fun s => f.name s ≫ g.name s) _ ≫ _
      rw [Category.assoc, (K.sorts _).eq.trans_right, ← Category.assoc, fiberLift_snd_eq,
        Category.assoc, hr', ← Category.assoc, genNameMap_comp]
  relProof R := f.relProof R ≫ g.relProof R
  relProof_endpoint R := by
    change _ = _ ≫ genNameMap (fun s => f.name s ≫ g.name s) _
    rw [Category.assoc, g.relProof_endpoint, ← Category.assoc, f.relProof_endpoint,
      Category.assoc, genNameMap_comp]
  pos R w hw := by
    change genNameMap (fun s => f.name s ≫ g.name s) _ w ∈ _
    rw [genNameMap_comp_apply]
    exact g.pos R _ (f.pos R w hw)

theorem id_map (M : GenModel.{u, v} p T) (s : T.Sorts) : (GenArrow.id M).map s = 𝟙 _ := by
  rw [← cancel_epi (M.sorts s).eq.projection, quotient_map, Category.comp_id]
  change Assembly.quotientMap (𝟙 _) ≫ _ = _
  rw [show Assembly.quotientMap (𝟙 (M.sorts s).names) = 𝟙 _ from
    Assembly.embedding.map_id _, Category.id_comp]

theorem comp_map (f : GenArrow M N) (g : GenArrow N K) (s : T.Sorts) :
    (f.comp g).map s = f.map s ≫ g.map s := by
  rw [← cancel_epi (M.sorts s).eq.projection, quotient_map, ← Category.assoc, quotient_map,
    Category.assoc, quotient_map, ← Category.assoc, ← quotientMap_comp (f.name s)]
  rfl

/-- Equality of arrows is equality of the interpreted carrier maps. -/
instance setoid (M N : GenModel.{u, v} p T) : Setoid (GenArrow M N) :=
  Setoid.ker fun f => f.map

end GenArrow

/-- The category of general external models: arrows are tracked data modulo equality of the
interpreted carrier maps. -/
instance GenModel.category : Category (GenModel.{u, v} p T) where
  Hom M N := Quotient (GenArrow.setoid M N)
  id M := ⟦GenArrow.id M⟧
  comp := Quotient.map₂ GenArrow.comp fun f f' hf g g' hg => funext fun s => by
    have hf' : f.map = f'.map := hf
    have hg' : g.map = g'.map := hg
    change (f.comp g).map s = (f'.comp g').map s
    rw [GenArrow.comp_map, GenArrow.comp_map, hf', hg']
  id_comp := by
    rintro M N ⟨f⟩
    exact Quotient.sound (funext fun s => by
      change ((GenArrow.id M).comp f).map s = f.map s
      rw [GenArrow.comp_map, GenArrow.id_map, Category.id_comp])
  comp_id := by
    rintro M N ⟨f⟩
    exact Quotient.sound (funext fun s => by
      change (f.comp (GenArrow.id N)).map s = f.map s
      rw [GenArrow.comp_map, GenArrow.id_map, Category.comp_id])
  assoc := by
    rintro M N K L ⟨f⟩ ⟨g⟩ ⟨h⟩
    exact Quotient.sound (funext fun s => by
      change ((f.comp g).comp h).map s = (f.comp (g.comp h)).map s
      rw [GenArrow.comp_map, GenArrow.comp_map, GenArrow.comp_map, GenArrow.comp_map,
        Category.assoc])

variable (p T) in
/-- **Theorem 26.4**, the internalization functor into all internal models. -/
def internalizeGen : GenModel.{u, v} p T ⥤ InternalModel.{u, v} p T where
  obj M := M.toModel
  map {M N} := Quotient.lift (fun f => f.toHom) fun f g h =>
    CoherentSignature.Structure.hom_ext fun s => congrFun h s
  map_id M := CoherentSignature.Structure.hom_ext fun s => GenArrow.id_map M s
  map_comp := by
    rintro M N K ⟨f⟩ ⟨g⟩
    exact CoherentSignature.Structure.hom_ext fun s => GenArrow.comp_map f g s

end GenArrows

/-! ### Faithfulness and fullness -/

section GenEquivalence

variable {T : Theory}

instance internalizeGen_faithful : (internalizeGen p T).Faithful where
  map_injective {M N} := by
    rintro ⟨f⟩ ⟨g⟩ h
    exact Quotient.sound (funext fun s =>
      congrArg (fun k => CoherentSignature.Structure.Hom.map k s) h)

/-- The two endpoints of context evidence are identified by the context cover. -/
theorem genCover_left_right {S : Type} (sorts : S → GenSort.{u, v} p) (Γ : List S) :
    Assembly.quotientMap (genLeft sorts Γ) ≫ genCover sorts Γ =
      Assembly.quotientMap (genRight sorts Γ) ≫ genCover sorts Γ :=
  (genCover_eq_iff sorts Γ _ _).mpr ⟨𝟙 _, Category.id_comp _, Category.id_comp _⟩

/-- Fullness: an internal homomorphism lifts on the carrier covers. Extensionality and
operation preservation are effectiveness of the quotients, relation preservation lifts on the
premise proof covers (Corollary 25.4), and semidecidable preservation is support inclusion
(Lemma 4.12). -/
theorem exists_genArrow_of_hom {M N : GenModel.{u, v} p T}
    (h : Structure.Hom M.toModel.toStructure N.toModel.toStructure) :
    ∃ f : GenArrow M N, ∀ s, f.map s = h.map s := by
  have hlift : ∀ s, ∃ n : (M.sorts s).names ⟶ (N.sorts s).names,
      (M.sorts s).eq.projection ≫ h.map s =
        Assembly.quotientMap n ≫ (N.sorts s).eq.projection := by
    intro s
    obtain ⟨l, hl⟩ := regularProjective_quotientObject (M.sorts s).names
      (N.sorts s).eq.projection ((M.sorts s).eq.projection ≫ h.map s)
    obtain ⟨n, rfl⟩ := Assembly.embedding_full l
    exact ⟨n, hl.symm⟩
  choose name hname using hlift
  have hcov := fun Γ => genCover_ctxMap name h.map hname Γ
  have hext : ∀ s, ∃ t : (M.sorts s).eq.obj ⟶ (N.sorts s).eq.obj,
      t ≫ (N.sorts s).eq.left = (M.sorts s).eq.left ≫ name s ∧
        t ≫ (N.sorts s).eq.right = (M.sorts s).eq.right ≫ name s := by
    intro s
    refine ((N.sorts s).eq.projection_eq_iff _ _).mp ?_
    rw [quotientMap_comp, quotientMap_comp, Category.assoc, Category.assoc, ← hname,
      ← Category.assoc, ← Category.assoc, (M.sorts s).eq.left_projection]
  have hop : ∀ ω, ∃ t : genNames M.sorts (T.opArity ω) ⟶ (N.sorts (T.opSort ω)).eq.obj,
      t ≫ (N.sorts (T.opSort ω)).eq.left = M.opName ω ≫ name (T.opSort ω) ∧
        t ≫ (N.sorts (T.opSort ω)).eq.right = genNameMap name (T.opArity ω) ≫ N.opName ω := by
    intro ω
    have hop : M.op ω ≫ h.map _ = ctxMap h.map _ ≫ N.op ω := h.op ω
    refine ((N.sorts _).eq.projection_eq_iff _ _).mp ?_
    rw [quotientMap_comp, quotientMap_comp, Category.assoc, Category.assoc, ← hname,
      ← N.cover_op, ← Category.assoc, ← M.cover_op, Category.assoc, hop, ← Category.assoc,
      hcov, Category.assoc]
  have hrel : ∀ R, ∃ t : M.relNames R ⟶ N.relNames R,
      t ≫ N.relEndpoint R = M.relEndpoint R ≫ genNameMap name _ := by
    intro R
    obtain ⟨t, ht⟩ := ((M.relCover R).le_iff ((N.relCover R).substitute (ctxMap h.map _)
      (genNameMap name _) (hcov _).symm)).mp (h.rel R)
    refine ⟨t ≫ Assembly.fiberSnd _ _, ?_⟩
    change t ≫ Assembly.fiberSnd (genNameMap name _) (N.relEndpoint R) ≫ N.relEndpoint R = _
    rw [← Assembly.fiber_condition, ← Category.assoc]
    exact congrArg (· ≫ genNameMap name _) ht
  choose relProof hrelProof using hrel
  refine ⟨⟨name, hext, hop, relProof, hrelProof, fun R w hw => ?_⟩, fun s => ?_⟩
  · have hle : streamClassifier (M.posStream R) ≤
        streamClassifier (genNameMap name _ ≫ N.posStream R) := by
      rw [← M.pullback_pos, streamClassifier_comp, ← N.pullback_pos, ← Subobject.pullback_comp,
        ← hcov, Subobject.pullback_comp]
      exact (Subobject.pullback _).monotone (h.pos R)
    exact (support_order _ _).mp hle hw
  · rw [← cancel_epi (M.sorts s).eq.projection, GenArrow.quotient_map, hname]

instance internalizeGen_full : (internalizeGen p T).Full where
  map_surjective {M N} h := by
    obtain ⟨f, hf⟩ := exists_genArrow_of_hom h
    exact ⟨⟦f⟧, CoherentSignature.Structure.hom_ext hf⟩

end GenEquivalence

/-! ### Essential surjectivity -/

section GenExternalize

/-- §26.2: a projective carrier cover has a partitioned equality proof cover presenting its
kernel pair. Reflexivity, symmetry and transitivity are tracked lifts of the kernel-pair
operations through the projective cover of the kernel pair. -/
theorem exists_kernelCover {X : RealizabilityObject.{u, max u v} p} (c : CoverOf X) :
    ∃ E : EqualityCover c.names,
      Assembly.quotientMap E.left ≫ c.cover = Assembly.quotientMap E.right ≫ c.cover ∧
      ∀ {W : Assembly.{u, max u v} p} [Assembly.IsPartitioned W] (a b : W ⟶ c.names),
        Assembly.quotientMap a ≫ c.cover = Assembly.quotientMap b ≫ c.cover →
          ∃ t : W ⟶ E.obj, t ≫ E.left = a ∧ t ≫ E.right = b := by
  obtain ⟨d⟩ := CoverOf.nonempty (pullback c.cover c.cover)
  obtain ⟨l, hl⟩ := Assembly.embedding_full (d.cover ≫ pullback.fst c.cover c.cover)
  obtain ⟨r, hr⟩ := Assembly.embedding_full (d.cover ≫ pullback.snd c.cover c.cover)
  have lift : ∀ {W : Assembly.{u, max u v} p} [Assembly.IsPartitioned W] (a b : W ⟶ c.names),
      Assembly.quotientMap a ≫ c.cover = Assembly.quotientMap b ≫ c.cover →
        ∃ t : W ⟶ d.names, t ≫ l = a ∧ t ≫ r = b := by
    intro W _ a b h
    obtain ⟨g, hg⟩ := regularProjective_quotientObject W d.cover (pullback.lift _ _ h)
    obtain ⟨t, rfl⟩ := Assembly.embedding_full g
    refine ⟨t, Assembly.embedding.map_injective ?_, Assembly.embedding.map_injective ?_⟩
    · change Assembly.quotientMap (t ≫ l) = Assembly.quotientMap a
      rw [quotientMap_comp, hl, ← Category.assoc, hg, pullback.lift_fst]
    · change Assembly.quotientMap (t ≫ r) = Assembly.quotientMap b
      rw [quotientMap_comp, hr, ← Category.assoc, hg, pullback.lift_snd]
  have hlr : Assembly.quotientMap l ≫ c.cover = Assembly.quotientMap r ≫ c.cover := by
    rw [hl, hr, Category.assoc, Category.assoc, pullback.condition]
  obtain ⟨refl, hrefl₁, hrefl₂⟩ := lift (𝟙 c.names) (𝟙 c.names) rfl
  obtain ⟨symm, hsymm₁, hsymm₂⟩ := lift r l hlr.symm
  have htrans : Assembly.quotientMap (Assembly.fiberFst r l ≫ l) ≫ c.cover =
      Assembly.quotientMap (Assembly.fiberSnd r l ≫ r) ≫ c.cover := by
    rw [quotientMap_comp, quotientMap_comp, Category.assoc, Category.assoc, hlr,
      ← Category.assoc, ← quotientMap_comp, Assembly.fiber_condition, quotientMap_comp,
      Category.assoc, hlr]
  obtain ⟨trans, htrans₁, htrans₂⟩ := lift _ _ htrans
  exact ⟨⟨d.names, l, r, refl, hrefl₁, hrefl₂, symm, hsymm₁, hsymm₂, trans, htrans₁, htrans₂⟩,
    hlr, lift⟩

/-- An equality proof cover presenting the kernel pair of a carrier cover has the carrier as
its effective quotient. -/
theorem EqualityCover.nonempty_iso {X : RealizabilityObject.{u, max u v} p} (c : CoverOf X)
    (E : EqualityCover c.names)
    (h₁ : Assembly.quotientMap E.left ≫ c.cover = Assembly.quotientMap E.right ≫ c.cover)
    (h₂ : ∀ {W : Assembly.{u, max u v} p} [Assembly.IsPartitioned W] (a b : W ⟶ c.names),
        Assembly.quotientMap a ≫ c.cover = Assembly.quotientMap b ≫ c.cover →
          ∃ t : W ⟶ E.obj, t ≫ E.left = a ∧ t ≫ E.right = b) :
    Nonempty (E.quotient ≅ X) := by
  obtain ⟨d, hd⟩ := E.exists_desc c.cover h₁
  have : IsRegularEpi (E.projection ≫ d) := by rw [hd]; infer_instance
  have : IsRegularEpi d := isRegularEpi_of_comp E.projection d
  have : Mono d := ⟨fun {K} a b hab => by
    obtain ⟨c'⟩ := CoverOf.nonempty K
    obtain ⟨ga, hga⟩ := regularProjective_quotientObject c'.names E.projection (c'.cover ≫ a)
    obtain ⟨gb, hgb⟩ := regularProjective_quotientObject c'.names E.projection (c'.cover ≫ b)
    obtain ⟨a', rfl⟩ := Assembly.embedding_full ga
    obtain ⟨b', rfl⟩ := Assembly.embedding_full gb
    obtain ⟨t, rfl, rfl⟩ := h₂ a' b' (by
      rw [← hd, ← Category.assoc, hga, ← Category.assoc, hgb, Category.assoc, Category.assoc,
        hab])
    rw [← cancel_epi c'.cover, ← hga, ← hgb]
    exact (E.projection_eq_iff _ _).mpr ⟨t, rfl, rfl⟩⟩
  have := isIso_of_mono_of_strongEpi d
  exact ⟨asIso d⟩

/-- Every carrier is presented: a partitioned carrier cover with a partitioned equality proof
cover of its kernel pair. -/
theorem exists_genSort (X : RealizabilityObject.{u, max u v} p) :
    ∃ σ : GenSort.{u, v} p, Nonempty (σ.eq.quotient ≅ X) := by
  obtain ⟨c⟩ := CoverOf.nonempty X
  obtain ⟨E, h₁, h₂⟩ := exists_kernelCover c
  exact ⟨⟨c.names, E⟩, E.nonempty_iso c h₁ @h₂⟩

/-- Proof covers over a presented context have tracked equality transport. -/
theorem ProofCover.exists_genTransport {S : Type} (sorts : S → GenSort.{u, v} p) {Γ : List S}
    {R : Subobject (ctx (genCarrier sorts) Γ)} (N : ProofCover (genCover sorts Γ) R) :
    ∃ tr : Assembly.fiber N.endpoint (genLeft sorts Γ) ⟶ N.obj,
      tr ≫ N.endpoint = Assembly.fiberSnd _ _ ≫ genRight sorts Γ := by
  have := N.partitioned
  have key : Assembly.quotientMap (Assembly.fiberSnd N.endpoint (genLeft sorts Γ) ≫
      genRight sorts Γ) ≫ genCover sorts Γ =
        Assembly.quotientMap (Assembly.fiberFst N.endpoint (genLeft sorts Γ)) ≫
          Assembly.quotientMap N.endpoint ≫ genCover sorts Γ := by
    rw [quotientMap_comp, Category.assoc, ← genCover_left_right, ← Category.assoc,
      ← quotientMap_comp, ← Assembly.fiber_condition, quotientMap_comp, Category.assoc]
  refine (image_le_iff_exists_map _ _).mp ?_
  rw [N.image_eq, imageSubobject_le_iff_top_le, ← Subobject.pullback_comp, key,
    Subobject.pullback_comp, Subobject.pullback_comp, ← N.image_eq,
    ← Subobject.pullback_top (Assembly.quotientMap (Assembly.fiberFst _ _))]
  exact (Subobject.pullback _).monotone (top_le_pullback_imageSubobject _)

/-- A stream classifying a pulled-back relation is saturated along context evidence. -/
theorem hit_saturated_gen {S : Type} (sorts : S → GenSort.{u, v} p) {Γ : List S}
    (θ : genNames sorts Γ ⟶ streams.{u, v} p) (R : Subobject (ctx (genCarrier sorts) Γ))
    (h : streamClassifier θ = (Subobject.pullback (genCover sorts Γ)).obj R)
    (w : genEq sorts Γ) (hw : genLeft sorts Γ w ∈ Hit θ) : genRight sorts Γ w ∈ Hit θ := by
  have hle : streamClassifier (genLeft sorts Γ ≫ θ) ≤
      streamClassifier (genRight sorts Γ ≫ θ) := by
    rw [streamClassifier_comp, streamClassifier_comp, h, ← Subobject.pullback_comp,
      ← Subobject.pullback_comp, genCover_left_right]
  exact (support_order _ _).mp hle (show w ∈ Hit (genLeft sorts Γ ≫ θ) from hw)

variable {T : Theory} (sorts : T.Sorts → GenSort.{u, v} p) (K : InternalModel.{u, v} p T)
  (e : ∀ s, genCarrier sorts s ≅ K.carrier s)

theorem exists_genOpName (ω : T.Op) :
    ∃ n : genNames sorts (T.opArity ω) ⟶ (sorts (T.opSort ω)).names,
      Assembly.quotientMap n ≫ (sorts (T.opSort ω)).eq.projection =
        genCover sorts _ ≫ (K.transport e).op ω := by
  obtain ⟨l, hl⟩ := regularProjective_quotientObject (genNames sorts _)
    (sorts (T.opSort ω)).eq.projection (genCover sorts _ ≫ (K.transport e).op ω)
  obtain ⟨n, rfl⟩ := Assembly.embedding_full l
  exact ⟨n, hl⟩

theorem genOp_ext (ω : T.Op) :
    ∃ t : genEq sorts (T.opArity ω) ⟶ (sorts (T.opSort ω)).eq.obj,
      t ≫ (sorts (T.opSort ω)).eq.left =
          genLeft sorts _ ≫ (exists_genOpName sorts K e ω).choose ∧
        t ≫ (sorts (T.opSort ω)).eq.right =
          genRight sorts _ ≫ (exists_genOpName sorts K e ω).choose := by
  refine ((sorts _).eq.projection_eq_iff _ _).mp ?_
  rw [quotientMap_comp, quotientMap_comp, Category.assoc, Category.assoc,
    (exists_genOpName sorts K e ω).choose_spec, ← Category.assoc, ← Category.assoc,
    genCover_left_right]

/-- The selected proof cover of a pulled-back ordinary relation. -/
def genRelCoverOf (R : T.Rel) :
    ProofCover (genCover sorts (T.relArity R)) ((K.transport e).rel R) :=
  (ProofCover.nonempty _ _).some

theorem exists_genPosStream (R : T.PosRel) :
    ∃ θ : genNames sorts (T.posArity R) ⟶ streams.{u, v} p,
      streamClassifier θ = (Subobject.pullback (genCover sorts _)).obj ((K.transport e).pos R) :=
  exists_stream_of_semidecidable _ (semidecidable_pullback _ ((K.transport e).pos_admissible R))

/-- The general external data of an internal model on presented carriers: operations lifted
on the projective product of the source covers, projective proof covers of the ordinary
relations with their equality transport, classifiers lifted to streams, and witnessed search
(Lemma 26.3) for the overt sorts. -/
def genData : GenData.{u, v} p T where
  sorts := sorts
  opName ω := (exists_genOpName sorts K e ω).choose
  op_ext ω := genOp_ext sorts K e ω
  relNames R := (genRelCoverOf sorts K e R).obj
  relNames_partitioned R := (genRelCoverOf sorts K e R).partitioned
  relEndpoint R := (genRelCoverOf sorts K e R).endpoint
  relTransport R := (ProofCover.exists_genTransport sorts (genRelCoverOf sorts K e R)).choose
  relTransport_endpoint R :=
    (ProofCover.exists_genTransport sorts (genRelCoverOf sorts K e R)).choose_spec
  posStream R := (exists_genPosStream sorts K e R).choose
  pos_saturated R := hit_saturated_gen sorts _ _ (exists_genPosStream sorts K e R).choose_spec
  search s hs := (WitnessedSearch.nonempty_of_overt (sorts s) ((K.transport e).overt s hs)).some

theorem genData_toStructure : (genData sorts K e).toStructure = (K.transport e).toStructure := by
  have hop : (genData sorts K e).op = (K.transport e).op := funext fun ω => by
    rw [← cancel_epi (genCover sorts _)]
    exact ((genData sorts K e).cover_op ω).trans (exists_genOpName sorts K e ω).choose_spec
  have hrel : (genData sorts K e).rel = (K.transport e).rel := funext fun R => by
    change imageSubobject (Assembly.quotientMap (genRelCoverOf sorts K e R).endpoint ≫
      genCover sorts _) = _
    rw [← exists_imageSubobject, (genRelCoverOf sorts K e R).image_eq, exists_pullback_cover]
  have hpos : (genData sorts K e).pos = (K.transport e).pos := funext fun R => by
    change (Subobject.«exists» (genCover sorts _)).obj
      (streamClassifier (exists_genPosStream sorts K e R).choose) = _
    rw [(exists_genPosStream sorts K e R).choose_spec, exists_pullback_cover]
  change Structure.mk _ (genData sorts K e).op (genData sorts K e).rel (genData sorts K e).pos =
    Structure.mk _ (K.transport e).op (K.transport e).rel (K.transport e).pos
  rw [hop, hrel, hpos]
  rfl

theorem exists_genAxiomProof (a : T.Axiom) :
    ∃ t : ((genData sorts K e).proofCover (T.premise a)).obj ⟶
        ((genData sorts K e).proofCover (T.conclusion a)).obj,
      t ≫ ((genData sorts K e).proofCover (T.conclusion a)).endpoint =
        ((genData sorts K e).proofCover (T.premise a)).endpoint := by
  refine (((genData sorts K e).proofCover (T.premise a)).le_iff
    ((genData sorts K e).proofCover (T.conclusion a))).mp ?_
  have hv := (K.transport e).valid a
  rw [← genData_toStructure] at hv
  exact hv

/-- The general external model of an internal model on presented carriers. The axiom
transformations are extracted from validity by Corollary 25.4. -/
def genModel : GenModel.{u, v} p T where
  toGenData := genData sorts K e
  axiomProof a := (exists_genAxiomProof sorts K e a).choose
  axiomProof_endpoint a := (exists_genAxiomProof sorts K e a).choose_spec

/-- The externalized model internalizes back to the given model. -/
def genModelIso : (genModel sorts K e).toModel ≅ K :=
  modelIsoOfEq (genData_toStructure sorts K e) ≪≫ K.transportIso e

/-- Every internal model is the internalization of a general external model: present every
carrier by a partitioned cover and an equality proof cover of its kernel pair. -/
theorem exists_genModel (K : InternalModel.{u, v} p T) :
    ∃ M : GenModel.{u, v} p T, Nonempty (M.toModel ≅ K) := by
  choose σ hσ using fun s => exists_genSort (K.carrier s)
  exact ⟨genModel σ K (fun s => (hσ s).some), ⟨genModelIso σ K _⟩⟩

end GenExternalize

instance internalizeGen_essSurj {T : Theory} : (internalizeGen p T).EssSurj where
  mem_essImage K := by
    obtain ⟨M, ⟨i⟩⟩ := exists_genModel K
    exact ⟨M, ⟨i⟩⟩

/-- **Theorem 26.4** (General relative presentation theorem). Internalization is an
equivalence between general external models (partitioned carrier presentations with
equality proof covers, relation proof covers with equality transport, tracked operations,
saturated finite-hit streams, witnessed search and tracked axiom transformations, modulo
equality of interpreted carrier maps) and all internal models. -/
instance internalizeGen_isEquivalence {T : Theory} : (internalizeGen p T).IsEquivalence where

end EffectiveDomainTheory.Relative
