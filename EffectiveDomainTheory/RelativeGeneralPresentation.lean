import EffectiveDomainTheory.RelativePresentationTheorem
import EffectiveDomainTheory.RelativePartialMaps
import EffectiveTopos.ExactCompletion.Exact

/-!
# The general relative presentation theorem (Part I, §5.4.2: Theorem 5.16)

For an arbitrary carrier `X` choose a partitioned cover `q_X : P_X ↠ X` and a partitioned proof
cover `E_X ↠ P_X ×_X P_X`. Equality evidence keeps both endpoints and a proof name.
Reflexivity, symmetry and transitivity are tracked lifts of the kernel-pair operations
(`EqualityCover`).

Conversely such equality data on a partitioned carrier define an equivalence relation by
regular image (`EqualityCover.image`, `EqualityCover.rel`), and exactness supplies its quotient
(`EqualityCover.quotient`, `EqualityCover.projection`). The quotient is effective: two names
are identified exactly when tracked equality evidence joins them
(`EqualityCover.projection_eq_iff`).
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
open PositiveGeometric (Signature Theory Var ctx ctxMap tuple Structure Model)

variable {A : Type u} {p : RelativePCA A}

/-! ### Equality proof covers -/

/-- A partitioned equality proof cover on partitioned names `P` (§5.4.2). Equality evidence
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

end EffectiveDomainTheory.Relative
