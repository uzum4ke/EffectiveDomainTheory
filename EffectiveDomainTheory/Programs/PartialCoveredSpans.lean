import EffectiveDomainTheory.Programs.CoveredSpans
import EffectiveDomainTheory.Semidecidability.Restriction

/-!
# Exact partial maps by covered spans (Theorem 38.5)

Fix a dominance `Σ` with partial-map classifiers `L` on a regular category. For name presentations
`q : C ↠ X` and `r : D ↠ Y` a **partial covered span** is a span `C ←p− R −h→ D` such that

* the source image `A = im(p) ↪ C` is `Σ`-classified,
* `A` is saturated under the kernel pair `C ×_X C ⇉ C`,
* `r ∘ h` equalizes the kernel pair of `q ∘ p`.

Unlike `CoveredSpan`, the leg `p` need not be epic.

* `PartialSpan.denote`: the descended partial map `X ⇀ Y`. On names, `A` is the domain and the
  value is `r ∘ h` descended along `R ↠ A` (`onNames`). The classifying map of this partial map is
  constant on the kernel pair of `q` and descends along `q`.
* `Represents p h F`: the span `(p, h)` computes the partial map `F`. Its outputs are values of `F`,
  and wherever `F` is defined the span has a local witness. A span represents exactly its
  denotation (`denote_eq_of_represents`). Its source image is then the exact pulled-back domain
  `q*(dom F)` (`Represents.image_eq`, `image_eq_domain`).
* `Agree`: equal source images, and interpreted outputs that agree on `R ×_C R'`. Two spans agree
  exactly when they have the same partial denotation (`agree_iff`).
* `comp`: pullback over the middle name object (`denote_comp`). `id` is `(𝟙, 𝟙)`, and `bar`
  is `(p, p)`, which denotes the restriction idempotent (`denote_bar`).
* `canonical F`: the canonical representative on the actual domain. Put `A = C ×_X U`, the
  pullback of the domain of `F` along `q`, and take `R = A ×_Y D`.
* `PCovPres hD L`: the category of classes. `den : PCovPres hD L ⥤ PartialCategory hD L` is an
  equivalence (`den_isEquivalence`), and `restriction` is a restriction structure that `den`
  preserves (`den_bar`). This is **Theorem 38.5**.
* `ofCovered`, `totalFunctor`: a covered span of `CoveredSpans` is a partial span with total
  domain. The total quotient of Theorem 38.4 is recovered as the total part (`totalFunctorDenIso`,
  `eq_totalFunctor_of_den`), and substitution of a total map is composition with its class
  (`canonical_subst`).

No section of a name cover and no projectivity is used.
-/

noncomputable section

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open EffectiveTopos.Partiality (Admissible IsDominance admissible_pullback)
open IndexedLogic InternalLogic
open PartialMapClassifier (bind bind_value unit_bind bind_unit restrictToDomain
  restrict_value)

variable {C : Type u} [Category.{v} C] [Regular C] {Ω : C}
variable {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}

variable (ρ σ) in
/-- **Theorem 38.5.** A partial covered span from `P` to `Q`. -/
structure PartialSpan (P Q : Pres C) where
  /-- The refined object of source names. -/
  apex : C
  /-- The source leg, not necessarily epic. -/
  leg : apex ⟶ P.names
  /-- The output names. -/
  out : apex ⟶ Q.names
  /-- The source image is `Σ`-classified. -/
  admissible : Admissible ρ σ (imageSubobject leg)
  /-- The source image is saturated under the kernel pair of `P.cover`. -/
  saturated : pull (pullback.fst P.cover P.cover) (imageSubobject leg) =
    pull (pullback.snd P.cover P.cover) (imageSubobject leg)
  /-- The interpreted output is constant on the kernel pair of the interpreted source. -/
  descends : pullback.fst (leg ≫ P.cover) (leg ≫ P.cover) ≫ out ≫ Q.cover =
    pullback.snd (leg ≫ P.cover) (leg ≫ P.cover) ≫ out ≫ Q.cover

namespace PartialSpan

variable {P Q R : Pres C}

/-- Membership in an image is local existence of a preimage. -/
theorem factors_image {X Y T : C} (f : X ⟶ Y) (x : T ⟶ Y) :
    (imageSubobject f).Factors x ↔ Locally T (fun _ e => ∃ a : _ ⟶ X, a ≫ f = e ≫ x) := by
  have h : (Subobject.«exists» f).obj ⊤ = imageSubobject f := by
    rw [Subobject.top_eq_id, Subobject.exists_mk_eq_imageSubobject, Category.id_comp]
  rw [← h, holds_exists]
  exact ⟨fun h => h.map fun _ _ ⟨a, ha, _⟩ => ⟨a, ha⟩,
    fun h => h.map fun _ _ ⟨a, ha⟩ => ⟨a, ha, holds_top _⟩⟩

/-- A subobject pulled back along `q` is saturated under the kernel pair of `q`. -/
theorem pull_saturated {N X : C} (q : N ⟶ X) (D : Subobject X) :
    pull (pullback.fst q q) (pull q D) = pull (pullback.snd q q) (pull q D) := by
  change (Subobject.pullback _).obj ((Subobject.pullback q).obj D) =
    (Subobject.pullback _).obj ((Subobject.pullback q).obj D)
  rw [← Subobject.pullback_comp, ← Subobject.pullback_comp, pullback.condition]

/-- Saturation, elementwise. -/
theorem factors_of_saturated {N X T : C} {q : N ⟶ X} {K : Subobject N}
    (hK : pull (pullback.fst q q) K = pull (pullback.snd q q) K) {c c' : T ⟶ N}
    (h : c ≫ q = c' ≫ q) (hc : K.Factors c) : K.Factors c' := by
  have k : (pull (pullback.fst q q) K).Factors (pullback.lift c c' h) := by
    rw [holds_pull, pullback.lift_fst]
    exact hc
  rw [hK, holds_pull, pullback.lift_snd] at k
  exact k

/-- Kernel-pair descent, elementwise. -/
theorem descends_elem (s : PartialSpan ρ σ P Q) {T : C} (a b : T ⟶ s.apex)
    (h : a ≫ s.leg ≫ P.cover = b ≫ s.leg ≫ P.cover) :
    a ≫ s.out ≫ Q.cover = b ≫ s.out ≫ Q.cover := by
  have k := congrArg (pullback.lift (f := s.leg ≫ P.cover) (g := s.leg ≫ P.cover) a b h ≫ ·)
    s.descends
  simpa only [pullback.lift_fst_assoc, pullback.lift_snd_assoc] using k

/-! ## Denotation -/

/-- The corestriction of the leg to its image. -/
def toImage (s : PartialSpan ρ σ P Q) : s.apex ⟶ (imageSubobject s.leg : C) :=
  factorThruImageSubobject s.leg

instance (s : PartialSpan ρ σ P Q) : IsRegularEpi s.toImage := by
  unfold toImage factorThruImageSubobject
  infer_instance

@[reassoc (attr := simp)]
theorem toImage_arrow (s : PartialSpan ρ σ P Q) :
    s.toImage ≫ (imageSubobject s.leg).arrow = s.leg :=
  imageSubobject_arrow_comp s.leg

theorem toImage_kernel (s : PartialSpan ρ σ P Q) :
    pullback.fst s.toImage s.toImage ≫ s.out ≫ Q.cover =
      pullback.snd s.toImage s.toImage ≫ s.out ≫ Q.cover := by
  refine s.descends_elem _ _ ?_
  calc pullback.fst s.toImage s.toImage ≫ s.leg ≫ P.cover
      = pullback.fst s.toImage s.toImage ≫ s.toImage ≫ (imageSubobject s.leg).arrow ≫
          P.cover := by rw [toImage_arrow_assoc]
    _ = pullback.snd s.toImage s.toImage ≫ s.toImage ≫ (imageSubobject s.leg).arrow ≫
          P.cover := by rw [pullback.condition_assoc]
    _ = pullback.snd s.toImage s.toImage ≫ s.leg ≫ P.cover := by rw [toImage_arrow_assoc]

/-- The value on the source image: the descent of `r ∘ h` along `R ↠ A`. -/
def imageValue (s : PartialSpan ρ σ P Q) : (imageSubobject s.leg : C) ⟶ Q.base :=
  ((InternalLogic.descends_iff s.toImage (s.out ≫ Q.cover)).mpr s.toImage_kernel).exists.choose

@[reassoc]
theorem toImage_imageValue (s : PartialSpan ρ σ P Q) :
    s.toImage ≫ s.imageValue = s.out ≫ Q.cover :=
  ((InternalLogic.descends_iff s.toImage (s.out ≫ Q.cover)).mpr s.toImage_kernel).exists.choose_spec

/-- Points of the image with the same denotation have the same value. -/
theorem imageValue_eq (s : PartialSpan ρ σ P Q) {T : C} (w w' : T ⟶ (imageSubobject s.leg : C))
    (h : w ≫ (imageSubobject s.leg).arrow ≫ P.cover = w' ≫ (imageSubobject s.leg).arrow ≫ P.cover) :
    w ≫ s.imageValue = w' ≫ s.imageValue := by
  let r₁ := localRepresentative s.toImage w
  have := r₁.isRegularEpi
  let r₂ := localRepresentative s.toImage (r₁.cover ≫ w')
  have := r₂.isRegularEpi
  have k := s.descends_elem (r₂.cover ≫ r₁.representative) r₂.representative (by
    rw [Category.assoc, ← toImage_arrow_assoc, reassoc_of% r₁.comm, reassoc_of% r₂.comm]
    simp only [h])
  rw [Category.assoc, ← toImage_imageValue, reassoc_of% r₁.comm, reassoc_of% r₂.comm] at k
  exact (cancel_epi (r₂.cover ≫ r₁.cover)).mp (by simpa only [Category.assoc] using k)

variable (L : ∀ A : C, PartialMapClassifier ρ σ A)

/-- The partial map on names: domain the source image, value `imageValue`. -/
def onNames (s : PartialSpan ρ σ P Q) : P.names ⟶ (L Q.base).obj :=
  (L Q.base).name (imageSubobject s.leg).arrow s.imageValue
    (by rw [Subobject.mk_arrow]; exact s.admissible)

theorem onNames_pullback (s : PartialSpan ρ σ P Q) :
    IsPullback s.imageValue (imageSubobject s.leg).arrow (L Q.base).defined (s.onNames L) :=
  (L Q.base).name_pullback ..

theorem onNames_value (s : PartialSpan ρ σ P Q) {T : C} (c : T ⟶ P.names) (y : T ⟶ Q.base) :
    c ≫ s.onNames L = y ≫ (L Q.base).defined ↔
      ∃ w : T ⟶ (imageSubobject s.leg : C), w ≫ (imageSubobject s.leg).arrow = c ∧
        w ≫ s.imageValue = y :=
  (L Q.base).value_iff (s.onNames_pullback L) c y

private theorem onNames_transfer (s : PartialSpan ρ σ P Q) {T : C} {c c' : T ⟶ P.names}
    (h : c ≫ P.cover = c' ≫ P.cover) (y : T ⟶ Q.base) :
    c ≫ s.onNames L = y ≫ (L Q.base).defined → c' ≫ s.onNames L = y ≫ (L Q.base).defined := by
  rw [onNames_value, onNames_value]
  rintro ⟨w, rfl, rfl⟩
  have hc' : (imageSubobject s.leg).Factors c' :=
    factors_of_saturated s.saturated h ((factors_iff_arrow _ _).mpr ⟨w, rfl⟩)
  refine ⟨(imageSubobject s.leg).factorThru c' hc', Subobject.factorThru_arrow _ _ _, ?_⟩
  refine s.imageValue_eq _ _ ?_
  rw [Subobject.factorThru_arrow_assoc, ← h, Category.assoc]

/-- The partial map on names is constant on the kernel pair of the source cover. -/
theorem onNames_kernel (s : PartialSpan ρ σ P Q) :
    pullback.fst P.cover P.cover ≫ s.onNames L = pullback.snd P.cover P.cover ≫ s.onNames L := by
  refine (L Q.base).hom_ext fun {T} x y => ?_
  have h : (x ≫ pullback.fst P.cover P.cover) ≫ P.cover =
      (x ≫ pullback.snd P.cover P.cover) ≫ P.cover := by
    rw [Category.assoc, pullback.condition, Category.assoc]
  rw [← Category.assoc, ← Category.assoc]
  exact ⟨s.onNames_transfer L h y, s.onNames_transfer L h.symm y⟩

/-- **Theorem 38.5.** The denotation of a partial covered span: the descent of `onNames` along the
source cover. -/
def denote (s : PartialSpan ρ σ P Q) : P.base ⟶ (L Q.base).obj :=
  ((InternalLogic.descends_iff P.cover (s.onNames L)).mpr (s.onNames_kernel L)).exists.choose

@[reassoc]
theorem cover_denote (s : PartialSpan ρ σ P Q) : P.cover ≫ s.denote L = s.onNames L :=
  ((InternalLogic.descends_iff P.cover (s.onNames L)).mpr (s.onNames_kernel L)).exists.choose_spec

/-! ## Representation of partial maps -/

variable {L} in
/-- The span `(p, h)` represents the partial map `F`: its interpreted outputs are values of `F`,
and wherever `F` is defined the span has a local witness. -/
structure Represents {A : C} (p : A ⟶ P.names) (h : A ⟶ Q.names)
    (F : P.base ⟶ (L Q.base).obj) : Prop where
  value : p ≫ P.cover ≫ F = h ≫ Q.cover ≫ (L Q.base).defined
  cover : ∀ ⦃T : C⦄ (c : T ⟶ P.names) (y : T ⟶ Q.base),
    (c ≫ P.cover) ≫ F = y ≫ (L Q.base).defined → Locally T (fun _ e => ∃ a : _ ⟶ A, a ≫ p = e ≫ c)

namespace Represents

variable {L} {A : C} {p : A ⟶ P.names} {h : A ⟶ Q.names} {F : P.base ⟶ (L Q.base).obj}

/-- The source image is the pulled-back domain. -/
theorem image_eq (hF : Represents p h F) : imageSubobject p = pull P.cover (domainOf L F) := by
  refine eq_of_holds fun T c => ?_
  rw [factors_image, holds_pull, factors_domainOf]
  constructor
  · rintro ⟨S, e, he, a, ha⟩
    have k : (pull P.cover (domainOf L F)).Factors (e ≫ c) := by
      rw [holds_pull, factors_domainOf]
      refine ⟨a ≫ h ≫ Q.cover, ?_⟩
      simp only [Category.assoc]
      rw [← reassoc_of% ha, hF.value]
    have k := holds_of_cover e k
    rw [holds_pull, factors_domainOf] at k
    exact k
  · rintro ⟨y, hy⟩
    exact hF.cover c y hy

theorem admissible (hF : Represents p h F) : Admissible ρ σ (imageSubobject p) := by
  rw [hF.image_eq]
  exact admissible_pullback ρ σ _ (domainOf_admissible L F)

theorem saturated (hF : Represents p h F) :
    pull (pullback.fst P.cover P.cover) (imageSubobject p) =
      pull (pullback.snd P.cover P.cover) (imageSubobject p) := by
  rw [hF.image_eq]
  exact pull_saturated _ _

theorem descends (hF : Represents p h F) :
    pullback.fst (p ≫ P.cover) (p ≫ P.cover) ≫ h ≫ Q.cover =
      pullback.snd (p ≫ P.cover) (p ≫ P.cover) ≫ h ≫ Q.cover := by
  refine (cancel_mono (L Q.base).defined).mp ?_
  simp only [Category.assoc, ← hF.value]
  rw [reassoc_of% (pullback.condition (f := p ≫ P.cover) (g := p ≫ P.cover))]

/-- A span determines the partial map it represents. -/
theorem unique {G : P.base ⟶ (L Q.base).obj} (hF : Represents p h F) (hG : Represents p h G) :
    F = G := by
  have side : ∀ {F G : P.base ⟶ (L Q.base).obj}, Represents p h F → Represents p h G →
      ∀ ⦃T : C⦄ (x : T ⟶ P.names) (y : T ⟶ Q.base),
        x ≫ P.cover ≫ F = y ≫ (L Q.base).defined → x ≫ P.cover ≫ G = y ≫ (L Q.base).defined := by
    intro F G hF hG T x y hx
    obtain ⟨S, e, he, a, ha⟩ := hF.cover x y (by rw [Category.assoc]; exact hx)
    refine (cancel_epi e).mp ?_
    have k₁ : e ≫ x ≫ P.cover ≫ F = a ≫ h ≫ Q.cover ≫ (L Q.base).defined := by
      rw [← hF.value, reassoc_of% ha]
    have k₂ : e ≫ x ≫ P.cover ≫ G = a ≫ h ≫ Q.cover ≫ (L Q.base).defined := by
      rw [← hG.value, reassoc_of% ha]
    rw [k₂, ← k₁, hx]
  refine (cancel_epi P.cover).mp ((L Q.base).hom_ext fun {T} x y => ?_)
  rw [← Category.assoc, ← Category.assoc]
  simp only [Category.assoc]
  exact ⟨side hF hG x y, side hG hF x y⟩

/-- Precomposing a representing span with a regular epimorphism. -/
theorem precomp (hF : Represents p h F) {A' : C} (e : A' ⟶ A) [IsRegularEpi e] :
    Represents (e ≫ p) (e ≫ h) F where
  value := by simp only [Category.assoc, hF.value]
  cover T c y hc := (hF.cover c y hc).bind fun S d ⟨a, ha⟩ => by
    let r := localRepresentative e a
    refine ⟨r.context, r.cover, r.isRegularEpi, r.representative, ?_⟩
    rw [Category.assoc, reassoc_of% r.comm, ha]

/-- Representation descends along an epimorphism of apexes. -/
theorem descend {A' : C} (e : A ⟶ A') [Epi e] {p' : A' ⟶ P.names} {h' : A' ⟶ Q.names}
    (hp : e ≫ p' = p) (hh : e ≫ h' = h) (hF : Represents p h F) : Represents p' h' F where
  value := (cancel_epi e).mp (by rw [reassoc_of% hp, hF.value, ← reassoc_of% hh])
  cover T c y hc := (hF.cover c y hc).map fun S d ⟨a, ha⟩ => ⟨a ≫ e, by rw [Category.assoc, hp, ha]⟩

end Represents

variable {L} in
/-- The partial covered span of a representing span. -/
def ofRepresents {A : C} (p : A ⟶ P.names) (h : A ⟶ Q.names) {F : P.base ⟶ (L Q.base).obj}
    (hF : Represents p h F) : PartialSpan ρ σ P Q where
  apex := A
  leg := p
  out := h
  admissible := hF.admissible
  saturated := hF.saturated
  descends := hF.descends

/-- A partial covered span represents its denotation. -/
theorem represents_denote (s : PartialSpan ρ σ P Q) : Represents s.leg s.out (s.denote L) where
  value := by
    rw [cover_denote, ← s.toImage_arrow, Category.assoc, ← (s.onNames_pullback L).w,
      toImage_imageValue_assoc]
  cover T c y hc := by
    rw [Category.assoc, cover_denote, onNames_value] at hc
    obtain ⟨w, hw, -⟩ := hc
    exact (factors_image s.leg c).mp ((factors_iff_arrow _ _).mpr ⟨w, hw⟩)

theorem denote_eq_of_represents (s : PartialSpan ρ σ P Q) {F : P.base ⟶ (L Q.base).obj}
    (hF : Represents s.leg s.out F) : s.denote L = F :=
  (s.represents_denote L).unique hF

theorem denote_ofRepresents {A : C} (p : A ⟶ P.names) (h : A ⟶ Q.names)
    {F : P.base ⟶ (L Q.base).obj} (hF : Represents p h F) :
    (ofRepresents (ρ := ρ) (σ := σ) p h hF).denote L = F :=
  denote_eq_of_represents L _ hF

/-- **Theorem 38.5**, exact domains: the source image of a span is the pullback along the source
cover of the domain of its denotation. -/
theorem image_eq_domain (s : PartialSpan ρ σ P Q) :
    imageSubobject s.leg = pull P.cover (domainOf L (s.denote L)) :=
  (s.represents_denote L).image_eq

/-! ## Agreement -/

/-- Two partial covered spans **agree** when their source images agree and their interpreted
outputs agree on `R ×_C R'`. -/
def Agree (s t : PartialSpan ρ σ P Q) : Prop :=
  imageSubobject s.leg = imageSubobject t.leg ∧
    pullback.fst s.leg t.leg ≫ s.out ≫ Q.cover = pullback.snd s.leg t.leg ≫ t.out ≫ Q.cover

/-- **Theorem 38.5.** Two spans agree exactly when they have the same partial denotation. -/
theorem agree_iff (s t : PartialSpan ρ σ P Q) : Agree s t ↔ s.denote L = t.denote L := by
  constructor
  · rintro ⟨hi, ho⟩
    refine (t.denote_eq_of_represents L ⟨?_, ?_⟩).symm
    · have hf : (imageSubobject s.leg).Factors t.leg := by
        rw [hi]
        exact (factors_iff_arrow _ _).mpr ⟨t.toImage, t.toImage_arrow⟩
      obtain ⟨S, e, he, a, ha⟩ := (factors_image s.leg t.leg).mp hf
      refine (cancel_epi e).mp ?_
      have k := congrArg (pullback.lift a e ha ≫ ·) ho
      simp only [pullback.lift_fst_assoc, pullback.lift_snd_assoc] at k
      rw [← reassoc_of% ha, (s.represents_denote L).value, reassoc_of% k]
    · intro T c y hc
      have hf : (imageSubobject s.leg).Factors c := by
        rw [s.image_eq_domain L, holds_pull, factors_domainOf]
        exact ⟨y, hc⟩
      rw [hi] at hf
      exact (factors_image t.leg c).mp hf
  · intro h
    refine ⟨by rw [s.image_eq_domain L, t.image_eq_domain L, h], ?_⟩
    refine (cancel_mono (L Q.base).defined).mp ?_
    simp only [Category.assoc]
    rw [← (s.represents_denote L).value, ← (t.represents_denote L).value, h,
      pullback.condition_assoc]

/-- Agreement is an equivalence relation. -/
def setoid (P Q : Pres C) : Setoid (PartialSpan ρ σ P Q) where
  r := Agree
  iseqv := by
    refine ⟨fun s => (agree_iff L s s).mpr rfl, fun h => (agree_iff L _ _).mpr ((agree_iff L _ _).mp
      h).symm, fun h k => (agree_iff L _ _).mpr (((agree_iff L _ _).mp h).trans
        ((agree_iff L _ _).mp k))⟩

/-! ## Composition, identities and restriction -/

variable (hD : IsDominance ρ σ)

theorem represents_comp (s : PartialSpan ρ σ P Q) (t : PartialSpan ρ σ Q R) :
    Represents (pullback.fst s.out t.leg ≫ s.leg) (pullback.snd s.out t.leg ≫ t.out)
      (s.denote L ≫ bind hD L (t.denote L)) where
  value := by
    calc (pullback.fst s.out t.leg ≫ s.leg) ≫ P.cover ≫ s.denote L ≫ bind hD L (t.denote L)
        = pullback.fst s.out t.leg ≫ (s.leg ≫ P.cover ≫ s.denote L) ≫ bind hD L (t.denote L) := by
          simp only [Category.assoc]
      _ = pullback.fst s.out t.leg ≫ s.out ≫ Q.cover ≫ t.denote L := by
          rw [(s.represents_denote L).value]
          simp only [Category.assoc]
          erw [unit_bind]
      _ = pullback.snd s.out t.leg ≫ t.leg ≫ Q.cover ≫ t.denote L := by
          rw [pullback.condition_assoc]
      _ = (pullback.snd s.out t.leg ≫ t.out) ≫ R.cover ≫ (L R.base).defined := by
          rw [(t.represents_denote L).value, Category.assoc]
  cover T c y hc := by
    rw [← Category.assoc, bind_value] at hc
    obtain ⟨x, hx, hy⟩ := hc
    refine ((s.represents_denote L).cover c x hx).bind fun S e ⟨a, ha⟩ => ?_
    have hax : a ≫ s.out ≫ Q.cover = e ≫ x := by
      refine (cancel_mono (L Q.base).defined).mp ?_
      calc (a ≫ s.out ≫ Q.cover) ≫ (L Q.base).defined = a ≫ s.leg ≫ P.cover ≫ s.denote L := by
            rw [(s.represents_denote L).value]
            simp only [Category.assoc]
        _ = e ≫ (c ≫ P.cover) ≫ s.denote L := by
            rw [reassoc_of% ha]
            simp only [Category.assoc]
        _ = (e ≫ x) ≫ (L Q.base).defined := by rw [hx, Category.assoc]
    refine ((t.represents_denote L).cover (a ≫ s.out) (e ≫ y) ?_).map fun V d ⟨a', ha'⟩ => ?_
    · simp only [Category.assoc]
      rw [reassoc_of% hax, hy]
    · refine ⟨pullback.lift (d ≫ a) a' (by rw [ha', Category.assoc]), ?_⟩
      rw [pullback.lift_fst_assoc, Category.assoc, ha, Category.assoc]

/-- **Theorem 38.5.** Composition is pullback over the middle name object. -/
def comp (s : PartialSpan ρ σ P Q) (t : PartialSpan ρ σ Q R) : PartialSpan ρ σ P R :=
  ofRepresents _ _ (s.represents_comp L hD t)

theorem denote_comp (s : PartialSpan ρ σ P Q) (t : PartialSpan ρ σ Q R) :
    (s.comp L hD t).denote L = s.denote L ≫ bind hD L (t.denote L) :=
  denote_ofRepresents L _ _ _

theorem represents_id (P : Pres C) : Represents (L := L) (𝟙 P.names) (𝟙 P.names)
    (L P.base).defined where
  value := rfl
  cover T c y hc := Locally.here ⟨c, by simp⟩

/-- The identity span `(𝟙, 𝟙)`. -/
def id (P : Pres C) : PartialSpan ρ σ P P :=
  ofRepresents _ _ (represents_id L P)

theorem denote_id (P : Pres C) : (id L P : PartialSpan ρ σ P P).denote L = (L P.base).defined :=
  denote_ofRepresents L _ _ _

theorem represents_bar (s : PartialSpan ρ σ P Q) :
    Represents s.leg s.leg (restrictToDomain L (s.denote L)) where
  value := by
    rw [← Category.assoc, ← Category.assoc]
    refine (restrict_value L (s.denote L) _ _).mpr ⟨rfl, s.out ≫ Q.cover, ?_⟩
    rw [Category.assoc, (s.represents_denote L).value, Category.assoc]
  cover T c y hc := by
    obtain ⟨-, z, hz⟩ := (restrict_value L (s.denote L) _ _).mp hc
    exact (s.represents_denote L).cover c z hz

/-- **Theorem 38.5.** The restriction of `(p, h)` is `(p, p)`. -/
def bar (s : PartialSpan ρ σ P Q) : PartialSpan ρ σ P P :=
  ofRepresents _ _ (s.represents_bar L)

theorem denote_bar (s : PartialSpan ρ σ P Q) :
    (s.bar L).denote L = restrictToDomain L (s.denote L) :=
  denote_ofRepresents L _ _ _

/-! ## The canonical representative -/

theorem represents_canonical (F : P.base ⟶ (L Q.base).obj) :
    Represents
      (pullback.fst (pullback.snd (P.cover ≫ F) (L Q.base).defined) Q.cover ≫
        pullback.fst (P.cover ≫ F) (L Q.base).defined)
      (pullback.snd (pullback.snd (P.cover ≫ F) (L Q.base).defined) Q.cover) F where
  value := by
    simp only [Category.assoc]
    rw [pullback.condition (f := P.cover ≫ F), ← Category.assoc, pullback.condition,
      Category.assoc]
  cover T c y hc := by
    let a := pullback.lift (f := P.cover ≫ F) (g := (L Q.base).defined) c y
      (by rw [← Category.assoc]; exact hc)
    let r := localRepresentative Q.cover (a ≫ pullback.snd (P.cover ≫ F) (L Q.base).defined)
    refine ⟨r.context, r.cover, r.isRegularEpi, pullback.lift (r.cover ≫ a) r.representative
      (by rw [Category.assoc, r.comm]), ?_⟩
    rw [pullback.lift_fst_assoc, Category.assoc, pullback.lift_fst]

/-- **Theorem 38.5.** The canonical representative of a partial map `F` on its actual domain:
`A = C ×_X U` and `R = A ×_Y D`. -/
def canonical (F : P.base ⟶ (L Q.base).obj) : PartialSpan ρ σ P Q :=
  ofRepresents _ _ (represents_canonical L F)

theorem denote_canonical (F : P.base ⟶ (L Q.base).obj) :
    (canonical L F : PartialSpan ρ σ P Q).denote L = F :=
  denote_ofRepresents L _ _ _

/-- The canonical representative has the exact domain as its source image. -/
theorem image_canonical (F : P.base ⟶ (L Q.base).obj) :
    imageSubobject (canonical L F : PartialSpan ρ σ P Q).leg = pull P.cover (domainOf L F) :=
  (represents_canonical L F).image_eq

/-! ## Total spans -/

theorem represents_ofCovered (s : CoveredSpan P Q) :
    Represents (L := L) s.leg s.out (s.denote ≫ (L Q.base).defined) where
  value := by
    simpa only [Category.assoc] using congrArg (· ≫ (L Q.base).defined) s.denote_spec
  cover T c y hc := by
    let r := localRepresentative s.leg c
    exact ⟨r.context, r.cover, r.isRegularEpi, r.representative, r.comm⟩

/-- A covered span is a partial covered span with total domain. -/
def ofCovered (s : CoveredSpan P Q) : PartialSpan ρ σ P Q :=
  ofRepresents _ _ (represents_ofCovered L s)

theorem denote_ofCovered (s : CoveredSpan P Q) :
    (ofCovered L s : PartialSpan ρ σ P Q).denote L = s.denote ≫ (L Q.base).defined :=
  denote_ofRepresents L _ _ _

end PartialSpan

variable (hD : IsDominance ρ σ) (L : ∀ A : C, PartialMapClassifier ρ σ A)

theorem partialCategory_comp_of {A B E : PartialMapClassifier.PartialCategory hD L} (f : A ⟶ B)
    (g : B ⟶ E) : (f ≫ g).of = f.of ≫ bind hD L g.of := by
  change f.of ≫ bind hD L (g.of ≫ (L (L E.of).obj).defined) ≫ bind hD L (𝟙 _) = _
  rw [PartialMapClassifier.bind_assoc, Category.assoc, unit_bind, Category.comp_id]

/-- **Theorem 38.5.** Regular-epimorphic name presentations, with arrows the partial covered spans
modulo agreement. -/
structure PCovPres (hD : IsDominance ρ σ) (L : ∀ A : C, PartialMapClassifier ρ σ A) where
  /-- The underlying name presentation. -/
  pres : Pres C

namespace PCovPres

open PartialSpan

variable {hD L} {P Q R : PCovPres hD L}

/-- The class of a partial covered span. -/
abbrev Hom (P Q : PCovPres hD L) := Quotient (PartialSpan.setoid (ρ := ρ) (σ := σ) L P.pres Q.pres)

/-- The partial denotation of a class. -/
def Hom.denote (φ : Hom P Q) : P.pres.base ⟶ (L Q.pres.base).obj :=
  Quotient.lift (PartialSpan.denote L) (fun s t h => (agree_iff L s t).mp h) φ

@[simp]
theorem Hom.denote_mk (s : PartialSpan ρ σ P.pres Q.pres) :
    Hom.denote (⟦s⟧ : Hom P Q) = s.denote L := rfl

theorem Hom.denote_injective : Function.Injective (Hom.denote (P := P) (Q := Q)) := by
  intro φ ψ h
  induction φ using Quotient.ind
  induction ψ using Quotient.ind
  exact Quotient.sound ((agree_iff L _ _).mpr h)

instance : Category (PCovPres hD L) where
  Hom := Hom
  id P := ⟦PartialSpan.id L P.pres⟧
  comp φ ψ := Quotient.map₂ (PartialSpan.comp L hD) (fun s s' h t t' k => by
    change Agree _ _
    rw [agree_iff L, denote_comp, denote_comp, (agree_iff L _ _).mp h,
      (agree_iff L _ _).mp k]) φ ψ
  id_comp φ := by
    induction φ using Quotient.ind
    refine Quotient.sound ((agree_iff L _ _).mpr ?_)
    rw [denote_comp, denote_id, unit_bind]
  comp_id φ := by
    induction φ using Quotient.ind
    refine Quotient.sound ((agree_iff L _ _).mpr ?_)
    rw [denote_comp, denote_id, bind_unit, Category.comp_id]
  assoc φ ψ χ := by
    induction φ using Quotient.ind
    induction ψ using Quotient.ind
    induction χ using Quotient.ind
    refine Quotient.sound ((agree_iff L _ _).mpr ?_)
    rw [denote_comp, denote_comp, denote_comp, denote_comp, Category.assoc,
      PartialMapClassifier.bind_assoc]

theorem hom_denote_id (P : PCovPres hD L) : Hom.denote (𝟙 P) = (L P.pres.base).defined :=
  denote_id L P.pres

theorem hom_denote_comp (φ : P ⟶ Q) (ψ : Q ⟶ R) :
    Hom.denote (φ ≫ ψ) = Hom.denote φ ≫ bind hD L (Hom.denote ψ) := by
  induction φ using Quotient.ind
  induction ψ using Quotient.ind
  exact denote_comp L hD _ _

variable (hD L) in
/-- **Theorem 38.5.** Denotation in `ParΣ`. -/
def den : PCovPres hD L ⥤ PartialMapClassifier.PartialCategory hD L where
  obj P := Kleisli.mk _ P.pres.base
  map φ := ⟨Hom.denote φ⟩
  map_id P := Kleisli.hom_ext (hom_denote_id P)
  map_comp φ ψ := Kleisli.hom_ext (by
    rw [partialCategory_comp_of]
    exact hom_denote_comp φ ψ)

instance : (den hD L).Faithful :=
  ⟨fun h => Hom.denote_injective (by exact congrArg Kleisli.Hom.of h)⟩

instance : (den hD L).Full :=
  ⟨fun {P Q} f => ⟨⟦PartialSpan.canonical (P := P.pres) (Q := Q.pres) L f.of⟧,
    Kleisli.hom_ext (by exact denote_canonical (P := P.pres) (Q := Q.pres) L f.of)⟩⟩

variable (hD L) in
/-- Every object is presented by its identity cover. -/
def identityPresentation (X : C) : PCovPres hD L :=
  ⟨⟨X, X, 𝟙 X, inferInstance⟩⟩

instance : (den hD L).EssSurj :=
  ⟨fun X => ⟨identityPresentation hD L X.of, ⟨eqToIso (by rfl)⟩⟩⟩

/-- **Theorem 38.5.** Denotation is an equivalence from partial covered spans modulo agreement to
the category `ParΣ` of `Σ`-partial maps. -/
instance den_isEquivalence : (den hD L).IsEquivalence where

/-! ## The restriction structure -/

/-- The restriction of a class. -/
def bar (φ : P ⟶ Q) : P ⟶ P :=
  Quotient.map (PartialSpan.bar L) (fun s t h => by
    change Agree _ _
    rw [agree_iff L, denote_bar, denote_bar, (agree_iff L _ _).mp h]) φ

theorem hom_denote_bar (φ : P ⟶ Q) : Hom.denote (bar φ) = restrictToDomain L (Hom.denote φ) := by
  induction φ using Quotient.ind
  exact denote_bar L _

/-- Denotation preserves restriction. -/
theorem den_bar (φ : P ⟶ Q) :
    (den hD L).map (bar φ) = (PartialMapClassifier.restriction hD L).bar ((den hD L).map φ) :=
  Kleisli.hom_ext (by exact hom_denote_bar φ)

variable (hD L) in
/-- **Theorem 38.5.** The restriction structure: the restriction of `(p, h)` is `(p, p)`. The
restriction equations hold because denotation is faithful and preserves restriction. -/
def restriction : Restriction (PCovPres hD L) where
  bar := bar
  defined f := (den hD L).map_injective (by
    rw [Functor.map_comp, den_bar, (PartialMapClassifier.restriction hD L).defined])
  commute f g := (den hD L).map_injective (by
    rw [Functor.map_comp, Functor.map_comp, den_bar, den_bar,
      (PartialMapClassifier.restriction hD L).commute])
  restrict f g := (den hD L).map_injective (by
    rw [den_bar, Functor.map_comp, Functor.map_comp, den_bar, den_bar,
      (PartialMapClassifier.restriction hD L).restrict])
  compose f g := (den hD L).map_injective (by
    rw [Functor.map_comp, Functor.map_comp, den_bar, den_bar, Functor.map_comp,
      (PartialMapClassifier.restriction hD L).compose])

/-! ## The total part -/

variable (hD L) in
/-- Covered spans are partial covered spans with total domain. -/
def totalFunctor : CovPres C ⥤ PCovPres hD L where
  obj P := ⟨P.pres⟩
  map φ := Quotient.map (PartialSpan.ofCovered L) (fun s t h => by
    change Agree _ _
    rw [agree_iff L, denote_ofCovered, denote_ofCovered, (CoveredSpan.agree_iff s t).mp h]) φ
  map_id P := Hom.denote_injective (by
    change (PartialSpan.ofCovered L (CoveredSpan.id P.pres)).denote L = _
    rw [denote_ofCovered, CoveredSpan.denote_id, Category.id_comp, hom_denote_id])
  map_comp φ ψ := by
    induction φ using Quotient.ind
    induction ψ using Quotient.ind
    refine Hom.denote_injective ?_
    change (PartialSpan.ofCovered L (CoveredSpan.comp _ _)).denote L = _
    rw [hom_denote_comp]
    change _ = (PartialSpan.ofCovered L _).denote L ≫
      bind hD L ((PartialSpan.ofCovered L _).denote L)
    rw [denote_ofCovered, denote_ofCovered, denote_ofCovered, CoveredSpan.denote_comp,
      Category.assoc _ (L _).defined, unit_bind, Category.assoc]

theorem hom_denote_totalFunctor_map {P Q : CovPres C} (φ : P ⟶ Q) :
    Hom.denote ((totalFunctor hD L).map φ) = CovPres.Hom.denote φ ≫ (L Q.pres.base).defined := by
  induction φ using Quotient.ind
  exact denote_ofCovered L _

/-- **Theorem 38.5**, the total part: on covered spans the partial denotation is the total
denotation of Theorem 38.4 followed by the unit of the lifting monad. -/
def totalFunctorDenIso :
    totalFunctor hD L ⋙ den hD L ≅
      CovPres.den C ⋙ Kleisli.Adjunction.toKleisli (PartialMapClassifier.liftingMonad hD L) :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun φ =>
    (Category.comp_id _).trans ((Kleisli.hom_ext (hom_denote_totalFunctor_map φ)).trans
      (Category.id_comp _).symm)

instance : (totalFunctor hD L).Faithful := ⟨fun {P Q} φ ψ h => by
  refine CovPres.Hom.denote_injective ((cancel_mono (L Q.pres.base).defined).mp ?_)
  rw [← hom_denote_totalFunctor_map, ← hom_denote_totalFunctor_map, h]⟩

/-- A class of partial covered spans with total denotation is the class of a covered span. -/
theorem eq_totalFunctor_of_den {P Q : CovPres C} (φ : (totalFunctor hD L).obj P ⟶
    (totalFunctor hD L).obj Q) (f : P.pres.base ⟶ Q.pres.base)
    (hφ : Hom.denote φ = f ≫ (L Q.pres.base).defined) :
    φ = (totalFunctor hD L).map ⟦CoveredSpan.canonical P.pres Q.pres f⟧ :=
  Hom.denote_injective (by
    rw [hom_denote_totalFunctor_map, CovPres.Hom.denote_mk, CoveredSpan.denote_canonical, hφ])

/-- **Theorem 38.5**, substitution: the canonical representative of `u ; F` is the substitution of
the total map `u` into the canonical representative of `F`. -/
theorem canonical_subst {P Q : CovPres C} {R : PCovPres hD L} (u : P.pres.base ⟶ Q.pres.base)
    (F : Q.pres.base ⟶ (L R.pres.base).obj) :
    (⟦PartialSpan.canonical (P := P.pres) (Q := R.pres) L (u ≫ F)⟧ :
        (totalFunctor hD L).obj P ⟶ R) =
      (totalFunctor hD L).map ⟦CoveredSpan.canonical P.pres Q.pres u⟧ ≫
        (⟦PartialSpan.canonical (P := Q.pres) (Q := R.pres) L F⟧ :
          (totalFunctor hD L).obj Q ⟶ R) :=
  Hom.denote_injective (by
    rw [hom_denote_comp, hom_denote_totalFunctor_map]
    change PartialSpan.denote L (PartialSpan.canonical (P := P.pres) (Q := R.pres) L (u ≫ F)) =
      (CovPres.Hom.denote (⟦CoveredSpan.canonical P.pres Q.pres u⟧ : CovPres.Hom P Q) ≫
        (L Q.pres.base).defined) ≫ bind hD L
          (PartialSpan.denote L (PartialSpan.canonical (P := Q.pres) (Q := R.pres) L F))
    rw [denote_canonical, denote_canonical, CovPres.Hom.denote_mk, CoveredSpan.denote_canonical,
      Category.assoc]
    erw [unit_bind])

end PCovPres

end EffectiveDomainTheory
