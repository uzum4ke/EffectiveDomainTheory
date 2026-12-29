import EffectiveDomainTheory.PartialFunctions.Guarded.InverseLimits

/-!
# Subobjects and images in the topos of trees (§34.6)

"Finite limits and images are componentwise." Here `A`, `B` are inverse diagrams over `X`. For
`X = 1` they are the objects of the topos of trees `𝒯 = Seq(E)`, and for general `X` those of its
slice over `ΔX`.

* **Subobjects** (`InverseDiagram.stages`). A subobject `P` of `A` is the same as a subobject of the
  total object of `A` which is closed under restriction (`InverseDiagram.stagesEquiv`). We write
  `At P a` when the element `a` of `A` lies in `P`. Subobjects are tested on elements
  (`InverseDiagram.le_iff_at`, `InverseDiagram.factors_iff_at`), with pullback, meet and equalizers
  computed at each stage (`InverseDiagram.at_pull`, `InverseDiagram.at_inf`,
  `InverseDiagram.at_equalizer`).
* **Monomorphisms and regular epimorphisms** are componentwise (`InverseDiagram.mono_iff`,
  `InverseDiagram.isRegularEpi_iff`).
* **Images** are componentwise (`InverseDiagram.image`, `InverseDiagram.at_exists`).
* So `𝒯` is a regular category (`InverseDiagram.regular`).
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open IndexedLogic InternalLogic

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C]
variable {S T X : C} {𝒩 : NumeralObject C}

namespace InverseDiagram

variable {A B D E : InverseDiagram 𝒩 X}

/-! ## Monomorphisms -/

theorem mono_of_arrow (f : A ⟶ B) [Mono f.arrow] : Mono f :=
  ⟨fun _ _ w => hom_ext ((cancel_mono f.arrow).mp (congrArg Hom.arrow w))⟩

instance mono_arrow (f : A ⟶ B) [Mono f] : Mono f.arrow := by
  refine ⟨fun {T} u v h => ?_⟩
  have k : pullback.fst f.arrow f.arrow = pullback.snd f.arrow f.arrow :=
    congrArg Hom.arrow ((cancel_mono f).mp (fibre_condition f f))
  rw [← pullback.lift_fst u v h, k, pullback.lift_snd]

/-- **A morphism is monic when it is monic at every stage.** -/
theorem mono_iff (f : A ⟶ B) : Mono f ↔ Mono f.arrow :=
  ⟨fun _ => inferInstance, fun _ => mono_of_arrow f⟩

/-! ## Subobjects -/

/-- A predicate on the elements of `A` which is inherited by restrictions. -/
def IsClosed (A : InverseDiagram 𝒩 X) (S : Subobject A.total) : Prop :=
  ∀ ⦃T : C⦄ {a b : T ⟶ A.total} {m : T ⟶ 𝒩.N}, A.Res a m b → S.Factors a → S.Factors b

section Subdiagram

variable (S : Subobject A.total) (hS : IsClosed A S)

/-- Restriction in a subdiagram. -/
def SubRes ⦃T : C⦄ (a : T ⟶ (S : C)) (m : T ⟶ 𝒩.N) (b : T ⟶ (S : C)) : Prop :=
  A.Res (a ≫ S.arrow) m (b ≫ S.arrow)

include hS in
theorem isRestriction_sub :
    IsRestriction (S : C) (S.arrow ≫ A.stage) (S.arrow ≫ A.base) (SubRes S) where
  comp _ _ e _ _ _ h := by
    unfold SubRes
    rw [Category.assoc, Category.assoc]
    exact h.comp e
  ex T a m h := by
    rw [← Category.assoc] at h
    obtain ⟨b, hb⟩ := exists_res h
    obtain ⟨b', rfl⟩ := (factors_iff_arrow S b).mp (hS hb (Subobject.factors_comp_arrow a))
    exact ⟨b', hb⟩
  unique _ _ _ _ _ h h' := (cancel_mono S.arrow).mp (h.unique h')
  le _ _ _ _ h := by
    rw [← Category.assoc]
    exact h.le
  stage _ _ _ _ h := by
    rw [← Category.assoc]
    exact h.stage
  base _ _ _ _ h := by
    rw [← Category.assoc, ← Category.assoc]
    exact h.base
  refl _ a := by
    unfold SubRes
    rw [← Category.assoc]
    exact Res.refl _
  trans _ _ _ _ _ _ h h' := Res.trans h h'

/-- **The subdiagram** of the elements which satisfy a closed predicate. -/
def sub : InverseDiagram 𝒩 X := ofRelation (isRestriction_sub S hS)

theorem sub_res (a : T ⟶ (sub S hS).total) (m : T ⟶ 𝒩.N) (b : T ⟶ (sub S hS).total) :
    (sub S hS).Res a m b ↔ SubRes S a m b := ofRelation_res (isRestriction_sub S hS) a m b

/-- The inclusion of a subdiagram. -/
def subArrow : sub S hS ⟶ A where
  arrow := S.arrow
  stage := rfl
  base := rfl
  natural _ a b m h := (sub_res S hS a m b).mp h

instance : Mono (subArrow S hS) :=
  have : Mono (subArrow S hS).arrow := inferInstanceAs (Mono S.arrow)
  mono_of_arrow _

end Subdiagram

/-- The elements of `A` which lie in a subobject. -/
def stages (P : Subobject A) : Subobject A.total := Subobject.mk P.arrow.arrow

/-- The element `a` of `A` lies in the subobject `P`. -/
abbrev At (P : Subobject A) (a : T ⟶ A.total) : Prop := (stages P).Factors a

theorem at_iff (P : Subobject A) (a : T ⟶ A.total) :
    At P a ↔ ∃ b : T ⟶ (P : InverseDiagram 𝒩 X).total, b ≫ P.arrow.arrow = a :=
  Subobject.mk_factors_iff _ _

theorem at_mk (f : B ⟶ A) [Mono f] (a : T ⟶ A.total) :
    At (Subobject.mk f) a ↔ ∃ b : T ⟶ B.total, b ≫ f.arrow = a := by
  rw [at_iff]
  constructor
  · rintro ⟨b, rfl⟩
    exact ⟨b ≫ (Subobject.underlyingIso f).hom.arrow, by
      rw [Category.assoc, ← comp_arrow, Subobject.underlyingIso_hom_comp_eq_mk]⟩
  · rintro ⟨b, rfl⟩
    exact ⟨b ≫ (Subobject.underlyingIso f).inv.arrow, by
      rw [Category.assoc, ← comp_arrow, Subobject.underlyingIso_arrow]⟩

/-- A subobject is closed under restriction. -/
theorem isClosed_stages (P : Subobject A) : IsClosed A (stages P) := by
  intro T a b m h ha
  obtain ⟨a', rfl⟩ := (at_iff P a).mp ha
  obtain ⟨b', hb'⟩ := exists_res (A := (P : InverseDiagram 𝒩 X)) (a := a') (m := m)
    (by rw [← stage_comp P.arrow]; exact h.le)
  exact (at_iff P b).mpr ⟨b', (P.arrow.natural hb').unique h⟩

theorem At.res {P : Subobject A} {a b : T ⟶ A.total} {m : T ⟶ 𝒩.N} (h : At P a)
    (hr : A.Res a m b) : At P b := isClosed_stages P hr h

/-- **Factorization is tested on elements.** -/
theorem factors_iff_at (P : Subobject A) (f : B ⟶ A) : P.Factors f ↔ At P f.arrow := by
  rw [factors_iff_arrow, at_iff]
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨g.arrow, rfl⟩
  · rintro ⟨g, hg⟩
    refine ⟨⟨g, ?_, ?_, fun T a b m h => Res.of_mono P.arrow ?_⟩, hom_ext hg⟩
    · rw [← f.stage, ← hg, Category.assoc, P.arrow.stage]
    · rw [← f.base, ← hg, Category.assoc, P.arrow.base]
    · rw [Category.assoc, Category.assoc, hg]
      exact f.natural h

theorem le_iff_at {P Q : Subobject A} :
    P ≤ Q ↔ ∀ ⦃T : C⦄ (a : T ⟶ A.total), At P a → At Q a := by
  constructor
  · intro h T a ha
    obtain ⟨b, rfl⟩ := (at_iff P a).mp ha
    exact (at_iff Q _).mpr ⟨b ≫ (Subobject.ofLE P Q h).arrow, by
      rw [Category.assoc, ← comp_arrow, Subobject.ofLE_arrow]⟩
  · intro h
    refine Subobject.le_of_factors ((factors_iff_at Q P.arrow).mpr (h _ ?_))
    exact (at_iff P _).mpr ⟨𝟙 _, Category.id_comp _⟩

theorem ext_at {P Q : Subobject A} (h : ∀ ⦃T : C⦄ (a : T ⟶ A.total), At P a ↔ At Q a) : P = Q :=
  le_antisymm (le_iff_at.mpr fun _ a => (h a).mp) (le_iff_at.mpr fun _ a => (h a).mpr)

/-- The subobject given by a closed predicate. -/
def ofStages (S : Subobject A.total) (hS : IsClosed A S) : Subobject A :=
  Subobject.mk (subArrow S hS)

theorem at_ofStages (S : Subobject A.total) (hS : IsClosed A S) (a : T ⟶ A.total) :
    At (ofStages S hS) a ↔ S.Factors a := by
  rw [ofStages, at_mk, factors_iff_arrow]
  rfl

variable (A) in
/-- **A subobject of `A` is a predicate on its elements which is closed under restriction.** -/
def stagesEquiv : Subobject A ≃o {S : Subobject A.total // IsClosed A S} where
  toFun P := ⟨stages P, isClosed_stages P⟩
  invFun S := ofStages S.val S.property
  left_inv P := ext_at fun _ a => at_ofStages _ _ a
  right_inv S := Subtype.ext (eq_of_holds fun _ a => at_ofStages _ _ a)
  map_rel_iff' := by
    intro P Q
    change stages P ≤ stages Q ↔ _
    rw [le_iff_holds, le_iff_at]

theorem at_pull (f : A ⟶ B) (P : Subobject B) (a : T ⟶ A.total) :
    At ((Subobject.pullback f).obj P) a ↔ At P (a ≫ f.arrow) := by
  let S : Subobject A.total := pull f.arrow (stages P)
  have hS : IsClosed A S := fun _ a b m h ha => by
    rw [holds_pull] at ha ⊢
    exact At.res ha (f.natural h)
  have e : (Subobject.pullback f).obj P = ofStages S hS := by
    apply le_antisymm
    · refine le_iff_at.mpr fun T a ha => (at_ofStages S hS a).mpr ((holds_pull _ _ _).mpr ?_)
      obtain ⟨b, rfl⟩ := (at_iff _ a).mp ha
      refine (at_iff P _).mpr ⟨b ≫ (Subobject.pullbackπ f P).arrow, ?_⟩
      rw [Category.assoc, Category.assoc, ← comp_arrow, ← comp_arrow,
        (Subobject.isPullback f P).w]
    · refine Subobject.le_of_factors ((pullback_factors_iff f P _).mpr
        ((factors_iff_at P _).mpr ?_))
      have k := (at_ofStages S hS _).mp ((at_iff (ofStages S hS) _).mpr ⟨𝟙 _, Category.id_comp _⟩)
      exact (holds_pull _ _ _).mp k
  rw [e, at_ofStages, holds_pull]

theorem at_inf (P Q : Subobject A) (a : T ⟶ A.total) : At (P ⊓ Q) a ↔ At P a ∧ At Q a := by
  constructor
  · exact fun h => ⟨le_iff_at.mp inf_le_left a h, le_iff_at.mp inf_le_right a h⟩
  · rintro ⟨h, k⟩
    let S : Subobject A.total := stages P ⊓ stages Q
    have hS : IsClosed A S := fun _ a b m hr ha => by
      rw [holds_inf] at ha ⊢
      exact ⟨At.res ha.1 hr, At.res ha.2 hr⟩
    have hl : ofStages S hS ≤ P ⊓ Q := le_inf
      (le_iff_at.mpr fun _ a ha => ((holds_inf _ _ _).mp ((at_ofStages S hS a).mp ha)).1)
      (le_iff_at.mpr fun _ a ha => ((holds_inf _ _ _).mp ((at_ofStages S hS a).mp ha)).2)
    exact le_iff_at.mp hl a ((at_ofStages S hS a).mpr ((holds_inf _ _ _).mpr ⟨h, k⟩))

theorem at_top (a : T ⟶ A.total) : At (⊤ : Subobject A) a := by
  rw [Subobject.top_eq_id]
  exact (at_mk (𝟙 A) a).mpr ⟨a, Category.comp_id a⟩

theorem at_equalizer (f g : A ⟶ B) (a : T ⟶ A.total) :
    At (equalizerSubobject f g) a ↔ a ≫ f.arrow = a ≫ g.arrow := by
  let S : Subobject A.total := equalizerSubobject f.arrow g.arrow
  have hS : IsClosed A S := fun _ a b m h ha => by
    rw [equalizerSubobject_factors_iff] at ha ⊢
    have k := f.natural h
    rw [ha] at k
    exact k.unique (g.natural h)
  have e : equalizerSubobject f g = ofStages S hS := by
    apply le_antisymm
    · refine le_iff_at.mpr fun T a ha => (at_ofStages S hS a).mpr
        ((equalizerSubobject_factors_iff _ _ _).mpr ?_)
      obtain ⟨b, rfl⟩ := (at_iff _ a).mp ha
      have k := (equalizerSubobject_factors_iff f g (equalizerSubobject f g).arrow).mp
        (Subobject.factors_self _)
      rw [Category.assoc, Category.assoc, ← comp_arrow, ← comp_arrow, k]
    · refine Subobject.le_of_factors ((equalizerSubobject_factors_iff f g _).mpr (hom_ext ?_))
      exact (equalizerSubobject_factors_iff _ _ _).mp
        ((at_ofStages S hS _).mp ((at_iff (ofStages S hS) _).mpr ⟨𝟙 _, Category.id_comp _⟩))
  rw [e, at_ofStages, equalizerSubobject_factors_iff]

/-! ## Regular epimorphisms and images -/

theorem isClosed_image (f : A ⟶ B) : IsClosed B ((Subobject.«exists» f.arrow).obj ⊤) := by
  intro T b b' m h hb
  rw [holds_exists] at hb
  obtain ⟨S, e, he, a, ha, -⟩ := hb
  have := he
  obtain ⟨a', ha'⟩ := exists_res (A := A) (a := a) (m := e ≫ m)
    (by rw [← stage_comp f, ha]; exact (h.comp e).le)
  have k := f.natural ha'
  rw [ha] at k
  exact holds_of_cover e ((holds_exists _ _ _).mpr
    (Locally.here ⟨a', by rw [Category.id_comp, k.unique (h.comp e)], holds_top _⟩))

/-- **The image of a morphism**, formed at every stage. -/
def image (f : A ⟶ B) : Subobject B := ofStages _ (isClosed_image f)

theorem at_image (f : A ⟶ B) (b : T ⟶ B.total) :
    At (image f) b ↔ Locally T (fun S e => ∃ a : S ⟶ A.total, a ≫ f.arrow = e ≫ b) := by
  rw [image, at_ofStages, holds_exists]
  simp only [holds_top, and_true]

theorem factors_image (f : A ⟶ B) : (image f).Factors f :=
  (factors_iff_at _ _).mpr ((at_image f _).mpr
    (Locally.here ⟨𝟙 _, by rw [Category.id_comp]⟩))

/-- A morphism whose components are regular epimorphisms is the coequalizer of its kernel pair. -/
theorem isRegularEpi_of_arrow (f : A ⟶ B) [IsRegularEpi f.arrow] : IsRegularEpi f := by
  have ex : ∀ {D : InverseDiagram 𝒩 X} (g : A ⟶ D), fibreFst f f ≫ g = fibreSnd f f ≫ g →
      ∃ h : B ⟶ D, f ≫ h = g := by
    intro D g hg
    obtain ⟨d, hd, -⟩ := (descends_iff f.arrow g.arrow).mpr (congrArg Hom.arrow hg)
    refine ⟨⟨d, ?_, ?_, fun T b b' m h => ?_⟩, hom_ext hd⟩
    · rw [← cancel_epi f.arrow, ← Category.assoc, hd, g.stage, f.stage]
    · rw [← cancel_epi f.arrow, ← Category.assoc, hd, g.base, f.base]
    · let r := localRepresentative f.arrow b
      have := r.isRegularEpi
      refine res_of_cover r.cover ?_
      obtain ⟨a', ha'⟩ := exists_res (A := A) (a := r.representative) (m := r.cover ≫ m)
        (by rw [← stage_comp f, r.comm]; exact (h.comp r.cover).le)
      have k := f.natural ha'
      rw [r.comm] at k
      have k' := g.natural ha'
      rw [← hd, ← Category.assoc, ← Category.assoc, r.comm, k.unique (h.comp r.cover)] at k'
      simpa only [Category.assoc] using k'
  have hepi : Epi f := ⟨fun g h w => hom_ext ((cancel_epi f.arrow).mp (congrArg Hom.arrow w))⟩
  exact ⟨⟨{
    W := fibre f f
    left := fibreFst f f
    right := fibreSnd f f
    w := fibre_condition f f
    isColimit := Cofork.IsColimit.mk' _ fun s => by
      have h := ex s.π s.condition
      exact ⟨h.choose, h.choose_spec, fun hm =>
        (cancel_epi f).mp (hm.trans h.choose_spec.symm)⟩ }⟩⟩

instance isRegularEpi_arrow (f : A ⟶ B) [IsRegularEpi f] : IsRegularEpi f.arrow := by
  have he : (image f).factorThru f (factors_image f) ≫ (image f).arrow = f :=
    Subobject.factorThru_arrow _ _ _
  have : StrongEpi ((image f).factorThru f (factors_image f) ≫ (image f).arrow) := by
    rw [he]
    infer_instance
  have : StrongEpi (image f).arrow :=
    strongEpi_of_strongEpi ((image f).factorThru f (factors_image f)) (image f).arrow
  have hi : IsIso (image f).arrow := isIso_of_mono_of_strongEpi _
  have ht : image f = ⊤ := (Subobject.isIso_arrow_iff_eq_top _).mp hi
  have hl : (Subobject.«exists» f.arrow).obj ⊤ = ⊤ := eq_of_holds fun T b => by
    refine ⟨fun _ => holds_top b, fun _ => ?_⟩
    rw [← at_ofStages _ (isClosed_image f)]
    change At (image f) b
    rw [ht]
    exact at_top b
  rw [Subobject.top_eq_id A.total, Subobject.exists_mk_eq_imageSubobject, Category.id_comp] at hl
  have hi : IsIso (imageSubobject f.arrow).arrow := (Subobject.isIso_arrow_iff_eq_top _).mpr hl
  rw [← imageSubobject_arrow_comp f.arrow]
  have : IsRegularEpi (factorThruImageSubobject f.arrow) := by
    unfold factorThruImageSubobject
    infer_instance
  infer_instance

/-- **A morphism is a regular epimorphism when it is one at every stage.** -/
theorem isRegularEpi_iff (f : A ⟶ B) : IsRegularEpi f ↔ IsRegularEpi f.arrow :=
  ⟨fun _ => inferInstance, fun _ => isRegularEpi_of_arrow f⟩

/-- The components of a pullback square are pullback squares. -/
theorem isPullback_arrow {P : InverseDiagram 𝒩 X} {p : P ⟶ A} {q : P ⟶ B} {f : A ⟶ E}
    {g : B ⟶ E} (h : IsPullback p q f g) : IsPullback p.arrow q.arrow f.arrow g.arrow := by
  let i : P ≅ fibre f g := h.isoIsPullback A B (isPullback_fibre f g)
  have hi : IsIso i.hom.arrow := ⟨i.inv.arrow, congrArg Hom.arrow i.hom_inv_id,
    congrArg Hom.arrow i.inv_hom_id⟩
  have h₀ : IsPullback (fibreFst f g).arrow (fibreSnd f g).arrow f.arrow g.arrow :=
    IsPullback.of_hasPullback f.arrow g.arrow
  have h₁ : i.hom.arrow ≫ (fibreFst f g).arrow = p.arrow :=
    congrArg Hom.arrow (h.isoIsPullback_hom_fst A B (isPullback_fibre f g))
  have h₂ : i.hom.arrow ≫ (fibreSnd f g).arrow = q.arrow :=
    congrArg Hom.arrow (h.isoIsPullback_hom_snd A B (isPullback_fibre f g))
  rw [← h₁, ← h₂]
  exact h₀.of_iso (asIso i.hom.arrow).symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by simp) (by simp) (by simp) (by simp)

/-- **The topos of trees is a regular category.** Kernel pairs have coequalizers, formed at every
stage, and regular epimorphisms are stable under pullback. The same holds in the slices over the
constant diagrams. -/
instance regular : Regular (InverseDiagram 𝒩 X) where
  hasCoequalizer_of_isKernelPair {A B D f g₁ g₂} h := by
    let e : A ⟶ (image f : InverseDiagram 𝒩 X) := (image f).factorThru f (factors_image f)
    have he : e ≫ (image f).arrow = f := Subobject.factorThru_arrow _ _ _
    have hr : IsRegularEpi e := by
      have ha : e.arrow ≫ (image f).arrow.arrow = f.arrow := congrArg Hom.arrow he
      have : IsRegularEpi e.arrow := by
        -- an element of the image is locally a value of `f`
        have hl : (Subobject.«exists» e.arrow).obj ⊤ = ⊤ := eq_of_holds fun T b => by
          refine ⟨fun _ => holds_top b, fun _ => (holds_exists _ _ _).mpr ?_⟩
          have k := (at_image f (b ≫ (image f).arrow.arrow)).mp ((at_iff _ _).mpr ⟨b, rfl⟩)
          refine k.map fun S d ⟨a, h⟩ => ⟨a, ?_, holds_top _⟩
          rw [← cancel_mono (image f).arrow.arrow, Category.assoc, ha, h, Category.assoc]
        rw [Subobject.top_eq_id A.total, Subobject.exists_mk_eq_imageSubobject,
          Category.id_comp] at hl
        have hi : IsIso (imageSubobject e.arrow).arrow :=
          (Subobject.isIso_arrow_iff_eq_top _).mpr hl
        rw [← imageSubobject_arrow_comp e.arrow]
        have : IsRegularEpi (factorThruImageSubobject e.arrow) := by
          unfold factorThruImageSubobject
          infer_instance
        infer_instance
      exact isRegularEpi_of_arrow e
    have h' : IsKernelPair (e ≫ (image f).arrow) g₁ g₂ := by rwa [he]
    exact ⟨⟨_, (IsKernelPair.cancel_right_of_mono h').toCoequalizer'⟩⟩
  regularEpiIsStableUnderBaseChange := ⟨fun {_ _ _ _ _ _ _ _} sq hg => by
    have := (isRegularEpi_iff _).mp hg
    exact (isRegularEpi_iff _).mpr
      (Regular.regularEpiIsStableUnderBaseChange.of_isPullback (isPullback_arrow sq) this)⟩

/-- **Images along `f` are componentwise.** -/
theorem at_exists (f : A ⟶ B) (P : Subobject A) (b : T ⟶ B.total) :
    At ((Subobject.«exists» f).obj P) b ↔
      Locally T (fun S e => ∃ a : S ⟶ A.total, a ≫ f.arrow = e ≫ b ∧ At P a) := by
  have e : (Subobject.«exists» f).obj P = image (P.arrow ≫ f) := by
    rw [Subobject.exists_eq_imageSubobject]
    apply le_antisymm
    · exact imageSubobject_le _ ((image _).factorThru _ (factors_image _))
        (Subobject.factorThru_arrow _ _ _)
    · refine le_iff_at.mpr fun T b hb => ?_
      obtain ⟨S, d, hd, a, ha⟩ := (at_image _ b).mp hb
      have := hd
      refine holds_of_cover d ((at_iff _ _).mpr
        ⟨a ≫ (factorThruImageSubobject (P.arrow ≫ f)).arrow, ?_⟩)
      rw [Category.assoc, ← comp_arrow, imageSubobject_arrow_comp, ha]
  rw [e, at_image]
  constructor
  · exact fun h => h.map fun S d ⟨a, ha⟩ =>
      ⟨a ≫ P.arrow.arrow, by rw [Category.assoc, ← comp_arrow, ha], (at_iff P _).mpr ⟨a, rfl⟩⟩
  · refine fun h => h.map fun S d ⟨a, ha, hP⟩ => ?_
    obtain ⟨a', rfl⟩ := (at_iff P a).mp hP
    exact ⟨a', by rw [comp_arrow, ← Category.assoc, ha]⟩

end InverseDiagram

end EffectiveDomainTheory
