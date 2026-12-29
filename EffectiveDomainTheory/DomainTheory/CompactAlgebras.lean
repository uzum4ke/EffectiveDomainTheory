import EffectiveDomainTheory.DomainTheory.SplitAlgebras

/-!
# Compactness and algebraicity (§11.2, Proposition 11.4)

For a split algebra with approximation map `t_A ⊣ a`, the compact part is the equalizer

  `K(A) ⟶ A ⇉ D A`     of `t_A` and `η_A`,

and the comparison from the free algebra on it is `c_A = a ∘ D k : D K(A) → A`.

With `t_A ⊣ a`, `x` is compact precisely when `x ∈ t_A(x)`, that is `x ≪ x`; this
description does not depend on `t_A`, which is in any case unique. On a free algebra
`D B` over an internal poset the approximation map is `D η_B`, and Proposition 11.4
identifies `K(D B)` with `B` through `b ↦ ↓b`. A split algebra is algebraic, isomorphic as
an algebra to a free algebra on an internal poset, precisely when `c_A` is an isomorphism.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open IndexedLogic OmegaFunctor

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable {Ω Γ : C} {ρ : SubobjectRepresentableBy Ω}

namespace OmegaCat

/-- Corestriction of an Ω-functor through a subobject of the target carrier, into the
induced Ω-category. -/
def inducedLift {R : OmegaCat ρ} (P : OmegaCat ρ) (S : Subobject P.carrier) (F : R ⟶ P)
    (h : S.Factors F.arrow) : R ⟶ P.induced S.arrow :=
  OmegaFunctor.ofArrow (S.factorThru F.arrow h) (by
    intro T x y hxy
    apply (induced_relates ..).mpr
    simpa only [Category.assoc, Subobject.factorThru_arrow] using F.map_rel hxy)

@[reassoc (attr := simp)] theorem inducedLift_inductionMap {R : OmegaCat ρ} (P : OmegaCat ρ)
    (S : Subobject P.carrier) (F : R ⟶ P) (h : S.Factors F.arrow) :
    inducedLift P S F h ≫ P.inductionMap S.arrow = F :=
  OmegaFunctor.ext (Subobject.factorThru_arrow _ _ h)

/-- The inclusion of an induced Ω-category along a monomorphism is a monomorphism. -/
theorem inductionMap_cancel {R : OmegaCat ρ} (P : OmegaCat ρ) (S : Subobject P.carrier)
    {f g : R ⟶ P.induced S.arrow} (h : f ≫ P.inductionMap S.arrow = g ≫ P.inductionMap S.arrow) :
    f = g :=
  OmegaFunctor.ext ((cancel_mono S.arrow).mp (congrArg OmegaFunctor.arrow h))

end OmegaCat

variable [MonoidalClosed C]

namespace IdealSubmonad

variable (D : IdealSubmonad ρ)

/-- Over an internal poset the unit `b ↦ ↓b` is a monomorphism. -/
theorem unit_mono {B : OmegaCat ρ} (sep : B.IsSeparated) : Mono (D.unit B).arrow where
  right_cancellation x y h :=
    sep ((D.unit_fullyFaithful B x y).mp (by rw [h]; exact (D.obj B).refl _))
      ((D.unit_fullyFaithful B y x).mp (by rw [h]; exact (D.obj B).refl _))

/-- Naturality of the unit at itself: `D η_P ∘ η_P = η_{D P} ∘ η_P`. -/
theorem unit_unit (P : OmegaCat ρ) :
    D.unit P ≫ D.map (D.unit P) = D.unit P ≫ D.unit (D.obj P) :=
  (D.monad.η.naturality (D.unit P)).symm

variable (X : D.Algebra)

/-! ## The compact part -/

/-- §11.2: the compact part `K(A)`, the equalizer of `t_A` and `η_A`. -/
def compactLocus (t : X.A ⟶ D.obj X.A) : Subobject X.A.carrier :=
  equalizerSubobject t.arrow (D.unit X.A).arrow

theorem factors_compactLocus (t : X.A ⟶ D.obj X.A) (x : Γ ⟶ X.A.carrier) :
    (D.compactLocus X t).Factors x ↔ x ≫ t.arrow = x ≫ (D.unit X.A).arrow := by
  rw [compactLocus, equalizerSubobject_factors_iff]

/-- The compact part as an internal poset. -/
abbrev compacts (t : X.A ⟶ D.obj X.A) : OmegaCat ρ :=
  X.A.induced (D.compactLocus X t).arrow

/-- The inclusion `k : K(A) → A`. -/
abbrev compactInclusion (t : X.A ⟶ D.obj X.A) : D.compacts X t ⟶ X.A :=
  X.A.inductionMap (D.compactLocus X t).arrow

theorem compacts_separated (t : X.A ⟶ D.obj X.A) : (D.compacts X t).IsSeparated :=
  OmegaCat.induced_separated (D.algebra_separated X) _

/-- The comparison `c_A = a ∘ D k : D K(A) → A`. -/
def compactJoin (t : X.A ⟶ D.obj X.A) : D.obj (D.compacts X t) ⟶ X.A :=
  D.map (D.compactInclusion X t) ≫ X.a

/-- The comparison is an algebra map out of the free algebra on the compact part. -/
def compactJoinHom (t : X.A ⟶ D.obj X.A) : D.monad.free.obj (D.compacts X t) ⟶ X :=
  D.monad.free.map (D.compactInclusion X t) ≫ D.supremum X

@[simp] theorem compactJoinHom_f (t : X.A ⟶ D.obj X.A) :
    (D.compactJoinHom X t).f = D.compactJoin X t := rfl

variable {X}

/-- With `t ⊣ a`, an element is compact iff it belongs to its own approximating ideal. -/
theorem factors_compactLocus_iff_mem {t : X.A ⟶ D.obj X.A} (h : IsAdjoint t X.a)
    (x : Γ ⟶ X.A.carrier) : (D.compactLocus X t).Factors x ↔ D.Mem X.A x (x ≫ t.arrow) := by
  rw [factors_compactLocus]
  constructor
  · intro hx
    rw [hx, D.mem_unit]
    exact X.A.refl x
  · intro hx
    apply D.separated X.A
    · exact D.section_le_unit X (D.adjoint_section X h) x
    · exact (D.unit_relates X.A x _).mpr hx

/-- With `t ⊣ a`, an element is compact iff it is way below itself. -/
theorem factors_compactLocus_iff_wayBelow {t : X.A ⟶ D.obj X.A} (h : IsAdjoint t X.a)
    (x : Γ ⟶ X.A.carrier) : (D.compactLocus X t).Factors x ↔ (D.wayBelow X).Holds x x := by
  rw [D.factors_compactLocus_iff_mem h, D.wayBelow_iff_mem X h]

/-- The compact part does not depend on the choice of approximation map. -/
theorem compactLocus_unique {t t' : X.A ⟶ D.obj X.A} (h : IsAdjoint t X.a)
    (h' : IsAdjoint t' X.a) : D.compactLocus X t = D.compactLocus X t' := by
  rw [Ideal.leftAdjoint_unique (D.separated X.A) h h']

/-- A left adjoint whose right adjoint preserves the selected suprema preserves
self-way-below elements. -/
theorem wayBelow_map_of_adjoint {X Y : D.Algebra} {f : Y.A ⟶ X.A} {g : X.A ⟶ Y.A}
    (h : IsAdjoint f g) (hg : D.map g ≫ Y.a = X.a ≫ g) {y : Γ ⟶ Y.A.carrier}
    (hy : (D.wayBelow Y).Holds y y) :
    (D.wayBelow X).Holds (y ≫ f.arrow) (y ≫ f.arrow) := by
  rw [wayBelow_iff] at hy ⊢
  intro T e I hI
  have h1 : Y.A.relates (e ≫ y) ((I ≫ X.a.arrow) ≫ g.arrow) :=
    ((isAdjoint_iff ..).mp h (e ≫ y) (I ≫ X.a.arrow)).mp
      (by simpa only [Category.assoc] using hI)
  have hg' : X.a.arrow ≫ g.arrow = (D.map g).arrow ≫ Y.a.arrow := by
    rw [← arrow_comp, ← arrow_comp, hg]
  rw [Category.assoc, hg', ← Category.assoc] at h1
  obtain ⟨U, d, hd, x, hx, hrel⟩ := (D.mem_map g _ _).mp (hy e (I ≫ (D.map g).arrow) h1)
  have hfx : X.A.relates ((d ≫ e ≫ y) ≫ f.arrow) x :=
    ((isAdjoint_iff ..).mp h _ x).mpr hrel
  have := hd
  apply D.mem_reflect d
  simpa only [Category.assoc] using D.lower hfx hx

/-- Compact parts are carried along left adjoints whose right adjoints preserve suprema. -/
def compactMap {X Y : D.Algebra} {tY : Y.A ⟶ D.obj Y.A} {tX : X.A ⟶ D.obj X.A}
    (hY : IsAdjoint tY Y.a) (hX : IsAdjoint tX X.a) {f : Y.A ⟶ X.A} {g : X.A ⟶ Y.A}
    (h : IsAdjoint f g) (hg : D.map g ≫ Y.a = X.a ≫ g) :
    D.compacts Y tY ⟶ D.compacts X tX :=
  OmegaCat.inducedLift X.A (D.compactLocus X tX) (D.compactInclusion Y tY ≫ f) (by
    change (D.compactLocus X tX).Factors ((D.compactLocus Y tY).arrow ≫ f.arrow)
    rw [D.factors_compactLocus_iff_wayBelow hX]
    apply D.wayBelow_map_of_adjoint h hg
    rw [← D.factors_compactLocus_iff_wayBelow hY]
    exact Subobject.factors_self _)

@[reassoc (attr := simp)] theorem compactMap_inclusion {X Y : D.Algebra}
    {tY : Y.A ⟶ D.obj Y.A} {tX : X.A ⟶ D.obj X.A}
    (hY : IsAdjoint tY Y.a) (hX : IsAdjoint tX X.a) {f : Y.A ⟶ X.A} {g : X.A ⟶ Y.A}
    (h : IsAdjoint f g) (hg : D.map g ≫ Y.a = X.a ≫ g) :
    D.compactMap hY hX h hg ≫ D.compactInclusion X tX = D.compactInclusion Y tY ≫ f :=
  OmegaCat.inducedLift_inductionMap ..

/-- An algebra isomorphism, as an adjunction of underlying maps. -/
theorem iso_adjoint {X Y : D.Algebra} (φ : Y ≅ X) : IsAdjoint φ.hom.f φ.inv.f := by
  have h₁ : φ.hom.f ≫ φ.inv.f = 𝟙 Y.A := congrArg Monad.Algebra.Hom.f φ.hom_inv_id
  have h₂ : φ.inv.f ≫ φ.hom.f = 𝟙 X.A := congrArg Monad.Algebra.Hom.f φ.inv_hom_id
  constructor
  · change 𝟙 Y.A ≤ φ.hom.f ≫ φ.inv.f
    rw [h₁]
  · change φ.inv.f ≫ φ.hom.f ≤ 𝟙 X.A
    rw [h₂]

/-- Algebra isomorphisms identify compact parts. -/
def compactIso {X Y : D.Algebra} {tY : Y.A ⟶ D.obj Y.A} {tX : X.A ⟶ D.obj X.A}
    (hY : IsAdjoint tY Y.a) (hX : IsAdjoint tX X.a) (φ : Y ≅ X) :
    D.compacts Y tY ≅ D.compacts X tX where
  hom := D.compactMap hY hX (D.iso_adjoint φ) φ.inv.h
  inv := D.compactMap hX hY (D.iso_adjoint φ.symm) φ.hom.h
  hom_inv_id := by
    apply OmegaCat.inductionMap_cancel
    have h₁ : φ.hom.f ≫ φ.inv.f = 𝟙 Y.A := congrArg Monad.Algebra.Hom.f φ.hom_inv_id
    simp only [Category.assoc, compactMap_inclusion, compactMap_inclusion_assoc]
    change D.compactInclusion Y tY ≫ φ.hom.f ≫ φ.inv.f = _
    rw [h₁, Category.comp_id, Category.id_comp]
  inv_hom_id := by
    apply OmegaCat.inductionMap_cancel
    have h₂ : φ.inv.f ≫ φ.hom.f = 𝟙 X.A := congrArg Monad.Algebra.Hom.f φ.inv_hom_id
    simp only [Category.assoc, compactMap_inclusion, compactMap_inclusion_assoc]
    change D.compactInclusion X tX ≫ φ.inv.f ≫ φ.hom.f = _
    rw [h₂, Category.comp_id, Category.id_comp]

@[reassoc (attr := simp)] theorem compactIso_hom_inclusion {X Y : D.Algebra}
    {tY : Y.A ⟶ D.obj Y.A} {tX : X.A ⟶ D.obj X.A}
    (hY : IsAdjoint tY Y.a) (hX : IsAdjoint tX X.a) (φ : Y ≅ X) :
    (D.compactIso hY hX φ).hom ≫ D.compactInclusion X tX =
      D.compactInclusion Y tY ≫ φ.hom.f :=
  D.compactMap_inclusion hY hX (D.iso_adjoint φ) φ.inv.h

/-- The comparison maps are natural along algebra isomorphisms:
`c_X ∘ D ψ = φ ∘ c_Y`. -/
theorem compactJoin_iso {X Y : D.Algebra} {tY : Y.A ⟶ D.obj Y.A} {tX : X.A ⟶ D.obj X.A}
    (hY : IsAdjoint tY Y.a) (hX : IsAdjoint tX X.a) (φ : Y ≅ X) :
    D.map (D.compactIso hY hX φ).hom ≫ D.compactJoin X tX =
      D.compactJoin Y tY ≫ φ.hom.f := by
  have hφ : D.map φ.hom.f ≫ X.a = Y.a ≫ φ.hom.f := φ.hom.h
  rw [compactJoin, compactJoin, ← Category.assoc, ← D.map_comp, compactIso_hom_inclusion,
    D.map_comp, Category.assoc, hφ, Category.assoc]

/-! ## Proposition 11.4 -/

variable (X)

/-- Definition 11.1: an algebra is algebraic when it is isomorphic, as an algebra, to a free
algebra `(D P, μ_P)` on an internal poset `P`. -/
def IsAlgebraic : Prop :=
  ∃ P : OmegaCat ρ, P.IsSeparated ∧ Nonempty (D.monad.free.obj P ≅ X)

/-- On a free algebra the approximation map is `D η_B`. -/
theorem free_adjoint (B : OmegaCat ρ) :
    IsAdjoint (D.map (D.unit B)) (D.monad.free.obj B).a :=
  D.map_unit_adjoint B

/-- Principal ideals are compact in the free algebra: `D η_B ∘ η_B = η_{D B} ∘ η_B`. -/
theorem unit_factors_compactLocus (B : OmegaCat ρ) :
    (D.compactLocus (D.monad.free.obj B) (D.map (D.unit B))).Factors (D.unit B).arrow := by
  rw [D.factors_compactLocus]
  exact congrArg OmegaFunctor.arrow (D.unit_unit B)

/-- On a free algebra over an internal poset the compact elements are the principal
ideals: if `D η_B (I) = η_{D B} (I)`, membership of `I` in the right side gives `b ∈ I` with
`I ⊆ ↓b`, and lower closure gives `I = ↓b`. -/
theorem freeCompactLocus {B : OmegaCat ρ} (sep : B.IsSeparated) :
    D.compactLocus (D.monad.free.obj B) (D.map (D.unit B)) =
      @Subobject.mk _ _ _ _ (D.unit B).arrow (D.unit_mono sep) := by
  have := D.unit_mono sep
  apply eq_of_holds
  intro T K
  constructor
  · intro h
    rw [D.factors_compactLocus] at h
    have hK : D.Mem (D.obj B) K (K ≫ (D.unit (D.obj B)).arrow) := by
      rw [D.mem_unit]
      exact (D.obj B).refl K
    rw [← show K ≫ (D.map (D.unit B)).arrow = K ≫ (D.unit (D.obj B)).arrow from h,
      D.mem_map] at hK
    obtain ⟨U, e, he, b, hb, hrel⟩ := hK
    have := he
    apply holds_of_cover e
    have hb' : e ≫ K = b ≫ (D.unit B).arrow :=
      D.separated B hrel ((D.unit_relates B b _).mpr hb)
    rw [hb']
    exact (Subobject.mk_factors_iff _ _).mpr ⟨b, rfl⟩
  · intro hK
    obtain ⟨b, rfl⟩ := (Subobject.mk_factors_iff _ _).mp hK
    exact Subobject.factors_of_factors_right b (D.unit_factors_compactLocus B)

/-- Over an internal poset the unit is a monomorphism of Ω-categories. -/
theorem unit_cancel {R B : OmegaCat ρ} (sep : B.IsSeparated) {f g : R ⟶ B}
    (h : f ≫ D.unit B = g ≫ D.unit B) : f = g :=
  have := D.unit_mono sep
  OmegaFunctor.ext ((cancel_mono (D.unit B).arrow).mp (congrArg OmegaFunctor.arrow h))

/-- The map `b ↦ ↓b` into the compact part of the free algebra. -/
def freeCompactsHom (B : OmegaCat ρ) : B ⟶ D.compacts (D.monad.free.obj B) (D.map (D.unit B)) :=
  OmegaCat.inducedLift (D.obj B) _ (D.unit B) (D.unit_factors_compactLocus B)

@[reassoc (attr := simp)] theorem freeCompactsHom_inclusion (B : OmegaCat ρ) :
    D.freeCompactsHom B ≫ D.compactInclusion (D.monad.free.obj B) (D.map (D.unit B)) =
      D.unit B :=
  OmegaCat.inducedLift_inductionMap ..

/-- The inverse `K(D B) → B`, reading off the unique generator of a compact ideal. -/
def freeCompactsInv {B : OmegaCat ρ} (sep : B.IsSeparated) :
    D.compacts (D.monad.free.obj B) (D.map (D.unit B)) ⟶ B :=
  have := D.unit_mono sep
  OmegaFunctor.ofArrow (Subobject.ofLEMk _ (D.unit B).arrow (D.freeCompactLocus sep).le) (by
    intro T x y hxy
    have hxy' := (OmegaCat.induced_relates ..).mp hxy
    rw [← Subobject.ofLEMk_comp (D.freeCompactLocus sep).le, ← Category.assoc,
      ← Category.assoc] at hxy'
    exact (D.unit_fullyFaithful B _ _).mp hxy')

@[reassoc (attr := simp)] theorem freeCompactsInv_unit {B : OmegaCat ρ} (sep : B.IsSeparated) :
    D.freeCompactsInv sep ≫ D.unit B =
      D.compactInclusion (D.monad.free.obj B) (D.map (D.unit B)) :=
  have := D.unit_mono sep
  OmegaFunctor.ext (Subobject.ofLEMk_comp _)

/-- Proposition 11.4: `K(D B) ≅ B`, via `b ↦ ↓b`. -/
def freeCompactsIso {B : OmegaCat ρ} (sep : B.IsSeparated) :
    B ≅ D.compacts (D.monad.free.obj B) (D.map (D.unit B)) where
  hom := D.freeCompactsHom B
  inv := D.freeCompactsInv sep
  hom_inv_id := D.unit_cancel sep (by
    rw [Category.assoc, freeCompactsInv_unit, freeCompactsHom_inclusion, Category.id_comp])
  inv_hom_id := OmegaCat.inductionMap_cancel _ _ (by
    rw [Category.assoc, freeCompactsHom_inclusion, freeCompactsInv_unit, Category.id_comp])

/-- On a free algebra over an internal poset the comparison map is an isomorphism; under
`K(D B) ≅ B` it is the identity of `D B`. -/
theorem free_compactJoin_isIso {B : OmegaCat ρ} (sep : B.IsSeparated) :
    IsIso (D.compactJoin (D.monad.free.obj B) (D.map (D.unit B))) := by
  let ι := D.freeCompactsIso sep
  have hc : D.map ι.hom ≫ D.compactJoin (D.monad.free.obj B) (D.map (D.unit B)) = 𝟙 _ := by
    change D.map (D.freeCompactsHom B) ≫ _ = _
    rw [compactJoin, ← Category.assoc, ← D.map_comp, freeCompactsHom_inclusion]
    exact D.monad.right_unit B
  have hi : D.map ι.inv ≫ D.map ι.hom = 𝟙 _ := by
    rw [← D.map_comp, ι.inv_hom_id, D.map_id]
  have he : D.compactJoin (D.monad.free.obj B) (D.map (D.unit B)) = D.map ι.inv := by
    rw [← Category.id_comp (D.compactJoin _ _), ← hi, Category.assoc, hc, Category.comp_id]
  rw [he]
  exact Functor.map_isIso D.functor ι.inv

/-- Proposition 11.4: a split algebra is algebraic iff the comparison `c_A` is an
isomorphism. -/
theorem isAlgebraic_iff_isIso {t : X.A ⟶ D.obj X.A} (h : IsAdjoint t X.a) :
    D.IsAlgebraic X ↔ IsIso (D.compactJoin X t) := by
  constructor
  · rintro ⟨B, sep, ⟨φ⟩⟩
    have := D.free_compactJoin_isIso sep
    let ψ := D.compactIso (D.free_adjoint B) h φ
    have : IsIso φ.hom.f := (D.monad.forget.mapIso φ).isIso_hom
    have : IsIso (D.map ψ.hom) := Functor.map_isIso D.functor ψ.hom
    have : IsIso (D.map ψ.hom ≫ D.compactJoin X t) := by
      rw [D.compactJoin_iso (D.free_adjoint B) h φ]
      infer_instance
    exact IsIso.of_isIso_comp_left (D.map ψ.hom) (D.compactJoin X t)
  · intro hc
    have : IsIso (D.monad.forget.map (D.compactJoinHom X t)) := hc
    have := isIso_of_reflects_iso (D.compactJoinHom X t) D.monad.forget
    exact ⟨D.compacts X t, D.compacts_separated X t, ⟨asIso (D.compactJoinHom X t)⟩⟩

end IdealSubmonad

end EffectiveDomainTheory
