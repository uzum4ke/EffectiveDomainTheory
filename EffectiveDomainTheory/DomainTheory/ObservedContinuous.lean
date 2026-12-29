import EffectiveDomainTheory.DomainTheory.ObservedAlgebraic
import EffectiveDomainTheory.DomainTheory.EffectiveLimits
import EffectiveDomainTheory.OrderTheory.ContinuousRetracts
import Mathlib.CategoryTheory.Idempotents.Karoubi
import Mathlib.Tactic.TFAE

/-!
# Continuous effective dcpos (§15: Theorems 15.5 and 15.8)

A semantic dcpo is continuous when its supremum map has a left adjoint `⇓_D` (§15;
`Ideal.IsContinuous`, with interpolation, from the earlier
draft, as `Ideal.interpolate`).

*Theorem 15.5.* For an effective dcpo `D` the following are equivalent:
1. its underlying dcpo is continuous;
2. `sup_D` has a left adjoint in `OPre_Σ(E)`, `⇓_D ⊣ sup_D ⊣ y_D`;
3. `D` is an effective retract `D ⇄ T̂P` whose idempotent is deflationary, that is, `D` is
   (isomorphic to) the splitting of a deflationary idempotent on a free `T̂`-algebra.

For continuous `D` the observations satisfy `U†(⇓x) = U(x)` (15.2). This is Scott openness at
`x = sup ⇓x`, so `⇓_D` preserves observations. Interpolation makes it preserve directed
suprema, so `⇓_D` and `sup_D` are effective maps with `⇓ sup ≤ id`. Conversely, a retract of
a free algebra is continuous by the retract argument of §9, whether or not the idempotent is
deflationary.

*Theorem 15.8.* Finite limits split idempotents (the equalizer of `e` and `id`,
Proposition 14.5). The comparison `J : Kl(T̂) → EDcpo_Σ` is fully faithful and locally
ordered (Theorem 15.3). Splitting `J(p)` for each `(P, p)` in `Kar Kl(T̂)` gives a fully
faithful, locally ordered functor `Kar Kl(T̂) → Cont_Σ(E)`. It is essentially surjective
because every continuous `D` splits `⇓_D ∘ sup_D` on `T̂D`.
-/

noncomputable section

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits CategoryTheory.Idempotents
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open IndexedLogic Upper OmegaFunctor

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω Γ Δ : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}

namespace EffectiveDcpo

/-! ## Theorem 15.5 -/

variable (D : EffectiveDcpo ρ σ) (h : Ideal.IsContinuous (dcpo D))

/-- (15.2): `U†(⇓x) = U(x)` for `U ∈ O_D`, Scott openness at `x = sup ⇓x`. -/
theorem dagger_approximation {U : Γ ⟶ (Upper.obj D.A.carrier).carrier}
    (hU : D.A.obs.Factors U) :
    U ≫ dagger D.A.carrier ≫ comap (Ideal.approximation (dcpo D) h.ideal) = U := by
  have hs : U ≫ comap (dcpo D).a = U ≫ dagger (dcpo D).A := scott D hU
  rw [← Category.assoc]
  change (U ≫ dagger (dcpo D).A) ≫ _ = _
  rw [← hs, Category.assoc, ← comap_comp, h.reconstruct, comap_id, Category.comp_id]

/-- `⇓_D : D → T̂D` preserves observations, by (15.2). -/
def approximationHom : D.A ⟶ (ObservedPreorder.completionMonad.free.obj D.A).A :=
  ⟨Ideal.approximation (dcpo D) h.ideal, fun _ W hW => by
    obtain ⟨U, hU, rfl⟩ := (factors_daggerObs _).mp hW
    rw [Category.assoc, dagger_approximation D h hU]
    exact hU⟩

/-- `⇓_D` is an effective map: by interpolation it preserves directed suprema. -/
def approximationMap : D ⟶ ObservedPreorder.completionMonad.free.obj D.A where
  f := approximationHom D h
  h := ObservedPreorder.hom_ext (Ideal.approximationScott (dcpo D) h).h

/-- `sup_D : T̂D → D`. -/
def supremumMap : ObservedPreorder.completionMonad.free.obj D.A ⟶ D where
  f := D.a
  h := D.assoc.symm

/-- `sup_D ∘ ⇓_D = id`. -/
theorem approximation_retract : approximationMap D h ≫ supremumMap D = 𝟙 D :=
  Monad.Algebra.Hom.ext (ObservedPreorder.hom_ext h.reconstruct)

/-- `⇓_D ∘ sup_D ≤ id`. -/
theorem approximation_deflationary : supremumMap D ≫ approximationMap D h ≤ 𝟙 _ :=
  Ideal.approximation_deflationary (dcpo D) h

/-- A retract of a free effective dcpo is continuous. -/
theorem continuous_of_retract {P : ObservedPreorder ρ σ}
    {s : D ⟶ ObservedPreorder.completionMonad.free.obj P}
    {q : ObservedPreorder.completionMonad.free.obj P ⟶ D} (hsq : s ≫ q = 𝟙 D) :
    Ideal.IsContinuous (dcpo D) :=
  Ideal.continuous_of_free_retract (P := P.carrier) (s := dcpoMap s) (q := dcpoMap q)
    (Monad.Algebra.Hom.ext (congrArg (fun k => k.f.map) hsq))

/-- Theorem 15.5 (continuous recognition). -/
theorem continuous_tfae : List.TFAE
    [Ideal.IsContinuous (dcpo D),
      ∃ t : D.A ⟶ (ObservedPreorder.completionMonad.free.obj D.A).A, IsAdjoint t.map D.a.map,
      ∃ (P : ObservedPreorder ρ σ) (s : D ⟶ ObservedPreorder.completionMonad.free.obj P)
        (q : ObservedPreorder.completionMonad.free.obj P ⟶ D), s ≫ q = 𝟙 D ∧ q ≫ s ≤ 𝟙 _] := by
  tfae_have 1 → 2 := fun h => ⟨approximationHom D h, Ideal.approximation_adj (dcpo D) h⟩
  tfae_have 2 → 1 := fun ⟨t, ht⟩ => (Ideal.continuous_iff_adjoint (dcpo D)).mpr ⟨t.map, ht⟩
  tfae_have 1 → 3 := fun h => ⟨D.A, approximationMap D h, supremumMap D,
    approximation_retract D h, approximation_deflationary D h⟩
  tfae_have 3 → 1 := fun ⟨_, _, _, hsq, _⟩ => continuous_of_retract D hsq
  tfae_finish

end EffectiveDcpo

/-! ## Splitting idempotents -/

section Splitting

variable {𝒞 : Type*} [Category 𝒞] {X Y : 𝒞}

/-- A splitting of `e`: `e = project ≫ inclusion` with `inclusion ≫ project = id`. -/
structure Splitting (e : X ⟶ X) where
  obj : 𝒞
  inclusion : obj ⟶ X
  project : X ⟶ obj
  split : inclusion ≫ project = 𝟙 obj
  idempotent : project ≫ inclusion = e

attribute [reassoc] Splitting.split Splitting.idempotent

/-- Finite limits split idempotents: `e` splits through the equalizer of `e` and `id`. -/
def equalizerSplitting [HasEqualizers 𝒞] (e : X ⟶ X) (he : e ≫ e = e) : Splitting e where
  obj := equalizer e (𝟙 X)
  inclusion := equalizer.ι e (𝟙 X)
  project := equalizer.lift e (by rw [he, Category.comp_id])
  split := equalizer.hom_ext (by
    rw [Category.assoc, equalizer.lift_ι, equalizer.condition, Category.comp_id,
      Category.id_comp])
  idempotent := equalizer.lift_ι _ _

variable {e : X ⟶ X} {d : Y ⟶ Y}

theorem Splitting.split_id (s : Splitting e) : s.inclusion ≫ e ≫ s.project = 𝟙 s.obj :=
  calc
    _ = s.inclusion ≫ (s.project ≫ s.inclusion) ≫ s.project :=
      congrArg (fun u => s.inclusion ≫ u ≫ s.project) s.idempotent.symm
    _ = _ := by simp only [Category.assoc, s.split_assoc, s.split]

theorem Splitting.compatible (s : Splitting e) (t : Splitting d) (g : s.obj ⟶ t.obj) :
    e ≫ (s.project ≫ g ≫ t.inclusion) ≫ d = s.project ≫ g ≫ t.inclusion :=
  calc
    _ = (s.project ≫ s.inclusion) ≫ (s.project ≫ g ≫ t.inclusion) ≫
        (t.project ≫ t.inclusion) :=
      congrArg₂ (fun a b => a ≫ (s.project ≫ g ≫ t.inclusion) ≫ b) s.idempotent.symm
        t.idempotent.symm
    _ = _ := by simp only [Category.assoc, s.split_assoc, t.split_assoc]

theorem Splitting.transport_back (s : Splitting e) (t : Splitting d) (g : s.obj ⟶ t.obj) :
    s.inclusion ≫ (s.project ≫ g ≫ t.inclusion) ≫ t.project = g := by
  simp only [Category.assoc, s.split_assoc, t.split, Category.comp_id]

end Splitting

/-! ## Theorem 15.8 -/

variable (ρ σ) in
/-- `Cont_Σ(E)`: effective dcpos with continuous underlying dcpo. -/
abbrev ContinuousEffectiveDcpo :=
  ObjectProperty.FullSubcategory fun D : EffectiveDcpo ρ σ =>
    Ideal.IsContinuous (EffectiveDcpo.dcpo D)

instance {A B : ContinuousEffectiveDcpo ρ σ} : Preorder (A ⟶ B) where
  le f g := f.hom ≤ g.hom
  le_refl f := le_refl f.hom
  le_trans _ _ _ h k := le_trans h k

/-- The free-algebra comparison `J : Kl(T̂) → EDcpo_Σ`, `J(P) = T̂P`, `J(m) = m♯`. -/
abbrev freeComparison : ObservedKleisli ρ σ ⥤ EffectiveDcpo ρ σ := kleisliComparison _

/-- `J` identifies hom-orders as well as hom-sets. -/
theorem freeComparison_order {A B : ObservedKleisli ρ σ} (f g : A ⟶ B) :
    freeComparison.map f ≤ freeComparison.map g ↔ f ≤ g :=
  kleisliToAlgebraic_order f g

theorem effective_comp_mono {X Y Z : EffectiveDcpo ρ σ} {f f' : X ⟶ Y} {g g' : Y ⟶ Z}
    (hf : f ≤ f') (hg : g ≤ g') : f ≫ g ≤ f' ≫ g' :=
  OmegaFunctor.comp_mono hf hg

/-- The splitting of `J(p)` for `(P, p)` in `Kar Kl(T̂)`, through an equalizer. -/
def splitKar (A : Karoubi (ObservedKleisli ρ σ)) : Splitting (freeComparison.map A.p) :=
  equalizerSplitting _ (by rw [← Functor.map_comp, A.idem])

@[reassoc] theorem absorb_left {A B : Karoubi (ObservedKleisli ρ σ)} (f : A ⟶ B) :
    (splitKar A).project ≫ (splitKar A).inclusion ≫ freeComparison.map f.f =
      freeComparison.map f.f := by
  rw [← Category.assoc, (splitKar A).idempotent, ← Functor.map_comp, Karoubi.p_comp]

theorem absorb_right {A B : Karoubi (ObservedKleisli ρ σ)} (f : A ⟶ B) :
    freeComparison.map f.f ≫ (splitKar B).project ≫ (splitKar B).inclusion =
      freeComparison.map f.f := by
  rw [(splitKar B).idempotent, ← Functor.map_comp, Karoubi.comp_p]

theorem transport_forward {A B : Karoubi (ObservedKleisli ρ σ)} (f : A ⟶ B) :
    (splitKar A).project ≫
      ((splitKar A).inclusion ≫ freeComparison.map f.f ≫ (splitKar B).project) ≫
      (splitKar B).inclusion = freeComparison.map f.f := by
  calc
    _ = (splitKar A).project ≫ (splitKar A).inclusion ≫
        (freeComparison.map f.f ≫ (splitKar B).project ≫ (splitKar B).inclusion) := by
      simp only [Category.assoc]
    _ = _ := by rw [absorb_right, absorb_left]

/-- `Kar Kl(T̂) → Cont_Σ(E)`: split `J(p)`. -/
abbrev karoubiToContinuous : Karoubi (ObservedKleisli ρ σ) ⥤ ContinuousEffectiveDcpo ρ σ where
  obj A := ⟨(splitKar A).obj, EffectiveDcpo.continuous_of_retract _ (splitKar A).split⟩
  map f := ⟨(splitKar _).inclusion ≫ freeComparison.map f.f ≫ (splitKar _).project⟩
  map_id A := by
    apply ObjectProperty.hom_ext
    change (splitKar A).inclusion ≫ freeComparison.map A.p ≫ (splitKar A).project = 𝟙 _
    exact (splitKar A).split_id
  map_comp f g := by
    apply ObjectProperty.hom_ext
    change (splitKar _).inclusion ≫ freeComparison.map (f.f ≫ g.f) ≫ (splitKar _).project =
      ((splitKar _).inclusion ≫ freeComparison.map f.f ≫ (splitKar _).project) ≫
        (splitKar _).inclusion ≫ freeComparison.map g.f ≫ (splitKar _).project
    simp only [Functor.map_comp, Category.assoc, absorb_left_assoc g]

private def unsplitMap {A B : Karoubi (ObservedKleisli ρ σ)}
    (g : karoubiToContinuous.obj A ⟶ karoubiToContinuous.obj B) : A ⟶ B where
  f := (kleisliComparisonFullyFaithful _).preimage
    ((splitKar A).project ≫ g.hom ≫ (splitKar B).inclusion)
  comm := by
    apply (kleisliComparisonFullyFaithful _).map_injective
    rw [Functor.map_comp, Functor.map_comp, (kleisliComparisonFullyFaithful _).map_preimage]
    exact (splitKar A).compatible (splitKar B) g.hom

/-- The splitting functor is fully faithful. -/
def karoubiToContinuousFullyFaithful : (karoubiToContinuous (ρ := ρ) (σ := σ)).FullyFaithful where
  preimage := unsplitMap
  map_preimage g := by
    apply ObjectProperty.hom_ext
    change (splitKar _).inclusion ≫ freeComparison.map (unsplitMap g).f ≫ (splitKar _).project =
      g.hom
    rw [unsplitMap, (kleisliComparisonFullyFaithful _).map_preimage]
    exact (splitKar _).transport_back _ g.hom
  preimage_map f := by
    apply Karoubi.Hom.ext
    apply (kleisliComparisonFullyFaithful _).map_injective
    rw [unsplitMap, (kleisliComparisonFullyFaithful _).map_preimage]
    exact transport_forward f

/-- Every continuous effective dcpo splits the deflationary idempotent `⇓_D ∘ sup_D` on
`T̂D`. -/
instance : (karoubiToContinuous (ρ := ρ) (σ := σ)).EssSurj where
  mem_essImage D := by
    let P := Kleisli.mk (ObservedPreorder.completionMonad (ρ := ρ) (σ := σ)) D.obj.A
    let j : D.obj ⟶ freeComparison.obj P := EffectiveDcpo.approximationMap D.obj D.property
    let q : freeComparison.obj P ⟶ D.obj := EffectiveDcpo.supremumMap D.obj
    have h : j ≫ q = 𝟙 D.obj := EffectiveDcpo.approximation_retract D.obj D.property
    let e : freeComparison.obj P ⟶ freeComparison.obj P := q ≫ j
    let r := (kleisliComparisonFullyFaithful _).preimage e
    have hr : freeComparison.map r = q ≫ j := (kleisliComparisonFullyFaithful _).map_preimage e
    have ir : r ≫ r = r := by
      apply (kleisliComparisonFullyFaithful _).map_injective
      rw [Functor.map_comp, hr, Category.assoc, ← Category.assoc j, h, Category.id_comp]
    let A : Karoubi (ObservedKleisli ρ σ) := ⟨P, r, ir⟩
    let S := splitKar A
    have hqj : q ≫ j = freeComparison.map A.p := hr.symm
    have hsj : S.project ≫ S.inclusion = q ≫ j := S.idempotent.trans hqj.symm
    let i : S.obj ≅ D.obj :=
      { hom := S.inclusion ≫ q
        inv := j ≫ S.project
        hom_inv_id := by
          calc
            _ = S.inclusion ≫ (q ≫ j) ≫ S.project := by simp only [Category.assoc]
            _ = S.inclusion ≫ freeComparison.map A.p ≫ S.project :=
              congrArg (fun u => S.inclusion ≫ u ≫ S.project) hqj
            _ = _ := S.split_id
        inv_hom_id := by
          calc
            _ = j ≫ (S.project ≫ S.inclusion) ≫ q := by simp only [Category.assoc]
            _ = j ≫ (q ≫ j) ≫ q := congrArg (fun u => j ≫ u ≫ q) hsj
            _ = (j ≫ q) ≫ (j ≫ q) := by simp only [Category.assoc]
            _ = _ := by simp only [h, Category.id_comp] }
    exact ⟨A, ⟨ObjectProperty.isoMk _ (X := karoubiToContinuous.obj A) (Y := D) i⟩⟩

/-- Theorem 15.8 (idempotent-completion description): `Kar Kl(T̂) ≃ Cont_Σ(E)`. -/
def continuousEquiv : Karoubi (ObservedKleisli ρ σ) ≌ ContinuousEffectiveDcpo ρ σ := by
  letI : (karoubiToContinuous (ρ := ρ) (σ := σ)).IsEquivalence :=
    ⟨karoubiToContinuousFullyFaithful.faithful, karoubiToContinuousFullyFaithful.full,
      inferInstance⟩
  exact karoubiToContinuous.asEquivalence

instance {A B : Karoubi (ObservedKleisli ρ σ)} : Preorder (A ⟶ B) where
  le f g := f.f ≤ g.f
  le_refl f := le_refl f.f
  le_trans _ _ _ h k := le_trans h k

/-- Theorem 15.8: the equivalence is locally ordered. -/
theorem karoubiToContinuous_order {A B : Karoubi (ObservedKleisli ρ σ)} (f g : A ⟶ B) :
    karoubiToContinuous.map f ≤ karoubiToContinuous.map g ↔ f ≤ g := by
  constructor
  · intro h
    apply (freeComparison_order f.f g.f).mp
    change (splitKar A).inclusion ≫ freeComparison.map f.f ≫ (splitKar B).project ≤
      (splitKar A).inclusion ≫ freeComparison.map g.f ≫ (splitKar B).project at h
    have hh := effective_comp_mono (le_refl (splitKar A).project)
      (effective_comp_mono h (le_refl (splitKar B).inclusion))
    rwa [transport_forward, transport_forward] at hh
  · intro h
    have hm := (freeComparison_order f.f g.f).mpr h
    exact effective_comp_mono (le_refl (splitKar A).inclusion)
      (effective_comp_mono hm (le_refl (splitKar B).project))

end EffectiveDomainTheory
