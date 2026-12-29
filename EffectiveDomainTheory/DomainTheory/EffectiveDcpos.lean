import EffectiveDomainTheory.DomainTheory.LiftedCompletion

/-!
# Effective dcpos (§13: Theorem 13.5, Proposition 13.6)

An upper predicate `U` on an internal dcpo `D` is Scott open, in the form (13.3),

  `U(sup I) ⇔ ∃x [I(x) ∧ U(x)]`,

exactly when `sup* U = U†` as arrows `Γ → Up(Idl D)`. This agrees with Scott openness
of the corresponding family in the sense of §8.3.

Theorem 13.5 (algebra recognition): a `T̂`-algebra is an internal dcpo whose specified
observations are Scott open, and its maps are the Scott-continuous maps preserving the
observations by inverse image. Effectiveness of `sup` gives, for `U ∈ O_D`, some
`V ∈ O_D` with `sup* U = V†`; restricting along `y` gives `U = V` by the unit law and
the trace identity of (13.2). Conversely (13.3) makes `sup` observation preserving.
The comparison is an isomorphism of categories, packaged as an equivalence.

Proposition 13.6 (effective free extension): the free extension bijection restricts to
`EDcpoΣ(T̂(P, O_P), D) ≅ OPreΣ((P, O_P), (D, O_D))`, as an order isomorphism, and the
extension of `f` satisfies `U(f♯ I) ⇔ (f* U)†(I)` for each `U ∈ O_D`.
-/

noncomputable section

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open IndexedLogic InternalLogic

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω Γ Δ : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}

namespace Ideal

/-- Members of an ideal lie below its supremum. -/
theorem le_sup (D : Algebra ρ) {I : Γ ⟶ (obj D.A).carrier} {p : Γ ⟶ D.A.carrier}
    (h : Mem D.A p I) : D.A.relates p (I ≫ D.a.arrow) := by
  have hh := (algebra_sup_le D I (I ≫ D.a.arrow)).mp (D.A.refl _) (𝟙 Γ) p
    (by rwa [Category.id_comp])
  rwa [Category.id_comp] at hh

end Ideal

namespace Upper

/-- (13.3): `U` is Scott open on the dcpo `D` when `U(sup I) ⇔ ∃x [I(x) ∧ U(x)]`, that
is `sup* U = U†`. -/
def IsScott (D : Ideal.Algebra ρ) (U : Γ ⟶ (obj D.A).carrier) : Prop :=
  U ≫ comap D.a = U ≫ dagger D.A

theorem IsScott.substitute {D : Ideal.Algebra ρ} {U : Γ ⟶ (obj D.A).carrier}
    (h : IsScott D U) (e : Δ ⟶ Γ) : IsScott D (e ≫ U) := by
  rw [IsScott, Category.assoc, Category.assoc, h]

/-- Scott openness in the form (13.3) is Scott openness of the family `{x | U(x)}`. -/
theorem isScott_iff_isOpen (D : Ideal.Algebra ρ) (U : Γ ⟶ (obj D.A).carrier) :
    IsScott D U ↔ Scott.IsOpen D (Family.changeParam (family D.A) U) := by
  constructor
  · intro h
    refine ⟨fun _ j p q hpq hp => ?_, fun j I hI => ?_⟩
    · rw [Family.holds_changeParam] at hp ⊢
      exact upper D.A hpq hp
    · rw [Family.holds_changeParam] at hI
      have h' : Mem (Ideal.obj D.A) I ((j ≫ U) ≫ comap D.a) := (mem_comap ..).mpr hI
      rw [Category.assoc, h, ← Category.assoc, mem_dagger] at h'
      exact h'.map fun _ e ⟨p, hp, hpU⟩ => ⟨p, hp, by
        rw [Family.holds_changeParam, Category.assoc]
        exact hpU⟩
  · intro h
    refine ext (Ideal.obj D.A) fun _ e I => ?_
    rw [← Category.assoc, mem_comap, ← Category.assoc, mem_dagger]
    constructor
    · intro hI
      exact (h.inaccessible e I (by rw [Family.holds_changeParam]; exact hI)).map
        fun _ d ⟨p, hp, hpU⟩ => ⟨p, hp, by
          rw [Family.holds_changeParam] at hpU
          rwa [Category.assoc] at hpU⟩
    · rintro ⟨_, d, _, p, hp, hpU⟩
      apply Family.reflect d
      have hle : D.A.relates p (d ≫ I ≫ D.a.arrow) := by
        simpa only [Category.assoc] using Ideal.le_sup D hp
      exact upper D.A hle hpU

/-- A Scott-open upper predicate is the extension of its own trace. -/
theorem IsScott.mem_dagger {D : Ideal.Algebra ρ} {U : Γ ⟶ (obj D.A).carrier}
    (h : IsScott D U) {O : Subobject (obj D.A).carrier} (hU : O.Factors U) :
    (daggerObs D.A O).Factors (U ≫ comap D.a) := by
  rw [h]
  exact dagger_mem_daggerObs hU

end Upper

open Upper

namespace EffectiveDcpo

/-- The underlying internal dcpo (an algebra for ideal completion, Theorem 8.5). -/
abbrev dcpo (X : EffectiveDcpo ρ σ) : Ideal.Algebra ρ where
  A := X.A.carrier
  a := X.a.map
  unit := congrArg ObservedPreorder.Hom.map X.unit
  assoc := congrArg ObservedPreorder.Hom.map X.assoc

/-- The underlying Scott-continuous map of an effective map. -/
@[simps] def dcpoMap {X Y : EffectiveDcpo ρ σ} (f : X ⟶ Y) : dcpo X ⟶ dcpo Y where
  f := f.f.map
  h := congrArg ObservedPreorder.Hom.map f.h

/-- The forgetful functor to internal dcpos. -/
@[simps] def toDcpo : EffectiveDcpo ρ σ ⥤ Ideal.Algebra ρ where
  obj := dcpo
  map := dcpoMap

/-- Theorem 13.5, first half: the observations of an effective dcpo are Scott open. -/
theorem scott (X : EffectiveDcpo ρ σ) {U : Γ ⟶ (obj X.A.carrier).carrier}
    (hU : X.A.obs.Factors U) : IsScott (dcpo X) U := by
  obtain ⟨V, _, hV⟩ := (factors_daggerObs _).mp (X.a.preserves U hU)
  have hunit : Ideal.yoneda X.A.carrier ≫ X.a.map = 𝟙 _ :=
    congrArg ObservedPreorder.Hom.map X.unit
  have hVU : V = U := by
    have h := congrArg (· ≫ comap (Ideal.yoneda X.A.carrier)) hV
    simp only [Category.assoc, dagger_comap_yoneda', Category.comp_id] at h
    rw [h, ← comap_comp, hunit, comap_id, Category.comp_id]
  change U ≫ comap X.a.map = U ≫ dagger X.A.carrier
  rw [← hV, hVU]

/-- `O_D ⊆ Sc(D)`: each observation is a Scott-open family in the sense of §8.3. -/
theorem obs_isOpen (X : EffectiveDcpo ρ σ) {U : Γ ⟶ (obj X.A.carrier).carrier}
    (hU : X.A.obs.Factors U) :
    Scott.IsOpen (dcpo X) (Family.changeParam (family (dcpo X).A) U) :=
  (isScott_iff_isOpen (dcpo X) U).mp (scott X hU)

end EffectiveDcpo

/-- An internal dcpo with an observation structure `O_D ⊆ Sc(D)` of Scott opens. -/
structure ObservedDcpo (ρ : SubobjectRepresentableBy Ω) (σ : Subobject Ω) where
  dcpo : Ideal.Algebra ρ
  obs : Subobject (Upper.obj dcpo.A).carrier
  isObservation : IsObservationStructure σ dcpo.A obs
  scott : ∀ ⦃T : C⦄ (U : T ⟶ (Upper.obj dcpo.A).carrier), obs.Factors U → IsScott dcpo U

namespace ObservedDcpo

/-- A Scott-continuous map preserving the specified observations by inverse image. -/
@[ext] structure Hom (X Y : ObservedDcpo ρ σ) where
  map : X.dcpo ⟶ Y.dcpo
  preserves : ∀ ⦃T : C⦄ (V : T ⟶ (Upper.obj Y.dcpo.A).carrier),
    Y.obs.Factors V → X.obs.Factors (V ≫ comap map.f)

instance : Category (ObservedDcpo ρ σ) where
  Hom := Hom
  id X := ⟨𝟙 X.dcpo, fun _ V hV => by
    rwa [Monad.Algebra.id_f, comap_id, Category.comp_id]⟩
  comp f g := ⟨f.map ≫ g.map, fun _ V hV => by
    rw [Monad.Algebra.comp_f, comap_comp, ← Category.assoc]
    exact f.preserves _ (g.preserves V hV)⟩
  id_comp f := Hom.ext (Category.id_comp f.map)
  comp_id f := Hom.ext (Category.comp_id f.map)
  assoc f g h := Hom.ext (Category.assoc f.map g.map h.map)

@[ext] theorem hom_ext {X Y : ObservedDcpo ρ σ} {f g : X ⟶ Y} (h : f.map.f = g.map.f) :
    f = g :=
  Hom.ext (Monad.Algebra.Hom.ext h)

@[simp] theorem id_map (X : ObservedDcpo ρ σ) : (𝟙 X : X ⟶ X).map = 𝟙 X.dcpo := rfl

@[simp] theorem comp_map {X Y Z : ObservedDcpo ρ σ} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).map = f.map ≫ g.map := rfl

end ObservedDcpo

namespace EffectiveDcpo

/-- An effective dcpo as a dcpo with Scott-open observations. -/
@[simps] def toObservedDcpo : EffectiveDcpo ρ σ ⥤ ObservedDcpo ρ σ where
  obj X :=
    { dcpo := dcpo X
      obs := X.A.obs
      isObservation := X.A.isObservation
      scott := fun _ _ hU => scott X hU }
  map f := ⟨dcpoMap f, f.f.preserves⟩

/-- A dcpo with Scott-open observations as a `T̂`-algebra: (13.3) makes `sup` preserve the
observations. -/
@[simps] def ofObservedDcpo : ObservedDcpo ρ σ ⥤ EffectiveDcpo ρ σ where
  obj X :=
    { A := ⟨X.dcpo.A, X.obs, X.isObservation⟩
      a := ⟨X.dcpo.a, fun _ U hU => (X.scott U hU).mem_dagger hU⟩
      unit := ObservedPreorder.hom_ext X.dcpo.unit
      assoc := ObservedPreorder.hom_ext X.dcpo.assoc }
  map f :=
    { f := ⟨f.map.f, f.preserves⟩
      h := ObservedPreorder.hom_ext f.map.h }

/-- Theorem 13.5 (algebra recognition): effective dcpos are internal dcpos with an
observation structure of Scott opens, and effective maps are the Scott-continuous maps
preserving observations by inverse image. -/
def equivObservedDcpo : EffectiveDcpo ρ σ ≌ ObservedDcpo ρ σ where
  functor := toObservedDcpo
  inverse := ofObservedDcpo
  unitIso := NatIso.ofComponents (fun X => Iso.refl X) fun _ =>
    (Category.comp_id _).trans (Category.id_comp _).symm
  counitIso := NatIso.ofComponents (fun X => Iso.refl X) fun _ =>
    (Category.comp_id _).trans (Category.id_comp _).symm
  functor_unitIso_comp _ := ObservedDcpo.hom_ext (Category.comp_id _)

/-- The two constructions are mutually inverse on objects. -/
theorem ofObservedDcpo_toObservedDcpo (X : EffectiveDcpo ρ σ) :
    ofObservedDcpo.obj (toObservedDcpo.obj X) = X := rfl

theorem toObservedDcpo_ofObservedDcpo (X : ObservedDcpo ρ σ) :
    toObservedDcpo.obj (ofObservedDcpo.obj X) = X := rfl

section FreeExtension

variable (X : ObservedPreorder ρ σ) (D : EffectiveDcpo ρ σ)

theorem homEquiv_map (h : ObservedPreorder.completionMonad.free.obj X ⟶ D) :
    ((ObservedPreorder.completionMonad.adj.homEquiv X D) h).map =
      Ideal.yoneda X.carrier ≫ h.f.map := by
  dsimp only [Monad.adj]
  rw [Adjunction.mkOfHomEquiv_homEquiv]
  rfl

theorem homEquiv_symm_map (g : X ⟶ D.A) :
    ((ObservedPreorder.completionMonad.adj.homEquiv X D).symm g).f.map =
      Ideal.completionFunctor.map g.map ≫ D.a.map := by
  dsimp only [Monad.adj]
  rw [Adjunction.mkOfHomEquiv_homEquiv]
  rfl

/-- Proposition 13.6 (effective free extension), as a locally ordered bijection
`EDcpoΣ(T̂(P, O_P), D) ≅ OPreΣ((P, O_P), (D, O_D))`. -/
def freeExtension :
    (ObservedPreorder.completionMonad.free.obj X ⟶ D) ≃o (X ⟶ D.A) where
  toEquiv := ObservedPreorder.completionMonad.adj.homEquiv X D
  map_rel_iff' := by
    intro f g
    change (ObservedPreorder.completionMonad.adj.homEquiv X D f).map ≤
      (ObservedPreorder.completionMonad.adj.homEquiv X D g).map ↔ f.f.map ≤ g.f.map
    constructor
    · intro h
      have ih := OmegaFunctor.comp_mono (Ideal.map_monotone h) (le_rfl (a := D.a.map))
      change Ideal.completionFunctor.map
          (ObservedPreorder.completionMonad.adj.homEquiv X D f).map ≫ D.a.map ≤
        Ideal.completionFunctor.map
          (ObservedPreorder.completionMonad.adj.homEquiv X D g).map ≫ D.a.map at ih
      rw [← homEquiv_symm_map, ← homEquiv_symm_map, Equiv.symm_apply_apply,
        Equiv.symm_apply_apply] at ih
      exact ih
    · intro h
      rw [homEquiv_map, homEquiv_map]
      exact OmegaFunctor.comp_mono (le_rfl (a := Ideal.yoneda X.carrier)) h

/-- The extension `f♯ = sup ∘ Tf` underlying Proposition 13.6. -/
theorem freeExtension_symm_map (g : X ⟶ D.A) :
    ((freeExtension X D).symm g).f.map = Ideal.completionFunctor.map g.map ≫ D.a.map :=
  homEquiv_symm_map X D g

theorem freeExtension_map (h : ObservedPreorder.completionMonad.free.obj X ⟶ D) :
    (freeExtension X D h).map = Ideal.yoneda X.carrier ≫ h.f.map :=
  homEquiv_map X D h

/-- The observation formula of Proposition 13.6: `U(f♯ I) ⇔ (f* U)†(I)` for `U ∈ O_D`. -/
theorem observation_freeExtension (g : X ⟶ D.A) {U : Γ ⟶ (obj D.A.carrier).carrier}
    (hU : D.A.obs.Factors U) :
    U ≫ comap ((freeExtension X D).symm g).f.map = (U ≫ comap g.map) ≫ dagger X.carrier := by
  rw [freeExtension_symm_map, comap_comp, ← Category.assoc]
  change (U ≫ comap (dcpo D).a) ≫ _ = _
  rw [scott D hU, Category.assoc, dagger_lowerImage, Category.assoc]

end FreeExtension

end EffectiveDcpo

end EffectiveDomainTheory
