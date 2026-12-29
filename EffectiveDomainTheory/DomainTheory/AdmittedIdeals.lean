import EffectiveDomainTheory.DomainTheory.IdealSubmonad
import EffectiveDomainTheory.OrderTheory.IdealPairing
import EffectiveDomainTheory.Foundations.TruthValues

/-!
# Σ-admissible ideals (§10, Definition 10.2 and Theorem 10.3)

`Σ` is a subobject `i : Σ ↪ Ω`, ordered as a subobject of `Ω`. In the effective topos it is
the Rosolini dominance; Definition 10.2 and Theorem 10.3 use no dominance law. The semidecidable
upper predicates `UΣ P = Pos(P, Σ)` are the monotone maps `P → Σ`, an internal subobject of
the function space `Σ^P`. An ideal pairs with them by

  `χ_I(u) = ∃p [I(p) ∧ u(p)]`,

the flat pairing of §8 with the upper presheaf of `u`. Definition 10.2 pulls back
`i^{UΣ P} : Σ^{UΣ P} ↪ Ω^{UΣ P}` along the curried pairing `χ_P`. An ideal is admitted when
its pairing with every semidecidable upper predicate lies in `Σ`, in every context.

Each closure property is an identity of pairings (the proof of Theorem 10.3): for a
principal ideal `χ_{↓p}(u) = u(p)`, for a lower image `χ_{(J f)I}(v) = χ_I(v f)`, for a
slice `χ_{I×{a}}(w) = χ_I(w(-, a))`, and for a union `χ_{μ(I)}(u) = χ_I(û)` (10.1). The
identities are equalities of truth values, tested where they hold. No admitted ideal is
asserted to be overt, and no membership in an admitted ideal is asserted to be semidecidable.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open IndexedLogic

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω Γ Δ : C} {ρ : SubobjectRepresentableBy Ω}

namespace Truth

theorem holds_comp (x : Γ ⟶ Δ) (f : Δ ⟶ Ω) :
    Holds ρ (x ≫ f) ↔ (ρ.homEquiv f).Factors x := by
  rw [← pull_value, holds_pull]

/-- Truth values in context are determined by where they hold. -/
theorem ext {a b : Γ ⟶ Ω}
    (h : ∀ ⦃T : C⦄ (e : T ⟶ Γ), Holds ρ (e ≫ a) ↔ Holds ρ (e ≫ b)) : a = b :=
  separated ρ ((relates_iff ρ a b).mpr fun _ e => (h e).mp)
    ((relates_iff ρ b a).mpr fun _ e => (h e).mpr)

end Truth

namespace OmegaCat

theorem evalAt_curry {P Q : OmegaCat ρ} (g : P.carrier ⊗ Γ ⟶ Q.carrier) (x : Δ ⟶ P.carrier)
    (e : Δ ⟶ Γ) : evalAt (P := P) (Q := Q) x (e ≫ MonoidalClosed.curry g) = lift x e ≫ g := by
  unfold evalAt
  rw [← lift_whiskerLeft, Category.assoc, ← MonoidalClosed.uncurry_eq,
    MonoidalClosed.uncurry_curry]

end OmegaCat

/-! ## Semidecidable upper predicates -/

namespace SemidecidableUpper

variable (σ : Subobject Ω)

/-- `Σ` with the order induced by `i : Σ ↪ Ω`. -/
abbrev sigma (ρ : SubobjectRepresentableBy Ω) (σ : Subobject Ω) : OmegaCat ρ :=
  (Truth.obj ρ).induced σ.arrow

/-- The monotone maps `P → Σ`, a subobject of the function space `Σ^P`. -/
abbrev locus (P : OmegaCat ρ) : Subobject (OmegaCat.FunctionSpace P (sigma ρ σ)) :=
  OmegaCat.functorLocus P (sigma ρ σ)

/-- `UΣ P = Pos(P, Σ)`, the semidecidable upper predicates of `P`, ordered pointwise. -/
abbrev obj (P : OmegaCat ρ) : OmegaCat ρ := OmegaCat.functorObject P (sigma ρ σ)

/-- The truth value `i(u(p))`. -/
abbrev value {P : OmegaCat ρ} (u : Γ ⟶ (obj σ P).carrier) (p : Γ ⟶ P.carrier) : Γ ⟶ Ω :=
  OmegaCat.evalAt (P := P) (Q := sigma ρ σ) p (u ≫ (locus σ P).arrow) ≫ σ.arrow

@[reassoc] theorem comp_value {P : OmegaCat ρ} (e : Δ ⟶ Γ) (u : Γ ⟶ (obj σ P).carrier)
    (p : Γ ⟶ P.carrier) : e ≫ value σ u p = value σ (e ≫ u) (e ≫ p) := by
  simp only [value, OmegaCat.evalAt, comp_lift_assoc, Category.assoc]

theorem value_mono {P : OmegaCat ρ} (u : Γ ⟶ (obj σ P).carrier) {p q : Γ ⟶ P.carrier}
    (h : P.relates p q) : (Truth.obj ρ).relates (value σ u p) (value σ u q) := by
  have hu := (OmegaCat.functorLocus_holds (P := P) (Q := sigma ρ σ) (u ≫ (locus σ P).arrow)).mp
    (Subobject.factors_comp_arrow u) (𝟙 Γ) p q h
  rw [Category.id_comp] at hu
  exact (OmegaCat.induced_relates ..).mp hu

/-- A semidecidable upper predicate is upward closed. -/
theorem upper {P : OmegaCat ρ} (u : Γ ⟶ (obj σ P).carrier) {p q : Γ ⟶ P.carrier}
    (h : P.relates p q) (hp : Truth.Holds ρ (value σ u p)) : Truth.Holds ρ (value σ u q) := by
  have hh := (Truth.relates_iff ρ _ _).mp (value_mono σ u h) (𝟙 Γ)
  simp only [Category.id_comp] at hh
  exact hh hp

theorem holds_value_reindex {P : OmegaCat ρ} {u : Γ ⟶ (obj σ P).carrier} {p : Γ ⟶ P.carrier}
    (h : Truth.Holds ρ (value σ u p)) (e : Δ ⟶ Γ) : Truth.Holds ρ (value σ (e ≫ u) (e ≫ p)) := by
  rw [← comp_value]
  exact holds_precomp h e

/-- Semidecidable upper predicates are determined by their values. -/
theorem ext {P : OmegaCat ρ} {u u' : Γ ⟶ (obj σ P).carrier}
    (h : ∀ ⦃T : C⦄ (e : T ⟶ Γ) (p : T ⟶ P.carrier), value σ (e ≫ u) p = value σ (e ≫ u') p) :
    u = u' := by
  apply (cancel_mono (locus σ P).arrow).mp
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_eq]
  apply (cancel_mono σ.arrow).mp
  have hLift (k : Γ ⟶ OmegaCat.FunctionSpace P (sigma ρ σ)) :
      lift (fst P.carrier Γ) (snd P.carrier Γ ≫ k) = (P.carrier ◁ k) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  have hh := h (snd P.carrier Γ) (fst P.carrier Γ)
  simpa only [value, OmegaCat.evalAt, Category.assoc, hLift] using hh

/-- Monotonicity of a `Σ`-valued family in its argument from `P`. -/
abbrev IsMonotoneFamily (P : OmegaCat ρ) (g : P.carrier ⊗ Γ ⟶ (σ : C)) : Prop :=
  ∀ ⦃T : C⦄ (e : T ⟶ Γ) (p q : T ⟶ P.carrier), P.relates p q →
    (Truth.obj ρ).relates (lift p e ≫ g ≫ σ.arrow) (lift q e ≫ g ≫ σ.arrow)

/-- A `Σ`-valued family, monotone in its argument from `P`, names a generalized element
of `UΣ P`. -/
def encode (P : OmegaCat ρ) (g : P.carrier ⊗ Γ ⟶ (σ : C)) (hg : IsMonotoneFamily σ P g) :
    Γ ⟶ (obj σ P).carrier :=
  (locus σ P).factorThru (MonoidalClosed.curry g)
    ((OmegaCat.functorLocus_holds (P := P) (Q := sigma ρ σ) _).mpr fun _ e x y hxy => by
      rw [OmegaCat.evalAt_curry, OmegaCat.evalAt_curry]
      exact (OmegaCat.induced_relates ..).mpr
        (by simpa only [Category.assoc] using hg e x y hxy))

@[simp] theorem value_encode (P : OmegaCat ρ) (g : P.carrier ⊗ Γ ⟶ (σ : C))
    (hg : IsMonotoneFamily σ P g) (e : Δ ⟶ Γ) (p : Δ ⟶ P.carrier) :
    value σ (e ≫ encode σ P g hg) p = lift p e ≫ g ≫ σ.arrow := by
  simp only [value, encode, Category.assoc, Subobject.factorThru_arrow,
    OmegaCat.evalAt_curry]

/-- The semidecidable observation `u(p)`, as a family over `UΣ P`. -/
def observation (P : OmegaCat ρ) : Subobject (P.carrier ⊗ (obj σ P).carrier) :=
  ρ.homEquiv (value σ (snd P.carrier (obj σ P).carrier) (fst P.carrier (obj σ P).carrier))

theorem observation_holds (P : OmegaCat ρ) (p : Γ ⟶ P.carrier) (u : Γ ⟶ (obj σ P).carrier) :
    Family.Holds (observation σ P) p u ↔ Truth.Holds ρ (value σ u p) := by
  change (observation σ P).Factors (lift p u) ↔ _
  rw [observation, ← Truth.holds_comp, comp_value, lift_fst, lift_snd]

/-- The upper presheaf `{p | u(p)}` of a semidecidable upper predicate. -/
def toUpper (P : OmegaCat ρ) : (obj σ P).carrier ⟶ (Upper.obj P).carrier :=
  Upper.encode P (observation σ P) (by
    intro T u p q h hp
    rw [observation_holds] at hp ⊢
    exact upper σ u h hp)

@[simp] theorem mem_toUpper (P : OmegaCat ρ) (p : Γ ⟶ P.carrier) (u : Γ ⟶ (obj σ P).carrier) :
    Upper.Mem P p (u ≫ toUpper σ P) ↔ Truth.Holds ρ (value σ u p) := by
  rw [toUpper, Upper.mem_encode, observation_holds]

/-- The pairing `χ(u, I) = ∃p [I(p) ∧ u(p)]`: the flat pairing of an ideal with the upper
presheaf of `u`. -/
def pairing (P : OmegaCat ρ) : (obj σ P).carrier ⊗ (Ideal.obj P).carrier ⟶ Ω :=
  lift (snd _ _) (fst _ _ ≫ toUpper σ P) ≫ Ideal.pairArrow P

theorem lift_pairing (P : OmegaCat ρ) (u : Γ ⟶ (obj σ P).carrier)
    (I : Γ ⟶ (Ideal.obj P).carrier) :
    lift u I ≫ pairing σ P = lift I (u ≫ toUpper σ P) ≫ Ideal.pairArrow P := by
  rw [pairing, ← Category.assoc, comp_lift, lift_snd, lift_fst_assoc]

@[reassoc] theorem comp_lift_pairing (P : OmegaCat ρ) (e : Δ ⟶ Γ) (u : Γ ⟶ (obj σ P).carrier)
    (I : Γ ⟶ (Ideal.obj P).carrier) :
    e ≫ lift u I ≫ pairing σ P = lift (e ≫ u) (e ≫ I) ≫ pairing σ P := by
  rw [← Category.assoc, comp_lift]

theorem holds_pairing (P : OmegaCat ρ) (u : Γ ⟶ (obj σ P).carrier)
    (I : Γ ⟶ (Ideal.obj P).carrier) :
    Truth.Holds ρ (lift u I ≫ pairing σ P) ↔ Locally Γ (fun T e =>
      ∃ p : T ⟶ P.carrier, Ideal.Mem P p (e ≫ I) ∧ Truth.Holds ρ (value σ (e ≫ u) p)) := by
  rw [lift_pairing, Truth.holds_comp, Ideal.pairArrow_matrix]
  change Ideal.Pairs P (Ideal.family P) I (u ≫ toUpper σ P) ↔ _
  rw [Ideal.pairs_iff]
  simp only [← Category.assoc, mem_toUpper]

/-- The pairing is monotone in the ideal. -/
theorem pairing_mono (P : OmegaCat ρ) (u : Γ ⟶ (obj σ P).carrier)
    {I K : Γ ⟶ (Ideal.obj P).carrier} (h : (Ideal.obj P).relates I K) :
    (Truth.obj ρ).relates (lift u I ≫ pairing σ P) (lift u K ≫ pairing σ P) := by
  apply (Truth.relates_iff ρ _ _).mpr
  intro T d hI
  rw [comp_lift_pairing, holds_pairing] at hI ⊢
  exact hI.map fun S e ⟨p, hp, hu⟩ => ⟨p, Ideal.mem_mono
    (by simpa only [Category.assoc] using (Ideal.obj P).reindex (e ≫ d) h)
    (by simpa only [Category.assoc] using hp), hu⟩

/-! ### Reindexing semidecidable upper predicates -/

/-- `v ∘ f` for an Ω-functor `f : P → Q`. -/
def comap {P Q : OmegaCat ρ} (f : P ⟶ Q) (v : Γ ⟶ (obj σ Q).carrier) : Γ ⟶ (obj σ P).carrier :=
  encode σ P (OmegaCat.evalAt (P := Q) (Q := sigma ρ σ) (fst P.carrier Γ ≫ f.arrow)
      (snd P.carrier Γ ≫ v ≫ (locus σ Q).arrow)) (by
    intro T e p q h
    have hv := value_mono σ (e ≫ v) (f.map_rel h)
    simpa only [value, OmegaCat.evalAt, comp_lift_assoc, lift_fst_assoc, lift_snd_assoc,
      Category.assoc] using hv)

theorem value_comap {P Q : OmegaCat ρ} (f : P ⟶ Q) (v : Γ ⟶ (obj σ Q).carrier) (e : Δ ⟶ Γ)
    (p : Δ ⟶ P.carrier) : value σ (e ≫ comap σ f v) p = value σ (e ≫ v) (p ≫ f.arrow) := by
  rw [comap, value_encode]
  simp only [value, OmegaCat.evalAt, comp_lift_assoc, lift_fst_assoc, lift_snd_assoc,
    Category.assoc]

/-- `p ↦ w(p, a)` for a semidecidable upper predicate `w` of `P × disc A`. -/
def sliceAt (P : OmegaCat ρ) {A : C}
    (w : Γ ⟶ (obj σ (P.product (OmegaCat.discrete ρ A))).carrier) (a : Γ ⟶ A) :
    Γ ⟶ (obj σ P).carrier :=
  encode σ P (OmegaCat.evalAt (P := P.product (OmegaCat.discrete ρ A)) (Q := sigma ρ σ)
      (lift (fst P.carrier Γ) (snd P.carrier Γ ≫ a))
      (snd P.carrier Γ ≫ w ≫ (locus σ _).arrow)) (by
    intro T e p q h
    have hpq : (P.product (OmegaCat.discrete ρ A)).relates (lift p (e ≫ a)) (lift q (e ≫ a)) :=
      (OmegaCat.product_relates ..).mpr
        ⟨by simpa only [lift_fst] using h, by simp only [lift_snd, OmegaCat.discrete_relates]⟩
    have hw := value_mono σ (e ≫ w) hpq
    simpa only [value, OmegaCat.evalAt, comp_lift_assoc, comp_lift, lift_fst, lift_snd_assoc,
      Category.assoc] using hw)

theorem value_sliceAt (P : OmegaCat ρ) {A : C}
    (w : Γ ⟶ (obj σ (P.product (OmegaCat.discrete ρ A))).carrier) (a : Γ ⟶ A) (e : Δ ⟶ Γ)
    (p : Δ ⟶ P.carrier) :
    value σ (e ≫ sliceAt σ P w a) p = value σ (e ≫ w) (lift p (e ≫ a)) := by
  rw [sliceAt, value_encode]
  simp only [value, OmegaCat.evalAt, comp_lift_assoc, comp_lift, lift_fst, lift_snd_assoc,
    Category.assoc]

end SemidecidableUpper

/-! ## Definition 10.2 -/

namespace Admitted

open SemidecidableUpper

variable (σ : Subobject Ω)

/-- `χ_P : Idl P → Ω^{UΣ P}`, the curried pairing. -/
def chi (P : OmegaCat ρ) :
    (Ideal.obj P).carrier ⟶ (ihom (SemidecidableUpper.obj σ P).carrier).obj Ω :=
  MonoidalClosed.curry (pairing σ P)

/-- Definition 10.2: the Σ-admissible ideals, the pullback of `i^{UΣ P}` along `χ_P`. -/
def locus (P : OmegaCat ρ) : Subobject (Ideal.obj P).carrier :=
  pull (chi σ P) (Subobject.mk ((ihom (SemidecidableUpper.obj σ P).carrier).map σ.arrow))

/-- An ideal is admitted when its pairing with every semidecidable upper predicate lies in `Σ`,
in every context. -/
theorem factors_iff (P : OmegaCat ρ) (I : Γ ⟶ (Ideal.obj P).carrier) :
    (locus σ P).Factors I ↔ ∀ ⦃T : C⦄ (e : T ⟶ Γ) (u : T ⟶ (SemidecidableUpper.obj σ P).carrier),
      σ.Factors (lift u (e ≫ I) ≫ pairing σ P) := by
  have hw : lift (fst (SemidecidableUpper.obj σ P).carrier Γ)
    (snd (SemidecidableUpper.obj σ P).carrier Γ ≫ I) =
      (SemidecidableUpper.obj σ P).carrier ◁ I := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  rw [locus, holds_pull, Subobject.mk_factors_iff]
  constructor
  · rintro ⟨g₀, hg₀⟩ T e u
    let g : Γ ⟶ (ihom (SemidecidableUpper.obj σ P).carrier).obj (σ : C) := g₀
    have hg : g ≫ (ihom (SemidecidableUpper.obj σ P).carrier).map σ.arrow = I ≫ chi σ P := hg₀
    have h : ((SemidecidableUpper.obj σ P).carrier ◁ I) ≫ pairing σ P =
        MonoidalClosed.uncurry g ≫ σ.arrow := by
      apply MonoidalClosed.curry_injective
      rw [MonoidalClosed.curry_natural_left, MonoidalClosed.curry_natural_right,
        MonoidalClosed.curry_uncurry, hg, chi]
    have h' : lift u (e ≫ I) ≫ pairing σ P =
        (lift u e ≫ MonoidalClosed.uncurry g) ≫ σ.arrow := by
      rw [Category.assoc, ← h, ← Category.assoc, lift_whiskerLeft]
    rw [h']
    exact Subobject.factors_comp_arrow _
  · intro h
    have h₀ := h (snd (SemidecidableUpper.obj σ P).carrier Γ)
      (fst (SemidecidableUpper.obj σ P).carrier Γ)
    rw [hw] at h₀
    refine ⟨(MonoidalClosed.curry (σ.factorThru _ h₀) :
      Γ ⟶ (ihom (SemidecidableUpper.obj σ P).carrier).obj (σ : C)), ?_⟩
    change MonoidalClosed.curry (σ.factorThru _ h₀) ≫
      (ihom (SemidecidableUpper.obj σ P).carrier).map σ.arrow = I ≫ chi σ P
    rw [← MonoidalClosed.curry_natural_right, Subobject.factorThru_arrow,
      MonoidalClosed.curry_natural_left, chi]

/-! ## The closure identities of Theorem 10.3 -/

/-- `χ_{↓p}(u) = u(p)`. -/
theorem pairing_principal (P : OmegaCat ρ) (u : Γ ⟶ (SemidecidableUpper.obj σ P).carrier)
    (p : Γ ⟶ P.carrier) :
    lift u (p ≫ (Ideal.yoneda P).arrow) ≫ pairing σ P = value σ u p := by
  apply Truth.ext
  intro T d
  rw [comp_lift_pairing, holds_pairing, comp_value]
  constructor
  · rintro ⟨S, k, hk, q, hq, hu⟩
    apply holds_of_cover k
    rw [comp_value]
    have hq' : P.relates q (k ≫ d ≫ p) := by
      simpa only [Category.assoc] using
        (Ideal.mem_yoneda P q ((k ≫ d) ≫ p)).mp (by simpa only [Category.assoc] using hq)
    exact upper σ _ hq' hu
  · intro h
    refine Locally.here ⟨d ≫ p, ?_, by simpa only [Category.id_comp] using h⟩
    simpa only [Category.id_comp, Category.assoc] using
      (Ideal.mem_yoneda P (d ≫ p) (d ≫ p)).mpr (P.refl _)

/-- `χ_{(J f) I}(v) = χ_I(v f)`. -/
theorem pairing_lowerImage {P Q : OmegaCat ρ} (f : P ⟶ Q)
    (v : Γ ⟶ (SemidecidableUpper.obj σ Q).carrier)
    (I : Γ ⟶ (Ideal.obj P).carrier) :
    lift v (I ≫ (Ideal.completionFunctor.map f).arrow) ≫ pairing σ Q =
      lift (comap σ f v) I ≫ pairing σ P := by
  apply Truth.ext
  intro T d
  rw [comp_lift_pairing, comp_lift_pairing, holds_pairing, holds_pairing]
  constructor
  · rintro ⟨S, k, hk, q, hq, hv⟩
    rw [← Category.assoc, ← Category.assoc, Ideal.mem_lowerImage] at hq
    obtain ⟨S', k', hk', p, hp, hqp⟩ := hq
    refine ⟨S', k' ≫ k, inferInstance, p, by simpa only [Category.assoc] using hp, ?_⟩
    rw [← Category.assoc, value_comap]
    exact upper σ _ hqp (by simpa only [Category.assoc] using holds_value_reindex σ hv k')
  · rintro ⟨S, k, hk, p, hp, hv⟩
    refine ⟨S, k, hk, p ≫ f.arrow, ?_, ?_⟩
    · have hm := Ideal.mem_lowerImage_of_mem f hp
      simpa only [Category.assoc] using hm
    · rw [← Category.assoc, value_comap] at hv
      simpa only [Category.assoc] using hv

/-- `χ_{I×{a}}(w) = χ_I(w(-, a))`. -/
theorem pairing_slice (P : OmegaCat ρ) {A : C}
    (w : Γ ⟶ (SemidecidableUpper.obj σ (P.product (OmegaCat.discrete ρ A))).carrier)
    (I : Γ ⟶ (Ideal.obj P).carrier) (a : Γ ⟶ A) :
    lift w (lift I a ≫ Scott.sliceIdeal P A) ≫ pairing σ _ =
      lift (sliceAt σ P w a) I ≫ pairing σ P := by
  apply Truth.ext
  intro T d
  rw [comp_lift_pairing, comp_lift_pairing, holds_pairing, holds_pairing]
  constructor
  · rintro ⟨S, k, hk, x, hx, hw⟩
    have hx' := (Scott.mem_sliceIdeal P A x ((k ≫ d) ≫ lift I a)).mp
      (by simpa only [Category.assoc] using hx)
    simp only [Category.assoc, lift_fst, lift_snd] at hx'
    refine ⟨S, k, hk, x ≫ fst P.carrier A, hx'.1, ?_⟩
    rw [← Category.assoc, value_sliceAt]
    have hxa : lift (x ≫ fst P.carrier A) ((k ≫ d) ≫ a) = x := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · simpa only [lift_snd, Category.assoc] using hx'.2.symm
    rw [hxa]
    simpa only [Category.assoc] using hw
  · rintro ⟨S, k, hk, p, hp, hw⟩
    refine ⟨S, k, hk, lift p (k ≫ d ≫ a), ?_, ?_⟩
    · have hm := (Scott.mem_sliceIdeal P A (lift p (k ≫ d ≫ a)) ((k ≫ d) ≫ lift I a)).mpr
        (by simpa only [Category.assoc, lift_fst, lift_snd, and_true] using hp)
      simpa only [Category.assoc] using hm
    · rw [← Category.assoc, value_sliceAt] at hw
      simpa only [Category.assoc] using hw

/-- The generic admitted ideal pairs into `Σ`. -/
private theorem generic_factors (P : OmegaCat ρ) (A : C)
    (u : A ⟶ (SemidecidableUpper.obj σ P).carrier) :
    σ.Factors (lift (snd ((locus σ P) : C) A ≫ u) (fst ((locus σ P) : C) A ≫ (locus σ P).arrow) ≫
      pairing σ P) := by
  have h := (factors_iff σ P _).mp
    (Subobject.factors_comp_arrow (fst ((locus σ P) : C) A)) (𝟙 _) (snd _ A ≫ u)
  simpa only [Category.id_comp] using h

/-- `û(I) = χ_I(u)` on admitted ideals: a semidecidable upper predicate of `JΣ P`. -/
def hat (P : OmegaCat ρ) (u : Γ ⟶ (SemidecidableUpper.obj σ P).carrier) :
    Γ ⟶ (SemidecidableUpper.obj σ ((Ideal.obj P).induced (locus σ P).arrow)).carrier :=
  encode σ _ (σ.factorThru _ (generic_factors σ P Γ u)) (by
    intro T e I K h
    simp only [Subobject.factorThru_arrow, comp_lift_pairing, lift_snd_assoc, lift_fst_assoc]
    exact pairing_mono σ P (e ≫ u) ((OmegaCat.induced_relates ..).mp h))

theorem value_hat (P : OmegaCat ρ) (u : Γ ⟶ (SemidecidableUpper.obj σ P).carrier) (e : Δ ⟶ Γ)
    (I : Δ ⟶ (locus σ P : C)) :
    value σ (e ≫ hat σ P u) I = lift (e ≫ u) (I ≫ (locus σ P).arrow) ≫ pairing σ P := by
  rw [hat, value_encode]
  simp only [Subobject.factorThru_arrow, comp_lift_pairing, lift_snd_assoc, lift_fst_assoc]

/-- Equation (10.1): `χ_{μ(I)}(u) = χ_I(û)`. -/
theorem pairing_union (P : OmegaCat ρ) (u : Γ ⟶ (SemidecidableUpper.obj σ P).carrier)
    (K : Γ ⟶ (Ideal.obj ((Ideal.obj P).induced (locus σ P).arrow)).carrier) :
    lift u (K ≫ (Ideal.completionFunctor.map
        ((Ideal.obj P).inductionMap (locus σ P).arrow)).arrow ≫ (Ideal.flatten P).arrow) ≫
      pairing σ P = lift (hat σ P u) K ≫ pairing σ _ := by
  apply Truth.ext
  intro T d
  rw [comp_lift_pairing, comp_lift_pairing, holds_pairing, holds_pairing]
  constructor
  · rintro ⟨S, k, hk, p, hp, hu⟩
    rw [← Category.assoc, ← Category.assoc, Ideal.mem_flatten_induced] at hp
    obtain ⟨S', j, hj, I, hI, hpI⟩ := hp
    refine ⟨S', j ≫ k, inferInstance, I, by simpa only [Category.assoc] using hI, ?_⟩
    rw [← Category.assoc, value_hat, holds_pairing]
    refine Locally.here ⟨j ≫ p, by simpa only [Category.id_comp] using hpI, ?_⟩
    simpa only [Category.id_comp, Category.assoc] using holds_value_reindex σ hu j
  · rintro ⟨S, k, hk, I, hI, hv⟩
    rw [← Category.assoc, value_hat, holds_pairing] at hv
    obtain ⟨S', j, hj, p, hp, hu⟩ := hv
    refine ⟨S', j ≫ k, inferInstance, p, ?_, by simpa only [Category.assoc] using hu⟩
    rw [← Category.assoc, ← Category.assoc, Ideal.mem_flatten_induced]
    refine Locally.here ⟨j ≫ I, ?_, by simpa only [Category.id_comp, Category.assoc] using hp⟩
    simpa only [Category.id_comp, Category.assoc] using
      Ideal.mem_reindex ((Ideal.obj P).induced (locus σ P).arrow) hI j

/-! ## Theorem 10.3 -/

/-- The Σ-admissible ideals form an internal, parameter-stable submonad of ordinary ideal
completion. -/
def submonad (ρ : SubobjectRepresentableBy Ω) (σ : Subobject Ω) : IdealSubmonad ρ where
  locus := locus σ
  principal P Γ p := (factors_iff σ P _).mpr fun T e u => by
    rw [← Category.assoc e, pairing_principal]
    exact Subobject.factors_comp_arrow _
  lowerImage f Γ I hI := (factors_iff σ _ _).mpr fun T e v => by
    rw [← Category.assoc e, pairing_lowerImage]
    exact (factors_iff σ _ I).mp hI e (comap σ f v)
  slice P A Γ I a hI := (factors_iff σ _ _).mpr fun T e w => by
    rw [← Category.assoc e, comp_lift, pairing_slice]
    exact (factors_iff σ P I).mp hI e (sliceAt σ P w (e ≫ a))
  union P Γ K hK := (factors_iff σ P _).mpr fun T e u => by
    rw [← Category.assoc e, pairing_union]
    exact (factors_iff σ _ K).mp hK e (hat σ P u)

/-- `JΣ`, the canonical ideal submonad (Theorem 10.3): ordinary ideal completion restricted
to the Σ-admissible ideals. -/
abbrev monad (ρ : SubobjectRepresentableBy Ω) (σ : Subobject Ω) : Monad (OmegaCat ρ) :=
  (submonad ρ σ).monad

/-- The inclusions `j_P : JΣ P ↪ Idl P` form a monad morphism. -/
abbrev inclusion (ρ : SubobjectRepresentableBy Ω) (σ : Subobject Ω) :
    MonadHom (monad ρ σ) (Ideal.completionMonad (ρ := ρ)) :=
  (submonad ρ σ).inclusion

/-- `JΣ` is locally monotone. -/
theorem map_monotone {P Q : OmegaCat ρ} {f g : P ⟶ Q} (h : f ≤ g) :
    (monad ρ σ).map f ≤ (monad ρ σ).map g :=
  (submonad ρ σ).map_monotone h

/-- `JΣ` is a Kock–Zöberlein monad: `JΣ η_P ≤ η_{JΣ P}`. -/
theorem kockZoeberlein (P : OmegaCat ρ) :
    (monad ρ σ).map ((monad ρ σ).η.app P) ≤ (monad ρ σ).η.app ((monad ρ σ).obj P) :=
  (submonad ρ σ).kockZoeberlein P

/-- Admitted ideals of posets form posets. -/
theorem separated (P : OmegaCat ρ) : ((monad ρ σ).obj P).IsSeparated :=
  (submonad ρ σ).separated P

end Admitted

end EffectiveDomainTheory
