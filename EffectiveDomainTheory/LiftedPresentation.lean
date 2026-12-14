import EffectiveDomainTheory.LiftedObservations
import EffectiveDomainTheory.SierpinskiDomain
import EffectiveDomainTheory.SearchableProducts

/-!
# Lifting a searchable presentation by a new basis point (Theorem 4.53, last assertion)

For a searchable presentation `(B, r)` put `B̃ = 1 + B`, with a new least element `∗`, and

  `ρ̃(∗, z) = ⊤`,  `ρ̃(ā, ∗) = ⊥`,  `ρ̃(ā, b̄) = ρ(a, b)`.

The ambient category has no coproducts in general. Since `B̃` must be ordered with `∗` least,
it is built inside the lift `B⊥` as the partial elements with a *decidable* extent
(`OnePlus.obj`): `∗` is the element with false extent and `b̄ = η b` (`OnePlus.star`,
`OnePlus.bar`). This is the dependent sum `Σ_{p : 2} B^p`; no option type is used. A
generalized element of `B̃` is `∗` or some `b̄` by case analysis on the decidable extent
(`OnePlus.cases`), as for the two-element chain `2` (§4.8).

* `Partial.liftRel` lifts a relation `M ⊆ Y × Z` to `L Y × L Z`. Restricted to `B̃`, the
  rows `r̃(z) = {u | ∀a. u = ā ⇒ ∃b. z = b̄ ∧ ρ(a, b)}` are the displayed relation
  (`mem_onePlusRows`, `onePlus_approx_star`, `onePlus_approx_bar_star`,
  `onePlus_approx_bar_bar`). Every row is an ideal, and interpolation follows by cases and
  (4.11) (`ApproximationPresentation.onePlus`).
* The carrier is overt when `2` and `B` are (Lemma 2.13, `onePlus_overt`), and the relation
  is `Σ`-classified when `⊥ ∈ Σ`, by cases (`onePlus_classified`); together
  `IsSearchable.onePlus`. With binary coproducts in `C` and `Σ` closed under binary joins
  (Lemma 2.4), `2` is overt (`Two.overt_two`).
* A rounded ideal `J` of `B̃` determines the extent `p = ∃b J(b̄)` and, under `p`, the value
  `{b | J(b̄)} ∈ D_r` (`toLift`, `toLift_value`). Conversely a partial ideal `(p, x)` gives
  `J(∗) = ⊤` and `J(b̄) = ∃a : p. x(a)(b)` (`ofLift`, `bar_mem_ofLift`). These are inverse
  order maps (`roundedIso`), hence an isomorphism of dcpos `D_r̃ ≅ (D_r)⊥`
  (`completionIso`): an order isomorphism preserves directed unions
  (`Ideal.algebraIsoOfIso`).
* The observation structures agree (`observedIso`). The generators `U⁺` have the traces
  `∗ ↦ ⊥`, `b̄ ↦ U(↓b)` under `toLift` (`star_basic_toLift`, `bar_basic_toLift`), which are
  `Σ`-valued (`positive_comap_toLift_mem`). Conversely a `Σ`-valued trace `S` on `B̃` gives
  the open `(p, x) ↦ ∃z [z ∈ J(p, x) ∧ S(z)]`, an overt union of the opens
  `{(p, x) | z ∈ J(p, x)}` (`comap_ofLift_extension`). These are `⊤` for `z = ∗` and the
  positive extension of the coordinate open of `b` for `z = b̄` (`star_liftCoordinate`,
  `bar_liftCoordinate`), so they are observations of the lift (`ofLift_preserves`).
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality IndexedLogic InternalLogic

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω Γ Δ S T X Y Z : C} {ρ : SubobjectRepresentableBy Ω}
  {σ : Subobject Ω}

/-! ## Lifted relations -/

namespace Partial

open PartialMapClassifier

section LiftRel

variable {L : ∀ A : C, PartialMapClassifier ρ σ A}

variable (L) in
/-- For `M ⊆ Y × Z`, the relation `∀x. s = η x ⇒ ∃y. t = η y ∧ M(x, y)` on `L Y × L Z`. -/
def liftRel (M : Subobject (Y ⊗ Z)) : Subobject ((L Y).obj ⊗ (L Z).obj) :=
  let A := (L Y).obj
  let B := (L Z).obj
  let W := A ⊗ B
  forallOn ρ Y (implies ρ (pull (lift (fst Y W) (snd Y W ≫ fst A B)) (graph L Y))
    (existsOn Z (pull (lift (fst Z (Y ⊗ W)) (snd Z (Y ⊗ W) ≫ snd Y W ≫ snd A B)) (graph L Z) ⊓
      pull (lift (snd Z (Y ⊗ W) ≫ fst Y W) (fst Z (Y ⊗ W))) M)))

theorem holds_liftRel (M : Subobject (Y ⊗ Z)) (s : Γ ⟶ (L Y).obj) (t : Γ ⟶ (L Z).obj) :
    (liftRel L M).Factors (lift s t) ↔ ∀ ⦃T : C⦄ (e : T ⟶ Γ) (x : T ⟶ Y),
      e ≫ s = x ≫ (L Y).defined →
        ∃ y : T ⟶ Z, e ≫ t = y ≫ (L Z).defined ∧ M.Factors (lift x y) := by
  unfold liftRel
  rw [holds_forallOn]
  simp only [holds_implies, holds_pull, comp_lift, Category.assoc, lift_fst,
    lift_snd_assoc, factors_graph]
  constructor
  · intro h T e x hx
    have hk := h e x (𝟙 T) (by simpa only [Category.id_comp] using hx)
    rw [holds_existsOn] at hk
    simp only [holds_inf, holds_pull, comp_lift, lift_fst, lift_snd,
      lift_snd_assoc, factors_graph, Category.id_comp] at hk
    obtain ⟨y, hy⟩ := exists_value_of_locally (hk.map fun _ d ⟨y, hy, _⟩ => ⟨y, hy⟩)
    refine ⟨y, hy, ?_⟩
    obtain ⟨S, d, hd, y', hy', hxy⟩ := hk
    have := hd
    have hdy : d ≫ e ≫ t = (d ≫ y) ≫ (L Z).defined := by rw [hy, Category.assoc]
    have e' : y' = d ≫ y := value_unique hy' hdy
    rw [e'] at hxy
    exact holds_of_cover d (by rw [comp_lift]; exact hxy)
  · intro h T e x S d hx
    obtain ⟨y, hy, hxy⟩ := h (d ≫ e) (d ≫ x) (by simpa only [Category.assoc] using hx)
    rw [holds_existsOn]
    refine Locally.here ⟨y, ?_⟩
    simp only [holds_inf, holds_pull, comp_lift, lift_fst, lift_snd,
      lift_snd_assoc, factors_graph, Category.id_comp]
    exact ⟨by simpa only [Category.assoc] using hy, hxy⟩

end LiftRel

end Partial

/-! ## Case analysis on `2` for `Σ`-classification -/

namespace Truth

/-- Falsity is `Σ`-classified in every context when `⊥ ∈ Σ`. -/
theorem admissible_falsum (hbot : σ.Factors (bot ρ)) (Γ : C) : Admissible ρ σ (falsum ρ Γ) := by
  have h1 : Admissible ρ σ (falsum ρ (𝟙_ C)) :=
    (admissible_iff_factor ρ σ _).mpr ⟨σ.factorThru _ hbot, Subobject.factorThru_arrow _ _ _⟩
  have e : falsum ρ Γ = pull (toUnit Γ) (falsum ρ (𝟙_ C)) :=
    eq_of_holds fun _ x => by rw [holds_pull, holds_falsum, holds_falsum]
  rw [e]
  exact admissible_pullback ρ σ _ h1

end Truth

namespace Two

/-- A subobject is `Σ`-classified when it is so where a decidable truth value is `1` and
where it is `0`. -/
theorem admissible_cases (x : X ⟶ (obj ρ).carrier) (P : Subobject X)
    (h1 : ∀ ⦃S : C⦄ (e : S ⟶ X), e ≫ x = toUnit S ≫ one ρ → Admissible ρ σ (pull e P))
    (h0 : ∀ ⦃S : C⦄ (e : S ⟶ X), e ≫ x = toUnit S ≫ zero ρ → Admissible ρ σ (pull e P)) :
    Admissible ρ σ P := by
  have key : ∀ ⦃S : C⦄ (e : S ⟶ X), Admissible ρ σ (pull e P) →
      σ.Factors (e ≫ ρ.homEquiv.symm P) := by
    intro S e h
    obtain ⟨f, hf⟩ := (admissible_iff_factor ρ σ _).mp h
    have he : ρ.homEquiv.symm (pull e P) = e ≫ ρ.homEquiv.symm P := by
      apply ρ.homEquiv.injective
      rw [Equiv.apply_symm_apply, classified_comp, Equiv.apply_symm_apply]
    exact (factors_iff_arrow _ _).mpr ⟨f, hf.trans he⟩
  have hQ := cases x (pull (ρ.homEquiv.symm P) σ)
    (fun S e he => (holds_pull ..).mpr (key e (h1 e he)))
    (fun S e he => (holds_pull ..).mpr (key e (h0 e he)))
  rw [holds_pull, Category.id_comp] at hQ
  exact (admissible_iff_factor ρ σ _).mpr ⟨σ.factorThru _ hQ, Subobject.factorThru_arrow _ _ _⟩

end Two

/-! ## The basis `1 + B` -/

namespace OnePlus

open Partial

variable (ρ) in
/-- The partial elements of `Y` with a decidable extent, `Σ_{p : 2} Y^p ≅ 1 + Y`. -/
def locus (Y : C) : Subobject (omegaLift ρ Y).obj :=
  pull (defMap (omegaLift ρ) Y) (Truth.decidable ρ)

variable (P : OmegaCat ρ)

/-- `1 + P`, ordered as partial elements: `∗` least, and `ā ≤ b̄ ⇔ a ≤ b`. -/
abbrev obj : OmegaCat ρ := (Partial.obj (omegaLift ρ) P).induced (locus ρ P.carrier).arrow

/-- The inclusion `1 + P ↪ P⊥`. -/
abbrev incl : (obj P).carrier ⟶ (omegaLift ρ P.carrier).obj := (locus ρ P.carrier).arrow

theorem relates_iff (u z : Γ ⟶ (obj P).carrier) :
    (obj P).relates u z ↔ (Partial.obj (omegaLift ρ) P).relates (u ≫ incl P) (z ≫ incl P) :=
  OmegaCat.induced_relates ..

variable {P}

theorem bot_defMap : bot ρ P.carrier ≫ defMap (omegaLift ρ) P.carrier = Truth.bot ρ := by
  have h := Truth.eq_bot_of_not (ρ := ρ) (a := bot ρ P.carrier ≫ defMap (omegaLift ρ) P.carrier)
    fun S e he => by
      rw [← Category.assoc, holds_defMap] at he
      obtain ⟨y, hy⟩ := he
      exact (bot_value e y).mp hy
  rw [h, toUnit_unique (toUnit (𝟙_ C)) (𝟙 _), Category.id_comp]

theorem defined_defMap :
    (omegaLift ρ P.carrier).defined ≫ defMap (omegaLift ρ) P.carrier =
      toUnit P.carrier ≫ Truth.top ρ :=
  Truth.eq_top_of_holds ((holds_defMap _).mpr ⟨𝟙 _, (Category.id_comp _).symm⟩)

variable (P)

/-- The new least basis point `∗`, the partial element with false extent. -/
def star : 𝟙_ C ⟶ (obj P).carrier :=
  (locus ρ P.carrier).factorThru (bot ρ P.carrier) (by
    rw [locus, holds_pull, bot_defMap]
    exact Truth.decidable_bot)

/-- The old basis points `b̄ = η b`. -/
def bar : P.carrier ⟶ (obj P).carrier :=
  (locus ρ P.carrier).factorThru (omegaLift ρ P.carrier).defined (by
    rw [locus, holds_pull, defined_defMap]
    exact holds_precomp Truth.decidable_top _)

/-- The decidable extent `1 + P → 2`. -/
def tag : (obj P).carrier ⟶ (Two.obj ρ).carrier :=
  (Truth.decidable ρ).factorThru (incl P ≫ defMap (omegaLift ρ) P.carrier) (by
    have h := Subobject.factors_self (locus ρ P.carrier)
    rwa [locus, holds_pull] at h)

variable {P}

@[reassoc (attr := simp)] theorem star_incl : star P ≫ incl P = bot ρ P.carrier :=
  Subobject.factorThru_arrow _ _ _

@[reassoc (attr := simp)] theorem bar_incl :
    bar P ≫ incl P = (omegaLift ρ P.carrier).defined :=
  Subobject.factorThru_arrow _ _ _

@[reassoc (attr := simp)] theorem tag_arrow :
    tag P ≫ (Truth.decidable ρ).arrow = incl P ≫ defMap (omegaLift ρ) P.carrier :=
  Subobject.factorThru_arrow _ _ _

/-- A point of `1 + P` with true extent is some `b̄`. -/
theorem exists_bar_of_tag {z : T ⟶ (obj P).carrier} (h : z ≫ tag P = toUnit T ≫ Two.one ρ) :
    ∃ b : T ⟶ P.carrier, z = b ≫ bar P := by
  have hz : Truth.Holds ρ ((z ≫ incl P) ≫ defMap (omegaLift ρ) P.carrier) := by
    have k := congrArg (· ≫ (Truth.decidable ρ).arrow) h
    simp only [Category.assoc, tag_arrow, Two.one_arrow] at k
    rw [Category.assoc, k]
    exact Truth.holds_top _
  obtain ⟨b, hb⟩ := (holds_defMap _).mp hz
  exact ⟨b, (cancel_mono (incl P)).mp (by rw [hb, Category.assoc, bar_incl])⟩

/-- A point of `1 + P` with false extent is `∗`. -/
theorem eq_star_of_tag {z : T ⟶ (obj P).carrier} (h : z ≫ tag P = toUnit T ≫ Two.zero ρ) :
    z = toUnit T ≫ star P := by
  apply (cancel_mono (incl P)).mp
  rw [Category.assoc, star_incl]
  apply (omegaLift ρ P.carrier).hom_ext
  intro S x w
  have hdeg : Truth.Degenerate ρ S ↔ Truth.Holds ρ ((x ≫ z ≫ incl P) ≫
      defMap (omegaLift ρ) P.carrier) := by
    have k := congrArg (x ≫ · ≫ (Truth.decidable ρ).arrow) h
    simp only [Category.assoc, tag_arrow] at k
    simp only [Category.assoc]
    rw [k, ← Category.assoc, Two.holds_zero]
  constructor
  · intro hw
    have hS := hdeg.mpr ((holds_defMap (L := omegaLift ρ) (x ≫ z ≫ incl P)).mpr ⟨w, hw⟩)
    rw [← Category.assoc]
    exact (bot_value _ w).mpr hS
  · intro hw
    rw [← Category.assoc, bot_value] at hw
    have k := hw.factors (equalizerSubobject (x ≫ z ≫ incl P)
      (w ≫ (omegaLift ρ P.carrier).defined)) (𝟙 S)
    rw [equalizerSubobject_factors_iff] at k
    simpa only [Category.id_comp, Category.assoc] using k

@[reassoc] theorem bar_tag : bar P ≫ tag P = toUnit P.carrier ≫ Two.one ρ := by
  apply (cancel_mono (Truth.decidable ρ).arrow).mp
  rw [Category.assoc, tag_arrow, bar_incl_assoc, defined_defMap, Category.assoc,
    Two.one_arrow]

@[reassoc] theorem star_tag : star P ≫ tag P = Two.zero ρ := by
  apply (cancel_mono (Truth.decidable ρ).arrow).mp
  rw [Category.assoc, tag_arrow, star_incl_assoc, bot_defMap, Two.zero_arrow]

/-- **Case analysis on `1 + P`:** a predicate that holds at `∗` and at every `b̄` holds. -/
theorem cases (z : T ⟶ (obj P).carrier) (Q : Subobject T)
    (hbar : ∀ ⦃S : C⦄ (e : S ⟶ T) (b : S ⟶ P.carrier), e ≫ z = b ≫ bar P → Q.Factors e)
    (hstar : ∀ ⦃S : C⦄ (e : S ⟶ T), e ≫ z = toUnit S ≫ star P → Q.Factors e) :
    Q.Factors (𝟙 T) :=
  Two.cases (z ≫ tag P) Q
    (fun S e he => by
      obtain ⟨b, hb⟩ := exists_bar_of_tag (z := e ≫ z) (by rw [Category.assoc, he])
      exact hbar e b hb)
    (fun S e he => hstar e (eq_star_of_tag (by rw [Category.assoc, he])))

/-- Case analysis on `1 + P` for an existential conclusion. -/
theorem cases_exists (z : T ⟶ (obj P).carrier) (F : Subobject (X ⊗ T))
    (hbar : ∀ ⦃S : C⦄ (e : S ⟶ T) (b : S ⟶ P.carrier), e ≫ z = b ≫ bar P →
      Locally S (fun _ d => ∃ a, F.Factors (lift a (d ≫ e))))
    (hstar : ∀ ⦃S : C⦄ (e : S ⟶ T), e ≫ z = toUnit S ≫ star P →
      Locally S (fun _ d => ∃ a, F.Factors (lift a (d ≫ e)))) :
    Locally T (fun _ d => ∃ a, F.Factors (lift a d)) := by
  have k := cases z (existsOn X F) (fun _ e b he => (holds_existsOn F e).mpr (hbar e b he))
    (fun _ e he => (holds_existsOn F e).mpr (hstar e he))
  simpa only [Category.comp_id] using (holds_existsOn F (𝟙 T)).mp k

/-- Case analysis on `1 + P` for `Σ`-classification. -/
theorem admissible_cases (z : X ⟶ (obj P).carrier) (Q : Subobject X)
    (hbar : ∀ ⦃S : C⦄ (e : S ⟶ X) (b : S ⟶ P.carrier), e ≫ z = b ≫ bar P →
      Admissible ρ σ (pull e Q))
    (hstar : ∀ ⦃S : C⦄ (e : S ⟶ X), e ≫ z = toUnit S ≫ star P → Admissible ρ σ (pull e Q)) :
    Admissible ρ σ Q :=
  Two.admissible_cases (z ≫ tag P) Q
    (fun S e he => by
      obtain ⟨b, hb⟩ := exists_bar_of_tag (z := e ≫ z) (by rw [Category.assoc, he])
      exact hbar e b hb)
    (fun S e he => hstar e (eq_star_of_tag (by rw [Category.assoc, he])))

/-! ### The order of `1 + P` -/

/-- `∗` is least. -/
theorem star_le (z : Γ ⟶ (obj P).carrier) : (obj P).relates (toUnit Γ ≫ star P) z := by
  rw [relates_iff, Category.assoc, star_incl]
  exact bot_relates P _

theorem bar_le_iff (a : Γ ⟶ P.carrier) (z : Γ ⟶ (obj P).carrier) :
    (obj P).relates (a ≫ bar P) z ↔ ∃ b : Γ ⟶ P.carrier, z = b ≫ bar P ∧ P.relates a b := by
  rw [relates_iff, Category.assoc, bar_incl, eta_relates_iff]
  constructor
  · rintro ⟨b, hb, hab⟩
    exact ⟨b, (cancel_mono (incl P)).mp (by rw [hb, Category.assoc, bar_incl]), hab⟩
  · rintro ⟨b, rfl, hab⟩
    exact ⟨b, by rw [Category.assoc, bar_incl], hab⟩

theorem bar_le_bar (a b : Γ ⟶ P.carrier) :
    (obj P).relates (a ≫ bar P) (b ≫ bar P) ↔ P.relates a b := by
  rw [relates_iff, Category.assoc, Category.assoc, bar_incl, eta_relates_eta]

/-- `ā ≤ ∗` only in a degenerate context. -/
theorem degenerate_of_bar_le_star {a : Γ ⟶ P.carrier}
    (h : (obj P).relates (a ≫ bar P) (toUnit Γ ≫ star P)) : Truth.Degenerate ρ Γ := by
  obtain ⟨b, hb, -⟩ := (bar_le_iff a _).mp h
  have k := congrArg (· ≫ incl P) hb
  simp only [Category.assoc, star_incl, bar_incl] at k
  exact (bot_value _ b).mp k

theorem bar_mono : Mono (bar P) :=
  mono_of_mono_fac (bar_incl (P := P))

theorem incl_eq_defined_iff (z : Γ ⟶ (obj P).carrier) (b : Γ ⟶ P.carrier) :
    z ≫ incl P = b ≫ (omegaLift ρ P.carrier).defined ↔ z = b ≫ bar P := by
  constructor
  · intro h
    apply (cancel_mono (incl P)).mp
    rw [h, Category.assoc, bar_incl]
  · intro h
    rw [h, Category.assoc, bar_incl]

/-! ## Lifted ideals -/

section LiftIdeal

variable {Q : OmegaCat ρ} (g : Q ⟶ Ideal.obj P)

/-- The relation `b ∈ g(q)` on `P × Q`. -/
def memRel : Subobject (P.carrier ⊗ Q.carrier) := pull (P.carrier ◁ g.arrow) (Ideal.family P)

theorem memRel_holds (b : Γ ⟶ P.carrier) (q : Γ ⟶ Q.carrier) :
    (memRel g).Factors (lift b q) ↔ Ideal.Mem P b (q ≫ g.arrow) := by
  rw [memRel, holds_pull, lift_whiskerLeft]

/-- `{(z, s) | ∀b. z = b̄ ⇒ ∃q. s = η q ∧ b ∈ g(q)}` on `(1 + P) × Q⊥`. -/
def liftFamily : Subobject ((obj P).carrier ⊗ (omegaLift ρ Q.carrier).obj) :=
  pull (incl P ▷ _) (Partial.liftRel (omegaLift ρ) (memRel g))

theorem holds_liftFamily (z : Γ ⟶ (obj P).carrier) (s : Γ ⟶ (omegaLift ρ Q.carrier).obj) :
    Family.Holds (liftFamily g) z s ↔ ∀ ⦃T : C⦄ (e : T ⟶ Γ) (b : T ⟶ P.carrier),
      e ≫ z = b ≫ bar P → ∃ q : T ⟶ Q.carrier,
        e ≫ s = q ≫ (omegaLift ρ Q.carrier).defined ∧ Ideal.Mem P b (q ≫ g.arrow) := by
  change (pull _ _).Factors (lift z s) ↔ _
  rw [holds_pull, lift_whiskerRight, Partial.holds_liftRel]
  refine forall_congr' fun T => forall_congr' fun e => forall_congr' fun b => ?_
  have hb : e ≫ z ≫ incl P = b ≫ (omegaLift ρ P.carrier).defined ↔ e ≫ z = b ≫ bar P := by
    constructor
    · intro h
      apply (cancel_mono (incl P)).mp
      rw [Category.assoc, h, Category.assoc, bar_incl]
    · intro h
      rw [← Category.assoc, h, Category.assoc, bar_incl]
  rw [hb]
  simp only [memRel_holds]

variable {g}

theorem holds_liftFamily_star (s : Γ ⟶ (omegaLift ρ Q.carrier).obj) :
    Family.Holds (liftFamily g) (toUnit Γ ≫ star P) s := by
  rw [holds_liftFamily]
  intro S e b hb
  have hS : Truth.Degenerate ρ S := by
    have k := congrArg (· ≫ incl P) hb
    simp only [Category.assoc, star_incl, bar_incl] at k
    rw [← Category.assoc] at k
    exact (bot_value _ b).mp k
  obtain ⟨q, hq⟩ := (factors_extent (L := omegaLift ρ) (e ≫ s) (𝟙 S)).mp (hS.factors _ _)
  exact ⟨q, by simpa only [Category.id_comp] using hq, hS.factors _ _⟩

theorem holds_liftFamily_bar (b : Γ ⟶ P.carrier) (s : Γ ⟶ (omegaLift ρ Q.carrier).obj) :
    Family.Holds (liftFamily g) (b ≫ bar P) s ↔ ∃ q : Γ ⟶ Q.carrier,
      s = q ≫ (omegaLift ρ Q.carrier).defined ∧ Ideal.Mem P b (q ≫ g.arrow) := by
  rw [holds_liftFamily]
  constructor
  · intro h
    obtain ⟨q, hq, hbq⟩ := h (𝟙 Γ) b (Category.id_comp _)
    exact ⟨q, by simpa only [Category.id_comp] using hq, hbq⟩
  · rintro ⟨q, rfl, hbq⟩ S e b' hb'
    have : Mono (bar P) := bar_mono
    have e' : b' = e ≫ b := (cancel_mono (bar P)).mp (by rw [← hb', Category.assoc])
    subst e'
    exact ⟨e ≫ q, by rw [Category.assoc], by
      simpa only [Category.assoc] using Ideal.mem_reindex P hbq e⟩

variable (g)

theorem liftFamily_isIdeal : Ideal.IsIdeal (obj P) (liftFamily g) where
  lower := by
    intro T j a b hab hb
    rw [holds_liftFamily] at hb ⊢
    intro S e x hx
    have hab' := (obj P).reindex e hab
    rw [hx] at hab'
    obtain ⟨y, hy, hxy⟩ := (bar_le_iff x (e ≫ b)).mp hab'
    obtain ⟨q, hq, hyq⟩ := hb e y hy
    exact ⟨q, hq, Ideal.lower P hxy hyq⟩
  inhabited := by
    intro T j
    exact Locally.here ⟨toUnit T ≫ star P, by
      rw [Category.id_comp]
      exact holds_liftFamily_star j⟩
  directed := by
    intro T j a b ha hb
    let F : Subobject ((obj P).carrier ⊗ T) :=
      pull (lift (fst _ _) (snd _ _ ≫ j)) (liftFamily g) ⊓
        (pull (lift (snd _ _ ≫ a) (fst _ _)) (obj P).matrix ⊓
          pull (lift (snd _ _ ≫ b) (fst _ _)) (obj P).matrix)
    have hF : ∀ {S : C} (w : S ⟶ (obj P).carrier) (d : S ⟶ T), F.Factors (lift w d) ↔
        Family.Holds (liftFamily g) w (d ≫ j) ∧ (obj P).relates (d ≫ a) w ∧
          (obj P).relates (d ≫ b) w := by
      intro S w d
      simp only [F, holds_inf, holds_pull, comp_lift, lift_fst, lift_snd_assoc]
    have k := cases_exists a F (fun S e x hx => ?_) (fun S e he => ?_)
    · exact k.map fun _ d ⟨w, hw⟩ => ⟨w, (hF w d).mp hw⟩
    · -- `a = x̄` here; split on `b`.
      have k' := cases_exists (e ≫ b) (pull ((obj P).carrier ◁ e) F)
        (fun S' e' y hy => ?_) (fun S' e' he' => ?_)
      · exact k'.map fun _ d ⟨w, hw⟩ => ⟨w, by rwa [holds_pull, lift_whiskerLeft] at hw⟩
      · -- `a = x̄`, `b = ȳ`: a common upper bound in the ideal under `j`.
        have hxa : e' ≫ e ≫ a = (e' ≫ x) ≫ bar P := by rw [hx, Category.assoc]
        obtain ⟨q, hq, hxq⟩ := (holds_liftFamily_bar _ _).mp
          (show Family.Holds (liftFamily g) ((e' ≫ x) ≫ bar P) (e' ≫ e ≫ j) by
            rw [← hxa]; simpa only [Category.assoc] using Family.reindex (e' ≫ e) ha)
        obtain ⟨q', hq', hyq⟩ := (holds_liftFamily_bar _ _).mp
          (show Family.Holds (liftFamily g) (y ≫ bar P) (e' ≫ e ≫ j) by
            rw [← hy]; simpa only [Category.assoc] using Family.reindex (e' ≫ e) hb)
        have e₁ : q' = q := value_unique hq' hq
        rw [e₁] at hyq
        refine (Ideal.directed P hxq hyq).map fun V d ⟨c, hc, hxc, hyc⟩ => ⟨c ≫ bar P, ?_⟩
        rw [holds_pull, lift_whiskerLeft, hF]
        refine ⟨(holds_liftFamily_bar _ _).mpr ⟨d ≫ q, by
          simp only [Category.assoc, hq], by simpa only [Category.assoc] using hc⟩, ?_, ?_⟩
        · have h' : (d ≫ e') ≫ e ≫ a = (d ≫ e' ≫ x) ≫ bar P := by
            rw [Category.assoc, hxa]; simp only [Category.assoc]
          rw [Category.assoc, h', bar_le_bar]
          simpa only [Category.assoc] using hxc
        · have h' : (d ≫ e') ≫ e ≫ b = (d ≫ y) ≫ bar P := by
            rw [Category.assoc, hy, Category.assoc]
          rw [Category.assoc, h', bar_le_bar]
          exact hyc
      · -- `a = x̄`, `b = ∗`: take `a`.
        refine Locally.here ⟨e' ≫ e ≫ a, ?_⟩
        rw [holds_pull, lift_whiskerLeft, hF, Category.id_comp]
        refine ⟨by simpa only [Category.assoc] using Family.reindex (e' ≫ e) ha,
          by simpa only [Category.assoc] using (obj P).refl (e' ≫ e ≫ a), ?_⟩
        rw [Category.assoc, he']
        exact star_le _
    · -- `a = ∗`: take `b`.
      refine Locally.here ⟨e ≫ b, ?_⟩
      rw [Category.id_comp, hF]
      exact ⟨Family.reindex e hb, by rw [he]; exact star_le _,
        (obj P).refl _⟩

/-- `(p, x) ↦ {∗} ∪ {b̄ | ∃a : p. b ∈ g(x(a))}`, monotone in the partial element. -/
def liftIdeal : Partial.obj (omegaLift ρ) Q ⟶ Ideal.obj (obj P) :=
  OmegaFunctor.ofArrow (Ideal.encode (obj P) (liftFamily g) (liftFamily_isIdeal g)) (by
    intro T s s' h
    apply (Ideal.relates_iff _ _ _).mpr
    intro V e z hz
    rw [← Category.assoc, Ideal.mem_encode] at hz ⊢
    rw [holds_liftFamily] at hz ⊢
    intro W d b hb
    obtain ⟨q, hq, hbq⟩ := hz d b hb
    obtain ⟨q', hq', hqq'⟩ := (Partial.relates_iff _ _).mp h (d ≫ e) q
      (by simpa only [Category.assoc] using hq)
    refine ⟨q', by simpa only [Category.assoc] using hq', ?_⟩
    have k := (Ideal.relates_iff _ _ _).mp (g.map_rel hqq') (𝟙 W) b
      (by simpa only [Category.id_comp] using hbq)
    simpa only [Category.id_comp] using k)

theorem mem_liftIdeal (z : Γ ⟶ (obj P).carrier) (s : Γ ⟶ (omegaLift ρ Q.carrier).obj) :
    Ideal.Mem (obj P) z (s ≫ (liftIdeal g).arrow) ↔ Family.Holds (liftFamily g) z s :=
  Ideal.mem_encode (obj P) (liftFamily g) (liftFamily_isIdeal g) z s

end LiftIdeal

end OnePlus

/-! ## The presentation `(1 + B, ρ̃)` -/

namespace ApproximationPresentation

open OnePlus

variable (R : ApproximationPresentation ρ)

/-- The rows `r̃(z) = {u | ∀a. u = ā ⇒ ∃b. z = b̄ ∧ ρ(a, b)}` of `1 + B`. -/
def onePlusRows : OnePlus.obj R.B ⟶ Ideal.obj (OnePlus.obj R.B) :=
  (Partial.obj (omegaLift ρ) R.B).inductionMap (OnePlus.incl R.B) ≫ liftIdeal R.r

variable {R}

theorem mem_onePlusRows (u z : Γ ⟶ (OnePlus.obj R.B).carrier) :
    Ideal.Mem (OnePlus.obj R.B) u (z ≫ R.onePlusRows.arrow) ↔
      ∀ ⦃T : C⦄ (e : T ⟶ Γ) (a : T ⟶ R.B.carrier), e ≫ u = a ≫ bar R.B →
        ∃ b : T ⟶ R.B.carrier, e ≫ z = b ≫ bar R.B ∧ R.Approx a b := by
  rw [onePlusRows, OmegaFunctor.arrow_comp, ← Category.assoc, mem_liftIdeal, holds_liftFamily]
  refine forall_congr' fun T => forall_congr' fun e => forall_congr' fun a =>
    imp_congr_right fun _ => exists_congr fun b => and_congr ?_ Iff.rfl
  rw [← Category.assoc]
  exact incl_eq_defined_iff (e ≫ z) b

theorem star_mem_onePlusRows (z : Γ ⟶ (OnePlus.obj R.B).carrier) :
    Ideal.Mem (OnePlus.obj R.B) (toUnit Γ ≫ star R.B) (z ≫ R.onePlusRows.arrow) := by
  rw [onePlusRows, OmegaFunctor.arrow_comp, ← Category.assoc, mem_liftIdeal]
  exact holds_liftFamily_star _

theorem bar_mem_onePlusRows (a : Γ ⟶ R.B.carrier) (z : Γ ⟶ (OnePlus.obj R.B).carrier) :
    Ideal.Mem (OnePlus.obj R.B) (a ≫ bar R.B) (z ≫ R.onePlusRows.arrow) ↔
      ∃ b : Γ ⟶ R.B.carrier, z = b ≫ bar R.B ∧ R.Approx a b := by
  rw [onePlusRows, OmegaFunctor.arrow_comp, ← Category.assoc, mem_liftIdeal,
    holds_liftFamily_bar]
  refine exists_congr fun b => and_congr ?_ Iff.rfl
  exact incl_eq_defined_iff z b

theorem onePlusRows_trans {u w z : Γ ⟶ (OnePlus.obj R.B).carrier}
    (h₁ : Ideal.Mem (OnePlus.obj R.B) u (w ≫ R.onePlusRows.arrow))
    (h₂ : Ideal.Mem (OnePlus.obj R.B) w (z ≫ R.onePlusRows.arrow)) :
    Ideal.Mem (OnePlus.obj R.B) u (z ≫ R.onePlusRows.arrow) := by
  rw [mem_onePlusRows] at h₁ h₂ ⊢
  intro T e a ha
  obtain ⟨b', hb', hab'⟩ := h₁ e a ha
  obtain ⟨b, hb, hb'b⟩ := h₂ e b' hb'
  exact ⟨b, hb, hab'.trans hb'b⟩

variable (R)

/-- Each row lies below the principal ideal: `ρ̃ ⊆ ≤`, by (4.11) for `ρ`. -/
theorem onePlusRows_le_yoneda : R.onePlusRows ≤ Ideal.yoneda (OnePlus.obj R.B) := by
  intro T z
  apply (Ideal.relates_iff ..).mpr
  intro V e u hu
  rw [← Category.assoc, mem_onePlusRows] at hu
  rw [← Category.assoc, Ideal.mem_yoneda, OnePlus.relates_iff, Partial.relates_iff]
  intro W d x hx
  obtain ⟨b, hb, hxb⟩ := hu d x ((incl_eq_defined_iff (d ≫ u) x).mp
    (by simpa only [Category.assoc] using hx))
  refine ⟨b, ?_, hxb.le⟩
  have k := (incl_eq_defined_iff (d ≫ e ≫ z) b).mpr (by simpa only [Category.assoc] using hb)
  simpa only [Category.assoc] using k

/-- Interpolation for `ρ̃`, by cases and (4.11): `∗` interpolates below every row, and
`ρ(a, b)` is interpolated by some `ρ(a, c) ∧ ρ(c, b)`. -/
theorem onePlusRows_idempotent : R.onePlusRows ≫ Ideal.extend R.onePlusRows = R.onePlusRows := by
  apply OmegaFunctor.ext
  apply Ideal.ext
  intro T e p
  rw [OmegaFunctor.arrow_comp, ← Category.assoc, Ideal.mem_extend]
  constructor
  · rintro ⟨V, d, hd, q, hq, hpq⟩
    have := hd
    apply Ideal.mem_reflect _ d
    have k := onePlusRows_trans (z := d ≫ e) hpq (by simpa only [Category.assoc] using hq)
    simpa only [Category.assoc] using k
  · intro hp
    let F : Subobject ((OnePlus.obj R.B).carrier ⊗ T) :=
      pull (lift (fst _ _) (snd _ _ ≫ e ≫ R.onePlusRows.arrow)) (Ideal.family _) ⊓
        pull (lift (snd _ _ ≫ p) (fst _ _ ≫ R.onePlusRows.arrow)) (Ideal.family _)
    have hF : ∀ {S : C} (w : S ⟶ (OnePlus.obj R.B).carrier) (d : S ⟶ T), F.Factors (lift w d) ↔
        Ideal.Mem _ w (d ≫ e ≫ R.onePlusRows.arrow) ∧
          Ideal.Mem _ (d ≫ p) (w ≫ R.onePlusRows.arrow) := by
      intro S w d
      simp only [F, holds_inf, holds_pull, comp_lift, lift_fst, lift_snd_assoc, lift_fst_assoc]
    have k := cases_exists p F (fun S d a ha => ?_) (fun S d hd => ?_)
    · exact k.map fun _ d ⟨w, hw⟩ => ⟨w, (hF w d).mp hw⟩
    · have hp' : Ideal.Mem _ (a ≫ bar R.B) ((d ≫ e) ≫ R.onePlusRows.arrow) := by
        rw [← ha]
        simpa only [Category.assoc] using Ideal.mem_reindex _ hp d
      obtain ⟨b, hb, hab⟩ := (bar_mem_onePlusRows a (d ≫ e)).mp hp'
      refine hab.interpolate.map fun V d' ⟨c, hac, hcb⟩ => ⟨c ≫ bar R.B, ?_⟩
      rw [hF]
      constructor
      · have k := (bar_mem_onePlusRows c (d' ≫ d ≫ e)).mpr ⟨d' ≫ b, by
          rw [hb, Category.assoc], hcb⟩
        simpa only [Category.assoc] using k
      · have k := (bar_mem_onePlusRows (d' ≫ a) (c ≫ bar R.B)).mpr ⟨c, rfl, hac⟩
        have e' : (d' ≫ d) ≫ p = (d' ≫ a) ≫ bar R.B := by rw [Category.assoc, ha, Category.assoc]
        rw [e']
        exact k
    · refine Locally.here ⟨toUnit S ≫ star R.B, ?_⟩
      rw [hF, Category.id_comp]
      refine ⟨by simpa only [Category.assoc] using star_mem_onePlusRows (R := R) (d ≫ e), ?_⟩
      rw [hd]
      exact star_mem_onePlusRows _

/-- **Theorem 4.53**, last assertion: the presentation `B̃ = 1 + B` with a new least basis
point `∗` and the relation `ρ̃` (`onePlus_approx_star`, `onePlus_approx_bar_star`,
`onePlus_approx_bar_bar`). -/
abbrev onePlus : ApproximationPresentation ρ where
  B := OnePlus.obj R.B
  r := R.onePlusRows
  le_yoneda := R.onePlusRows_le_yoneda
  idempotent := R.onePlusRows_idempotent

variable {R}

theorem onePlus_approx (u z : Γ ⟶ (OnePlus.obj R.B).carrier) :
    R.onePlus.Approx u z ↔ ∀ ⦃T : C⦄ (e : T ⟶ Γ) (a : T ⟶ R.B.carrier), e ≫ u = a ≫ bar R.B →
      ∃ b : T ⟶ R.B.carrier, e ≫ z = b ≫ bar R.B ∧ R.Approx a b :=
  mem_onePlusRows u z

/-- `ρ̃(∗, z) = ⊤`. -/
theorem onePlus_approx_star (z : Γ ⟶ (OnePlus.obj R.B).carrier) :
    R.onePlus.Approx (toUnit Γ ≫ star R.B) z :=
  star_mem_onePlusRows z

/-- `ρ̃(ā, ∗) = ⊥`: it holds only in a degenerate context. -/
theorem onePlus_approx_bar_star (a : Γ ⟶ R.B.carrier) :
    R.onePlus.Approx (a ≫ bar R.B) (toUnit Γ ≫ star R.B) ↔ Truth.Degenerate ρ Γ := by
  constructor
  · intro h
    obtain ⟨b, hb, -⟩ := (bar_mem_onePlusRows a _).mp h
    have k := congrArg (· ≫ OnePlus.incl R.B) hb
    simp only [Category.assoc, star_incl, bar_incl] at k
    exact (Partial.bot_value _ b).mp k
  · intro h
    exact h.factors _ _

/-- `ρ̃(ā, b̄) = ρ(a, b)`. -/
theorem onePlus_approx_bar_bar (a b : Γ ⟶ R.B.carrier) :
    R.onePlus.Approx (a ≫ bar R.B) (b ≫ bar R.B) ↔ R.Approx a b := by
  have : Mono (bar R.B) := bar_mono
  change Ideal.Mem _ (a ≫ bar R.B) ((b ≫ bar R.B) ≫ R.onePlusRows.arrow) ↔ _
  rw [bar_mem_onePlusRows]
  constructor
  · rintro ⟨b', hb', hab'⟩
    rwa [(cancel_mono (bar R.B)).mp hb']
  · exact fun h => ⟨b, rfl, h⟩

/-! ## Searchability -/

section Searchable

/-- **Theorem 4.53:** `ρ̃` is `Σ`-classified, by cases: `ρ̃(∗, z) = ⊤`, `ρ̃(ā, ∗) = ⊥` and
`ρ̃(ā, b̄) = ρ(a, b)`. -/
theorem onePlus_classified (hD : IsDominance ρ σ) (hbot : σ.Factors (Truth.bot ρ))
    (hR : R.IsSearchable σ) : Admissible ρ σ R.onePlus.relation := by
  refine OnePlus.admissible_cases (fst (OnePlus.obj R.B).carrier (OnePlus.obj R.B).carrier) _
    (fun S e a ha => ?_) (fun S e he => ?_)
  · refine OnePlus.admissible_cases (e ≫ snd (OnePlus.obj R.B).carrier (OnePlus.obj R.B).carrier)
      _ (fun S' e' b hb => ?_) (fun S' e' he' => ?_)
    · have h : pull e' (pull e R.onePlus.relation) = pull (lift (e' ≫ a) b) R.relation := by
        apply eq_of_holds
        intro V x
        have hs : x ≫ e' ≫ e ≫ snd (OnePlus.obj R.B).carrier (OnePlus.obj R.B).carrier =
            (x ≫ b) ≫ bar R.B := by rw [hb, Category.assoc]
        have h₁ : (x ≫ e') ≫ e = lift ((x ≫ e' ≫ a) ≫ bar R.B) ((x ≫ b) ≫ bar R.B) := by
          apply CartesianMonoidalCategory.hom_ext
          · simp only [lift_fst, Category.assoc, ha]
          · rw [lift_snd, ← hs]
            exact (Category.assoc _ _ _).trans (Category.assoc _ _ _)
        rw [holds_pull, holds_pull, holds_pull, h₁, relation_holds, onePlus_approx_bar_bar,
          comp_lift, relation_holds]
      rw [h]
      exact admissible_pullback ρ σ _ hR.classified
    · have h : pull e' (pull e R.onePlus.relation) = Truth.falsum ρ S' := by
        apply eq_of_holds
        intro V x
        have hs : x ≫ e' ≫ e ≫ snd (OnePlus.obj R.B).carrier (OnePlus.obj R.B).carrier =
            toUnit V ≫ star R.B := by rw [he', comp_toUnit_assoc]
        have h₁ : (x ≫ e') ≫ e = lift ((x ≫ e' ≫ a) ≫ bar R.B) (toUnit V ≫ star R.B) := by
          apply CartesianMonoidalCategory.hom_ext
          · simp only [lift_fst, Category.assoc, ha]
          · rw [lift_snd, ← hs]
            exact (Category.assoc _ _ _).trans (Category.assoc _ _ _)
        rw [holds_pull, holds_pull, h₁, relation_holds, onePlus_approx_bar_star,
          Truth.holds_falsum]
      rw [h]
      exact Truth.admissible_falsum hbot S'
  · have h : pull e R.onePlus.relation = ⊤ := by
      apply eq_of_holds
      intro V x
      refine iff_of_true ?_ (holds_top _)
      have h₁ : x ≫ e = lift (toUnit V ≫ star R.B) (x ≫ e ≫ snd _ _) := by
        apply CartesianMonoidalCategory.hom_ext
        · rw [lift_fst, Category.assoc, he, comp_toUnit_assoc]
        · rw [lift_snd, Category.assoc]
      rw [holds_pull, h₁, relation_holds]
      exact onePlus_approx_star _
    rw [h]
    exact hD.total S

/-- **Theorem 4.53:** the carrier `1 + B` is overt when `2` and `B` are (Lemma 2.13: a finite
sum of overt objects). An existential over `1 + B` splits along the decidable extent. -/
theorem onePlus_overt (hover : Overt ρ σ (Two.obj ρ).carrier) (hB : Overt ρ σ R.B.carrier) :
    Overt ρ σ (OnePlus.obj R.B).carrier := by
  intro T P hP
  let Q : Subobject ((Two.obj ρ).carrier ⊗ T) := (Subobject.«exists» (tag R.B ▷ T)).obj P
  have e : (Subobject.«exists» (snd _ T)).obj P = (Subobject.«exists» (snd _ T)).obj Q := by
    rw [← whiskerRight_snd (tag R.B) T, Subobject.exists_comp]
  rw [e]
  apply hover T Q
  refine Two.admissible_cases (fst _ _) Q (fun S d hd => ?_) (fun S d hd => ?_)
  · -- Where the extent is true: the old basis points.
    have h : pull d Q = pull (d ≫ snd _ _)
        ((Subobject.«exists» (snd R.B.carrier T)).obj (pull (bar R.B ▷ T) P)) := by
      apply eq_of_holds
      intro V x
      rw [holds_pull, holds_pull, holds_exists, holds_exists]
      constructor
      · refine fun h => h.map fun W k ⟨a, ha, hPa⟩ => ?_
        obtain ⟨b, hb⟩ := exists_bar_of_tag (z := a ≫ fst _ _) (by
          have k' := congrArg (· ≫ fst _ _) ha
          simp only [Category.assoc, whiskerRight_fst, hd] at k'
          rw [Category.assoc, k']
          simp only [comp_toUnit_assoc])
        refine ⟨lift b (a ≫ snd _ _), ?_, ?_⟩
        · rw [lift_snd]
          have k' := congrArg (· ≫ snd _ _) ha
          simpa only [Category.assoc, whiskerRight_snd] using k'
        · rw [holds_pull, lift_whiskerRight, ← hb, lift_comp_fst_snd]
          exact hPa
      · refine fun h => h.map fun W k ⟨a', ha', hPa'⟩ => ⟨a' ≫ (bar R.B ▷ T), ?_, ?_⟩
        · apply CartesianMonoidalCategory.hom_ext
          · simp only [Category.assoc, whiskerRight_fst]
            erw [whiskerRight_fst_assoc, bar_tag, hd]
            simp only [comp_toUnit_assoc]
          · simp only [Category.assoc, whiskerRight_snd]
            simpa only [Category.assoc] using ha'
        · rwa [holds_pull] at hPa'
    rw [h]
    exact admissible_pullback ρ σ _ (hB T _ (admissible_pullback ρ σ _ hP))
  · -- Where the extent is false: the new point `∗`.
    have h : pull d Q = pull (lift (toUnit S ≫ star R.B) (d ≫ snd _ _)) P := by
      apply eq_of_holds
      intro V x
      rw [holds_pull, holds_pull, holds_exists, comp_lift]
      constructor
      · rintro ⟨W, k, hk, a, ha, hPa⟩
        have := hk
        apply holds_of_cover k
        have hfst : a ≫ fst _ _ = toUnit W ≫ star R.B := eq_star_of_tag (by
          have k' := congrArg (· ≫ fst _ _) ha
          simp only [Category.assoc, whiskerRight_fst, hd] at k'
          rw [Category.assoc, k']
          simp only [comp_toUnit_assoc])
        have hsnd : a ≫ snd _ _ = k ≫ x ≫ d ≫ snd _ _ := by
          have k' := congrArg (· ≫ snd _ _) ha
          simpa only [Category.assoc, whiskerRight_snd] using k'
        have ha' : k ≫ lift (x ≫ toUnit S ≫ star R.B) (x ≫ d ≫ snd _ _) = a := by
          apply CartesianMonoidalCategory.hom_ext
          · rw [Category.assoc, lift_fst, hfst, comp_toUnit_assoc, comp_toUnit_assoc]
          · rw [Category.assoc, lift_snd, hsnd]
        rw [ha']
        exact hPa
      · intro h
        refine Locally.here ⟨lift (x ≫ toUnit S ≫ star R.B) (x ≫ d ≫ snd _ _), ?_, h⟩
        apply CartesianMonoidalCategory.hom_ext
        · simp only [Category.assoc, whiskerRight_fst, lift_fst_assoc, star_tag, hd,
            Category.id_comp]
        · simp only [Category.assoc, whiskerRight_snd, lift_snd, Category.id_comp]
    rw [h]
    exact admissible_pullback ρ σ _ hP

/-- **Theorem 4.53:** `(1 + B, ρ̃)` is a searchable presentation. The carrier is overt and the
relation is `Σ`-classified. -/
theorem IsSearchable.onePlus (hD : IsDominance ρ σ) (hbot : σ.Factors (Truth.bot ρ))
    (hover : Overt ρ σ (Two.obj ρ).carrier) (hR : R.IsSearchable σ) :
    R.onePlus.IsSearchable σ where
  overt := onePlus_overt hover hR.overt
  classified := onePlus_classified hD hbot hR

end Searchable

/-! ## `D_r̃ ≅ (D_r)⊥` -/

section Iso

/-- Every rounded ideal of `1 + B` contains `∗`, its least basis point. -/
theorem onePlus_star_mem (J : Γ ⟶ R.onePlus.rounded.carrier) :
    R.onePlus.Mem (toUnit Γ ≫ star R.B) J := by
  refine Mem.of_locally ((rounded_inhabited J).map fun T e ⟨w, hw⟩ => ?_)
  rw [comp_toUnit_assoc]
  exact Ideal.lower _ (star_le w) hw

/-! ### From partial elements to rounded ideals -/

variable (R) in
/-- `(p, x) ↦ {∗} ∪ {b̄ | ∃a : p. b ∈ x(a)}`, as an ideal of `1 + B`. -/
abbrev ofLiftIdeal : (omegaLift ρ R.rounded.carrier).obj ⟶ (Ideal.obj (OnePlus.obj R.B)).carrier :=
  (liftIdeal (P := R.B) R.incl).arrow

theorem mem_ofLiftIdeal (z : Γ ⟶ (OnePlus.obj R.B).carrier)
    (s : Γ ⟶ (omegaLift ρ R.rounded.carrier).obj) :
    Ideal.Mem (OnePlus.obj R.B) z (s ≫ R.ofLiftIdeal) ↔ ∀ ⦃T : C⦄ (e : T ⟶ Γ)
      (b : T ⟶ R.B.carrier), e ≫ z = b ≫ bar R.B → ∃ I : T ⟶ R.rounded.carrier,
        e ≫ s = I ≫ (omegaLift ρ R.rounded.carrier).defined ∧ R.Mem b I := by
  rw [mem_liftIdeal, holds_liftFamily]
  rfl

theorem bar_mem_ofLiftIdeal (b : Γ ⟶ R.B.carrier) (s : Γ ⟶ (omegaLift ρ R.rounded.carrier).obj) :
    Ideal.Mem (OnePlus.obj R.B) (b ≫ bar R.B) (s ≫ R.ofLiftIdeal) ↔
      ∃ I : Γ ⟶ R.rounded.carrier, s = I ≫ (omegaLift ρ R.rounded.carrier).defined ∧ R.Mem b I := by
  rw [mem_liftIdeal, holds_liftFamily_bar]
  rfl

theorem star_mem_ofLiftIdeal (s : Γ ⟶ (omegaLift ρ R.rounded.carrier).obj) :
    Ideal.Mem (OnePlus.obj R.B) (toUnit Γ ≫ star R.B) (s ≫ R.ofLiftIdeal) := by
  rw [mem_liftIdeal]
  exact holds_liftFamily_star s

/-- The ideal of a partial rounded ideal is rounded for `ρ̃`. -/
theorem ofLiftIdeal_rounded : R.onePlus.locus.Factors R.ofLiftIdeal := by
  rw [factors_locus_iff_rounded]
  intro T e z hz
  let F : Subobject ((OnePlus.obj R.B).carrier ⊗ T) :=
    pull (lift (fst _ _) (snd _ _ ≫ e ≫ R.ofLiftIdeal)) (Ideal.family _) ⊓
      pull (lift (snd _ _ ≫ z) (fst _ _)) R.onePlus.relation
  have hF : ∀ {S : C} (w : S ⟶ (OnePlus.obj R.B).carrier) (d : S ⟶ T), F.Factors (lift w d) ↔
      Ideal.Mem _ w (d ≫ e ≫ R.ofLiftIdeal) ∧ R.onePlus.Approx (d ≫ z) w := by
    intro S w d
    simp only [F, holds_inf, holds_pull, comp_lift, lift_fst, lift_snd_assoc, relation_holds]
  have k := OnePlus.cases_exists z F (fun S d b hb => ?_) (fun S d hd => ?_)
  · exact k.map fun _ d ⟨w, hw⟩ => ⟨w, (hF w d).mp hw⟩
  · have hb' : Ideal.Mem _ (b ≫ bar R.B) ((d ≫ e) ≫ R.ofLiftIdeal) := by
      rw [← hb]
      simpa only [Mem, Category.assoc] using Ideal.mem_reindex _ hz d
    obtain ⟨I, hI, hbI⟩ := (bar_mem_ofLiftIdeal b (d ≫ e)).mp hb'
    refine ((R.mem_iff_rounded I b).mp hbI).map fun V d' ⟨a, ha, hba⟩ => ⟨a ≫ bar R.B, ?_⟩
    rw [hF]
    constructor
    · have k := (bar_mem_ofLiftIdeal a (d' ≫ d ≫ e)).mpr ⟨d' ≫ I, by
        rw [hI, Category.assoc], ha⟩
      simpa only [Mem, Category.assoc] using k
    · have e' : (d' ≫ d) ≫ z = (d' ≫ b) ≫ bar R.B := by rw [Category.assoc, hb, Category.assoc]
      rw [e', onePlus_approx_bar_bar]
      exact hba
  · refine Locally.here ⟨toUnit S ≫ star R.B, ?_⟩
    rw [hF, Category.id_comp, hd]
    exact ⟨by simpa only [Mem, Category.assoc] using star_mem_ofLiftIdeal (R := R) (d ≫ e),
      onePlus_approx_star _⟩

variable (R) in
/-- **Theorem 4.53:** a partial ideal `(p, x)` gives the rounded ideal `J` of `1 + B` with
`J(∗) = ⊤` and `J(b̄) = ∃a : p. x(a)(b)`. -/
def ofLift : (omegaLift ρ R.rounded.carrier).obj ⟶ R.onePlus.rounded.carrier :=
  R.onePlus.locus.factorThru _ ofLiftIdeal_rounded

theorem mem_ofLift (z : Γ ⟶ (OnePlus.obj R.B).carrier)
    (s : Γ ⟶ (omegaLift ρ R.rounded.carrier).obj) :
    R.onePlus.Mem z (s ≫ R.ofLift) ↔ ∀ ⦃T : C⦄ (e : T ⟶ Γ) (b : T ⟶ R.B.carrier),
      e ≫ z = b ≫ bar R.B → ∃ I : T ⟶ R.rounded.carrier,
        e ≫ s = I ≫ (omegaLift ρ R.rounded.carrier).defined ∧ R.Mem b I := by
  change Ideal.Mem _ z ((s ≫ R.ofLift) ≫ R.onePlus.locus.arrow) ↔ _
  rw [Category.assoc, ofLift, Subobject.factorThru_arrow, mem_ofLiftIdeal]

/-- `J(b̄) = ∃a : p. x(a)(b)`. -/
theorem bar_mem_ofLift (b : Γ ⟶ R.B.carrier) (s : Γ ⟶ (omegaLift ρ R.rounded.carrier).obj) :
    R.onePlus.Mem (b ≫ bar R.B) (s ≫ R.ofLift) ↔
      ∃ I : Γ ⟶ R.rounded.carrier, s = I ≫ (omegaLift ρ R.rounded.carrier).defined ∧ R.Mem b I := by
  change Ideal.Mem _ _ ((s ≫ R.ofLift) ≫ R.onePlus.locus.arrow) ↔ _
  rw [Category.assoc, ofLift, Subobject.factorThru_arrow, bar_mem_ofLiftIdeal]

theorem ofLift_monotone ⦃T : C⦄ {s s' : T ⟶ (omegaLift ρ R.rounded.carrier).obj}
    (h : (Partial.obj (omegaLift ρ) R.rounded).relates s s') :
    R.onePlus.rounded.relates (s ≫ R.ofLift) (s' ≫ R.ofLift) := by
  apply (R.onePlus.rounded_relates _ _).mpr
  intro V e z hz
  rw [← Category.assoc, mem_ofLift] at hz ⊢
  intro W d b hb
  obtain ⟨I, hI, hbI⟩ := hz d b hb
  obtain ⟨I', hI', hII'⟩ := (Partial.relates_iff _ _).mp h (d ≫ e) I
    (by simpa only [Mem, Category.assoc] using hI)
  refine ⟨I', by simpa only [Mem, Category.assoc] using hI', ?_⟩
  have k := (R.rounded_relates I I').mp hII' (𝟙 W) b
    (by simpa only [Mem, Category.id_comp] using hbI)
  simpa only [Mem, Category.id_comp] using k

/-! ### From rounded ideals to partial elements -/

variable (R) in
/-- `{(b, J) | b̄ ∈ J}` on `B × D_r̃`. -/
def barMem : Subobject (R.B.carrier ⊗ R.onePlus.rounded.carrier) :=
  pull (bar R.B ▷ _) (R.onePlus.memberFamily (𝟙 _))

theorem holds_barMem (b : Γ ⟶ R.B.carrier) (J : Γ ⟶ R.onePlus.rounded.carrier) :
    Family.Holds R.barMem b J ↔ R.onePlus.Mem (b ≫ bar R.B) J := by
  change (pull _ _).Factors (lift b J) ↔ _
  rw [holds_pull, lift_whiskerRight]
  exact (holds_memberFamily (R := R.onePlus) (𝟙 _) (b ≫ bar R.B) J).trans
    (by rw [Category.comp_id])

variable (R) in
/-- The extent `p_J = ∃b J(b̄)` of a rounded ideal `J` of `1 + B`. -/
def extentSub : Subobject R.onePlus.rounded.carrier := existsOn R.B.carrier R.barMem

theorem factors_extentSub (J : Γ ⟶ R.onePlus.rounded.carrier) :
    R.extentSub.Factors J ↔ Locally Γ (fun T e =>
      ∃ b : T ⟶ R.B.carrier, R.onePlus.Mem (b ≫ bar R.B) (e ≫ J)) := by
  rw [extentSub, holds_existsOn]
  exact ⟨fun h => h.map fun _ _ ⟨b, hb⟩ => ⟨b, (holds_barMem b _).mp hb⟩,
    fun h => h.map fun _ _ ⟨b, hb⟩ => ⟨b, (holds_barMem b _).mpr hb⟩⟩

variable (R) in
/-- `{(c, j) | c̄ ∈ J}` over the extent. -/
def valueFamily : Subobject (R.B.carrier ⊗ (R.extentSub : C)) :=
  pull (R.B.carrier ◁ R.extentSub.arrow) R.barMem

theorem holds_valueFamily (c : Γ ⟶ R.B.carrier) (j : Γ ⟶ (R.extentSub : C)) :
    Family.Holds R.valueFamily c j ↔ R.onePlus.Mem (c ≫ bar R.B) (j ≫ R.extentSub.arrow) := by
  change (pull _ _).Factors (lift c j) ↔ _
  rw [holds_pull, lift_whiskerLeft]
  exact holds_barMem c _

/-- Under the extent, `{b | J(b̄)}` is an ideal of `B`: it is lower and directed because `J` is,
and inhabited by the extent. -/
theorem valueFamily_isIdeal : Ideal.IsIdeal R.B R.valueFamily where
  lower := by
    intro T j a b hab hb
    rw [holds_valueFamily] at hb ⊢
    exact Ideal.lower _ ((bar_le_bar a b).mpr hab) hb
  inhabited := by
    intro T j
    have h := (factors_extentSub (j ≫ R.extentSub.arrow)).mp (Subobject.factors_comp_arrow j)
    exact h.map fun _ e ⟨b, hb⟩ => ⟨b, (holds_valueFamily ..).mpr
      (by simpa only [Mem, Category.assoc] using hb)⟩
  directed := by
    intro T j a b ha hb
    rw [holds_valueFamily] at ha hb
    refine (Ideal.directed _ ha hb).map fun V e ⟨w, hw, haw, hbw⟩ => ?_
    obtain ⟨d, rfl, had⟩ := (bar_le_iff (e ≫ a) w).mp
      (by simpa only [Mem, Category.assoc] using haw)
    refine ⟨d, (holds_valueFamily ..).mpr (by simpa only [Mem, Category.assoc] using hw), had, ?_⟩
    exact (bar_le_bar _ _).mp (by simpa only [Mem, Category.assoc] using hbw)

variable (R) in
/-- The value `{b | J(b̄)}` as an ideal of `B`. -/
def valueIdeal : (R.extentSub : C) ⟶ (Ideal.obj R.B).carrier :=
  Ideal.encode R.B R.valueFamily valueFamily_isIdeal

theorem mem_valueIdeal (c : Γ ⟶ R.B.carrier) (j : Γ ⟶ (R.extentSub : C)) :
    Ideal.Mem R.B c (j ≫ R.valueIdeal) ↔
      R.onePlus.Mem (c ≫ bar R.B) (j ≫ R.extentSub.arrow) :=
  (Ideal.mem_encode _ _ _ c j).trans (holds_valueFamily c j)

/-- The value is rounded for `ρ`, because `J` is rounded for `ρ̃` and `ρ̃(c̄, w)` forces
`w = ā` with `ρ(c, a)`. -/
theorem valueIdeal_rounded : R.locus.Factors R.valueIdeal := by
  rw [factors_locus_iff_rounded]
  intro T e c hc
  rw [mem_valueIdeal] at hc
  refine ((R.onePlus.mem_iff_rounded _ _).mp hc).map fun V d ⟨w, hw, hcw⟩ => ?_
  obtain ⟨a, rfl, hca⟩ := (bar_mem_onePlusRows (d ≫ c) w).mp
    (by simpa only [Mem, Category.assoc] using hcw)
  refine ⟨a, ?_, hca⟩
  rw [← Category.assoc, mem_valueIdeal]
  simpa only [Mem, Category.assoc] using hw

variable (R) in
/-- The value `{b | J(b̄)} ∈ D_r`, under the extent. -/
def value : (R.extentSub : C) ⟶ R.rounded.carrier := R.locus.factorThru _ valueIdeal_rounded

theorem mem_value (c : Γ ⟶ R.B.carrier) (j : Γ ⟶ (R.extentSub : C)) :
    R.Mem c (j ≫ R.value) ↔ R.onePlus.Mem (c ≫ bar R.B) (j ≫ R.extentSub.arrow) := by
  change Ideal.Mem R.B c ((j ≫ R.value) ≫ R.locus.arrow) ↔ _
  rw [Category.assoc, value, Subobject.factorThru_arrow, mem_valueIdeal]

variable (R) in
/-- **Theorem 4.53:** a rounded ideal `J` of `1 + B` determines the extent `p = ∃b J(b̄)` and,
under `p`, the value `{b | J(b̄)} ∈ D_r`. -/
def toLift : R.onePlus.rounded.carrier ⟶ (omegaLift ρ R.rounded.carrier).obj :=
  (omegaLift ρ R.rounded.carrier).name R.extentSub.arrow R.value (admissible_all _ _)

theorem toLift_value (J : Γ ⟶ R.onePlus.rounded.carrier) (I : Γ ⟶ R.rounded.carrier) :
    J ≫ R.toLift = I ≫ (omegaLift ρ R.rounded.carrier).defined ↔
      R.extentSub.Factors J ∧ ∀ ⦃T : C⦄ (e : T ⟶ Γ) (c : T ⟶ R.B.carrier),
        R.Mem c (e ≫ I) ↔ R.onePlus.Mem (c ≫ bar R.B) (e ≫ J) := by
  rw [toLift, (omegaLift ρ _).value_iff ((omegaLift ρ _).name_pullback ..)]
  constructor
  · rintro ⟨w, hwJ, hwI⟩
    refine ⟨(factors_iff_arrow _ _).mpr ⟨w, hwJ⟩, fun T e c => ?_⟩
    rw [← hwI, ← hwJ, ← Category.assoc, mem_value, Category.assoc]
  · rintro ⟨hJ, hval⟩
    refine ⟨R.extentSub.factorThru J hJ, Subobject.factorThru_arrow _ _ _, ?_⟩
    apply R.rounded_ext
    intro T e c
    rw [← Category.assoc, mem_value, Category.assoc, Subobject.factorThru_arrow, hval]

theorem exists_toLift_value {J : Γ ⟶ R.onePlus.rounded.carrier} (hJ : R.extentSub.Factors J) :
    ∃ I : Γ ⟶ R.rounded.carrier, J ≫ R.toLift = I ≫ (omegaLift ρ R.rounded.carrier).defined := by
  refine ⟨R.extentSub.factorThru J hJ ≫ R.value, ?_⟩
  rw [toLift, (omegaLift ρ _).value_iff ((omegaLift ρ _).name_pullback ..)]
  exact ⟨R.extentSub.factorThru J hJ, Subobject.factorThru_arrow _ _ _, rfl⟩

theorem toLift_monotone ⦃T : C⦄ {J J' : T ⟶ R.onePlus.rounded.carrier}
    (h : R.onePlus.rounded.relates J J') :
    (Partial.obj (omegaLift ρ) R.rounded).relates (J ≫ R.toLift) (J' ≫ R.toLift) := by
  rw [Partial.relates_iff]
  intro V e I hI
  rw [← Category.assoc, toLift_value] at hI
  have hsub : ∀ ⦃W : C⦄ (d : W ⟶ V) (b : W ⟶ (OnePlus.obj R.B).carrier),
      R.onePlus.Mem b (d ≫ e ≫ J) → R.onePlus.Mem b (d ≫ e ≫ J') := by
    intro W d b hb
    have k := (R.onePlus.rounded_relates J J').mp h (d ≫ e) b
      (by simpa only [Mem, Category.assoc] using hb)
    simpa only [Mem, Category.assoc] using k
  have hJ' : R.extentSub.Factors (e ≫ J') := (factors_extentSub _).mpr
    (((factors_extentSub _).mp hI.1).map fun W d ⟨b, hb⟩ => ⟨b, hsub d _ hb⟩)
  obtain ⟨I', hI'⟩ := exists_toLift_value hJ'
  refine ⟨I', by rw [← Category.assoc]; exact hI', ?_⟩
  have hv' := ((toLift_value _ _).mp hI').2
  apply (R.rounded_relates I I').mpr
  intro W d c hc
  exact (hv' d c).mpr (hsub d _ ((hI.2 d c).mp hc))

/-! ### The isomorphism -/

theorem toLift_ofLift : R.toLift ≫ R.ofLift = 𝟙 _ := by
  apply R.onePlus.rounded_ext
  intro T e z
  rw [Category.comp_id, ← Category.assoc, mem_ofLift]
  constructor
  · intro h
    have k := OnePlus.cases z (pull (lift z (e ≫ R.onePlus.locus.arrow)) (Ideal.family _))
      (fun S d b hb => ?_) (fun S d hd => ?_)
    · rw [holds_pull, Category.id_comp] at k
      exact k
    · rw [holds_pull, comp_lift, hb]
      obtain ⟨I, hI, hbI⟩ := h d b hb
      rw [← Category.assoc, toLift_value] at hI
      have k' := (hI.2 (𝟙 S) b).mp (by simpa only [Mem, Category.id_comp] using hbI)
      simpa only [Mem, Category.id_comp, Category.assoc] using k'
    · rw [holds_pull, comp_lift, hd]
      simpa only [Mem, Category.assoc] using onePlus_star_mem (R := R) (d ≫ e)
  · intro hz S d b hb
    have hm : R.onePlus.Mem (b ≫ bar R.B) (d ≫ e) := by
      rw [← hb]
      exact Mem.reindex hz d
    have hJ : R.extentSub.Factors (d ≫ e) := (factors_extentSub _).mpr
      (Locally.here ⟨b, by simpa only [Mem, Category.id_comp] using hm⟩)
    obtain ⟨I, hI⟩ := exists_toLift_value hJ
    refine ⟨I, by rw [← Category.assoc]; exact hI, ?_⟩
    have k := (((toLift_value _ _).mp hI).2 (𝟙 S) b).mpr
      (by simpa only [Mem, Category.id_comp] using hm)
    simpa only [Mem, Category.id_comp] using k

theorem bar_mem_ofLift_defined (c : T ⟶ R.B.carrier) (d : T ⟶ Γ) (I : Γ ⟶ R.rounded.carrier) :
    R.onePlus.Mem (c ≫ bar R.B) (d ≫ (I ≫ (omegaLift ρ R.rounded.carrier).defined) ≫ R.ofLift) ↔
      R.Mem c (d ≫ I) := by
  have e' : d ≫ (I ≫ (omegaLift ρ R.rounded.carrier).defined) ≫ R.ofLift =
      ((d ≫ I) ≫ (omegaLift ρ R.rounded.carrier).defined) ≫ R.ofLift := by
    simp only [Category.assoc]
  rw [e', bar_mem_ofLift]
  constructor
  · rintro ⟨I'', h, hc⟩
    obtain rfl := Partial.value_unique (L := omegaLift ρ) rfl h
    exact hc
  · exact fun hc => ⟨d ≫ I, rfl, hc⟩

theorem ofLift_toLift : R.ofLift ≫ R.toLift = 𝟙 _ := by
  apply (omegaLift ρ R.rounded.carrier).hom_ext
  intro T x I
  rw [Category.comp_id, ← Category.assoc, toLift_value]
  constructor
  · rintro ⟨hJ, hval⟩
    obtain ⟨I', rfl⟩ : ∃ I' : T ⟶ R.rounded.carrier,
        x = I' ≫ (omegaLift ρ R.rounded.carrier).defined := by
      apply Partial.exists_value_of_locally
      refine ((factors_extentSub _).mp hJ).map fun V d ⟨b, hb⟩ => ?_
      obtain ⟨I'', hI'', -⟩ := (bar_mem_ofLift b (d ≫ x)).mp
        (by simpa only [Mem, Category.assoc] using hb)
      exact ⟨I'', hI''⟩
    congr 1
    apply R.rounded_ext
    intro V d c
    exact (bar_mem_ofLift_defined c d I').symm.trans (hval d c).symm
  · rintro rfl
    exact ⟨(factors_extentSub _).mpr ((R.rounded_inhabited I).map fun V d ⟨b, hb⟩ =>
      ⟨b, (bar_mem_ofLift_defined b d I).mpr hb⟩),
      fun V d c => (bar_mem_ofLift_defined c d I).symm⟩

variable (R) in
/-- **Theorem 4.53**, last assertion, on carriers: the rounded ideals of `1 + B` are the partial
elements of `D_r`. The two constructions are inverse order maps. -/
def roundedIso : R.onePlus.rounded ≅ Partial.obj (omegaLift ρ) R.rounded :=
  OmegaCat.isoOfArrows R.toLift R.ofLift (fun _ _ _ h => toLift_monotone h)
    (fun _ _ _ h => ofLift_monotone h) toLift_ofLift ofLift_toLift

@[simp] theorem roundedIso_hom_arrow : (R.roundedIso).hom.arrow = R.toLift := rfl

@[simp] theorem roundedIso_inv_arrow : (R.roundedIso).inv.arrow = R.ofLift := rfl

end Iso

end ApproximationPresentation

/-- An Ω-isomorphism of the carriers of two dcpos commutes with the suprema: both composites
are left adjoint to the unit, and left adjoints into a separated object are unique. -/
theorem Ideal.algebra_hom_of_iso {X Y : Ideal.Algebra ρ} (φ : X.A ≅ Y.A) :
    Ideal.completionFunctor.map φ.hom ≫ Y.a = X.a ≫ φ.hom := by
  have h₁ : OmegaFunctor.IsAdjoint (Ideal.completionFunctor.map φ.hom ≫ Y.a)
      (Ideal.yoneda Y.A ≫ Ideal.completionFunctor.map φ.inv) :=
    Ideal.adjoint_comp (Ideal.adjoint_map (OmegaFunctor.isAdjoint_of_iso φ))
      (Ideal.algebra_sup_adjoint Y)
  have h₂ : OmegaFunctor.IsAdjoint (X.a ≫ φ.hom) (φ.inv ≫ Ideal.yoneda X.A) :=
    Ideal.adjoint_comp (Ideal.algebra_sup_adjoint X) (OmegaFunctor.isAdjoint_of_iso φ)
  have hn : φ.inv ≫ Ideal.yoneda X.A = Ideal.yoneda Y.A ≫ Ideal.completionFunctor.map φ.inv :=
    Ideal.completionMonad.η.naturality φ.inv
  rw [hn] at h₂
  exact Ideal.leftAdjoint_unique (Ideal.algebra_separated Y) h₁ h₂

/-- An Ω-isomorphism of carriers is an isomorphism of dcpos. -/
def Ideal.algebraIsoOfIso {X Y : Ideal.Algebra ρ} (φ : X.A ≅ Y.A) : X ≅ Y :=
  Monad.Algebra.isoMk φ (Ideal.algebra_hom_of_iso φ)

namespace ApproximationPresentation

variable (R : ApproximationPresentation ρ)

/-- **Theorem 4.53**, last assertion: `D_r̃ ≅ (D_r)⊥` as dcpos. Order isomorphisms preserve
directed unions. -/
def completionIso : R.onePlus.completion ≅ Partial.dcpo R.completion :=
  Ideal.algebraIsoOfIso R.roundedIso

@[simp] theorem completionIso_hom_f_arrow : R.completionIso.hom.f.arrow = R.toLift := rfl

@[simp] theorem completionIso_inv_f_arrow : R.completionIso.inv.f.arrow = R.ofLift := rfl

/-! ## Observations -/

section Observations

open OnePlus

variable {R}

/-- Degeneracy of a context is local. -/
theorem degenerate_of_locally {T : C} (h : Locally T (fun S _ => Truth.Degenerate ρ S)) :
    Truth.Degenerate ρ T := by
  obtain ⟨S, d, hd, hS⟩ := h
  have := hd
  have k : (Truth.falsum ρ T).Factors (d ≫ 𝟙 T) := (Truth.holds_falsum ρ _).mpr hS
  exact (Truth.holds_falsum ρ (𝟙 T)).mp (holds_of_cover d k)

theorem onePlus_mem_basic (z w : Γ ⟶ (OnePlus.obj R.B).carrier) :
    R.onePlus.Mem z (w ≫ R.onePlus.basic.arrow) ↔ R.onePlus.Approx z w :=
  mem_basic (R := R.onePlus) z w

/-! ### The basis of `1 + B` in `(D_r)⊥` -/

/-- `φ(↓b̄) = η(↓b)`. -/
theorem bar_basic_toLift (b : Γ ⟶ R.B.carrier) :
    b ≫ bar R.B ≫ R.onePlus.basic.arrow ≫ R.toLift =
      b ≫ R.basic.arrow ≫ (omegaLift ρ R.rounded.carrier).defined := by
  have hm : ∀ ⦃T : C⦄ (e : T ⟶ Γ) (c : T ⟶ R.B.carrier), R.Mem c (e ≫ b ≫ R.basic.arrow) ↔
      R.onePlus.Mem (c ≫ bar R.B) (e ≫ b ≫ bar R.B ≫ R.onePlus.basic.arrow) := by
    intro T e c
    have e1 : e ≫ b ≫ R.basic.arrow = (e ≫ b) ≫ R.basic.arrow := (Category.assoc _ _ _).symm
    have e2 : e ≫ b ≫ bar R.B ≫ R.onePlus.basic.arrow =
        ((e ≫ b) ≫ bar R.B) ≫ R.onePlus.basic.arrow := by simp only [Category.assoc]
    rw [e1, e2, mem_basic, onePlus_mem_basic, onePlus_approx_bar_bar]
  have k := (toLift_value (b ≫ bar R.B ≫ R.onePlus.basic.arrow) (b ≫ R.basic.arrow)).mpr
    ⟨(factors_extentSub _).mpr ((R.rounded_inhabited (b ≫ R.basic.arrow)).map
      fun T e ⟨c, hc⟩ => ⟨c, (hm e c).mp hc⟩), hm⟩
  simpa only [Category.assoc] using k

/-- `φ(↓∗) = ⊥`: the new least basis point is the undefined element. -/
theorem star_basic_toLift :
    star R.B ≫ R.onePlus.basic.arrow ≫ R.toLift = Partial.bot ρ R.rounded.carrier := by
  apply (omegaLift ρ R.rounded.carrier).hom_ext
  intro T x I
  rw [Partial.bot_value]
  have e1 : x ≫ star R.B ≫ R.onePlus.basic.arrow ≫ R.toLift =
      ((x ≫ star R.B) ≫ R.onePlus.basic.arrow) ≫ R.toLift := by simp only [Category.assoc]
  rw [e1, toLift_value]
  constructor
  · rintro ⟨hJ, -⟩
    refine degenerate_of_locally (((factors_extentSub _).mp hJ).map fun S d ⟨c, hc⟩ => ?_)
    have e2 : d ≫ (x ≫ star R.B) ≫ R.onePlus.basic.arrow =
        (toUnit S ≫ star R.B) ≫ R.onePlus.basic.arrow := by
      rw [← Category.assoc, ← Category.assoc, toUnit_unique (d ≫ x) (toUnit S)]
    rw [e2, onePlus_mem_basic, onePlus_approx_bar_star] at hc
    exact hc
  · intro hT
    exact ⟨hT.factors _ _, fun S e c =>
      ⟨fun _ => (hT.comp e).factors _ _, fun _ => (hT.comp e).factors _ _⟩⟩

/-! ### `φ` is effective -/

/-- The trace of `U⁺ ∘ φ` at `b̄` is the trace of `U` at `b`. -/
theorem mem_trace_toLift_bar (b : Γ ⟶ R.B.carrier) (U : Γ ⟶ (Upper.obj R.rounded).carrier) :
    Upper.Mem (OnePlus.obj R.B) (b ≫ bar R.B)
        (((U ≫ Partial.positive R.rounded) ≫ Upper.comap R.roundedIso.hom) ≫
          R.onePlus.traceMap.arrow) ↔
      Upper.Mem R.B b (U ≫ R.traceMap.arrow) := by
  refine (mem_traceMap (R := R.onePlus) _ _).trans ((Upper.mem_comap _ _ _).trans ?_)
  have e1 : ((b ≫ bar R.B) ≫ R.onePlus.basic.arrow) ≫ R.roundedIso.hom.arrow =
      (b ≫ R.basic.arrow) ≫ (omegaLift ρ R.rounded.carrier).defined := by
    simp only [roundedIso_hom_arrow, Category.assoc]
    exact bar_basic_toLift b
  rw [e1, Partial.eta_mem_positive, mem_traceMap]

/-- The trace of `U⁺ ∘ φ` at `∗` is false: `U⁺(⊥) = ⊥`. -/
theorem mem_trace_toLift_star (U : Γ ⟶ (Upper.obj R.rounded).carrier) :
    Upper.Mem (OnePlus.obj R.B) (toUnit Γ ≫ star R.B)
        (((U ≫ Partial.positive R.rounded) ≫ Upper.comap R.roundedIso.hom) ≫
          R.onePlus.traceMap.arrow) ↔
      Truth.Degenerate ρ Γ := by
  refine ⟨fun h => ?_, fun hΓ => hΓ.factors _ _⟩
  have h' := ((mem_traceMap (R := R.onePlus) _ _).trans (Upper.mem_comap _ _ _)).mp h
  have e1 : ((toUnit Γ ≫ star R.B) ≫ R.onePlus.basic.arrow) ≫ R.roundedIso.hom.arrow =
      toUnit Γ ≫ Partial.bot ρ R.rounded.carrier := by
    simp only [roundedIso_hom_arrow, Category.assoc]
    rw [star_basic_toLift]
  rw [e1, Partial.mem_positive] at h'
  refine degenerate_of_locally (h'.map fun S d ⟨x, hx, _⟩ => ?_)
  rw [← Category.assoc, Partial.bot_value] at hx
  exact hx

/-- **Theorem 4.53**, observations: each generator `U⁺` of the lift pulls back along `φ` to
an observation of `1 + B`. It is Scott open, and its trace is `Σ`-valued: `⊥` at `∗` and the
trace of `U` at `b̄`. -/
theorem positive_comap_toLift_mem (hbot : σ.Factors (Truth.bot ρ)) {T : C}
    (U : T ⟶ (Upper.obj R.rounded).carrier) (hU : (R.obs σ).Factors U) :
    (R.onePlus.obs σ).Factors
      ((U ≫ Partial.positive R.rounded) ≫ Upper.comap R.roundedIso.hom) := by
  obtain ⟨hUs, hUt⟩ := (R.factors_obs_iff U).mp hU
  refine (R.onePlus.factors_obs_iff _).mpr
    ⟨Upper.IsScott.invImage R.completionIso.hom (Partial.isScott_positive hUs), ?_⟩
  rw [Positive.factors_uppers_iff]
  intro S e z
  refine OnePlus.admissible_cases z _ (fun S' d b hb => ?_) (fun S' d hd => ?_)
  · refine (congrArg (Admissible ρ σ) (eq_of_holds fun V k => ?_)).mpr
      ((Positive.factors_uppers_iff _).mp hUt (d ≫ e) b)
    rw [holds_pull, Points.factors_value, Points.factors_value]
    have e1 : (k ≫ d) ≫ z = (k ≫ b) ≫ bar R.B := by rw [Category.assoc, hb, Category.assoc]
    have e2 : (k ≫ d) ≫ e ≫ ((U ≫ Partial.positive R.rounded) ≫
        Upper.comap R.roundedIso.hom) ≫ R.onePlus.traceMap.arrow =
        ((((k ≫ d ≫ e) ≫ U) ≫ Partial.positive R.rounded) ≫ Upper.comap R.roundedIso.hom) ≫
          R.onePlus.traceMap.arrow := by simp only [Category.assoc]
    rw [e1, e2, mem_trace_toLift_bar]
    simp only [Category.assoc]
  · refine (congrArg (Admissible ρ σ) (eq_of_holds fun V k => ?_)).mpr
      (Truth.admissible_falsum hbot S')
    rw [holds_pull, Points.factors_value, Truth.holds_falsum]
    have e1 : (k ≫ d) ≫ z = toUnit V ≫ star R.B := by
      rw [Category.assoc, hd, comp_toUnit_assoc]
    have e2 : (k ≫ d) ≫ e ≫ ((U ≫ Partial.positive R.rounded) ≫
        Upper.comap R.roundedIso.hom) ≫ R.onePlus.traceMap.arrow =
        ((((k ≫ d ≫ e) ≫ U) ≫ Partial.positive R.rounded) ≫ Upper.comap R.roundedIso.hom) ≫
          R.onePlus.traceMap.arrow := by simp only [Category.assoc]
    rw [e1, e2, mem_trace_toLift_star]

/-! ### `ψ` is effective -/

variable (R) in
/-- The coordinate opens of `1 + B`, read on `(D_r)⊥` through `ψ`. -/
def liftCoordinate :
    (OnePlus.obj R.B).carrier ⟶ (Upper.obj (Partial.obj (omegaLift ρ) R.rounded)).carrier :=
  R.onePlus.coordinate ≫ Upper.comap R.roundedIso.inv

theorem mem_liftCoordinate (z : Γ ⟶ (OnePlus.obj R.B).carrier)
    (s : Γ ⟶ (omegaLift ρ R.rounded.carrier).obj) :
    Upper.Mem (Partial.obj (omegaLift ρ) R.rounded) s (z ≫ R.liftCoordinate) ↔
      R.onePlus.Mem z (s ≫ R.ofLift) := by
  rw [liftCoordinate, ← Category.assoc, Upper.mem_comap, mem_coordinate]
  rfl

/-- `δ_{b̄} ∘ ψ = (δ_b)⁺`. -/
theorem bar_liftCoordinate (b : Γ ⟶ R.B.carrier) :
    b ≫ bar R.B ≫ R.liftCoordinate = (b ≫ R.coordinate) ≫ Partial.positive R.rounded := by
  apply Upper.ext
  intro T e s
  have e1 : e ≫ b ≫ bar R.B ≫ R.liftCoordinate = ((e ≫ b) ≫ bar R.B) ≫ R.liftCoordinate := by
    simp only [Category.assoc]
  have e2 : e ≫ (b ≫ R.coordinate) ≫ Partial.positive R.rounded =
      (e ≫ b ≫ R.coordinate) ≫ Partial.positive R.rounded := by simp only [Category.assoc]
  rw [e1, e2, mem_liftCoordinate, bar_mem_ofLift, Partial.mem_positive]
  constructor
  · rintro ⟨I, rfl, hI⟩
    refine Locally.here ⟨I, Category.id_comp _, ?_⟩
    rw [Category.id_comp, ← Category.assoc, mem_coordinate]
    exact hI
  · intro h
    obtain ⟨I, rfl⟩ := Partial.exists_value_of_locally (h.map fun _ d ⟨x, hx, _⟩ => ⟨x, hx⟩)
    refine ⟨I, rfl, Mem.of_locally (h.map fun V d ⟨x, hx, hxU⟩ => ?_)⟩
    obtain rfl : x = d ≫ I := Partial.value_unique (L := omegaLift ρ) hx (Category.assoc _ _ _).symm
    have k := (mem_coordinate R (d ≫ e ≫ b) (d ≫ I)).mp
      (by simpa only [Category.assoc] using hxU)
    exact k

/-- `δ_∗ ∘ ψ = ⊤`. -/
theorem star_liftCoordinate :
    star R.B ≫ R.liftCoordinate = Upper.top (Partial.obj (omegaLift ρ) R.rounded) := by
  apply Upper.ext
  intro T e s
  have e1 : e ≫ star R.B ≫ R.liftCoordinate = (toUnit T ≫ star R.B) ≫ R.liftCoordinate := by
    rw [← Category.assoc, toUnit_unique e (toUnit T)]
  rw [e1, mem_liftCoordinate]
  exact ⟨fun _ => Upper.mem_top .., fun _ => onePlus_star_mem (s ≫ R.ofLift)⟩

/-- The coordinate opens of `1 + B`, read through `ψ`, are observations of the lift,
uniformly: `⊤` at `∗` and the generator `(δ_b)⁺` at `b̄`. -/
theorem liftCoordinate_mem (hD : IsDominance ρ σ) (hR : R.IsSearchable σ) :
    (Partial.observed (R.observed hD)).obs.Factors R.liftCoordinate := by
  have k := OnePlus.cases (𝟙 _) (pull R.liftCoordinate (Partial.observed (R.observed hD)).obs)
    (fun S d b hb => ?_) (fun S d hd => ?_)
  · rw [holds_pull, Category.id_comp] at k
    exact k
  · rw [Category.comp_id] at hb
    rw [holds_pull, hb, Category.assoc, bar_liftCoordinate]
    exact Partial.positive_mem_observed (R.observed hD) (R.coordinate_mem_obs_at hR b)
  · rw [Category.comp_id] at hd
    rw [holds_pull, hd, Category.assoc, star_liftCoordinate]
    exact ObservedDcpo.obs_top _ S

/-- The open of a `Σ`-valued rounded trace `S` on `1 + B`, read on `(D_r)⊥`, is the union of
the opens `δ_z ∘ ψ` over the subfamily `{z | S(z)}`. -/
theorem comap_ofLift_extension {T : C} (t : T ⟶ (Upper.obj (OnePlus.obj R.B)).carrier) :
    (t ≫ R.onePlus.extensionMap.arrow) ≫ Upper.comap R.roundedIso.inv =
      Upper.union (Partial.obj (omegaLift ρ) R.rounded)
        (Family.image R.liftCoordinate (R.onePlus.familyOf t)) := by
  apply Upper.ext
  intro T' e s
  rw [Upper.mem_union_image, ← Category.assoc, Upper.mem_comap, ← Category.assoc,
    mem_extensionMap (R := R.onePlus)]
  simp only [familyOf, Family.holds_changeParam]
  constructor
  · refine fun h => h.map fun _ d ⟨z, hz, hzt⟩ => ⟨z, ?_, ?_⟩
    · simpa only [Category.assoc] using hzt
    · rw [mem_liftCoordinate]
      simpa only [Mem, roundedIso_inv_arrow, Category.assoc] using hz
  · refine fun h => h.map fun _ d ⟨z, hzt, hz⟩ => ⟨z, ?_, ?_⟩
    · rw [mem_liftCoordinate] at hz
      simpa only [Mem, roundedIso_inv_arrow, Category.assoc] using hz
    · simpa only [Category.assoc] using hzt

/-- **Theorem 4.53**, observations: every observation of `1 + B` pulls back along `ψ` to an
observation of the lift. Its trace `S` is `Σ`-valued, so `{z | S(z)}` is an overt subfamily
of the overt basis `1 + B`, and the pulled-back open is the union of the observations
`δ_z ∘ ψ` over it. -/
theorem ofLift_preserves (hD : IsDominance ρ σ) (hover : Overt ρ σ (Two.obj ρ).carrier)
    (hR : R.IsSearchable σ) {T : C} (V : T ⟶ (Upper.obj R.onePlus.rounded).carrier)
    (hV : (R.onePlus.obs σ).Factors V) :
    (Partial.observed (R.observed hD)).obs.Factors (V ≫ Upper.comap R.roundedIso.inv) := by
  obtain ⟨hVs, hVt⟩ := (R.onePlus.factors_obs_iff V).mp hV
  have hVe : (V ≫ R.onePlus.traceMap.arrow) ≫ R.onePlus.extensionMap.arrow = V := by
    simpa only [Category.assoc] using
      R.onePlus.traceMap_extensionMap ((Upper.factors_scottLocus _).mpr hVs)
  have hF : Admissible ρ σ (R.onePlus.familyOf (V ≫ R.onePlus.traceMap.arrow)) :=
    (Positive.admissible_changeParam_iff _).mpr hVt
  have hFo := OvertFamily.of_admissible hD (onePlus_overt hover hR.overt) hF
  have e : V ≫ Upper.comap R.roundedIso.inv = Upper.union (Partial.obj (omegaLift ρ) R.rounded)
      (Family.image R.liftCoordinate (R.onePlus.familyOf (V ≫ R.onePlus.traceMap.arrow))) := by
    conv_lhs => rw [← hVe]
    exact comap_ofLift_extension _
  have hg := liftCoordinate_mem hD hR
  have hu := ObservationAlgebra.union_arrow (Partial.observed (R.observed hD)).isObservation
    (Family.image (Subobject.factorThru _ _ hg)
      (R.onePlus.familyOf (V ≫ R.onePlus.traceMap.arrow))) (hFo.image _)
  rw [← Family.image_comp, Subobject.factorThru_arrow] at hu
  have h := Subobject.factors_comp_arrow (P := (Partial.observed (R.observed hD)).obs)
    (ObservationAlgebra.union (Partial.observed (R.observed hD)).isObservation
      (Family.image (Subobject.factorThru _ _ hg)
        (R.onePlus.familyOf (V ≫ R.onePlus.traceMap.arrow))) (hFo.image _))
  rw [hu] at h
  rw [e]
  exact h

/-! ### The observed isomorphism -/

variable (R) in
/-- **Theorem 4.53**, last assertion: for a searchable presentation `(B, r)`, the observed
lift `((D_r)⊥, ⟨O_r⁺⟩)` is the rounded completion of `1 + B` with its observations. On
carriers the isomorphism is `J ↦ (∃b J(b̄), {b | J(b̄)})`, with inverse
`(p, x) ↦ {∗} ∪ {b̄ | ∃a : p. x(a)(b)}`. -/
def observedIso (hD : IsDominance ρ σ) (hbot : σ.Factors (Truth.bot ρ))
    (hover : Overt ρ σ (Two.obj ρ).carrier) (hR : R.IsSearchable σ) :
    R.onePlus.observed hD ≅ Partial.observed (R.observed hD) where
  hom := ObservedDcpo.homOfGenerators (R.onePlus.observed hD) R.completionIso.hom
    fun _ V hV => by
      obtain ⟨U, hU, rfl⟩ := (Partial.factors_positiveObs V).mp hV
      exact positive_comap_toLift_mem hbot U hU
  inv := ⟨R.completionIso.inv, fun _ V hV => ofLift_preserves hD hover hR V hV⟩
  hom_inv_id := ObservedDcpo.Hom.ext R.completionIso.hom_inv_id
  inv_hom_id := ObservedDcpo.Hom.ext R.completionIso.inv_hom_id

@[simp] theorem observedIso_hom_arrow (hD : IsDominance ρ σ) (hbot : σ.Factors (Truth.bot ρ))
    (hover : Overt ρ σ (Two.obj ρ).carrier) (hR : R.IsSearchable σ) :
    (R.observedIso hD hbot hover hR).hom.map.f.arrow = R.toLift := rfl

@[simp] theorem observedIso_inv_arrow (hD : IsDominance ρ σ) (hbot : σ.Factors (Truth.bot ρ))
    (hover : Overt ρ σ (Two.obj ρ).carrier) (hR : R.IsSearchable σ) :
    (R.observedIso hD hbot hover hR).inv.map.f.arrow = R.ofLift := rfl

end Observations

end ApproximationPresentation

end EffectiveDomainTheory
