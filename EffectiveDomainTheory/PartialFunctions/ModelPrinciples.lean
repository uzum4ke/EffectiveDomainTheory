import EffectiveDomainTheory.Foundations.NumeralSearch
import EffectiveDomainTheory.DomainTheory.ChainSuprema
import EffectiveDomainTheory.Semidecidability.Rosolini

/-!
# The model principles of the synthetic model theorem (§35.2)

The manuscript uses Bauer's development through one cited theorem, and isolates the principles on
which that development rests: *Countable Choice*, *Markov's principle* and the *Enumeration axiom*.
They are validated in the effective topos and its oracle versions; they are **not** hypotheses of
the general theory. Here they are stated internally, in every parameter context, for a topos with a
numerals object `N` and a class `Σ ⊆ Ω`.

* `CountableChoice`: a family of inhabited subobjects indexed by `N` has, locally, a choice
  function.
* `MarkovPrinciple`: for decidable `P ⊆ N × Γ`, `¬¬∃n. P(n)` implies `∃n. P(n)`.
* `EnumerationAxiom`: there is a regular epimorphism `N ↠ Σᴺ`.
* `IsRosolini`: the elements of `Σ` are the truth values `∃n. D(n)` with `D` decidable, so `Σᴺ` is
  the object of countable subsets of `N`.

`ModelPrinciples` collects them. Consequences that are used in §§35–36:

* `ModelPrinciples.bot_mem`, `ModelPrinciples.overt_two`: `⊥ ∈ Σ`, and the chain `2` is overt.
* `ModelPrinciples.stable`: the members of `Σ` are `¬¬`-stable.
* `ModelPrinciples.exists_decidable_family`: a `Σ`-family indexed by `N` is locally
  `∃k. D(k, n)` for one decidable family `D`.
* `ModelPrinciples.exists_universal`: there is a `Σ`-family `U` on `N × N` such that every
  `Σ`-subset of `N` in a context is locally `{n | U(n, e)}` for some index `e`.
* `ModelPrinciples.degenerate_of_complements`: **not every member of `Σ` has a complement in
  `Σ`**, by the diagonal `{n | n ∈ Wₙ}`.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality IndexedLogic InternalLogic

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}
variable {S T X Y Z Γ Δ : C}

/-! ## The principles -/

omit [MonoidalClosed C] in
/-- **Countable Choice.** If `∀n. ∃y. R(y, n, γ)`, then locally in `γ` there is a function
`f : N → Y` with `∀n. R(f(n), n, γ)`. -/
def CountableChoice (𝒩 : NumeralObject C) : Prop :=
  ∀ ⦃Y Γ : C⦄ (R : Subobject (Y ⊗ (𝒩.N ⊗ Γ))),
    (∀ ⦃T : C⦄ (n : T ⟶ 𝒩.N) (γ : T ⟶ Γ),
      Locally T (fun S e => ∃ y : S ⟶ Y, R.Factors (lift y (e ≫ lift n γ)))) →
    Locally Γ (fun S e => ∃ f : 𝒩.N ⊗ S ⟶ Y, R.Factors (lift f (𝒩.N ◁ e)))

variable (ρ) in
/-- **Markov's principle.** For a decidable `P ⊆ N × Γ`, `¬¬∃n. P(n, γ)` implies `∃n. P(n, γ)`. -/
def MarkovPrinciple (𝒩 : NumeralObject C) : Prop :=
  ∀ ⦃Γ : C⦄ (P : Subobject (𝒩.N ⊗ Γ)), Truth.IsDecidable ρ P →
    Truth.neg ρ (Truth.neg ρ (existsOn 𝒩.N P)) ≤ existsOn 𝒩.N P

variable (σ) in
/-- **The Enumeration axiom**: the `Σ`-subsets of `N` are enumerated by `N`. -/
def EnumerationAxiom (𝒩 : NumeralObject C) : Prop :=
  ∃ w : 𝒩.N ⟶ (ihom 𝒩.N).obj (σ : C), IsRegularEpi w

variable (ρ σ) in
/-- **The members of `Σ` are the countable disjunctions of decidable truth values**: in every
context, `P` is `Σ`-classified exactly when locally `P = ∃n. D(n)` with `D` decidable. -/
def IsRosolini (𝒩 : NumeralObject C) : Prop :=
  ∀ ⦃Γ : C⦄ (P : Subobject Γ), Admissible ρ σ P ↔
    Locally Γ (fun S e => ∃ D : Subobject (𝒩.N ⊗ S), Truth.IsDecidable ρ D ∧
      pull e P = existsOn 𝒩.N D)

variable (ρ σ) in
/-- The model principles of §35.2, for the dominance `Σ` of a topos with numerals `N`. -/
structure ModelPrinciples (𝒩 : NumeralObject C) : Prop where
  /-- `Σ` is a dominance. -/
  dominance : IsDominance ρ σ
  /-- `N` is overt. -/
  overt : Overt ρ σ 𝒩.N
  /-- `Σ` consists of the countable disjunctions of decidable truth values. -/
  rosolini : IsRosolini ρ σ 𝒩
  /-- Countable Choice. -/
  choice : CountableChoice 𝒩
  /-- Markov's principle. -/
  markov : MarkovPrinciple ρ 𝒩
  /-- The Enumeration axiom. -/
  enumeration : EnumerationAxiom σ 𝒩

/-! ## Elementary consequences -/

theorem existsOn_falsum (X Γ : C) : existsOn X (Truth.falsum ρ (X ⊗ Γ)) = Truth.falsum ρ Γ :=
  eq_of_holds fun T x => by
    rw [holds_existsOn, Truth.holds_falsum]
    constructor
    · rintro ⟨S, e, he, a, ha⟩
      exact Truth.Degenerate.of_cover e ((Truth.holds_falsum ρ _).mp ha)
    · intro h
      obtain ⟨a⟩ := FiniteSums.exists_hom_of_degenerate h X
      exact Locally.here ⟨a, (Truth.holds_falsum ρ _).mpr h⟩

omit [MonoidalClosed C] in
/-- Quantification over a constant family is trivial. -/
theorem NumeralObject.existsOn_pull_snd (𝒩 : NumeralObject C) (P : Subobject Γ) :
    existsOn 𝒩.N (pull (snd 𝒩.N Γ) P) = P :=
  eq_of_holds fun T x => by
    rw [holds_existsOn]
    simp only [holds_pull, lift_snd]
    exact ⟨fun ⟨S, e, he, _, h⟩ => holds_of_cover e h,
      fun h => Locally.here ⟨𝒩.zeroAt T, by rwa [Category.id_comp]⟩⟩

namespace ModelPrinciples

variable {𝒩 : NumeralObject C} (hM : ModelPrinciples ρ σ 𝒩)
include hM

theorem admissible_of_decidable {P : Subobject Γ} (h : Truth.IsDecidable ρ P) :
    Admissible ρ σ P :=
  (hM.rosolini P).mpr (Locally.here ⟨pull (snd _ _) P, h.pull _, by
    rw [𝒩.existsOn_pull_snd]
    exact Subobject.pullback_id P⟩)

/-- `⊥ ∈ Σ`. -/
theorem bot_mem : σ.Factors (Truth.bot ρ) := by
  rw [← SemidecidableUpper.admissible_homEquiv_iff (ρ := ρ)]
  have h : ρ.homEquiv (Truth.bot ρ) = Truth.falsum ρ (𝟙_ C) := eq_of_holds fun T x => by
    rw [← Truth.holds_comp, Truth.holds_bot, Truth.holds_falsum]
  rw [h]
  exact hM.admissible_of_decidable Truth.isDecidable_falsum

/-- **The members of `Σ` are `¬¬`-stable.** -/
theorem stable {P : Subobject Γ} (hP : Admissible ρ σ P) :
    Truth.neg ρ (Truth.neg ρ P) ≤ P := by
  obtain ⟨S, q, hq, D, hD, h⟩ := (hM.rosolini P).mp hP
  have k := hM.markov D hD
  rw [← h, ← Truth.pull_neg, ← Truth.pull_neg] at k
  refine le_iff_holds.mpr fun T x hx => ?_
  refine holds_of_cover (pullback.snd q x) ?_
  rw [← pullback.condition, ← holds_pull]
  refine le_iff_holds.mp k _ ?_
  rw [holds_pull, pullback.condition]
  exact holds_precomp hx _

theorem of_not_not {P : Subobject Γ} (hP : Admissible ρ σ P) {x : T ⟶ Γ}
    (h : (Truth.neg ρ (Truth.neg ρ P)).Factors x) : P.Factors x :=
  le_iff_holds.mp (hM.stable hP) x h

end ModelPrinciples

/-! ## Boolean sequences -/

/-- The decidable subobject of `N × Γ` named by `N × Γ → 2`. -/
abbrev Two.support (b : X ⟶ (Two.obj ρ).carrier) : Subobject X :=
  ρ.homEquiv (b ≫ (Truth.decidable ρ).arrow)

theorem Two.isDecidable_support (b : X ⟶ (Two.obj ρ).carrier) :
    Truth.IsDecidable ρ (Two.support b) :=
  (Truth.decidable_iff_isDecidable _).mp (Subobject.factors_comp_arrow b)

theorem Two.pull_support (e : Y ⟶ X) (b : X ⟶ (Two.obj ρ).carrier) :
    pull e (Two.support b) = Two.support (e ≫ b) := by
  rw [Two.support, Two.support, Category.assoc]
  exact (classified_comp ρ e _).symm

/-- The characteristic map of a decidable predicate. -/
def Two.ofDecidable {P : Subobject X} (h : Truth.IsDecidable ρ P) : X ⟶ (Two.obj ρ).carrier :=
  (Truth.decidable ρ).factorThru (Truth.name ρ P)
    ((Truth.decidable_iff_isDecidable _).mpr (by rwa [Truth.homEquiv_name]))

@[simp] theorem Two.support_ofDecidable {P : Subobject X} (h : Truth.IsDecidable ρ P) :
    Two.support (Two.ofDecidable h) = P := by
  rw [Two.support, Two.ofDecidable, Subobject.factorThru_arrow, Truth.homEquiv_name]

theorem Two.support_injective {b c : X ⟶ (Two.obj ρ).carrier}
    (h : Two.support b = Two.support c) : b = c :=
  (cancel_mono (Truth.decidable ρ).arrow).mp (ρ.homEquiv.injective h)

theorem Two.holds_support (b : X ⟶ (Two.obj ρ).carrier) (x : T ⟶ X) :
    (Two.support b).Factors x ↔ x ≫ b = toUnit T ≫ Two.one ρ := by
  rw [Two.support, ← Truth.holds_comp, ← Category.assoc]
  refine ⟨Two.eq_one_of_holds, fun h => ?_⟩
  rw [h, Category.assoc]
  exact Two.holds_one _

theorem Two.not_holds_support (b : X ⟶ (Two.obj ρ).carrier) (x : T ⟶ X) :
    (Truth.neg ρ (Two.support b)).Factors x ↔ x ≫ b = toUnit T ≫ Two.zero ρ := by
  rw [Truth.holds_neg]
  constructor
  · intro h
    refine Two.eq_zero_of_not fun S e he => h e ?_
    rw [Two.support, ← Truth.holds_comp]
    simpa only [Category.assoc] using he
  · intro h S e he
    rw [Two.support, ← Truth.holds_comp, Category.assoc, ← Category.assoc x, h, ← Category.assoc,
      ← Category.assoc, Category.assoc, Two.holds_zero] at he
    exact he

namespace NumeralObject

variable (𝒩 : NumeralObject C)

variable (ρ) in
/-- `n ↦ (n = 0)`. -/
def isZero : 𝒩.N ⟶ (Two.obj ρ).carrier :=
  𝒩.iter (Γ := 𝟙_ C) (Two.one ρ) (toUnit _ ≫ Two.zero ρ) |> (lift (𝟙 _) (toUnit _) ≫ ·)

theorem isZero_zero (T : C) : 𝒩.zeroAt T ≫ 𝒩.isZero ρ = toUnit T ≫ Two.one ρ := by
  simp only [isZero]
  rw [← Category.assoc, comp_lift, Category.comp_id, comp_toUnit, iter_zero]

theorem isZero_succ (n : T ⟶ 𝒩.N) : (n ≫ 𝒩.succ) ≫ 𝒩.isZero ρ = toUnit T ≫ Two.zero ρ := by
  simp only [isZero]
  rw [← Category.assoc, comp_lift, Category.comp_id, comp_toUnit, iter_succ, ← Category.assoc,
    ← Category.assoc, comp_toUnit]

/-- The numerals cover `2`. -/
instance isRegularEpi_isZero : IsRegularEpi (𝒩.isZero ρ) := by
  have h : (Subobject.«exists» (𝒩.isZero ρ)).obj ⊤ = ⊤ := by
    refine top_le_iff.mp (Subobject.le_of_factors ?_)
    have k : ∀ ⦃T : C⦄ (b : T ⟶ (Two.obj ρ).carrier),
        ((Subobject.«exists» (𝒩.isZero ρ)).obj ⊤).Factors b := by
      intro T b
      have k := Two.cases b (pull b ((Subobject.«exists» (𝒩.isZero ρ)).obj ⊤))
        (fun S e he => by
          rw [holds_pull, he, holds_exists]
          exact Locally.here ⟨𝒩.zeroAt S, by rw [isZero_zero, Category.id_comp], holds_top _⟩)
        (fun S e he => by
          rw [holds_pull, he, holds_exists]
          exact Locally.here ⟨𝒩.zeroAt S ≫ 𝒩.succ,
            by rw [isZero_succ, Category.id_comp], holds_top _⟩)
      rwa [holds_pull, Category.id_comp] at k
    exact k _
  rw [Subobject.top_eq_id 𝒩.N, Subobject.exists_mk_eq_imageSubobject, Category.id_comp] at h
  have hi : IsIso (imageSubobject (𝒩.isZero ρ)).arrow := (Subobject.isIso_arrow_iff_eq_top _).mpr h
  rw [← imageSubobject_arrow_comp (𝒩.isZero ρ)]
  have : IsRegularEpi (factorThruImageSubobject (𝒩.isZero ρ)) := by
    unfold factorThruImageSubobject
    infer_instance
  infer_instance

end NumeralObject

namespace ModelPrinciples

variable {𝒩 : NumeralObject C} (hM : ModelPrinciples ρ σ 𝒩)
include hM

/-- The two-element chain is overt. -/
theorem overt_two : Overt ρ σ (Two.obj ρ).carrier := Overt.of_cover (𝒩.isZero ρ) hM.overt

end ModelPrinciples

/-! ## Equivalence of predicates in a context -/

namespace Truth

variable (ρ) in
/-- `P ⇔ Q`. -/
def equiv (P Q : Subobject Γ) : Subobject Γ := implies ρ P Q ⊓ implies ρ Q P

theorem holds_equiv (P Q : Subobject Γ) (x : T ⟶ Γ) :
    (equiv ρ P Q).Factors x ↔ ∀ ⦃S : C⦄ (e : S ⟶ T), P.Factors (e ≫ x) ↔ Q.Factors (e ≫ x) := by
  rw [equiv, holds_inf, holds_implies, holds_implies]
  exact ⟨fun h S e => ⟨h.1 e, h.2 e⟩, fun h => ⟨fun S e => (h e).mp, fun S e => (h e).mpr⟩⟩

end Truth

namespace ModelPrinciples

open FunctionValue

variable {𝒩 : NumeralObject C} (hM : ModelPrinciples ρ σ 𝒩)
include hM

/-- **A `Σ`-family indexed by numerals** is locally `P(n) ⇔ ∃k. D(k, n)` for one decidable
family `D`. This uses Countable Choice. -/
theorem exists_decidable_family {P : Subobject (𝒩.N ⊗ Γ)} (hP : Admissible ρ σ P) :
    Locally Γ (fun S q => ∃ D : Subobject (𝒩.N ⊗ (𝒩.N ⊗ S)), Truth.IsDecidable ρ D ∧
      pull (𝒩.N ◁ q) P = existsOn 𝒩.N D) := by
  let Y : C := (ihom 𝒩.N).obj (Two.obj ρ).carrier
  let E : Subobject (Y ⊗ (𝒩.N ⊗ Γ)) := existsOn 𝒩.N
    (pull (lift (fst _ _) (snd _ _ ≫ fst _ _)) (Two.support ((ihom.ev 𝒩.N).app _)))
  have hE : ∀ {T : C} (y : T ⟶ Y) (z : T ⟶ 𝒩.N ⊗ Γ), E.Factors (lift y z) ↔
      Locally T (fun S e => ∃ k : S ⟶ 𝒩.N, app (e ≫ y) k = toUnit S ≫ Two.one ρ) := by
    intro T y z
    simp only [E, holds_existsOn, holds_pull, comp_lift, lift_fst, lift_snd_assoc,
      Two.holds_support, app]
  have hR : ∀ {T : C} (y : T ⟶ Y) (z : T ⟶ 𝒩.N ⊗ Γ),
      (Truth.equiv ρ (pull (snd _ _) P) E).Factors (lift y z) ↔ ∀ ⦃S : C⦄ (e : S ⟶ T),
        P.Factors (e ≫ z) ↔ Locally S (fun V d => ∃ k : V ⟶ 𝒩.N,
          app (d ≫ e ≫ y) k = toUnit V ≫ Two.one ρ) := by
    intro T y z
    simp only [Truth.holds_equiv, holds_pull, comp_lift, lift_snd, hE]
  refine (hM.choice (Truth.equiv ρ (pull (snd _ _) P) E) fun T n γ => ?_).map
    fun S q ⟨f, hf⟩ => ⟨Two.support (app (snd _ _ ≫ f) (fst _ _)), Two.isDecidable_support _, ?_⟩
  · obtain ⟨S, q, hq, D, hD, h⟩ := (hM.rosolini _).mp (admissible_pullback ρ σ (lift n γ) hP)
    refine ⟨S, q, hq, lam (Two.ofDecidable hD), (hR _ _).mpr fun V e => ?_⟩
    rw [← Category.assoc, ← holds_pull (lift n γ), ← holds_pull q, h, holds_existsOn]
    refine ⟨fun k => k.map fun W d ⟨a, ha⟩ => ⟨a, ?_⟩, fun k => k.map fun W d ⟨a, ha⟩ => ⟨a, ?_⟩⟩
    · rw [← Category.assoc, app_lam, ← Two.holds_support, Two.support_ofDecidable]
      exact ha
    · rw [← Category.assoc, app_lam, ← Two.holds_support, Two.support_ofDecidable] at ha
      exact ha
  · refine eq_of_holds fun T x => ?_
    rw [holds_pull, (hR f (𝒩.N ◁ q)).mp hf x, holds_existsOn]
    refine ⟨fun k => k.map fun W d ⟨a, ha⟩ => ⟨a, ?_⟩, fun k => k.map fun W d ⟨a, ha⟩ => ⟨a, ?_⟩⟩
    · rw [Two.holds_support, comp_app, lift_fst, lift_snd_assoc, Category.assoc]
      exact ha
    · rw [Two.holds_support, comp_app, lift_fst, lift_snd_assoc, Category.assoc] at ha
      exact ha

/-- **Indices.** There is a `Σ`-classified `U ⊆ N × N` such that every `Σ`-subset of `N` in a
context is locally `{n | U(n, e)}`. -/
theorem exists_universal : ∃ U : Subobject (𝒩.N ⊗ 𝒩.N), Admissible ρ σ U ∧
    ∀ ⦃Γ : C⦄ (P : Subobject (𝒩.N ⊗ Γ)), Admissible ρ σ P →
      Locally Γ (fun S q => ∃ e : S ⟶ 𝒩.N, pull (𝒩.N ◁ q) P = pull (𝒩.N ◁ e) U) := by
  obtain ⟨w, hw⟩ := hM.enumeration
  refine ⟨ρ.homEquiv (MonoidalClosed.uncurry w ≫ σ.arrow), ⟨_, rfl⟩, fun Γ P hP => ?_⟩
  obtain ⟨f, hf⟩ := hP
  have r := localRepresentative w (MonoidalClosed.curry f)
  refine ⟨r.context, r.cover, r.isRegularEpi, r.representative, ?_⟩
  have h := congrArg MonoidalClosed.uncurry r.comm
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left,
    MonoidalClosed.uncurry_curry] at h
  rw [← hf, IndexedLogic.pull, IndexedLogic.pull, ← classified_comp, ← classified_comp,
    ← Category.assoc, ← Category.assoc, h]

/-- Indices for the `Σ`-subsets of an object enumerated by `N` with decidable equality. -/
theorem exists_universal_of_cover (ν : 𝒩.N ⟶ X) [IsRegularEpi ν]
    (hX : Truth.IsDecidable ρ (graph (𝟙 X))) :
    ∃ U : Subobject (X ⊗ 𝒩.N), Admissible ρ σ U ∧
      ∀ ⦃Γ : C⦄ (P : Subobject (X ⊗ Γ)), Admissible ρ σ P →
        Locally Γ (fun S q => ∃ e : S ⟶ 𝒩.N, pull (X ◁ q) P = pull (X ◁ e) U) := by
  obtain ⟨U, hU, h⟩ := hM.exists_universal
  let B : Subobject (𝒩.N ⊗ (X ⊗ 𝒩.N)) :=
    pull (lift (fst _ _ ≫ ν) (snd _ _ ≫ fst _ _)) (graph (𝟙 X)) ⊓
      pull (lift (fst _ _) (snd _ _ ≫ snd _ _)) U
  have hB : Admissible ρ σ B := admissible_inf hM.dominance
    (admissible_pullback ρ σ _ (hM.admissible_of_decidable hX)) (admissible_pullback ρ σ _ hU)
  have key : ∀ {T : C} (x : T ⟶ X) (e : T ⟶ 𝒩.N), (existsOn 𝒩.N B).Factors (lift x e) ↔
      Locally T (fun S q => ∃ m : S ⟶ 𝒩.N, m ≫ ν = q ≫ x ∧ U.Factors (lift m (q ≫ e))) := by
    intro T x e
    simp only [B, holds_existsOn, holds_inf, holds_pull, comp_lift, lift_fst, lift_fst_assoc,
      lift_snd_assoc, lift_snd, factors_graph_id]
  refine ⟨existsOn 𝒩.N B, hM.overt.admissible_existsOn hB, fun Γ P hP => ?_⟩
  refine (h (pull (ν ▷ Γ) P) (admissible_pullback ρ σ _ hP)).map fun S q ⟨e, he⟩ => ⟨e, ?_⟩
  have he' : ∀ {T : C} (m : T ⟶ 𝒩.N) (s : T ⟶ S),
      P.Factors (lift (m ≫ ν) (s ≫ q)) ↔ U.Factors (lift m (s ≫ e)) := by
    intro T m s
    have k : (pull (𝒩.N ◁ q) (pull (ν ▷ Γ) P)).Factors (lift m s) ↔
        (pull (𝒩.N ◁ e) U).Factors (lift m s) := by rw [he]
    simpa only [holds_pull, Category.assoc, lift_whiskerLeft_assoc, lift_whiskerLeft,
      lift_whiskerRight] using k
  refine Matrix.eq_of_pairs fun T x s => ?_
  rw [holds_pull, holds_pull, lift_whiskerLeft, lift_whiskerLeft, key]
  constructor
  · intro hx
    let r := localRepresentative ν x
    refine ⟨r.context, r.cover, r.isRegularEpi, r.representative, r.comm, ?_⟩
    rw [← Category.assoc, ← he', r.comm, Category.assoc, ← comp_lift]
    exact holds_precomp hx _
  · rintro ⟨V, d, hd, m, hm, hmU⟩
    refine holds_of_cover d ?_
    rw [← Category.assoc, ← he', hm, Category.assoc, ← comp_lift] at hmU
    exact hmU

/-- **The members of `Σ` do not all have complements in `Σ`.** If in the context `Γ` the negation
of every `Σ`-truth value is a `Σ`-truth value, then `Γ` is degenerate: an index `e` of the
complement of the diagonal would satisfy `U(e, e) ⇔ ¬U(e, e)`. -/
theorem degenerate_of_complements
    (h : ∀ ⦃Δ : C⦄ (_ : Δ ⟶ Γ) (P : Subobject Δ), Admissible ρ σ P →
      Admissible ρ σ (Truth.neg ρ P)) : Truth.Degenerate ρ Γ := by
  obtain ⟨U, hU, hi⟩ := hM.exists_universal
  let P : Subobject (𝒩.N ⊗ Γ) := pull (lift (fst _ _) (fst _ _)) U
  obtain ⟨S, q, hq, e, he⟩ := hi (Truth.neg ρ P)
    (h (snd _ _) P (admissible_pullback ρ σ _ hU))
  refine Truth.Degenerate.of_cover q ?_
  have k : ∀ {T : C} (t : T ⟶ S), (Truth.neg ρ P).Factors (lift (t ≫ e) (t ≫ q)) ↔
      P.Factors (lift (t ≫ e) (t ≫ q)) := by
    intro T t
    have k : (pull (𝒩.N ◁ q) (Truth.neg ρ P)).Factors (lift (t ≫ e) t) ↔
        (pull (𝒩.N ◁ e) U).Factors (lift (t ≫ e) t) := by rw [he]
    rw [holds_pull, holds_pull, lift_whiskerLeft, lift_whiskerLeft] at k
    rw [k, holds_pull, comp_lift, lift_fst]
  have hn : (Truth.neg ρ P).Factors (lift e q) := (Truth.holds_neg ..).mpr fun T t ht => by
    rw [comp_lift] at ht
    exact Truth.degenerate_of_neg ((k t).mpr ht) ht
  have k' := (k (𝟙 S)).mp (by simpa only [Category.id_comp] using hn)
  rw [Category.id_comp, Category.id_comp] at k'
  exact Truth.degenerate_of_neg hn k'

end ModelPrinciples

end EffectiveDomainTheory
