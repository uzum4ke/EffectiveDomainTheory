import EffectiveDomainTheory.Programs.PartialCoveredSpans
import EffectiveDomainTheory.PartialFunctions.Recursion.ExecutionTrace

/-!
# Finite execution by covered spans (Proposition 38.6)

Let `f : X ⇀ Y + X` be a transition, presented on arbitrary name covers `q_X : C_X ↠ X` and
`q_Y : C_Y ↠ Y`. Represent `f` by any partial covered span `C_X ←p− R −h→ C_Y + C_X`
(`PartialSpan.Represents`) for the sum presentation `C_Y + C_X ↠ Y + X` (`sumPres`).

* **Witness lists.** The two injections split `R` into the returning part
  `R_Y(c, d) ⇔ ∃a ∈ R. p a = c ∧ h a = inl d` and the continuing part
  `R_X(c, c') ⇔ ∃a ∈ R. p a = c ∧ h a = inr c'` (`exitNames`, `stepNames`). One recursion in the
  power object `P(C_X × C_Y)` (`RelationIteration.rel`) gives `W ⊆ N × (C_X × C_Y)` with
  `W₀ = R_Y` and `W_{n+1} = R_X ×_{C_X} W_n` (`witnesses`, `RelationIteration.rel_zero`,
  `RelationIteration.rel_succ`). So `Σ_n W_n` is one internal family, not a choice of witnesses at
  each length. `W` is the image in `N × (C_X × C_Y)` of the object of composable lists of the
  manuscript, which has the same source images and interpreted outputs.
* **Exact finite domains.** A witness list interprets a finite return of the same length
  (`witnesses_sound`), and over every finite return a witness list exists locally along `q_X`,
  with the actual continuation name at each step (`witnesses_complete`). Hence
  `im(W_n → C_X) = q_X⁻¹ R_n(f)`, uniformly in `n` (`image_witnesses`).
* **The whole returning computation.** The span `C_X ← W → C_Y` represents `f‡`
  (`represents_iterate`): its image is the pulled-back domain of `f‡` and its output descends to
  the value of `f‡`. `PartialSpan.iterate` is this span for a representative; it denotes `f‡`
  (`PartialSpan.denote_iterate`). Two representatives of the same transition therefore give the
  same class, so iteration is defined on classes (`PCovPres.iterateHom`) and preserved by the
  interpretation (`PCovPres.hom_denote_iterateHom`).
* **Feedback.** `Tr^U(f)` is the iteration of the tagged transition `X + U → L(Y + (X + U))`
  from the external-input summand (`tagged`, `traceMap_eq_iterate`). Restricting the witness span
  of the tagged transition to that summand represents `Tr^U(f)` (`represents_trace`); on
  representatives and classes, `PartialSpan.trace`, `PCovPres.traceHom` and
  `PCovPres.hom_denote_traceHom`.
* **Parameters.** Pulling a representing span back along names `g : C ⟶ C'` over `g'`
  represents `g' ; F` (`represents_restrict`); this is also the parameter substitution of
  Theorem 38.5. When the transition span of one transition is the pullback of another's along
  the names of a parameter substitution (`IsSpanPullback`), its witness lists are the pullback of
  the other's (`IsSpanPullback.witnesses_iff`, `IsSpanPullback.witnesses_eq`).
  `represents_mapOut` changes output names.

The tracked refinements on assembly names are in `CoveredWitnesses`.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality hiding bind_value unit_bind bind_assoc bind_unit pairWith
  pairWith_value
open IndexedLogic InternalLogic FiniteSums FiniteReturns
open PartialMapClassifier (bind bind_value unit_bind bind_unit)
open PartialSpan (Represents)

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}
variable {S T U X Y : C}

/-! ## Recursion on relations -/

namespace RelationIteration

open FinitePower

variable (ρ) (𝒩 : NumeralObject C) (B : Subobject (X ⊗ Y)) (K : Subobject (X ⊗ X))

/-- The base `W₀ = B`, as a family over the point. -/
def base : Subobject ((X ⊗ Y) ⊗ 𝟙_ C) := pull (fst _ _) B

/-- The step `A ↦ {(x, y) | ∃x'. K(x, x') ∧ (x', y) ∈ A}`. -/
def step : Subobject ((X ⊗ Y) ⊗ Power (Ω := Ω) (X ⊗ Y)) :=
  existsOn X (pull (lift (snd _ _ ≫ fst _ _ ≫ fst _ _) (fst _ _)) K ⊓
    pull (lift (lift (fst _ _) (snd _ _ ≫ fst _ _ ≫ snd _ _)) (snd _ _ ≫ snd _ _))
      (Family.universal ρ (X ⊗ Y)))

/-- The stages `n ↦ W_n` in `P(X × Y)`. -/
def stages : 𝒩.N ⊗ 𝟙_ C ⟶ Power (Ω := Ω) (X ⊗ Y) :=
  𝒩.iter (classify ρ (base B)) (classify ρ (step ρ K))

/-- The relation `W ⊆ N × (X × Y)` with `W₀ = B` and `W_{n+1} = K ∘ W_n`, by recursion in the
power object `P(X × Y)`. -/
def rel : Subobject (𝒩.N ⊗ (X ⊗ Y)) :=
  pull (lift (snd _ _) (lift (fst _ _) (toUnit _) ≫ stages ρ 𝒩 B K))
    (Family.universal ρ (X ⊗ Y))

variable {ρ 𝒩 B K}

theorem rel_iff_mem (n : T ⟶ 𝒩.N) (x : T ⟶ X) (y : T ⟶ Y) :
    (rel ρ 𝒩 B K).Factors (lift n (lift x y)) ↔
      Mem ρ (lift x y) (lift n (toUnit T) ≫ stages ρ 𝒩 B K) := by
  refine (holds_pull ..).trans ?_
  rw [comp_lift, lift_snd, ← Category.assoc, comp_lift, lift_fst, comp_toUnit]

/-- `W₀ = B`. -/
theorem rel_zero (x : T ⟶ X) (y : T ⟶ Y) :
    (rel ρ 𝒩 B K).Factors (lift (𝒩.zeroAt T) (lift x y)) ↔ B.Factors (lift x y) := by
  rw [rel_iff_mem, stages, 𝒩.iter_zero, mem_classify]
  refine (holds_pull ..).trans ?_
  rw [lift_fst]

/-- `W_{n+1}(x, y) ⇔ ∃x'. K(x, x') ∧ W_n(x', y)`, the witness `x'` existing locally. -/
theorem rel_succ (n : T ⟶ 𝒩.N) (x : T ⟶ X) (y : T ⟶ Y) :
    (rel ρ 𝒩 B K).Factors (lift (n ≫ 𝒩.succ) (lift x y)) ↔ Locally T (fun S e =>
      ∃ x' : S ⟶ X, K.Factors (lift (e ≫ x) x') ∧
        (rel ρ 𝒩 B K).Factors (lift (e ≫ n) (lift x' (e ≫ y)))) := by
  rw [rel_iff_mem, stages, 𝒩.iter_succ, ← Category.assoc, mem_classify]
  refine (holds_existsOn ..).trans ?_
  have e₁ : ∀ ⦃S : C⦄ (e : S ⟶ T) (x' : S ⟶ X),
      (pull (lift (snd _ _ ≫ fst _ _ ≫ fst _ _) (fst _ _)) K ⊓
        pull (lift (lift (fst _ _) (snd _ _ ≫ fst _ _ ≫ snd _ _)) (snd _ _ ≫ snd _ _))
          (Family.universal ρ (X ⊗ Y))).Factors
        (lift x' (e ≫ lift (lift x y) (lift n (toUnit T) ≫ stages ρ 𝒩 B K))) ↔
      K.Factors (lift (e ≫ x) x') ∧ (rel ρ 𝒩 B K).Factors (lift (e ≫ n) (lift x' (e ≫ y))) := by
    intro S e x'
    rw [holds_inf, holds_pull, holds_pull, rel_iff_mem]
    simp only [comp_lift, lift_fst, lift_snd, lift_snd_assoc, lift_fst_assoc, comp_lift_assoc,
      comp_toUnit]
  exact ⟨fun h => h.map fun S e ⟨x', hx'⟩ => ⟨x', (e₁ e x').mp hx'⟩,
    fun h => h.map fun S e ⟨x', hx'⟩ => ⟨x', (e₁ e x').mpr hx'⟩⟩

end RelationIteration

/-! ## The sum presentation -/

variable [HasFiniteCoproducts C]

variable (ρ) in
/-- The presentation of `X + Y` by the coproduct `C_X + C_Y ↠ X + Y` of the covers. -/
def sumPres (P Q : Pres C) : Pres C where
  base := P.base ⨿ Q.base
  names := P.names ⨿ Q.names
  cover := coprod.map P.cover Q.cover
  regular := isRegularEpi_of_epi ρ _

/-! ## Witness lists -/

section Witnesses

variable {L : ∀ A : C, PartialMapClassifier ρ σ A} {𝒩 : NumeralObject C}
variable {P Q : Pres C} {A : C} (p : A ⟶ P.names) (h : A ⟶ Q.names ⨿ P.names)

/-- `R_Y(c, d)`: an element of `R` with source name `c` returns the name `d`. -/
def exitNames : Subobject (P.names ⊗ Q.names) :=
  existsOn A (equalizerSubobject (fst _ _ ≫ p) (snd _ _ ≫ fst _ _) ⊓
    equalizerSubobject (fst _ _ ≫ h) (snd _ _ ≫ snd _ _ ≫ coprod.inl))

/-- `R_X(c, c')`: an element of `R` with source name `c` continues with the name `c'`. -/
def stepNames : Subobject (P.names ⊗ P.names) :=
  existsOn A (equalizerSubobject (fst _ _ ≫ p) (snd _ _ ≫ fst _ _) ⊓
    equalizerSubobject (fst _ _ ≫ h) (snd _ _ ≫ snd _ _ ≫ coprod.inr))

omit [MonoidalClosed C] in
theorem factors_exitNames (c : T ⟶ P.names) (d : T ⟶ Q.names) :
    (exitNames p h).Factors (lift c d) ↔
      Locally T (fun S e => ∃ a : S ⟶ A, a ≫ p = e ≫ c ∧ a ≫ h = (e ≫ d) ≫ coprod.inl) := by
  refine (holds_existsOn ..).trans ⟨fun k => k.map fun S e ⟨a, ha⟩ => ⟨a, ?_⟩,
    fun k => k.map fun S e ⟨a, ha⟩ => ⟨a, ?_⟩⟩ <;>
  simpa only [holds_inf, equalizerSubobject_factors_iff, lift_fst_assoc, lift_snd_assoc,
    comp_lift, lift_fst, lift_snd, Category.assoc] using ha

omit [MonoidalClosed C] in
theorem factors_stepNames (c c' : T ⟶ P.names) :
    (stepNames p h).Factors (lift c c') ↔
      Locally T (fun S e => ∃ a : S ⟶ A, a ≫ p = e ≫ c ∧ a ≫ h = (e ≫ c') ≫ coprod.inr) := by
  refine (holds_existsOn ..).trans ⟨fun k => k.map fun S e ⟨a, ha⟩ => ⟨a, ?_⟩,
    fun k => k.map fun S e ⟨a, ha⟩ => ⟨a, ?_⟩⟩ <;>
  simpa only [holds_inf, equalizerSubobject_factors_iff, lift_fst_assoc, lift_snd_assoc,
    comp_lift, lift_fst, lift_snd, Category.assoc] using ha

variable (ρ 𝒩) in
/-- **The witness relation** `W ⊆ N × (C_X × C_Y)`: `W₀ = R_Y` and `W_{n+1} = R_X ×_{C_X} W_n`,
by one recursion in the power object, so `Σ_n W_n` is one internal family. -/
def witnesses : Subobject (𝒩.N ⊗ (P.names ⊗ Q.names)) :=
  RelationIteration.rel ρ 𝒩 (exitNames p h) (stepNames p h)

variable {p h} {f : P.base ⟶ (L (Q.base ⨿ P.base)).obj}

omit [CartesianMonoidalCategory C] [MonoidalClosed C] in
/-- A defined step of `f` at an interpreted name has a local witness in `R`, with the actual
output after interpretation. -/
theorem step_names (hf : Represents (L := L) (Q := sumPres ρ Q P) p h f) {c : T ⟶ P.names}
    {w : T ⟶ Q.base ⨿ P.base} (hw : (c ≫ P.cover) ≫ f = w ≫ (L (Q.base ⨿ P.base)).defined) :
    Locally T (fun S e => ∃ a : S ⟶ A, a ≫ p = e ≫ c ∧
      a ≫ h ≫ coprod.map Q.cover P.cover = e ≫ w) := by
  have hv : p ≫ P.cover ≫ f = h ≫ coprod.map Q.cover P.cover ≫
      (L (Q.base ⨿ P.base)).defined := hf.value
  exact (hf.cover c w hw).map fun S e ⟨a, ha⟩ => ⟨a, ha,
    (cancel_mono (L (Q.base ⨿ P.base)).defined).mp (by
      calc (a ≫ h ≫ coprod.map Q.cover P.cover) ≫ (L (Q.base ⨿ P.base)).defined
          = a ≫ p ≫ P.cover ≫ f := by rw [hv]; simp only [Category.assoc]
        _ = (e ≫ w) ≫ (L (Q.base ⨿ P.base)).defined := by
          rw [reassoc_of% ha, ← Category.assoc c, hw, Category.assoc])⟩

omit [Regular C] [MonoidalClosed C] [HasFiniteCoproducts C] in
theorem eta_lift {X₁ X₂ : C} (γ : T ⟶ X₁ ⊗ X₂) : ∃ a b, γ = lift a b :=
  ⟨_, _, by rw [← comp_lift, lift_fst_snd, Category.comp_id]⟩

/-- **Soundness**: a witness list from `c` to `d` interprets a finite return of the same length
from `q_X c` to `q_Y d`. -/
theorem witnesses_sound (hf : Represents (L := L) (Q := sumPres ρ Q P) p h f) {n : T ⟶ 𝒩.N}
    {c : T ⟶ P.names} {d : T ⟶ Q.names}
    (hw : (witnesses ρ 𝒩 p h).Factors (lift n (lift c d))) :
    ReturnsIn L 𝒩 f n (c ≫ P.cover) (d ≫ Q.cover) := by
  have hv : p ≫ P.cover ≫ f = h ≫ coprod.map Q.cover P.cover ≫
      (L (Q.base ⨿ P.base)).defined := hf.value
  let R : Subobject (𝒩.N ⊗ (P.names ⊗ Q.names)) :=
    pull (lift (fst _ _) (snd _ _ ≫ (P.cover ⊗ₘ Q.cover))) (returns L 𝒩 f)
  have hR : ∀ {T : C} (n : T ⟶ 𝒩.N) (c : T ⟶ P.names) (d : T ⟶ Q.names),
      R.Factors (lift n (lift c d)) ↔ ReturnsIn L 𝒩 f n (c ≫ P.cover) (d ≫ Q.cover) := by
    intro T n c d
    simp only [R, holds_pull, comp_lift, lift_fst, lift_snd_assoc, lift_map]
  refine (hR n c d).mp (𝒩.induction_forall ρ _ R (fun T γ hγ => ?_)
    (fun T n ih γ hγ => ?_) n _ hw)
  · obtain ⟨c, d, rfl⟩ := eta_lift γ
    rw [witnesses, RelationIteration.rel_zero] at hγ
    rw [hR, returnsIn_zero]
    obtain ⟨S, e, he, a, ha, ha'⟩ := (factors_exitNames p h c d).mp hγ
    refine (cancel_epi e).mp ?_
    change e ≫ (c ≫ P.cover) ≫ f =
      e ≫ ((d ≫ Q.cover) ≫ coprod.inl) ≫ (L (Q.base ⨿ P.base)).defined
    calc e ≫ (c ≫ P.cover) ≫ f = a ≫ p ≫ P.cover ≫ f := by
          rw [reassoc_of% ha]; simp only [Category.assoc]
      _ = a ≫ h ≫ coprod.map Q.cover P.cover ≫ (L (Q.base ⨿ P.base)).defined := by rw [hv]
      _ = e ≫ ((d ≫ Q.cover) ≫ coprod.inl) ≫ (L (Q.base ⨿ P.base)).defined := by
          rw [reassoc_of% ha', coprod.inl_map_assoc]; simp only [Category.assoc]; rfl
  · obtain ⟨c, d, rfl⟩ := eta_lift γ
    rw [witnesses, RelationIteration.rel_succ] at hγ
    refine (locally_holds_iff _ _).mp (hγ.bind fun S e ⟨c', hs, hw'⟩ =>
      ((factors_stepNames p h _ _).mp hs).map fun S' e' ⟨a, ha, ha'⟩ => ?_)
    have ih' := (hR _ _ _).mp (ih e _ hw')
    rw [comp_lift, comp_lift, hR, ← Category.assoc, returnsIn_succ]
    refine ⟨e' ≫ c' ≫ P.cover, ?_, ?_⟩
    · change (((e' ≫ e) ≫ c) ≫ P.cover) ≫ f =
        ((e' ≫ c' ≫ P.cover) ≫ coprod.inr) ≫ (L (Q.base ⨿ P.base)).defined
      calc (((e' ≫ e) ≫ c) ≫ P.cover) ≫ f = a ≫ p ≫ P.cover ≫ f := by
            rw [reassoc_of% ha]; simp only [Category.assoc]
        _ = a ≫ h ≫ coprod.map Q.cover P.cover ≫ (L (Q.base ⨿ P.base)).defined := by rw [hv]
        _ = ((e' ≫ c' ≫ P.cover) ≫ coprod.inr) ≫ (L (Q.base ⨿ P.base)).defined := by
            rw [reassoc_of% ha', coprod.inr_map_assoc]; simp only [Category.assoc]; rfl
    · simpa only [Category.assoc] using ih'.comp e'

/-- **Completeness**: over a finite return of length `n` from `q_X c` to `y`, a witness list of
length `n` from `c` exists locally, with an output name over `y`. At a successor step the
continuation name is found locally along `q_X`, and the inductive cover supplies the rest of the
list over that very name; no witness is selected globally. -/
theorem witnesses_complete (hf : Represents (L := L) (Q := sumPres ρ Q P) p h f)
    {n : T ⟶ 𝒩.N} {c : T ⟶ P.names} {y : T ⟶ Q.base}
    (hr : ReturnsIn L 𝒩 f n (c ≫ P.cover) y) :
    Locally T (fun S e => ∃ d : S ⟶ Q.names,
      (witnesses ρ 𝒩 p h).Factors (lift (e ≫ n) (lift (e ≫ c) d)) ∧ d ≫ Q.cover = e ≫ y) := by
  have hY := coprod_isDisjointUnion ρ Q.base P.base
  have := hY.mono_left
  have := hY.mono_right
  have hC := coprod_isDisjointUnion ρ Q.names P.names
  let Pw : Subobject (𝒩.N ⊗ (P.names ⊗ Q.base)) :=
    pull (lift (fst _ _) (snd _ _ ≫ (P.cover ▷ Q.base))) (returns L 𝒩 f)
  have hPw : ∀ {T : C} (n : T ⟶ 𝒩.N) (c : T ⟶ P.names) (y : T ⟶ Q.base),
      Pw.Factors (lift n (lift c y)) ↔ ReturnsIn L 𝒩 f n (c ≫ P.cover) y := by
    intro T n c y
    simp only [Pw, holds_pull, comp_lift, lift_fst, lift_snd_assoc, lift_whiskerRight]
  let Rw : Subobject (𝒩.N ⊗ (P.names ⊗ Q.base)) :=
    existsOn Q.names
      (pull (lift (snd _ _ ≫ fst _ _) (lift (snd _ _ ≫ snd _ _ ≫ fst _ _) (fst _ _)))
        (witnesses ρ 𝒩 p h) ⊓
      equalizerSubobject (snd _ _ ≫ snd _ _ ≫ snd _ _) (fst _ _ ≫ Q.cover))
  have hRw : ∀ {T : C} (n : T ⟶ 𝒩.N) (c : T ⟶ P.names) (y : T ⟶ Q.base),
      Rw.Factors (lift n (lift c y)) ↔ Locally T (fun S e => ∃ d : S ⟶ Q.names,
        (witnesses ρ 𝒩 p h).Factors (lift (e ≫ n) (lift (e ≫ c) d)) ∧
          e ≫ y = d ≫ Q.cover) := by
    intro T n c y
    refine (holds_existsOn ..).trans ⟨fun k => k.map fun S e ⟨d, hd⟩ => ⟨d, ?_⟩,
      fun k => k.map fun S e ⟨d, hd⟩ => ⟨d, ?_⟩⟩ <;>
    simpa only [holds_inf, holds_pull, equalizerSubobject_factors_iff, comp_lift, lift_fst,
      lift_snd, lift_fst_assoc, lift_snd_assoc] using hd
  refine ((hRw n c y).mp (𝒩.induction_forall ρ Pw Rw (fun T γ hγ => ?_)
    (fun T n ih γ hγ => ?_) n _ ((hPw n c y).mpr hr))).map fun S e ⟨d, hw, hd⟩ => ⟨d, hw, hd.symm⟩
  · obtain ⟨c, y, rfl⟩ := eta_lift γ
    rw [hPw, returnsIn_zero] at hγ
    refine (locally_holds_iff _ _).mp ((step_names hf hγ).map fun S e ⟨a, ha, ha'⟩ => ?_)
    refine hC.cases (a ≫ h) (fun S' e' d hd => ?_) (fun S' e' c' hc' => ?_)
    · rw [← Category.assoc, comp_lift, comp_lift, 𝒩.comp_zeroAt, hRw]
      refine Locally.here ⟨d, ?_, ?_⟩
      · rw [Category.id_comp, Category.id_comp, witnesses, RelationIteration.rel_zero,
          factors_exitNames]
        exact Locally.here ⟨e' ≫ a, by simp only [Category.assoc, Category.id_comp, ha],
          by simp only [Category.assoc, Category.id_comp, hd]⟩
      · rw [Category.id_comp]
        refine ((cancel_mono (coprod.inl : Q.base ⟶ Q.base ⨿ P.base)).mp ?_).symm
        calc (d ≫ Q.cover) ≫ coprod.inl = e' ≫ a ≫ h ≫ coprod.map Q.cover P.cover := by
              rw [reassoc_of% hd, coprod.inl_map]; simp only [Category.assoc]
          _ = ((e' ≫ e) ≫ y) ≫ coprod.inl := by rw [ha']; simp only [Category.assoc]; rfl
    · refine (hY.disjoint ((e' ≫ e) ≫ y) (c' ≫ P.cover) ?_).factors _ _
      calc ((e' ≫ e) ≫ y) ≫ coprod.inl = e' ≫ a ≫ h ≫ coprod.map Q.cover P.cover := by
            rw [ha']; simp only [Category.assoc]; rfl
        _ = (c' ≫ P.cover) ≫ coprod.inr := by
            rw [reassoc_of% hc', coprod.inr_map]; simp only [Category.assoc]
  · obtain ⟨c, y, rfl⟩ := eta_lift γ
    rw [hPw, returnsIn_succ] at hγ
    obtain ⟨x', hc, hr⟩ := hγ
    refine (locally_holds_iff _ _).mp ((step_names hf hc).map fun S e ⟨a, ha, ha'⟩ => ?_)
    refine hC.cases (a ≫ h) (fun S' e' d hd => ?_) (fun S' e' c' hc' => ?_)
    · refine (hY.disjoint (d ≫ Q.cover) ((e' ≫ e) ≫ x') ?_).factors _ _
      calc (d ≫ Q.cover) ≫ coprod.inl = e' ≫ a ≫ h ≫ coprod.map Q.cover P.cover := by
            rw [reassoc_of% hd, coprod.inl_map]; simp only [Category.assoc]
        _ = ((e' ≫ e) ≫ x') ≫ coprod.inr := by rw [ha']; simp only [Category.assoc]; rfl
    · have hx : c' ≫ P.cover = (e' ≫ e) ≫ x' := by
        refine (cancel_mono (coprod.inr : P.base ⟶ Q.base ⨿ P.base)).mp ?_
        calc (c' ≫ P.cover) ≫ coprod.inr = e' ≫ a ≫ h ≫ coprod.map Q.cover P.cover := by
              rw [reassoc_of% hc', coprod.inr_map]; simp only [Category.assoc]
          _ = ((e' ≫ e) ≫ x') ≫ coprod.inr := by rw [ha']; simp only [Category.assoc]; rfl
      have k := ih (e' ≫ e) (lift c' ((e' ≫ e) ≫ y))
        ((hPw _ _ _).mpr (by rw [hx]; exact hr.comp (e' ≫ e)))
      rw [hRw] at k
      refine (locally_holds_iff _ _).mp (k.map fun S'' e'' ⟨d, hw, hd'⟩ => ?_)
      rw [show e'' ≫ e' ≫ e ≫ lift (n ≫ 𝒩.succ) (lift c y) =
          lift ((e'' ≫ e' ≫ e ≫ n) ≫ 𝒩.succ) (lift (e'' ≫ e' ≫ e ≫ c) (e'' ≫ e' ≫ e ≫ y)) by
        simp only [comp_lift, Category.assoc], hRw]
      refine Locally.here ⟨d, ?_, by simpa only [Category.id_comp, Category.assoc] using hd'⟩
      rw [Category.id_comp, Category.id_comp, witnesses, RelationIteration.rel_succ]
      refine Locally.here ⟨e'' ≫ c', ?_, by
        simpa only [witnesses, Category.id_comp, Category.assoc] using hw⟩
      rw [factors_stepNames]
      exact Locally.here ⟨e'' ≫ e' ≫ a, by simp only [Category.assoc, Category.id_comp, ha],
        by simp only [Category.assoc, Category.id_comp, hc']⟩

/-- Soundness for the generic witness. -/
theorem witnesses_sound_arrow (hf : Represents (L := L) (Q := sumPres ρ Q P) p h f)
    (w : T ⟶ (witnesses ρ 𝒩 p h : C)) :
    ReturnsIn L 𝒩 f (w ≫ (witnesses ρ 𝒩 p h).arrow ≫ fst _ _)
      ((w ≫ (witnesses ρ 𝒩 p h).arrow ≫ snd _ _ ≫ fst _ _) ≫ P.cover)
      ((w ≫ (witnesses ρ 𝒩 p h).arrow ≫ snd _ _ ≫ snd _ _) ≫ Q.cover) := by
  refine witnesses_sound hf ?_
  have e : lift (w ≫ (witnesses ρ 𝒩 p h).arrow ≫ fst _ _)
      (lift (w ≫ (witnesses ρ 𝒩 p h).arrow ≫ snd _ _ ≫ fst _ _)
        (w ≫ (witnesses ρ 𝒩 p h).arrow ≫ snd _ _ ≫ snd _ _)) =
      w ≫ (witnesses ρ 𝒩 p h).arrow := by
    ext <;> simp
  rw [e]
  exact Subobject.factors_comp_arrow w

/-- **The exact finite strata**: the image of `W_n → C_X` is `q_X⁻¹ R_n(f)`, uniformly in `n`. -/
theorem image_witnesses (hf : Represents (L := L) (Q := sumPres ρ Q P) p h f) :
    imageSubobject ((witnesses ρ 𝒩 p h).arrow ≫ lift (fst _ _) (snd _ _ ≫ fst _ _)) =
      pull (𝒩.N ◁ P.cover) (returnDomain L 𝒩 f) := by
  refine eq_of_holds fun T z => ?_
  obtain ⟨n, c, rfl⟩ := eta_lift z
  rw [PartialSpan.factors_image]
  constructor
  · rintro ⟨S, e, he, w, hw⟩
    refine holds_of_cover e ?_
    rw [holds_pull, comp_lift, lift_whiskerLeft, factors_returnDomain]
    have h₁ : w ≫ (witnesses ρ 𝒩 p h).arrow ≫ fst _ _ = e ≫ n := by
      simpa only [Category.assoc, lift_fst, comp_lift] using congrArg (· ≫ fst _ _) hw
    have h₂ : w ≫ (witnesses ρ 𝒩 p h).arrow ≫ snd _ _ ≫ fst _ _ = e ≫ c := by
      simpa only [Category.assoc, lift_snd, comp_lift] using congrArg (· ≫ snd _ _) hw
    have k := witnesses_sound_arrow hf w
    rw [h₁, h₂] at k
    exact ⟨_, by simpa only [Category.assoc] using k⟩
  · intro hz
    rw [holds_pull, lift_whiskerLeft, factors_returnDomain] at hz
    obtain ⟨y, hy⟩ := hz
    exact (witnesses_complete hf hy).map fun S e ⟨d, hw, _⟩ =>
      ⟨Subobject.factorThru _ _ hw, by
        simp only [Subobject.factorThru_arrow_assoc, comp_lift, lift_fst, lift_snd_assoc]⟩

variable (hD : IsDominance ρ σ) (hb : σ.Factors (Truth.bot ρ)) (hN : Overt ρ σ 𝒩.N)

/-- **Proposition 38.6.** The witness span `C_X ← W → C_Y` represents the iteration `f‡`: its image
is the pulled-back domain of `f‡` and its output descends to the value of `f‡`. -/
theorem represents_iterate (hf : Represents (L := L) (Q := sumPres ρ Q P) p h f) :
    Represents (L := L) (P := P) (Q := Q) ((witnesses ρ 𝒩 p h).arrow ≫ snd _ _ ≫ fst _ _)
      ((witnesses ρ 𝒩 p h).arrow ≫ snd _ _ ≫ snd _ _) (iterate hD hb hN f) where
  value := by
    have k := (iterate_value hD hb hN f _ _).mpr ⟨_, witnesses_sound_arrow hf (𝟙 _)⟩
    simpa only [Category.id_comp, Category.assoc] using k
  cover T c y hc := by
    obtain ⟨n, hn⟩ := (iterate_value hD hb hN f _ y).mp hc
    exact (witnesses_complete hf hn).map fun S e ⟨d, hw, _⟩ =>
      ⟨Subobject.factorThru _ _ hw, by
        rw [Subobject.factorThru_arrow_assoc, lift_snd_assoc, lift_fst]⟩

end Witnesses

/-! ## Restriction and change of output names -/

section Reindex

variable {L : ∀ A : C, PartialMapClassifier ρ σ A} {P P' Q Q' : Pres C} {A : C}
variable {p : A ⟶ P'.names} {h : A ⟶ Q.names} {F : P'.base ⟶ (L Q.base).obj}

omit [CartesianMonoidalCategory C] [MonoidalClosed C] [HasFiniteCoproducts C] in
/-- **Restricting the initial state.** Along names `g : C ⟶ C'` over `g' : X ⟶ X'`, the pulled-back
span `C ← C ×_{C'} R → D` represents `g' ; F`. -/
theorem represents_restrict (hF : Represents (L := L) p h F) (g : P.names ⟶ P'.names)
    (g' : P.base ⟶ P'.base) (hg : g ≫ P'.cover = P.cover ≫ g') :
    Represents (L := L) (pullback.snd p g) (pullback.fst p g ≫ h) (g' ≫ F) where
  value := by
    calc pullback.snd p g ≫ P.cover ≫ g' ≫ F = pullback.fst p g ≫ p ≫ P'.cover ≫ F := by
          rw [← reassoc_of% hg, pullback.condition_assoc]
      _ = (pullback.fst p g ≫ h) ≫ Q.cover ≫ (L Q.base).defined := by
          rw [hF.value, Category.assoc]
  cover T c y hc := by
    have hc' : (c ≫ g ≫ P'.cover) ≫ F = y ≫ (L Q.base).defined := by
      rw [hg, ← hc]; simp only [Category.assoc]
    refine (hF.cover (c ≫ g) y (by simpa only [Category.assoc] using hc')).map
      fun S e ⟨a, ha⟩ => ⟨pullback.lift a (e ≫ c) (by rw [ha, Category.assoc]), ?_⟩
    rw [pullback.lift_snd]

variable (hD : IsDominance ρ σ)

omit [CartesianMonoidalCategory C] [MonoidalClosed C] [HasFiniteCoproducts C] in
/-- **Changing output names.** Along names `g : D ⟶ D'` over `g' : Y ⟶ Y'`, the span
`(p, h ; g)` represents `L(g') ∘ F`. -/
theorem represents_mapOut (hF : Represents (L := L) p h F) (g : Q.names ⟶ Q'.names)
    (g' : Q.base ⟶ Q'.base) (hg : g ≫ Q'.cover = Q.cover ≫ g') :
    Represents (L := L) p (h ≫ g) (F ≫ (PartialMapClassifier.liftingFunctor hD L).map g') where
  value := by
    rw [reassoc_of% hF.value, Partial.defined_map hD L g', Category.assoc, reassoc_of% hg]
  cover T c y hc := by
    rw [← Category.assoc, Partial.map_value hD] at hc
    obtain ⟨w, hw, -⟩ := hc
    exact hF.cover c w hw

end Reindex

/-! ## Parameter pullback -/

section Pullback

variable (ρ) in
include ρ in
/-- An element of `Q + P'` whose image in `Q + P` is a left injection is that left injection. -/
theorem eq_inl_of_map {Q P P' : C} {z : T ⟶ Q ⨿ P'} {d : T ⟶ Q} (g : P' ⟶ P)
    (hz : z ≫ coprod.map (𝟙 Q) g = d ≫ coprod.inl) : z = d ≫ coprod.inl := by
  have h₁ := coprod_isDisjointUnion ρ Q P
  have h₂ := coprod_isDisjointUnion ρ Q P'
  have : Mono (coprod.inl : Q ⟶ Q ⨿ P) := h₁.mono_left
  have : Mono (coprod.inl : Q ⟶ Q ⨿ P') := h₂.mono_left
  have k : (Subobject.mk (coprod.inl : Q ⟶ Q ⨿ P')).Factors z := h₂.cases z
    (fun S e y hy => by rw [hy]; exact (Subobject.mk_factors_iff _ _).mpr ⟨y, rfl⟩)
    (fun S e y hy => (h₁.disjoint (e ≫ d) (y ≫ g) (by
      rw [Category.assoc, ← hz, ← Category.assoc, hy, Category.assoc, coprod.inr_map,
        Category.assoc])).factors _ _)
  obtain ⟨d', hd'⟩ : ∃ d' : T ⟶ Q, d' ≫ coprod.inl = z :=
    (Subobject.mk_factors_iff (coprod.inl : Q ⟶ Q ⨿ P') z).mp k
  have : d' = d := (cancel_mono (coprod.inl : Q ⟶ Q ⨿ P)).mp (by rw [← hz, ← hd']; simp)
  rw [← hd', this]

variable (ρ) in
include ρ in
/-- An element of `Q + P'` whose image in `Q + P` is a right injection is a right injection. -/
theorem exists_inr_of_map {Q P P' : C} {z : T ⟶ Q ⨿ P'} {x : T ⟶ P} (g : P' ⟶ P)
    (hz : z ≫ coprod.map (𝟙 Q) g = x ≫ coprod.inr) :
    ∃ x' : T ⟶ P', z = x' ≫ coprod.inr ∧ x' ≫ g = x := by
  have h₁ := coprod_isDisjointUnion ρ Q P
  have h₂ := coprod_isDisjointUnion ρ Q P'
  have : Mono (coprod.inr : P ⟶ Q ⨿ P) := h₁.mono_right
  have : Mono (coprod.inr : P' ⟶ Q ⨿ P') := h₂.mono_right
  have k : (Subobject.mk (coprod.inr : P' ⟶ Q ⨿ P')).Factors z := h₂.cases z
    (fun S e y hy => (h₁.disjoint y (e ≫ x) (by
      rw [Category.assoc, ← hz, ← Category.assoc, hy, Category.assoc, coprod.inl_map,
        Category.id_comp])).factors _ _)
    (fun S e y hy => by rw [hy]; exact (Subobject.mk_factors_iff _ _).mpr ⟨y, rfl⟩)
  obtain ⟨x', hx'⟩ : ∃ x' : T ⟶ P', x' ≫ coprod.inr = z :=
    (Subobject.mk_factors_iff (coprod.inr : P' ⟶ Q ⨿ P') z).mp k
  refine ⟨x', hx'.symm, (cancel_mono (coprod.inr : P ⟶ Q ⨿ P)).mp ?_⟩
  rw [← hz, ← hx']
  simp only [Category.assoc, coprod.inr_map]

variable {𝒩 : NumeralObject C} {P P' Q : Pres C} {A A' : C}
variable {p : A ⟶ P.names} {h : A ⟶ Q.names ⨿ P.names}
variable {p' : A' ⟶ P'.names} {h' : A' ⟶ Q.names ⨿ P'.names}
variable {g : P'.names ⟶ P.names} {m : A' ⟶ A}

/-- The span `(p', h')` is the pullback of `(p, h)` along the names `g : C' ⟶ C` of a parameter
substitution: a map of spans over `g`, through which every element of `R` over the image of `g`
lifts locally. -/
structure IsSpanPullback (p : A ⟶ P.names) (h : A ⟶ Q.names ⨿ P.names) (p' : A' ⟶ P'.names)
    (h' : A' ⟶ Q.names ⨿ P'.names) (g : P'.names ⟶ P.names) (m : A' ⟶ A) : Prop where
  leg : m ≫ p = p' ≫ g
  out : m ≫ h = h' ≫ coprod.map (𝟙 Q.names) g
  lifts : ∀ ⦃T : C⦄ (c : T ⟶ P'.names) (a : T ⟶ A), a ≫ p = c ≫ g →
    Locally T (fun S e => ∃ a' : S ⟶ A', a' ≫ p' = e ≫ c ∧ a' ≫ m = e ≫ a)

variable (H : IsSpanPullback p h p' h' g m)
include H

variable (ρ) in
include ρ in
theorem IsSpanPullback.exitNames_iff (c : T ⟶ P'.names) (d : T ⟶ Q.names) :
    (exitNames p h).Factors (lift (c ≫ g) d) ↔ (exitNames p' h').Factors (lift c d) := by
  constructor
  · intro k
    rw [factors_exitNames] at k
    refine (locally_holds_iff _ _).mp (k.bind fun S e ⟨a, ha, ha'⟩ =>
      (H.lifts (e ≫ c) a (by rw [ha, Category.assoc])).map fun S' e' ⟨a', hp, hm⟩ => ?_)
    rw [comp_lift, factors_exitNames]
    refine Locally.here ⟨a', by rw [hp, Category.id_comp, Category.assoc], ?_⟩
    rw [Category.id_comp, eq_inl_of_map ρ g (z := a' ≫ h') (d := e' ≫ e ≫ d) (by
      rw [Category.assoc, ← H.out, reassoc_of% hm, ha']; simp only [Category.assoc])]
    simp only [Category.assoc]
  · intro k
    rw [factors_exitNames] at k ⊢
    exact k.map fun S e ⟨a', hp, hh⟩ => ⟨a' ≫ m, by rw [Category.assoc, H.leg, reassoc_of% hp],
      by rw [Category.assoc, H.out, reassoc_of% hh, coprod.inl_map, Category.id_comp,
        Category.assoc]⟩

omit [MonoidalClosed C] in
theorem IsSpanPullback.stepNames_of (c c₁ : T ⟶ P'.names)
    (k : (stepNames p' h').Factors (lift c c₁)) :
    (stepNames p h).Factors (lift (c ≫ g) (c₁ ≫ g)) := by
  rw [factors_stepNames] at k ⊢
  exact k.map fun S e ⟨a', hp, hh⟩ => ⟨a' ≫ m, by rw [Category.assoc, H.leg, reassoc_of% hp],
    by rw [Category.assoc, H.out, reassoc_of% hh, coprod.inr_map, Category.assoc,
      Category.assoc]⟩

/-- **Parameter pullback preserves the witness lists**: `W(p', h')(n, c, d) ⇔ W(p, h)(n, g c, d)`.
-/
theorem IsSpanPullback.witnesses_iff (n : T ⟶ 𝒩.N) (c : T ⟶ P'.names) (d : T ⟶ Q.names) :
    (witnesses ρ 𝒩 p h).Factors (lift n (lift (c ≫ g) d)) ↔
      (witnesses ρ 𝒩 p' h').Factors (lift n (lift c d)) := by
  let G : Subobject (𝒩.N ⊗ (P'.names ⊗ Q.names)) :=
    pull (𝒩.N ◁ (g ▷ Q.names)) (witnesses ρ 𝒩 p h)
  have hG : ∀ {T : C} (n : T ⟶ 𝒩.N) (c : T ⟶ P'.names) (d : T ⟶ Q.names),
      G.Factors (lift n (lift c d)) ↔ (witnesses ρ 𝒩 p h).Factors (lift n (lift (c ≫ g) d)) := by
    intro T n c d
    rw [holds_pull, lift_whiskerLeft, lift_whiskerRight]
  constructor
  · intro k
    refine 𝒩.induction_forall ρ G _ (fun T γ hγ => ?_) (fun T n ih γ hγ => ?_) n _
      ((hG n c d).mpr k)
    · obtain ⟨c, d, rfl⟩ := eta_lift γ
      rw [hG, witnesses, RelationIteration.rel_zero] at hγ
      rw [witnesses, RelationIteration.rel_zero]
      exact (H.exitNames_iff ρ c d).mp hγ
    · obtain ⟨c, d, rfl⟩ := eta_lift γ
      rw [hG, witnesses, RelationIteration.rel_succ] at hγ
      refine (locally_holds_iff _ _).mp (hγ.bind fun S e ⟨x₁, hs, hw⟩ =>
        ((factors_stepNames p h _ _).mp hs).bind fun S' e' ⟨a, ha, ha'⟩ =>
          (H.lifts (e' ≫ e ≫ c) a (by rw [ha]; simp only [Category.assoc])).map
            fun S'' e'' ⟨a', hp, hm⟩ => ?_)
      obtain ⟨c₁, hc₁, hg₁⟩ := exists_inr_of_map ρ g (z := a' ≫ h') (x := e'' ≫ e' ≫ x₁) (by
        rw [Category.assoc, ← H.out, reassoc_of% hm, ha']; simp only [Category.assoc])
      have hw' := ih (e'' ≫ e' ≫ e) (lift c₁ ((e'' ≫ e' ≫ e) ≫ d)) ((hG _ _ _).mpr (by
        rw [hg₁]
        simpa only [witnesses, Category.assoc, comp_lift] using holds_precomp hw (e'' ≫ e')))
      rw [show ((e'' ≫ e') ≫ e) ≫ lift (n ≫ 𝒩.succ) (lift c d) =
          lift ((e'' ≫ e' ≫ e ≫ n) ≫ 𝒩.succ) (lift (e'' ≫ e' ≫ e ≫ c) (e'' ≫ e' ≫ e ≫ d)) by
        simp only [comp_lift, Category.assoc], witnesses, RelationIteration.rel_succ]
      refine Locally.here ⟨c₁, ?_, by simpa only [witnesses, Category.assoc, Category.id_comp]
        using hw'⟩
      rw [factors_stepNames]
      exact Locally.here ⟨a', by rw [hp, Category.id_comp, Category.id_comp],
        by rw [hc₁, Category.id_comp]⟩
  · intro k
    refine (hG n c d).mp (𝒩.induction_forall ρ _ G (fun T γ hγ => ?_) (fun T n ih γ hγ => ?_)
      n _ k)
    · obtain ⟨c, d, rfl⟩ := eta_lift γ
      rw [witnesses, RelationIteration.rel_zero] at hγ
      rw [hG, witnesses, RelationIteration.rel_zero]
      exact (H.exitNames_iff ρ c d).mpr hγ
    · obtain ⟨c, d, rfl⟩ := eta_lift γ
      rw [witnesses, RelationIteration.rel_succ] at hγ
      rw [hG, witnesses, RelationIteration.rel_succ]
      exact hγ.map fun S e ⟨c₁, hs, hw⟩ => ⟨c₁ ≫ g, by
        simpa only [Category.assoc] using H.stepNames_of _ _ hs,
        (hG _ _ _).mp (ih e _ hw)⟩

/-- The witness relation of the pulled-back span is the pullback of the witness relation. -/
theorem IsSpanPullback.witnesses_eq :
    pull (𝒩.N ◁ (g ▷ Q.names)) (witnesses ρ 𝒩 p h) = witnesses ρ 𝒩 p' h' := by
  refine eq_of_holds fun T z => ?_
  obtain ⟨n, γ, rfl⟩ := eta_lift z
  obtain ⟨c, d, rfl⟩ := eta_lift γ
  rw [holds_pull, lift_whiskerLeft, lift_whiskerRight]
  exact H.witnesses_iff n c d

end Pullback

/-! ## Iteration of classes -/

section Classes

variable {L : ∀ A : C, PartialMapClassifier ρ σ A} {𝒩 : NumeralObject C}
variable (hD : IsDominance ρ σ) (hb : σ.Factors (Truth.bot ρ)) (hN : Overt ρ σ 𝒩.N)
variable {P Q : Pres C}

variable (L) in
/-- **Proposition 38.6.** The witness span of a representative `s` of `f : X ⇀ Y + X`; it denotes
`f‡`. -/
def PartialSpan.iterate (s : PartialSpan ρ σ P (sumPres ρ Q P)) : PartialSpan ρ σ P Q :=
  PartialSpan.ofRepresents _ _ (represents_iterate hD hb hN (s.represents_denote L))

theorem PartialSpan.denote_iterate (s : PartialSpan ρ σ P (sumPres ρ Q P)) :
    (s.iterate L hD hb hN).denote L = FiniteReturns.iterate hD hb hN (s.denote L) :=
  PartialSpan.denote_ofRepresents L _ _ _

namespace PCovPres

/-- The sum of two presentations, presented by the coproduct of the covers. -/
def sum (P Q : PCovPres hD L) : PCovPres hD L := ⟨sumPres ρ P.pres Q.pres⟩

variable {hD} {P Q : PCovPres hD L}

/-- **Iteration of classes.** Two representatives of the same transition give agreeing witness
spans, so iteration is defined on classes. -/
def iterateHom (φ : P ⟶ sum hD Q P) : P ⟶ Q :=
  Quotient.lift (fun s => (⟦s.iterate L hD hb hN⟧ : Hom P Q))
    (fun s t hst => Quotient.sound ((PartialSpan.agree_iff L _ _).mpr (by
      rw [PartialSpan.denote_iterate, PartialSpan.denote_iterate,
        (PartialSpan.agree_iff L s t).mp hst]))) φ

/-- The interpretation preserves iteration. -/
theorem hom_denote_iterateHom (φ : P ⟶ sum hD Q P) :
    Hom.denote (iterateHom hb hN φ) = FiniteReturns.iterate hD hb hN (Hom.denote φ) := by
  induction φ using Quotient.ind
  exact PartialSpan.denote_iterate hD hb hN _

end PCovPres

end Classes

/-! ## Feedback -/

section Feedback

variable (hD : IsDominance ρ σ) (L : ∀ A : C, PartialMapClassifier ρ σ A)
variable {𝒩 : NumeralObject C} (hb : σ.Factors (Truth.bot ρ)) (hN : Overt ρ σ 𝒩.N)

/-- The tagged transition `X + U → L(Y + (X + U))` of the trace: continuations re-enter through the
interface summand. -/
def tagged (f : X ⨿ U ⟶ (L (Y ⨿ U)).obj) : X ⨿ U ⟶ (L (Y ⨿ (X ⨿ U))).obj :=
  f ≫ (PartialMapClassifier.liftingFunctor hD L).map (coprod.map (𝟙 Y) coprod.inr)

/-- `Tr^U(f)` is the iteration of the tagged transition, from the external-input summand. -/
theorem traceMap_eq_iterate (f : X ⨿ U ⟶ (L (Y ⨿ U)).obj) :
    traceMap hD hb hN f = coprod.inl ≫ iterate hD hb hN (tagged hD L f) := by
  have hu : coprod.inr ≫ iterate hD hb hN (tagged hD L f) = iterate hD hb hN (coprod.inr ≫ f) :=
    iterate_uniform hD hb hN (by rw [tagged, Category.assoc])
  have key : ∀ t : X ⨿ U ⟶ (L Y).obj, tagged hD L f ≫ bind hD L (coprod.desc (L Y).defined t) =
      f ≫ bind hD L (coprod.desc (L Y).defined (coprod.inr ≫ t)) := fun t => by
    rw [tagged, Category.assoc, FiniteReturns.map_bind, coprod.map_desc, Category.id_comp]
  rw [← iterate_fixed hD hb hN (tagged hD L f), key, hu, traceMap, Category.assoc]

variable {L} {PX PU PY : Pres C} {A : C} {p : A ⟶ (sumPres ρ PX PU).names}
  {h : A ⟶ (sumPres ρ PY PU).names} {f : PX.base ⨿ PU.base ⟶ (L (PY.base ⨿ PU.base)).obj}

omit [CartesianMonoidalCategory C] [MonoidalClosed C] in
theorem represents_tagged (hf : Represents (L := L) p h f) :
    Represents (L := L) (Q := sumPres ρ PY (sumPres ρ PX PU)) p
      (h ≫ coprod.map (𝟙 PY.names) coprod.inr) (tagged hD L f) :=
  represents_mapOut hD hf _ _ (by apply coprod.hom_ext <;> simp [sumPres])

/-- **Feedback by covered spans.** Restricting the witness span of the tagged transition to the
external-input summand gives a span `C_X ← W' → C_Y` which represents `Tr^U(f)`. Its returning
lists are the feedback paths. -/
theorem represents_trace (hf : Represents (L := L) p h f) :
    Represents (L := L) (P := PX) (Q := PY)
      (pullback.snd ((witnesses ρ 𝒩 p (h ≫ coprod.map (𝟙 PY.names) coprod.inr)).arrow ≫
        snd _ _ ≫ fst _ _) coprod.inl)
      (pullback.fst ((witnesses ρ 𝒩 p (h ≫ coprod.map (𝟙 PY.names) coprod.inr)).arrow ≫
        snd _ _ ≫ fst _ _) coprod.inl ≫
        (witnesses ρ 𝒩 p (h ≫ coprod.map (𝟙 PY.names) coprod.inr)).arrow ≫ snd _ _ ≫ snd _ _)
      (traceMap hD hb hN f) := by
  rw [traceMap_eq_iterate hD L hb hN f]
  exact represents_restrict (represents_iterate hD hb hN (represents_tagged hD hf)) _ _
    (coprod.inl_map _ _)

end Feedback

/-! ## Feedback of classes -/

section TraceClasses

variable {L : ∀ A : C, PartialMapClassifier ρ σ A} {𝒩 : NumeralObject C}
variable (hD : IsDominance ρ σ) (hb : σ.Factors (Truth.bot ρ)) (hN : Overt ρ σ 𝒩.N)
variable {PX PU PY : Pres C}

variable (L) in
/-- **Proposition 38.6**, feedback: the feedback span of a representative `s` of
`f : X + U ⇀ Y + U`; it denotes `Tr^U(f)`. -/
def PartialSpan.trace (s : PartialSpan ρ σ (sumPres ρ PX PU) (sumPres ρ PY PU)) :
    PartialSpan ρ σ PX PY :=
  PartialSpan.ofRepresents _ _ (represents_trace (𝒩 := 𝒩) hD hb hN (s.represents_denote L))

theorem PartialSpan.denote_trace (s : PartialSpan ρ σ (sumPres ρ PX PU) (sumPres ρ PY PU)) :
    (s.trace L hD hb hN).denote L = traceMap hD hb hN (s.denote L) :=
  PartialSpan.denote_ofRepresents L _ _ _

namespace PCovPres

variable {hD} {P Q U : PCovPres hD L}

/-- **Feedback of classes**, independent of the representative. -/
def traceHom (φ : sum hD P U ⟶ sum hD Q U) : P ⟶ Q :=
  Quotient.lift (fun s => (⟦s.trace L hD hb hN⟧ : Hom P Q))
    (fun s t hst => Quotient.sound ((PartialSpan.agree_iff L _ _).mpr (by
      rw [PartialSpan.denote_trace, PartialSpan.denote_trace,
        (PartialSpan.agree_iff L s t).mp hst]))) φ

/-- The interpretation preserves feedback. -/
theorem hom_denote_traceHom (φ : sum hD P U ⟶ sum hD Q U) :
    Hom.denote (traceHom hb hN φ) = traceMap hD hb hN (Hom.denote φ) := by
  induction φ using Quotient.ind
  exact PartialSpan.denote_trace hD hb hN _

end PCovPres

end TraceClasses

end EffectiveDomainTheory
