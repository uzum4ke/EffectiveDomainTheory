import EffectiveDomainTheory.PartialFunctions.Recursion.FiniteReturns
import EffectiveDomainTheory.PartialFunctions.CountableObjects
import EffectiveDomainTheory.PartialFunctions.EnumerableSubsets
import EffectiveDomainTheory.PartialFunctions.FunctionObject

/-!
# Enumerations of the finite data (§30, used in Proposition 35.9)

§30 enumerates the finite partial graphs by finite lists: "Finite lists over `N` admit an internal
enumeration. Normalization of a valid list and replacement of an invalid list by the empty graph
give a regular epimorphism `N ↠ G`."

* A list over an object `X` enumerated by `ν : N ↠ X` is coded by its length and one numeral which
  is unpaired once for every entry. `FinitePower.decode` sends the code to the finite subset of the
  entries: `decode(0, m) = ∅` and `decode(n + 1, m) = decode(n, m₀) ∪ {ν m₁}`.
* `FinitePower.enumerate` is the resulting regular epimorphism `N ↠ Fin(X)`.
* `Truth.retraction` sends the elements outside a decidable subobject to a given member, so a
  pointed decidable subobject of an enumerated object is enumerated.
* Hence `N ↠ Fin(N)` (`EnumerableSubsets.enumerate`) and `N ↠ G` (`FiniteGraph.enumerate`).
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality IndexedLogic InternalLogic FunctionValue

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}
variable {S T X Y Γ : C}

namespace FinitePower

variable (𝒩 : NumeralObject C) (ν : 𝒩.N ⟶ X)

variable (ρ) in
/-- One more entry: `f ↦ (m ↦ f(m₀) ∪ {ν m₁})`. -/
private def decodeStep : (ihom 𝒩.N).obj (Power (Ω := Ω) X) ⟶ (ihom 𝒩.N).obj (Power (Ω := Ω) X) :=
  lam (lift (app (snd _ _) (fst _ _ ≫ 𝒩.walk ≫ fst _ _)) (fst _ _ ≫ 𝒩.walk ≫ snd _ _ ≫ ν) ≫
    adjoin ρ X)

variable (ρ) in
/-- The finite subset with the list code `(n, m)`: `n` entries, unpaired from `m`. -/
def decode : 𝒩.N ⊗ 𝒩.N ⟶ Power (Ω := Ω) X :=
  app (lift (fst _ _) (toUnit _) ≫
    𝒩.iter (lam (toUnit (𝒩.N ⊗ 𝟙_ C) ≫ empty ρ X)) (decodeStep ρ 𝒩 ν)) (snd _ _)

theorem decode_zero (m : T ⟶ 𝒩.N) :
    lift (𝒩.zeroAt T) m ≫ decode ρ 𝒩 ν = toUnit T ≫ empty ρ X := by
  rw [decode, comp_app, ← Category.assoc, comp_lift, lift_fst, comp_toUnit, 𝒩.iter_zero, app_lam,
    lift_snd, comp_toUnit_assoc]

theorem decode_succ (n m : T ⟶ 𝒩.N) : lift (n ≫ 𝒩.succ) m ≫ decode ρ 𝒩 ν =
    lift (lift n (m ≫ 𝒩.walk ≫ fst _ _) ≫ decode ρ 𝒩 ν) (m ≫ 𝒩.walk ≫ snd _ _ ≫ ν) ≫
      adjoin ρ X := by
  rw [decode, comp_app, ← Category.assoc, comp_lift, lift_fst, comp_toUnit, 𝒩.iter_succ,
    ← Category.assoc, decodeStep, app_lam, lift_snd, ← Category.assoc, comp_lift, comp_app,
    lift_snd, lift_fst_assoc, lift_fst_assoc, comp_app, ← Category.assoc (lift n _), comp_lift,
    lift_fst, comp_toUnit, lift_snd]

theorem decode_finite (n m : T ⟶ 𝒩.N) :
    (finite ρ X 𝒩).Factors (lift n m ≫ decode ρ 𝒩 ν) :=
  (holds_pull ..).mp (𝒩.induction_all ρ (pull (decode ρ 𝒩 ν) (finite ρ X 𝒩))
    (fun S m => by rw [holds_pull, decode_zero]; exact empty_finite 𝒩 S)
    (fun S n ih m => by
      rw [holds_pull, decode_succ]
      refine adjoin_finite 𝒩 ?_ _
      have k := ih (𝟙 S) (m ≫ 𝒩.walk ≫ fst _ _)
      rwa [holds_pull, Category.id_comp] at k) n m)

/-- Every finite subset has a list code. -/
theorem decode_surjective [IsRegularEpi ν] {A : T ⟶ Power (Ω := Ω) X}
    (hA : (finite ρ X 𝒩).Factors A) :
    Locally T (fun S e => ∃ c : S ⟶ 𝒩.N ⊗ 𝒩.N, c ≫ decode ρ 𝒩 ν = e ≫ A) := by
  let R : Subobject (Power (Ω := Ω) X ⊗ 𝟙_ C) := existsOn (𝒩.N ⊗ 𝒩.N)
    (pull (lift (fst _ _ ≫ decode ρ 𝒩 ν) (snd _ _ ≫ fst _ _)) (graph (𝟙 _)))
  have hR : ∀ {S : C} (A : S ⟶ Power (Ω := Ω) X) (γ : S ⟶ 𝟙_ C), R.Factors (lift A γ) ↔
      Locally S (fun V e => ∃ c : V ⟶ 𝒩.N ⊗ 𝒩.N, c ≫ decode ρ 𝒩 ν = e ≫ A) := by
    intro S A γ
    simp only [R, holds_existsOn, holds_pull, comp_lift, lift_fst_assoc, lift_snd_assoc, lift_fst,
      factors_graph_id]
  refine (hR A (toUnit T)).mp (induction 𝒩 R (fun S γ => ?_) (fun S A x γ _ ih => ?_) hA _)
  · rw [hR]
    refine Locally.here ⟨lift (𝒩.zeroAt S) (𝒩.zeroAt S), ?_⟩
    rw [decode_zero, Category.id_comp]
  · rw [hR] at ih ⊢
    refine ih.bind fun V e ⟨c, hc⟩ => ?_
    refine ((isRegularEpi_iff_locally ν).mp inferInstance (e ≫ x)).map fun W d ⟨k, hk⟩ =>
      ⟨lift ((d ≫ c ≫ fst _ _) ≫ 𝒩.succ) (lift (d ≫ c ≫ snd _ _) k ≫ 𝒩.pair ρ), ?_⟩
    rw [decode_succ]
    have h₁ : lift (d ≫ c ≫ fst _ _) ((lift (d ≫ c ≫ snd _ _) k ≫ 𝒩.pair ρ) ≫ 𝒩.walk ≫
        fst _ _) = d ≫ c := by
      rw [Category.assoc, NumeralObject.pair_walk_assoc, lift_fst, ← comp_lift, ← comp_lift,
        lift_fst_snd, Category.comp_id]
    have h₂ : (lift (d ≫ c ≫ snd _ _) k ≫ 𝒩.pair ρ) ≫ 𝒩.walk ≫ snd _ _ ≫ ν = d ≫ e ≫ x := by
      rw [Category.assoc, NumeralObject.pair_walk_assoc, lift_snd_assoc, hk]
    rw [h₁, h₂, Category.assoc, hc, comp_adjoin, Category.assoc, Category.assoc]

variable (ρ) in
/-- **The enumeration of the finite subsets** of an enumerated object. -/
def enumerate : 𝒩.N ⟶ (finite ρ X 𝒩 : C) :=
  (finite ρ X 𝒩).factorThru (𝒩.walk ≫ decode ρ 𝒩 ν) (by
    have k := holds_precomp (decode_finite (ρ := ρ) 𝒩 ν (fst _ _) (snd _ _)) 𝒩.walk
    rwa [lift_fst_snd, Category.id_comp] at k)

theorem enumerate_arrow : enumerate ρ 𝒩 ν ≫ (finite ρ X 𝒩).arrow = 𝒩.walk ≫ decode ρ 𝒩 ν :=
  Subobject.factorThru_arrow ..

instance isRegularEpi_enumerate [IsRegularEpi ν] : IsRegularEpi (enumerate ρ 𝒩 ν) :=
  (isRegularEpi_iff_locally _).mpr fun T a => by
    refine (decode_surjective 𝒩 ν (Subobject.factors_comp_arrow a)).bind fun S e ⟨c, hc⟩ => ?_
    refine (𝒩.walk_surjective ρ c).map fun V d ⟨n, hn⟩ => ⟨n, ?_⟩
    refine (cancel_mono (finite ρ X 𝒩).arrow).mp ?_
    rw [Category.assoc, enumerate_arrow, ← Category.assoc, hn, Category.assoc, hc]
    simp only [Category.assoc]

end FinitePower

/-! ## Pointed decidable subobjects -/

namespace Truth

/-- A pointed decidable subobject is a retract: the other elements go to the given member. -/
theorem exists_retraction {D : Subobject Y} (hD : IsDecidable ρ D) (d₀ : 𝟙_ C ⟶ (D : C)) :
    ∃ r : Y ⟶ (D : C), D.arrow ≫ r = 𝟙 _ ∧
      ∀ ⦃T : C⦄ (x : T ⟶ Y), (neg ρ D).Factors x → x ≫ r = toUnit T ≫ d₀ := by
  have h : D.Factors (cond hD (𝟙 Y) (toUnit Y ≫ d₀ ≫ D.arrow)) := by
    refine hD.by_cases (𝟙 Y) (fun S e he => ?_) (fun S e he => ?_)
    · rw [Category.comp_id] at he
      rwa [cond_pos _ _ _ he, Category.comp_id]
    · rw [Category.comp_id] at he
      rw [cond_neg _ _ _ he, ← Category.assoc, ← Category.assoc]
      exact Subobject.factors_comp_arrow _
  refine ⟨D.factorThru _ h, (cancel_mono D.arrow).mp ?_, fun T x hx =>
    (cancel_mono D.arrow).mp ?_⟩
  · rw [Category.assoc, Subobject.factorThru_arrow, cond_pos _ _ _ (Subobject.factors_self D),
      Category.comp_id, Category.id_comp]
  · rw [Category.assoc, Subobject.factorThru_arrow, cond_neg _ _ _ hx, ← Category.assoc,
      ← Category.assoc, toUnit_unique (x ≫ toUnit Y) (toUnit T)]

/-- The retraction onto a pointed decidable subobject. -/
def retraction {D : Subobject Y} (hD : IsDecidable ρ D) (d₀ : 𝟙_ C ⟶ (D : C)) : Y ⟶ (D : C) :=
  (exists_retraction hD d₀).choose

theorem arrow_retraction {D : Subobject Y} (hD : IsDecidable ρ D) (d₀ : 𝟙_ C ⟶ (D : C)) :
    D.arrow ≫ retraction hD d₀ = 𝟙 _ := (exists_retraction hD d₀).choose_spec.1

/-- The retraction sends the elements outside the subobject to the given member. -/
theorem retraction_of_neg {D : Subobject Y} (hD : IsDecidable ρ D) (d₀ : 𝟙_ C ⟶ (D : C)) {T : C}
    {x : T ⟶ Y} (hx : (neg ρ D).Factors x) : x ≫ retraction hD d₀ = toUnit T ≫ d₀ :=
  (exists_retraction hD d₀).choose_spec.2 x hx

instance isRegularEpi_retraction {D : Subobject Y} (hD : IsDecidable ρ D)
    (d₀ : 𝟙_ C ⟶ (D : C)) : IsRegularEpi (retraction hD d₀) :=
  (isRegularEpi_iff_locally _).mpr fun _ y => Locally.here ⟨y ≫ D.arrow, by
    rw [Category.assoc, arrow_retraction, Category.comp_id, Category.id_comp]⟩

end Truth

/-! ## Finite subsets of `N` and finite graphs -/

namespace EnumerableSubsets

variable (𝒩 : NumeralObject C)

variable (ρ) in
/-- **The enumeration `N ↠ Fin(N)`** by finite lists. -/
def enumerate : 𝒩.N ⟶ (basis ρ 𝒩).carrier := FinitePower.enumerate ρ 𝒩 (𝟙 𝒩.N)

instance isRegularEpi_enumerate : IsRegularEpi (enumerate ρ 𝒩) :=
  FinitePower.isRegularEpi_enumerate 𝒩 (𝟙 𝒩.N)

/-- Inclusion of finite subsets of `N` is decidable. -/
theorem isDecidable_matrix : Truth.IsDecidable ρ (basis ρ 𝒩).matrix :=
  FinitePower.isDecidable_matrix 𝒩 (FiniteGraph.decidable_eqN 𝒩)

theorem basis_separated : (basis ρ 𝒩).IsSeparated := Family.restrict_separated _

variable (ρ) in
/-- The empty finite subset. -/
def bot : 𝟙_ C ⟶ (basis ρ 𝒩).carrier :=
  (FinitePower.finite ρ 𝒩.N 𝒩).factorThru (toUnit _ ≫ FinitePower.empty ρ 𝒩.N)
    (FinitePower.empty_finite 𝒩 _)

/-- The empty set is the least finite subset. -/
theorem bot_le (A : T ⟶ (basis ρ 𝒩).carrier) :
    (basis ρ 𝒩).relates (toUnit T ≫ bot ρ 𝒩) A := by
  refine (FinitePower.obj_relates 𝒩 _ _).mpr fun S e x hx => ?_
  rw [bot, Category.assoc, Subobject.factorThru_arrow, ← Category.assoc, ← Category.assoc,
    FinitePower.mem_empty] at hx
  exact hx.factors _ _

end EnumerableSubsets

namespace FiniteGraph

variable (𝒩 : NumeralObject C)

variable (ρ) in
/-- The finite subsets of `N × N`, enumerated by finite lists of pairs. -/
def enumerateCodes : 𝒩.N ⟶ Codes ρ 𝒩 := FinitePower.enumerate ρ 𝒩 𝒩.walk

instance isRegularEpi_enumerateCodes : IsRegularEpi (enumerateCodes ρ 𝒩) := by
  have := 𝒩.isRegularEpi_walk ρ
  exact FinitePower.isRegularEpi_enumerate 𝒩 𝒩.walk

variable (ρ) in
/-- **The enumeration `N ↠ G`**: valid lists give their graph, invalid ones the empty graph. -/
def enumerate : 𝒩.N ⟶ (obj ρ 𝒩).carrier :=
  enumerateCodes ρ 𝒩 ≫ Truth.retraction (isDecidable_functional 𝒩) (empty ρ 𝒩)

instance isRegularEpi_enumerate : IsRegularEpi (enumerate ρ 𝒩) := by
  unfold enumerate
  infer_instance

/-- Inclusion of finite partial graphs is decidable. -/
theorem isDecidable_matrix : Truth.IsDecidable ρ (obj ρ 𝒩).matrix :=
  ((FinitePower.isDecidable_matrix 𝒩 (decidable_eqPair 𝒩)).pull _).of_eq (matrix_eq 𝒩).symm

theorem obj_separated : (obj ρ 𝒩).IsSeparated :=
  OmegaCat.induced_separated (Family.restrict_separated _) _

end FiniteGraph

end EffectiveDomainTheory
