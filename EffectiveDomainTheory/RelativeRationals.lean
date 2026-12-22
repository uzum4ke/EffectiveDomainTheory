import EffectiveDomainTheory.RationalCuts
import EffectiveDomainTheory.RoundedMaps
import EffectiveDomainTheory.FiniteInformation
import EffectiveDomainTheory.IntrinsicModels
import EffectiveDomainTheory.RegisterRealization
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Rounded rational cuts in a relative realizability topos (Example 19.12, Example 44.5)

Example 19.12 works in a relative realizability topos with the rationals `Q`, their usual order,
and `ρ(a, b) ⇔ a < b`. `RationalCuts` proves the example for every `RationalOrder`. This file
constructs that structure in `RT(B, A)` for every relative PCA, and then proves Example 44.5 for
every rational order.

**The rationals of `RT(B, A)`.**

* A code `n` names the triple `((a, b), d)` of its Cantor unpairing and the rational
  `(a − b) / (d + 1)` (`ratDecode`). Every rational has a code (`exists_ratDecode_eq`).
* `rationals p` is the assembly of rationals, and a rational is realized by the numeral of any
  of its codes. Comparison, `x ↦ x ± 1` and the midpoint are computed by tracked arithmetic on
  codes, with no normal form (`ratBits`, `ratHom`, `ratHom₂`).
* `ratEnum : N ↠ Q` is the effective enumeration. It is a cover, so `Q` is overt
  (`ratObject_overt`).
* `ratLe` and `ratLt` are decidable subobjects of `Q × Q`, pulled back from `true ↪ 2`. On
  tracked families over partitioned covers they are the pointwise orders (`factors_ratLe`,
  `factors_ratLt`). A negated comparison is the opposite comparison pointwise
  (`eq_false_of_neg`).
* `ratOrder p : RationalOrder` in `RT(B, A)` with the Rosolini dominance. Strict inequality is
  decidable, hence `Σ`-classified. The axioms are checked on families over partitioned covers.
  Totality is case distinction on the decidable `≤`.

The generic results then hold in `RT(B, A)`: the presentation is searchable, there are no
compact elements and the domain is not algebraic (the global context is not degenerate).
The effective points are the semidecidable inhabited lower cuts, and `δ_a(I)` is the positive test
`a ∈ I` (`ratCuts_example_4_45`).

**Example 44.5**, for every rational order.

* `mem_iff_lowerBound`: the finite information of the basic test `a ∈ I` is a rational lower
  bound witnessed in the cut: some `b ∈ I` with `a < b`. `lowerBound_wayBelow`: the witness gives
  `(−∞, b) ≪ I`, although no element is compact.
* `coordinate_trace`, `coordinate_trace_rounded`: the trace of `δ_a` at the basic point
  `(−∞, b)` is `a < b`. It is rounded: `a < b` exactly when some rational `c` has `a < c < b`
  (`lt_iff_exists_between`).
* `mem_map_iff`, `transport_cut`, `matrixCalculus`: a semidecidable cut is transported by the
  matrix calculus of Theorem 20.1. The image of a cut under an effective map is read from the
  matrix `m_F(b, c) ⇔ c ∈ F((−∞, b))`, and it is again a semidecidable cut.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v w

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality IndexedLogic InternalLogic

/-! ## Example 44.5 for every rational order -/

namespace RationalOrder

section

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω Γ : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}
variable (O : RationalOrder ρ σ)

/-- **Example 44.5.** The finite information of the basic test `a ∈ I` is a rational lower bound
witnessed in the cut: `a ∈ I` exactly when some `b ∈ I` has `a < b`. -/
theorem mem_iff_lowerBound (I : Γ ⟶ O.presentation.rounded.carrier) (a : Γ ⟶ O.Q.carrier) :
    O.presentation.Mem a I ↔ Locally Γ (fun T e => ∃ b : T ⟶ O.Q.carrier,
      O.presentation.Mem b (e ≫ I) ∧ O.lt.Factors (lift (e ≫ a) b)) := by
  rw [O.presentation.mem_iff_rounded I a]
  exact ⟨fun h => h.map fun _ _ ⟨b, hb, hab⟩ => ⟨b, hb, (O.approx_iff ..).mp hab⟩,
    fun h => h.map fun _ _ ⟨b, hb, hab⟩ => ⟨b, hb, (O.approx_iff ..).mpr hab⟩⟩

/-- **Example 44.5.** A witness `b ∈ I` is finite information about `I`, `(−∞, b) ≪ I`, although
the domain has no compact elements (`compactLocus_eq_falsum`). -/
theorem lowerBound_wayBelow {b : Γ ⟶ O.Q.carrier} {I : Γ ⟶ O.presentation.rounded.carrier}
    (h : O.presentation.Mem b I) :
    (Ideal.wayBelow O.presentation.completion).Holds (b ≫ O.presentation.basic.arrow) I :=
  O.presentation.basic_wayBelow h

/-- **Example 44.5.** The coordinate trace: `δ_a((−∞, b))` holds exactly when `a < b`. -/
theorem coordinate_trace (a b : Γ ⟶ O.Q.carrier) :
    Upper.Mem O.presentation.rounded (b ≫ O.presentation.basic.arrow)
        (a ≫ O.presentation.coordinate) ↔ O.lt.Factors (lift a b) := by
  rw [ApproximationPresentation.mem_coordinate, O.mem_basic]

omit [MonoidalClosed C] in
/-- **Example 44.5.** `a < b` exactly when some rational `c` satisfies `a < c < b`. -/
theorem lt_iff_exists_between (a b : Γ ⟶ O.Q.carrier) :
    O.lt.Factors (lift a b) ↔ Locally Γ (fun T e => ∃ c : T ⟶ O.Q.carrier,
      O.lt.Factors (lift (e ≫ a) c) ∧ O.lt.Factors (lift c (e ≫ b))) := by
  refine ⟨O.dense, fun ⟨S, e, he, c, hac, hcb⟩ => ?_⟩
  have h := O.lt_trans hac hcb
  rw [← comp_lift] at h
  exact holds_of_cover e h

/-- **Example 44.5.** The coordinate trace is rounded: `δ_a((−∞, b))` holds exactly when
`δ_a((−∞, c))` holds for some `c < b`. -/
theorem coordinate_trace_rounded (a b : Γ ⟶ O.Q.carrier) :
    Upper.Mem O.presentation.rounded (b ≫ O.presentation.basic.arrow)
        (a ≫ O.presentation.coordinate) ↔ Locally Γ (fun T e => ∃ c : T ⟶ O.Q.carrier,
      Upper.Mem O.presentation.rounded (c ≫ O.presentation.basic.arrow)
        ((e ≫ a) ≫ O.presentation.coordinate) ∧ O.lt.Factors (lift c (e ≫ b))) := by
  rw [O.coordinate_trace, O.lt_iff_exists_between]
  simp only [O.coordinate_trace]

/-- **Example 44.5.** The image of a cut under a Scott-continuous map is read from the matrix
`m_F(b, c) ⇔ c ∈ F((−∞, b))`: `c ∈ F(I)` exactly when `c ∈ m_F(b)` for some `b ∈ I`. -/
theorem mem_map_iff (F : O.presentation.completion ⟶ O.presentation.completion)
    (I : Γ ⟶ O.presentation.rounded.carrier) (c : Γ ⟶ O.Q.carrier) :
    O.presentation.Mem c (I ≫ F.f.arrow) ↔ Locally Γ (fun T e => ∃ b : T ⟶ O.Q.carrier,
      O.presentation.Mem b (e ≫ I) ∧ Ideal.Mem O.Q (e ≫ c)
        (b ≫ (O.presentation.mapKleisli O.presentation F.f).arrow)) := by
  have h := congrArg OmegaFunctor.arrow
    (ApproximationPresentation.incl_extend_mapKleisli (R := O.presentation)
      (S := O.presentation) F)
  simp only [OmegaFunctor.arrow_comp] at h
  change Ideal.Mem O.Q c ((I ≫ F.f.arrow) ≫ O.presentation.locus.arrow) ↔ _
  rw [Category.assoc, ← ApproximationPresentation.incl_arrow, ← h, ← Category.assoc,
    Ideal.mem_extend]
  simp only [ApproximationPresentation.incl_arrow, ApproximationPresentation.Mem, Category.assoc]

/-- **Example 44.5.** An effective map transports semidecidable cuts: the image of a
semidecidable inhabited lower cut is again one. -/
theorem transport_cut (hD : IsDominance ρ σ)
    {F : O.presentation.completion ⟶ O.presentation.completion}
    (hF : O.presentation.IsEffectiveMap O.presentation σ F)
    (I : Γ ⟶ O.presentation.rounded.carrier)
    (hI : Admissible ρ σ (O.presentation.memberFamily I)) :
    O.IsCut (O.presentation.memberFamily (I ≫ F.f.arrow)) ∧
      Admissible ρ σ (O.presentation.memberFamily (I ≫ F.f.arrow)) := by
  refine ⟨O.isCut_memberFamily _, (O.factors_points_iff hD _).mp ?_⟩
  have hp := (O.factors_points_iff hD I).mpr hI
  rw [← Subobject.factorThru_arrow _ _ hp, Category.assoc]
  exact holds_precomp (ApproximationPresentation.points_of_isEffectiveMap
    (R := O.presentation) (S := O.presentation) hD hF) _

/-- **Example 44.5, by Theorem 20.1.** The effective endomaps of the rational-cut domain are given
by the same matrix calculus as in the algebraic examples: rounded `Σ`-classified matrices
`m : Q → Idl(Q)` with `m = r ⋆ m ⋆ r`, where `m_F(b, c) ⇔ c ∈ F((−∞, b))`. -/
abbrev matrixCalculus (hD : IsDominance ρ σ) :
    (O.presentation.effective hD ⟶ O.presentation.effective hD) ≃
      {m : O.presentation.B ⟶ Ideal.obj O.presentation.B //
        O.presentation.IsRoundedArrow O.presentation m ∧
          Admissible ρ σ (Ideal.kleisliMatrix m).relation} :=
  O.presentation.effectiveEquiv O.presentation hD O.isSearchable O.isSearchable

end

end RationalOrder

/-! ## Tracked arithmetic -/

namespace Programs

open EffectiveTopos.Computability

variable {A : Type u} {p : RelativePCA A} {X : Type w} [Named p X] {f g : X → ℕ}

theorem Tracked.add₂ (hf : Tracked p f) (hg : Tracked p g) : Tracked p fun x => f x + g x :=
  Tracked.add.comp (hf.pair hg)

theorem Tracked.mul₂ (hf : Tracked p f) (hg : Tracked p g) : Tracked p fun x => f x * g x :=
  Tracked.mul.comp (hf.pair hg)

theorem Tracked.lt₂ (hf : Tracked p f) (hg : Tracked p g) :
    Tracked p fun x => decide (f x < g x) :=
  Tracked.ltPair.comp (hf.pair hg)

theorem Tracked.succ₁ (hf : Tracked p f) : Tracked p fun x => f x + 1 :=
  Tracked.succ.comp hf

theorem Tracked.natPair₂ (hf : Tracked p f) (hg : Tracked p g) :
    Tracked p fun x => Nat.pair (f x) (g x) :=
  Tracked.natPair.comp (hf.pair hg)

end Programs

/-! ## Rational codes -/

namespace Relative

open EffectiveTopos EffectiveTopos.Computability EffectiveTopos.Realizability
open EffectiveTopos.RealizabilityObject
open Programs

/-- A triple `((a, b), d)`, naming the rational `(a − b) / (d + 1)`. -/
abbrev Triple := (ℕ × ℕ) × ℕ

/-- The triple coded by `n`, by Cantor unpairing. -/
def ratTriple (n : ℕ) : Triple := (Nat.unpair (Nat.unpair n).1, (Nat.unpair n).2)

/-- The code of a triple. -/
def tripleCode (t : Triple) : ℕ := Nat.pair (Nat.pair t.1.1 t.1.2) t.2

@[simp] theorem ratTriple_tripleCode (t : Triple) : ratTriple (tripleCode t) = t := by
  simp [ratTriple, tripleCode]

/-- The rational `(a − b) / (d + 1)` of a triple. -/
def tripleRat (t : Triple) : ℚ := ((t.1.1 : ℚ) - t.1.2) / (t.2 + 1)

/-- The rational named by the code `n`. -/
def ratDecode (n : ℕ) : ℚ := tripleRat (ratTriple n)

theorem ratDecode_tripleCode (t : Triple) : ratDecode (tripleCode t) = tripleRat t := by
  rw [ratDecode, ratTriple_tripleCode]

/-- Every rational has a code. -/
theorem exists_ratDecode_eq (q : ℚ) : ∃ n, ratDecode n = q := by
  refine ⟨tripleCode ((q.num.toNat, (-q.num).toNat), q.den - 1), ?_⟩
  rw [ratDecode_tripleCode, tripleRat]
  have h₁ : ((q.num.toNat : ℚ) - ((-q.num).toNat : ℚ)) = q.num := by
    have := Int.toNat_sub_toNat_neg q.num
    exact_mod_cast this
  have h₂ : (((q.den - 1 : ℕ) : ℚ) + 1) = q.den := by
    rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr q.den_nz), Nat.cast_one, sub_add_cancel]
  simp only
  rw [h₁, h₂, Rat.num_div_den]

/-- `a(d' + 1) + b'(d + 1)`. -/
def crossL (t t' : Triple) : ℕ := t.1.1 * (t'.2 + 1) + t'.1.2 * (t.2 + 1)

/-- `a'(d + 1) + b(d' + 1)`. -/
def crossR (t t' : Triple) : ℕ := t'.1.1 * (t.2 + 1) + t.1.2 * (t'.2 + 1)

theorem cross_sub (t t' : Triple) :
    ((t'.1.1 : ℚ) - t'.1.2) * (t.2 + 1) - ((t.1.1 : ℚ) - t.1.2) * (t'.2 + 1) =
      (crossR t t' : ℚ) - crossL t t' := by
  simp only [crossL, crossR]
  push_cast
  ring

/-- Comparison of rationals by cross multiplication. -/
theorem tripleRat_lt_iff (t t' : Triple) :
    tripleRat t < tripleRat t' ↔ crossL t t' < crossR t t' := by
  rw [tripleRat, tripleRat, div_lt_div_iff₀ (by positivity) (by positivity), ← sub_pos,
    cross_sub, sub_pos, Nat.cast_lt]

theorem tripleRat_le_iff (t t' : Triple) :
    tripleRat t ≤ tripleRat t' ↔ crossL t t' < crossR t t' + 1 := by
  rw [tripleRat, tripleRat, div_le_div_iff₀ (by positivity) (by positivity), ← sub_nonneg,
    cross_sub, sub_nonneg, Nat.cast_le, Nat.lt_succ_iff]

/-- `x − 1` on triples. -/
def predTriple (t : Triple) : Triple := ((t.1.1, t.1.2 + (t.2 + 1)), t.2)

/-- `x + 1` on triples. -/
def succTriple (t : Triple) : Triple := ((t.1.1 + (t.2 + 1), t.1.2), t.2)

/-- `(x + y) / 2` on triples. -/
def midTriple (t t' : Triple) : Triple :=
  ((t.1.1 * (t'.2 + 1) + t'.1.1 * (t.2 + 1), t.1.2 * (t'.2 + 1) + t'.1.2 * (t.2 + 1)),
    2 * (t.2 * t'.2 + t.2 + t'.2) + 1)

theorem tripleRat_predTriple (t : Triple) : tripleRat (predTriple t) = tripleRat t - 1 := by
  simp only [tripleRat, predTriple]
  push_cast
  field_simp
  ring

theorem tripleRat_succTriple (t : Triple) : tripleRat (succTriple t) = tripleRat t + 1 := by
  simp only [tripleRat, succTriple]
  push_cast
  field_simp
  ring

theorem tripleRat_midTriple (t t' : Triple) :
    tripleRat (midTriple t t') = (tripleRat t + tripleRat t') / 2 := by
  simp only [tripleRat, midTriple]
  push_cast
  field_simp
  ring

/-! ### Tracked operations on codes -/

section Codes

variable {A : Type u} {p : RelativePCA A}

variable (p) in
theorem tracked_ratTriple : Tracked p ratTriple :=
  (Tracked.unpair.comp (Tracked.fst.comp Tracked.unpair)).pair (Tracked.snd.comp Tracked.unpair)

variable (p) in
theorem tracked_tripleCode : Tracked p tripleCode :=
  Tracked.natPair₂ (Tracked.natPair₂ (Tracked.fst.comp Tracked.fst)
    (Tracked.snd.comp Tracked.fst)) Tracked.snd

variable (p) in
theorem tracked_crossL : Tracked p fun w : Triple × Triple => crossL w.1 w.2 :=
  Tracked.add₂
    (Tracked.mul₂ (Tracked.fst.comp (Tracked.fst.comp Tracked.fst))
      (Tracked.succ₁ (Tracked.snd.comp Tracked.snd)))
    (Tracked.mul₂ (Tracked.snd.comp (Tracked.fst.comp Tracked.snd))
      (Tracked.succ₁ (Tracked.snd.comp Tracked.fst)))

variable (p) in
theorem tracked_crossR : Tracked p fun w : Triple × Triple => crossR w.1 w.2 :=
  Tracked.add₂
    (Tracked.mul₂ (Tracked.fst.comp (Tracked.fst.comp Tracked.snd))
      (Tracked.succ₁ (Tracked.snd.comp Tracked.fst)))
    (Tracked.mul₂ (Tracked.snd.comp (Tracked.fst.comp Tracked.fst))
      (Tracked.succ₁ (Tracked.snd.comp Tracked.snd)))

variable (p) in
theorem tracked_triples : Tracked p fun z : ℕ × ℕ => (ratTriple z.1, ratTriple z.2) :=
  ((tracked_ratTriple p).comp Tracked.fst).pair ((tracked_ratTriple p).comp Tracked.snd)

/-- Strict comparison, computed on codes. -/
def ltCode (z : ℕ × ℕ) : Bool :=
  decide (crossL (ratTriple z.1) (ratTriple z.2) < crossR (ratTriple z.1) (ratTriple z.2))

/-- Comparison, computed on codes. -/
def leCode (z : ℕ × ℕ) : Bool :=
  decide (crossL (ratTriple z.1) (ratTriple z.2) < crossR (ratTriple z.1) (ratTriple z.2) + 1)

variable (p) in
theorem tracked_ltCode : Tracked p ltCode :=
  ((Tracked.lt₂ (tracked_crossL p) (tracked_crossR p)).comp (tracked_triples p)).congr
    fun _ => rfl

variable (p) in
theorem tracked_leCode : Tracked p leCode :=
  ((Tracked.lt₂ (tracked_crossL p) (Tracked.succ₁ (tracked_crossR p))).comp
    (tracked_triples p)).congr fun _ => rfl

theorem ltCode_eq (n n' : ℕ) : ltCode (n, n') = decide (ratDecode n < ratDecode n') := by
  simp only [ltCode, ratDecode, tripleRat_lt_iff]

theorem leCode_eq (n n' : ℕ) : leCode (n, n') = decide (ratDecode n ≤ ratDecode n') := by
  simp only [leCode, ratDecode, tripleRat_le_iff]

/-- `x − 1`, computed on codes. -/
def predCode (n : ℕ) : ℕ := tripleCode (predTriple (ratTriple n))

/-- `x + 1`, computed on codes. -/
def succCode (n : ℕ) : ℕ := tripleCode (succTriple (ratTriple n))

/-- `(x + y) / 2`, computed on codes. -/
def midCode (z : ℕ × ℕ) : ℕ := tripleCode (midTriple (ratTriple z.1) (ratTriple z.2))

variable (p) in
theorem tracked_predTriple : Tracked p predTriple :=
  ((Tracked.fst.comp Tracked.fst).pair (Tracked.add₂ (Tracked.snd.comp Tracked.fst)
    (Tracked.succ₁ Tracked.snd))).pair Tracked.snd

variable (p) in
theorem tracked_predCode : Tracked p predCode :=
  (((tracked_tripleCode p).comp (tracked_predTriple p)).comp (tracked_ratTriple p)).congr
    fun _ => rfl

variable (p) in
theorem tracked_succTriple : Tracked p succTriple :=
  ((Tracked.add₂ (Tracked.fst.comp Tracked.fst) (Tracked.succ₁ Tracked.snd)).pair
    (Tracked.snd.comp Tracked.fst)).pair Tracked.snd

variable (p) in
theorem tracked_succCode : Tracked p succCode :=
  (((tracked_tripleCode p).comp (tracked_succTriple p)).comp (tracked_ratTriple p)).congr
    fun _ => rfl

variable (p) in
theorem tracked_midTriple : Tracked p fun w : Triple × Triple => midTriple w.1 w.2 :=
  ((Tracked.add₂
      (Tracked.mul₂ (Tracked.fst.comp (Tracked.fst.comp Tracked.fst))
        (Tracked.succ₁ (Tracked.snd.comp Tracked.snd)))
      (Tracked.mul₂ (Tracked.fst.comp (Tracked.fst.comp Tracked.snd))
        (Tracked.succ₁ (Tracked.snd.comp Tracked.fst)))).pair
    (Tracked.add₂
      (Tracked.mul₂ (Tracked.snd.comp (Tracked.fst.comp Tracked.fst))
        (Tracked.succ₁ (Tracked.snd.comp Tracked.snd)))
      (Tracked.mul₂ (Tracked.snd.comp (Tracked.fst.comp Tracked.snd))
        (Tracked.succ₁ (Tracked.snd.comp Tracked.fst))))).pair
    (Tracked.succ₁ (Tracked.mul₂ (Tracked.const (y := (2 : ℕ)) (numeral_mem p 2))
      (Tracked.add₂ (Tracked.add₂
        (Tracked.mul₂ (Tracked.snd.comp Tracked.fst) (Tracked.snd.comp Tracked.snd))
        (Tracked.snd.comp Tracked.fst)) (Tracked.snd.comp Tracked.snd))))

variable (p) in
theorem tracked_midCode : Tracked p midCode :=
  (((tracked_tripleCode p).comp (tracked_midTriple p)).comp (tracked_triples p)).congr
    fun _ => rfl

theorem ratDecode_predCode (n : ℕ) : ratDecode (predCode n) = ratDecode n - 1 := by
  rw [predCode, ratDecode_tripleCode, tripleRat_predTriple, ratDecode]

theorem ratDecode_succCode (n : ℕ) : ratDecode (succCode n) = ratDecode n + 1 := by
  rw [succCode, ratDecode_tripleCode, tripleRat_succTriple, ratDecode]

theorem ratDecode_midCode (n n' : ℕ) :
    ratDecode (midCode (n, n')) = (ratDecode n + ratDecode n') / 2 := by
  rw [midCode, ratDecode_tripleCode, tripleRat_midTriple, ratDecode, ratDecode]

end Codes

/-! ## The assembly of rationals -/

variable {A : Type u} {p : RelativePCA A}

variable (p) in
/-- **The rationals of `RT(B, A)`.** A rational is realized by the numeral of any of its codes. -/
abbrev rationals : Assembly.{u, max u v} p where
  Carrier := ULift.{max u v} ℚ
  realizes a x := ∃ n, a = numeral p n ∧ ratDecode n = x.down
  inhabited x := (exists_ratDecode_eq x.down).elim fun n hn => ⟨numeral p n, n, rfl, hn⟩

/-- The effective enumeration `n ↦ ratDecode n` of the rationals. -/
def ratEnum : numerals.{u, v} p ⟶ rationals.{u, v} p where
  toFun n := ULift.up (ratDecode n.down)
  tracked := ⟨p.identity, RelativePCA.identity_mem, fun a n ha =>
    ⟨a, by simp, n.down, ha, rfl⟩⟩

theorem ratEnum_cover : Assembly.Cover (ratEnum.{u, v} (p := p)) := by
  refine ⟨p.identity, RelativePCA.identity_mem, ?_⟩
  rintro b x ⟨n, rfl, hn⟩
  exact ⟨ULift.up n, numeral p n, ULift.ext hn, by simp, rfl⟩

instance : IsRegularEpi (Assembly.quotientMap (ratEnum.{u, v} (p := p))) := by
  have : IsRegularEpi (ratEnum.{u, v} (p := p)) :=
    Assembly.isRegularEpi_of_cover _ ratEnum_cover
  change IsRegularEpi (Assembly.embedding.map _)
  infer_instance

/-- An operation on rationals computed by a tracked operation on codes. -/
def ratHom (f : ℚ → ℚ) (c : ℕ → ℕ) (hc : Tracked p c)
    (hcf : ∀ n, ratDecode (c n) = f (ratDecode n)) :
    rationals.{u, v} p ⟶ rationals.{u, v} p where
  toFun x := ULift.up (f x.down)
  tracked := by
    obtain ⟨t, ht, k⟩ := hc
    refine ⟨t, ht, ?_⟩
    rintro _ x ⟨n, rfl, hn⟩
    exact ⟨_, Part.eq_some_iff.mp (k n), c n, rfl, by rw [hcf, hn]⟩

/-- A binary operation on rationals computed by a tracked operation on codes. -/
def ratHom₂ (f : ℚ × ℚ → ℚ) (c : ℕ × ℕ → ℕ) (hc : Tracked p c)
    (hcf : ∀ n n', ratDecode (c (n, n')) = f (ratDecode n, ratDecode n')) :
    Assembly.product (rationals.{u, v} p) (rationals.{u, v} p) ⟶ rationals.{u, v} p where
  toFun z := ULift.up (f (z.1.down, z.2.down))
  tracked := by
    obtain ⟨t, ht, k⟩ := hc
    refine ⟨t, ht, ?_⟩
    rintro _ z ⟨_, _, rfl, ⟨n, rfl, hn⟩, ⟨n', rfl, hn'⟩⟩
    exact ⟨_, Part.eq_some_iff.mp (k (n, n')), c (n, n'), rfl, by rw [hcf, hn, hn']⟩

/-- A comparison of rationals computed by a tracked comparison of codes. -/
def ratBits (g : ℚ × ℚ → Bool) (c : ℕ × ℕ → Bool) (hc : Tracked p c)
    (hcg : ∀ n n', c (n, n') = g (ratDecode n, ratDecode n')) :
    Assembly.product (rationals.{u, v} p) (rationals.{u, v} p) ⟶ bits.{u, v} p where
  toFun z := ULift.up (g (z.1.down, z.2.down))
  tracked := by
    obtain ⟨t, ht, k⟩ := hc
    refine ⟨t, ht, ?_⟩
    rintro _ z ⟨_, _, rfl, ⟨n, rfl, hn⟩, ⟨n', rfl, hn'⟩⟩
    refine ⟨_, Part.eq_some_iff.mp (k (n, n')), ?_⟩
    change bit p (c (n, n')) = bit p (g (z.1.down, z.2.down))
    rw [hcg, hn, hn']

/-! ## The object of rationals -/

variable (p) in
/-- The object `Q` of rationals of `RT(B, A)`. -/
abbrev ratObject : RealizabilityObject.{u, max u v} p :=
  Assembly.quotientObject (rationals.{u, v} p)

/-- **`Q` is overt**: it has the effective enumeration `N ↠ Q`. -/
theorem ratObject_overt :
    Overt truthRepresentation (sigmaTruth.{u, v} p) (ratObject.{u, v} p) :=
  Overt.of_cover (Assembly.quotientMap (ratEnum.{u, v} (p := p))) numerals_overt

theorem lift_quotientMap_productComparison {V X Y : Assembly.{u, max u v} p} (f : V ⟶ X)
    (g : V ⟶ Y) :
    lift (Assembly.quotientMap f) (Assembly.quotientMap g) ≫
        (Assembly.productComparisonIso X Y).inv =
      Assembly.quotientMap (Assembly.pairLift f g) := by
  rw [Iso.comp_inv_eq]
  apply CartesianMonoidalCategory.hom_ext
  · rw [lift_fst, Category.assoc, quotientMap_fst_eq, ← quotientMap_comp]
    rfl
  · rw [lift_snd, Category.assoc, quotientMap_snd_eq, ← quotientMap_comp]
    rfl

/-- The true bit holds of a tracked family of bits exactly when every bit is `true`. -/
theorem factors_trueBit_family {W : Assembly.{u, max u v} p} (g : W ⟶ bits.{u, v} p) :
    (trueBit.{u, v} p).Factors (Assembly.quotientMap g) ↔ ∀ w, (g w).down = true := by
  rw [trueBit, Subobject.mk_factors_iff]
  constructor
  · rintro ⟨h, hh⟩ w
    have e : h = Assembly.quotientMap (Assembly.partitionedUnitIsTerminal.from W) :=
      globalOneIsTerminal.hom_ext _ _
    subst e
    have hh' : Assembly.quotientMap (Assembly.partitionedUnitIsTerminal.from W ≫
        Assembly.constPoint _ (bitAssemblyPoint p true)) = Assembly.quotientMap g :=
      (quotientMap_comp _ _).trans hh
    exact (congrArg (fun f : W ⟶ bits.{u, v} p => (f w).down)
      (Assembly.embedding.map_injective hh')).symm
  · intro hw
    refine ⟨Assembly.quotientMap (Assembly.partitionedUnitIsTerminal.from W), ?_⟩
    refine (quotientMap_comp _ (Assembly.constPoint _ (bitAssemblyPoint p true))).symm.trans ?_
    exact congrArg Assembly.quotientMap (Assembly.Hom.ext fun w => ULift.ext (hw w).symm)

section Relations

variable (g : ℚ × ℚ → Bool) (c : ℕ × ℕ → Bool) (hc : Tracked p c)
  (hcg : ∀ n n', c (n, n') = g (ratDecode n, ratDecode n'))

/-- The decidable relation of a tracked comparison. -/
def ratRel : Subobject (ratObject.{u, v} p ⊗ ratObject.{u, v} p) :=
  pull ((Assembly.productComparisonIso _ _).inv ≫ Assembly.quotientMap (ratBits g c hc hcg))
    (trueBit.{u, v} p)

theorem isDecidable_ratRel :
    Truth.IsDecidable truthRepresentation (ratRel.{u, v} g c hc hcg) :=
  isDecidable_trueBit.pull _

/-- On tracked families, the relation is the pointwise comparison. -/
theorem factors_ratRel {W : Assembly.{u, max u v} p} (α β : W ⟶ rationals.{u, v} p) :
    (ratRel g c hc hcg).Factors (lift (Assembly.quotientMap α) (Assembly.quotientMap β)) ↔
      ∀ w, g ((α w).down, (β w).down) = true := by
  rw [ratRel, holds_pull, ← Category.assoc, lift_quotientMap_productComparison,
    ← quotientMap_comp, factors_trueBit_family]
  exact Iff.rfl

/-- A negated comparison fails pointwise. -/
theorem eq_false_of_neg {W : Assembly.{u, max u v} p} (α β : W ⟶ rationals.{u, v} p)
    (h : (Truth.neg truthRepresentation (ratRel g c hc hcg)).Factors
      (lift (Assembly.quotientMap α) (Assembly.quotientMap β))) (w : W) :
    g ((α w).down, (β w).down) = false := by
  let P : W → Prop := fun w => g ((α w).down, (β w).down) = true
  have hd : Truth.Degenerate truthRepresentation
      (Assembly.quotientObject (Assembly.restrict W P)) := by
    refine Truth.degenerate_of_neg (x := Assembly.quotientMap (Assembly.inclusion W P) ≫
      lift (Assembly.quotientMap α) (Assembly.quotientMap β)) (holds_precomp h _) ?_
    rw [comp_lift, ← quotientMap_comp, ← quotientMap_comp, factors_ratRel]
    exact fun w => w.property
  have he := degenerate_quotientObject_iff.mp hd
  cases hw : g ((α w).down, (β w).down)
  · rfl
  · exact (he.false ⟨w, hw⟩).elim

end Relations

variable (p) in
/-- `x ≤ y` on `Q`. -/
def ratLe : Subobject (ratObject.{u, v} p ⊗ ratObject.{u, v} p) :=
  ratRel (fun z => decide (z.1 ≤ z.2)) leCode (tracked_leCode p) leCode_eq

variable (p) in
/-- `x < y` on `Q`. -/
def ratLt : Subobject (ratObject.{u, v} p ⊗ ratObject.{u, v} p) :=
  ratRel (fun z => decide (z.1 < z.2)) ltCode (tracked_ltCode p) ltCode_eq

theorem factors_ratLe {W : Assembly.{u, max u v} p} (α β : W ⟶ rationals.{u, v} p) :
    (ratLe.{u, v} p).Factors (lift (Assembly.quotientMap α) (Assembly.quotientMap β)) ↔
      ∀ w, (α w).down ≤ (β w).down := by
  rw [ratLe, factors_ratRel]
  simp only [decide_eq_true_eq]

theorem factors_ratLt {W : Assembly.{u, max u v} p} (α β : W ⟶ rationals.{u, v} p) :
    (ratLt.{u, v} p).Factors (lift (Assembly.quotientMap α) (Assembly.quotientMap β)) ↔
      ∀ w, (α w).down < (β w).down := by
  rw [ratLt, factors_ratRel]
  simp only [decide_eq_true_eq]

/-- Generalized elements of `Q` are, on a partitioned cover, tracked families of rationals. -/
theorem exists_rat_lifts {T : RealizabilityObject.{u, max u v} p}
    (x y z : T ⟶ ratObject.{u, v} p) :
    ∃ (V : Assembly.{u, max u v} p) (d : Assembly.quotientObject V ⟶ T) (_ : IsRegularEpi d)
      (α β γ : V ⟶ rationals.{u, v} p), Assembly.quotientMap α = d ≫ x ∧
        Assembly.quotientMap β = d ≫ y ∧ Assembly.quotientMap γ = d ≫ z := by
  obtain ⟨V, _, d, hd⟩ := exists_partitioned_cover T
  obtain ⟨α, hα⟩ := Assembly.embedding_full (d ≫ x)
  obtain ⟨β, hβ⟩ := Assembly.embedding_full (d ≫ y)
  obtain ⟨γ, hγ⟩ := Assembly.embedding_full (d ≫ z)
  exact ⟨V, d, hd, α, β, γ, hα, hβ, hγ⟩

variable (p) in
/-- The rationals with their usual order, as an Ω-category of `RT(B, A)`. -/
abbrev ratCat : OmegaCat (truthRepresentation.{u, v} (p := p)) :=
  OmegaCat.ofMatrix (ratLe.{u, v} p)
    (fun T x => by
      obtain ⟨V, d, _, α, -, -, hα, -, -⟩ := exists_rat_lifts x x x
      refine holds_of_cover d ?_
      rw [comp_lift, ← hα, factors_ratLe]
      exact fun _ => le_rfl)
    (fun T x y z hxy hyz => by
      obtain ⟨V, d, _, α, β, γ, hα, hβ, hγ⟩ := exists_rat_lifts x y z
      have k₁ := holds_precomp hxy d
      have k₂ := holds_precomp hyz d
      rw [comp_lift, ← hα, ← hβ, factors_ratLe] at k₁
      rw [comp_lift, ← hβ, ← hγ, factors_ratLe] at k₂
      refine holds_of_cover d ?_
      rw [comp_lift, ← hα, ← hγ, factors_ratLe]
      exact fun w => (k₁ w).trans (k₂ w))

theorem ratCat_relates {T : RealizabilityObject.{u, max u v} p} (x y : T ⟶ ratObject.{u, v} p) :
    (ratCat.{u, v} p).relates x y ↔ (ratLe.{u, v} p).Factors (lift x y) := by
  change (ratCat.{u, v} p).matrix.Factors _ ↔ _
  rw [OmegaCat.matrix_ofMatrix]

/-- The rational `0` as a global element. -/
def ratZeroPoint : (rationals.{u, v} p).Point :=
  ⟨ULift.up 0, numeral p (tripleCode ((0, 0), 0)), numeral_mem p _, _, rfl, by
    rw [ratDecode_tripleCode, tripleRat]
    norm_num⟩

variable (p) in
/-- **Example 19.12 in a relative realizability topos.** The rationals of `RT(B, A)`, with their
usual order, satisfy the hypotheses of Example 19.12 for the Rosolini dominance. -/
def ratOrder : RationalOrder truthRepresentation.{u, v} (sigmaTruth.{u, v} p) where
  Q := ratCat.{u, v} p
  lt := ratLt.{u, v} p
  le_of_lt {_ a b} h := by
    rw [ratCat_relates]
    obtain ⟨V, d, _, α, β, -, hα, hβ, -⟩ := exists_rat_lifts a b a
    have k := holds_precomp h d
    rw [comp_lift, ← hα, ← hβ, factors_ratLt] at k
    refine holds_of_cover d ?_
    rw [comp_lift, ← hα, ← hβ, factors_ratLe]
    exact fun w => (k w).le
  lt_of_le_of_lt {_ a b c} h h' := by
    rw [ratCat_relates] at h
    obtain ⟨V, d, _, α, β, γ, hα, hβ, hγ⟩ := exists_rat_lifts a b c
    have k := holds_precomp h d
    have k' := holds_precomp h' d
    rw [comp_lift, ← hα, ← hβ, factors_ratLe] at k
    rw [comp_lift, ← hβ, ← hγ, factors_ratLt] at k'
    refine holds_of_cover d ?_
    rw [comp_lift, ← hα, ← hγ, factors_ratLt]
    exact fun w => lt_of_le_of_lt (k w) (k' w)
  lt_of_lt_of_le {_ a b c} h h' := by
    rw [ratCat_relates] at h'
    obtain ⟨V, d, _, α, β, γ, hα, hβ, hγ⟩ := exists_rat_lifts a b c
    have k := holds_precomp h d
    have k' := holds_precomp h' d
    rw [comp_lift, ← hα, ← hβ, factors_ratLt] at k
    rw [comp_lift, ← hβ, ← hγ, factors_ratLe] at k'
    refine holds_of_cover d ?_
    rw [comp_lift, ← hα, ← hγ, factors_ratLt]
    exact fun w => lt_of_lt_of_le (k w) (k' w)
  irrefl {_} a h := by
    obtain ⟨V, d, _, α, -, -, hα, -, -⟩ := exists_rat_lifts a a a
    have k := holds_precomp h d
    rw [comp_lift, ← hα, factors_ratLt] at k
    exact Truth.Degenerate.of_cover d
      (degenerate_quotientObject_iff.mpr ⟨fun w => lt_irrefl _ (k w)⟩)
  total {Γ} a b P h₁ h₂ := by
    refine (isDecidable_ratRel (fun z => decide (z.1 ≤ z.2)) leCode (tracked_leCode p)
      leCode_eq).by_cases (lift a b) (R := P) (w := 𝟙 Γ)
      (fun S e he => ?_) (fun S e he => ?_)
    · rw [Category.comp_id]
      exact h₁ e ((ratCat_relates _ _).mpr (by rwa [comp_lift] at he))
    · rw [Category.comp_id]
      refine h₂ e ((ratCat_relates _ _).mpr ?_)
      obtain ⟨V, d, _, α, β, -, hα, hβ, -⟩ := exists_rat_lifts (e ≫ a) (e ≫ b) (e ≫ a)
      have k := holds_precomp he d
      rw [comp_lift, comp_lift, ← hα, ← hβ] at k
      refine holds_of_cover d ?_
      rw [comp_lift, ← hβ, ← hα, factors_ratLe]
      intro w
      have := eq_false_of_neg (fun z => decide (z.1 ≤ z.2)) leCode (tracked_leCode p)
        leCode_eq α β k w
      simp only [decide_eq_false_iff_not, not_le] at this
      exact this.le
  exists_lt {_} b := by
    obtain ⟨V, d, hd, α, -, -, hα, -, -⟩ := exists_rat_lifts b b b
    refine ⟨_, d, hd, Assembly.quotientMap (α ≫ ratHom (fun x => x - 1) predCode
      (tracked_predCode p) ratDecode_predCode), ?_⟩
    rw [← hα, factors_ratLt]
    exact fun w => sub_one_lt _
  exists_gt {_} a := by
    obtain ⟨V, d, hd, α, -, -, hα, -, -⟩ := exists_rat_lifts a a a
    refine ⟨_, d, hd, Assembly.quotientMap (α ≫ ratHom (fun x => x + 1) succCode
      (tracked_succCode p) ratDecode_succCode), ?_⟩
    rw [← hα, factors_ratLt]
    exact fun w => lt_add_one _
  dense {_ a b} h := by
    obtain ⟨V, d, hd, α, β, -, hα, hβ, -⟩ := exists_rat_lifts a b a
    have k := holds_precomp h d
    rw [comp_lift, ← hα, ← hβ, factors_ratLt] at k
    refine ⟨_, d, hd, Assembly.quotientMap (Assembly.pairLift α β ≫
      ratHom₂ (fun z => (z.1 + z.2) / 2) midCode (tracked_midCode p) ratDecode_midCode), ?_, ?_⟩
    · rw [← hα, factors_ratLt]
      exact fun w => left_lt_add_div_two.mpr (k w)
    · rw [← hβ, factors_ratLt]
      exact fun w => add_div_two_lt_right.mpr (k w)
  overt := ratObject_overt
  classified := Truth.IsDecidable.admissible rosoliniDominance bot_mem_sigma
    (isDecidable_ratRel (fun z => decide (z.1 < z.2)) ltCode (tracked_ltCode p) ltCode_eq)
  zero := globalOneIsTerminal.from _ ≫
    Assembly.quotientMap (Assembly.constPoint _ (ratZeroPoint.{u, v} (p := p)))

/-- On tracked families, strict inequality of `ratOrder` is the pointwise order. -/
theorem ratOrder_lt {W : Assembly.{u, max u v} p} (α β : W ⟶ rationals.{u, v} p) :
    (ratOrder.{u, v} p).lt.Factors (lift (Assembly.quotientMap α) (Assembly.quotientMap β)) ↔
      ∀ w, (α w).down < (β w).down :=
  factors_ratLt α β

/-- **Example 19.12 in `RT(B, A)`.** The rational-cut domain is a searchable presentation and has
no compact elements. It is not algebraic. Its effective points are the semidecidable inhabited
lower cuts, and `δ_a(I)` is the positive test that the cut contains `a`. -/
theorem ratCuts_example_4_45 :
    (ratOrder.{u, v} p).presentation.IsSearchable (sigmaTruth.{u, v} p) ∧
      Ideal.compactLocus (ratOrder.{u, v} p).presentation.completion =
        Truth.falsum truthRepresentation _ ∧
      ¬ Ideal.IsAlgebraic (ratOrder.{u, v} p).presentation.completion ∧
      (∀ {Γ : RealizabilityObject.{u, max u v} p}
          (F : Subobject ((ratOrder.{u, v} p).Q.carrier ⊗ Γ)),
        (∃ I : Γ ⟶ (ratOrder.{u, v} p).presentation.rounded.carrier,
            (Points.points (sigmaTruth.{u, v} p) (ratOrder.{u, v} p).presentation.rounded
              ((ratOrder.{u, v} p).presentation.obs (sigmaTruth.{u, v} p))).Factors I ∧
            (ratOrder.{u, v} p).presentation.memberFamily I = F) ↔
          (ratOrder.{u, v} p).IsCut F ∧
            Admissible truthRepresentation (sigmaTruth.{u, v} p) F) ∧
      ∀ {Γ : RealizabilityObject.{u, max u v} p} (a : Γ ⟶ (ratOrder.{u, v} p).Q.carrier),
        ((ratOrder.{u, v} p).presentation.obs (sigmaTruth.{u, v} p)).Factors
            (a ≫ (ratOrder.{u, v} p).presentation.coordinate) ∧
          ∀ I : Γ ⟶ (ratOrder.{u, v} p).presentation.rounded.carrier,
            (Upper.Mem (ratOrder.{u, v} p).presentation.rounded I
                (a ≫ (ratOrder.{u, v} p).presentation.coordinate) ↔
              (ratOrder.{u, v} p).presentation.Mem a I) :=
  ⟨(ratOrder p).isSearchable, (ratOrder p).compactLocus_eq_falsum,
    (ratOrder p).not_isAlgebraic (not_degenerate_unit.{u, v} p),
    fun F => (ratOrder p).exists_point_iff_isCut rosoliniDominance F,
    fun a => (ratOrder p).coordinate_obs a⟩

end Relative

end EffectiveDomainTheory
