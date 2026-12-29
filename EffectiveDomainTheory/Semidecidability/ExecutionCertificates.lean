import EffectiveDomainTheory.Programs.NumericalNames
import EffectiveDomainTheory.Programs.NumericalSubsets

/-!
# Finite execution certificates (Theorem 4.16)

§4, *Finite execution certificates*: "For the register-program syntax of §3.1, let `Run` be the
decidable subset of `N` coding finite lists of configurations. Define `V(e, x, y, t) = 1` when `t`
parses as a run of program `e`, its first configuration is the prescribed input `x`, each
consecutive pair obeys the one-step rule, and its final configuration halts with output `y`.
Invalid encodings are rejected. Parsing, bounded list traversal, and the one-step rule are
primitive recursive, so `V : N⁴ → 2` is a total morphism in `Eff`. It checks a supplied finite
execution; it does not decide whether an arbitrary program eventually halts."

Theorem 4.16 (Operational certificates and exact execution support): The accepted-run family
`Cert(e, x, y) = {t : N | V(e, x, y, t) = 1}` has the exact support
`∃t V(e, x, y, t) = 1 ⟺ φ_e(x) = y`. Its existential support over `y, t` is the `Σ`-classified
domain of universal evaluation. *Proof.* "An accepted list is a computation of the deterministic
register interpreter, by induction on its length. Conversely a halting computation has a finite
list of successive configurations, which the checker accepts. Coding this list and decoding a
bounded simulation witness give computable translations between these witnesses and those of
(3.1). Pair `y` and `t` to obtain a binary stream whose `⟨y, t⟩`th bit is `V(e, x, y, t)`. Its
finite-hit image is precisely the evaluation domain, uniformly in `e, x`."

## The verifier (`Registers`)

Every number codes a finite list of numbers (`decodeList` is a bijection), and every number codes a
configuration `⟨pc, r⟩` of the program with the register list coded by `r`
(`RegisterRecursion`). So `Run` is the whole of `N`, and parsing never fails; the empty list is
rejected.

* `AcceptedRun o e x y l`: `e` is a valid program code, `l` is nonempty, its first configuration is
  the coded initial configuration on `x`, every nonfinal configuration is running and is followed
  by its one step on codes (`nextC`), and the final configuration has halted with output `y`.
* `V o e x y t`: the test on codes, a sum of the validity test, the first-configuration test and two
  bounded traversals of the list. `V_eq_one_iff`: **`V = 1` exactly on accepted runs**.
  `primrec_V`: **`V` is primitive recursive.**
* `stepsC_of_accepted`: **an accepted list is the computation of the interpreter**, by induction on
  its length. `T_stageOfRun`: **counting the transitions** of an accepted run gives a witness of
  (3.1); `stageOfRun` is primitive recursive (`primrec_stageOfRun`).
* `runOfStage`: **the run kept up to the first halt** below a stage; `V_runOfStage`: it is
  accepted for every witness of (3.1). It is primitive recursive (`primrec_runOfStage`).
* `exists_V_iff`: **exact support**, `∃t V(e, x, y, t) = 1 ⟺ φ_e(x) = y`; `exists_V_iff_dom`:
  `∃y t V(e, x, y, t) = 1 ⟺ φ_e(x)↓`.

## In `RT(p)` (`Relative`)

For a register realization `R : RegisterRealization p o`, in the variables `((x, y), (e, t))`:

* `certMap R : (N × N) × (N × N) ⟶ 2`: **`V` as a total morphism**, the quotient of a tracked map
  of assemblies; `certFamily R`, the accepted-run family `Cert`, is decidable
  (`isDecidable_certFamily`).
* `existsOn_certFamily`: **exact support**, `∃t Cert(e, x, y)(t)` is the universal family
  `{((x, y), e) | φ_e(x) = y}`. Certificates are found from halting stages (`exists_haltingStage`)
  by the tracked translation `runOfStage`.
* `existsOn_certFamily_pair`: **the existential support over `(y, t)` is the domain of universal
  evaluation** `{(x, e) | φ_e(x)↓}`, which is `Σ`-classified
  (`semidecidable_existsOn_certFamily_pair`).
* `certStreams R`: the streams whose `⟨y, t⟩`th bit is `V(e, x, y, t)`;
  `certDomain_eq_domFamily`: **their finite-hit image is precisely the evaluation domain, uniformly
  in `(x, e)`**.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe v

namespace EffectiveDomainTheory.Registers

open Oracle (fstN sndN fstN_pair sndN_pair PrimrecIn)

variable {o : Syntax} {e x y s t : ℕ}

/-! ## The verifier -/

/-- The output register of a coded configuration. -/
def outputC (c : ℕ) : ℕ := get (sndN c) 0

/-- **An accepted run** of the program code `e` on input `x` with output `y`: a nonempty list of
coded configurations starting at the input, following the one-step rule while running, and ending
in a halted configuration with output `y`. Invalid program codes have no accepted runs. -/
structure AcceptedRun (o : Syntax) (e x y : ℕ) (l : List ℕ) : Prop where
  valid : ∃ P, ofCode? o e = some P
  ne_nil : l ≠ []
  first : l.getD 0 0 = initC x
  step : ∀ i, i + 1 < l.length →
    haltedC e (l.getD i 0) ≠ 0 ∧ l.getD (i + 1) 0 = nextC o.oracle e (l.getD i 0)
  last : haltedC e (l.getD (l.length - 1) 0) = 0 ∧ outputC (l.getD (l.length - 1) 0) = y

/-- The test of position `j` of the coded list `t` against its successor: `0` when `j` is the last
position, or when the configuration at `j` is running and is followed by its one step. -/
def stepTest (Z : Set ℕ) (e t j : ℕ) : ℕ :=
  if drop t (j + 1) = 0 then 0
  else if haltedC e (get t j) = 0 then 1
  else if get t (j + 1) = nextC Z e (get t j) then 0 else 1

/-- The test of the final position: `0` unless `j` is the last position of `t`, where the
configuration must have halted with output `y`. -/
def lastTest (e y t j : ℕ) : ℕ :=
  if drop t j = 0 then 0
  else if drop t (j + 1) = 0 then
    (if haltedC e (get t j) = 0 then (if outputC (get t j) = y then 0 else 1) else 1)
  else 0

/-- **The run verifier** `V(e, x, y, t)`: `1` when `t` codes an accepted run of `e` on `x` with
output `y`, and `0` otherwise. -/
def V (o : Syntax) (e x y t : ℕ) : ℕ :=
  if validC o e + (if t = 0 then 1 else if head t = initC x then 0 else 1) +
      (if ∀ j < t, stepTest o.oracle e t j = 0 then 0 else 1) +
      (if ∀ j < t, lastTest e y t j = 0 then 0 else 1) = 0 then 1 else 0

theorem V_le_one (o : Syntax) (e x y t : ℕ) : V o e x y t ≤ 1 := by
  unfold V
  split_ifs <;> omega

theorem listCode_eq_zero_iff (l : List ℕ) : listCode l = 0 ↔ l = [] := by
  cases l with
  | nil => simp [listCode]
  | cons a l => simp [listCode, cons_ne_zero]

theorem head_listCode (l : List ℕ) : head (listCode l) = l.getD 0 0 := by
  rw [← get_listCode l 0]
  rfl

private theorem ite_zero_one {q : Prop} [Decidable q] : (if q then 0 else 1) = 0 ↔ q := by
  split_ifs with h <;> simp [h]

private theorem stepTest_iff (Z : Set ℕ) (e : ℕ) (l : List ℕ) :
    (∀ j < listCode l, stepTest Z e (listCode l) j = 0) ↔ ∀ i, i + 1 < l.length →
      haltedC e (l.getD i 0) ≠ 0 ∧ l.getD (i + 1) 0 = nextC Z e (l.getD i 0) := by
  have hl := le_listCode l
  constructor
  · intro h i hi
    have k := h i (by omega)
    simp only [stepTest, get_listCode] at k
    rw [ite_eq_right (by rw [drop_eq_zero_iff]; omega)] at k
    by_cases h1 : haltedC e (l.getD i 0) = 0
    · rw [ite_eq_left h1] at k
      exact absurd k one_ne_zero
    · rw [ite_eq_right h1] at k
      refine ⟨h1, ?_⟩
      by_contra h2
      rw [ite_eq_right h2] at k
      exact one_ne_zero k
  · intro h j _
    simp only [stepTest, get_listCode]
    by_cases hj : l.length ≤ j + 1
    · rw [ite_eq_left ((drop_eq_zero_iff l _).mpr hj)]
    · rw [ite_eq_right (by rw [drop_eq_zero_iff]; exact hj)]
      obtain ⟨h1, h2⟩ := h j (by omega)
      rw [ite_eq_right h1, ite_eq_left h2]

private theorem lastTest_iff (e y : ℕ) (l : List ℕ) :
    (∀ j < listCode l, lastTest e y (listCode l) j = 0) ↔ (l ≠ [] →
      haltedC e (l.getD (l.length - 1) 0) = 0 ∧ outputC (l.getD (l.length - 1) 0) = y) := by
  have hl := le_listCode l
  constructor
  · intro h hne
    have hpos := List.length_pos_of_ne_nil hne
    have k := h (l.length - 1) (by omega)
    simp only [lastTest, get_listCode] at k
    rw [ite_eq_right (by rw [drop_eq_zero_iff]; omega),
      ite_eq_left ((drop_eq_zero_iff l _).mpr (by omega))] at k
    by_cases h1 : haltedC e (l.getD (l.length - 1) 0) = 0
    · rw [ite_eq_left h1] at k
      refine ⟨h1, ?_⟩
      by_contra h2
      rw [ite_eq_right h2] at k
      exact one_ne_zero k
    · rw [ite_eq_right h1] at k
      exact absurd k one_ne_zero
  · intro h j _
    simp only [lastTest, get_listCode]
    by_cases h1 : l.length ≤ j
    · rw [ite_eq_left ((drop_eq_zero_iff l j).mpr h1)]
    · rw [ite_eq_right (by rw [drop_eq_zero_iff]; exact h1)]
      by_cases h2 : l.length ≤ j + 1
      · rw [ite_eq_left ((drop_eq_zero_iff l _).mpr h2)]
        have hj : j = l.length - 1 := by omega
        have hne : l ≠ [] := fun h' => by simp [h'] at h1
        obtain ⟨k1, k2⟩ := h hne
        rw [hj, ite_eq_left k1, ite_eq_left k2]
      · rw [ite_eq_right (by rw [drop_eq_zero_iff]; exact h2)]

/-- **`V = 1` exactly on accepted runs.** -/
theorem V_eq_one_iff (o : Syntax) (e x y t : ℕ) :
    V o e x y t = 1 ↔ AcceptedRun o e x y (decodeList t) := by
  have key : V o e x y t = 1 ↔
      validC o e + (if t = 0 then 1 else if head t = initC x then 0 else 1) +
        (if ∀ j < t, stepTest o.oracle e t j = 0 then 0 else 1) +
        (if ∀ j < t, lastTest e y t j = 0 then 0 else 1) = 0 := by
    unfold V
    split_ifs <;> simp_all
  rw [key, Nat.add_eq_zero_iff, Nat.add_eq_zero_iff, Nat.add_eq_zero_iff, ite_zero_one,
    ite_zero_one, validC_eq_zero_iff]
  obtain ⟨l, rfl⟩ : ∃ l, t = listCode l := ⟨decodeList t, (listCode_decodeList t).symm⟩
  rw [decodeList_listCode, stepTest_iff, lastTest_iff, head_listCode]
  have hb : (if listCode l = 0 then 1 else if l.getD 0 0 = initC x then 0 else 1) = 0 ↔
      l ≠ [] ∧ l.getD 0 0 = initC x := by
    by_cases h : l = []
    · simp [h, listCode]
    · rw [ite_eq_right (by rwa [listCode_eq_zero_iff]), ite_zero_one]
      exact ⟨fun k => ⟨h, k⟩, fun k => k.2⟩
  rw [hb]
  constructor
  · rintro ⟨⟨⟨hv, hne, hf⟩, hst⟩, hla⟩
    exact ⟨hv, hne, hf, hst, hla hne⟩
  · rintro ⟨hv, hne, hf, hst, hla⟩
    exact ⟨⟨⟨hv, hne, hf⟩, hst⟩, fun _ => hla⟩

/-! ## `V` is primitive recursive -/

section Primrec

variable {Z : Set ℕ}

theorem primrec_outputC {f : ℕ → ℕ} (hf : PrimrecIn Z f) : PrimrecIn Z fun n => outputC (f n) :=
  primrec_get hf.snd (.const 0)

/-- The step test at `⟨⟨e, ⟨x, ⟨y, t⟩⟩⟩, j⟩`. -/
theorem primrec_stepTest : PrimrecIn Z fun m =>
    stepTest Z (fstN (fstN m)) (sndN (sndN (sndN (fstN m)))) (sndN m) := by
  have hT : PrimrecIn Z fun m => sndN (sndN (sndN (fstN m))) := PrimrecIn.left.snd.snd.snd
  have hc := primrec_get hT .right
  refine (PrimrecIn.ite_eq (primrec_drop hT PrimrecIn.right.succ') (.const 0) (.const 0)
    (PrimrecIn.ite_eq (primrec_haltedC.comp (PrimrecIn.pair PrimrecIn.left.fst hc)) (.const 0)
      (.const 1) (PrimrecIn.ite_eq (primrec_get hT PrimrecIn.right.succ')
        (primrec_nextC.comp (PrimrecIn.pair PrimrecIn.left.fst hc)) (.const 0)
        (.const 1)))).of_eq fun m => ?_
  simp only [stepTest, fstN_pair, sndN_pair]

/-- The final test at `⟨⟨e, ⟨x, ⟨y, t⟩⟩⟩, j⟩`. -/
theorem primrec_lastTest : PrimrecIn Z fun m =>
    lastTest (fstN (fstN m)) (fstN (sndN (sndN (fstN m)))) (sndN (sndN (sndN (fstN m))))
      (sndN m) := by
  have hT : PrimrecIn Z fun m => sndN (sndN (sndN (fstN m))) := PrimrecIn.left.snd.snd.snd
  have hc := primrec_get hT .right
  refine (PrimrecIn.ite_eq (primrec_drop hT .right) (.const 0) (.const 0)
    (PrimrecIn.ite_eq (primrec_drop hT PrimrecIn.right.succ') (.const 0)
      (PrimrecIn.ite_eq (primrec_haltedC.comp (PrimrecIn.pair PrimrecIn.left.fst hc)) (.const 0)
        (PrimrecIn.ite_eq (primrec_outputC hc) PrimrecIn.left.snd.snd.fst (.const 0) (.const 1))
        (.const 1)) (.const 0))).of_eq fun m => ?_
  simp only [lastTest, fstN_pair, sndN_pair]

end Primrec

/-- **The verifier is primitive recursive.** The argument is `⟨e, ⟨x, ⟨y, t⟩⟩⟩`. -/
theorem primrec_V (o : Syntax) : PrimrecIn o.oracle fun w =>
    V o (fstN w) (fstN (sndN w)) (fstN (sndN (sndN w))) (sndN (sndN (sndN w))) := by
  have hT : PrimrecIn o.oracle fun w => sndN (sndN (sndN w)) := PrimrecIn.right.snd.snd
  have hhead := PrimrecIn.ite_eq hT (.const 0) (.const 1)
    (PrimrecIn.ite_eq (primrec_head hT) (primrec_initC PrimrecIn.right.fst) (.const 0) (.const 1))
  have hsum := PrimrecIn.add (PrimrecIn.add (PrimrecIn.add ((primrec_validC o).comp .left) hhead)
    (PrimrecIn.ball primrec_stepTest hT)) (PrimrecIn.ball primrec_lastTest hT)
  refine (PrimrecIn.ite_eq hsum (.const 0) (.const 1) (.const 0)).of_eq fun w => ?_
  simp only [V, fstN_pair, sndN_pair]

/-! ## From accepted runs to stages: counting transitions -/

/-- **An accepted list is the computation of the interpreter**, by induction on its length. -/
theorem stepsC_of_accepted {l : List ℕ} (h : AcceptedRun o e x y l) :
    ∀ i < l.length, l.getD i 0 = stepsC o.oracle e i (initC x)
  | 0, _ => h.first
  | i + 1, hi => by
    rw [(h.step i hi).2, stepsC_of_accepted h i (by omega)]
    simp only [stepsC, Function.iterate_succ_apply']

/-- **Counting transitions**: an accepted run of length `L + 1` witnesses `T(e, x, L, y)`. -/
theorem T_of_accepted {l : List ℕ} (h : AcceptedRun o e x y l) :
    T o e x (l.length - 1) y := by
  have hpos := List.length_pos_of_ne_nil h.ne_nil
  have hl := stepsC_of_accepted h (l.length - 1) (by omega)
  rw [T_iff, haltsC, ite_eq_left ((validC_eq_zero_iff o e).mpr h.valid), outC, ← hl]
  exact h.last

/-- The number of transitions of a coded run. -/
def stageOfRun (t : ℕ) : ℕ := (decodeList t).length - 1

theorem T_stageOfRun (h : V o e x y t = 1) : T o e x (stageOfRun t) y :=
  T_of_accepted ((V_eq_one_iff o e x y t).mp h)

theorem length_decodeList_eq_rec (t : ℕ) :
    Nat.rec (motive := fun _ => ℕ) 0 (fun j a => a + if drop t j = 0 then 0 else 1) t =
      (decodeList t).length := by
  have hd : ∀ j, drop t j = 0 ↔ (decodeList t).length ≤ j := fun j => by
    simpa using drop_eq_zero_iff (decodeList t) j
  have key : ∀ k, Nat.rec (motive := fun _ => ℕ) 0
      (fun j a => a + if drop t j = 0 then 0 else 1) k = min k (decodeList t).length := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      change Nat.rec (motive := fun _ => ℕ) 0 _ k + _ = _
      rw [ih]
      by_cases hk : (decodeList t).length ≤ k
      · rw [ite_eq_left ((hd k).mpr hk)]
        omega
      · rw [ite_eq_right (fun h => hk ((hd k).mp h))]
        omega
  rw [key, min_eq_right (length_decodeList_le t)]

/-- **The translation from runs to stages is primitive recursive.** -/
theorem primrec_stageOfRun (Z : Set ℕ) : PrimrecIn Z stageOfRun := by
  have hg : PrimrecIn Z fun m => sndN (sndN m) +
      if drop (fstN m) (fstN (sndN m)) = 0 then 0 else 1 :=
    PrimrecIn.add PrimrecIn.right.snd
      (PrimrecIn.ite_eq (primrec_drop .left PrimrecIn.right.fst) (.const 0) (.const 0) (.const 1))
  refine (PrimrecIn.sub (PrimrecIn.iter (.const 0) hg .id) (.const 1)).of_eq fun t => ?_
  simp only [fstN_pair, sndN_pair]
  rw [length_decodeList_eq_rec]
  rfl

/-! ## From stages to accepted runs: keeping the prefix up to the first halt -/

theorem haltsC_mono {i j : ℕ} (h : haltsC o e x i = 0) (hij : i ≤ j) : haltsC o e x j = 0 :=
  ((T_iff o e x j _).mp (((T_iff o e x i _).mpr ⟨h, rfl⟩).mono hij)).1

/-- The number of stages below `s` at which the run of `e` on `x` has not halted: the first
halting stage, when there is one below `s`. -/
def haltCount (o : Syntax) (e x : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => haltCount o e x i + if haltsC o e x i = 0 then 0 else 1

theorem haltCount_eq {s₀ : ℕ} (hmin : ∀ i < s₀, haltsC o e x i ≠ 0) (h₀ : haltsC o e x s₀ = 0) :
    ∀ k, haltCount o e x k = min k s₀
  | 0 => by simp [haltCount]
  | k + 1 => by
    rw [haltCount, haltCount_eq hmin h₀ k]
    by_cases hk : k < s₀
    · rw [ite_eq_right (hmin k hk)]
      omega
    · rw [ite_eq_left (haltsC_mono h₀ (by omega))]
      omega

/-- The coded list of configurations `[c₀, …, cₙ]` of the run of `e` on `x`. -/
def prefixCode (o : Syntax) (e x n : ℕ) : ℕ :=
  listCode ((List.range (n + 1)).map fun i => stepsC o.oracle e i (initC x))

/-- **The run kept up to the first halt** below the stage `s`. -/
def runOfStage (o : Syntax) (e x s : ℕ) : ℕ := prefixCode o e x (haltCount o e x s)

theorem getD_map_range (f : ℕ → ℕ) {n i : ℕ} (h : i < n) :
    ((List.range n).map f).getD i 0 = f i := by
  simp [List.getD_eq_getElem?_getD, h]

/-- The prefix up to a halting stage, before which the run is running, is accepted. -/
theorem accepted_prefix {n : ℕ} (hT : T o e x n y) (hrun : ∀ i < n, haltsC o e x i ≠ 0) :
    AcceptedRun o e x y ((List.range (n + 1)).map fun i => stepsC o.oracle e i (initC x)) := by
  have hTn := (T_iff o e x n y).mp hT
  obtain ⟨P, hP, -⟩ := hT
  have hv : validC o e = 0 := (validC_eq_zero_iff o e).mpr ⟨P, hP⟩
  refine ⟨⟨P, hP⟩, by simp, ?_, fun i hi => ?_, ?_⟩
  · rw [getD_map_range _ (by omega)]
    rfl
  · simp only [List.length_map, List.length_range] at hi
    rw [getD_map_range _ (by omega), getD_map_range _ hi]
    refine ⟨?_, by simp only [stepsC, Function.iterate_succ_apply']⟩
    have k := hrun i (by omega)
    rwa [haltsC, ite_eq_left hv] at k
  · simp only [List.length_map, List.length_range, Nat.add_sub_cancel]
    rw [getD_map_range _ (by omega)]
    obtain ⟨h1, h2⟩ := hTn
    rw [haltsC, ite_eq_left hv] at h1
    exact ⟨h1, h2⟩

/-- **A halting computation has a finite list of successive configurations, which the checker
accepts**: the run kept up to the first halt. -/
theorem accepted_runOfStage (hT : T o e x s y) :
    AcceptedRun o e x y (decodeList (runOfStage o e x s)) := by
  classical
  have hex : ∃ i, haltsC o e x i = 0 := ⟨s, ((T_iff o e x s y).mp hT).1⟩
  have h₀ : haltsC o e x (Nat.find hex) = 0 := Nat.find_spec hex
  have hmin : ∀ i < Nat.find hex, haltsC o e x i ≠ 0 := fun i hi => Nat.find_min hex hi
  have hle : Nat.find hex ≤ s := Nat.find_min' hex ((T_iff o e x s y).mp hT).1
  have hc : haltCount o e x s = Nat.find hex := by
    rw [haltCount_eq hmin h₀ s]
    exact min_eq_right hle
  have hT₀ : T o e x (Nat.find hex) y := by
    have k : T o e x (Nat.find hex) (outC o e x (Nat.find hex)) := (T_iff ..).mpr ⟨h₀, rfl⟩
    rwa [k.det hT] at k
  rw [runOfStage, hc, prefixCode, decodeList_listCode]
  exact accepted_prefix hT₀ hmin

theorem V_runOfStage (hT : T o e x s y) : V o e x y (runOfStage o e x s) = 1 :=
  (V_eq_one_iff o e x y _).mpr (accepted_runOfStage hT)

theorem prefixCode_rec (c : ℕ → ℕ) (n : ℕ) : ∀ k ≤ n + 1,
    Nat.rec (motive := fun _ => ℕ) 0 (fun i a => cons (c (n - i)) a) k =
      listCode ((List.range' (n + 1 - k) k).map c)
  | 0, _ => by simp [listCode]
  | k + 1, hk => by
    change cons (c (n - k)) (Nat.rec (motive := fun _ => ℕ) 0 _ k) = _
    rw [prefixCode_rec c n k (by omega), show n + 1 - (k + 1) = n - k by omega, List.range'_succ,
      show n - k + 1 = n + 1 - k by omega]
    rfl

theorem primrec_haltCount (o : Syntax) :
    PrimrecIn o.oracle fun w => haltCount o (fstN w) (fstN (sndN w)) (sndN (sndN w)) := by
  have hg := PrimrecIn.add (Z := o.oracle) PrimrecIn.right.snd
    (PrimrecIn.ite_eq ((primrec_haltsC o).comp (PrimrecIn.pair PrimrecIn.left.fst
      (PrimrecIn.pair PrimrecIn.left.snd.fst PrimrecIn.right.fst))) (.const 0) (.const 0)
      (.const 1))
  refine (PrimrecIn.iter (.const 0) hg PrimrecIn.right.snd).of_eq fun w => ?_
  simp only [fstN_pair, sndN_pair]
  generalize sndN (sndN w) = k
  induction k with
  | zero => rfl
  | succ k ih => rw [haltCount, ← ih]

theorem primrec_prefixCode (o : Syntax) :
    PrimrecIn o.oracle fun w => prefixCode o (fstN w) (fstN (sndN w)) (sndN (sndN w)) := by
  have hc := primrec_cons (Z := o.oracle) (primrec_stepsC.comp (PrimrecIn.pair PrimrecIn.left.fst
    (PrimrecIn.pair (PrimrecIn.sub PrimrecIn.left.snd.snd PrimrecIn.right.fst)
      (primrec_initC PrimrecIn.left.snd.fst)))) PrimrecIn.right.snd
  refine (PrimrecIn.iter (.const 0) hc PrimrecIn.right.snd.succ').of_eq fun w => ?_
  simp only [fstN_pair, sndN_pair]
  refine (prefixCode_rec (fun j => stepsC o.oracle (fstN w) j (initC (fstN (sndN w))))
    (sndN (sndN w)) _ le_rfl).trans ?_
  rw [Nat.sub_self, prefixCode, List.range_eq_range']

/-- **The translation from stages to runs is primitive recursive.** The argument is
`⟨e, ⟨x, s⟩⟩`. -/
theorem primrec_runOfStage (o : Syntax) :
    PrimrecIn o.oracle fun w => runOfStage o (fstN w) (fstN (sndN w)) (sndN (sndN w)) :=
  ((primrec_prefixCode o).comp (PrimrecIn.pair .left (PrimrecIn.pair PrimrecIn.right.fst
    (primrec_haltCount o)))).of_eq fun w => by simp only [runOfStage, fstN_pair, sndN_pair]

/-! ## Exact support -/

/-- **Theorem 4.16, exact support**: `∃t V(e, x, y, t) = 1 ⟺ φ_e(x) = y`. -/
theorem exists_V_iff : (∃ t, V o e x y t = 1) ↔ Eval o e x y :=
  ⟨fun ⟨_, h⟩ => ⟨_, T_stageOfRun h⟩, fun ⟨_, h⟩ => ⟨_, V_runOfStage h⟩⟩

theorem exists_V_iff_phi : (∃ t, V o e x y t = 1) ↔ phi o e x = Part.some y :=
  exists_V_iff.trans phi_eq_some.symm

/-- **The existential support over `y, t` is the domain of evaluation.** -/
theorem exists_V_iff_dom : (∃ y t, V o e x y t = 1) ↔ (phi o e x).Dom :=
  exists_congr fun _ => exists_V_iff

end EffectiveDomainTheory.Registers

namespace EffectiveDomainTheory.Relative

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos EffectiveTopos.Computability EffectiveTopos.Realizability
open EffectiveTopos.RealizabilityObject
open EffectiveTopos.Partiality IndexedLogic InternalLogic
open Programs
open Oracle (fstN sndN fstN_pair sndN_pair)

variable {p : RelativePCA ℕ} {o : Registers.Syntax}

/-! ## The verifier as a total morphism -/

variable (o) in
/-- The bits of the verifier on `((x, y), (e, t))`. -/
def certBits (z : (ℕ × ℕ) × (ℕ × ℕ)) : Bool := Registers.V o z.2.1 z.1.1 z.1.2 z.2.2 == 1

theorem tracked_certBits (R : RegisterRealization p o) : Tracked p (certBits o) := by
  have hy : Tracked p (fun z : (ℕ × ℕ) × (ℕ × ℕ) =>
      Nat.pair z.2.1 (Nat.pair z.1.1 (Nat.pair z.1.2 z.2.2))) :=
    Tracked.natPair.comp ((Tracked.fst.comp Tracked.snd).pair (Tracked.natPair.comp
      ((Tracked.fst.comp Tracked.fst).pair (Tracked.natPair.comp
        ((Tracked.snd.comp Tracked.fst).pair (Tracked.snd.comp Tracked.snd))))))
  have hv := (R.tracked_primrec (Registers.primrec_V o)).comp hy
  refine (Tracked.beqNat.comp (hv.pair (Tracked.const (y := (1 : ℕ)) (numeral_mem p 1)))).congr
    fun z => ?_
  simp only [certBits, fstN_pair, sndN_pair]

/-- The tracked bit map of the verifier on quadruples `((x, y), (e, t))`. -/
def certHom (R : RegisterRealization p o) : quads.{v} p ⟶ bits.{0, v} p where
  toFun z := ULift.up (certBits o ((z.1.1.down, z.1.2.down), (z.2.1.down, z.2.2.down)))
  tracked := by
    obtain ⟨t, ht, k⟩ := tracked_certBits R
    refine ⟨t, ht, ?_⟩
    rintro _ z ⟨_, _, rfl, ⟨_, _, rfl, rfl, rfl⟩, ⟨_, _, rfl, rfl, rfl⟩⟩
    exact ⟨_, Part.eq_some_iff.mp (k ((z.1.1.down, z.1.2.down), (z.2.1.down, z.2.2.down))), rfl⟩

variable (R : RegisterRealization p o)

/-- **The verifier `V : N⁴ → 2` as a total morphism**, in the variables `((x, y), (e, t))`. -/
def certMap : ((modelNumerals.{0, v} p).N ⊗ (modelNumerals.{0, v} p).N) ⊗
    ((modelNumerals.{0, v} p).N ⊗ (modelNumerals.{0, v} p).N) ⟶
      Assembly.quotientObject (bits.{0, v} p) :=
  quadMap.{v} p ≫ Assembly.quotientMap (certHom R)

/-- **The accepted-run family** `Cert = {((x, y), (e, t)) | V(e, x, y, t) = 1}`. -/
def certFamily : Subobject (((modelNumerals.{0, v} p).N ⊗ (modelNumerals.{0, v} p).N) ⊗
    ((modelNumerals.{0, v} p).N ⊗ (modelNumerals.{0, v} p).N)) :=
  pull (certMap.{v} R) (trueBit.{0, v} p)

theorem isDecidable_certFamily : Truth.IsDecidable truthRepresentation (certFamily.{v} R) :=
  isDecidable_trueBit.pull _

theorem factors_certFamily {W : Assembly.{0, v} p} (α β γ τ : W ⟶ numerals.{0, v} p) :
    (certFamily.{v} R).Factors (lift (lift (numQ α) (numQ β)) (lift (numQ γ) (numQ τ))) ↔
      ∀ w, Registers.V o (γ w).down (α w).down (β w).down (τ w).down = 1 := by
  rw [certFamily, certMap, holds_pull, ← Category.assoc, lift_quadMap, ← quotientMap_comp,
    factors_trueBit_iff]
  exact forall_congr' fun _ => beq_iff_eq

/-! ## Exact support -/

omit R in
theorem tracked_runOfStage (R : RegisterRealization p o) :
    Tracked p (fun z : (ℕ × ℕ) × ℕ => Registers.runOfStage o z.1.1 z.1.2 z.2) := by
  have hy : Tracked p (fun z : (ℕ × ℕ) × ℕ => Nat.pair z.1.1 (Nat.pair z.1.2 z.2)) :=
    Tracked.natPair.comp ((Tracked.fst.comp Tracked.fst).pair (Tracked.natPair.comp
      ((Tracked.snd.comp Tracked.fst).pair Tracked.snd)))
  exact ((R.tracked_primrec (Registers.primrec_runOfStage o)).comp hy).congr fun z => by
    simp only [fstN_pair, sndN_pair]

/-- The translation from stages to runs, as a map of assemblies on `((e, x), s)`. -/
def runHom : Assembly.product (Assembly.product (numerals.{0, v} p) (numerals.{0, v} p))
    (numerals.{0, v} p) ⟶ numerals.{0, v} p where
  toFun z := ULift.up (Registers.runOfStage o z.1.1.down z.1.2.down z.2.down)
  tracked := by
    obtain ⟨t, ht, k⟩ := tracked_runOfStage R
    refine ⟨t, ht, ?_⟩
    rintro _ z ⟨_, _, rfl, ⟨_, _, rfl, rfl, rfl⟩, rfl⟩
    exact ⟨_, Part.eq_some_iff.mp (k ((z.1.1.down, z.1.2.down), z.2.down)), rfl⟩

variable (p) in
/-- `(t, ((x, y), e)) ↦ ((x, y), (e, t))`. -/
def certShape : (modelNumerals.{0, v} p).N ⊗
    (((modelNumerals.{0, v} p).N ⊗ (modelNumerals.{0, v} p).N) ⊗ (modelNumerals.{0, v} p).N) ⟶
      ((modelNumerals.{0, v} p).N ⊗ (modelNumerals.{0, v} p).N) ⊗
        ((modelNumerals.{0, v} p).N ⊗ (modelNumerals.{0, v} p).N) :=
  lift (snd _ _ ≫ fst _ _) (lift (snd _ _ ≫ snd _ _) (fst _ _))

omit R in
theorem certShape_lift {T : RealizabilityObject.{0, v} p}
    (a b c t : T ⟶ (modelNumerals.{0, v} p).N) :
    lift t (lift (lift a b) c) ≫ certShape.{v} p = lift (lift a b) (lift c t) := by
  simp [certShape]

omit R in
theorem exists_triple_lift {V : Assembly.{0, v} p}
    (x : Assembly.quotientObject V ⟶ ((modelNumerals.{0, v} p).N ⊗ (modelNumerals.{0, v} p).N) ⊗
      (modelNumerals.{0, v} p).N) :
    ∃ α β γ : V ⟶ numerals.{0, v} p, lift (lift (numQ α) (numQ β)) (numQ γ) = x := by
  obtain ⟨α, β, h⟩ := exists_pair_lift (x ≫ fst _ _)
  obtain ⟨γ, hγ⟩ := exists_numerals_lift (x ≫ snd _ _)
  exact ⟨α, β, γ, by rw [h, hγ, ← comp_lift, lift_fst_snd, Category.comp_id]⟩

/-- **Theorem 4.16, exact support**: `∃t V(e, x, y, t) = 1` is the universal family
`{((x, y), e) | φ_e(x) = y}`. A certificate gives a stage by counting its transitions; a halting
stage, found by search, gives a certificate by the tracked translation `runOfStage`. -/
theorem existsOn_certFamily :
    existsOn (modelNumerals.{0, v} p).N (pull (certShape.{v} p) (certFamily.{v} R)) =
      universalFamily R := by
  apply le_antisymm
  · rw [le_iff_holds]
    intro T x hx
    obtain ⟨S, d, hd, t, ht⟩ := (holds_existsOn _ x).mp hx
    apply holds_of_cover d
    obtain ⟨W, _, c, hc⟩ := exists_partitioned_cover S
    apply holds_of_cover c
    obtain ⟨α, β, γ, hx'⟩ := exists_triple_lift (c ≫ d ≫ x)
    obtain ⟨τ, hτ⟩ := exists_numerals_lift (c ≫ t)
    have k := holds_precomp ht c
    rw [holds_pull, comp_lift, ← hτ, ← hx', certShape_lift, factors_certFamily] at k
    rw [← hx', factors_universalFamily]
    exact fun w => ⟨_, Registers.T_stageOfRun (k w)⟩
  · rw [le_iff_holds]
    intro T x hx
    obtain ⟨W, _, c, hc⟩ := exists_partitioned_cover T
    apply holds_of_cover c
    obtain ⟨α, β, γ, hx'⟩ := exists_triple_lift (c ≫ x)
    have k := holds_precomp hx c
    rw [← hx', factors_universalFamily] at k
    obtain ⟨σ, hσ⟩ := exists_haltingStage R α β γ k
    rw [holds_existsOn]
    refine Locally.here ⟨numQ (Assembly.pairLift (Assembly.pairLift γ α) σ ≫ runHom R), ?_⟩
    rw [Category.id_comp, holds_pull, ← hx', certShape_lift, factors_certFamily]
    exact fun w => Registers.V_runOfStage ((universalBits_iff _ _).mp (hσ w))

/-! ## The existential support over `(y, t)` -/

variable (p) in
/-- `((y, t), (x, e)) ↦ ((x, y), (e, t))`. -/
def supportShape : ((modelNumerals.{0, v} p).N ⊗ (modelNumerals.{0, v} p).N) ⊗
    ((modelNumerals.{0, v} p).N ⊗ (modelNumerals.{0, v} p).N) ⟶
      ((modelNumerals.{0, v} p).N ⊗ (modelNumerals.{0, v} p).N) ⊗
        ((modelNumerals.{0, v} p).N ⊗ (modelNumerals.{0, v} p).N) :=
  lift (lift (snd _ _ ≫ fst _ _) (fst _ _ ≫ fst _ _)) (lift (snd _ _ ≫ snd _ _) (fst _ _ ≫ snd _ _))

/-- **Theorem 4.16: the existential support over `(y, t)` is the domain of universal evaluation**
`{(x, e) | φ_e(x)↓}`. -/
theorem existsOn_certFamily_pair :
    existsOn ((modelNumerals.{0, v} p).N ⊗ (modelNumerals.{0, v} p).N)
      (pull (supportShape.{v} p) (certFamily.{v} R)) = domFamily R := by
  apply le_antisymm
  · rw [le_iff_holds]
    intro T z hz
    obtain ⟨S, d, hd, yt, h⟩ := (holds_existsOn _ z).mp hz
    apply holds_of_cover d
    rw [holds_pull] at h
    have e₁ : lift yt (d ≫ z) ≫ supportShape.{v} p = lift (yt ≫ snd _ _)
        (lift (lift (d ≫ z ≫ fst _ _) (yt ≫ fst _ _)) (d ≫ z ≫ snd _ _)) ≫ certShape.{v} p := by
      rw [certShape_lift]
      simp only [supportShape, comp_lift, lift_fst_assoc, lift_snd_assoc, Category.assoc]
    have hu : (universalFamily R).Factors
        (lift (lift (d ≫ z ≫ fst _ _) (yt ≫ fst _ _)) (d ≫ z ≫ snd _ _)) := by
      rw [← existsOn_certFamily R, holds_existsOn]
      refine Locally.here ⟨yt ≫ snd _ _, ?_⟩
      rw [Category.id_comp, holds_pull, ← e₁]
      exact h
    have hz' : d ≫ z = lift (d ≫ z ≫ fst _ _) (d ≫ z ≫ snd _ _) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp only [lift_fst, lift_snd, Category.assoc]
    rw [hz', factors_domFamily]
    exact Locally.here ⟨yt ≫ fst _ _, by simpa only [Category.id_comp] using hu⟩
  · rw [le_iff_holds]
    intro T z hz
    have hz' : z = lift (z ≫ fst _ _) (z ≫ snd _ _) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp only [lift_fst, lift_snd]
    rw [hz', factors_domFamily] at hz
    rw [holds_existsOn]
    refine hz.bind fun S d ⟨m, hm⟩ => ?_
    rw [← existsOn_certFamily R, holds_existsOn] at hm
    refine hm.map fun S' d' ⟨t, ht⟩ => ⟨lift (d' ≫ m) t, ?_⟩
    rw [holds_pull] at ht ⊢
    convert ht using 1
    simp only [supportShape, certShape, comp_lift, lift_fst, lift_snd, lift_fst_assoc,
      lift_snd_assoc, Category.assoc]

/-- **The existential support over `(y, t)` is `Σ`-classified.** -/
theorem semidecidable_existsOn_certFamily_pair :
    Semidecidable p (existsOn ((modelNumerals.{0, v} p).N ⊗ (modelNumerals.{0, v} p).N)
      (pull (supportShape.{v} p) (certFamily.{v} R))) := by
  rw [existsOn_certFamily_pair]
  exact admissible_domFamily R

/-! ## The certificate streams -/

variable (o) in
/-- The bits of the stream of the pair `(x, e)`: `⟨y, t⟩ ↦ V(e, x, y, t)`. -/
def certStreamBits (z : ℕ × ℕ) (s : ℕ) : Bool := Registers.V o z.2 z.1 (fstN s) (sndN s) == 1

omit R in
theorem exists_certStreamBits_iff (z : ℕ × ℕ) :
    (∃ s, certStreamBits o z s = true) ↔ ∃ m, Registers.Eval o z.2 z.1 m := by
  simp only [certStreamBits, beq_iff_eq]
  constructor
  · rintro ⟨s, hs⟩
    exact ⟨_, Registers.exists_V_iff.mp ⟨_, hs⟩⟩
  · rintro ⟨m, hm⟩
    obtain ⟨t, ht⟩ := Registers.exists_V_iff.mpr hm
    exact ⟨Nat.pair m t, by rwa [fstN_pair, sndN_pair]⟩

omit R in
theorem tracked_certStreamBits (R : RegisterRealization p o) :
    Tracked p (fun w : (ℕ × ℕ) × ℕ => certStreamBits o w.1 w.2) := by
  have hy : Tracked p (fun w : (ℕ × ℕ) × ℕ => Nat.pair w.1.2 (Nat.pair w.1.1 w.2)) :=
    Tracked.natPair.comp ((Tracked.snd.comp Tracked.fst).pair (Tracked.natPair.comp
      ((Tracked.fst.comp Tracked.fst).pair Tracked.snd)))
  refine (Tracked.beqNat.comp (((R.tracked_primrec (Registers.primrec_V o)).comp hy).pair
    (Tracked.const (y := (1 : ℕ)) (numeral_mem p 1)))).congr fun w => ?_
  simp only [certStreamBits, fstN_pair, sndN_pair]

include R in
theorem certStreams_name (z : Assembly.product (numerals.{0, v} p) (numerals.{0, v} p)) :
    ∃ a, StreamName p a (certStreamBits o (z.1.down, z.2.down)) := by
  obtain ⟨t, _, k⟩ := tracked_certStreamBits R
  exact ⟨p.curryPairAt t (name p (z.1.down, z.2.down)), fun s => by
    rw [p.app_curryPairAt]
    exact k ((z.1.down, z.2.down), s)⟩

/-- **The certificate streams**: the `⟨y, t⟩`th bit of the stream of `(x, e)` is
`V(e, x, y, t)`. -/
def certStreams : Assembly.product (numerals.{0, v} p) (numerals.{0, v} p) ⟶ streams.{0, v} p where
  toFun z := mkStream (certStreamBits o (z.1.down, z.2.down)) (certStreams_name R z)
  tracked := by
    obtain ⟨t, ht, k⟩ := tracked_certStreamBits R
    refine ⟨p.curryPair t, RelativePCA.curryPair_mem ht, ?_⟩
    rintro _ z ⟨_, _, rfl, rfl, rfl⟩
    have hs : StreamName p (p.curryPairAt t (name p (z.1.down, z.2.down)))
        (certStreamBits o (z.1.down, z.2.down)) := fun s => by
      rw [p.app_curryPairAt]
      exact k ((z.1.down, z.2.down), s)
    exact ⟨_, by rw [p.app_curryPair]; exact Part.mem_some _,
      (streams_realizes_iff _ _).mpr hs⟩

theorem streamBits_certStreams (z : Assembly.product (numerals.{0, v} p) (numerals.{0, v} p))
    (s : ℕ) : streamBits p (certStreams R z) s =
      (Registers.V o z.2.down z.1.down (fstN s) (sndN s) == 1) :=
  rfl

theorem mem_hit_certStreams (z : Assembly.product (numerals.{0, v} p) (numerals.{0, v} p)) :
    z ∈ Hit (certStreams R) ↔ ∃ m, Registers.Eval o z.2.down z.1.down m :=
  exists_certStreamBits_iff (z.1.down, z.2.down)

/-- The finite-hit image of the certificate streams, on `(x, e)`. -/
def certDomain : Subobject ((modelNumerals.{0, v} p).N ⊗ (modelNumerals.{0, v} p).N) :=
  pull (numPair.{v} p) (streamClassifier (certStreams R))

theorem semidecidable_certDomain : Semidecidable p (certDomain.{v} R) :=
  semidecidable_pullback _ (streamClassifier_semidecidable _)

theorem factors_certDomain {W : Assembly.{0, v} p} (α γ : W ⟶ numerals.{0, v} p) :
    (certDomain.{v} R).Factors (lift (numQ α) (numQ γ)) ↔
      ∀ w, ∃ m, Registers.Eval o (γ w).down (α w).down m := by
  rw [certDomain, holds_pull, lift_numPair, factors_streamClassifier_iff]
  exact forall_congr' fun w => mem_hit_certStreams R _

/-- **Theorem 4.16, uniform form: the finite-hit image of the certificate streams is precisely the
evaluation domain**, uniformly in `(x, e)`. -/
theorem certDomain_eq_domFamily : certDomain.{v} R = domFamily R := by
  refine eq_of_holds fun T z => ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨W, _, c, hc⟩ := exists_partitioned_cover T
    apply holds_of_cover c
    obtain ⟨α, γ, hz⟩ := exists_pair_lift (c ≫ z)
    have k := holds_precomp h c
    rw [← hz, factors_certDomain] at k
    rw [← hz, factors_domFamily_numQ]
    exact k
  · obtain ⟨W, _, c, hc⟩ := exists_partitioned_cover T
    apply holds_of_cover c
    obtain ⟨α, γ, hz⟩ := exists_pair_lift (c ≫ z)
    have k := holds_precomp h c
    rw [← hz, factors_domFamily_numQ] at k
    rw [← hz, factors_certDomain]
    exact k

end EffectiveDomainTheory.Relative
