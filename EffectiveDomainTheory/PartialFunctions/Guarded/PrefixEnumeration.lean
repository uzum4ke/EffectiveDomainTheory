import EffectiveDomainTheory.PartialFunctions.Guarded.PrefixOrders

/-!
# Enumeration of the finite prefixes; the basic prefixes `e_i b` (§36, before Lemma 36.8)

Let `K` be a poset with a least element.

* **Uniform enumeration** (`NumeralObject.decodePrefix`). If `K` has an enumeration `ν : N ↠ K`
  and decidable order, then a list of `n + 1` indices is decoded entry by entry. An entry which is
  not below the next one is replaced by bottom, so every code of length `n + 1` gives an element of
  `C_n K` (`NumeralObject.decodePrefix_len`). Every prefix of length `n` has a code
  (`NumeralObject.decodePrefix_surjective`), by finite induction. Pairing gives an enumeration
  `N ↠ Σ_n C_n K` (`NumeralObject.isRegularEpi_enumeratePrefix`).
* **The basic prefix `e_i b`** in `C_n K` has bottom before `i` and `b` from `i` onward
  (`NumeralObject.fromAt`). It is the least prefix whose entry at `i` is above `b`
  (`NumeralObject.fromAt_le_iff`).
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality IndexedLogic InternalLogic FunctionValue

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω : C} {ρ : SubobjectRepresentableBy Ω}
variable {S T Γ : C}

namespace NumeralObject

open InverseDiagram

variable {𝒩 : NumeralObject C} {K : OmegaCat ρ} {b : 𝟙_ C ⟶ K.carrier}

/-! ## The basic prefixes `e_i b` -/

section FromAt

variable (hb : ∀ ⦃T : C⦄ (a : T ⟶ K.carrier), K.relates (toUnit T ≫ b) a)
include hb

theorem exists_fromAt (n i : T ⟶ 𝒩.N) (a : T ⟶ K.carrier) :
    ∃ w : T ⟶ 𝒩.Prefix K, w ≫ 𝒩.len K = n ∧
      (∀ ⦃S : C⦄ (e : S ⟶ T) (j : S ⟶ 𝒩.N), 𝒩.le.Factors (lift (e ≫ lift i n ≫ 𝒩.min ρ) j) →
        entry (e ≫ w) j = e ≫ a) ∧
      ∀ ⦃S : C⦄ (e : S ⟶ T) (j : S ⟶ 𝒩.N), 𝒩.lt.Factors (lift j (e ≫ lift i n ≫ 𝒩.min ρ)) →
        entry (e ≫ w) j = toUnit S ≫ b := by
  let m : T ⟶ 𝒩.N := lift i n ≫ 𝒩.min ρ
  let hD := (𝒩.isDecidable_le ρ).pull (lift (snd 𝒩.N T ≫ m) (fst _ _))
  let f : 𝒩.N ⊗ T ⟶ K.carrier := Truth.cond hD (snd _ _ ≫ a) (toUnit _ ≫ b)
  have hpos : ∀ {S : C} (e : S ⟶ T) (j : S ⟶ 𝒩.N), 𝒩.le.Factors (lift (e ≫ m) j) →
      lift j e ≫ f = e ≫ a := by
    intro S e j hj
    rw [Truth.cond_pos hD _ _ (by rwa [holds_pull, comp_lift, lift_fst, lift_snd_assoc]),
      lift_snd_assoc]
  have hneg : ∀ {S : C} (e : S ⟶ T) (j : S ⟶ 𝒩.N), 𝒩.lt.Factors (lift j (e ≫ m)) →
      lift j e ≫ f = toUnit S ≫ b := by
    intro S e j hj
    rw [Truth.cond_neg hD _ _ ((Truth.holds_neg _ _).mpr fun V d hd => ?_), comp_toUnit_assoc]
    rw [holds_pull, comp_lift, Category.assoc, Category.assoc, lift_fst, lift_snd_assoc] at hd
    have hj' := holds_precomp hj d
    rw [comp_lift] at hj'
    exact 𝒩.degenerate_of_lt_le ρ hj' hd
  obtain ⟨w, hl, he⟩ := exists_prefix n f (fun S e j k hjk _ => by
    refine 𝒩.relates_of_le_cases K (e ≫ m) j (fun V d hd => ?_) (fun V d hd => ?_)
    · rw [← Category.assoc d, ← Category.assoc d, comp_lift, comp_lift,
        hpos _ _ (by rwa [Category.assoc]),
        hpos _ _ (by rw [Category.assoc]; exact 𝒩.le_trans hd (𝒩.le_precomp hjk d))]
      exact K.refl _
    · rw [← Category.assoc d, comp_lift, hneg _ _ (by rwa [Category.assoc])]
      exact hb _)
  have hm : ∀ {S : C} (e : S ⟶ T), 𝒩.le.Factors (lift (e ≫ m) (e ≫ n)) := fun e =>
    𝒩.le_precomp (𝒩.min_le_right ρ i n) e
  refine ⟨w, hl, fun S e j hj => ?_, fun S e j hj => ?_⟩
  · have k := entry_min (e ≫ w) j
    rw [Category.assoc, hl] at k
    rw [← k, he e _ (𝒩.min_le_right ρ _ _)]
    exact hpos e _ (𝒩.le_min ρ hj (hm e))
  · rw [he e j (𝒩.le_trans (𝒩.le_of_lt hj) (hm e))]
    exact hneg e j hj

/-- **The basic prefix `e_i b`** of length `n`. -/
def fromAt (n i : T ⟶ 𝒩.N) (a : T ⟶ K.carrier) : T ⟶ 𝒩.Prefix K := (exists_fromAt hb n i a).choose

theorem fromAt_len (n i : T ⟶ 𝒩.N) (a : T ⟶ K.carrier) : fromAt hb n i a ≫ 𝒩.len K = n :=
  (exists_fromAt hb n i a).choose_spec.1

/-- The entries of `e_i b` from `i` onward are `b`. -/
theorem entry_fromAt_of_le (n i : T ⟶ 𝒩.N) (a : T ⟶ K.carrier) (e : S ⟶ T) (j : S ⟶ 𝒩.N)
    (h : 𝒩.le.Factors (lift (e ≫ lift i n ≫ 𝒩.min ρ) j)) :
    entry (e ≫ fromAt hb n i a) j = e ≫ a := (exists_fromAt hb n i a).choose_spec.2.1 e j h

/-- The entries of `e_i b` before `i` are bottom. -/
theorem entry_fromAt_of_lt (n i : T ⟶ 𝒩.N) (a : T ⟶ K.carrier) (e : S ⟶ T) (j : S ⟶ 𝒩.N)
    (h : 𝒩.lt.Factors (lift j (e ≫ lift i n ≫ 𝒩.min ρ))) :
    entry (e ≫ fromAt hb n i a) j = toUnit S ≫ b :=
  (exists_fromAt hb n i a).choose_spec.2.2 e j h

/-- `(e_i b)_i = b`. -/
theorem entry_fromAt (n i : T ⟶ 𝒩.N) (a : T ⟶ K.carrier) : entry (fromAt hb n i a) i = a := by
  have k := entry_fromAt_of_le hb n i a (𝟙 T) i (by
    rw [Category.id_comp]; exact 𝒩.min_le_left ρ i n)
  rwa [Category.id_comp, Category.id_comp] at k

/-- **`e_i b ≤ x` if and only if `b ≤ x_i`.** -/
theorem fromAt_le_iff {n i : T ⟶ 𝒩.N} {a : T ⟶ K.carrier} {x : T ⟶ 𝒩.Prefix K}
    (hx : x ≫ 𝒩.len K = n) :
    (𝒩.prefixOrder K).relates (fromAt hb n i a) x ↔ K.relates a (entry x i) := by
  refine ⟨fun h => ?_, fun h => (𝒩.prefixOrder_relates K _ _).mpr
    ⟨(fromAt_len hb n i a).trans hx.symm, fun S e j => ?_⟩⟩
  · have k := ((𝒩.prefixOrder_relates K _ _).mp h).2 (𝟙 T) i
    rwa [Category.id_comp, Category.id_comp, entry_fromAt] at k
  · refine 𝒩.relates_of_le_cases K (e ≫ lift i n ≫ 𝒩.min ρ) j (fun V d hd => ?_) (fun V d hd => ?_)
    · rw [comp_entry, ← Category.assoc, entry_fromAt_of_le hb n i a (d ≫ e) (d ≫ j)
        (by rwa [Category.assoc])]
      refine K.trans (K.reindex (d ≫ e) h) ?_
      have hx' := entry_min x i
      rw [hx] at hx'
      rw [← hx', comp_entry, comp_entry, Category.assoc d e]
      exact entry_mono _ (by rwa [Category.assoc])
    · rw [comp_entry, ← Category.assoc, entry_fromAt_of_lt hb n i a (d ≫ e) (d ≫ j)
        (by rwa [Category.assoc])]
      exact hb _

theorem comp_fromAt (hK : K.IsSeparated) (e : S ⟶ T) (n i : T ⟶ 𝒩.N) (a : T ⟶ K.carrier) :
    e ≫ fromAt hb n i a = fromAt hb (e ≫ n) (e ≫ i) (e ≫ a) := by
  have hl : (e ≫ fromAt hb n i a) ≫ 𝒩.len K = e ≫ n := by rw [Category.assoc, fromAt_len]
  refine prefixOrder_separated hK ((𝒩.prefixOrder_relates K _ _).mpr
    ⟨hl.trans (fromAt_len hb _ _ _).symm, fun V d j => ?_⟩) ((fromAt_le_iff hb hl).mpr ?_)
  · have hm : lift (e ≫ i) (e ≫ n) ≫ 𝒩.min ρ = e ≫ lift i n ≫ 𝒩.min ρ := by
      rw [← comp_lift, Category.assoc]
    refine 𝒩.relates_of_le_cases K (d ≫ e ≫ lift i n ≫ 𝒩.min ρ) j (fun U c hc => ?_)
      (fun U c hc => ?_)
    · rw [comp_entry, comp_entry, ← Category.assoc c d, ← Category.assoc c d,
        entry_fromAt_of_le hb _ _ _ (c ≫ d) _ (by rwa [hm, Category.assoc]), ← Category.assoc _ e,
        entry_fromAt_of_le hb n i a ((c ≫ d) ≫ e) _ (by simpa only [Category.assoc] using hc),
        Category.assoc _ e]
      exact K.refl _
    · rw [comp_entry, ← Category.assoc c d, ← Category.assoc _ e,
        entry_fromAt_of_lt hb n i a ((c ≫ d) ≫ e) _ (by simpa only [Category.assoc] using hc)]
      exact hb _
  · rw [← comp_entry, entry_fromAt]
    exact K.refl _

/-- `e_i b ≤ e_i b'` for `b ≤ b'`. -/
theorem fromAt_mono (n i : T ⟶ 𝒩.N) {a a' : T ⟶ K.carrier} (h : K.relates a a') :
    (𝒩.prefixOrder K).relates (fromAt hb n i a) (fromAt hb n i a') :=
  (fromAt_le_iff hb (fromAt_len hb n i a')).mpr (by rwa [entry_fromAt])

/-- `e_j b ≤ e_i b` for `i ≤ j`. -/
theorem fromAt_antitone (n : T ⟶ 𝒩.N) {i j : T ⟶ 𝒩.N} (h : 𝒩.le.Factors (lift i j))
    (a : T ⟶ K.carrier) : (𝒩.prefixOrder K).relates (fromAt hb n j a) (fromAt hb n i a) :=
  (fromAt_le_iff hb (fromAt_len hb n i a)).mpr
    (K.trans (by rw [entry_fromAt]; exact K.refl a) (entry_mono (fromAt hb n i a) h))

/-- `e_i x_i ≤ x`. -/
theorem fromAt_entry_le (x : T ⟶ 𝒩.Prefix K) (i : T ⟶ 𝒩.N) :
    (𝒩.prefixOrder K).relates (fromAt hb (x ≫ 𝒩.len K) i (entry x i)) x :=
  (fromAt_le_iff hb rfl).mpr (K.refl _)

/-- The bottom prefix is `e_0 ⊥`. -/
theorem fromAt_bot_le {n : T ⟶ 𝒩.N} (i : T ⟶ 𝒩.N) {x : T ⟶ 𝒩.Prefix K} (hx : x ≫ 𝒩.len K = n) :
    (𝒩.prefixOrder K).relates (fromAt hb n i (toUnit T ≫ b)) x :=
  (fromAt_le_iff hb hx).mpr (hb _)

end FromAt

/-! ## Uniform enumeration -/

section Enumeration

variable (hK : Truth.IsDecidable ρ K.matrix)
  (hb : ∀ ⦃T : C⦄ (a : T ⟶ K.carrier), K.relates (toUnit T ≫ b) a)

/-- The first of two entries, tested against the next one: `a` if `a ≤ x₀`, and bottom if not. -/
def testEntry (hK : Truth.IsDecidable ρ K.matrix) (b : 𝟙_ C ⟶ K.carrier) :
    K.carrier ⊗ 𝒩.Prefix K ⟶ K.carrier :=
  Truth.cond (hK.pull (lift (fst _ _) (headOf (snd _ _)))) (fst _ _) (toUnit _ ≫ b)

theorem testEntry_of_le {a : T ⟶ K.carrier} {w : T ⟶ 𝒩.Prefix K} (h : K.relates a (headOf w)) :
    lift a w ≫ testEntry hK b = a := by
  rw [testEntry, Truth.cond_pos _ _ _ (by
    rw [holds_pull, comp_lift, lift_fst, comp_headOf, lift_snd]; exact h), lift_fst]

include hb in
theorem testEntry_le (a : T ⟶ K.carrier) (w : T ⟶ 𝒩.Prefix K) :
    K.relates (lift a w ≫ testEntry hK b) (headOf w) := by
  refine (hK.pull (lift (fst _ _) (headOf (snd _ _)))).by_cases (lift a w)
    (fun S e he => ?_) (fun S e he => ?_)
  · have h : K.relates (e ≫ a) (headOf (e ≫ w)) := by
      rw [holds_pull, comp_lift, comp_headOf, Category.assoc, Category.assoc, lift_fst,
        lift_snd] at he
      exact he
    rw [comp_lift, comp_headOf, ← Category.assoc, comp_lift, testEntry_of_le hK h]
    exact h
  · have k : e ≫ lift a w ≫ testEntry hK b = toUnit S ≫ b := by
      rw [← Category.assoc, testEntry, Truth.cond_neg _ _ _ he, comp_toUnit_assoc]
    rw [comp_lift, k]
    exact hb _

include hb in
theorem consTest_aux : K.relates (testEntry (𝒩 := 𝒩) hK b) (headOf (snd _ _)) := by
  have k := testEntry_le (𝒩 := 𝒩) hK hb (fst _ _) (snd _ _)
  rwa [lift_fst_snd, Category.id_comp] at k

/-- `(a, x₀, …, x_n)` with the test of `a ≤ x₀`. -/
def consTest : K.carrier ⊗ 𝒩.Prefix K ⟶ 𝒩.Prefix K :=
  aboveAt (snd _ _) (testEntry hK b) (consTest_aux hK hb) ≫ cons 𝒩 K

theorem consTest_len (a : T ⟶ K.carrier) (w : T ⟶ 𝒩.Prefix K) :
    (lift a w ≫ consTest hK hb) ≫ 𝒩.len K = (w ≫ 𝒩.len K) ≫ 𝒩.succ := by
  rw [consTest, ← Category.assoc (lift a w), cons_len, ← abovePrefix_len]
  refine congrArg (· ≫ 𝒩.succ) ?_
  rw [Category.assoc, aboveAt_prefix_assoc, lift_snd_assoc]

theorem consTest_of_cons (c : T ⟶ (startAbove 𝒩 K).total) :
    lift (c ≫ (startAbove 𝒩 K).base) (c ≫ abovePrefix 𝒩 K) ≫ consTest hK hb = c ≫ cons 𝒩 K := by
  rw [consTest, ← Category.assoc]
  refine congrArg (· ≫ cons 𝒩 K) (above_ext ?_ ?_)
  · rw [Category.assoc, aboveAt_prefix, lift_snd]
  · rw [Category.assoc, aboveAt_base, testEntry_of_le hK (above_le c)]

variable (ν : 𝒩.N ⟶ K.carrier)

/-- One more entry: `f ↦ (m ↦ (ν m₁, f(m₀)))`. -/
private def decodePrefixStep : (ihom 𝒩.N).obj (𝒩.Prefix K) ⟶ (ihom 𝒩.N).obj (𝒩.Prefix K) :=
  lam (lift (fst _ _ ≫ 𝒩.walk ≫ snd _ _ ≫ ν) (app (snd _ _) (fst _ _ ≫ 𝒩.walk ≫ fst _ _)) ≫
    consTest hK hb)

/-- **The prefix of length `n` with the list code `m`.** -/
def decodePrefix : 𝒩.N ⊗ 𝒩.N ⟶ 𝒩.Prefix K :=
  app (lift (fst _ _) (toUnit _) ≫
    𝒩.iter (lam (fst _ _ ≫ ν ≫ single 𝒩 K)) (decodePrefixStep hK hb ν)) (snd _ _)

theorem decodePrefix_zero (m : T ⟶ 𝒩.N) :
    lift (𝒩.zeroAt T) m ≫ decodePrefix hK hb ν = (m ≫ ν) ≫ single 𝒩 K := by
  rw [decodePrefix, comp_app, ← Category.assoc, comp_lift, lift_fst, comp_toUnit, 𝒩.iter_zero,
    app_lam, lift_snd, lift_fst_assoc, Category.assoc]

theorem decodePrefix_succ (n m : T ⟶ 𝒩.N) : lift (n ≫ 𝒩.succ) m ≫ decodePrefix hK hb ν =
    lift (m ≫ 𝒩.walk ≫ snd _ _ ≫ ν) (lift n (m ≫ 𝒩.walk ≫ fst _ _) ≫ decodePrefix hK hb ν) ≫
      consTest hK hb := by
  rw [decodePrefix, comp_app, ← Category.assoc, comp_lift, lift_fst, comp_toUnit, 𝒩.iter_succ,
    ← Category.assoc, decodePrefixStep, app_lam, lift_snd, ← Category.assoc, comp_lift, comp_app,
    lift_snd, lift_fst_assoc, lift_fst_assoc, comp_app, ← Category.assoc (lift n _), comp_lift,
    lift_fst, comp_toUnit, lift_snd]

/-- **Every code gives a prefix of the prescribed length.** -/
theorem decodePrefix_len (n m : T ⟶ 𝒩.N) :
    (lift n m ≫ decodePrefix hK hb ν) ≫ 𝒩.len K = n := by
  have k := 𝒩.induction_all ρ (pull (lift (decodePrefix hK hb ν ≫ 𝒩.len K) (fst _ _))
      (graph (𝟙 𝒩.N)))
    (fun S m => by
      rw [holds_pull, comp_lift, factors_graph_id, ← Category.assoc, decodePrefix_zero, single_len,
        lift_fst])
    (fun S n ih m => by
      rw [holds_pull, comp_lift, factors_graph_id, ← Category.assoc, decodePrefix_succ,
        consTest_len, lift_fst]
      have k := ih (𝟙 S) (m ≫ 𝒩.walk ≫ fst _ _)
      rw [holds_pull, comp_lift, factors_graph_id, Category.id_comp, lift_fst,
        ← Category.assoc] at k
      rw [k]) n m
  rwa [holds_pull, comp_lift, factors_graph_id, ← Category.assoc, lift_fst] at k

/-- **Every prefix has a code of its length.** -/
theorem decodePrefix_surjective [IsRegularEpi ν] (w : T ⟶ 𝒩.Prefix K) :
    Locally T fun S e => ∃ m : S ⟶ 𝒩.N,
      lift (e ≫ w ≫ 𝒩.len K) m ≫ decodePrefix hK hb ν = e ≫ w := by
  let P : Subobject (𝒩.N ⊗ 𝒩.Prefix K) :=
    pull (lift (snd _ _ ≫ 𝒩.len K) (fst _ _)) (graph (𝟙 𝒩.N))
  let F : Subobject (𝒩.N ⊗ (𝒩.N ⊗ 𝒩.Prefix K)) :=
    pull (lift (lift (snd _ _ ≫ fst _ _) (fst _ _) ≫ decodePrefix hK hb ν) (snd _ _ ≫ snd _ _))
      (graph (𝟙 (𝒩.Prefix K)))
  have hP : ∀ {S : C} (n : S ⟶ 𝒩.N) (w : S ⟶ 𝒩.Prefix K),
      P.Factors (lift n w) ↔ w ≫ 𝒩.len K = n := by
    intro S n w
    rw [holds_pull, comp_lift, factors_graph_id, lift_snd_assoc, lift_fst]
  have hF : ∀ {S : C} (m n : S ⟶ 𝒩.N) (w : S ⟶ 𝒩.Prefix K),
      F.Factors (lift m (lift n w)) ↔ lift n m ≫ decodePrefix hK hb ν = w := by
    intro S m n w
    rw [holds_pull, comp_lift, factors_graph_id, ← Category.assoc, comp_lift, lift_snd_assoc,
      lift_snd_assoc, lift_fst, lift_fst, lift_snd]
  have k := 𝒩.induction_forall ρ P (existsOn 𝒩.N F) (fun S w hw => ?_) (fun S n ih w hw => ?_)
    (w ≫ 𝒩.len K) w ((hP _ _).mpr rfl)
  · refine ((holds_existsOn F _).mp k).map fun S e ⟨m, hm⟩ => ⟨m, ?_⟩
    rwa [comp_lift, hF] at hm
  · rw [hP] at hw
    refine (holds_existsOn F _).mpr (((isRegularEpi_iff_locally ν).mp inferInstance
      (headOf w)).map fun V d ⟨m, hm⟩ => ⟨m, ?_⟩)
    rw [comp_lift, hF, comp_zeroAt, decodePrefix_zero, hm, Category.assoc, ← eq_single hw]
  · rw [hP] at hw
    obtain ⟨c, hc, hn⟩ := exists_eq_cons hw
    have hl : (c ≫ abovePrefix 𝒩 K) ≫ 𝒩.len K = n := by
      rw [Category.assoc, abovePrefix_len, hn]
    have k := ih (𝟙 S) (c ≫ abovePrefix 𝒩 K) ((hP _ _).mpr (by rw [hl, Category.id_comp]))
    refine (holds_existsOn F _).mpr (((holds_existsOn F _).mp k).bind fun V d ⟨m, hm⟩ => ?_)
    rw [comp_lift, Category.id_comp, hF] at hm
    refine ((isRegularEpi_iff_locally ν).mp inferInstance
      (d ≫ c ≫ (startAbove 𝒩 K).base)).map fun U q ⟨a, ha⟩ =>
        ⟨lift (q ≫ m) a ≫ 𝒩.pair ρ, ?_⟩
    rw [comp_lift, hF, ← Category.assoc (q ≫ d), decodePrefix_succ, Category.assoc (lift _ a),
      Category.assoc (lift _ a), pair_walk_assoc, pair_walk_assoc, lift_fst, lift_snd_assoc, ha]
    have h₁ : lift ((q ≫ d) ≫ n) (q ≫ m) ≫ decodePrefix hK hb ν =
        (q ≫ d ≫ c) ≫ abovePrefix 𝒩 K := by
      rw [Category.assoc q d n, ← comp_lift, Category.assoc, hm]
      simp only [Category.assoc]
    have h₂ : q ≫ d ≫ c ≫ (startAbove 𝒩 K).base = (q ≫ d ≫ c) ≫ (startAbove 𝒩 K).base := by
      simp only [Category.assoc]
    rw [h₁, h₂, consTest_of_cons, ← hc]
    simp only [Category.assoc]

/-- The enumeration of the prefixes of all lengths. -/
def enumeratePrefix : 𝒩.N ⟶ 𝒩.Prefix K := 𝒩.walk ≫ decodePrefix hK hb ν

instance isRegularEpi_enumeratePrefix [IsRegularEpi ν] :
    IsRegularEpi (enumeratePrefix hK hb ν) :=
  (isRegularEpi_iff_locally _).mpr fun T w => by
    refine (decodePrefix_surjective hK hb ν w).bind fun S e ⟨m, hm⟩ => ?_
    refine (𝒩.walk_surjective ρ (lift (e ≫ w ≫ 𝒩.len K) m)).map fun V d ⟨n, hn⟩ => ⟨n, ?_⟩
    rw [enumeratePrefix, ← Category.assoc, hn, Category.assoc, hm, Category.assoc]

end Enumeration

end NumeralObject

end EffectiveDomainTheory
