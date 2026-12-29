import EffectiveDomainTheory.Programs.NumericalNames

/-!
# Halting and recursion on program indices (§42)

Fix a register realization `R : RegisterRealization p o`. The register indices `e` present the
partial functions `φ_e` (3.1), and `q : N ↠ PC` is the numerical cover (41.1).

* `RegisterRealization.exists_index_of_tracked`: **a total function tracked by `p` has a
  register index**. The index runs the tracker through the simulation of `p`, between quotation and
  unquotation of numerals. A decision morphism, or an arrow `N → N`, is tracked, so it is a program
  of the register presentation.
* `diagonalHalting R`: the `Σ`-classified diagonal `K(e) = H(e, e)`, `∃ m, φ_e(e) = m`
  (`admissible_diagonalHalting`).
* **Theorem 42.1.** `no_diagonal_decider`: the program which returns `0` when `d(n) = 0` and loops
  when `d(n) = 1` has an index `a` with `H(a, a) ⇔ d(a) = 0`. Hence `K` is not decidable in
  `RT(p)` (`not_isDecidable_diagonalHalting`), and no decision morphism `N → 2` classifies it
  (`no_decision_diagonalHalting`). Externally `K` is c.e. (`diagonal_ce`) and not recursive
  (`diagonal_not_recursive`).
* **Corollary 42.2**, first assertion: the complement `¬K` is not `Σ`-classified
  (`neg_diagonalHalting_not_admissible`). If it were, `K` would be decidable
  (`ModelPrinciples.isDecidable_of_admissible_neg`).
* **(42.2).** `exists_recursion`: for partial recursive `h(e, z, x)` there is a primitive recursive
  `k` with `φ_{k(z)}(x) ≃ h(k(z), z, x)`. The proof is the one of Theorem 42.3, with `z` as a
  parameter.
* **Theorem 42.3.** `exists_fixedPoint_index`: uniformly in a program `z` for a total `t`, the index
  `k(z)` has `φ_{k(z)} = φ_{t(k(z))}`. In `RT(p)`, every arrow `t : N → N` has a numeral `e` with
  `q(e) = q(t(e))` (`exists_fixedPoint`). The equation holds after `q`. It does not assert
  `e = t(e)`.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe v

namespace EffectiveDomainTheory.Relative

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos EffectiveTopos.Computability EffectiveTopos.Realizability
open EffectiveTopos.RealizabilityObject
open EffectiveTopos.Partiality IndexedLogic InternalLogic
open Programs
open Oracle (fstN sndN PartrecIn PrimrecIn TotalIn)

variable {p : RelativePCA ℕ} {o : Registers.Syntax}

/-! ## Register indices of tracked functions -/

namespace RegisterRealization

variable (R : RegisterRealization p o)
include R

/-- **The bridge to the register presentation**: a total function tracked by `p` has a register
index with the same values. -/
theorem exists_index_of_tracked {f : ℕ → ℕ} (hf : Tracked p f) :
    ∃ w, ∀ n m, Registers.Eval o w n m ↔ m = f n := by
  obtain ⟨t, -, ht⟩ := hf
  have ht' : ∀ n, p.app t (numeral p n) = Part.some (numeral p (f n)) := ht
  obtain ⟨qc, -, kq⟩ := R.numerical.quote
  obtain ⟨uc, -, ku⟩ := R.numerical.unquote
  obtain ⟨w₀, hw⟩ := R.simulate
  refine ⟨Registers.spec o w₀ (p.compose uc (p.compose t qc)), fun n m => ?_⟩
  rw [Registers.eval_spec, hw]
  simp only [p.app_compose, kq, Part.bind_some, ht', ku, Part.mem_some_iff]

/-- A tracked bit function has a register index with values `0` and `1`. -/
theorem exists_index_of_bits {δ : ℕ → Bool} (hδ : Tracked p δ) :
    ∃ w, ∀ n m, Registers.Eval o w n m ↔ m = if δ n then 1 else 0 :=
  R.exists_index_of_tracked
    (Tracked.ite hδ (Tracked.const (numeral_mem p 1)) (Tracked.const (numeral_mem p 0)))

end RegisterRealization

/-- The values of a map of numerals form a tracked function. -/
theorem tracked_numeralsHom (α : numerals.{0, v} p ⟶ numerals.{0, v} p) :
    Tracked p (fun n : ℕ => (α (ULift.up n)).down) := by
  obtain ⟨t, ht, k⟩ := α.tracked
  refine ⟨t, ht, fun n => ?_⟩
  obtain ⟨b, hb, e⟩ := k (numeral p n) (ULift.up n) rfl
  subst e
  exact Part.eq_some_iff.mpr hb

/-- The values of a map of numerals into bits form a tracked bit function. -/
theorem tracked_bitsHom (δ : numerals.{0, v} p ⟶ bits.{0, v} p) :
    Tracked p (fun n : ℕ => (δ (ULift.up n)).down) := by
  obtain ⟨t, ht, k⟩ := δ.tracked
  refine ⟨t, ht, fun n => ?_⟩
  obtain ⟨b, hb, e⟩ := k (numeral p n) (ULift.up n) rfl
  subst e
  exact Part.eq_some_iff.mpr hb

/-! ## Numerals as global elements -/

variable (p) in
/-- The numeral `n` as a global element of `N`. -/
def numPt (n : ℕ) : globalOne.{0, v} p ⟶ (modelNumerals.{0, v} p).N :=
  numQ (Assembly.constPoint (Assembly.partitionedUnit p) (numeralPoint p n))

theorem numPt_comp_numQ (n : ℕ) (α : numerals.{0, v} p ⟶ numerals.{0, v} p) :
    numPt p n ≫ numQ α = numPt p (α (ULift.up n)).down :=
  (numQ_comp _ α).symm.trans (congrArg numQ (Assembly.Hom.ext fun _ => rfl))

/-! ## The diagonal halting predicate -/

variable (R : RegisterRealization p o)

/-- **The diagonal halting predicate** `K(e) = H(e, e)`: `∃ m, φ_e(e) = m`. -/
def diagonalHalting : Subobject (modelNumerals.{0, v} p).N :=
  existsOn (modelNumerals.{0, v} p).N
    (pull (lift (lift (snd _ _) (fst _ _)) (snd _ _)) (universalFamily R))

theorem factors_diagonalHalting {T : RealizabilityObject.{0, v} p}
    (e : T ⟶ (modelNumerals.{0, v} p).N) :
    (diagonalHalting.{v} R).Factors e ↔ Locally T (fun S c => ∃ m : S ⟶ (modelNumerals.{0, v} p).N,
      (universalFamily R).Factors (lift (lift (c ≫ e) m) (c ≫ e))) := by
  simp only [diagonalHalting, holds_existsOn, holds_pull, comp_lift, lift_fst, lift_snd]

/-- **`K` is `Σ`-classified.** -/
theorem admissible_diagonalHalting :
    Admissible truthRepresentation (sigmaTruth.{0, v} p) (diagonalHalting.{v} R) :=
  Overt.admissible_existsOn R.numerical.modelPrinciples.overt
    (semidecidable_pullback _ (admissible_universalFamily R))

theorem factors_diagonalHalting_of_eval {V : Assembly.{0, v} p} (α β : V ⟶ numerals.{0, v} p)
    (h : ∀ x, Registers.Eval o (α x).down (α x).down (β x).down) :
    (diagonalHalting.{v} R).Factors (numQ α) := by
  rw [factors_diagonalHalting]
  refine Locally.here ⟨numQ β, ?_⟩
  rw [Category.id_comp, factors_universalFamily]
  exact h

theorem eval_of_factors_diagonalHalting {V : Assembly.{0, v} p} [Assembly.IsPartitioned V]
    (α : V ⟶ numerals.{0, v} p) (h : (diagonalHalting.{v} R).Factors (numQ α)) (x : V) :
    ∃ m, Registers.Eval o (α x).down (α x).down m := by
  rw [factors_diagonalHalting] at h
  obtain ⟨S, c, s, hs, m, hm⟩ := locally_partitioned h
  have k := holds_precomp hm s
  simp only [comp_lift, reassoc_of% hs] at k
  obtain ⟨β, hβ⟩ := exists_numerals_lift (s ≫ m)
  rw [← hβ, factors_universalFamily] at k
  exact ⟨_, k x⟩

/-- `K` at a numeral. -/
theorem factors_diagonalHalting_numPt (a : ℕ) :
    (diagonalHalting.{v} R).Factors (numPt p a) ↔ ∃ m, Registers.Eval o a a m := by
  constructor
  · exact fun h => eval_of_factors_diagonalHalting R _ h PUnit.unit
  · rintro ⟨m, hm⟩
    exact factors_diagonalHalting_of_eval R _
      (Assembly.constPoint (Assembly.partitionedUnit p) (numeralPoint p m)) fun _ => hm

/-! ## Theorem 42.1 -/

/-- The partial function `y ↦ 0` for `y ≠ 1`, undefined at `1`. -/
theorem partrecIn_zeroUnlessOne (Z : Set ℕ) : PartrecIn Z fun y m => y ≠ 1 ∧ m = 0 := by
  have ht : PrimrecIn Z fun z => if fstN z = 1 then 1 else 0 :=
    PrimrecIn.ite_eq PrimrecIn.id.fst (PrimrecIn.const 1) (PrimrecIn.const 1) (PrimrecIn.const 0)
  refine (PartrecIn.rfind ht.totalIn).congr fun y m => ?_
  simp only [Oracle.fstN_pair]
  constructor
  · rintro ⟨h0, hj⟩
    refine ⟨fun h1 => by simp [h1] at h0, ?_⟩
    by_contra hm
    obtain ⟨i, hi⟩ := hj 0 (Nat.pos_of_ne_zero hm)
    split_ifs at hi with h1
    simp_all
  · rintro ⟨h1, rfl⟩
    exact ⟨by simp [h1], fun j hj => absurd hj (Nat.not_lt_zero _)⟩

/-- **The diagonal argument of Theorem 42.1**, on register indices. Let `d` be total with a
register index. The program which returns `0` when `d(n) ≠ 1` and loops when `d(n) = 1` has an
index `a`, and `φ_a(a)` halts exactly when `d(a) ≠ 1`. So `d(e) = 1` cannot mean `H(e, e)`. -/
theorem no_diagonal_decider (d : ℕ → ℕ) (hd : ∃ w, ∀ n m, Registers.Eval o w n m ↔ m = d n) :
    ¬ ∀ n, d n = 1 ↔ ∃ m, Registers.Eval o n n m := by
  obtain ⟨w, hw⟩ := hd
  obtain ⟨g, hg⟩ := Registers.exists_index (o := o) (partrecIn_zeroUnlessOne o.oracle)
  -- `a = c(g, w)` runs `d` and then `g`.
  have key : ∀ m, Registers.Eval o (Registers.comp o g w) (Registers.comp o g w) m ↔
      d (Registers.comp o g w) ≠ 1 ∧ m = 0 := by
    intro m
    rw [Registers.eval_comp]
    simp only [hw, ← hg, exists_eq_left]
  intro h
  by_cases hda : d (Registers.comp o g w) = 1
  · obtain ⟨m, hm⟩ := (h _).mp hda
    exact ((key m).mp hm).1 hda
  · exact hda ((h _).mpr ⟨0, (key 0).mpr ⟨hda, rfl⟩⟩)

/-- **Theorem 42.1 (Halting)**: diagonal halting is not decidable in `RT(p)`. A decision is
tracked by a total bit function, which has a register index. -/
theorem not_isDecidable_diagonalHalting :
    ¬ Truth.IsDecidable truthRepresentation.{0, v} (diagonalHalting.{v} R) := by
  intro hK
  obtain ⟨δ, hδ⟩ := exists_decision hK
  obtain ⟨w, hw⟩ := R.exists_index_of_bits (tracked_bitsHom δ)
  refine no_diagonal_decider (fun n => if (δ (ULift.up n)).down then 1 else 0) ⟨w, hw⟩ fun a => ?_
  have k := hδ (Assembly.constPoint (Assembly.partitionedUnit p) (numeralPoint p a))
  change (diagonalHalting.{v} R).Factors (numPt p a) ↔ _ at k
  rw [← factors_diagonalHalting_numPt R a, k]
  constructor
  · intro h1 _
    by_contra hf
    simp only [Bool.not_eq_true] at hf
    exact absurd h1 (by simp only [show (δ (ULift.up a)).down = false from hf]; decide)
  · intro h1
    simp only [show (δ (ULift.up a)).down = true from h1 PUnit.unit, ↓reduceIte]

/-- **Theorem 42.1**: no decision morphism `d : N → 2` classifies `K`. -/
theorem no_decision_diagonalHalting
    (d : (modelNumerals.{0, v} p).N ⟶ (Two.obj truthRepresentation).carrier) :
    ¬ ∀ ⦃T : RealizabilityObject.{0, v} p⦄ (e : T ⟶ (modelNumerals.{0, v} p).N),
      e ≫ d = toUnit T ≫ Two.one truthRepresentation ↔ (diagonalHalting.{v} R).Factors e :=
  fun h => not_isDecidable_diagonalHalting R ((Two.isDecidable_support d).of_eq
    (eq_of_holds fun _ e => (Two.holds_support d e).trans (h e)))

/-- **Theorem 42.1, externally**: the diagonal halting set is c.e., the domain of a register
program. -/
theorem diagonal_ce : ∃ w, ∀ e, (∃ m, Registers.Eval o w e m) ↔ ∃ m, Registers.Eval o e e m := by
  obtain ⟨w, hw⟩ := Registers.exists_index (o := o)
    (PartrecIn.comp (Registers.partrecIn_eval o) (TotalIn.mkPair TotalIn.id TotalIn.id))
  refine ⟨w, fun e => exists_congr fun m => ?_⟩
  rw [← hw]
  simp

/-- **Theorem 42.1, externally**: the diagonal halting set is not recursive. -/
theorem diagonal_not_recursive :
    ¬ ∃ d : ℕ → ℕ, TotalIn o.oracle d ∧ ∀ e, d e = 1 ↔ ∃ m, Registers.Eval o e e m := by
  rintro ⟨d, hd, h⟩
  obtain ⟨w, hw⟩ := Registers.exists_index (o := o) hd
  exact no_diagonal_decider d ⟨w, fun n m => (hw n m).symm⟩ h

/-! ## Corollary 42.2 -/

/-- **Corollary 42.2**: the complement of diagonal halting is not `Σ`-classified. -/
theorem neg_diagonalHalting_not_admissible :
    ¬ Admissible truthRepresentation (sigmaTruth.{0, v} p)
      (Truth.neg truthRepresentation (diagonalHalting.{v} R)) := fun h =>
  not_isDecidable_diagonalHalting R
    (R.numerical.modelPrinciples.isDecidable_of_admissible_neg (admissible_diagonalHalting R) h)

/-! ## Theorem 42.3 and (42.2) -/

theorem primrec_spec₂ {f g : ℕ → ℕ} (hf : PrimrecIn o.oracle f) (hg : PrimrecIn o.oracle g) :
    PrimrecIn o.oracle fun y => Registers.spec o (f y) (g y) :=
  ((Registers.primrec_spec o (Z := o.oracle)).comp (hf.pair hg)).of_eq fun y => by simp

/-- **(42.2), recursion with parameters**: for a partial recursive `h(e, z, x)`, given by its graph
`H(⟨e, ⟨z, x⟩⟩)`, a primitive recursive `k` satisfies `φ_{k(z)}(x) ≃ h(k(z), z, x)`. The index
`t(e, z) = s(s(h, e), z)` of `x ↦ h(e, z, x)` is total recursive by specialization, even when `h`
is partial. A code `a(z)` of `(u, x) ↦ φ_{t(s(u, u), z)}(x)` is obtained by specialization, and
`k(z) = s(a(z), a(z))`. -/
theorem exists_recursion {H : ℕ → ℕ → Prop} (hH : PartrecIn o.oracle H) :
    ∃ k : ℕ → ℕ, PrimrecIn o.oracle k ∧
      ∀ z x m, Registers.Eval o (k z) x m ↔ H (Nat.pair (k z) (Nat.pair z x)) m := by
  obtain ⟨h₀, hh₀⟩ := Registers.exists_index (o := o) hH
  have hc : PrimrecIn o.oracle fun y => Nat.pair (Registers.spec o (Registers.spec o h₀
      (Registers.spec o (fstN (sndN y)) (fstN (sndN y)))) (fstN y)) (sndN (sndN y)) :=
    (primrec_spec₂ (primrec_spec₂ (PrimrecIn.const h₀)
      (primrec_spec₂ PrimrecIn.id.snd.fst PrimrecIn.id.snd.fst)) PrimrecIn.id.fst).pair
      PrimrecIn.id.snd.snd
  obtain ⟨a₀, ha₀⟩ := Registers.exists_index (o := o)
    ((PartrecIn.comp (Registers.partrecIn_eval o) hc.totalIn))
  refine ⟨fun z => Registers.spec o (Registers.spec o a₀ z) (Registers.spec o a₀ z),
    primrec_spec₂ (primrec_spec₂ (PrimrecIn.const a₀) PrimrecIn.id)
      (primrec_spec₂ (PrimrecIn.const a₀) PrimrecIn.id), fun z x m => ?_⟩
  rw [Registers.eval_spec, Registers.eval_spec, ← ha₀]
  simp only [Oracle.fstN_pair, Oracle.sndN_pair, exists_eq_left, Registers.eval_spec_spec, ← hh₀]

/-- **Theorem 42.3 (Recursion on codes)**, uniformly in a program for `t`: for every index `z` of a
total `t`, the index `k(z)` satisfies `φ_{k(z)} = φ_{t(k(z))}`. -/
theorem exists_fixedPoint_index :
    ∃ k : ℕ → ℕ, PrimrecIn o.oracle k ∧ ∀ z y, Registers.Eval o z (k z) y →
      ∀ x m, Registers.Eval o (k z) x m ↔ Registers.Eval o y x m := by
  -- `h(e, z, x) = φ_{φ_z(e)}(x)`.
  have hH : PartrecIn o.oracle fun w m =>
      ∃ y, Registers.Eval o (fstN (sndN w)) (fstN w) y ∧ Registers.Eval o y (sndN (sndN w)) m := by
    have hy : PartrecIn o.oracle fun w y => Registers.Eval o (fstN (sndN w)) (fstN w) y :=
      (PartrecIn.comp (Registers.partrecIn_eval o)
        (TotalIn.mkPair (PrimrecIn.id.snd.fst.totalIn) (PrimrecIn.id.fst.totalIn))).congr
        fun w y => by simp
    refine (PartrecIn.comp (Registers.partrecIn_eval o)
      (PartrecIn.pair hy (PrimrecIn.id.snd.snd.totalIn))).congr fun w m => ?_
    constructor
    · rintro ⟨_, ⟨y, _, hy, rfl, rfl⟩, hm⟩
      exact ⟨y, hy, by simpa using hm⟩
    · rintro ⟨y, hy, hm⟩
      exact ⟨_, ⟨y, _, hy, rfl, rfl⟩, by simpa using hm⟩
  obtain ⟨k, hk, hkz⟩ := exists_recursion hH
  refine ⟨k, hk, fun z y hy x m => ?_⟩
  rw [hkz]
  simp only [Oracle.fstN_pair, Oracle.sndN_pair]
  exact ⟨fun ⟨y', hy', hm⟩ => Registers.Eval.det hy' hy ▸ hm, fun hm => ⟨y, hy, hm⟩⟩

/-- **Theorem 42.3 in `RT(p)`**: every arrow `t : N → N` has a numeral `e` with
`q(e) = q(t(e))`, equivalently `φ_e = φ_{t(e)}`. The arrow is tracked, so it has a register index,
and `e = k(z)` is computed from that index. -/
theorem exists_fixedPoint (t : (modelNumerals.{0, v} p).N ⟶ (modelNumerals.{0, v} p).N) :
    ∃ e : ℕ, numPt p e ≫ programCover.{v} R = numPt p e ≫ t ≫ programCover.{v} R := by
  obtain ⟨α, rfl⟩ := exists_numerals_lift (V := numerals.{0, v} p) t
  obtain ⟨w, hw⟩ := R.exists_index_of_tracked (tracked_numeralsHom α)
  obtain ⟨k, -, hk⟩ := exists_fixedPoint_index (o := o)
  refine ⟨k w, ?_⟩
  rw [reassoc_of% numPt_comp_numQ]
  exact (programCover_eq_iff_eval R _ _).mpr fun _ n m =>
    hk w _ ((hw (k w) _).mpr rfl) n m

end EffectiveDomainTheory.Relative
