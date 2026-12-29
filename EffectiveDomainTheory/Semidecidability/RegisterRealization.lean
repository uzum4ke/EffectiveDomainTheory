import EffectiveDomainTheory.Programs.TrackedPrograms
import EffectiveDomainTheory.Semidecidability.OracleEnumeration
import EffectiveDomainTheory.Programs.RegisterCompilers

/-!
# Register realizations of a numerical algebra (§41)

§41 works with the numbering of partial computable functions used to present `K₁` (§3.1):
register programs, whose partial functions `φ_e` are given by the primitive-recursive predicate
`T` of (3.1). A realizability model `RT(B, A)` uses its own algebra. Both presentations are
related by translations which preserve complete partial values, including divergence, and not
codes.

`RegisterRealization p o` says that the numerical algebra `p` and the register syntax `o` present
the same computations:

* `query`: the oracle of the syntax is tracked by `p` (for the syntax without oracle it is `0`);
* `simulate`: one register program simulates the application of `p`, with its exact domain.

The other direction is a theorem for every numerical algebra (`realize`): every partial function
recursive in the oracle runs in `p` on numerals, with its exact domain. The total machine
operations are programmed by structural recursion (`Programs.Tracked.natRec`). The machine `K₁^Z`
of `EffectiveDomainTheory.Oracle` is run by the stopped machine `watch`; its first halting stage is
found by the first-hit search of Lemma 4.11, guarded by the halting program of `IsNumerical`. The
guard is what gives divergence: the fixed-point equation of a search does not exclude a spurious
value.

`Oracle.registerRealization Z` is the case `K₁^Z` with the oracle syntax `some Z`.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u

namespace EffectiveDomainTheory

open EffectiveTopos EffectiveTopos.Computability
open PartialCombinatoryAlgebra (Term)

namespace Programs

variable {A : Type u} {p : RelativePCA A}

/-! ## Arithmetic of numerals -/

theorem Tracked.mul : Tracked p (fun z : ℕ × ℕ => z.1 * z.2) :=
  Tracked.natRec (X := ℕ) (z := fun _ => 0) (c := fun w : (ℕ × ℕ) × ℕ => w.2 + w.1.1)
    (d := fun w => w.1) (Tracked.const (y := (0 : ℕ)) (numeral_mem p 0))
    (Tracked.add.comp (Tracked.snd.pair (Tracked.fst.comp Tracked.fst))) Tracked.fst
    (fun _ => rfl) fun _ _ => rfl

/-- `a < b`, for a pair `(a, b)`. -/
theorem Tracked.ltPair : Tracked p (fun z : ℕ × ℕ => decide (z.1 < z.2)) :=
  Tracked.lt.comp (Tracked.snd.pair Tracked.fst)

/-- **Coded pairing of numerals.** -/
theorem Tracked.natPair : Tracked p (fun z : ℕ × ℕ => Nat.pair z.1 z.2) := by
  refine (Tracked.ltPair.ite
    (Tracked.add.comp ((Tracked.mul.comp (Tracked.snd.pair Tracked.snd)).pair Tracked.fst))
    (Tracked.add.comp ((Tracked.add.comp ((Tracked.mul.comp (Tracked.fst.pair Tracked.fst)).pair
      Tracked.fst)).pair Tracked.snd))).congr ?_
  rintro ⟨a, b⟩
  simp [Nat.pair]

/-- One step of the enumeration of pairs. -/
theorem Tracked.nextP : Tracked p Registers.nextP := by
  refine (Tracked.ltPair.ite
    ((Tracked.succ.comp Tracked.fst).pair
      ((Tracked.ltPair.comp ((Tracked.succ.comp Tracked.fst).pair Tracked.snd)).ite Tracked.snd
        (Tracked.const (y := (0 : ℕ)) (numeral_mem p 0))))
    ((Tracked.lt.ite Tracked.fst (Tracked.const (y := (0 : ℕ)) (numeral_mem p 0))).pair
      (Tracked.succ.comp Tracked.snd))).congr ?_
  rintro ⟨a, b⟩
  simp only [Registers.nextP, Registers.nextPair, decide_eq_true_eq, Nat.succ_eq_add_one]

/-- **Coded unpairing of numerals**, by enumerating the pairs. -/
theorem Tracked.unpair : Tracked p Nat.unpair := by
  have h : Tracked p (fun w : Unit × ℕ => Registers.nextP^[w.2] (0, 0)) :=
    Tracked.natRec (X := Unit) (z := fun _ => ((0 : ℕ), (0 : ℕ)))
      (c := fun w : (Unit × ℕ) × (ℕ × ℕ) => Registers.nextP w.2) (d := fun w => w.1)
      (Tracked.const (RelativePCA.pair_mem (numeral_mem p 0) (numeral_mem p 0)))
      (Tracked.nextP.comp Tracked.snd) Tracked.fst (fun _ => rfl)
      fun _ n => Function.iterate_succ_apply' _ n _
  exact (h.comp ((Tracked.const (y := ()) p.k_mem).pair Tracked.id)).congr fun n =>
    (Registers.unpair_eq_iterate n).symm

theorem Tracked.fstN : Tracked p Oracle.fstN := Tracked.fst.comp Tracked.unpair

theorem Tracked.sndN : Tracked p Oracle.sndN := Tracked.snd.comp Tracked.unpair

end Programs

namespace Oracle

open Programs

variable {A : Type u} {p : RelativePCA A} {Z : Set ℕ}

/-! ## The machine operations in an algebra which tracks the oracle -/

/-- **The functions tracked by `p` are closed under the machine operations**, when the oracle is
tracked. -/
theorem closed_tracked (hq : Tracked p (query Z)) : Closed fun f => Tracked p (f Z) where
  const a := Tracked.const (numeral_mem p a)
  id := Tracked.id
  succ h := Tracked.succ.comp h
  pred h := (Tracked.pred.comp h).congr fun _ => Nat.pred_eq_sub_one
  fst h := Tracked.fstN.comp h
  snd h := Tracked.sndN.comp h
  query h := hq.comp h
  pair h h' := Tracked.natPair.comp (h.pair h')
  cond ht hf hg := ((tracked_isZero.comp ht).ite hf hg).congr fun n => by simp

theorem tracked_step (hq : Tracked p (query Z)) : Tracked p (step Z) := (closed_tracked hq).step

theorem tracked_latch (hq : Tracked p (query Z)) : Tracked p (latch Z) :=
  ((tracked_isZero.comp Tracked.fstN).ite Tracked.id
    ((tracked_step hq).comp Tracked.sndN)).congr fun y => by simp [latch]

theorem tracked_watch (hq : Tracked p (query Z)) :
    Tracked p (fun z : ℕ × ℕ => watch Z z.1 z.2) :=
  Tracked.natRec (X := ℕ) (z := fun y => y) (c := fun w : (ℕ × ℕ) × ℕ => latch Z w.2)
    (d := fun w => w.1) Tracked.id ((tracked_latch hq).comp Tracked.snd) Tracked.fst
    (fun _ => rfl) fun _ _ => rfl

/-- The initial state of `e · n`, for `x = ⟨e, n⟩`. -/
def start (x : ℕ) : ℕ := go (evS (fstN x) (sndN x) 0)

theorem tracked_start : Tracked p start := by
  have hP : ∀ {f g : ℕ → ℕ}, Tracked p f → Tracked p g → Tracked p fun x => Nat.pair (f x) (g x) :=
    fun hf hg => Tracked.natPair.comp (hf.pair hg)
  have hc : ∀ a : ℕ, Tracked p fun _ : ℕ => a := fun a => Tracked.const (numeral_mem p a)
  exact hP (hc 1) (hP (hc 0) (hP Tracked.fstN (hP Tracked.sndN (hc 0))))

/-- The halting bits of `e · n`, for `x = ⟨e, n⟩`: the stopped machine shows a halting state. -/
def haltBits (Z : Set ℕ) (x j : ℕ) : Bool := fstN (watch Z (start x) j) == 0

/-- The output shown by the stopped machine. -/
def shown (Z : Set ℕ) (x j : ℕ) : ℕ := sndN (watch Z (start x) j)

theorem tracked_haltBits (hq : Tracked p (query Z)) :
    Tracked p (fun z : ℕ × ℕ => haltBits Z z.1 z.2) :=
  tracked_isZero.comp (Tracked.fstN.comp ((tracked_watch hq).comp
    ((tracked_start.comp Tracked.fst).pair Tracked.snd)))

theorem tracked_shown (hq : Tracked p (query Z)) : Tracked p (fun z : ℕ × ℕ => shown Z z.1 z.2) :=
  Tracked.sndN.comp ((tracked_watch hq).comp ((tracked_start.comp Tracked.fst).pair
    Tracked.snd))

/-! ## Halting values of the stopped machine -/

theorem watch_of_halted {y : ℕ} (h : fstN y = 0) (j : ℕ) : watch Z y j = y := by
  induction j with
  | zero => rfl
  | succ j ih => change latch Z (watch Z y j) = y; simp [ih, latch, h]

/-- **A halting state shown by the stopped machine carries the halting value.** -/
theorem halts_of_watch {s j : ℕ} (h : fstN (watch Z (go s) j) = 0) :
    Halts Z s (sndN (watch Z (go s) j)) := by
  induction j generalizing s with
  | zero => simp [watch] at h
  | succ j ih =>
    rw [watch_go_succ] at h ⊢
    by_cases hs : fstN (step Z s) = 0
    · rw [watch_of_halted hs]
      exact ⟨0, hs, rfl⟩
    · cases j with
      | zero => exact absurd h hs
      | succ j =>
        rw [watch_step_succ hs] at h ⊢
        obtain ⟨i, hi⟩ := ih h
        exact ⟨i + 1, hs, hi⟩

theorem eval_iff_shown (x m : ℕ) : Eval Z (fstN x) (sndN x) m ↔
    ∃ h : ∃ j, haltBits Z x j = true, m = shown Z x (Nat.find h) := by
  have hb : ∀ j, haltBits Z x j = true ↔ fstN (watch Z (start x) j) = 0 := fun j => by
    simp [haltBits]
  constructor
  · intro hm
    have hx : ∃ j, haltBits Z x j = true := by
      obtain ⟨j, hj⟩ := (exists_watch_iff (Z := Z) _).mpr ⟨m, (eval_iff_halts _ _ _).mp hm⟩
      exact ⟨j, (hb j).mpr hj⟩
    refine ⟨hx, Eval.det hm ((eval_iff_halts _ _ _).mpr ?_)⟩
    exact halts_of_watch ((hb _).mp (Nat.find_spec hx))
  · rintro ⟨hx, rfl⟩
    exact (eval_iff_halts _ _ _).mpr (halts_of_watch ((hb _).mp (Nat.find_spec hx)))

end Oracle

namespace Relative

open Programs Oracle

variable {p : RelativePCA ℕ} {Z : Set ℕ}

/-! ## The universal machine in a numerical algebra -/

/-- `x ↦ K (t_out ⟨x, S(d_x)⟩) (h d_x)` with `d_x = c x` a name of the halting bits of `x`. -/
private def universalTerm (c h t : ℕ) : Term ℕ (Fin 1) :=
  .app (.app (.atom p.k)
      (.app (.atom t) (Term.pair p.toPartialCombinatoryAlgebra (.var 0)
        (.app (.atom (searchCode p)) (.app (.atom c) (.var 0))))))
    (.app (.atom h) (.app (.atom c) (.var 0)))

/-- **The machine `K₁^Z` runs in every numerical algebra which tracks `Z`**: on the numeral of
`⟨e, n⟩` one program returns the numeral of `φ_e^Z(n)`, and diverges exactly when it diverges. -/
theorem exists_universal (hp : IsNumerical p) (hq : Tracked p (query Z)) :
    ∃ u ∈ p.permitted, ∀ x c, c ∈ p.app u (numeral p x) ↔
      ∃ m, Oracle.Eval Z (fstN x) (sndN x) m ∧ c = numeral p m := by
  obtain ⟨tb, htb, hb⟩ := tracked_haltBits (p := p) hq
  obtain ⟨tout, hto, ho⟩ := tracked_shown (p := p) hq
  obtain ⟨h, hh, hhalt⟩ := hp.halt
  have hd : ∀ x, StreamName p (p.curryPairAt tb (numeral p x)) (haltBits Z x) := fun x j => by
    rw [p.app_curryPairAt]
    exact hb (x, j)
  refine ⟨p.abstract (0 : Fin 1) (fun _ => p.k) (universalTerm (p := p) (p.curryPair tb) h tout),
    RelativePCA.abstract_mem _ (fun _ => p.k_mem) ⟨⟨p.k_mem, hto,
      ⟨RelativePCA.curryPair_mem RelativePCA.identity_mem, trivial⟩, searchCode_mem p,
        RelativePCA.curryPair_mem htb, trivial⟩, hh, RelativePCA.curryPair_mem htb, trivial⟩,
    fun x c => ?_⟩
  simp only [universalTerm, p.app_abstract, PartialCombinatoryAlgebra.evaluate,
    PartialCombinatoryAlgebra.evaluate_pair, Part.bind_some, Function.update_self,
    p.app_curryPair]
  simp only [eval_iff_shown]
  by_cases hx : ∃ j, haltBits Z x j = true
  · obtain ⟨v, hv⟩ := Part.dom_iff_mem.mp ((hhalt _ _ (hd x)).mpr hx)
    have ho' : p.app tout (p.pair (numeral p x) (numeral p (Nat.find hx))) =
        Part.some (numeral p (shown Z x (Nat.find hx))) := ho (x, Nat.find hx)
    rw [search_spec p (hd x) hx, Part.eq_some_iff.mpr hv]
    simp only [Part.map_some, Part.bind_some, ho', p.app_kApply, p.kApply_spec]
    constructor
    · intro hc
      exact ⟨_, ⟨hx, rfl⟩, Part.mem_some_iff.mp hc⟩
    · rintro ⟨m, ⟨hx', rfl⟩, rfl⟩
      exact Part.mem_some _
  · have hn : ¬ (p.app h (p.curryPairAt tb (numeral p x))).Dom := fun k =>
      hx ((hhalt _ _ (hd x)).mp k)
    constructor
    · intro hc
      obtain ⟨f, -, hf⟩ := Part.mem_bind_iff.mp hc
      obtain ⟨v, hv, -⟩ := Part.mem_bind_iff.mp hf
      exact absurd (Part.dom_iff_mem.mpr ⟨v, hv⟩) hn
    · rintro ⟨m, ⟨hx', -⟩, -⟩
      exact absurd hx' hx

/-- **Every partial function recursive in `Z` runs in a numerical algebra which tracks `Z`**, on
numerals and with its exact domain. -/
theorem realize (hp : IsNumerical p) (hq : Tracked p (query Z)) {F : ℕ → ℕ → Prop}
    (hF : PartrecIn Z F) :
    ∃ a ∈ p.permitted, ∀ n c, c ∈ p.app a (numeral p n) ↔ ∃ m, F n m ∧ c = numeral p m := by
  obtain ⟨u, hu, hU⟩ := exists_universal hp hq
  obtain ⟨e, he⟩ := (partrecIn_iff F).mp hF
  obtain ⟨t, ht, k⟩ := (Tracked.natPair (p := p)).comp
    ((Tracked.const (y := e) (numeral_mem p e)).pair (Tracked.id (X := ℕ)))
  refine ⟨p.compose u t, by permitted, fun n c => ?_⟩
  have k' : p.app t (numeral p n) = Part.some (numeral p (Nat.pair e n)) := k n
  rw [p.app_compose, k', Part.bind_some, hU]
  simp only [fstN_pair, sndN_pair, he, algebra_app, mem_app]

/-! ## Register realizations -/

/-- **A register realization**: the numerical algebra `p` and the register syntax `o` present the
same computations. The oracle of the syntax is tracked, and one register program simulates the
application of `p` with its exact domain. -/
structure RegisterRealization (p : RelativePCA ℕ) (o : Registers.Syntax) : Prop where
  numerical : IsNumerical p
  query : Tracked p (Oracle.query o.oracle)
  simulate : ∃ w, ∀ a b c, Registers.Eval o w (Nat.pair a b) c ↔ c ∈ p.app a b

namespace RegisterRealization

variable {o : Registers.Syntax} (R : RegisterRealization p o)
include R

/-- Every register-computable partial function runs in `p`, with its exact domain. -/
theorem realize {F : ℕ → ℕ → Prop} (hF : PartrecIn o.oracle F) :
    ∃ a ∈ p.permitted, ∀ n c, c ∈ p.app a (numeral p n) ↔ ∃ m, F n m ∧ c = numeral p m :=
  Relative.realize R.numerical R.query hF

/-- **Register evaluation `⟨e, n⟩ ↦ φ_e(n)` runs in `p`.** -/
theorem realize_eval : ∃ a ∈ p.permitted, ∀ x c, c ∈ p.app a (numeral p x) ↔
    ∃ m, Registers.Eval o (fstN x) (sndN x) m ∧ c = numeral p m :=
  R.realize (Registers.partrecIn_eval o)

/-- Every total register-computable function is tracked by `p`. -/
theorem tracked {f : ℕ → ℕ} (hf : TotalIn o.oracle f) : Tracked p f := by
  obtain ⟨a, ha, h⟩ := R.realize hf
  refine ⟨a, ha, fun n => Part.eq_some_iff.mpr ((h n _).mpr ⟨_, rfl, rfl⟩)⟩

/-- Every primitive-recursive function, relative to the oracle, is tracked by `p`. -/
theorem tracked_primrec {f : ℕ → ℕ} (hf : PrimrecIn o.oracle f) : Tracked p f :=
  R.tracked hf.totalIn

end RegisterRealization

end Relative

namespace Oracle

open Programs Relative

/-- **`K₁^Z` realizes the register syntax with oracle `Z`.** The oracle is a total function
recursive in `Z`, and application is the universal function, which has a register index. -/
theorem registerRealization (Z : Set ℕ) :
    RegisterRealization (algebra Z).absolute (some Z) where
  numerical := isNumerical Z
  query := by
    obtain ⟨e, he⟩ := exists_code (PartrecIn.oracle (Z := Z))
    obtain ⟨⟨qc, -, hqc⟩, ⟨uc, -, huc⟩, -, -⟩ := isNumerical Z
    refine ⟨(algebra Z).compose qc ((algebra Z).compose e uc), trivial, fun n => ?_⟩
    change (algebra Z).app _ (numeral (algebra Z).absolute n) =
      Part.some (numeral (algebra Z).absolute (query Z n))
    rw [(algebra Z).app_compose, (algebra Z).app_compose, huc, Part.bind_some, algebra_app, he,
      Part.bind_some]
    exact hqc _
  simulate := by
    have h : PartrecIn Z fun x m => m ∈ (algebra Z).app (fstN x) (sndN x) :=
      (Oracle.partrecIn_eval universal).congr fun w m => by
        conv_lhs => rw [← pair_fst_snd w]
        exact (eval_universal _ _ _).trans mem_app.symm
    obtain ⟨w, hw⟩ := Registers.exists_index (o := some Z) h
    exact ⟨w, fun a b c => (hw (Nat.pair a b) c).symm.trans (by simp)⟩

end Oracle

end EffectiveDomainTheory
