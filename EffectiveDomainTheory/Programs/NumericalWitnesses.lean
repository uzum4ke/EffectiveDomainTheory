import EffectiveDomainTheory.Programs.NumericalIndexTheorem
import EffectiveDomainTheory.Semidecidability.RegisterSearch

/-!
# Switching and freezing: the witness transformations of Lemmas 43.1 and 43.2 (§43)

§43: "An extensional c.e. set of program indices is a c.e. set `W ⊆ N` satisfying
`φ_e = φ_d ⇒ (e ∈ W ⇔ d ∈ W)`. [...] Membership in `W` has a fixed staged semidecision, uniformly
in any additional numerical parameters. The two implementation lemmas below produce programs by
Proposition 41.3 and Theorem 42.3; neither is a premise of the intrinsic theorem."

The intrinsic theorem is `factors_iff_graphCode` (Theorem 43.3 by descent). This file gives the
explicit programs and the explicit transformations of semidecidable witnesses, on register indices.

* **Staged semidecisions with a parameter** (§43.1). A total recursive `θ` gives the hits
  `θ(a, e, s) = 0` (`StageHit`); the hit support `W_a` (`Accepts`) is extensional (`Extensional`) in
  the index `e`, for each parameter name `a`.
* **Lemma 43.1 (switching)**. By parameterized recursion (42.2) the switching program `e` emits
  the pairs of `f` until its own index is observed in `W_a`, and the pairs of `g` afterwards; it
  returns a value as soon as its pair is emitted (`eval_switchProgram`). If `f ⊆ g` and `f ∈ W_a`,
  the search for a hit at `e` terminates, `φ_e = g`, and so `g ∈ W_a` (`accepts_switchProgram`,
  `accepts_of_progSub`). The witness transformation is the search for the hit at `e`, followed by
  the search for a hit at `g` (`SwitchWitness`, `switchWitness_spec`); it is partial recursive and
  terminates on every input satisfying the premises.
* **Lemma 43.2 (freezing)**. The finite approximations `c_k` of `φ_f` form an increasing chain of
  codes of finite subgraphs of `φ_f` whose union is `φ_f` (`CodeData.chain`); each stage joins a
  newly verified finite subgraph by a searched common extension, which exists by directedness of
  the ideal `q(f)`. The freezing program emits `c_k` while its own index is not observed in `W_a`,
  and freezes at the first hit (`eval_freezeProgram`). Thus a hit exists, the frozen graph `g` is
  finite and `j(g) ∈ W_a` (`accepts_freezeProgram`, `exists_finite_of_accepts`). The witness
  transformation returns the frozen code, a hit at its canonical index `j(g)` and the stage
  verifying `g ⊆ φ_f` (`FreezeWitness`, `freezeWitness_spec`).
* **(43.1) on indices, with uniform witnesses** (`accepts_iff_exists_code`): `e ∈ W_a` exactly when
  some finite subgraph `g ⊆ φ_e` has `j(g) ∈ W_a`; the reverse transformation is switching from
  `j(g)` to `e` (`ExtendWitness`, `extendWitness_spec`). The support `S_a(g) ⇔ j(g) ∈ W_a` is upper
  (`accepts_code_mono`) and a single semidecidable relation jointly in `a` and the code of `g`
  (`decided_codeHit`).

The reasoning that the searches terminate is classical and external; the transformations
themselves are partial recursive relations, given by searches.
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
open Oracle (fstN sndN PartrecIn PrimrecIn TotalIn Decided Least exists_least exists_least_iff
  partrecIn_least partrecIn_leastOut)

variable {p : RelativePCA ℕ} {o : Registers.Syntax}

/-- Close `PrimrecIn` for a composite of the pairing projections. -/
macro "primrec_proj" : tactic =>
  `(tactic| repeat (first
    | with_reducible exact Oracle.PrimrecIn.id
    | with_reducible exact Oracle.PrimrecIn.left
    | with_reducible exact Oracle.PrimrecIn.right
    | with_reducible apply Oracle.PrimrecIn.fst
    | with_reducible apply Oracle.PrimrecIn.snd))

/-- Close `TotalIn` for a composite of the pairing projections. -/
macro "totalIn_proj" : tactic =>
  `(tactic| (with_reducible apply Oracle.PrimrecIn.totalIn) <;> primrec_proj)

/-! ## Tracked tests are decided -/

namespace RegisterRealization

variable (R : RegisterRealization p o)
include R

/-- A tracked total function is total recursive in the oracle of the register syntax. -/
theorem totalIn_of_tracked {f : ℕ → ℕ} (hf : Tracked p f) : TotalIn o.oracle f := by
  obtain ⟨w, hw⟩ := R.exists_index_of_tracked hf
  refine (PartrecIn.comp (Registers.partrecIn_eval o)
    (TotalIn.mkPair (TotalIn.const w) TotalIn.id)).congr fun n m => ?_
  simp [hw]

/-- A tracked test on triples is decided. -/
theorem decided_bits₃ {b : (ℕ × ℕ) × ℕ → Bool} (hb : Tracked p b) {f g h : ℕ → ℕ}
    (hf : TotalIn o.oracle f) (hg : TotalIn o.oracle g) (hh : TotalIn o.oracle h) :
    Decided o.oracle fun y => b ((f y, g y), h y) = true := by
  have hc : Tracked p (fun z : ℕ => ((fstN (fstN z), sndN (fstN z)), sndN z)) :=
    ((R.tracked_primrec PrimrecIn.id.fst.fst).pair (R.tracked_primrec PrimrecIn.id.fst.snd)).pair
      (R.tracked_primrec PrimrecIn.id.snd)
  have ht : Tracked p (fun z : ℕ => if b ((fstN (fstN z), sndN (fstN z)), sndN z) then 0 else 1) :=
    Tracked.ite (hb.comp hc) (Tracked.const (numeral_mem p 0)) (Tracked.const (numeral_mem p 1))
  refine ⟨_, (R.totalIn_of_tracked ht).comp (TotalIn.mkPair (TotalIn.mkPair hf hg) hh),
    fun y => ?_⟩
  simp only [Oracle.fstN_pair, Oracle.sndN_pair]
  split_ifs with k <;> simp [k]

/-- A tracked test on pairs is decided. -/
theorem decided_bits₂ {b : ℕ × ℕ → Bool} (hb : Tracked p b) {f g : ℕ → ℕ}
    (hf : TotalIn o.oracle f) (hg : TotalIn o.oracle g) :
    Decided o.oracle fun y => b (f y, g y) = true := by
  have hc : Tracked p (fun z : ℕ => (fstN z, sndN z)) :=
    (R.tracked_primrec PrimrecIn.id.fst).pair (R.tracked_primrec PrimrecIn.id.snd)
  have ht : Tracked p (fun z : ℕ => if b (fstN z, sndN z) then 0 else 1) :=
    Tracked.ite (hb.comp hc) (Tracked.const (numeral_mem p 0)) (Tracked.const (numeral_mem p 1))
  refine ⟨_, (R.totalIn_of_tracked ht).comp (TotalIn.mkPair hf hg), fun y => ?_⟩
  simp only [Oracle.fstN_pair, Oracle.sndN_pair]
  split_ifs with k <;> simp [k]

end RegisterRealization

/-! ## Staged semidecisions of index sets -/

/-- **A hit** of the staged semidecision `θ`: stage `s` accepts the index `e` under the parameter
name `a` (`0` for a hit). -/
def StageHit (θ : ℕ → ℕ) (a e s : ℕ) : Prop := θ (Nat.pair a (Nat.pair e s)) = 0

/-- **`e ∈ W_a`**: the hit support of `θ(a, e, -)`. -/
def Accepts (θ : ℕ → ℕ) (a e : ℕ) : Prop := ∃ s, StageHit θ a e s

/-- No stage before `k` accepts `e`. -/
def NoHitBefore (θ : ℕ → ℕ) (a e k : ℕ) : Prop := ∀ i < k, ¬ StageHit θ a e i

variable (o) in
/-- `φ_f ⊆ φ_g` as partial functions. -/
def ProgSub (f g : ℕ) : Prop := ∀ x m, Registers.Eval o f x m → Registers.Eval o g x m

variable (o) in
/-- `φ_f = φ_g`. -/
def ProgEq (f g : ℕ) : Prop := ∀ x m, Registers.Eval o f x m ↔ Registers.Eval o g x m

variable (o) in
/-- **`W_a` is extensional**: `φ_e = φ_d` and `e ∈ W_a` give `d ∈ W_a`. -/
def Extensional (θ : ℕ → ℕ) (a : ℕ) : Prop :=
  ∀ e d, ProgEq o e d → Accepts θ a e → Accepts θ a d

section Stages

variable {Z : Set ℕ} {θ : ℕ → ℕ}

theorem decided_hit (hθ : TotalIn Z θ) {a e s : ℕ → ℕ} (ha : TotalIn Z a) (he : TotalIn Z e)
    (hs : TotalIn Z s) : Decided Z fun y => StageHit θ (a y) (e y) (s y) :=
  Decided.zero (hθ.comp (TotalIn.mkPair ha (TotalIn.mkPair he hs)))

theorem decided_noHitBefore (hθ : TotalIn Z θ) {a e k : ℕ → ℕ} (ha : TotalIn Z a)
    (he : TotalIn Z e) (hk : TotalIn Z k) : Decided Z fun y => NoHitBefore θ (a y) (e y) (k y) := by
  have h₁ : Decided Z fun u => ¬ StageHit θ (fstN (fstN u)) (sndN (fstN u)) (sndN u) :=
    (decided_hit hθ (by totalIn_proj) (by totalIn_proj) (by totalIn_proj)).not
  refine (h₁.ball.comp (TotalIn.mkPair (TotalIn.mkPair ha he) hk)).of_iff fun y => ?_
  simp only [Oracle.fstN_pair, Oracle.sndN_pair, NoHitBefore]

end Stages

/-! ## Lemma 43.1: switching -/

section Switch

variable {θ : ℕ → ℕ}

variable (o) in
/-- **The test of the switching program** at the stage triple `j = ⟨⟨s, m⟩, k⟩`, for the self index
`e`, the parameter name `a`, the programs `f, g` and the input `x`: stage `s` of `f` emits `(x, m)`,
or the self index has been observed in `W_a` at stage `k` and stage `s` of `g` emits `(x, m)`. -/
def SwitchTest (θ : ℕ → ℕ) (e a f g x j : ℕ) : Prop :=
  Registers.T o f x (fstN (fstN j)) (sndN (fstN j)) ∨
    (StageHit θ a e (sndN j) ∧ Registers.T o g x (fstN (fstN j)) (sndN (fstN j)))

variable (o) in
/-- The graph of the switching construction on `⟨e, ⟨⟨a, ⟨f, g⟩⟩, x⟩⟩`: the value `m` of the first
emitted pair `(x, m)`. -/
def SwitchRel (θ : ℕ → ℕ) (w m : ℕ) : Prop :=
  ∃ j, Least (SwitchTest o θ (fstN w) (fstN (fstN (sndN w))) (fstN (sndN (fstN (sndN w))))
    (sndN (sndN (fstN (sndN w)))) (sndN (sndN w))) j ∧ m = sndN (fstN j)

theorem partrecIn_switchRel (hθ : TotalIn o.oracle θ) : PartrecIn o.oracle (SwitchRel o θ) := by
  have hP : Decided o.oracle fun u => SwitchTest o θ (fstN (fstN u))
      (fstN (fstN (sndN (fstN u)))) (fstN (sndN (fstN (sndN (fstN u)))))
      (sndN (sndN (fstN (sndN (fstN u))))) (sndN (sndN (fstN u))) (sndN u) := by
    unfold SwitchTest
    refine Decided.or (Registers.decided_T o ?_ ?_ ?_ ?_)
      (Decided.and (decided_hit hθ ?_ ?_ ?_) (Registers.decided_T o ?_ ?_ ?_ ?_)) <;> totalIn_proj
  refine (partrecIn_leastOut hP (u := fun u => sndN (fstN (sndN u))) (by totalIn_proj)).congr
    fun w m => ?_
  unfold SwitchRel
  simp only [Oracle.fstN_pair, Oracle.sndN_pair]

theorem exists_switchProgram (hθ : TotalIn o.oracle θ) :
    ∃ sw : ℕ → ℕ, PrimrecIn o.oracle sw ∧ ∀ z x m,
      Registers.Eval o (sw z) x m ↔ SwitchRel o θ (Nat.pair (sw z) (Nat.pair z x)) m :=
  exists_recursion (o := o) (partrecIn_switchRel hθ)

/-- **The switching program** `z = ⟨a, ⟨f, g⟩⟩ ↦ e`, by parameterized recursion (42.2). -/
def switchProgram (hθ : TotalIn o.oracle θ) : ℕ → ℕ := (exists_switchProgram hθ).choose

theorem primrec_switchProgram (hθ : TotalIn o.oracle θ) :
    PrimrecIn o.oracle (switchProgram hθ) :=
  (exists_switchProgram hθ).choose_spec.1

theorem switchProgram_spec (hθ : TotalIn o.oracle θ) (z x m : ℕ) :
    Registers.Eval o (switchProgram hθ z) x m ↔
      SwitchRel o θ (Nat.pair (switchProgram hθ z) (Nat.pair z x)) m :=
  (exists_switchProgram hθ).choose_spec.2 z x m

/-- **The switching program computes `f` until its own index is observed in `W_a`, and `g`
afterwards**: for `f ⊆ g`, `φ_e(x) = m ⇔ f(x) = m ∨ (e ∈ W_a ∧ g(x) = m)`. The emitted graph is
functional because every pre-switch pair belongs to `f ⊆ g`. -/
theorem eval_switchProgram (hθ : TotalIn o.oracle θ) {a f g : ℕ} (hfg : ProgSub o f g)
    (x m : ℕ) :
    Registers.Eval o (switchProgram hθ (Nat.pair a (Nat.pair f g))) x m ↔
      Registers.Eval o f x m ∨
        (Accepts θ a (switchProgram hθ (Nat.pair a (Nat.pair f g))) ∧ Registers.Eval o g x m) := by
  rw [switchProgram_spec]
  unfold SwitchRel
  simp only [Oracle.fstN_pair, Oracle.sndN_pair]
  refine (exists_least_iff fun j j' hj hj' => ?_).trans ⟨?_, ?_⟩
  · have k : ∀ i, SwitchTest o θ (switchProgram hθ (Nat.pair a (Nat.pair f g))) a f g x i →
        Registers.Eval o g x (sndN (fstN i)) := by
      rintro i (h | ⟨-, h⟩)
      · exact hfg _ _ ⟨_, h⟩
      · exact ⟨_, h⟩
    exact (k j hj).det (k j' hj')
  · rintro ⟨j, hj | ⟨hk, hj⟩, rfl⟩
    · exact Or.inl ⟨_, hj⟩
    · exact Or.inr ⟨⟨_, hk⟩, _, hj⟩
  · rintro (⟨s, hs⟩ | ⟨⟨k, hk⟩, s, hs⟩)
    · exact ⟨Nat.pair (Nat.pair s m) 0, Or.inl (by simpa using hs), by simp⟩
    · exact ⟨Nat.pair (Nat.pair s m) k, Or.inr ⟨by simpa using hk, by simpa using hs⟩, by simp⟩

/-- **The switch terminates and computes `g`**: if `W_a` is extensional, `f ⊆ g` and `f ∈ W_a`,
then the switching program lies in `W_a`, and it computes `g`. If the hit never occurs, `φ_e = f`,
and extensionality with `f ∈ W_a` gives `e ∈ W_a`, a contradiction. -/
theorem accepts_switchProgram (hθ : TotalIn o.oracle θ) {a f g : ℕ}
    (hext : Extensional o θ a) (hfg : ProgSub o f g) (hf : Accepts θ a f) :
    Accepts θ a (switchProgram hθ (Nat.pair a (Nat.pair f g))) ∧
      ProgEq o (switchProgram hθ (Nat.pair a (Nat.pair f g))) g := by
  have he : Accepts θ a (switchProgram hθ (Nat.pair a (Nat.pair f g))) := by
    by_contra hne
    refine hne (hext f _ (fun x m => ?_) hf)
    rw [eval_switchProgram hθ hfg]
    simp [hne]
  refine ⟨he, fun x m => ?_⟩
  rw [eval_switchProgram hθ hfg]
  exact ⟨fun h => h.elim (hfg x m) And.right, fun h => Or.inr ⟨he, h⟩⟩

/-- **Lemma 43.1 (Monotonicity from extensionality).** If `f ⊆ g` and `f ∈ A`, then `g ∈ A`. -/
theorem accepts_of_progSub (hθ : TotalIn o.oracle θ) {a f g : ℕ} (hext : Extensional o θ a)
    (hfg : ProgSub o f g) (hf : Accepts θ a f) : Accepts θ a g :=
  hext _ _ (accepts_switchProgram hθ hext hfg hf).2 (accepts_switchProgram hθ hext hfg hf).1

/-- **The switching witness transformation** on `⟨⟨a, ⟨f, g⟩⟩, s⟩`: the first hit `k` at the
switching program, followed by the first hit `t` at `g`; the output is `⟨k, t⟩`. -/
def SwitchWitness (hθ : TotalIn o.oracle θ) (X y : ℕ) : Prop :=
  ∃ k t, Least (StageHit θ (fstN (fstN X)) (switchProgram hθ (fstN X))) k ∧
    Least (StageHit θ (fstN (fstN X)) (sndN (sndN (fstN X)))) t ∧ y = Nat.pair k t

theorem partrecIn_switchWitness (hθ : TotalIn o.oracle θ) :
    PartrecIn o.oracle (SwitchWitness hθ) := by
  have h₁ := partrecIn_least (Z := o.oracle) (P := fun u =>
    StageHit θ (fstN (fstN (fstN u))) (switchProgram hθ (fstN (fstN u))) (sndN u))
    (decided_hit hθ (by totalIn_proj)
      ((primrec_switchProgram hθ).totalIn.comp (by totalIn_proj)) (by totalIn_proj))
  have h₂ := partrecIn_least (Z := o.oracle) (P := fun u =>
    StageHit θ (fstN (fstN (fstN u))) (sndN (sndN (fstN (fstN u)))) (sndN u))
    (decided_hit hθ (by totalIn_proj) (by totalIn_proj) (by totalIn_proj))
  refine (PartrecIn.pair h₁ h₂).congr fun X y => ?_
  unfold SwitchWitness
  simp only [Oracle.fstN_pair, Oracle.sndN_pair]

/-- **Lemma 43.1, the uniform witness transformation**: on every input satisfying the premises
(`W_a` extensional, `f ⊆ g`, and a hit `s` at `f`) the switching witness transformation
terminates, and every output is a hit at the switching program followed by a hit at `g`. -/
theorem switchWitness_spec (hθ : TotalIn o.oracle θ) {a f g s : ℕ} (hext : Extensional o θ a)
    (hfg : ProgSub o f g) (hs : StageHit θ a f s) :
    (∃ y, SwitchWitness hθ (Nat.pair (Nat.pair a (Nat.pair f g)) s) y) ∧
      ∀ y, SwitchWitness hθ (Nat.pair (Nat.pair a (Nat.pair f g)) s) y →
        StageHit θ a (switchProgram hθ (Nat.pair a (Nat.pair f g))) (fstN y) ∧
          StageHit θ a g (sndN y) := by
  obtain ⟨he, heq⟩ := accepts_switchProgram hθ hext hfg ⟨s, hs⟩
  have hg := hext _ _ heq he
  unfold SwitchWitness
  simp only [Oracle.fstN_pair, Oracle.sndN_pair]
  refine ⟨?_, ?_⟩
  · obtain ⟨k, hk⟩ := exists_least he
    obtain ⟨t, ht⟩ := exists_least hg
    exact ⟨_, k, t, hk, ht, rfl⟩
  · rintro _ ⟨k, t, hk, ht, rfl⟩
    simp only [Oracle.fstN_pair, Oracle.sndN_pair]
    exact ⟨hk.1, ht.1⟩

end Switch

/-! ## The recursive tests on codes of finite graphs -/

/-- **The recursive tests on list codes of finite graphs** (§41.1): membership `(n, m) ∈ ν(l)`,
equality and inclusion of enumerated graphs, the verification stream `θ_e(ν(l), s)`, and a code of
the empty graph. -/
structure CodeData (R : RegisterRealization p o) where
  /-- `(n, m) ∈ ν(l)`. -/
  δ : (ℕ × ℕ) × ℕ → Bool
  tracked_δ : Tracked p δ
  graphDecision : GraphDecision.{v} p δ
  /-- `ν(l) = ν(l')`. -/
  E : ℕ × ℕ → Bool
  tracked_E : Tracked p E
  enumEqDecision : EnumEqDecision.{v} p E
  /-- `ν(l) ⊆ φ_e` verified at stage `s`. -/
  Θ : (ℕ × ℕ) × ℕ → Bool
  tracked_Θ : Tracked p Θ
  verifyBits : VerifyBits.{v} R Θ
  /-- `ν(l) ⊆ ν(l')`. -/
  I : ℕ × ℕ → Bool
  tracked_I : Tracked p I
  inclDecision : InclDecision.{v} p I
  /-- A code of the empty graph. -/
  c₀ : ℕ
  empty : ∀ n m, δ ((n, m), c₀) = false

theorem nonempty_codeData (R : RegisterRealization p o) : Nonempty (CodeData.{v} R) := by
  obtain ⟨δ, hδt, hδ⟩ := exists_graphDecision.{v} p
  obtain ⟨E, hEt, hE⟩ := exists_enumEqDecision.{v} p
  obtain ⟨Θ, hΘt, hΘ⟩ := exists_verifyBits.{v} R
  obtain ⟨I, hIt, hI⟩ := exists_inclDecision.{v} p
  obtain ⟨c₀, hc₀⟩ := exists_emptyCode R hδ
  exact ⟨⟨δ, hδt, hδ, E, hEt, hE, Θ, hΘt, hΘ, I, hIt, hI, c₀, hc₀⟩⟩

namespace CodeData

variable {R : RegisterRealization p o} (D : CodeData.{v} R)

/-- **The canonical index `j(ν(l))`** of an enumerated finite graph. -/
def code (l : ℕ) : ℕ := listCode R D.tracked_δ D.enumEqDecision l

theorem totalIn_code : TotalIn o.oracle D.code :=
  totalIn_listCode R D.tracked_δ D.enumEqDecision D.tracked_E

/-- `φ_{j(ν(l))} = ν(l)`. -/
theorem eval_code (l x m : ℕ) : Registers.Eval o (D.code l) x m ↔ D.δ ((x, m), l) = true :=
  (eval_graphProgram R D.graphDecision D.tracked_δ _ x m).trans
    (graphDecision_congr D.graphDecision (canon_spec D.enumEqDecision l) x m)

theorem incl_iff (l l' : ℕ) :
    D.I (l, l') = true ↔ ∀ n m, D.δ ((n, m), l) = true → D.δ ((n, m), l') = true := by
  have k := (D.inclDecision (cstN (numerals.{0, v} p) l) (cstN _ l')).symm.trans
    (relates_enum_iff D.graphDecision _ _)
  exact ⟨fun h => k.mp (fun _ => h) (ULift.up 0), fun h => k.mpr (fun _ => h) (ULift.up 0)⟩

/-- `ν(l) ⊆ φ_e` exactly when some stage verifies it. -/
theorem exists_Θ_iff (e l : ℕ) :
    (∃ s, D.Θ ((e, l), s) = true) ↔
      ∀ n m, D.δ ((n, m), l) = true → Registers.Eval o e n m :=
  exists_verifyBits_iff D.verifyBits D.graphDecision e l

/-! ### The chain of finite approximations -/

/-- **The test of a stage** of the approximations of `φ_f`, at `k = ⟨l, s⟩` with current code `c`
and candidate `j = ⟨l', t⟩`: if stage `s` verifies `ν(l) ⊆ φ_f`, then `ν(l')` contains `ν(c)` and
`ν(l)` and stage `t` verifies `ν(l') ⊆ φ_f`; otherwise `l' = c`. -/
def StepTest (f k c j : ℕ) : Prop :=
  (D.Θ ((f, fstN k), sndN k) = true ∧ D.I (c, fstN j) = true ∧ D.I (fstN k, fstN j) = true ∧
      D.Θ ((f, fstN j), sndN j) = true) ∨
    (D.Θ ((f, fstN k), sndN k) = false ∧ fstN j = c)

open Classical in
/-- The next code: the code of the least witness of the stage test. -/
def chainStep (f k c : ℕ) : ℕ :=
  if h : ∃ j, D.StepTest f k c j then fstN (Classical.choose (exists_least h)) else c

/-- **The finite approximations** `c_k` of `φ_f`: from the empty graph, each stage joins a newly
verified finite subgraph by a searched common extension. -/
def chain (f : ℕ) : ℕ → ℕ
  | 0 => D.c₀
  | k + 1 => D.chainStep f k (chain f k)

theorem chainStep_eq {f k c j : ℕ} (hj : Least (D.StepTest f k c) j) :
    D.chainStep f k c = fstN j := by
  unfold chainStep
  split
  · next h => exact congrArg fstN ((Classical.choose_spec (exists_least h)).unique hj)
  · next h => exact absurd ⟨j, hj.1⟩ h

theorem exists_chainStep {f k c : ℕ} (h : ∃ j, D.StepTest f k c j) :
    ∃ j, Least (D.StepTest f k c) j ∧ D.chainStep f k c = fstN j := by
  obtain ⟨j, hj⟩ := exists_least h
  exact ⟨j, hj, D.chainStep_eq hj⟩

/-- **A stage has a witness while the current code approximates `φ_f`**: a common extension of two
finite subgraphs of `φ_f` inside `φ_f` exists by directedness of the ideal `q(f)`, and it is
verified at some stage. -/
theorem exists_stepTest {f k c : ℕ}
    (hc : ∀ n m, D.δ ((n, m), c) = true → Registers.Eval o f n m) :
    ∃ j, D.StepTest f k c j := by
  cases hk : D.Θ ((f, fstN k), sndN k)
  · exact ⟨Nat.pair c 0, Or.inr ⟨hk, by simp⟩⟩
  · have hl := (D.exists_Θ_iff f (fstN k)).mp ⟨_, hk⟩
    obtain ⟨l₃, h₃, h₁, h₂⟩ := exists_upperCode R D.graphDecision hc hl
    obtain ⟨t, ht⟩ := (D.exists_Θ_iff f l₃).mpr h₃
    refine ⟨Nat.pair l₃ t, Or.inl ⟨hk, ?_, ?_, ?_⟩⟩ <;>
      simp only [Oracle.fstN_pair, Oracle.sndN_pair, D.incl_iff]
    · exact h₁
    · exact h₂
    · exact ht

theorem sub_of_stepTest {f k c j : ℕ}
    (hc : ∀ n m, D.δ ((n, m), c) = true → Registers.Eval o f n m) (hj : D.StepTest f k c j) :
    ∀ n m, D.δ ((n, m), fstN j) = true → Registers.Eval o f n m := by
  rcases hj with ⟨-, -, -, ht⟩ | ⟨-, he⟩
  · exact (D.exists_Θ_iff f _).mp ⟨_, ht⟩
  · rw [he]
    exact hc

theorem le_of_stepTest {f k c j : ℕ} (hj : D.StepTest f k c j) :
    ∀ n m, D.δ ((n, m), c) = true → D.δ ((n, m), fstN j) = true := by
  rcases hj with ⟨-, hc, -, -⟩ | ⟨-, he⟩
  · exact (D.incl_iff _ _).mp hc
  · rw [he]
    exact fun _ _ h => h

/-- **The approximations are finite subgraphs of `φ_f`.** -/
theorem chain_sub (f k : ℕ) :
    ∀ n m, D.δ ((n, m), D.chain f k) = true → Registers.Eval o f n m := by
  induction k with
  | zero =>
    intro n m h
    change D.δ ((n, m), D.c₀) = true at h
    rw [D.empty] at h
    cases h
  | succ k ih =>
    obtain ⟨j, hj, he⟩ := D.exists_chainStep (D.exists_stepTest (k := k) ih)
    change ∀ n m, D.δ ((n, m), D.chainStep f k (D.chain f k)) = true → _
    rw [he]
    exact D.sub_of_stepTest ih hj.1

theorem exists_chain_succ (f k : ℕ) :
    ∃ j, Least (D.StepTest f k (D.chain f k)) j ∧ D.chain f (k + 1) = fstN j :=
  D.exists_chainStep (D.exists_stepTest (D.chain_sub f k))

/-- **The approximations increase.** -/
theorem chain_le_succ (f k : ℕ) :
    ∀ n m, D.δ ((n, m), D.chain f k) = true → D.δ ((n, m), D.chain f (k + 1)) = true := by
  obtain ⟨j, hj, he⟩ := D.exists_chain_succ f k
  rw [he]
  exact D.le_of_stepTest hj.1

theorem chain_mono (f : ℕ) {k k' : ℕ} (hkk : k ≤ k') :
    ∀ n m, D.δ ((n, m), D.chain f k) = true → D.δ ((n, m), D.chain f k') = true := by
  induction hkk with
  | refl => exact fun _ _ h => h
  | step _ ih => exact fun n m h => D.chain_le_succ f _ n m (ih n m h)

/-- **The approximations exhaust `φ_f`**: a pair of `φ_f` lies in the code `l` of a finite subgraph
of `φ_f` (the graph is the union of the ideal), verified at a stage `s`; the stage `⟨l, s⟩` joins
`ν(l)`. -/
theorem exists_chain_of_eval {f n m : ℕ} (h : Registers.Eval o f n m) :
    ∃ k, D.δ ((n, m), D.chain f k) = true := by
  obtain ⟨l, hl, hnm⟩ := exists_code_of_eval R D.graphDecision h
  obtain ⟨s, hs⟩ := (D.exists_Θ_iff f l).mpr hl
  obtain ⟨j, hj, he⟩ := D.exists_chain_succ f (Nat.pair l s)
  refine ⟨Nat.pair l s + 1, ?_⟩
  rw [he]
  rcases hj.1 with ⟨-, -, hlj, -⟩ | ⟨hf, -⟩
  · simp only [Oracle.fstN_pair] at hlj
    exact (D.incl_iff _ _).mp hlj n m hnm
  · simp only [Oracle.fstN_pair, Oracle.sndN_pair, hs] at hf
    cases hf

/-- One stage, as a partial recursive function of `⟨f, ⟨k, c⟩⟩`. -/
theorem partrecIn_chainStep :
    PartrecIn o.oracle fun y c' =>
      ∃ j, Least (D.StepTest (fstN y) (fstN (sndN y)) (sndN (sndN y))) j ∧ c' = fstN j := by
  have hk : Decided o.oracle fun u =>
      D.Θ ((fstN (fstN u), fstN (fstN (sndN (fstN u)))), sndN (fstN (sndN (fstN u)))) = true :=
    R.decided_bits₃ D.tracked_Θ (by totalIn_proj) (by totalIn_proj) (by totalIn_proj)
  have hP : Decided o.oracle fun u => D.StepTest (fstN (fstN u)) (fstN (sndN (fstN u)))
      (sndN (sndN (fstN u))) (sndN u) := by
    unfold StepTest
    refine Decided.or (hk.and ((R.decided_bits₂ D.tracked_I ?_ ?_).and
      ((R.decided_bits₂ D.tracked_I ?_ ?_).and (R.decided_bits₃ D.tracked_Θ ?_ ?_ ?_))))
      ((hk.not.of_iff fun u => by simp).and (Decided.eq ?_ ?_)) <;> totalIn_proj
  refine (partrecIn_leastOut hP (u := fun u => fstN (sndN u)) (by totalIn_proj)).congr
    fun y c' => ?_
  simp only [Oracle.fstN_pair, Oracle.sndN_pair]

/-- **The approximations are total recursive** jointly in `⟨f, k⟩`: a primitive recursion whose
step is a search, terminating along the chain. -/
theorem totalIn_chain : TotalIn o.oracle fun y => D.chain (fstN y) (sndN y) := by
  refine (PartrecIn.prec (TotalIn.const D.c₀) D.partrecIn_chainStep).congr fun y m => ?_
  change _ ↔ m = D.chain (fstN y) (sndN y)
  generalize fstN y = f
  generalize sndN y = k
  induction k generalizing m with
  | zero =>
    constructor
    · rintro ⟨h⟩
      exact h
    · exact fun h => .zero h
  | succ k ih =>
    constructor
    · intro h
      cases h with
      | succ h₁ h₂ =>
        obtain rfl := (ih _).mp h₁
        simp only [Oracle.fstN_pair, Oracle.sndN_pair] at h₂
        obtain ⟨j, hj, rfl⟩ := h₂
        exact (D.chainStep_eq hj).symm
    · rintro rfl
      obtain ⟨j, hj, he⟩ := D.exists_chain_succ f k
      refine .succ ((ih _).mpr rfl) ?_
      simp only [Oracle.fstN_pair, Oracle.sndN_pair]
      exact ⟨j, hj, he⟩

theorem totalIn_chain₂ {f k : ℕ → ℕ} (hf : TotalIn o.oracle f) (hk : TotalIn o.oracle k) :
    TotalIn o.oracle fun y => D.chain (f y) (k y) :=
  (D.totalIn_chain.comp (TotalIn.mkPair hf hk)).congr fun _ _ => by simp

/-! ### Lemma 43.2: freezing -/

variable {θ : ℕ → ℕ}

/-- **The test of the freezing program** at `j = ⟨k, m⟩`, for the self index `e`, the parameter
name `a`, the program `f` and the input `x`: `(x, m)` lies in the approximation `c_k` of `φ_f`, and
no stage before `k` has observed `e` in `W_a`. -/
def FreezeTest (θ : ℕ → ℕ) (e a f x j : ℕ) : Prop :=
  D.δ ((x, sndN j), D.chain f (fstN j)) = true ∧ NoHitBefore θ a e (fstN j)

/-- The graph of the freezing construction on `⟨e, ⟨⟨a, f⟩, x⟩⟩`. -/
def FreezeRel (θ : ℕ → ℕ) (w m : ℕ) : Prop :=
  ∃ j, Least (D.FreezeTest θ (fstN w) (fstN (fstN (sndN w))) (sndN (fstN (sndN w)))
    (sndN (sndN w))) j ∧ m = sndN j

theorem partrecIn_freezeRel (hθ : TotalIn o.oracle θ) : PartrecIn o.oracle (D.FreezeRel θ) := by
  have hP : Decided o.oracle fun u => D.FreezeTest θ (fstN (fstN u))
      (fstN (fstN (sndN (fstN u)))) (sndN (fstN (sndN (fstN u)))) (sndN (sndN (fstN u)))
      (sndN u) := by
    unfold FreezeTest
    exact (R.decided_bits₃ D.tracked_δ (by totalIn_proj) (by totalIn_proj)
      (D.totalIn_chain₂ (by totalIn_proj) (by totalIn_proj))).and
      (decided_noHitBefore hθ (by totalIn_proj) (by totalIn_proj) (by totalIn_proj))
  refine (partrecIn_leastOut hP (u := fun u => sndN (sndN u)) (by totalIn_proj)).congr
    fun w m => ?_
  unfold FreezeRel
  simp only [Oracle.fstN_pair, Oracle.sndN_pair]

theorem exists_freezeProgram (hθ : TotalIn o.oracle θ) :
    ∃ fz : ℕ → ℕ, PrimrecIn o.oracle fz ∧ ∀ z x m,
      Registers.Eval o (fz z) x m ↔ D.FreezeRel θ (Nat.pair (fz z) (Nat.pair z x)) m :=
  exists_recursion (o := o) (D.partrecIn_freezeRel hθ)

/-- **The freezing program** `z = ⟨a, f⟩ ↦ e`, by parameterized recursion (42.2). -/
def freezeProgram (hθ : TotalIn o.oracle θ) : ℕ → ℕ := (D.exists_freezeProgram hθ).choose

theorem primrec_freezeProgram (hθ : TotalIn o.oracle θ) :
    PrimrecIn o.oracle (D.freezeProgram hθ) :=
  (D.exists_freezeProgram hθ).choose_spec.1

theorem freezeProgram_spec (hθ : TotalIn o.oracle θ) (z x m : ℕ) :
    Registers.Eval o (D.freezeProgram hθ z) x m ↔
      D.FreezeRel θ (Nat.pair (D.freezeProgram hθ z) (Nat.pair z x)) m :=
  (D.exists_freezeProgram hθ).choose_spec.2 z x m

/-- **The freezing program emits the approximations of `φ_f` until its own index is observed in
`W_a`**, and nothing further: `φ_e(x) = m ⇔ ∃k. (x, m) ∈ c_k ∧ no stage before k accepts e`. -/
theorem eval_freezeProgram (hθ : TotalIn o.oracle θ) {a f : ℕ} (x m : ℕ) :
    Registers.Eval o (D.freezeProgram hθ (Nat.pair a f)) x m ↔
      ∃ k, D.δ ((x, m), D.chain f k) = true ∧
        NoHitBefore θ a (D.freezeProgram hθ (Nat.pair a f)) k := by
  rw [freezeProgram_spec]
  unfold FreezeRel
  simp only [Oracle.fstN_pair, Oracle.sndN_pair]
  refine (exists_least_iff fun j j' hj hj' => ?_).trans ⟨?_, ?_⟩
  · obtain ⟨h₁, -⟩ := hj
    obtain ⟨h₂, -⟩ := hj'
    exact graphDecision_functional D.graphDecision
      (D.chain_mono f (le_max_left (fstN j) (fstN j')) _ _ h₁)
      (D.chain_mono f (le_max_right (fstN j) (fstN j')) _ _ h₂)
  · rintro ⟨j, ⟨hj, hn⟩, rfl⟩
    exact ⟨fstN j, hj, hn⟩
  · rintro ⟨k, hk, hn⟩
    exact ⟨Nat.pair k m, ⟨by simpa using hk, by simpa using hn⟩, by simp⟩

/-- **The freeze terminates and computes a finite subgraph of `φ_f`**: if `W_a` is extensional and
`f ∈ W_a`, the freezing program lies in `W_a`, and at its first hit `k₀` it computes the frozen
finite graph `ν(c_{k₀})`. If there is no hit, `φ_e = f`, contradicting extensionality and
`f ∈ W_a`. -/
theorem accepts_freezeProgram (hθ : TotalIn o.oracle θ) {a f : ℕ} (hext : Extensional o θ a)
    (hf : Accepts θ a f) :
    Accepts θ a (D.freezeProgram hθ (Nat.pair a f)) ∧
      ∀ k₀, Least (StageHit θ a (D.freezeProgram hθ (Nat.pair a f))) k₀ →
        ProgEq o (D.freezeProgram hθ (Nat.pair a f)) (D.code (D.chain f k₀)) := by
  have hacc : Accepts θ a (D.freezeProgram hθ (Nat.pair a f)) := by
    by_contra hne
    have hno : ∀ k, NoHitBefore θ a (D.freezeProgram hθ (Nat.pair a f)) k :=
      fun k i _ hi => hne ⟨i, hi⟩
    refine hne (hext f _ (fun x m => ?_) hf)
    rw [D.eval_freezeProgram hθ]
    constructor
    · intro h
      obtain ⟨k, hk⟩ := D.exists_chain_of_eval h
      exact ⟨k, hk, hno k⟩
    · rintro ⟨k, hk, -⟩
      exact D.chain_sub f k x m hk
  refine ⟨hacc, fun k₀ hk₀ x m => ?_⟩
  rw [D.eval_freezeProgram hθ, D.eval_code]
  constructor
  · rintro ⟨k, hk, hn⟩
    have hle : k ≤ k₀ := by
      by_contra hlt
      exact hn k₀ (lt_of_not_ge hlt) hk₀.1
    exact D.chain_mono f hle x m hk
  · intro h
    exact ⟨k₀, h, hk₀.2⟩

/-- **Lemma 43.2 (Finite witness extraction).** If `f ∈ A`, some finite subgraph `g ⊆ f` belongs
to `A`: `j(g) ∈ W_a`. -/
theorem exists_finite_of_accepts (hθ : TotalIn o.oracle θ) {a f : ℕ} (hext : Extensional o θ a)
    (hf : Accepts θ a f) :
    ∃ l, (∀ n m, D.δ ((n, m), l) = true → Registers.Eval o f n m) ∧ Accepts θ a (D.code l) := by
  obtain ⟨hacc, heq⟩ := D.accepts_freezeProgram hθ hext hf
  obtain ⟨k₀, hk₀⟩ := exists_least hacc
  exact ⟨D.chain f k₀, D.chain_sub f k₀, hext _ _ (heq k₀ hk₀) hacc⟩

/-- **The freezing witness transformation** on `⟨⟨a, f⟩, s⟩`: the first hit `k₀` at the freezing
program, the recorded code `l = c_{k₀}`, the first hit `t` at its canonical index `j(ν(l))`, and the
first stage `t'` verifying `ν(l) ⊆ φ_f`; the output is `⟨l, ⟨t, t'⟩⟩`. -/
def FreezeWitness (hθ : TotalIn o.oracle θ) (X y : ℕ) : Prop :=
  ∃ k₀ t t', Least (StageHit θ (fstN (fstN X)) (D.freezeProgram hθ (fstN X))) k₀ ∧
    Least (StageHit θ (fstN (fstN X)) (D.code (D.chain (sndN (fstN X)) k₀))) t ∧
    Least (fun t' => D.Θ ((sndN (fstN X), D.chain (sndN (fstN X)) k₀), t') = true) t' ∧
    y = Nat.pair (D.chain (sndN (fstN X)) k₀) (Nat.pair t t')

theorem partrecIn_freezeWitness (hθ : TotalIn o.oracle θ) :
    PartrecIn o.oracle (D.FreezeWitness hθ) := by
  -- The first hit `k₀`, paired with the input.
  have h₁ := PartrecIn.pair TotalIn.id (partrecIn_least (Z := o.oracle) (P := fun u =>
    StageHit θ (fstN (fstN (fstN u))) (D.freezeProgram hθ (fstN (fstN u))) (sndN u))
    (decided_hit hθ (by totalIn_proj)
      ((D.primrec_freezeProgram hθ).totalIn.comp (by totalIn_proj)) (by totalIn_proj)))
  -- On `w = ⟨X, k₀⟩`: the code `c_{k₀}`, and the two searches.
  have hl : TotalIn o.oracle fun w => D.chain (sndN (fstN (fstN w))) (sndN w) :=
    D.totalIn_chain₂ (by totalIn_proj) (by totalIn_proj)
  have ht := partrecIn_least (Z := o.oracle) (P := fun u =>
    StageHit θ (fstN (fstN (fstN (fstN u)))) (D.code (D.chain (sndN (fstN (fstN (fstN u))))
      (sndN (fstN u)))) (sndN u))
    (decided_hit hθ (by totalIn_proj)
      (D.totalIn_code.comp (D.totalIn_chain₂ (by totalIn_proj) (by totalIn_proj)))
      (by totalIn_proj))
  have ht' := partrecIn_least (Z := o.oracle) (P := fun u =>
    D.Θ ((sndN (fstN (fstN (fstN u))), D.chain (sndN (fstN (fstN (fstN u)))) (sndN (fstN u))),
      sndN u) = true)
    (R.decided_bits₃ D.tracked_Θ (by totalIn_proj)
      (D.totalIn_chain₂ (by totalIn_proj) (by totalIn_proj)) (by totalIn_proj))
  refine (PartrecIn.comp (PartrecIn.pair hl (PartrecIn.pair ht ht')) h₁).congr fun X y => ?_
  unfold FreezeWitness
  simp only [Oracle.fstN_pair, Oracle.sndN_pair]
  constructor
  · rintro ⟨_, ⟨_, k₀, rfl, hk, rfl⟩, _, _, rfl, ⟨t, t', ht, ht', rfl⟩, rfl⟩
    simp only [Oracle.fstN_pair, Oracle.sndN_pair] at ht ht' ⊢
    exact ⟨k₀, t, t', hk, ht, ht', rfl⟩
  · rintro ⟨k₀, t, t', hk, ht, ht', rfl⟩
    refine ⟨_, ⟨_, k₀, rfl, hk, rfl⟩, _, _, rfl, ⟨t, t', ?_, ?_, rfl⟩, ?_⟩
    · simpa only [Oracle.fstN_pair, Oracle.sndN_pair] using ht
    · simpa only [Oracle.fstN_pair, Oracle.sndN_pair] using ht'
    · simp only [Oracle.fstN_pair, Oracle.sndN_pair]

/-- **Lemma 43.2, the uniform witness transformation**: on every input satisfying the premises
(`W_a` extensional and a hit `s` at `f`) the freezing witness transformation terminates, and every
output `⟨l, ⟨t, t'⟩⟩` consists of a code `l` of a finite subgraph of `φ_f`, a hit `t` at its
canonical index `j(ν(l))`, and the stage `t'` verifying `ν(l) ⊆ φ_f`. -/
theorem freezeWitness_spec (hθ : TotalIn o.oracle θ) {a f s : ℕ} (hext : Extensional o θ a)
    (hs : StageHit θ a f s) :
    (∃ y, D.FreezeWitness hθ (Nat.pair (Nat.pair a f) s) y) ∧
      ∀ y, D.FreezeWitness hθ (Nat.pair (Nat.pair a f) s) y →
        (∀ n m, D.δ ((n, m), fstN y) = true → Registers.Eval o f n m) ∧
          StageHit θ a (D.code (fstN y)) (fstN (sndN y)) ∧
            D.Θ ((f, fstN y), sndN (sndN y)) = true := by
  obtain ⟨hacc, heq⟩ := D.accepts_freezeProgram hθ hext ⟨s, hs⟩
  unfold FreezeWitness
  simp only [Oracle.fstN_pair, Oracle.sndN_pair]
  refine ⟨?_, ?_⟩
  · obtain ⟨k₀, hk₀⟩ := exists_least hacc
    obtain ⟨t, ht⟩ := exists_least (hext _ _ (heq k₀ hk₀) hacc)
    obtain ⟨t', ht'⟩ := exists_least ((D.exists_Θ_iff f _).mpr (D.chain_sub f k₀))
    exact ⟨_, k₀, t, t', hk₀, ht, ht', rfl⟩
  · rintro _ ⟨k₀, t, t', -, ht, ht', rfl⟩
    simp only [Oracle.fstN_pair, Oracle.sndN_pair]
    exact ⟨D.chain_sub f k₀, ht.1, ht'.1⟩

/-! ### (43.1) on indices, with uniform witnesses -/

/-- **(43.1) on program indices**: for an extensional `W_a`, `e ∈ W_a` exactly when some finite
subgraph `g ⊆ φ_e` has `j(g) ∈ W_a`. Freezing gives the forward direction and switching from
`j(g)` to `e` the reverse. -/
theorem accepts_iff_exists_code (hθ : TotalIn o.oracle θ) {a e : ℕ} (hext : Extensional o θ a) :
    Accepts θ a e ↔
      ∃ l, (∀ n m, D.δ ((n, m), l) = true → Registers.Eval o e n m) ∧ Accepts θ a (D.code l) :=
  ⟨D.exists_finite_of_accepts hθ hext, fun ⟨_, hl, hacc⟩ =>
    accepts_of_progSub hθ hext (fun x m h => hl x m ((D.eval_code _ x m).mp h)) hacc⟩

/-- **The support `S_a(g) ⇔ j(g) ∈ W_a` is upper**, jointly in `a` and the finite graphs: given
`g ⊆ h` and a hit at `j(g)`, switching produces a hit at `j(h)`. -/
theorem accepts_code_mono (hθ : TotalIn o.oracle θ) {a l l' : ℕ} (hext : Extensional o θ a)
    (hll : ∀ n m, D.δ ((n, m), l) = true → D.δ ((n, m), l') = true)
    (h : Accepts θ a (D.code l)) : Accepts θ a (D.code l') :=
  accepts_of_progSub hθ hext (fun x m hx => (D.eval_code _ x m).mpr
    (hll x m ((D.eval_code _ x m).mp hx))) h

/-- **`S_a(g) ⇔ ∃s θ(a, j(g), s)` is a single uniformly semidecidable relation**: its stages are
decided jointly in `⟨a, ⟨l, s⟩⟩`. -/
theorem decided_codeHit (hθ : TotalIn o.oracle θ) :
    Decided o.oracle fun y => StageHit θ (fstN y) (D.code (fstN (sndN y))) (sndN (sndN y)) :=
  decided_hit hθ (by totalIn_proj) (D.totalIn_code.comp (by totalIn_proj)) (by totalIn_proj)

/-- **The extension witness transformation** on `⟨⟨a, ⟨l, e⟩⟩, t⟩`: the switching witness
transformation from `j(ν(l))` to `e`. -/
def ExtendWitness (hθ : TotalIn o.oracle θ) (X y : ℕ) : Prop :=
  SwitchWitness hθ (Nat.pair (Nat.pair (fstN (fstN X))
    (Nat.pair (D.code (fstN (sndN (fstN X)))) (sndN (sndN (fstN X))))) (sndN X)) y

theorem partrecIn_extendWitness (hθ : TotalIn o.oracle θ) :
    PartrecIn o.oracle (D.ExtendWitness hθ) := by
  have hin : TotalIn o.oracle fun X => Nat.pair (Nat.pair (fstN (fstN X))
      (Nat.pair (D.code (fstN (sndN (fstN X)))) (sndN (sndN (fstN X))))) (sndN X) :=
    TotalIn.mkPair (TotalIn.mkPair (by totalIn_proj)
      (TotalIn.mkPair (D.totalIn_code.comp (by totalIn_proj)) (by totalIn_proj))) (by totalIn_proj)
  refine (PartrecIn.comp (partrecIn_switchWitness hθ) hin).congr fun X y => ?_
  unfold ExtendWitness
  simp

/-- **(43.1), the uniform reverse transformation**: from a code `l` of a finite subgraph of `φ_e`
and a hit `t` at `j(ν(l))`, the extension witness transformation terminates, and the second
component of every output is a hit at `e`. -/
theorem extendWitness_spec (hθ : TotalIn o.oracle θ) {a l e t : ℕ} (hext : Extensional o θ a)
    (hl : ∀ n m, D.δ ((n, m), l) = true → Registers.Eval o e n m)
    (ht : StageHit θ a (D.code l) t) :
    (∃ y, D.ExtendWitness hθ (Nat.pair (Nat.pair a (Nat.pair l e)) t) y) ∧
      ∀ y, D.ExtendWitness hθ (Nat.pair (Nat.pair a (Nat.pair l e)) t) y →
        StageHit θ a e (sndN y) := by
  have k := switchWitness_spec hθ hext
    (fun x m h => hl x m ((D.eval_code _ x m).mp h)) ht
  unfold ExtendWitness
  simp only [Oracle.fstN_pair, Oracle.sndN_pair]
  exact ⟨k.1, fun y hy => (k.2 y hy).2⟩

end CodeData

end EffectiveDomainTheory.Relative
