import EffectiveDomainTheory.Semidecidability.RegisterRealization
import EffectiveDomainTheory.Semidecidability.NativeRegisters
import EffectiveTopos.Assemblies.Comparison
import EffectiveTopos.ExactCompletion.Comparison

/-!
# `K₁` with the numbering of the register interpreter (Construction 3.6, Definition 4.1)

Kleene's first algebra `K₁` has carrier `ℕ` and application `e n ≃ φ_e(n)` for the numbering of the
universal register interpreter.

* **The combinators** (Construction 3.6). `Registers.constant o a` is the code for constant output
  `a`. `Registers.apply o a b` is the code `w(a, b)` which on `c` simulates `a c` and `b c` and then
  applies the first result to the second (`Registers.eval_apply`). The writer `w` is primitive
  recursive (`Registers.primrec_apply`). `Registers.applyTo o a` is the code for `b ↦ w(a, b)`: it
  inserts `a` in the program of `w`. These are produced by the specialization compiler
  `Registers.spec`, which prefixes instructions loading the literal parameters. No simulation is
  run.
* **The algebra** (Definition 4.1). `Registers.algebra o` has application `φ_e` (`algebra_app`), so
  Kleene equality includes definedness. `k` and `s` are indices of the two writers (`app_k`,
  `app_s`). With no oracle it is `K₁` (`Registers.kleene`).
* **Its programs.** `Registers.presents`: every partial recursive function has an index, and
  application is partial recursive. Hence the algebra is numerical (`Registers.isNumerical`) and it
  realizes its own register syntax (`Registers.registerRealization_self`).
* **The effective topos.** `Registers.fromNative` and `Registers.toNative` translate indices between
  this numbering and the one of the Turing-machine algebra on which `Eff` is built. They preserve
  the complete partial function, including divergence. So the assemblies are the same, with the same
  names and the same tracked maps (`Registers.assemblyEquivalence`), and
  `Registers.effEquivalence : Eff ≌ RT(K₁, K₁)` for the register numbering extends that equivalence
  (`Registers.effEquivalence_embedding`).
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe v

namespace EffectiveDomainTheory.Registers

open CategoryTheory EffectiveTopos EffectiveTopos.Computability
open Oracle (fstN sndN PartrecIn TotalIn PrimrecIn Presents fstN_pair sndN_pair)

variable (o : Syntax)

/-- Every total function recursive in `Z` is tracked on numerals. -/
theorem _root_.EffectiveDomainTheory.Oracle.Presents.tracked {Z : Set ℕ}
    {a : PartialCombinatoryAlgebra ℕ} (h : Oracle.Presents a Z) {f : ℕ → ℕ}
    (hf : Oracle.TotalIn Z f) : Programs.Tracked a.absolute f := by
  obtain ⟨⟨q, -, hq⟩, ⟨u, -, hu⟩, -, -⟩ := h.isNumerical
  obtain ⟨e, he⟩ := h.exists_code hf
  have hq' : ∀ n, a.app q n = Part.some (Programs.numeral a.absolute n) := hq
  have hu' : ∀ n, a.app u (Programs.numeral a.absolute n) = Part.some n := hu
  refine ⟨a.compose q (a.compose e u), trivial, fun n => ?_⟩
  change a.app _ (Programs.numeral a.absolute n) = Part.some (Programs.numeral a.absolute (f n))
  rw [a.app_compose, a.app_compose, hu', Part.bind_some, he, Part.bind_some, hq']

/-! ## The combinators -/

/-- `⟨a, x⟩ ↦ a`. -/
theorem exists_first : ∃ e, ∀ n m, m = fstN n ↔ Eval o e n m :=
  exists_index (o := o) (F := fun n m => m = fstN n) .left

/-- **Construction 3.6**: the code for constant output `a`. -/
def constant (a : ℕ) : ℕ := spec o (exists_first o).choose a

theorem eval_constant (a x m : ℕ) : Eval o (constant o a) x m ↔ m = a := by
  rw [constant, eval_spec, ← (exists_first o).choose_spec, fstN_pair]

/-- `⟨⟨a, b⟩, c⟩ ↦ (a c)(b c)`. -/
theorem exists_simulator : ∃ e, ∀ n m,
    (∃ u v, Eval o (fstN (fstN n)) (sndN n) u ∧ Eval o (sndN (fstN n)) (sndN n) v ∧
      Eval o u v m) ↔ Eval o e n m := by
  have h₁ : PartrecIn o.oracle fun n m => Eval o (fstN (fstN n)) (sndN n) m :=
    (PartrecIn.comp (partrecIn_eval o)
      (TotalIn.mkPair (TotalIn.comp .left .left) .right)).congr fun n m => by simp
  have h₂ : PartrecIn o.oracle fun n m => Eval o (sndN (fstN n)) (sndN n) m :=
    (PartrecIn.comp (partrecIn_eval o)
      (TotalIn.mkPair (TotalIn.comp .right .left) .right)).congr fun n m => by simp
  refine exists_index ((PartrecIn.comp (partrecIn_eval o) (.pair h₁ h₂)).congr fun n m => ?_)
  constructor
  · rintro ⟨_, ⟨u, w, hu, hw, rfl⟩, hm⟩
    exact ⟨u, w, hu, hw, by simpa using hm⟩
  · rintro ⟨u, w, hu, hw, hm⟩
    exact ⟨_, ⟨u, w, hu, hw, rfl⟩, by simpa using hm⟩

/-- **Construction 3.6**, the writer `w(a, b)`: the code of the program which on `c` simulates `a c`
and `b c`, then applies the first result to the second. -/
def apply (a b : ℕ) : ℕ := spec o (exists_simulator o).choose (Nat.pair a b)

theorem eval_apply (a b c m : ℕ) : Eval o (apply o a b) c m ↔
    ∃ u v, Eval o a c u ∧ Eval o b c v ∧ Eval o u v m := by
  rw [apply, eval_spec, ← (exists_simulator o).choose_spec]
  simp

/-- The writer `w` is primitive recursive. -/
theorem primrec_apply {Z : Set ℕ} : PrimrecIn Z fun n => apply o (fstN n) (sndN n) :=
  ((primrec_spec o).comp (PrimrecIn.pair (.const (exists_simulator o).choose) .id)).of_eq
    fun n => by simp [apply]

theorem exists_writer : ∃ e, ∀ n m, m = apply o (fstN n) (sndN n) ↔ Eval o e n m :=
  exists_index (o := o) (primrec_apply o).totalIn

/-- **Construction 3.6**: the code for `b ↦ w(a, b)`, with `a` inserted in the program of `w`. -/
def applyTo (a : ℕ) : ℕ := spec o (exists_writer o).choose a

theorem eval_applyTo (a b m : ℕ) : Eval o (applyTo o a) b m ↔ m = apply o a b := by
  rw [applyTo, eval_spec, ← (exists_writer o).choose_spec, fstN_pair, sndN_pair]

private theorem exists_specIndex (e : ℕ) : ∃ k, ∀ a m, m = spec o e a ↔ Eval o k a m := by
  have h : PrimrecIn o.oracle fun a => spec o e a :=
    ((primrec_spec o).comp (PrimrecIn.pair (.const e) .id)).of_eq fun n => by simp
  exact exists_index (o := o) h.totalIn

theorem exists_k : ∃ k, ∀ a m, m = constant o a ↔ Eval o k a m := exists_specIndex o _

theorem exists_s : ∃ s, ∀ a m, m = applyTo o a ↔ Eval o s a m := exists_specIndex o _

/-! ## The algebra -/

/-- **Definition 4.1**: the partial combinatory algebra with application `φ_e(n)`, for the numbering
of the register interpreter. -/
def algebra : PartialCombinatoryAlgebra ℕ where
  app := phi o
  k := (exists_k o).choose
  s := (exists_s o).choose
  k_total a := ⟨_, ((exists_k o).choose_spec a _).mp rfl⟩
  s_total₁ a := ⟨_, ((exists_s o).choose_spec a _).mp rfl⟩
  s_total₂ a b := by
    rw [phi_eq_some.mpr (((exists_s o).choose_spec a _).mp rfl), Part.bind_some]
    exact ⟨_, (eval_applyTo o a b _).mpr rfl⟩
  k_rule a b := by
    rw [phi_eq_some.mpr (((exists_k o).choose_spec a _).mp rfl), Part.bind_some]
    exact phi_eq_some.mpr ((eval_constant o a b a).mpr rfl)
  s_rule a b c := by
    rw [phi_eq_some.mpr (((exists_s o).choose_spec a _).mp rfl), Part.bind_some,
      phi_eq_some.mpr ((eval_applyTo o a b _).mpr rfl), Part.bind_some]
    ext m
    simp only [Part.mem_bind_iff, mem_phi, eval_apply]
    constructor
    · rintro ⟨u, w, hu, hw, hm⟩
      exact ⟨u, hu, w, hw, hm⟩
    · rintro ⟨u, hu, w, hw, hm⟩
      exact ⟨u, w, hu, hw, hm⟩

/-- **Definition 4.1**: `e n ≃ φ_e(n)`, with equality of definedness. -/
@[simp] theorem algebra_app (e n : ℕ) : (algebra o).app e n = phi o e n := rfl

/-- **Construction 3.6**: `k a` is the code for constant output `a`. -/
theorem app_k (a : ℕ) : (algebra o).app (algebra o).k a = Part.some (constant o a) :=
  phi_eq_some.mpr (((exists_k o).choose_spec a _).mp rfl)

/-- **Construction 3.6**: `s a` is the code for `b ↦ w(a, b)`, and `s a b` is `w(a, b)`. -/
theorem app_s (a b : ℕ) : (algebra o).app (algebra o).s a = Part.some (applyTo o a) ∧
    (algebra o).app (applyTo o a) b = Part.some (apply o a b) :=
  ⟨phi_eq_some.mpr (((exists_s o).choose_spec a _).mp rfl),
    phi_eq_some.mpr ((eval_applyTo o a b _).mpr rfl)⟩

/-- **Kleene's first algebra `K₁`**, with the numbering of the register interpreter. -/
abbrev kleene : PartialCombinatoryAlgebra ℕ := algebra none

/-! ## Its programs -/

/-- **Construction 3.6**: the algebra presents exactly the partial functions recursive in the oracle
of the syntax. -/
theorem presents : Presents (algebra o) o.oracle where
  index hF := by
    obtain ⟨e, he⟩ := exists_index (o := o) hF
    exact ⟨e, fun n m => (he n m).trans mem_phi.symm⟩
  universal := (partrecIn_eval o).congr fun _ _ => mem_phi.symm

/-- The algebra is numerical: numerals are computed from numbers and read back, and halting is
semidecidable by its own programs. -/
theorem isNumerical : Relative.IsNumerical (algebra o).absolute := (presents o).isNumerical

/-- The algebra realizes its own register syntax. So the compilers of the register interpreter,
pairing, numerals and primitive recursion run in it. -/
theorem registerRealization_self : Relative.RegisterRealization (algebra o).absolute o where
  numerical := isNumerical o
  query := (presents o).tracked .oracle
  simulate := by
    obtain ⟨w, hw⟩ := exists_index (o := o) (partrecIn_eval o)
    exact ⟨w, fun a b c => (hw (Nat.pair a b) c).symm.trans (by
      rw [fstN_pair, sndN_pair]
      exact mem_phi.symm)⟩

/-! ## Comparison with the algebra on which `Eff` is built -/

/-- A register index for each index of the Turing-machine algebra, with the same partial
function. -/
def fromNative : ApplicationTranslation TuringMachine.nativeAlgebra kleene where
  index e := spec none NativeComparison.registerRealization.simulate.choose e
  app_spec e n := by
    ext m
    rw [algebra_app, mem_phi, eval_spec]
    exact NativeComparison.registerRealization.simulate.choose_spec e n m

theorem exists_toNative : ∃ b : ℕ, ∀ e n : ℕ,
    TuringMachine.nativeAlgebra.app b (TuringMachine.nativeAlgebra.pair e n) = phi none e n := by
  let N := TuringMachine.nativeAlgebra
  obtain ⟨a, -, ha⟩ := NativeComparison.registerRealization.realize_eval
  obtain ⟨⟨q, -, hq⟩, ⟨u, -, hu⟩, -, -⟩ := NativeComparison.registerRealization.numerical
  obtain ⟨t, -, ht⟩ := Programs.Tracked.natPair (p := N.absolute)
  have hq' : ∀ n, N.app q n = Part.some (Programs.numeral N.absolute n) := hq
  have hu' : ∀ n, N.app u (Programs.numeral N.absolute n) = Part.some n := hu
  have ht' : ∀ e n : ℕ, N.app t (N.pair (Programs.numeral N.absolute e)
      (Programs.numeral N.absolute n)) =
        Part.some (Programs.numeral N.absolute (Nat.pair e n)) := fun e n => ht (e, n)
  refine ⟨N.compose u (N.compose a (N.compose t
    (N.fanout (N.compose q N.first) (N.compose q N.second)))), fun e n => ?_⟩
  have k : N.app (N.compose a (N.compose t (N.fanout (N.compose q N.first)
      (N.compose q N.second)))) (N.pair e n) =
        N.app a (Programs.numeral N.absolute (Nat.pair e n)) := by
    simp only [N.app_compose, N.app_fanout, N.first_pair, N.second_pair, Part.bind_some, hq',
      Part.map_some, ht']
  change N.app _ (N.pair e n) = _
  rw [N.app_compose, k]
  ext m
  rw [Part.mem_bind_iff, mem_phi]
  constructor
  · rintro ⟨d, hd, hm⟩
    obtain ⟨m', he, rfl⟩ := (ha _ _).mp hd
    rw [hu', Part.mem_some_iff] at hm
    rw [fstN_pair, sndN_pair] at he
    exact hm ▸ he
  · intro hm
    exact ⟨_, (ha _ _).mpr ⟨m, by rwa [fstN_pair, sndN_pair], rfl⟩, by
      rw [hu']
      exact Part.mem_some m⟩

/-- An index of the Turing-machine algebra for each register code, with the same partial
function. -/
def toNative : ApplicationTranslation kleene TuringMachine.nativeAlgebra where
  index e := TuringMachine.nativeAlgebra.curryPairAt exists_toNative.choose e
  app_spec e n := by
    rw [TuringMachine.nativeAlgebra.app_curryPairAt]
    exact exists_toNative.choose_spec e n

/-- **The assemblies over both numberings are the same**: the equivalence keeps the carriers, the
names and the maps, and translates only the trackers. -/
def assemblyEquivalence : NativeAssembly.{v} ≌ Assembly.{0, v} kleene.absolute :=
  Assembly.retargetEquivalence fromNative toNative

theorem assemblyEquivalence_realizes (X : NativeAssembly.{v}) (a : ℕ) (x : X) :
    (assemblyEquivalence.{v}.functor.obj X).realizes a x ↔ X.realizes a x := Iff.rfl

theorem assemblyEquivalence_map {X Y : NativeAssembly.{v}} (f : X ⟶ Y) (x : X) :
    assemblyEquivalence.{v}.functor.map f x = f x := rfl

instance : IsRegularFunctor assemblyEquivalence.{v}.functor where
  map_regularEpi f := by
    intro hf
    exact Assembly.isRegularEpi_of_cover _
      (Assembly.retarget_cover fromNative f (Assembly.cover_of_isRegularEpi f))

instance : IsRegularFunctor assemblyEquivalence.{v}.inverse where
  map_regularEpi f := by
    intro hf
    exact Assembly.isRegularEpi_of_cover _
      (Assembly.retarget_cover toNative f (Assembly.cover_of_isRegularEpi f))

/-- **The effective topos over the register numbering of `K₁`.** -/
def effEquivalence :
    NativeExactCompletion.{v} ≌ RealizabilityObject.{0, v} kleene.absolute :=
  RealizabilityObject.completionEquivalence assemblyEquivalence.{v}

/-- The equivalence extends the identity on assemblies and their names. -/
def effEquivalence_embedding :
    Assembly.embedding ⋙ effEquivalence.{v}.functor ≅
      assemblyEquivalence.{v}.functor ⋙ Assembly.embedding :=
  RealizabilityObject.completionEquivalenceEmbeddingIso assemblyEquivalence.{v}

end EffectiveDomainTheory.Registers
