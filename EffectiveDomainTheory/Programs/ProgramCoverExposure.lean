import EffectiveDomainTheory.Programs.ExposedPresentations
import EffectiveDomainTheory.Programs.NumericalRice
import EffectiveDomainTheory.Programs.NumericalHalting
import EffectiveDomainTheory.Programs.NumericalWitnesses
import EffectiveDomainTheory.Semidecidability.RegisterSearch
import EffectiveDomainTheory.Semidecidability.RegisterCompleteness
import EffectiveDomainTheory.Semidecidability.NativeRegisters

/-!
# The program cover as an exposure counit, and intensional recursion (§41–§42)

The numerical assembly presentation of `PC` (Proposition 41.1) is `pcAssembly`, the classes of
extensional equality named by the numerals of program indices, with `programCodeCover : N → PC`,
`e ↦ [φ_e]`, presenting `PC` (`programCodeCover_presents`).

* **Proposition 41.2.** `ν : N ≅ Q PC`, `ν(e) = (q(e), e)` with identity trackers both ways
  (`programExpose`, `programUnexpose`, `programExposeIso`), and `ε ν = q`
  (`programExpose_counit`). The counit has no section in `Eff`
  (`not_exists_section_counit`): a section would give a total computable `g` with
  `φ_{g(e)} = φ_e`, extensional in `e`, and comparison of `g(e)` with `g` at the nowhere-defined
  program would decide a nontrivial extensional index set (Theorem 44.1). The padding map
  (`exists_padding`) is built from two register wrappers of the universal interpreter which
  differ by one idle literal instruction; it tracks `id_PC`, and its exposure differs from that
  of the identity tracker (`exists_padding_exposure`).
* **Theorem 42.3, first clause.** Every tracked `h : Q PC → PC` has a point `y : 1_* → PC` with
  `y ∼ h ∘ Q y ∘ m_0`, display (42.1). The index of `y` is a total computable function of the
  retained tracker of `h` alone (`intensional_recursion`).
* **Theorem 42.3, last sentence.** The same construction on supplied partitioned parameter names:
  for a partitioned `W` and tracked `h : W × Q PC → PC` there is a tracked `y : W → PC` with
  `y ∼ h ∘ ⟨id, Q y ∘ (W ≅ Q W)⟩`, whose value at the name `c` is the class of the index
  `K⟨r, c⟩` of a total computable `K`, for `r` the tracker of `h`
  (`intensional_recursion_param`). The same holds for the total transformers of the second
  clause, `q(e(w)) = q(t(w, e(w)))` for tracked `t : W × N → N` (`fixedPoint_param`), and for
  display (42.2), whose total computable `k` is tracked on the names of every partitioned `W`
  (`recursion_param`).

The statements are proved for every register realization `R` of `(p, o)`. The section
`EffectiveDomainTheory.NativeComparison` instantiates them in `Eff`, at `K₁` with the empty
oracle, through `registerRealization` (Kleene's first algebra realizes the register syntax, §41).
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe v

namespace EffectiveDomainTheory.Relative

open CategoryTheory CategoryTheory.Limits
open EffectiveTopos EffectiveTopos.Computability EffectiveTopos.Realizability
open EffectiveTopos.RealizabilityObject
open Programs
open Oracle (fstN sndN PartrecIn PrimrecIn TotalIn)

variable {p : RelativePCA ℕ} {o : Registers.Syntax}

private theorem mem_identity (a : ℕ) : a ∈ p.app p.identity a := by simp

/-! ## Application in `p` is register-computable -/

namespace RegisterRealization

variable (R : RegisterRealization p o)
include R

/-- Application `⟨a, b⟩ ↦ a b` of `p` is partial recursive in the oracle. -/
theorem partrecIn_app : PartrecIn o.oracle fun y m => m ∈ p.app (fstN y) (sndN y) := by
  obtain ⟨w, hw⟩ := R.simulate
  refine (PartrecIn.comp (Registers.partrecIn_eval o)
    (TotalIn.mkPair (TotalIn.const w) TotalIn.id)).congr fun y m => ?_
  simp only [exists_eq_left, Oracle.fstN_pair, Oracle.sndN_pair]
  conv_lhs => rw [← Oracle.pair_fst_snd y]
  exact hw _ _ _

/-- Applying a computed element to a computed argument. -/
theorem partrecIn_app_comp {F G : ℕ → ℕ → Prop} (hF : PartrecIn o.oracle F)
    (hG : PartrecIn o.oracle G) :
    PartrecIn o.oracle fun n m => ∃ a b, F n a ∧ G n b ∧ m ∈ p.app a b :=
  (PartrecIn.comp R.partrecIn_app (PartrecIn.pair hF hG)).congr fun n m => by
    constructor
    · rintro ⟨_, ⟨a, b, ha, hb, rfl⟩, hm⟩
      exact ⟨a, b, ha, hb, by simpa using hm⟩
    · rintro ⟨a, b, ha, hb, hm⟩
      exact ⟨_, ⟨a, b, ha, hb, rfl⟩, by simpa using hm⟩

/-- `n ↦ n̄` is total recursive in the oracle. -/
theorem totalIn_numeral : TotalIn o.oracle (numeral p) := by
  obtain ⟨qc, -, kq⟩ := R.numerical.quote
  refine (R.partrecIn_app_comp (TotalIn.const qc) TotalIn.id).congr fun n m => ?_
  constructor
  · rintro ⟨_, _, rfl, rfl, h⟩
    rw [kq] at h
    exact Part.mem_some_iff.mp h
  · rintro rfl
    exact ⟨qc, n, rfl, rfl, by rw [kq]; exact Part.mem_some _⟩

end RegisterRealization

/-! ## The numerical assembly presentation of `PC` -/

variable (p o) in
/-- The numerical assembly presentation of `PC` (Proposition 41.1): classes of extensional
equality, named by the numerals of their program indices. -/
abbrev pcAssembly : Assembly.{0, v} p := perAssembly.{0, v} (p := p) (programPER p o)

theorem numeral_mem_support (e : ℕ) : numeral p e ∈ (programPER p o).support :=
  numeral_mem_programPER e

/-- The class `[φ_e]` of an index. -/
def codeClass (e : ℕ) : pcAssembly.{v} p o :=
  ULift.up (Quotient.mk _ ⟨numeral p e, numeral_mem_programPER e⟩)

theorem realizes_codeClass (e : ℕ) : (pcAssembly.{v} p o).realizes (numeral p e) (codeClass e) :=
  ⟨numeral_mem_programPER e, rfl⟩

theorem codeClass_eq_of_progEq {e d : ℕ} (h : ProgEq o e d) :
    codeClass.{v} (p := p) (o := o) e = codeClass d :=
  congrArg ULift.up (Quotient.sound ⟨e, d, rfl, rfl, h⟩)

/-- The index decoded from a name `a ⊩ x` of `PC` is an index of `x`. -/
theorem codeClass_programCode {a : ℕ} {x : pcAssembly.{v} p o}
    (h : (pcAssembly.{v} p o).realizes a x) : codeClass (programCode ⟨a, h.fst⟩) = x := by
  obtain ⟨ha, hx⟩ := h
  apply ULift.ext
  exact (congrArg (Quotient.mk _) (Subtype.ext (programCode_spec ⟨a, ha⟩).symm)).trans hx

/-- A name `a ⊩ x` of `PC` is the numeral of an index of `x`. -/
theorem exists_code_of_realizes {a : ℕ} {x : pcAssembly.{v} p o}
    (h : (pcAssembly.{v} p o).realizes a x) : ∃ d, a = numeral p d ∧ x = codeClass d :=
  ⟨programCode ⟨a, h.fst⟩, programCode_spec ⟨a, h.fst⟩, (codeClass_programCode h).symm⟩

/-- Two indices of the same class compute the same function. -/
theorem progEq_of_codeClass_eq {e d : ℕ}
    (h : codeClass.{v} (p := p) (o := o) e = codeClass d) : ProgEq o e d := by
  have k := Quotient.exact (congrArg ULift.down h)
  obtain ⟨e', d', he, hd, k⟩ := k
  obtain rfl := numeral_injective p he
  obtain rfl := numeral_injective p hd
  exact k

variable (p o) in
/-- The program cover `q : N → PC`, `e ↦ [φ_e]`, with identity tracker. -/
def programCodeCover : TrArrow (numerals.{0, v} p) (pcAssembly.{v} p o) where
  toFun e := codeClass e.down
  tracker := p.identity
  tracker_mem := RelativePCA.identity_mem
  tracks a e h := ⟨a, mem_identity a, by subst h; exact realizes_codeClass _⟩

theorem programIndex_programCodeCover :
    programIndex.{v} p o ≫ (programCodeCover.{v} p o).toHom = perQuotient (programPER p o) :=
  Assembly.Hom.ext fun a => congrArg ULift.up (congrArg (Quotient.mk _)
    (Subtype.ext (programCode_spec a.down).symm))

/-- **Proposition 41.1**: `programCodeCover` presents `PC`, through the identification of the PER
quotient with `PC`. -/
theorem programCodeCover_presents (R : RegisterRealization p o) :
    ∃ e : Assembly.quotientObject (pcAssembly.{v} p o) ≅ PC.{v} R,
      Assembly.quotientMap (programCodeCover.{v} p o).toHom ≫ e.hom = programCover R := by
  obtain ⟨e, he⟩ := exists_programNamesIso R
  refine ⟨e, ?_⟩
  have k : numQ (programIndex.{v} p o) ≫ Assembly.quotientMap (programCodeCover.{v} p o).toHom =
      Assembly.quotientMap (perQuotient (programPER p o)) := by
    rw [← programIndex_programCodeCover, quotientMap_comp]
    rfl
  rw [← cancel_epi (numQ (programIndex.{v} p o)), ← Category.assoc, k, he]

/-! ## Proposition 41.2 -/

variable (p o) in
/-- `ν(e) = (q(e), e)`, with identity tracker. -/
def programExpose : TrArrow (numerals.{0, v} p) (exposed (pcAssembly.{v} p o)) where
  toFun e := ⟨(numeral p e.down, codeClass e.down), realizes_codeClass e.down⟩
  tracker := p.identity
  tracker_mem := RelativePCA.identity_mem
  tracks a _ h := ⟨a, mem_identity a, h⟩

variable (p o) in
/-- `ν⁻¹(x, a) = a`, the retained index, with identity tracker. -/
def programUnexpose : TrArrow (exposed (pcAssembly.{v} p o)) (numerals.{0, v} p) where
  toFun ax := ULift.up (programCode ⟨ax.val.1, ax.property.fst⟩)
  tracker := p.identity
  tracker_mem := RelativePCA.identity_mem
  tracks a ax h := ⟨a, mem_identity a,
    show a = numeral p (programCode ⟨ax.val.1, ax.property.fst⟩) from
      h.trans (programCode_spec (p := p) (o := o) ⟨ax.val.1, ax.property.fst⟩)⟩

theorem programExpose_unexpose :
    (programExpose.{v} p o).comp (programUnexpose p o) ≈ TrArrow.id _ := by
  funext e
  apply ULift.ext
  exact programCode_numeral (p := p) (o := o) e.down (numeral_mem_programPER e.down)

theorem programUnexpose_expose :
    (programUnexpose.{v} p o).comp (programExpose p o) ≈ TrArrow.id _ := by
  funext ax
  refine Subtype.ext (Prod.ext ?_ ?_)
  · exact (programCode_spec (p := p) (o := o) ⟨ax.val.1, ax.property.fst⟩).symm
  · exact codeClass_programCode ax.property

/-- **Proposition 41.2**: the tracked isomorphism `ν : N ≅ Q PC`. -/
def programExposeIso : numerals.{0, v} p ≅ exposed (pcAssembly.{v} p o) where
  hom := (programExpose p o).toHom
  inv := (programUnexpose p o).toHom
  hom_inv_id := TrArrow.equiv_iff_toHom.mp programExpose_unexpose
  inv_hom_id := TrArrow.equiv_iff_toHom.mp programUnexpose_expose

/-- **Proposition 41.2**: `ε_PC ν = q`. -/
theorem programExpose_counit :
    (programExpose.{v} p o).comp (exposureCounit _) ≈ programCodeCover p o := rfl

section Programs

/-- The nowhere-defined program. -/
theorem exists_bottom : ∃ e, ∀ n m, ¬ Registers.Eval o e n m := by
  have h : PartrecIn o.oracle fun _ _ => False :=
    (PartrecIn.rfind (TotalIn.const 1)).congr fun n m => by simp
  obtain ⟨e, he⟩ := Registers.exists_index (o := o) h
  exact ⟨e, fun n m k => (he n m).mpr k⟩

/-- The constant-zero program. -/
theorem exists_zero : ∃ e, ∀ n m, Registers.Eval o e n m ↔ m = 0 := by
  obtain ⟨e, he⟩ := Registers.exists_index (o := o) (TotalIn.const (Z := o.oracle) 0)
  exact ⟨e, fun n m => (he n m).symm⟩

end Programs

/-- **Proposition 41.2**: the counit `ε_PC` has no section in `Eff`.

The proof of the manuscript composes a section with `ν⁻¹` to get `j : PC → N` with `q j = id`, and
compares `j x` with `j ⊥`: a nonconstant decision `PC → 2`, against Theorem 36.2. Here the same
decision is read on program indices: `g(e)` is the retained index of the section at `[φ_e]`, so
`S = {e | g e = g e₀}` (for `e₀` the nowhere-defined program) is the decision `x ↦ [j x = j ⊥]`
composed with `q`. It is decidable, extensional, contains `e₀` and omits the constant-zero
program. `not_recursive_of_nontrivial` (Theorem 44.1) is exactly the descent of such a decision
along `q` to `PC → 2` (Proposition 39.3) followed by Theorem 36.2, which gives the contradiction. -/
theorem not_exists_section_counit (R : RegisterRealization p o) :
    ¬ ∃ s : Assembly.quotientObject (pcAssembly.{v} p o) ⟶
        Assembly.quotientObject (exposed (pcAssembly.{v} p o)),
      s ≫ Assembly.quotientMap (exposureCounit (pcAssembly.{v} p o)).toHom = 𝟙 _ := by
  rintro ⟨s, hs⟩
  obtain ⟨s', rfl⟩ := Assembly.embedding_full s
  have hs' : s' ≫ (exposureCounit (pcAssembly.{v} p o)).toHom = 𝟙 _ := by
    apply Assembly.embedding.map_injective
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id]
    exact hs
  have hx : ∀ x, (s' x).val.2 = x := fun x => congrArg (fun k => k x) hs'
  -- `g(e)`: the retained index of the section at `[φ_e]`.
  let α : numerals.{0, v} p ⟶ numerals.{0, v} p :=
    (programCodeCover.{v} p o).toHom ≫ s' ≫ (programUnexpose p o).toHom
  let g : ℕ → ℕ := fun n => (α (ULift.up n)).down
  have hg : TotalIn o.oracle g := R.totalIn_of_tracked (tracked_numeralsHom α)
  have hgx : ∀ x,
      codeClass.{v} (p := p) (o := o) ((programUnexpose.{v} p o).toFun (s' x)).down = x :=
    fun x => (codeClass_programCode (s' x).property).trans (hx x)
  have hgq : ∀ e, ProgEq o (g e) e := fun e =>
    progEq_of_codeClass_eq (hgx (codeClass e))
  have hext : ∀ e e', ProgEq o e e' → g e = g e' := fun e e' h => by
    change ((programUnexpose.{v} p o).toFun (s' (codeClass e))).down =
      ((programUnexpose.{v} p o).toFun (s' (codeClass e'))).down
    rw [codeClass_eq_of_progEq h]
  obtain ⟨e₀, he₀⟩ := exists_bottom (o := o)
  obtain ⟨e₁, he₁⟩ := exists_zero (o := o)
  let S : Set ℕ := {e | g e = g e₀}
  have hS : ∃ d, TotalIn o.oracle d ∧ ∀ e, d e = 0 ↔ e ∈ S :=
    Oracle.Decided.eq hg (TotalIn.const (g e₀))
  have h₂ : e₁ ∉ S := fun h => by
    have k₁ := (hgq e₁ 0 0).mpr ((he₁ 0 0).mpr rfl)
    change g e₁ = g e₀ at h
    rw [h] at k₁
    exact he₀ 0 0 ((hgq e₀ 0 0).mp k₁)
  exact not_recursive_of_nontrivial R (fun e e' h k => (hext e' e fun x m => (h x m).symm).trans k)
    (show e₀ ∈ S from rfl) h₂ hS

/-- Two register wrappers of the universal interpreter, which differ by one idle literal
instruction: `c_b(e)` runs `φ_e` on its input, with the literal `b` in an unused register. -/
theorem exists_wrappers : ∃ c : ℕ → ℕ → ℕ, (∀ b, TotalIn o.oracle (c b)) ∧
    (∀ b e, ProgEq o (c b e) e) ∧ ∀ e, c 0 e ≠ c 1 e := by
  have hF : PartrecIn o.oracle fun y m => Registers.Eval o (fstN y) (sndN (sndN y)) m :=
    (PartrecIn.comp (Registers.partrecIn_eval o) (TotalIn.mkPair .left
      (TotalIn.comp .right .right))).congr fun y m => by simp
  obtain ⟨U, B, hUa, hU⟩ := Registers.Cmd.exists_pcomputes o hF
  refine ⟨fun b e => Registers.wrapper U (max B 10) e b, fun b => ?_, fun b e x m => ?_,
    fun e h => ?_⟩
  · exact ((Registers.primrec_wrapper (Z := o.oracle) U (max B 10)).totalIn.comp
      (TotalIn.mkPair TotalIn.id (TotalIn.const b))).congr fun n m => by simp
  · rw [Registers.eval_wrapper hUa hU le_rfl]
    simp
  · have k := congrArg (fun c => (Registers.decodeList c).length) h
    simp [Registers.wrapper, Registers.Program.code, Registers.wrap, Registers.literals] at k

/-- **Proposition 41.2**, the padding map: a total computable `b` with `b(e) ≠ e` and
`φ_{b(e)} = φ_e`. Choose the first wrapper unless its code is `e`, and otherwise the second. -/
theorem exists_padding : ∃ b : ℕ → ℕ, TotalIn o.oracle b ∧ ∀ e, b e ≠ e ∧ ProgEq o (b e) e := by
  obtain ⟨c, hc, hce, hne⟩ := exists_wrappers (o := o)
  obtain ⟨t, ht, htk⟩ := Oracle.Decided.eq (hc 0) TotalIn.id
  refine ⟨fun e => if t e = 0 then c 1 e else c 0 e, TotalIn.cond ht (hc 1) (hc 0), fun e => ?_⟩
  by_cases h : t e = 0
  · simp only [h, ↓reduceIte]
    exact ⟨fun k => hne e (((htk e).mp h).trans k.symm), hce 1 e⟩
  · simp only [h, ↓reduceIte]
    exact ⟨fun k => h ((htk e).mpr k), hce 0 e⟩

/-- **Proposition 41.2**: the padding program tracks `id_PC`, and its exposure differs from that of
the identity tracker: it sends the retained index `e` to `b(e)`. -/
theorem exists_padding_exposure (R : RegisterRealization p o) :
    ∃ g : TrArrow (pcAssembly.{v} p o) (pcAssembly.{v} p o),
      g ≈ TrArrow.id _ ∧ ¬ expose g ≈ expose (TrArrow.id _) := by
  obtain ⟨b, hb, hbe⟩ := exists_padding (o := o)
  obtain ⟨t, htm, ht⟩ := R.tracked hb
  have ht' : ∀ e, p.app t (numeral p e) = Part.some (numeral p (b e)) := ht
  let g : TrArrow (pcAssembly.{v} p o) (pcAssembly.{v} p o) :=
    { toFun := _root_.id
      tracker := t
      tracker_mem := htm
      tracks := fun a x h => by
        obtain ⟨d, rfl, rfl⟩ := exists_code_of_realizes h
        refine ⟨numeral p (b d), by rw [ht']; exact Part.mem_some _, ?_⟩
        rw [← codeClass_eq_of_progEq (hbe d).2]
        exact realizes_codeClass _ }
  refine ⟨g, rfl, fun h => ?_⟩
  obtain ⟨e₀⟩ : Nonempty ℕ := inferInstance
  have k := congrArg (fun ax : exposed (pcAssembly.{v} p o) => ax.val.1)
    (congrFun h ⟨(numeral p e₀, codeClass e₀), realizes_codeClass e₀⟩)
  simp only [expose_apply] at k
  rw [TrArrow.apply_eq _ _ (show numeral p (b e₀) ∈ p.app t (numeral p e₀) by
      rw [ht']; exact Part.mem_some _),
    TrArrow.apply_eq _ _ (mem_identity (numeral p e₀))] at k
  exact (hbe e₀).1 (numeral_injective p k)

/-! ## Theorem 42.3: intensional recursion -/

variable (p o) in
/-- A point `y(*) = [φ_r]` with constant-`r` tracker. -/
def codePoint (r : ℕ) : TrArrow (terminalStar.{0, v} p) (pcAssembly.{v} p o) where
  toFun _ := codeClass r
  tracker := p.kApply (numeral p r)
  tracker_mem := RelativePCA.kApply_mem (numeral_mem p r)
  tracks _ _ _ := ⟨numeral p r, by simp [p.app_kApply], realizes_codeClass r⟩

/-- **Theorem 42.3** and display (42.1): every tracked `h : Q PC → PC` has a point
`y : 1_* → PC` with `y ∼ h ∘ Q y ∘ m_0`. The index of `y` is `K(r)` for one total computable `K`
and the retained tracker `r` of `h`: the construction is uniform in the retained tracker. -/
theorem intensional_recursion (R : RegisterRealization p o) :
    ∃ K : ℕ → ℕ, TotalIn o.oracle K ∧
      ∀ h : TrArrow (exposed (pcAssembly.{v} p o)) (pcAssembly.{v} p o),
        codePoint p o (K h.tracker) ≈
          (terminalComparison p).comp ((expose (codePoint p o (K h.tracker))).comp h) := by
  obtain ⟨uq, -, ku⟩ := R.numerical.unquote
  -- `G(⟨u, e⟩) = unquote(u ē)`: the index returned by a tracker at the exposed index `e`.
  have hG : PartrecIn o.oracle fun y d =>
      ∃ a b, a = uq ∧ (∃ a' b', a' = fstN y ∧ b' = numeral p (sndN y) ∧ b ∈ p.app a' b') ∧
        d ∈ p.app a b :=
    R.partrecIn_app_comp (TotalIn.const uq)
      (R.partrecIn_app_comp .left (R.totalIn_numeral.comp .right))
  obtain ⟨w, hw⟩ := Registers.exists_index (o := o) hG
  obtain ⟨k, hk, hkz⟩ := exists_fixedPoint_index (o := o)
  refine ⟨fun u => k (Registers.spec o w u), hk.totalIn.comp
    (((Registers.primrec_spec (Z := o.oracle) o).totalIn.comp
      (TotalIn.mkPair (TotalIn.const w) TotalIn.id)).congr fun n m => by simp), fun h => ?_⟩
  beta_reduce
  set r := k (Registers.spec o w h.tracker)
  funext x
  -- The exposed point `Q y m₀` is `([φ_r], r)`.
  have hpt : (expose (codePoint p o r)).toFun ((terminalComparison p).toFun x) =
      ⟨(numeral p r, codeClass r), realizes_codeClass r⟩ :=
    Subtype.ext (Prod.ext ((codePoint p o r).apply_eq (a := numeral p 0) (x := x) rfl (by
      change numeral p r ∈ p.app (p.kApply (numeral p r)) (numeral p 0)
      simp [p.app_kApply])) rfl)
  change codeClass r = h.toFun ((expose (codePoint p o r)).toFun ((terminalComparison p).toFun x))
  rw [hpt]
  obtain ⟨c, hc, hcx⟩ := h.tracks _ _ (show (exposed (pcAssembly.{v} p o)).realizes (numeral p r)
    ⟨(numeral p r, codeClass r), realizes_codeClass r⟩ from rfl)
  obtain ⟨d, rfl, hd⟩ := exists_code_of_realizes hcx
  rw [hd]
  refine codeClass_eq_of_progEq (hkz _ d ?_)
  rw [Registers.eval_spec, ← hw]
  refine ⟨uq, numeral p d, rfl, ⟨h.tracker, numeral p r, by simp, by simp [r], hc⟩, ?_⟩
  rw [ku]
  exact Part.mem_some _

/-- **Theorem 42.3**, last sentence: the construction is uniform on supplied partitioned parameter
names. For a partitioned `W` and tracked `h : W × Q PC → PC` with tracker `r`, the point at the
name `c` of `w` is `[φ_{K⟨r, c⟩}]`, and `y ∼ h ∘ ⟨id, Q y ∘ (W ≅ Q W)⟩`. -/
theorem intensional_recursion_param (R : RegisterRealization p o) :
    ∃ K : ℕ → ℕ, TotalIn o.oracle K ∧
      ∀ (W : Assembly.{0, v} p) [W.IsPartitioned]
        (h : TrArrow (Assembly.product W (exposed (pcAssembly.{v} p o))) (pcAssembly.{v} p o)),
        ∃ y : TrArrow W (pcAssembly.{v} p o),
          (∀ w c (hc : W.realizes c w), y.apply hc = numeral p (K (Nat.pair h.tracker c))) ∧
          y ≈ (TrArrow.pair (TrArrow.id W) ((partitionedExpose W).comp (expose y))).comp h := by
  obtain ⟨uq, -, ku⟩ := R.numerical.unquote
  obtain ⟨qc, hqc, kq⟩ := R.numerical.quote
  let P := p.curryPair p.identity
  -- `G(⟨⟨u, c⟩, e⟩) = unquote(u ⟨c, ē⟩)`.
  have hG : PartrecIn o.oracle fun y d =>
      ∃ a b, a = uq ∧ (∃ a' b', a' = fstN (fstN y) ∧
        (∃ a'' b'', (∃ a₃ b₃, a₃ = P ∧ b₃ = sndN (fstN y) ∧ a'' ∈ p.app a₃ b₃) ∧
          b'' = numeral p (sndN y) ∧ b' ∈ p.app a'' b'') ∧ b ∈ p.app a' b') ∧
        d ∈ p.app a b :=
    R.partrecIn_app_comp (TotalIn.const uq)
      (R.partrecIn_app_comp (TotalIn.comp .left .left)
        (R.partrecIn_app_comp
          (R.partrecIn_app_comp (TotalIn.const P) (TotalIn.comp .right .left))
          (R.totalIn_numeral.comp .right)))
  obtain ⟨w, hw⟩ := Registers.exists_index (o := o) hG
  obtain ⟨k, hk, hkz⟩ := exists_fixedPoint_index (o := o)
  have hK : TotalIn o.oracle fun z => k (Registers.spec o w z) := hk.totalIn.comp
    (((Registers.primrec_spec (Z := o.oracle) o).totalIn.comp
      (TotalIn.mkPair (TotalIn.const w) TotalIn.id)).congr fun n m => by simp)
  refine ⟨fun z => k (Registers.spec o w z), hK, fun W _ h => ?_⟩
  set u := h.tracker
  let K : ℕ → ℕ := fun c => k (Registers.spec o w (Nat.pair u c))
  have hKu : TotalIn o.oracle K := hK.comp (TotalIn.mkPair (TotalIn.const u) TotalIn.id)
  obtain ⟨t, htm, ht⟩ := R.tracked hKu
  have ht' : ∀ c, p.app (p.compose t qc) c = Part.some (numeral p (K c)) := fun c => by
    rw [p.app_compose, kq, Part.bind_some]
    exact ht c
  let y : TrArrow W (pcAssembly.{v} p o) :=
    { toFun := fun x => codeClass (K (uniqueChoice (existsUnique_partitionedRealizer W x)))
      tracker := p.compose t qc
      tracker_mem := RelativePCA.compose_mem htm hqc
      tracks := fun a x hx => by
        refine ⟨numeral p (K a), by rw [ht']; exact Part.mem_some _, ?_⟩
        rw [uniqueChoice_eq (existsUnique_partitionedRealizer W x) hx]
        exact realizes_codeClass _ }
  have hy : ∀ x c (hc : W.realizes c x), y.apply hc = numeral p (K c) := fun x c hc =>
    y.apply_eq hc (by rw [ht']; exact Part.mem_some _)
  refine ⟨y, hy, ?_⟩
  funext x
  set c := uniqueChoice (existsUnique_partitionedRealizer W x)
  have hc : W.realizes c x := uniqueChoice_spec (existsUnique_partitionedRealizer W x)
  set r := K c
  -- The argument of `h` is `(x, ([φ_r], r))`, named by `⟨c, r̄⟩`.
  have harg : ((partitionedExpose W).comp (expose y)).toFun x =
      ⟨(numeral p r, codeClass r), realizes_codeClass r⟩ :=
    Subtype.ext (Prod.ext (hy x c hc) rfl)
  change codeClass r = h.toFun (x, ((partitionedExpose W).comp (expose y)).toFun x)
  rw [harg]
  obtain ⟨c', hc', hcx⟩ := h.tracks (p.pair c (numeral p r))
    (x, ⟨(numeral p r, codeClass r), realizes_codeClass r⟩) ⟨c, numeral p r, rfl, hc, rfl⟩
  obtain ⟨d, rfl, hd⟩ := exists_code_of_realizes hcx
  rw [hd]
  refine codeClass_eq_of_progEq (hkz _ d ?_)
  rw [Registers.eval_spec, ← hw]
  refine ⟨uq, numeral p d, rfl, ⟨u, p.pair c (numeral p r), by simp,
    ⟨p.curryPairAt p.identity c, numeral p r, ⟨P, c, rfl, by simp, by simp [P]⟩, by simp [r, K],
      by simp⟩, hc'⟩, ?_⟩
  rw [ku]
  exact Part.mem_some _

/-- **Theorem 42.3**, last sentence, for the total transformers of its second clause: uniformly
on supplied partitioned parameter names, every tracked `t : W × N → N` has a tracked
`e : W → N` with `q(e(w)) = q(t(w, e(w)))`. It is the point of `intensional_recursion_param` for
`h(w, (x, a)) = q(t(w, ν⁻¹(x, a)))`, read back through `ν⁻¹`. -/
theorem fixedPoint_param (R : RegisterRealization p o) (W : Assembly.{0, v} p) [W.IsPartitioned]
    (t : TrArrow (Assembly.product W (numerals.{0, v} p)) (numerals.{0, v} p)) :
    ∃ e : TrArrow W (numerals.{0, v} p),
      ∀ w, ProgEq o (e.toFun w).down (t.toFun (w, e.toFun w)).down := by
  obtain ⟨_, _, hK⟩ := intensional_recursion_param.{v} R
  obtain ⟨y, -, hy⟩ := hK W ((TrArrow.prod (TrArrow.id W) (programUnexpose p o)).comp
    (t.comp (programCodeCover p o)))
  refine ⟨((partitionedExpose W).comp (expose y)).comp (programUnexpose p o), fun w => ?_⟩
  apply progEq_of_codeClass_eq
  exact (codeClass_programCode
    ((expose y).toFun ((partitionedExpose W).toFun w)).property).trans (congrFun hy w)

/-- **Theorem 42.3**, last sentence, for display (42.2): uniformly on supplied partitioned
parameter names. For partial computable `H` there is a total computable `k` with
`φ_{k(c)}(x) ≃ H(k(c), c, x)`, and on every partitioned `W` the map `w ↦ k(c)`, for `c` the name
of `w`, is tracked. -/
theorem recursion_param (R : RegisterRealization p o) {H : ℕ → ℕ → Prop}
    (hH : PartrecIn o.oracle H) :
    ∃ k : ℕ → ℕ, TotalIn o.oracle k ∧
      (∀ c x m, Registers.Eval o (k c) x m ↔ H (Nat.pair (k c) (Nat.pair c x)) m) ∧
      ∀ (W : Assembly.{0, v} p) [W.IsPartitioned], ∃ y : TrArrow W (numerals.{0, v} p),
        ∀ w c, W.realizes c w → (y.toFun w).down = k c := by
  obtain ⟨k, hk, hkH⟩ := exists_recursion (o := o) hH
  obtain ⟨qc, hqc, kq⟩ := R.numerical.quote
  obtain ⟨t, htm, ht⟩ := R.tracked hk.totalIn
  have ht' : ∀ c, p.app (p.compose t qc) c = Part.some (numeral p (k c)) := fun c => by
    rw [p.app_compose, kq, Part.bind_some]
    exact ht c
  refine ⟨k, hk.totalIn, hkH, fun W _ => ?_⟩
  refine ⟨{ toFun := fun w => ULift.up (k (uniqueChoice (existsUnique_partitionedRealizer W w)))
            tracker := p.compose t qc
            tracker_mem := RelativePCA.compose_mem htm hqc
            tracks := fun a w hw => ⟨numeral p (k a), by rw [ht']; exact Part.mem_some _, by
              change numeral p (k a) = numeral p (k _)
              rw [uniqueChoice_eq (existsUnique_partitionedRealizer W w) hw]⟩ },
    fun w c hc => ?_⟩
  change k _ = k c
  rw [uniqueChoice_eq (existsUnique_partitionedRealizer W w) hc]

end EffectiveDomainTheory.Relative

/-! ## Proposition 41.2 and Theorem 42.3 in `Eff` -/

namespace EffectiveDomainTheory.NativeComparison

open CategoryTheory EffectiveTopos EffectiveTopos.Computability Relative Programs
open Oracle (PartrecIn TotalIn)

local notation "K₁" => TuringMachine.nativeAlgebra.absolute

/-- **Proposition 41.2 in `Eff`**: the counit `ε_PC` has no section. With `programExposeIso`
(`ν : N ≅ Q PC`) and `programExpose_counit` (`ε ν = q`) at `K₁`, this is the proposition for the
numerical assembly presentation of `PC` in `Eff`. -/
theorem not_exists_section_counit :
    ¬ ∃ s : Assembly.quotientObject (pcAssembly.{v} K₁ none) ⟶
        Assembly.quotientObject (exposed (pcAssembly.{v} K₁ none)),
      s ≫ Assembly.quotientMap (exposureCounit (pcAssembly.{v} K₁ none)).toHom = 𝟙 _ :=
  Relative.not_exists_section_counit registerRealization

/-- **Proposition 41.2 in `Eff`**: two tracked implementations of `id_PC` with distinct
exposures. -/
theorem exists_padding_exposure :
    ∃ g : TrArrow (pcAssembly.{v} K₁ none) (pcAssembly.{v} K₁ none),
      g ≈ TrArrow.id _ ∧ ¬ expose g ≈ expose (TrArrow.id _) :=
  Relative.exists_padding_exposure registerRealization

/-- **Theorem 42.3 in `Eff`**, display (42.1), uniformly in the retained tracker. -/
theorem intensional_recursion :
    ∃ K : ℕ → ℕ, TotalIn (Registers.Syntax.oracle none) K ∧
      ∀ h : TrArrow (exposed (pcAssembly.{v} K₁ none)) (pcAssembly.{v} K₁ none),
        codePoint K₁ none (K h.tracker) ≈
          (terminalComparison K₁).comp ((expose (codePoint K₁ none (K h.tracker))).comp h) :=
  Relative.intensional_recursion registerRealization

/-- **Theorem 42.3 in `Eff`**, last sentence: uniformly on supplied partitioned parameter names. -/
theorem intensional_recursion_param :
    ∃ K : ℕ → ℕ, TotalIn (Registers.Syntax.oracle none) K ∧
      ∀ (W : Assembly.{0, v} K₁) [W.IsPartitioned]
        (h : TrArrow (Assembly.product W (exposed (pcAssembly.{v} K₁ none)))
          (pcAssembly.{v} K₁ none)),
        ∃ y : TrArrow W (pcAssembly.{v} K₁ none),
          (∀ w c (hc : W.realizes c w), y.apply hc = numeral K₁ (K (Nat.pair h.tracker c))) ∧
          y ≈ (TrArrow.pair (TrArrow.id W) ((partitionedExpose W).comp (expose y))).comp h :=
  Relative.intensional_recursion_param registerRealization

/-- **Theorem 42.3 in `Eff`**, last sentence, for the total transformers of its second clause. -/
theorem fixedPoint_param (W : Assembly.{0, v} K₁) [W.IsPartitioned]
    (t : TrArrow (Assembly.product W (numerals.{0, v} K₁)) (numerals.{0, v} K₁)) :
    ∃ e : TrArrow W (numerals.{0, v} K₁),
      ∀ w, ProgEq none (e.toFun w).down (t.toFun (w, e.toFun w)).down :=
  Relative.fixedPoint_param registerRealization W t

/-- **Theorem 42.3 in `Eff`**, last sentence, for display (42.2). -/
theorem recursion_param {H : ℕ → ℕ → Prop} (hH : PartrecIn (Registers.Syntax.oracle none) H) :
    ∃ k : ℕ → ℕ, TotalIn (Registers.Syntax.oracle none) k ∧
      (∀ c x m, Registers.Eval none (k c) x m ↔ H (Nat.pair (k c) (Nat.pair c x)) m) ∧
      ∀ (W : Assembly.{0, v} K₁) [W.IsPartitioned], ∃ y : TrArrow W (numerals.{0, v} K₁),
        ∀ w c, W.realizes c w → (y.toFun w).down = k c :=
  Relative.recursion_param registerRealization hH

end EffectiveDomainTheory.NativeComparison
