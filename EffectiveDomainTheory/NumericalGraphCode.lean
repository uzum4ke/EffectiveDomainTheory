import EffectiveDomainTheory.NumericalCompilers

/-!
# The exact code of a finite graph (Proposition 7.18, `j : G → N`)

Proposition 7.18: "There is also a total recursive `j : G → N` coding each finite partial graph
exactly. [...] For `j(g)` output a finite sequence of equality tests on the input, returning the
corresponding value if present and entering a loop otherwise."

`G` is presented by the enumeration `ν : N ↠ G` of finite lists of pairs (`graphEnum`). A map
`G → N` is a tracked function of list codes which respects `ν` (descent along the regular
epimorphism `ν`).

* **Equality of enumerated graphs is decidable**: `ν(l) = ν(l')` is the conjunction of the two
  decidable inclusions of `G` (`isDecidable_enumEq`, `factors_enumEq`), and it is decided by a
  tracked bit function `E` (`exists_enumEqDecision`).
* **The canonical list** `canon(l)` is the least `l'` with `ν(l') = ν(l)`. It is found by a
  terminating search with `E`, so it is total recursive (`totalIn_canon`), and it depends only on
  `ν(l)` (`canon_eq`).
* **The graph program** `e₀` on input `⟨l, x⟩` tests membership `(x, m) ∈ ν(l)` for
  `m = 0, 1, ...` (the recursive test `δ` of §7.4.1) and returns the first hit. Membership is
  functional, so `φ_{s(e₀, l)}(x) = m ⇔ (x, m) ∈ ν(l)` (`eval_graphProgram`).
* **`j`** descends `l ↦ s(e₀, canon(l))` along `ν` (`graphCode`, `graphEnum_graphCode`).
  **It codes each finite partial graph exactly** (`mem_graph_graphCode`): the graph of
  `q(j(g))` is `g`. Equivalently `q(j(g))` is the principal ideal `↓g` (`mem_graphCode_iff`).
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
open ObservedDcpo (pts)
open FunctionObject FinitePower

variable {p : RelativePCA ℕ} {o : Registers.Syntax}

/-! ## Points of `N` -/

theorem numPt_injective {a b : ℕ} (h : numPt.{v} p a = numPt p b) : a = b :=
  congrArg (fun f : Assembly.partitionedUnit p ⟶ numerals.{0, v} p => (f PUnit.unit).down)
    (Assembly.embedding.map_injective h)

/-! ## Equality of enumerated graphs -/

variable (p) in
/-- `G`, the object of finite partial graphs. -/
abbrev Gr : RealizabilityObject.{0, v} p :=
  (FiniteGraph.obj truthRepresentation (modelNumerals.{0, v} p)).carrier

variable (p) in
/-- `ν(l) = ν(l')`: the two inclusions. -/
def enumEq : Subobject ((modelNumerals.{0, v} p).N ⊗ (modelNumerals.{0, v} p).N) :=
  pull (lift (fst _ _ ≫ graphEnum.{v} p) (snd _ _ ≫ graphEnum.{v} p))
      (FiniteGraph.obj truthRepresentation (modelNumerals.{0, v} p)).matrix ⊓
    pull (lift (snd _ _ ≫ graphEnum.{v} p) (fst _ _ ≫ graphEnum.{v} p))
      (FiniteGraph.obj truthRepresentation (modelNumerals.{0, v} p)).matrix

theorem isDecidable_enumEq : Truth.IsDecidable truthRepresentation (enumEq.{v} p) :=
  ((FiniteGraph.isDecidable_matrix _).pull _).inf ((FiniteGraph.isDecidable_matrix _).pull _)

theorem factors_enumEq {T : RealizabilityObject.{0, v} p}
    (a b : T ⟶ (modelNumerals.{0, v} p).N) :
    (enumEq.{v} p).Factors (lift a b) ↔ a ≫ graphEnum.{v} p = b ≫ graphEnum.{v} p := by
  simp only [enumEq, Subobject.inf_factors, holds_pull, comp_lift, lift_fst_assoc, lift_snd_assoc]
  constructor
  · rintro ⟨h₁, h₂⟩
    exact FiniteGraph.obj_separated _ h₁ h₂
  · intro h
    rw [h]
    exact ⟨OmegaCat.refl _ _, OmegaCat.refl _ _⟩

variable (p) in
/-- The components `Q(numerals × numerals) → N × N`. -/
def pairOut : Assembly.quotientObject (Assembly.product (numerals.{0, v} p) (numerals p)) ⟶
    (modelNumerals.{0, v} p).N ⊗ (modelNumerals.{0, v} p).N :=
  lift (numQ (Assembly.fst _ _)) (numQ (Assembly.snd _ _))

theorem quotientMap_pairOut {W : Assembly.{0, v} p} (α β : W ⟶ numerals.{0, v} p) :
    Assembly.quotientMap (Assembly.pairLift α β) ≫ pairOut.{v} p = lift (numQ α) (numQ β) := by
  rw [pairOut, comp_lift, ← numQ_comp, ← numQ_comp]
  rfl

variable (p) in
/-- `E(l, l') ⇔ ν(l) = ν(l')`, on tracked families of list codes. -/
def EnumEqDecision (E : ℕ × ℕ → Bool) : Prop :=
  ∀ ⦃W : Assembly.{0, v} p⦄ (α β : W ⟶ numerals.{0, v} p),
    numQ α ≫ graphEnum.{v} p = numQ β ≫ graphEnum.{v} p ↔
      ∀ w, E ((α w).down, (β w).down) = true

variable (p) in
/-- **Equality of enumerated finite graphs is decided by a total recursive function** of the
list codes. -/
theorem exists_enumEqDecision :
    ∃ E : ℕ × ℕ → Bool, Tracked p E ∧ EnumEqDecision.{v} p E := by
  obtain ⟨d, hd⟩ := exists_decision (X := Assembly.product (numerals.{0, v} p) (numerals p))
    ((isDecidable_enumEq.{v} (p := p)).pull (pairOut.{v} p))
  refine ⟨fun z => (d (ULift.up z.1, ULift.up z.2)).down, ?_, fun W α β => ?_⟩
  · obtain ⟨t, ht, k⟩ := d.tracked
    refine ⟨t, ht, fun z => ?_⟩
    obtain ⟨b, hb, hbz⟩ := k (Programs.name p z) (ULift.up z.1, ULift.up z.2) ⟨_, _, rfl, rfl, rfl⟩
    rw [show b = _ from hbz] at hb
    exact Part.eq_some_iff.mpr hb
  · rw [← factors_enumEq, ← quotientMap_pairOut, ← holds_pull, hd]
    rfl

section Canon

variable {E : ℕ × ℕ → Bool} (hE : EnumEqDecision.{v} p E)
include hE

theorem enumEq_iff (l l' : ℕ) :
    numPt.{v} p l ≫ graphEnum.{v} p = numPt p l' ≫ graphEnum.{v} p ↔ E (l, l') = true := by
  rw [numPt, numPt, hE]
  exact ⟨fun h => h PUnit.unit, fun h _ => h⟩

theorem exists_enumEq_self (l : ℕ) : ∃ l', E (l', l) = true := ⟨l, (enumEq_iff hE l l).mp rfl⟩

/-- **The canonical list** of `ν(l)`: the least `l'` with `ν(l') = ν(l)`. -/
def canon (l : ℕ) : ℕ := Nat.find (exists_enumEq_self hE l)

theorem canon_spec (l : ℕ) :
    numPt.{v} p (canon hE l) ≫ graphEnum.{v} p = numPt p l ≫ graphEnum.{v} p :=
  (enumEq_iff hE _ _).mpr (Nat.find_spec (exists_enumEq_self hE l))

/-- The canonical list depends only on the graph. -/
theorem canon_eq {l l' : ℕ}
    (h : numPt.{v} p l ≫ graphEnum.{v} p = numPt p l' ≫ graphEnum.{v} p) :
    canon hE l = canon hE l' := by
  have k : ∀ l'', E (l'', l) = true ↔ E (l'', l') = true := fun l'' => by
    rw [← enumEq_iff hE, ← enumEq_iff hE, h]
  exact Nat.le_antisymm
    (Nat.find_min' (exists_enumEq_self hE l) ((k _).mpr (Nat.find_spec (exists_enumEq_self hE l'))))
    (Nat.find_min' (exists_enumEq_self hE l') ((k _).mp (Nat.find_spec (exists_enumEq_self hE l))))

/-- **The canonical list is total recursive**: a terminating search with `E`. -/
theorem totalIn_canon (R : RegisterRealization p o) (hEt : Tracked p E) :
    TotalIn o.oracle (canon hE) := by
  have hb : Tracked p (fun z : ℕ => if E (sndN z, fstN z) then 0 else 1) :=
    Tracked.ite (hEt.comp ((R.tracked_primrec PrimrecIn.id.snd).pair
      (R.tracked_primrec PrimrecIn.id.fst))) (Tracked.const (numeral_mem p 0))
      (Tracked.const (numeral_mem p 1))
  obtain ⟨w, hw⟩ := R.exists_index_of_tracked hb
  have hF : PartrecIn o.oracle fun z k => Registers.Eval o w z k :=
    (PartrecIn.comp (Registers.partrecIn_eval o)
      (TotalIn.mkPair (TotalIn.const w) TotalIn.id)).congr fun z k => by simp
  refine (PartrecIn.rfind hF).congr fun l m => ?_
  simp only [hw, Oracle.fstN_pair, Oracle.sndN_pair]
  rw [eq_comm (b := canon hE l), canon, Nat.find_eq_iff]
  refine and_congr ?_ (forall₂_congr fun j _ => ?_)
  · split_ifs with h <;> simp [h]
  · split_ifs with h <;> simp [h]

end Canon

/-! ## The graph program -/

section GraphProgram

variable (R : RegisterRealization p o)
variable {δ : (ℕ × ℕ) × ℕ → Bool} (hδ : GraphDecision.{v} p δ)

include hδ in
theorem graphDecision_iff (x m l : ℕ) :
    δ ((x, m), l) = true ↔ Mem truthRepresentation (lift (numPt.{v} p x) (numPt p m))
      (numPt p l ≫ graphEnum.{v} p ≫ FiniteGraph.code truthRepresentation _) := by
  rw [numPt, numPt, numPt, hδ]
  exact ⟨fun h _ => h, fun h => h PUnit.unit⟩

include hδ in
/-- Membership in an enumerated graph is functional. -/
theorem graphDecision_functional {x m m' l : ℕ} (h : δ ((x, m), l) = true)
    (h' : δ ((x, m'), l) = true) : m = m' := by
  rw [graphDecision_iff hδ] at h h'
  have k := FiniteGraph.code_functional (ρ := truthRepresentation) (modelNumerals.{0, v} p)
    (numPt.{v} p l ≫ graphEnum.{v} p) (𝟙 _) _ _ (by simpa using h) (by simpa using h')
    (by rw [lift_fst, lift_fst])
  rw [lift_snd, lift_snd] at k
  exact (numPt_injective k).symm

include hδ in
/-- Graph membership depends only on the enumerated graph. -/
theorem graphDecision_congr {l l' : ℕ}
    (h : numPt.{v} p l ≫ graphEnum.{v} p = numPt p l' ≫ graphEnum.{v} p) (x m : ℕ) :
    δ ((x, m), l) = true ↔ δ ((x, m), l') = true := by
  rw [graphDecision_iff hδ, graphDecision_iff hδ, reassoc_of% h]

include R in
/-- The search relation of the graph program: the first `m` with `(x, m) ∈ ν(l)`, on input
`⟨l, x⟩`. -/
theorem exists_graphProgram (hδt : Tracked p δ) :
    ∃ e₀, ∀ y m, Registers.Eval o e₀ y m ↔
      δ ((sndN y, m), fstN y) = true ∧ ∀ j < m, δ ((sndN y, j), fstN y) = false := by
  have hcomp : Tracked p (fun z : ℕ => ((sndN (fstN z), sndN z), fstN (fstN z))) :=
    ((R.tracked_primrec PrimrecIn.id.fst.snd).pair (R.tracked_primrec PrimrecIn.id.snd)).pair
      (R.tracked_primrec PrimrecIn.id.fst.fst)
  have hb : Tracked p (fun z : ℕ => if δ ((sndN (fstN z), sndN z), fstN (fstN z)) then 0 else 1) :=
    Tracked.ite (hδt.comp hcomp) (Tracked.const (numeral_mem p 0))
      (Tracked.const (numeral_mem p 1))
  obtain ⟨w, hw⟩ := R.exists_index_of_tracked hb
  have hF : PartrecIn o.oracle fun z k => Registers.Eval o w z k :=
    (PartrecIn.comp (Registers.partrecIn_eval o)
      (TotalIn.mkPair (TotalIn.const w) TotalIn.id)).congr fun z k => by simp
  obtain ⟨e₀, he₀⟩ := Registers.exists_index (o := o) (PartrecIn.rfind hF)
  refine ⟨e₀, fun y m => ?_⟩
  rw [← he₀]
  simp only [hw, Oracle.fstN_pair, Oracle.sndN_pair]
  refine and_congr ?_ (forall₂_congr fun j _ => ?_)
  · split_ifs with h <;> simp [h]
  · split_ifs with h <;> simp [h]

/-- **The graph program** `e₀`. -/
def graphProgram (hδt : Tracked p δ) : ℕ := (exists_graphProgram R hδt).choose

variable (hδt : Tracked p δ)

include hδ in
/-- **`s(e₀, l)` computes the finite graph `ν(l)` exactly**: equality tests on the input, the
corresponding value if present, and divergence otherwise. -/
theorem eval_graphProgram (l x m : ℕ) :
    Registers.Eval o (Registers.spec o (graphProgram R hδt) l) x m ↔ δ ((x, m), l) = true := by
  rw [Registers.eval_spec]
  refine ((exists_graphProgram R hδt).choose_spec _ _).trans ?_
  simp only [Oracle.fstN_pair, Oracle.sndN_pair]
  constructor
  · exact fun h => h.1
  · intro h
    refine ⟨h, fun j hj => ?_⟩
    by_contra hj'
    exact absurd (graphDecision_functional hδ (Bool.not_eq_false _ ▸ hj') h) hj.ne

end GraphProgram

/-! ## The descent `j : G → N` -/

section Code

variable (R : RegisterRealization p o)
variable {δ : (ℕ × ℕ) × ℕ → Bool} (hδ : GraphDecision.{v} p δ) (hδt : Tracked p δ)
variable {E : ℕ × ℕ → Bool} (hE : EnumEqDecision.{v} p E) (hEt : Tracked p E)

/-- `l ↦ s(e₀, canon(l))`, total recursive. -/
def listCode (l : ℕ) : ℕ := Registers.spec o (graphProgram R hδt) (canon hE l)

include hEt in
theorem totalIn_listCode : TotalIn o.oracle (listCode R hδt hE) := by
  have h₁ : TotalIn o.oracle fun y => Registers.spec o (graphProgram R hδt) y :=
    (primrec_spec₂ (PrimrecIn.const (graphProgram R hδt)) PrimrecIn.id).totalIn
  exact (TotalIn.comp h₁ (totalIn_canon hE R hEt)).congr fun _ _ => Iff.rfl

/-- `l ↦ s(e₀, canon(l))` as a map of numerals. -/
def listCodeHom : numerals.{0, v} p ⟶ numerals.{0, v} p :=
  numeralsMap (listCode R hδt hE) (R.tracked (totalIn_listCode R hδt hE hEt))

/-- The list code respects `ν`. -/
theorem listCode_respects {K : RealizabilityObject.{0, v} p}
    (a b : K ⟶ (modelNumerals.{0, v} p).N) (h : a ≫ graphEnum.{v} p = b ≫ graphEnum.{v} p) :
    a ≫ numQ (listCodeHom R hδt hE hEt) = b ≫ numQ (listCodeHom R hδt hE hEt) := by
  obtain ⟨V, _, d, _⟩ := exists_partitioned_cover K
  apply (cancel_epi d).mp
  obtain ⟨α, hα⟩ := exists_numerals_lift (d ≫ a)
  obtain ⟨β, hβ⟩ := exists_numerals_lift (d ≫ b)
  have hd : numQ α ≫ graphEnum.{v} p = numQ β ≫ graphEnum.{v} p := by
    rw [hα, hβ, Category.assoc, Category.assoc, h]
  rw [hE] at hd
  rw [← Category.assoc, ← Category.assoc, ← hα, ← hβ]
  change Assembly.quotientMap α ≫ numQ _ = Assembly.quotientMap β ≫ numQ _
  rw [← numQ_comp, ← numQ_comp]
  refine congrArg numQ (Assembly.Hom.ext fun w => ULift.ext ?_)
  exact congrArg (Registers.spec o _) (canon_eq hE ((enumEq_iff hE _ _).mpr (hd w)))

/-- **`j : G → N`**, the descent of the list code along `ν`. -/
def graphCode : Gr.{v} p ⟶ (modelNumerals.{0, v} p).N :=
  (exists_desc_of_regularEpi (graphEnum.{v} p) (numQ (listCodeHom R hδt hE hEt))
    fun a b h => listCode_respects R hδt hE hEt a b h).choose

@[reassoc]
theorem graphEnum_graphCode :
    graphEnum.{v} p ≫ graphCode R hδt hE hEt = numQ (listCodeHom R hδt hE hEt) :=
  (exists_desc_of_regularEpi (graphEnum.{v} p) (numQ (listCodeHom R hδt hE hEt))
    fun a b h => listCode_respects R hδt hE hEt a b h).choose_spec

include hδ in
/-- On a list code: the graph of `q(s(e₀, canon(l)))` is `ν(l)`. -/
theorem factors_listCode_iff {S : RealizabilityObject.{0, v} p}
    (l n m : S ⟶ (modelNumerals.{0, v} p).N) :
    (universalFamily R).Factors (lift (lift n m) (l ≫ numQ (listCodeHom R hδt hE hEt))) ↔
      (enumMem.{v} p).Factors (lift (lift n m) l) := by
  refine factors_iff_of_cover fun V _ d => ?_
  obtain ⟨lam, hlam⟩ := exists_numerals_lift (d ≫ l)
  obtain ⟨ν, hν⟩ := exists_numerals_lift (d ≫ n)
  obtain ⟨μ, hμ⟩ := exists_numerals_lift (d ≫ m)
  have hc : d ≫ l ≫ numQ (listCodeHom R hδt hE hEt) = numQ (lam ≫ listCodeHom R hδt hE hEt) := by
    rw [← Category.assoc, ← hlam]
    exact (numQ_comp _ _).symm
  simp only [comp_lift, ← hν, ← hμ, hc, ← hlam]
  rw [factors_universalFamily, factors_enumMem, hδ]
  refine forall_congr' fun w => ?_
  change Registers.Eval o (listCode R hδt hE (lam w).down) _ _ ↔ _
  rw [listCode, eval_graphProgram R hδ hδt, graphDecision_congr hδ (canon_spec hE _)]

include hδ in
/-- **`j` codes each finite partial graph exactly**: the graph of `q(j(g))` is `g`. -/
theorem mem_graph_graphCode {S : RealizabilityObject.{0, v} p} (g : S ⟶ Gr.{v} p)
    (n m : S ⟶ (modelNumerals.{0, v} p).N) :
    Mem truthRepresentation (lift n m)
        ((g ≫ graphCode R hδt hE hEt ≫ programCover.{v} R ≫ pcArrow p R) ≫
          graph truthRepresentation _) ↔
      Mem truthRepresentation (lift n m) (g ≫ FiniteGraph.code truthRepresentation _) := by
  have k := mem_graph_programCover R (g ≫ graphCode R hδt hE hEt) n m
  simp only [Category.assoc] at k ⊢
  rw [k]
  have top := IsPullback.of_hasPullback (graphEnum.{v} p) g
  have : IsRegularEpi (pullback.snd (graphEnum.{v} p) g) :=
    Regular.regularEpiIsStableUnderBaseChange.of_isPullback top
      (show IsRegularEpi (graphEnum.{v} p) from inferInstance)
  let π := pullback.snd (graphEnum.{v} p) g
  let l := pullback.fst (graphEnum.{v} p) g
  have hl : l ≫ graphEnum.{v} p = π ≫ g := pullback.condition
  change (universalFamily R).Factors _ ↔
    (Family.universal truthRepresentation _).Factors (lift (lift n m) _)
  constructor
  · intro h
    apply holds_of_cover π
    have k₁ := (factors_listCode_iff R hδ hδt hE hEt l (π ≫ n) (π ≫ m)).mp (by
      have := holds_precomp h π
      rwa [comp_lift, comp_lift, ← Category.assoc π g, ← hl, Category.assoc,
        graphEnum_graphCode] at this)
    rw [factors_enumMem] at k₁
    rw [comp_lift, comp_lift, ← Category.assoc π g, ← hl]
    simpa only [Category.assoc] using k₁
  · intro h
    apply holds_of_cover π
    have k₁ : (enumMem.{v} p).Factors (lift (lift (π ≫ n) (π ≫ m)) l) := by
      rw [factors_enumMem]
      have := holds_precomp h π
      rw [comp_lift, comp_lift, ← Category.assoc π g, ← hl] at this
      simpa only [Category.assoc] using this
    have k₂ := (factors_listCode_iff R hδ hδt hE hEt l (π ≫ n) (π ≫ m)).mpr k₁
    rwa [comp_lift, comp_lift, ← Category.assoc π g, ← hl, Category.assoc,
      graphEnum_graphCode]

include hδ in
/-- **`q(j(g))` is the principal ideal `↓g`**: a finite graph `h` is a member of `q(j(g))` exactly
when `h ⊆ g`. -/
theorem mem_graphCode_iff {S : RealizabilityObject.{0, v} p} (g h : S ⟶ Gr.{v} p) :
    (pres truthRepresentation (modelNumerals.{0, v} p)).Mem h
        (g ≫ graphCode R hδt hE hEt ≫ programCover.{v} R ≫ pcArrow p R) ↔
      (FiniteGraph.obj truthRepresentation (modelNumerals.{0, v} p)).relates h g := by
  rw [mem_iff_le_graph, FiniteGraph.relates_iff]
  refine forall_congr' fun T => forall_congr' fun e => forall_congr' fun x => imp_congr Iff.rfl ?_
  have k := mem_graph_graphCode R hδ hδt hE hEt (e ≫ g) (x ≫ fst _ _) (x ≫ snd _ _)
  rw [lift_comp_fst_snd] at k
  simpa only [Category.assoc] using k

end Code

end EffectiveDomainTheory.Relative
