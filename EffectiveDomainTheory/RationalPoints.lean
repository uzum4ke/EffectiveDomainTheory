import EffectiveDomainTheory.RelativeRationals
import EffectiveDomainTheory.NumericalOperatorExamples
import EffectiveDomainTheory.NativeRegisters
import Mathlib.Data.EReal.Basic

/-!
# Global points of the rational-cut domain (Example 19.12, global effective points)

Example 19.12: "The global *effective* points, namely `EDcpoΣ(Eff)(1, D) ≅ Eff(1, PtΣ D)`, are
the lower semicomputable extended real values with nonempty rational lower cut." Global points are
effective points at the terminal object. This file proves the statement in every `RT(p)` with a
register realization `R : RegisterRealization p o`, for `c.e.` relative to the oracle of `o`. It
then specializes to `Eff = RT(K₁)` and to `RT(K₁^Z)`.

**Unions of rays**, for every rational order.

* `RationalOrder.rayUnion en H = {a | ∃ x [H(x) ∧ a < en(x)]}` is the union of the rays
  `(−∞, en(x))` over a family `H`.
* `isCut_rayUnion`: if `H` is inhabited, this is an inhabited lower cut with no greatest element.
  Density supplies the larger element, so no search is made.
* `admissible_rayUnion`: it is `Σ`-classified when `H` is and the index object is overt.

**Effective cuts are pointwise.** Let `F ⊆ Q × 1` be `Σ`-classified and `S_F` its global rationals.

* `holds_iff_forall`: on every tracked family of rationals, `F` holds exactly when each value lies
  in `S_F`. Pulled back to codes, `F` is the hit set of a tracked stream family. A family of
  rationals is covered by the family of its codes (`ratCodeCover`).
* `ratCE_of_semidecidable`: `S_F` is c.e. relative to the oracle.

**The global points.**

* `exists_globalPoint_iff`: a set `S ⊆ ℚ` is the set of rationals of a global effective point
  exactly when it is an inhabited rounded lower cut (`IsRoundedCut`) and c.e. (`RatCE`).
* `globalPoint_ext`: a global effective point is determined by its rationals.
* `globalPointsEquiv`: global effective points correspond to c.e. inhabited rounded cuts.
* `isRoundedCut_iff`, `lowerCut_injective`: inhabited rounded cuts are the cuts `{q | q < x}` of
  the extended reals `x ≠ −∞`, and `x` is determined by its cut.
* `globalPointsEReal`: global effective points correspond to the lower semicomputable extended
  reals with nonempty rational lower cut.
* `effGlobalPoints`: **the clause of Example 19.12 in `Eff`**, where `c.e.` is plain register
  computability. `oracleGlobalPoints`: the same in `RT(K₁^Z)`, relative to `Z`.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality IndexedLogic InternalLogic

/-! ## Unions of rays -/

namespace RationalOrder

section

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}
variable (O : RationalOrder ρ σ) {X J : C} (en : X ⟶ O.Q.carrier) (H : Subobject (X ⊗ J))

/-- The union of the rays `(−∞, en(x))` over the members of `H`: `{a | ∃ x [H(x) ∧ a < en(x)]}`. -/
def rayUnion : Subobject (O.Q.carrier ⊗ J) :=
  existsOn X (pull (lift (fst _ _) (snd _ _ ≫ snd _ _)) H ⊓
    pull (lift (snd _ _ ≫ fst _ _) (fst _ _ ≫ en)) O.lt)

omit [MonoidalClosed C] in
theorem holds_rayUnion {T : C} (a : T ⟶ O.Q.carrier) (j : T ⟶ J) :
    Family.Holds (O.rayUnion en H) a j ↔ Locally T (fun S e => ∃ x : S ⟶ X,
      Family.Holds H x (e ≫ j) ∧ O.lt.Factors (lift (e ≫ a) (x ≫ en))) := by
  rw [Family.Holds, rayUnion, holds_existsOn]
  simp only [holds_inf, holds_pull, comp_lift, lift_fst, lift_snd, lift_fst_assoc,
    lift_snd_assoc, Family.Holds]

omit [MonoidalClosed C] in
/-- An inhabited family generates an inhabited lower cut with no greatest element. -/
theorem isCut_rayUnion
    (hH : ∀ {T : C} (j : T ⟶ J), Locally T (fun S e => ∃ x : S ⟶ X, Family.Holds H x (e ≫ j))) :
    O.IsCut (O.rayUnion en H) where
  inhabited j := (hH j).bind fun S e ⟨x, hx⟩ =>
    (O.exists_lt (x ≫ en)).map fun V d ⟨a, ha⟩ => ⟨a, (O.holds_rayUnion en H a _).mpr
      (Locally.here ⟨d ≫ x,
        by simpa only [Category.id_comp, Category.assoc] using Family.reindex d hx,
        by simpa only [Category.id_comp, Category.assoc] using ha⟩)⟩
  lower j _ _ hab hb := (O.holds_rayUnion en H _ j).mpr
    (((O.holds_rayUnion en H _ j).mp hb).map fun S e ⟨x, hx, hbx⟩ =>
      ⟨x, hx, O.lt_of_le_of_lt (O.Q.reindex e hab) hbx⟩)
  noGreatest j _ ha := ((O.holds_rayUnion en H _ j).mp ha).bind fun S e ⟨x, hx, hax⟩ =>
    (O.dense hax).map fun V d ⟨c, hac, hcx⟩ => ⟨c, (O.holds_rayUnion en H c _).mpr
      (Locally.here ⟨d ≫ x,
        by simpa only [Category.id_comp, Category.assoc] using Family.reindex d hx,
        by simpa only [Category.id_comp, Category.assoc] using hcx⟩),
      by simpa only [Category.assoc] using hac⟩

omit [MonoidalClosed C] in
/-- The union of rays over a `Σ`-classified family on an overt object is `Σ`-classified. -/
theorem admissible_rayUnion (hD : IsDominance ρ σ) (hX : Overt ρ σ X)
    (hH : Admissible ρ σ H) : Admissible ρ σ (O.rayUnion en H) :=
  hX _ _ (admissible_inf hD (admissible_pullback ρ σ _ hH)
    (admissible_pullback ρ σ _ O.classified))

end

end RationalOrder

/-! ## Cuts of extended reals -/

/-- An inhabited rounded lower cut of rationals: nonempty, downward closed, with no greatest
element. The whole of `ℚ` is allowed. -/
structure IsRoundedCut (S : Set ℚ) : Prop where
  nonempty : S.Nonempty
  lower : ∀ ⦃a b : ℚ⦄, a ≤ b → b ∈ S → a ∈ S
  noGreatest : ∀ ⦃a : ℚ⦄, a ∈ S → ∃ b ∈ S, a < b

/-- A rational as an extended real. -/
abbrev ratE (q : ℚ) : EReal := ((q : ℝ) : EReal)

theorem ratE_lt_ratE {q r : ℚ} : ratE q < ratE r ↔ q < r := by
  rw [ratE, ratE, EReal.coe_lt_coe_iff, Rat.cast_lt]

theorem ratE_le_ratE {q r : ℚ} : ratE q ≤ ratE r ↔ q ≤ r := by
  rw [ratE, ratE, EReal.coe_le_coe_iff, Rat.cast_le]

/-- The rational lower cut `{q | q < x}` of an extended real. -/
def lowerCut (x : EReal) : Set ℚ := {q | ratE q < x}

theorem isRoundedCut_lowerCut {x : EReal} (hx : x ≠ ⊥) : IsRoundedCut (lowerCut x) where
  nonempty := by
    obtain ⟨q, -, hq⟩ := EReal.lt_iff_exists_rat_btwn.mp (bot_lt_iff_ne_bot.mpr hx)
    exact ⟨q, hq⟩
  lower _ _ hab hb := lt_of_le_of_lt (ratE_le_ratE.mpr hab) hb
  noGreatest a ha := by
    obtain ⟨b, hab, hb⟩ := EReal.lt_iff_exists_rat_btwn.mp ha
    exact ⟨b, hb, ratE_lt_ratE.mp hab⟩

theorem lowerCut_injective : Function.Injective lowerCut := by
  intro x y hxy
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · obtain ⟨q, hxq, hqy⟩ := EReal.lt_iff_exists_rat_btwn.mp h
    have : q ∈ lowerCut x := hxy ▸ hqy
    exact lt_asymm hxq this
  · obtain ⟨q, hyq, hqx⟩ := EReal.lt_iff_exists_rat_btwn.mp h
    have : q ∈ lowerCut y := hxy ▸ hqx
    exact lt_asymm hyq this

/-- Every inhabited rounded cut is the lower cut of its supremum. -/
theorem lowerCut_sSup {S : Set ℚ} (hS : IsRoundedCut S) : lowerCut (sSup (ratE '' S)) = S := by
  ext q
  constructor
  · intro hq
    obtain ⟨_, ⟨b, hb, rfl⟩, hqb⟩ := lt_sSup_iff.mp (show ratE q < sSup (ratE '' S) from hq)
    exact hS.lower (le_of_lt (ratE_lt_ratE.mp hqb)) hb
  · intro hq
    obtain ⟨b, hb, hqb⟩ := hS.noGreatest hq
    exact lt_of_lt_of_le (ratE_lt_ratE.mpr hqb) (le_sSup ⟨b, hb, rfl⟩)

theorem sSup_ne_bot {S : Set ℚ} (hS : IsRoundedCut S) : sSup (ratE '' S) ≠ ⊥ := by
  obtain ⟨q, hq⟩ := hS.nonempty
  exact ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (le_sSup ⟨q, hq, rfl⟩)

/-- **Inhabited rounded cuts are the lower cuts of extended reals other than `−∞`.** -/
theorem isRoundedCut_iff (S : Set ℚ) : IsRoundedCut S ↔ ∃ x : EReal, x ≠ ⊥ ∧ lowerCut x = S :=
  ⟨fun hS => ⟨_, sSup_ne_bot hS, lowerCut_sSup hS⟩,
    fun ⟨_, hx, hS⟩ => hS ▸ isRoundedCut_lowerCut hx⟩

/-! ## The rationals of `RT(p)` at the global context -/

namespace Relative

open EffectiveTopos EffectiveTopos.Computability EffectiveTopos.Realizability
open EffectiveTopos.RealizabilityObject
open Programs
open Oracle (fstN sndN TotalIn Decided)

variable {p : RelativePCA ℕ} {o : Registers.Syntax}

/-- A chosen code of a rational. -/
def ratCode (q : ℚ) : ℕ := (exists_ratDecode_eq q).choose

theorem ratDecode_ratCode (q : ℚ) : ratDecode (ratCode q) = q :=
  (exists_ratDecode_eq q).choose_spec

/-- The rational `q`, with a permitted name. -/
def ratPoint (q : ℚ) : (rationals.{0, v} p).Point :=
  ⟨ULift.up q, numeral p (ratCode q), numeral_mem p _, ratCode q, rfl, ratDecode_ratCode q⟩

variable (p) in
/-- The global point `q : 1 → Q`. -/
def ratPt (q : ℚ) : globalOne.{0, v} p ⟶ ratObject.{0, v} p :=
  Assembly.quotientMap (Assembly.constPoint _ (ratPoint q))

theorem eq_quotientMap_toUnit {V : Assembly.{0, v} p}
    (j : Assembly.quotientObject V ⟶ globalOne.{0, v} p) :
    j = Assembly.quotientMap (Assembly.partitionedUnitIsTerminal.from V) :=
  globalOneIsTerminal.hom_ext _ _

theorem comp_ratPt {V : Assembly.{0, v} p} (j : Assembly.quotientObject V ⟶ globalOne.{0, v} p)
    (q : ℚ) : j ≫ ratPt p q = Assembly.quotientMap (Assembly.constPoint V (ratPoint q)) := by
  rw [eq_quotientMap_toUnit j, ratPt, ← quotientMap_comp]
  exact congrArg Assembly.quotientMap (Assembly.Hom.ext fun _ => rfl)

/-- Strict inequality of global rationals. -/
theorem ratLt_ratPt {V : Assembly.{0, v} p} (j : Assembly.quotientObject V ⟶ globalOne.{0, v} p)
    (q : ℚ) (β : V ⟶ rationals.{0, v} p) :
    (ratOrder.{0, v} p).lt.Factors (lift (j ≫ ratPt p q) (Assembly.quotientMap β)) ↔
      ∀ w, q < (β w).down := by
  rw [comp_ratPt]
  exact ratOrder_lt _ _

/-! ### The codes of a family of rationals -/

section Codes

variable {W : Assembly.{0, v} p} (α : W ⟶ rationals.{0, v} p)

/-- The codes of a family of rationals: pairs `(w, n)` with `n` a code of `α(w)`. -/
abbrev ratCodeCover : Assembly.{0, v} p where
  Carrier := {z : W × ULift.{v} ℕ // ratDecode z.2.down = (α z.1).down}
  realizes r z := ∃ a, r = p.pair a (numeral p z.val.2.down) ∧ W.realizes a z.val.1
  inhabited z := (W.inhabited z.val.1).elim fun a ha => ⟨_, a, rfl, ha⟩

/-- `(w, n) ↦ w`. -/
def ratCodeFst : ratCodeCover α ⟶ W where
  toFun z := z.val.1
  tracked := ⟨p.first, by permitted, by
    rintro _ z ⟨a, rfl, ha⟩
    exact ⟨a, by simp, ha⟩⟩

/-- `(w, n) ↦ n`. -/
def ratCodeSnd : ratCodeCover α ⟶ numerals.{0, v} p where
  toFun z := z.val.2
  tracked := ⟨p.second, by permitted, by
    rintro _ z ⟨a, rfl, ha⟩
    exact ⟨_, by simp, rfl⟩⟩

/-- A tracker of `α` finds a code of `α(w)` from a name of `w`. -/
theorem ratCodeFst_cover : Assembly.Cover (ratCodeFst α) := by
  obtain ⟨t, ht, k⟩ := α.tracked
  refine ⟨p.fanout p.identity t, by permitted, ?_⟩
  intro b w hb
  obtain ⟨_, hc, n, rfl, hn⟩ := k b w hb
  refine ⟨⟨(w, ULift.up n), hn⟩, p.pair b (numeral p n), rfl, ?_, b, rfl, hb⟩
  rw [p.app_fanout, p.app_identity, Part.bind_some]
  exact Part.mem_map _ hc

instance : IsRegularEpi (Assembly.quotientMap (ratCodeFst α)) := by
  have : IsRegularEpi (ratCodeFst α) := Assembly.isRegularEpi_of_cover _ (ratCodeFst_cover α)
  change IsRegularEpi (Assembly.embedding.map _)
  infer_instance

theorem ratCodeFst_comp : ratCodeFst α ≫ α = ratCodeSnd α ≫ ratEnum :=
  Assembly.Hom.ext fun z => ULift.ext z.property.symm

end Codes

/-! ### Effective cuts are pointwise -/

section Pointwise

variable {F : Subobject (ratObject.{0, v} p ⊗ globalOne.{0, v} p)}

variable (F) in
/-- The rationals of `F` at the global context. -/
def globalMembers : Set ℚ := {q | Family.Holds F (ratPt p q) (𝟙 _)}

/-- On codes, a `Σ`-classified `F` is the hit set of a stream family. -/
theorem exists_codeStreams (hF : Semidecidable p F) :
    ∃ θ : numerals.{0, v} p ⟶ streams.{0, v} p,
      (∀ {W : Assembly.{0, v} p} (ν : W ⟶ numerals.{0, v} p)
        (j : Assembly.quotientObject W ⟶ globalOne.{0, v} p),
        Family.Holds F (Assembly.quotientMap (ν ≫ ratEnum)) j ↔ ∀ w, ν w ∈ Hit θ) ∧
      ∀ n : ℕ, ratDecode n ∈ globalMembers F ↔ ULift.up n ∈ Hit θ := by
  let c : Assembly.quotientObject (numerals.{0, v} p) ⟶
      ratObject.{0, v} p ⊗ globalOne.{0, v} p :=
    lift (Assembly.quotientMap ratEnum)
      (Assembly.quotientMap (Assembly.partitionedUnitIsTerminal.from _))
  obtain ⟨θ, hθ⟩ := exists_stream_of_semidecidable (pull c F) (semidecidable_pullback c hF)
  have hA : ∀ {W : Assembly.{0, v} p} (ν : W ⟶ numerals.{0, v} p)
      (j : Assembly.quotientObject W ⟶ globalOne.{0, v} p),
      Family.Holds F (Assembly.quotientMap (ν ≫ ratEnum)) j ↔ ∀ w, ν w ∈ Hit θ := by
    intro W ν j
    refine Iff.trans ?_ (factors_streamClassifier_iff θ ν)
    have e : Assembly.quotientMap ν ≫ c = lift (Assembly.quotientMap (ν ≫ ratEnum)) j := by
      rw [comp_lift, ← quotientMap_comp]
      congr 1
      exact globalOneIsTerminal.hom_ext _ _
    rw [hθ, holds_pull, e]
  refine ⟨θ, hA, fun n => ?_⟩
  have h := hA (Assembly.constPoint (Assembly.partitionedUnit p) (numeralPoint p n)) (𝟙 _)
  have e : Assembly.constPoint (Assembly.partitionedUnit p) (numeralPoint p n) ≫ ratEnum =
      Assembly.constPoint _ (ratPoint (ratDecode n)) :=
    Assembly.Hom.ext fun _ => rfl
  rw [e] at h
  exact h.trans ⟨fun k => k PUnit.unit, fun k _ => k⟩

/-- **An effective cut is pointwise**: on a tracked family of rationals, a `Σ`-classified `F`
holds exactly when every value is one of its global rationals. -/
theorem holds_iff_forall (hF : Semidecidable p F) {W : Assembly.{0, v} p}
    (α : W ⟶ rationals.{0, v} p) (j : Assembly.quotientObject W ⟶ globalOne.{0, v} p) :
    Family.Holds F (Assembly.quotientMap α) j ↔ ∀ w, (α w).down ∈ globalMembers F := by
  obtain ⟨θ, hA, hpt⟩ := exists_codeStreams hF
  constructor
  · intro h w
    obtain ⟨n, hn⟩ := exists_ratDecode_eq (α w).down
    have hcov := Family.reindex (Assembly.quotientMap (ratCodeFst α)) h
    rw [← quotientMap_comp, ratCodeFst_comp] at hcov
    have k := (hA (ratCodeSnd α) _).mp hcov ⟨(w, ULift.up n), hn⟩
    rw [← hn]
    exact (hpt n).mpr k
  · intro h
    refine Family.reflect (Assembly.quotientMap (ratCodeFst α)) ?_
    rw [← quotientMap_comp, ratCodeFst_comp]
    refine (hA (ratCodeSnd α) _).mpr fun z => ?_
    have hz := h z.val.1
    rw [← z.property] at hz
    exact (hpt _).mp hz

/-- The stream bits of a family of streams on numerals are tracked jointly in the numeral and the
stage. -/
theorem tracked_numeralStreams (θ : numerals.{0, v} p ⟶ streams.{0, v} p) :
    Tracked p (fun z : ℕ × ℕ => streamBits p (θ (ULift.up z.1)) z.2) := by
  obtain ⟨t, ht, k⟩ := stream_family_name θ
  refine (Realized.app (Realized.call (f := fun _ => (t : Raw p)) (Realized.const ht)
    (Tracked.fst (X := ℕ) (Y := ℕ))) Tracked.snd).congr fun z => ?_
  obtain ⟨c, hc, hcs⟩ := k (numeral p z.1) (ULift.up z.1) rfl
  have hc' : p.app t (numeral p z.1) = Part.some c := Part.eq_some_iff.mpr hc
  simp only [hc', Part.bind_some, name_nat]
  exact hcs z.2

end Pointwise

/-! ## The global points -/

variable (o) in
/-- A set of rationals is **c.e. relative to the oracle of `o`**: its codes are the domain of a
register program. Membership depends only on the rational, not on the code. -/
def RatCE (S : Set ℚ) : Prop := ∃ e, ∀ n, ratDecode n ∈ S ↔ ∃ m, Registers.Eval o e n m

variable (p) in
/-- The rational-cut domain of `RT(p)`. -/
abbrev ratCuts := (ratOrder.{0, v} p).presentation

variable (p) in
/-- The effective points of the rational-cut domain. -/
abbrev ratPoints : Subobject (ratCuts.{v} p).rounded.carrier :=
  Points.points (sigmaTruth.{0, v} p) (ratCuts.{v} p).rounded
    ((ratCuts.{v} p).obs (sigmaTruth.{0, v} p))

section Points

variable (R : RegisterRealization p o)

include R in
/-- The global rationals of a `Σ`-classified family are c.e. -/
theorem ratCE_of_semidecidable {F : Subobject (ratObject.{0, v} p ⊗ globalOne.{0, v} p)}
    (hF : Semidecidable p F) : RatCE o (globalMembers F) := by
  obtain ⟨θ, -, hpt⟩ := exists_codeStreams hF
  have hd : Decided o.oracle fun y => streamBits p (θ (ULift.up (fstN y))) (sndN y) = true :=
    R.decided_bits₂ (b := fun z : ℕ × ℕ => streamBits p (θ (ULift.up z.1)) z.2)
      (f := fstN) (g := sndN) (tracked_numeralStreams θ) (by totalIn_proj) (by totalIn_proj)
  obtain ⟨w, hw⟩ := exists_searchIndex hd
  refine ⟨w, fun n => (hpt n).trans ?_⟩
  simp only [hw, Oracle.fstN_pair, Oracle.sndN_pair]
  exact ⟨fun ⟨k, hk⟩ => ⟨0, rfl, k, hk⟩, fun ⟨_, _, k, hk⟩ => ⟨k, hk⟩⟩

include R in
/-- The codes of a c.e. set of rationals are the hit set of a stream family. -/
theorem exists_streams_of_ratCE {S : Set ℚ} (hS : RatCE o S) :
    ∃ θ : numerals.{0, v} p ⟶ streams.{0, v} p, ∀ n : ℕ, ULift.up n ∈ Hit θ ↔ ratDecode n ∈ S := by
  obtain ⟨e, he⟩ := hS
  have ht : Tracked p (fun z : ℕ × ℕ =>
      universalBits o ((z.1, (Nat.unpair z.2).1), e) (Nat.unpair z.2).2) :=
    ((tracked_stageBits R).comp ((Tracked.fst.pair (Tracked.fst.comp
      (Tracked.unpair.comp Tracked.snd))).pair ((Tracked.const (y := e) (numeral_mem p e)).pair
        (Tracked.snd.comp (Tracked.unpair.comp Tracked.snd))))).congr fun _ => rfl
  obtain ⟨θ, hθ⟩ := exists_streams_of_tracked (Y := numerals.{0, v} p) (Z := ℕ)
    (fun n => n.down) (fun _ _ h => h) ht
  refine ⟨θ, fun n => ?_⟩
  rw [he n]
  change (∃ k, streamBits p (θ (ULift.up n)) k = true) ↔ _
  simp only [hθ]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨_, (exists_universalBits_iff ((n, (Nat.unpair k).1), e)).mp ⟨_, hk⟩⟩
  · rintro ⟨m, hm⟩
    obtain ⟨s, hs⟩ := (exists_universalBits_iff ((n, m), e)).mpr hm
    exact ⟨Nat.pair m s, by simpa only [Nat.unpair_pair] using hs⟩


theorem mem_iff_globalMembers (I : globalOne.{0, v} p ⟶ (ratCuts.{v} p).rounded.carrier) (q : ℚ) :
    (ratCuts.{v} p).Mem (ratPt p q) I ↔ q ∈ globalMembers ((ratCuts.{v} p).memberFamily I) := by
  change _ ↔ Family.Holds ((ratCuts.{v} p).memberFamily I) (ratPt p q) (𝟙 _)
  rw [ApproximationPresentation.holds_memberFamily, Category.id_comp]

/-- The rationals of an effective global point form an inhabited rounded cut. -/
theorem isRoundedCut_of_point (I : globalOne.{0, v} p ⟶ (ratCuts.{v} p).rounded.carrier)
    (hI : (ratPoints.{v} p).Factors I) :
    IsRoundedCut (globalMembers ((ratCuts.{v} p).memberFamily I)) := by
  have hF := ((ratOrder.{0, v} p).factors_points_iff rosoliniDominance I).mp hI
  have hC := (ratOrder.{0, v} p).isCut_memberFamily I
  refine ⟨?_, fun a b hab hb => ?_, fun a ha => ?_⟩
  · obtain ⟨S, e, he, a, ha⟩ := hC.inhabited (𝟙 _)
    obtain ⟨V, _, d, hd⟩ := exists_partitioned_cover S
    obtain ⟨α, hα⟩ := Assembly.embedding_full (d ≫ a)
    have : IsRegularEpi (d ≫ e) := isRegularEpi_comp _ _
    obtain ⟨w⟩ := nonempty_of_globalCover (d ≫ e)
    have k := Family.reindex d ha
    rw [← hα] at k
    exact ⟨_, (holds_iff_forall hF α _).mp k w⟩
  · have hle : (ratOrder.{0, v} p).Q.relates (ratPt p a) (ratPt p b) := by
      change (ratCat.{0, v} p).relates (ratPt p a) (ratPt p b)
      rw [ratCat_relates, ratPt, ratPt, factors_ratLe]
      exact fun _ => hab
    exact hC.lower (𝟙 _) hle hb
  · obtain ⟨S, e, he, b, hb, hab⟩ := hC.noGreatest (𝟙 _) ha
    obtain ⟨V, _, d, hd⟩ := exists_partitioned_cover S
    obtain ⟨β, hβ⟩ := Assembly.embedding_full (d ≫ b)
    have : IsRegularEpi (d ≫ e) := isRegularEpi_comp _ _
    obtain ⟨w⟩ := nonempty_of_globalCover (d ≫ e)
    have k := Family.reindex d hb
    rw [← hβ] at k
    have k' := holds_precomp hab d
    rw [comp_lift, ← hβ, ← Category.assoc, ratLt_ratPt] at k'
    exact ⟨_, (holds_iff_forall hF β _).mp k w, k' w⟩

include R in
/-- A c.e. inhabited rounded cut is the set of rationals of an effective global point: the union
of the rays `(−∞, b)` over the codes of its members. -/
theorem exists_point_of_isRoundedCut {S : Set ℚ} (hS : IsRoundedCut S) (hce : RatCE o S) :
    ∃ I : globalOne.{0, v} p ⟶ (ratCuts.{v} p).rounded.carrier,
      (ratPoints.{v} p).Factors I ∧ globalMembers ((ratCuts.{v} p).memberFamily I) = S := by
  obtain ⟨θ, hθ⟩ := exists_streams_of_ratCE R hce
  let H : Subobject (Assembly.quotientObject (numerals.{0, v} p) ⊗ globalOne.{0, v} p) :=
    pull (fst _ _) (streamClassifier θ)
  have hH : ∀ {W : Assembly.{0, v} p} (ν : W ⟶ numerals.{0, v} p)
      (j : Assembly.quotientObject W ⟶ globalOne.{0, v} p),
      Family.Holds H (Assembly.quotientMap ν) j ↔ ∀ w, ν w ∈ Hit θ := by
    intro W ν j
    change (pull (fst _ _) (streamClassifier θ)).Factors _ ↔ _
    rw [holds_pull, lift_fst, factors_streamClassifier_iff]
  let F := (ratOrder.{0, v} p).rayUnion (Assembly.quotientMap ratEnum) H
  obtain ⟨q₀, hq₀⟩ := hS.nonempty
  have hinh : ∀ {T : RealizabilityObject.{0, v} p} (j : T ⟶ globalOne.{0, v} p),
      Locally T (fun S e => ∃ x : S ⟶ Assembly.quotientObject (numerals.{0, v} p),
        Family.Holds H x (e ≫ j)) := by
    intro T j
    refine Locally.here ⟨j ≫ Assembly.quotientMap
      (Assembly.constPoint _ (numeralPoint p (ratCode q₀))), ?_⟩
    have k := (hH (Assembly.constPoint (Assembly.partitionedUnit p)
      (numeralPoint p (ratCode q₀))) (𝟙 _)).mpr fun _ =>
        (hθ (ratCode q₀)).mpr (by rw [ratDecode_ratCode]; exact hq₀)
    simpa only [Category.id_comp, Category.comp_id] using Family.reindex j k
  have hC : (ratOrder.{0, v} p).IsCut F := (ratOrder.{0, v} p).isCut_rayUnion _ H hinh
  have hA : Admissible truthRepresentation (sigmaTruth.{0, v} p) F :=
    (ratOrder.{0, v} p).admissible_rayUnion _ H rosoliniDominance numerals_overt
      (semidecidable_pullback _ (streamClassifier_semidecidable θ))
  obtain ⟨I, hI, hIF⟩ :=
    ((ratOrder.{0, v} p).exists_point_iff_isCut rosoliniDominance F).mpr ⟨hC, hA⟩
  refine ⟨I, hI, Set.ext fun q => ?_⟩
  change Family.Holds ((ratCuts.{v} p).memberFamily I) (ratPt p q) (𝟙 _) ↔ q ∈ S
  rw [hIF, (ratOrder.{0, v} p).holds_rayUnion]
  constructor
  · rintro ⟨T, e, he, x, hx, hqx⟩
    obtain ⟨V, _, d, hd⟩ := exists_partitioned_cover T
    obtain ⟨ν, hν⟩ := Assembly.embedding_full (d ≫ x)
    have : IsRegularEpi (d ≫ e) := isRegularEpi_comp _ _
    obtain ⟨w⟩ := nonempty_of_globalCover (d ≫ e)
    have k := Family.reindex d hx
    rw [← hν] at k
    have k' := holds_precomp hqx d
    rw [comp_lift, ← Category.assoc, ← Category.assoc, ← hν, ← quotientMap_comp,
      ratLt_ratPt] at k'
    have hm := (hθ _).mp ((hH ν _).mp k w)
    exact hS.lower (le_of_lt (k' w)) hm
  · intro hq
    obtain ⟨b, hb, hqb⟩ := hS.noGreatest hq
    refine Locally.here ⟨Assembly.quotientMap
      (Assembly.constPoint _ (numeralPoint p (ratCode b))), ?_, ?_⟩
    · rw [Category.id_comp]
      exact (hH _ _).mpr fun _ => (hθ _).mpr (by rw [ratDecode_ratCode]; exact hb)
    · have e : Assembly.quotientMap (Assembly.constPoint (Assembly.partitionedUnit p)
            (numeralPoint p (ratCode b))) ≫ Assembly.quotientMap ratEnum =
          Assembly.quotientMap (Assembly.constPoint _ (ratPoint (p := p) b)) := by
        rw [← quotientMap_comp]
        exact congrArg Assembly.quotientMap
          (Assembly.Hom.ext fun _ => ULift.ext (ratDecode_ratCode b))
      rw [e, Category.id_comp]
      exact (ratOrder_lt _ _).mpr fun _ => hqb

include R in
/-- **Proposition 19.13, global points.** A set of rationals is the set of rationals of an effective
global point exactly when it is a c.e. inhabited rounded lower cut. -/
theorem exists_globalPoint_iff (S : Set ℚ) :
    (∃ I : globalOne.{0, v} p ⟶ (ratCuts.{v} p).rounded.carrier,
        (ratPoints.{v} p).Factors I ∧ ∀ q, (ratCuts.{v} p).Mem (ratPt p q) I ↔ q ∈ S) ↔
      IsRoundedCut S ∧ RatCE o S := by
  constructor
  · rintro ⟨I, hI, hS⟩
    have e : globalMembers ((ratCuts.{v} p).memberFamily I) = S :=
      Set.ext fun q => ((mem_iff_globalMembers I q).symm.trans (hS q))
    rw [← e]
    exact ⟨isRoundedCut_of_point I hI, ratCE_of_semidecidable R
      (((ratOrder.{0, v} p).factors_points_iff rosoliniDominance I).mp hI)⟩
  · rintro ⟨hS, hce⟩
    obtain ⟨I, hI, e⟩ := exists_point_of_isRoundedCut R hS hce
    exact ⟨I, hI, fun q => (mem_iff_globalMembers I q).trans (by rw [e])⟩

/-- **A global effective point is determined by its rationals.** -/
theorem globalPoint_ext {I J : globalOne.{0, v} p ⟶ (ratCuts.{v} p).rounded.carrier}
    (hI : (ratPoints.{v} p).Factors I) (hJ : (ratPoints.{v} p).Factors J)
    (h : ∀ q, (ratCuts.{v} p).Mem (ratPt p q) I ↔ (ratCuts.{v} p).Mem (ratPt p q) J) :
    I = J := by
  have hFI := ((ratOrder.{0, v} p).factors_points_iff rosoliniDominance I).mp hI
  have hFJ := ((ratOrder.{0, v} p).factors_points_iff rosoliniDominance J).mp hJ
  refine (ratCuts.{v} p).rounded_ext fun T e b => ?_
  rw [← ApproximationPresentation.holds_memberFamily,
    ← ApproximationPresentation.holds_memberFamily]
  obtain ⟨V, _, d, hd⟩ := exists_partitioned_cover T
  obtain ⟨β, hβ⟩ := Assembly.embedding_full (d ≫ b)
  have key : ∀ (K : globalOne.{0, v} p ⟶ (ratCuts.{v} p).rounded.carrier),
      Semidecidable p ((ratCuts.{v} p).memberFamily K) →
      (Family.Holds ((ratCuts.{v} p).memberFamily K) b e ↔
        ∀ w, (β w).down ∈ globalMembers ((ratCuts.{v} p).memberFamily K)) := fun K hK =>
    ⟨fun k => (holds_iff_forall hK β _).mp (hβ ▸ Family.reindex d k),
      fun k => Family.reflect d (hβ ▸ (holds_iff_forall hK β (d ≫ e)).mpr k)⟩
  rw [key I hFI, key J hFJ]
  exact forall_congr' fun w =>
    (mem_iff_globalMembers I _).symm.trans ((h _).trans (mem_iff_globalMembers J _))

include R in
/-- **Example 19.12.** The global effective points of the rational-cut domain correspond to the
c.e. inhabited rounded lower cuts of rationals. -/
def globalPointsEquiv :
    {I : globalOne.{0, v} p ⟶ (ratCuts.{v} p).rounded.carrier // (ratPoints.{v} p).Factors I} ≃
      {S : Set ℚ // IsRoundedCut S ∧ RatCE o S} where
  toFun I := ⟨globalMembers ((ratCuts.{v} p).memberFamily I.val),
    (exists_globalPoint_iff R _).mp ⟨I.val, I.property, fun q => mem_iff_globalMembers I.val q⟩⟩
  invFun S := ⟨((exists_globalPoint_iff R S.val).mpr S.property).choose,
    ((exists_globalPoint_iff R S.val).mpr S.property).choose_spec.1⟩
  left_inv I := by
    let S := globalMembers ((ratCuts.{v} p).memberFamily I.val)
    have hS : IsRoundedCut S ∧ RatCE o S :=
      (exists_globalPoint_iff R S).mp ⟨I.val, I.property, fun q => mem_iff_globalMembers I.val q⟩
    have h := ((exists_globalPoint_iff R S).mpr hS).choose_spec
    exact Subtype.ext (globalPoint_ext h.1 I.property fun q =>
      (h.2 q).trans (mem_iff_globalMembers I.val q).symm)
  right_inv S := Subtype.ext (Set.ext fun q =>
    (mem_iff_globalMembers _ q).symm.trans
      (((exists_globalPoint_iff R S.val).mpr S.property).choose_spec.2 q))

variable (o) in
/-- **A lower semicomputable extended real** relative to the oracle of `o`: the codes of the
rationals below it are the domain of a register program. -/
def LowerSemicomputable (x : EReal) : Prop := RatCE o (lowerCut x)

include R in
/-- **Example 19.12.** The global effective points of the rational-cut domain correspond to the
lower semicomputable extended reals with nonempty rational lower cut. -/
def globalPointsEReal :
    {I : globalOne.{0, v} p ⟶ (ratCuts.{v} p).rounded.carrier // (ratPoints.{v} p).Factors I} ≃
      {x : EReal // x ≠ ⊥ ∧ LowerSemicomputable o x} :=
  (globalPointsEquiv R).trans
    { toFun S := ⟨sSup (ratE '' S.val), sSup_ne_bot S.property.1, by
        rw [LowerSemicomputable, lowerCut_sSup S.property.1]
        exact S.property.2⟩
      invFun x := ⟨lowerCut x.val, isRoundedCut_lowerCut x.property.1, x.property.2⟩
      left_inv S := Subtype.ext (lowerCut_sSup S.property.1)
      right_inv x :=
        Subtype.ext (lowerCut_injective (lowerCut_sSup (isRoundedCut_lowerCut x.property.1))) }

theorem lowerCut_globalPointsEReal
    (I : {I : globalOne.{0, v} p ⟶ (ratCuts.{v} p).rounded.carrier //
      (ratPoints.{v} p).Factors I}) (q : ℚ) :
    ratE q < (globalPointsEReal R I).val ↔ (ratCuts.{v} p).Mem (ratPt p q) I.val := by
  change q ∈ lowerCut (sSup (ratE '' globalMembers ((ratCuts.{v} p).memberFamily I.val))) ↔ _
  have hS : IsRoundedCut (globalMembers ((ratCuts.{v} p).memberFamily I.val)) :=
    (globalPointsEquiv R I).property.1
  rw [lowerCut_sSup hS]
  exact (mem_iff_globalMembers _ _).symm

end Points

end Relative

/-! ## `Eff` and `RT(K₁^Z)` -/

open EffectiveTopos EffectiveTopos.Computability EffectiveTopos.RealizabilityObject Relative

local notation "K₁" => TuringMachine.nativeAlgebra.absolute

/-- **Example 19.12 in `Eff`.** The global effective points of the rational-cut domain correspond to
the lower semicomputable extended reals with nonempty rational lower cut, for plain register
computability. -/
def effGlobalPoints :
    {I : globalOne.{0, 0} K₁ ⟶ (ratOrder.{0, 0} K₁).presentation.rounded.carrier //
        (Points.points (sigmaTruth.{0, 0} K₁) (ratOrder.{0, 0} K₁).presentation.rounded
          ((ratOrder.{0, 0} K₁).presentation.obs (sigmaTruth.{0, 0} K₁))).Factors I} ≃
      {x : EReal // x ≠ ⊥ ∧ LowerSemicomputable none x} :=
  globalPointsEReal NativeComparison.registerRealization

/-- Example 19.12 in `RT(K₁^Z)`, by the oracle relativization of the earlier manuscript
(Proposition 7.31 of *Synthetic Algorithmic Information and Randomness*): the global effective
points correspond to the extended reals that are lower semicomputable relative to `Z`, with
nonempty rational lower cut. -/
def oracleGlobalPoints (Z : Set ℕ) :
    {I : globalOne.{0, 0} (Oracle.algebra Z).absolute ⟶
        (ratOrder.{0, 0} (Oracle.algebra Z).absolute).presentation.rounded.carrier //
        (Points.points (sigmaTruth.{0, 0} (Oracle.algebra Z).absolute)
          (ratOrder.{0, 0} (Oracle.algebra Z).absolute).presentation.rounded
          ((ratOrder.{0, 0} (Oracle.algebra Z).absolute).presentation.obs
            (sigmaTruth.{0, 0} (Oracle.algebra Z).absolute))).Factors I} ≃
      {x : EReal // x ≠ ⊥ ∧ LowerSemicomputable (some Z) x} :=
  globalPointsEReal (Oracle.registerRealization Z)

end EffectiveDomainTheory
