import EffectiveDomainTheory.Extensions.FunctionAlgebra
import EffectiveDomainTheory.Extensions.RelativeModels
import EffectiveDomainTheory.Realizers.RelativeSearch

/-!
# Raw application in function realizability (Part I, Proposition C.3.1)

This file is an extension: the manuscript, *Synthetic Computability via Effective Domain
Theory*, has no counterpart (see the Extensions section of `docs/standalone-index.md`). Its numbers
refer to the earlier manuscript *Synthetic Algorithmic Information and Randomness*.

Let `p` be a relative algebra over `K₂`: the absolute one, or the Kleene–Vesley pair `(K₂rec, K₂)`.
The Baire assembly is the assembly of ambient names: each sequence is named by itself.

* `support S`: the external support of a subobject `S` of an assembly, the elements at which `S` has
  a realizer. `support_denoteRaw` computes it from any realizability predicate denoting `S`.
* `app_local`, `app_local_code`: an output coordinate of `α · β` depends on a finite prefix of `β`
  and on a finite prefix of `α`.
* `PrefixOpen`: the open subsets of Baire space. `semidecidable_open`: **the external support of a
  `Σ`-classified subobject of the Baire assembly is open**, for arbitrary and for recursive
  trackers.
* `waitCode`: a recursive `α` with `α · β ↓ ↔ ∀ n, 0 < β n` (`app_waitCode_dom`). This set is not
  open (`positive_not_open`).
* `raw_application_not_classified`: **Proposition C.3.1**. No `Σ`-classified subobject of the Baire
  assembly has this external support. In particular `applicationDomain`, realized by the result of
  the application, is not `Σ`-classified.
* `kleeneVesley_globalElements`, `absolute_globalElements`: the global elements of the Baire
  assembly (§C.2.1).
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open EffectiveTopos EffectiveTopos.Computability EffectiveTopos.Realizability
open EffectiveTopos.RealizabilityObject

/-! ## External supports -/

namespace Relative

variable {A : Type u} {p : RelativePCA A} {X : Assembly.{u, max u v} p}

/-- The external support of a subobject of an assembly: the elements at which it is realized. -/
def support (S : Subobject (Assembly.quotientObject X)) : Set X :=
  {x | ∀ Q : Predicate (A := A) X, denoteRaw Q = S → ∃ c, Q c x}

theorem exists_of_denoteRaw_le {P Q : Predicate (A := A) X} (h : denoteRaw P ≤ denoteRaw Q) {x : X}
    (hx : ∃ c, P c x) : ∃ c, Q c x := by
  obtain ⟨r, -, hr⟩ := (denoteRaw_le_iff _ _).mp h
  obtain ⟨c, hc⟩ := hx
  obtain ⟨a, ha⟩ := X.inhabited x
  obtain ⟨b, -, hb⟩ := hr _ x ⟨a, c, rfl, ha, hc⟩
  exact ⟨b, hb⟩

/-- The support does not depend on the denoting predicate. -/
theorem support_denoteRaw (Q : Predicate (A := A) X) :
    support (denoteRaw Q) = {x | ∃ c, Q c x} :=
  Set.ext fun _ => ⟨fun h => h Q rfl, fun h _ e => exists_of_denoteRaw_le e.ge h⟩

/-- The support of the classifier of a family of streams is its hit support. -/
theorem support_streamClassifier (θ : X ⟶ streams.{u, v} p) :
    support (streamClassifier θ) = Hit θ := by
  rw [streamClassifier_eq, support_denoteRaw]
  exact Set.ext fun x => ⟨fun ⟨_, n, _, h⟩ => ⟨n, h⟩, fun ⟨n, h⟩ => ⟨_, n, rfl, h⟩⟩

instance (p : RelativePCA A) : Assembly.IsPartitioned (ambientNames.{u, v} p) where
  unique_realizer _ _ _ h k := h.trans k.symm

end Relative

namespace FunctionAlgebra

open Relative Programs
open Oracle (fstN sndN fstN_pair sndN_pair)

/-! ## Continuity of application -/

variable {α β γ : ℕ → ℕ}

theorem Out.local {n y : ℕ} (h : Out α β n y) :
    ∃ k, ∀ β', restrict β' k = restrict β k → Out α β' n y := by
  obtain ⟨k, e, l⟩ := h
  exact ⟨k, fun β' hβ => ⟨k, by rw [hβ]; exact e, fun j hj => by
    rw [restrict_mono hβ (by omega)]; exact l j hj⟩⟩

theorem Out.local_code {n y : ℕ} (h : Out α β n y) :
    ∃ k, ∀ α', restrict α' k = restrict α k → Out α' β n y := by
  obtain ⟨k, e, l⟩ := h
  obtain ⟨K, hK⟩ : ∃ K, ∀ j ≤ k, Nat.pair n (restrict β j) < K := by
    clear e l
    induction k with
    | zero => exact ⟨_ + 1, fun j hj => by
        obtain rfl : j = 0 := by omega
        exact Nat.lt_succ_self _⟩
    | succ k ih =>
      obtain ⟨K, hK⟩ := ih
      refine ⟨max K (Nat.pair n (restrict β (k + 1)) + 1), fun j hj => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le hj) with l | rfl
      · have := hK j (by omega); omega
      · omega
  refine ⟨K, fun α' hα => ?_⟩
  have q := fun i hi => (restrict_eq_iff.mp hα).2 i hi
  exact ⟨k, by rw [q _ (hK k le_rfl)]; exact e, fun j hj => by
    rw [q _ (hK j (by omega))]; exact l j hj⟩

/-- **A finite prefix of `α · β` depends on a finite prefix of `β`.** -/
theorem app_local (h : γ ∈ app α β) (m : ℕ) : ∃ k, ∀ β', restrict β' k = restrict β k →
    ∀ γ' ∈ app α β', restrict γ' m = restrict γ m := by
  rw [mem_app] at h
  have q : ∀ i < m, ∃ K, ∀ k ≥ K, ∀ β', restrict β' k = restrict β k →
      Out α β' i (γ i) := fun i _ => by
    obtain ⟨K, hK⟩ := (h i).local
    exact ⟨K, fun k hk β' hβ => hK β' (restrict_mono hβ hk)⟩
  obtain ⟨K, hK⟩ := eventually_all m q
  exact ⟨K, fun β' hβ γ' hγ => restrict_eq_iff.mpr ⟨rfl, fun i hi =>
    (mem_app.mp hγ i).unique (hK K le_rfl i hi β' hβ)⟩⟩

/-- An output coordinate of `α · β` depends on a finite prefix of `α`. -/
theorem app_local_code (h : γ ∈ app α β) (m : ℕ) : ∃ k, ∀ α', restrict α' k = restrict α k →
    ∀ γ' ∈ app α' β, γ' m = γ m := by
  obtain ⟨k, hk⟩ := (mem_app.mp h m).local_code
  exact ⟨k, fun α' hα γ' hγ => (mem_app.mp hγ m).unique (hk α' hα)⟩

/-! ## Open subsets of Baire space -/

/-- The open subsets of Baire space: membership is secured by a finite prefix. -/
def PrefixOpen (U : Set (ℕ → ℕ)) : Prop :=
  ∀ β ∈ U, ∃ k, ∀ β', restrict β' k = restrict β k → β' ∈ U

variable {p : RelativePCA (ℕ → ℕ)} (hp : p.app = app)

include hp

/-- A hit of a tracked family of streams on Baire space is secured by a finite prefix. -/
theorem hit_open (θ : ambientNames.{0, v} p ⟶ streams.{0, v} p) :
    PrefixOpen {β | ULift.up β ∈ Hit θ} := by
  rintro β ⟨n, hn⟩
  obtain ⟨t, -, ht⟩ := stream_family_name θ
  obtain ⟨c, hc, hs⟩ := ht β (ULift.up β) rfl
  have hb := hs n
  rw [hn, hp] at hb
  obtain ⟨m, hm⟩ : ∃ m, bit p true m ≠ bit p false m := by
    by_contra h
    exact Bool.noConfusion (bit_injective (p := p) (funext fun m =>
      not_not.mp (not_exists.mp h m)))
  obtain ⟨K, hK⟩ := app_local_code (Part.eq_some_iff.mp hb) m
  rw [hp] at hc
  obtain ⟨k, hk⟩ := app_local hc K
  refine ⟨k, fun β' hβ => ⟨n, ?_⟩⟩
  obtain ⟨c', hc', hs'⟩ := ht β' (ULift.up β') rfl
  have hb' := hs' n
  rw [hp] at hc' hb'
  have e := hK c' (hk β' hβ c' hc') _ (Part.eq_some_iff.mp hb')
  by_contra h
  rw [Bool.not_eq_true] at h
  rw [h] at e
  exact hm e.symm

/-- **Every `Σ`-classified subobject of the Baire assembly has open external support.** Trackers may
be arbitrary or recursive. -/
theorem semidecidable_open (S : Subobject (Assembly.quotientObject (ambientNames.{0, v} p)))
    (h : Semidecidable p S) : PrefixOpen {β | ULift.up β ∈ support S} := by
  obtain ⟨θ, rfl⟩ := exists_stream_of_semidecidable S h
  rw [support_streamClassifier]
  exact hit_open hp θ

omit hp

/-! ## A domain of raw application that is not open -/

/-- The procedure that returns zero at coordinate `n` once the input prefix has a positive value at
`n`, and never returns that coordinate otherwise. -/
def waitCode (x : ℕ) : ℕ := if look (fstN x) (sndN x) - 1 = 0 then 0 else 1

theorem waitCode_rec : Rec waitCode :=
  plain_closure.cond (plain_closure.pred (plain_closure.look (plain_closure.fst plain_closure.id)
    (plain_closure.snd plain_closure.id))) (plain_closure.const 0) (plain_closure.const 1)

theorem waitCode_restrict (β : ℕ → ℕ) (n k : ℕ) :
    waitCode (Nat.pair n (restrict β k)) = if n < k ∧ 0 < β n then 1 else 0 := by
  rw [waitCode, fstN_pair, sndN_pair, look_restrict]
  by_cases h : n < k
  · rw [ite_eq_left h, Nat.add_sub_cancel]
    by_cases h' : β n = 0
    · rw [ite_eq_left h', ite_eq_right (by omega)]
    · rw [ite_eq_right h', ite_eq_left ⟨h, by omega⟩]
  · rw [ite_eq_right h, ite_eq_left rfl, ite_eq_right fun k => h k.1]

/-- **`α · β ↓ ↔ ∀ n, β(n) > 0`.** -/
theorem app_waitCode_dom (β : ℕ → ℕ) : (app waitCode β).Dom ↔ ∀ n, 0 < β n := by
  rw [app_dom_iff]
  refine forall_congr' fun n => ?_
  simp only [waitCode_restrict]
  constructor
  · rintro ⟨k, hk⟩
    by_contra h
    rw [ite_eq_right fun q => h q.2] at hk
    omega
  · exact fun h => ⟨n + 1, by rw [ite_eq_left ⟨by omega, h⟩]; omega⟩

/-- When it is defined, the result is the zero sequence. -/
theorem app_waitCode (h : ∀ n, 0 < β n) : app waitCode β = Part.some fun _ => 0 :=
  app_eq_some.mpr fun n => out_of_sound (fun k z e => by
    rw [waitCode_restrict] at e
    split at e <;> omega) <| ((app_dom_iff.mp ((app_waitCode_dom β).mpr h)) n)

/-- The displayed domain is not open: every prefix of the constant sequence one extends to a
sequence with a later zero. -/
theorem positive_not_open : ¬ PrefixOpen {β | ∀ n, 0 < β n} := by
  intro h
  obtain ⟨k, hk⟩ := h (fun _ => 1) fun _ => Nat.one_pos
  have q := hk (fun n => if n < k then 1 else 0)
    (restrict_eq_iff.mpr ⟨rfl, fun i hi => ite_eq_left hi⟩) k
  beta_reduce at q
  rw [ite_eq_right (Nat.lt_irrefl k)] at q
  omega

/-- The domain of `β ↦ α · β` on the Baire assembly, realized by the result of the application. -/
def applicationDomain (p : RelativePCA (ℕ → ℕ)) (α : ℕ → ℕ) :
    Subobject (Assembly.quotientObject (ambientNames.{0, v} p)) :=
  denoteRaw fun c β => c ∈ p.app α β.down

theorem support_applicationDomain (p : RelativePCA (ℕ → ℕ)) (α : ℕ → ℕ) :
    support (applicationDomain.{v} p α) = {β | (p.app α β.down).Dom} :=
  (support_denoteRaw _).trans (Set.ext fun _ => Part.dom_iff_mem.symm)

/-- **Proposition C.3.1**, for every relative algebra over `K₂`: a recursive `α` whose application
domain `{β | ∀ n, β(n) > 0}` is not the external support of any `Σ`-classified subobject of the
Baire assembly. -/
theorem raw_application_not_classified : ∃ α, Rec α ∧ (∀ β, (app α β).Dom ↔ ∀ n, 0 < β n) ∧
    ∀ (p : RelativePCA (ℕ → ℕ)), p.app = app →
      (¬ Semidecidable p (applicationDomain.{v} p α)) ∧
        ∀ S : Subobject (Assembly.quotientObject (ambientNames.{0, v} p)),
          support S = {β | (app α β.down).Dom} → ¬ Semidecidable p S := by
  refine ⟨waitCode, waitCode_rec, app_waitCode_dom, fun p hp => ?_⟩
  have key : ∀ S : Subobject (Assembly.quotientObject (ambientNames.{0, v} p)),
      support S = {β | (app waitCode β.down).Dom} → ¬ Semidecidable p S := fun S hS h => by
    have o := semidecidable_open hp S h
    rw [hS] at o
    refine positive_not_open ?_
    have e : {β : ℕ → ℕ | ∀ n, 0 < β n} = {β | (app waitCode β).Dom} :=
      Set.ext fun β => (app_waitCode_dom β).symm
    rw [e]
    exact o
  exact ⟨key _ (by rw [support_applicationDomain, hp]), key⟩

/-- **Proposition C.3.1 in the absolute model** `RT(K₂, K₂)`. -/
theorem absolute_not_classified :
    ¬ Semidecidable algebra.absolute
      (applicationDomain.{v} algebra.absolute waitCode) := fun h => by
  have o := semidecidable_open rfl _ h
  rw [support_applicationDomain] at o
  exact positive_not_open fun β hβ => by
    obtain ⟨k, hk⟩ := o β ((app_waitCode_dom β).mpr hβ)
    exact ⟨k, fun β' e => (app_waitCode_dom β').mp (hk β' e)⟩

/-- **Proposition C.3.1 in the Kleene–Vesley model** `RT(K₂rec, K₂)`: there `α` itself is a
permitted tracker. -/
theorem kleeneVesley_not_classified : waitCode ∈ kleeneVesley.permitted ∧
    ¬ Semidecidable kleeneVesley (applicationDomain.{v} kleeneVesley waitCode) :=
  ⟨waitCode_rec, fun h => by
    have o := semidecidable_open rfl _ h
    rw [support_applicationDomain] at o
    exact positive_not_open fun β hβ => by
      obtain ⟨k, hk⟩ := o β ((app_waitCode_dom β).mpr hβ)
      exact ⟨k, fun β' e => (app_waitCode_dom β').mp (hk β' e)⟩⟩

/-! ## Global elements of the Baire assembly (§C.2.1) -/

/-- In `RT(K₂rec, K₂)` the global elements of the Baire assembly are the recursive sequences. -/
def kleeneVesley_globalElements : (globalOne.{0, v} kleeneVesley ⟶
    Assembly.quotientObject (ambientNames.{0, v} kleeneVesley)) ≃ {f : ℕ → ℕ // Rec f} :=
  ambientNames_globalElements kleeneVesley

/-- In `RT(K₂, K₂)` every sequence is a global element. -/
def absolute_globalElements : (globalOne.{0, v} algebra.absolute ⟶
    Assembly.quotientObject (ambientNames.{0, v} algebra.absolute)) ≃ (ℕ → ℕ) :=
  (ambientNames_globalElements algebra.absolute).trans (Equiv.Set.univ _)

end FunctionAlgebra

end EffectiveDomainTheory
