import EffectiveTopos.Topos.TruthSeparation

/-!
# Truth functions without external choice (§4)

A map `h : P → Ω` out of an assembly is a truth function `x ↦ f(x)`. Upstream proves this for a
partitioned `P` by lifting `h` through the support cover of `Ω` with the projectivity of `P`
(`RealizabilityObject.exists_truthFunction`), so through `Assembly.realizer`. Uniqueness of
truth values (`classifiedSubobject_injective`) and with it the subobject classifier
`truthRepresentation` inherit that dependence.

`ChoiceFree.exists_truthFunction` defines `f` by comprehension instead. Take a predicate `R`
presenting the functional relation of `h`. Then `f(x)` is the set of pairs `⟨c, d⟩` with
`R c (x, Q)` and `d ∈ Q`, for any truth value `Q`. The realizers of `R` that single-valuedness
turns into truth equalities transport `f(x)` into each related `Q`, and `d ↦ ⟨c, d⟩` transports
back. No element of a fibre is selected, and `P` need not be partitioned.

The statement is upstream's, so the dependency walk of the choice-free audit
(`scripts/ChoiceWalk.lean`) uses this proof in place of upstream's.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v

namespace EffectiveDomainTheory.Relative.ChoiceFree

open EffectiveTopos EffectiveTopos.Computability EffectiveTopos.Realizability
open EffectiveTopos.RealizabilityObject
open PartialCombinatoryAlgebra (Term)

variable {A : Type u} {p : RelativePCA A} {P : Assembly.{u, max u v} p}

variable (p) in
/-- The transport program `⟨c, ⟨c', d⟩⟩ ↦ π₁(s⟨c', c⟩)(d)`. With `c` and `c'` relating `x` to `Q`
and `Q'`, the single-valuedness tracker `s` gives a truth equality `Q' = Q`, whose first
component carries `d ∈ Q'` into `Q`. -/
def relTruthTerm (s : A) : Term A (Fin 2) :=
  .app (.app (.atom p.first) (.app (.atom s)
      (Term.pair p.toPartialCombinatoryAlgebra (.app (.atom p.first) (.var 1)) (.var 0))))
    (.app (.atom p.second) (.var 1))

theorem relTruthTerm_atoms {s : A} (hs : s ∈ p.permitted) :
    RelativePCA.AtomsIn p.permitted (relTruthTerm p s) :=
  ⟨⟨RelativePCA.first_mem, hs,
      RelativePCA.AtomsIn.pair ⟨RelativePCA.first_mem, trivial⟩ trivial⟩,
    RelativePCA.second_mem, trivial⟩

theorem app_relTruthTerm (s c c' d : A) :
    p.app (p.lambda₂At (relTruthTerm p s) c) (p.pair c' d) =
      (p.app s (p.pair c' c)).bind fun e => (p.app p.first e).bind fun g => p.app g d := by
  simp [p.app_lambda₂At, relTruthTerm, PartialCombinatoryAlgebra.evaluate, p.first_pair,
    p.second_pair, Part.bind_assoc]

/-- The truth value at `x` of a relation `R ⊆ P × Ω`: the pairs `⟨c, d⟩` of a witness `c` of
`R(x, Q)` and an element `d ∈ Q`. -/
def relTruth (R : Predicate (A := A) (P × ULift.{v} (Set A))) (x : P) : ULift.{v} (Set A) :=
  ⟨{n | ∃ (Q : ULift.{v} (Set A)) (c d : A), n = p.pair c d ∧ R c (x, Q) ∧ d ∈ Q.down}⟩

/-- **§4**, truth functions by comprehension: every map `h : P → Ω` out of an assembly is the
truth function of `relTruth R`, for any predicate `R` presenting `h`. -/
theorem eq_truthFunction_relTruth (h : Assembly.quotientObject P ⟶ truthValues.{u, v} p)
    (R : Predicate (A := A) (P × ULift.{v} (Set A)))
    (hR : Realizability.Relation.mk R = h.relation) :
    h = truthFunction (relTruth R) := by
  have hl : Entails p R (Realizability.Relation.compPred (p := p) (Assembly.diagonalPred P) R) := by
    have e := h.left
    rw [← hR] at e
    exact ((Realizability.Relation.mk_eq_mk _ _).mp e).2
  have hs : Entails p (Realizability.Relation.compPred (p := p) (fun a yx => R a (yx.2, yx.1)) R)
      (fun a QQ => TruthEquality p a QQ.1.down QQ.2.down) := by
    have e := h.single
    rw [← hR] at e
    exact e
  obtain ⟨tl, htlB, htl⟩ := hl
  obtain ⟨ts, htsB, hts⟩ := hs
  apply RealizabilityObject.Hom.eq_of_le
  rw [← hR]
  unfold truthFunction
  rw [mapOfSupport_relation]
  refine ⟨p.fanout (p.compose p.first tl) (p.fanout (p.lambda₂ (relTruthTerm p ts))
    (p.curryPair p.identity)), by
      have := RelativePCA.lambda₂_mem (relTruthTerm_atoms (p := p) htsB)
      permitted, ?_⟩
  rintro c ⟨x, Q⟩ hc
  obtain ⟨_, hm, y, a, c', rfl, ⟨hy, ha⟩, -⟩ := htl c (x, Q) hc
  change x = y at hy
  subst hy
  refine ⟨p.pair a (p.pair (p.lambda₂At (relTruthTerm p ts) c) (p.curryPairAt p.identity c)),
    ?_, a, _, rfl, ha, ?_⟩
  · have h₁ : a ∈ p.app (p.compose p.first tl) c := by
      rw [p.app_compose]
      exact Part.mem_bind hm (by rw [p.first_pair]; exact Part.mem_some a)
    rw [p.app_fanout]
    refine Part.mem_bind h₁ ?_
    simp [p.app_fanout]
  · refine ⟨_, _, rfl, ?_, ?_⟩
    · rintro n ⟨Q', c₁, d, rfl, hc₁, hd⟩
      obtain ⟨e, he, g₁, g₂, rfl, hg₁, -⟩ := hts (p.pair c₁ c) (Q', Q) ⟨x, c₁, c, rfl, hc₁, hc⟩
      obtain ⟨w, hw, hwQ⟩ := hg₁ d hd
      refine ⟨w, ?_, hwQ⟩
      rw [app_relTruthTerm]
      exact Part.mem_bind he (by simpa [p.first_pair] using hw)
    · intro d hd
      exact ⟨p.pair c d, by simp, Q, c, d, rfl, hc, hd⟩

/-- **§4**, without external choice: a map from a partitioned assembly to `Ω` is a truth function.
The statement of upstream's `RealizabilityObject.exists_truthFunction`, proved by comprehension
(`eq_truthFunction_relTruth`) instead of a projective lift. -/
theorem exists_truthFunction [Assembly.IsPartitioned P]
    (h : Assembly.quotientObject P ⟶ truthValues.{u, v} p) :
    ∃ f : P → ULift.{v} (Set A), h = truthFunction f := by
  obtain ⟨R, hR⟩ := _root_.Quotient.exists_rep h.relation
  exact ⟨relTruth R, eq_truthFunction_relTruth h R hR⟩

end EffectiveDomainTheory.Relative.ChoiceFree
