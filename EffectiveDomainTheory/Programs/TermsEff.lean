import EffectiveDomainTheory.Programs.SyntaxEff
import EffectiveDomainTheory.Programs.RefinementInvariance

/-!
# Partial-value terms over the trees of `Eff` (Propositions 40.3, 40.5, Theorems 40.6, 40.7)

Proposition 40.5 and Theorems 40.6 and 40.7 interpret the terms of
Proposition 40.3 in `Eff`. `PartialInterpretation`, `TermInterpretation` and
`RefinementInvariance` prove them for every `TermAlgebra` in a regular category with a
dominance-classified lifting. `SyntaxEff` constructs the trees of `Eff`. This module states the
results for those trees in `RT(B, A)`, with the Rosolini dominance and its lifting `L`.

* `effMonad`: **the monad on families in `Eff`** (Proposition 40.3).
* `interp_eff`: **(40.2)**, `α_X ∘ η^Syn = id` and `α_X ∘ μ^Syn = α_X ∘ Syn(α_X)`.
* `eval_bind_eff`: **(40.3)** as an equality of partial results: equal extents, and equal values
  on them.
* `interp_square_eff`: **(40.4)**, `L q ∘ α_C = α_X ∘ Syn(L q)` for an exact implementation.
* `invariance_under_refinement_eff`: **Theorem 40.7**. Two exact implementations over projective
  presentations have a common refinement whose composite covers. On it, (40.5) holds for every
  partial-value environment.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v

namespace EffectiveDomainTheory.Relative

open CategoryTheory CategoryTheory.Limits
open PartialMapClassifier (liftingFunctor)
open EffectiveTopos EffectiveTopos.Computability EffectiveTopos.Realizability
open EffectiveTopos.RealizabilityObject PartialSemantics
open Programs

variable {A : Type u} {p : RelativePCA A}
variable (L : ∀ Y : RealizabilityObject.{u, max u v} p,
  PartialMapClassifier truthRepresentation (sigmaTruth.{u, v} p) Y)
variable {I : Type} {R : Type (max u v)} {G : TreeSignature I R} {P : I → Type (max u v)}
variable [Named p I] [∀ i, Named p (P i)] [Named p R] [Selectable p R] [Selectable p I]

set_option hygiene false in
/-- The trees of `Eff` (`SyntaxEff`). -/
local notation "𝕋" => termAlgebra (p := p) G P

variable (G P) in
/-- **Proposition 40.3 in `Eff`**: the monad `Syn` on families of `RT(B, A)`. -/
def effMonad : Monad (G.Srt → RealizabilityObject.{u, max u v} p) :=
  (𝕋).monad

/-- **(40.2) for the trees in `Eff`**: `α_X ∘ η^Syn = id`, `α_X ∘ μ^Syn = α_X ∘ Syn(α_X)`. -/
theorem interp_eff (𝒳 : PartialSemantics L G (fun i => Names.{u, v} p (P i))) (s : G.Srt) :
    (𝕋).var _ s ≫ 𝒳.interp rosoliniDominance 𝕋 s = 𝟙 _ ∧
      (𝕋).join _ s ≫ 𝒳.interp rosoliniDominance 𝕋 s =
        (𝕋).map (𝒳.interp rosoliniDominance 𝕋) s ≫
          𝒳.interp rosoliniDominance 𝕋 s :=
  ⟨𝒳.var_interp 𝕋 s, 𝒳.join_interp 𝕋 s⟩

/-- **(40.3) for the trees in `Eff`**, as an equality of partial results: `eval_v ∘ σ^#` and
`eval_{eval_v ∘ σ}` have the same extent and the same value on it. -/
theorem eval_bind_eff (𝒳 : PartialSemantics L G (fun i => Names.{u, v} p (P i)))
    {V W : G.Srt → RealizabilityObject.{u, max u v} p}
    (σ : ∀ s, V s ⟶ (𝕋).obj W s) (v : ∀ s, W s ⟶ (L (𝒳.X s)).obj) (s : G.Srt) :
    (𝕋).bind σ s ≫ 𝒳.eval rosoliniDominance 𝕋 v s =
        𝒳.eval rosoliniDominance 𝕋
          (fun s => σ s ≫ 𝒳.eval rosoliniDominance 𝕋 v s) s ∧
      domainOf L ((𝕋).bind σ s ≫ 𝒳.eval rosoliniDominance 𝕋 v s) =
        domainOf L (𝒳.eval rosoliniDominance 𝕋
          (fun s => σ s ≫ 𝒳.eval rosoliniDominance 𝕋 v s) s) :=
  ⟨𝒳.eval_bind 𝕋 σ v s, (𝒳.eval_bind_extent 𝕋 σ v s).1⟩

/-- **(40.4) for the trees in `Eff`**: `L q ∘ α_C = α_X ∘ Syn(L q)` for an exact implementation
`𝒞` of `𝒳` over `q`. -/
theorem interp_square_eff {𝒞 𝒳 : PartialSemantics L G (fun i => Names.{u, v} p (P i))}
    {q : ∀ s, 𝒞.X s ⟶ 𝒳.X s} (hq : Implements rosoliniDominance 𝒞 𝒳 q) (s : G.Srt) :
    𝒞.interp rosoliniDominance 𝕋 s ≫
        (liftingFunctor rosoliniDominance L).map (q s) =
      (𝕋).map (fun s => (liftingFunctor rosoliniDominance L).map (q s)) s ≫
        𝒳.interp rosoliniDominance 𝕋 s :=
  hq.interp_square 𝕋 s

/-- **Theorem 40.7 for the trees in `Eff`.** Two exact implementations over projective
presentations of the same signature and literal symbols have a common refinement whose composite
`q̄` covers. For every partial-value environment `v : V → L P` the three evaluations agree,
domains included: `L q eval^C_{L p v} = eval^X_{L q̄ v} = L q' eval^{C'}_{L p' v}` (40.5). -/
theorem invariance_under_refinement_eff
    (𝒳 𝒞 𝒞' : PartialSemantics L G (fun i => Names.{u, v} p (P i)))
    (q : ∀ s, 𝒞.X s ⟶ 𝒳.X s) (q' : ∀ s, 𝒞'.X s ⟶ 𝒳.X s) [∀ s, IsRegularEpi (q s)]
    [∀ s, IsRegularEpi (q' s)] (hq : Implements rosoliniDominance 𝒞 𝒳 q)
    (hq' : Implements rosoliniDominance 𝒞' 𝒳 q') :
    ∃ 𝔓 : Refinement 𝒞 𝒞' 𝒳 q q', (∀ s, IsRegularEpi (𝔓.qbar s)) ∧
      ∀ {V : G.Srt → RealizabilityObject.{u, max u v} p} (v : ∀ s, V s ⟶ (L (𝔓.P s)).obj)
        (s : G.Srt),
        (𝒞.eval rosoliniDominance 𝕋
            (fun s => v s ≫ (liftingFunctor rosoliniDominance L).map (𝔓.p s)) s ≫
              (liftingFunctor rosoliniDominance L).map (q s) =
          𝒳.eval rosoliniDominance 𝕋
            (fun s => v s ≫ (liftingFunctor rosoliniDominance L).map (𝔓.qbar s)) s ∧
        𝒳.eval rosoliniDominance 𝕋
            (fun s => v s ≫ (liftingFunctor rosoliniDominance L).map (𝔓.qbar s)) s =
          𝒞'.eval rosoliniDominance 𝕋
            (fun s => v s ≫ (liftingFunctor rosoliniDominance L).map (𝔓.p' s)) s ≫
              (liftingFunctor rosoliniDominance L).map (q' s)) ∧
        (domainOf L (𝒞.eval rosoliniDominance 𝕋
            (fun s => v s ≫ (liftingFunctor rosoliniDominance L).map (𝔓.p s)) s) =
          domainOf L (𝒳.eval rosoliniDominance 𝕋
            (fun s => v s ≫ (liftingFunctor rosoliniDominance L).map (𝔓.qbar s)) s) ∧
        domainOf L (𝒳.eval rosoliniDominance 𝕋
            (fun s => v s ≫ (liftingFunctor rosoliniDominance L).map (𝔓.qbar s)) s) =
          domainOf L (𝒞'.eval rosoliniDominance 𝕋
            (fun s => v s ≫ (liftingFunctor rosoliniDominance L).map (𝔓.p' s)) s)) := by
  obtain ⟨𝔓, _, _, _, _, _, _, _, hcov, _⟩ :=
    invariance_under_refinement L 𝒳 𝒞 𝒞' q q' hq hq' (fun _ => names_projective)
  exact ⟨𝔓, hcov, fun v s => ⟨𝔓.eval_eq hq hq' 𝕋 v s,
    𝔓.domainOf_eval hq hq' 𝕋 v s⟩⟩

end EffectiveDomainTheory.Relative
