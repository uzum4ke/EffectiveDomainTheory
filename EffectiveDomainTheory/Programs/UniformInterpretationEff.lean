import EffectiveDomainTheory.Programs.UniformInterpretation
import EffectiveDomainTheory.Programs.ComponentwiseTracking

/-!
# Terms with a varying operation symbol in the effective topos (40.3–40.7)

The statements of `UniformTermMonad` and `UniformInterpretation` for `Eff = RT(K₁, K₁)` and the
Rosolini dominance. The signature `G` has any number of operation symbols. Its hypothesis
`TrackedSignature` says that the sorting data are computed from the name of the symbol.

* `termMonad_eff`: **Proposition 40.3**, the monad on the families of `Eff`; `presentedTerms_eff`:
  its agreement with the presented trees.
* `interp_uniform_eff`, `eval_bind_uniform_eff`: **Proposition 40.5**, (40.2) and (40.3).
* `exists_implementation_eff`, `interp_square_uniform_eff`: **Theorem 40.6**, (40.4).
* `invariance_uniform_eff`: **Theorem 40.7**, (40.5).
* `Componentwise.symbols`: the example of the text, "sorts `N + {o}` and computably tagged symbols
  `c_n : n → o`", with infinitely many symbols, satisfies the hypothesis
  (`Componentwise.tracked_symbols`).
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe v

namespace EffectiveDomainTheory.Relative

open CategoryTheory CategoryTheory.Limits
open EffectiveTopos EffectiveTopos.Computability EffectiveTopos.Realizability
open EffectiveTopos.RealizabilityObject EffectiveTopos.Partiality
open Programs PartialModel TermSignature

local notation "K₁" => TuringMachine.nativeAlgebra.absolute
set_option hygiene false in
local notation "Effₑ" => RealizabilityObject.{0, v} K₁
set_option hygiene false in
local notation "ρₑ" => truthRepresentation.{0, v} (p := K₁)
set_option hygiene false in
local notation "σₑ" => sigmaTruth.{0, v} K₁
set_option hygiene false in
local notation "hDₑ" => rosoliniDominance.{0, v} (p := K₁)

variable {I : Type} {R : Type v} {G : TreeSignature I R}
variable [Named K₁ I] [Named K₁ R] [Named K₁ G.Srt] (hG : TrackedSignature K₁ G)

/-- **Proposition 40.3 in `Eff`**: the monad `Syn` on the families of `Eff` over the sorts, for
every named signature and every family `Λ` of literals. -/
def termMonad_eff (Λ : Over (sortObject.{0, v} K₁ G)) : Monad (Over (sortObject.{0, v} K₁ G)) :=
  (familyTerms hG Λ).monad

/-- **Proposition 40.3 in `Eff`**: the terms over a presented family are the presented trees, as
algebras and with the same variables. Substitution, relabelling and flattening agree by
`presentedTerms_bind`, `presentedTerms_map` and `presentedTerms_join`. -/
theorem presentedTerms_eff (P : I → Type v) [∀ i, Named K₁ (P i)] {V : G.Srt → Type v}
    [∀ s, Named K₁ (V s)] (hV : Tracked K₁ (SortedPoint.sort : SortedPoint V → G.Srt)) :
    ∃ e : (familyTerms hG (literals.{0, v} P hG)).obj
        (displayed.{0, v} (SortedPoint.sort : SortedPoint V → G.Srt) hV) ≅ trees P hG hV,
      IsHom ((familyTerms hG (literals.{0, v} P hG)).alg _) (treeAlg P hG hV) e.hom ∧
        IsHom (treeAlg P hG hV) ((familyTerms hG (literals.{0, v} P hG)).alg _) e.inv ∧
        (familyTerms hG (literals.{0, v} P hG)).var _ ≫ e.hom = treeVar P hG hV :=
  let 𝕋 := familyTerms hG (literals.{0, v} P hG)
  IsFree.exists_iso hG ⟨fun B φ => ⟨𝕋.fold B φ, 𝕋.fold_hom B φ, 𝕋.var_fold B φ⟩,
    fun hg hg' e => 𝕋.hom_ext hg hg' e⟩ (isFree_trees hG P)

variable {L : ∀ Y : Effₑ, PartialMapClassifier ρₑ σₑ Y}
variable {Λ ΛC ΛC' ΛX X Y Y' U V : Over (sortObject.{0, v} K₁ G)}

/-- **(40.2)**, in `Eff`, uniformly in the operation name: `α_X ∘ η^Syn = id`,
`α_X ∘ μ^Syn = α_X ∘ Syn(α_X)`. -/
theorem interp_uniform_eff (𝒳 : PartialModel hDₑ L (namedSignature.{0, v} hG) Λ X) :
    (familyTerms hG Λ).var _ ≫ 𝒳.interp (relativelyCompact_positions hG) (familyTerms hG Λ) = 𝟙 _ ∧
      (familyTerms hG Λ).join _ ≫ 𝒳.interp (relativelyCompact_positions hG) (familyTerms hG Λ) =
        (familyTerms hG Λ).map (𝒳.interp (relativelyCompact_positions hG) (familyTerms hG Λ)) ≫
          𝒳.interp (relativelyCompact_positions hG) (familyTerms hG Λ) :=
  interp_uniform hG 𝒳

/-- **(40.3)**, in `Eff`, uniformly in the operation name, as an equality of partial results:
`eval_v ∘ σ^#` and `eval_{eval_v ∘ σ}` have the same extent and the same value on it. -/
theorem eval_bind_uniform_eff (𝒳 : PartialModel hDₑ L (namedSignature.{0, v} hG) Λ X)
    (s : U ⟶ (familyTerms hG Λ).obj V) (v : V ⟶ partialFamily hDₑ L X) :
    (familyTerms hG Λ).bind s ≫ 𝒳.eval (relativelyCompact_positions hG) (familyTerms hG Λ) v =
        𝒳.eval (relativelyCompact_positions hG) (familyTerms hG Λ)
          (s ≫ 𝒳.eval (relativelyCompact_positions hG) (familyTerms hG Λ) v) ∧
      domainOf L (partialVal hDₑ L ((familyTerms hG Λ).bind s ≫
          𝒳.eval (relativelyCompact_positions hG) (familyTerms hG Λ) v).left) =
        domainOf L (partialVal hDₑ L (𝒳.eval (relativelyCompact_positions hG)
          (familyTerms hG Λ) (s ≫ 𝒳.eval (relativelyCompact_positions hG)
            (familyTerms hG Λ) v)).left) :=
  eval_bind_uniform hG 𝒳 s v

/-- **(40.4)** and its consequences, in `Eff`, uniformly in the operation name: for an exact
implementation `𝒞` of `𝒳` along `q`, `L q ∘ α_C = α_X ∘ Syn(L q)`; every term has the same domain in
both, and the values agree there. -/
theorem interp_square_uniform_eff {𝒞 : PartialModel hDₑ L (namedSignature.{0, v} hG) Λ Y}
    {𝒳 : PartialModel hDₑ L (namedSignature.{0, v} hG) Λ X} {q : Y ⟶ X}
    (hq : Implements 𝒞 𝒳 q) :
    𝒞.interp (relativelyCompact_positions hG) (familyTerms hG Λ) ≫
          partialMap hDₑ L q =
        (familyTerms hG Λ).map (partialMap hDₑ L q) ≫
          𝒳.interp (relativelyCompact_positions hG) (familyTerms hG Λ) ∧
      ∀ {V : Over (sortObject.{0, v} K₁ G)} (w : V ⟶ partialFamily hDₑ L Y),
        domainOf L (partialVal hDₑ L (𝒞.eval (relativelyCompact_positions hG)
            (familyTerms hG Λ) w).left) =
          domainOf L (partialVal hDₑ L (𝒳.eval (relativelyCompact_positions hG)
            (familyTerms hG Λ) (w ≫ partialMap hDₑ L q)).left) ∧
        ∀ {T : Effₑ} (n : T ⟶ ((familyTerms hG Λ).obj V).left)
          (x : T ⟶ X.left),
          n ≫ partialVal hDₑ L (𝒳.eval (relativelyCompact_positions hG)
              (familyTerms hG Λ) (w ≫ partialMap hDₑ L q)).left =
                x ≫ (L X.left).defined ↔
            ∃ c : T ⟶ Y.left, n ≫ partialVal hDₑ L
              (𝒞.eval (relativelyCompact_positions hG) (familyTerms hG Λ) w).left =
                c ≫ (L Y.left).defined ∧ c ≫ q.left = x :=
  interp_square_uniform hG hq

/-- **Theorem 40.6 in `Eff`**: every partial model has an exact implementation on the names of a
cover, found by one first-hit search for all operation symbols. -/
theorem exists_implementation_eff {W : Type v} [Named K₁ W] {srt : W → G.Srt} {hs : Tracked K₁ srt}
    (𝒳 : PartialModel hDₑ L (namedSignature.{0, v} hG) Λ X) (q : displayed.{0, v} srt hs ⟶ X)
    [IsRegularEpi q.left] (hΛ : RegularProjective Λ.left) :
    ∃ 𝒞 : PartialModel hDₑ L (namedSignature.{0, v} hG) Λ (displayed.{0, v} srt hs),
      Implements 𝒞 𝒳 q :=
  exists_implementation hG L 𝒳 q hΛ

/-- **Theorem 40.7 in `Eff`**, uniformly in the operation name. Two exact implementations over
projective presentations `q : C ↠ X`, `q' : C' ↠ X`, with their own names of the interpreted
literals, have a partitioned projective common refinement `P ↠ C ×_X C'` with common labels `M`. The
paired implementations lift to `P`. For every partial-value environment `v : V → L P` the
evaluations of the terms with the common labels agree, through the projections `R_V`, `R^X_V`,
`R'_V`: `L q eval^C_{L p v} R_V = eval^X_{L q̄ v} R^X_V = L q' eval^{C'}_{L p' v} R'_V` (40.5),
domains included. -/
theorem invariance_uniform_eff
    {𝒳 : PartialModel hDₑ L (namedSignature.{0, v} hG) ΛX X}
    {𝒞 : PartialModel hDₑ L (namedSignature.{0, v} hG) ΛC Y}
    {𝒞' : PartialModel hDₑ L (namedSignature.{0, v} hG) ΛC' Y'}
    {q : Y ⟶ X} {q' : Y' ⟶ X} [IsRegularEpi q.left] [IsRegularEpi q'.left]
    {l : ΛC ⟶ ΛX} {l' : ΛC' ⟶ ΛX} [IsRegularEpi l.left] [IsRegularEpi l'.left]
    (hq : Implements 𝒞 (𝒳.relabel l) q) (hq' : Implements 𝒞' (𝒳.relabel l') q') :
    ∃ (𝔓 : Refinement q q') (M : Over (sortObject.{0, v} K₁ G)) (m : M ⟶ ΛC) (m' : M ⟶ ΛC')
      (𝔐 : PartialModel hDₑ L (namedSignature.{0, v} hG) M 𝔓.P),
      m ≫ l = m' ≫ l' ∧ (RegularProjective 𝔓.P.left ∧ RegularProjective M.left) ∧
      (IsRegularEpi 𝔓.p.left ∧ IsRegularEpi 𝔓.p'.left ∧ IsRegularEpi 𝔓.qbar.left) ∧
      (IsRegularEpi m.left ∧ IsRegularEpi m'.left ∧ IsRegularEpi (m ≫ l).left) ∧
      (Implements 𝔐 (𝒞.relabel m) 𝔓.p ∧ Implements 𝔐 (𝒞'.relabel m') 𝔓.p' ∧
        Implements 𝔐 (𝒳.relabel (m ≫ l)) 𝔓.qbar) ∧
      ∀ {V : Over (sortObject.{0, v} K₁ G)} (v : V ⟶ partialFamily hDₑ L 𝔓.P),
        ((familyTerms hG M).relabel (familyTerms hG ΛC) m V ≫
              𝒞.eval (relativelyCompact_positions hG) (familyTerms hG ΛC)
                (v ≫ partialMap hDₑ L 𝔓.p) ≫ partialMap hDₑ L q =
            (familyTerms hG M).relabel (familyTerms hG ΛX) (m ≫ l) V ≫
              𝒳.eval (relativelyCompact_positions hG) (familyTerms hG ΛX)
                (v ≫ partialMap hDₑ L 𝔓.qbar) ∧
          (familyTerms hG M).relabel (familyTerms hG ΛX) (m ≫ l) V ≫
              𝒳.eval (relativelyCompact_positions hG) (familyTerms hG ΛX)
                (v ≫ partialMap hDₑ L 𝔓.qbar) =
            (familyTerms hG M).relabel (familyTerms hG ΛC') m' V ≫
              𝒞'.eval (relativelyCompact_positions hG) (familyTerms hG ΛC')
                (v ≫ partialMap hDₑ L 𝔓.p') ≫ partialMap hDₑ L q') ∧
        (domainOf L (partialVal hDₑ L
              ((familyTerms hG M).relabel (familyTerms hG ΛC) m V ≫
                𝒞.eval (relativelyCompact_positions hG) (familyTerms hG ΛC)
                  (v ≫ partialMap hDₑ L 𝔓.p)).left) =
            domainOf L (partialVal hDₑ L
              ((familyTerms hG M).relabel (familyTerms hG ΛX) (m ≫ l) V ≫
                𝒳.eval (relativelyCompact_positions hG) (familyTerms hG ΛX)
                  (v ≫ partialMap hDₑ L 𝔓.qbar)).left) ∧
          domainOf L (partialVal hDₑ L
              ((familyTerms hG M).relabel (familyTerms hG ΛX) (m ≫ l) V ≫
                𝒳.eval (relativelyCompact_positions hG) (familyTerms hG ΛX)
                  (v ≫ partialMap hDₑ L 𝔓.qbar)).left) =
            domainOf L (partialVal hDₑ L
              ((familyTerms hG M).relabel (familyTerms hG ΛC') m' V ≫
                𝒞'.eval (relativelyCompact_positions hG) (familyTerms hG ΛC')
                  (v ≫ partialMap hDₑ L 𝔓.p')).left)) :=
  invariance_uniform hG hq hq'

/-! ## The example with infinitely many symbols -/

/-- The sorts `N + {o}` and the symbols `c_n : n → o` of `Componentwise.signature`, with the names
of the symbols in the universe of `Eff`. -/
abbrev Componentwise.symbols : TreeSignature (Fin 0) (ULift.{v} ℕ) where
  Srt := Componentwise.signature.Srt
  dom n := Componentwise.signature.dom n.down
  cod n := Componentwise.signature.cod n.down
  litSort := Componentwise.signature.litSort

/-- The sorting data of the symbols `c_n` are computed from `n`. -/
theorem Componentwise.tracked_symbols : TrackedSignature K₁ Componentwise.symbols.{v} where
  dom := by
    have h : Tracked K₁ (fun n : ULift.{v} ℕ => (some n.down : Option ℕ)) :=
      (Realized.pair (Realized.const (numeral_mem K₁ 1)) (Tracked.id (X := ULift.{v} ℕ))).congr
        fun n => by simp; rfl
    exact Tracked.cons h tracked_nil
  cod := Tracked.const (Componentwise.name_sort_mem none)
  litSort := ⟨(K₁).k, (K₁).k_mem, fun i => i.elim0⟩

end EffectiveDomainTheory.Relative
