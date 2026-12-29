import EffectiveDomainTheory.Programs.CoveredSpanAssemblies
import EffectiveDomainTheory.Programs.CoveredReturns
import EffectiveDomainTheory.Semidecidability.RelativeFiniteHits

/-!
# Witness covers on assembly names (Corollary 27.3, Proposition 38.6)

Let `q : C ↠ X` and `r : D ↠ Y` be name presentations in `RT(B, A)` whose name objects are
arbitrary assemblies, not necessarily partitioned.

* **Finite-hit witness covers (Corollary 27.3).** An implemented partial operation is displayed by
  a domain stream `θ` on `C` and an output value `v : H_θ → D` on its hit assembly. When the
  stream classifies the pulled-back domain `q⁻¹(dom F)` and `v` interprets the values of `F`, the
  span `C ← H_θ → D` represents `F` (`represents_hits`, `hitSpan`, `denote_hitSpan`): the hit
  assembly covers exactly the pulled-back semantic domain and the lifted value gives the
  denotation. Two such displays of the same operation lie in the same class, so equality
  concerns only domains and interpreted values (`hitSpan_agree`).
* **Finite-return witnesses (Proposition 38.6).** The witness span of a transition, refined by
  the canonical partitioned cover of its image in `C × D`, is a tracked representative of the
  iteration (`exists_tracked_iterate`) and, for the tagged transition, of the feedback
  (`exists_tracked_trace`).

The stream lift of a semantic domain through a modest stream object is Lemma 4.6 (`ModestLift`).
On arbitrary target covers, the representatives come from covered spans, without that selection
(`CovPres.exists_trackedPartial`).
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open EffectiveTopos EffectiveTopos.Computability EffectiveTopos.RealizabilityObject
open EffectiveTopos.Partiality (IsDominance)
open IndexedLogic

namespace CovPres

variable {A : Type u} {p : RelativePCA A}
variable {X Y U : RealizabilityObject.{u, max u v} p} {C D E : Assembly.{u, max u v} p}
variable (q : Assembly.quotientObject C ⟶ X) [IsRegularEpi q]
variable (r : Assembly.quotientObject D ⟶ Y) [IsRegularEpi r]
variable {Ω : RealizabilityObject.{u, max u v} p} {ρ : SubobjectRepresentableBy Ω}
  {σ : Subobject Ω} (L : ∀ A : RealizabilityObject.{u, max u v} p, PartialMapClassifier ρ σ A)

/-! ## Finite-hit witness covers -/

section Hits

variable {q r L} {F : X ⟶ (L Y).obj} {θ : C ⟶ Relative.streams.{u, v} p}
  {v : Relative.hitAssembly θ ⟶ D}

/-- **Corollary 27.3.** The finite-hit witness span `C ← H_θ → D` of an implemented partial
operation on arbitrary assembly names represents it. Its domain stream `θ` classifies the
pulled-back domain `q⁻¹(dom F)`, and its output value `v` interprets the values of `F`. -/
theorem represents_hits (hθ : Relative.streamClassifier θ = pull q (domainOf L F))
    (hv : Assembly.quotientMap (Relative.hitProj θ) ≫ q ≫ F =
      Assembly.quotientMap v ≫ r ≫ (L Y).defined) :
    PartialSpan.Represents (L := L) (P := assemblyPres C q) (Q := assemblyPres D r)
      (Assembly.quotientMap (Relative.hitProj θ)) (Assembly.quotientMap v) F where
  value := hv
  cover T c y hc := by
    have hc' : (pull q (domainOf L F)).Factors c := by
      rw [holds_pull, factors_domainOf]
      exact ⟨y, hc⟩
    rw [← hθ, ← Relative.hitProj_image] at hc'
    exact (PartialSpan.factors_image _ _).mp hc'

/-- The finite-hit witness span as a partial covered span. -/
def hitSpan (hθ : Relative.streamClassifier θ = pull q (domainOf L F))
    (hv : Assembly.quotientMap (Relative.hitProj θ) ≫ q ≫ F =
      Assembly.quotientMap v ≫ r ≫ (L Y).defined) :
    PartialSpan ρ σ (assemblyPres C q) (assemblyPres D r) :=
  PartialSpan.ofRepresents _ _ (represents_hits hθ hv)

/-- The finite-hit witness span denotes the operation, with its exact domain. -/
theorem denote_hitSpan (hθ : Relative.streamClassifier θ = pull q (domainOf L F))
    (hv : Assembly.quotientMap (Relative.hitProj θ) ≫ q ≫ F =
      Assembly.quotientMap v ≫ r ≫ (L Y).defined) :
    (hitSpan hθ hv).denote L = F :=
  PartialSpan.denote_ofRepresents L _ _ _

/-- Changing the displayed stream or the output names keeps the class: two finite-hit witness
spans of the same operation agree. -/
theorem hitSpan_agree {θ' : C ⟶ Relative.streams.{u, v} p} {v' : Relative.hitAssembly θ' ⟶ D}
    (hθ : Relative.streamClassifier θ = pull q (domainOf L F))
    (hv : Assembly.quotientMap (Relative.hitProj θ) ≫ q ≫ F =
      Assembly.quotientMap v ≫ r ≫ (L Y).defined)
    (hθ' : Relative.streamClassifier θ' = pull q (domainOf L F))
    (hv' : Assembly.quotientMap (Relative.hitProj θ') ≫ q ≫ F =
      Assembly.quotientMap v' ≫ r ≫ (L Y).defined) :
    (hitSpan hθ hv).Agree (hitSpan hθ' hv') :=
  (PartialSpan.agree_iff L _ _).mpr ((denote_hitSpan hθ hv).trans (denote_hitSpan hθ' hv').symm)

end Hits

/-! ## Tracked finite-return witnesses -/

section Returns

variable [HasFiniteCoproducts (RealizabilityObject.{u, max u v} p)]
variable {𝒩 : NumeralObject (RealizabilityObject.{u, max u v} p)} (hD : IsDominance ρ σ)
  (hb : σ.Factors (Truth.bot ρ)) (hN : Overt ρ σ 𝒩.N)

/-- **Proposition 38.6**, assembly names: the witness span of any representative of a transition
`f : X ⇀ Y + X`, refined by the canonical partitioned cover of its image in `C × D`, is a tracked
representative of `f‡`. -/
theorem exists_tracked_iterate {R : RealizabilityObject.{u, max u v} p}
    {f : X ⟶ (L (Y ⨿ X)).obj} {a₀ : R ⟶ Assembly.quotientObject C}
    {h₀ : R ⟶ Assembly.quotientObject D ⨿ Assembly.quotientObject C}
    (hf : PartialSpan.Represents (L := L) (P := assemblyPres C q)
      (Q := sumPres ρ (assemblyPres D r) (assemblyPres C q)) a₀ h₀ f) :
    ∃ (W : Assembly.{u, max u v} p) (_ : Assembly.IsPartitioned W) (a : W ⟶ C) (b : W ⟶ D),
      PartialSpan.Represents (L := L) (P := assemblyPres C q) (Q := assemblyPres D r)
        (Assembly.quotientMap a) (Assembly.quotientMap b) (FiniteReturns.iterate hD hb hN f) :=
  exists_tracked_represents q r L (represents_iterate hD hb hN hf)

/-- **Proposition 38.6**, assembly names: the feedback span of any representative of
`f : X + U ⇀ Y + U`, refined by a canonical partitioned cover, is a tracked representative of
`Tr^U(f)`. -/
theorem exists_tracked_trace (u : Assembly.quotientObject E ⟶ U) [IsRegularEpi u]
    {R : RealizabilityObject.{u, max u v} p} {f : X ⨿ U ⟶ (L (Y ⨿ U)).obj}
    {a₀ : R ⟶ Assembly.quotientObject C ⨿ Assembly.quotientObject E}
    {h₀ : R ⟶ Assembly.quotientObject D ⨿ Assembly.quotientObject E}
    (hf : PartialSpan.Represents (L := L) (P := sumPres ρ (assemblyPres C q) (assemblyPres E u))
      (Q := sumPres ρ (assemblyPres D r) (assemblyPres E u)) a₀ h₀ f) :
    ∃ (W : Assembly.{u, max u v} p) (_ : Assembly.IsPartitioned W) (a : W ⟶ C) (b : W ⟶ D),
      PartialSpan.Represents (L := L) (P := assemblyPres C q) (Q := assemblyPres D r)
        (Assembly.quotientMap a) (Assembly.quotientMap b) (FiniteReturns.traceMap hD hb hN f) := by
  have k := represents_trace (𝒩 := 𝒩) (PX := assemblyPres C q) (PU := assemblyPres E u)
    (PY := assemblyPres D r) hD hb hN hf
  exact exists_tracked_represents q r L k

end Returns

end CovPres

end EffectiveDomainTheory
