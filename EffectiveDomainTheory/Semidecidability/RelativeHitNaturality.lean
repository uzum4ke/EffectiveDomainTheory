import EffectiveDomainTheory.Semidecidability.RelativeModest

/-!
# Theorem 4.14 is natural

Theorem 4.14 says that maps `X_ρ → Σ` correspond **naturally** to tracked streams on `P_ρ` with
`ρ`-invariant hit support, modulo equality of supports. Its proof ends: "Precomposition with a
tracker substitutes its output name into the stream."

An extensional tracker `b : ρ → τ` acts on names by `perCoverMap`, `a ↦ b·a`, a map `P_ρ → P_τ`
over `perMap b : X_ρ → X_τ` (`perCoverMap_perQuotient`). Precomposition with it carries
invariant streams on `P_τ` to invariant streams on `P_ρ` and respects equality of supports
(`precomposeStreams`).

* `presents_perMap`: if `θ` presents `f : X_τ → Σ`, then `b·(−) ≫ θ` presents `f ∘ perMap b`.
* `finiteHitClassification_natural`: the classification of `f ∘ perMap b` is the precomposition
  of the classification of `f`.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v

namespace EffectiveDomainTheory.Relative

open EffectiveTopos EffectiveTopos.Computability EffectiveTopos.Realizability
open CategoryTheory

variable {A : Type u} {p : RelativePCA A} {ρ τ : PER A} {b : A}

/-- An extensional tracker acts on names: `a ↦ b·a`, as a map `P_ρ → P_τ`. -/
def perCoverMap (h : PER.Tracker p ρ τ b) : perCover.{u, v} (p := p) ρ ⟶ perCover τ where
  toFun a := ULift.up (PER.trackerValue h a.down)
  tracked := ⟨b, h.1, by
    rintro _ a rfl
    exact ⟨_, PER.trackerValue_mem h a.down, rfl⟩⟩

/-- The action on names lies over `perMap b`. -/
theorem perCoverMap_perQuotient (h : PER.Tracker p ρ τ b) :
    perCoverMap.{u, v} h ≫ perQuotient τ = perQuotient ρ ≫ perMap ρ τ b h :=
  Assembly.Hom.ext fun _ => rfl

/-- Precomposition with the action on names preserves invariance of the hit support. -/
theorem SupportInvariant.comp (h : PER.Tracker p ρ τ b)
    {θ : perCover.{u, v} (p := p) τ ⟶ streams.{u, v} p} (hθ : SupportInvariant τ θ) :
    SupportInvariant ρ (perCoverMap h ≫ θ) := fun a a' r ha =>
  hθ (perCoverMap h a) (perCoverMap h a') (PER.trackerValue_rel h r) ha

/-- Precomposition with the action on names, on streams modulo equality of supports. -/
def precomposeStreams (h : PER.Tracker p ρ τ b) :
    Quotient (invariantStreamSetoid.{u, v} (p := p) τ) →
      Quotient (invariantStreamSetoid.{u, v} (p := p) ρ) :=
  Quotient.map (fun θ => ⟨perCoverMap h ≫ θ.val, θ.property.comp h⟩) fun θ η e => by
    change Hit (perCoverMap h ≫ θ.val) = Hit (perCoverMap h ≫ η.val)
    ext a
    change a ∈ (perCoverMap h) ⁻¹' Hit θ.val ↔ a ∈ (perCoverMap h) ⁻¹' Hit η.val
    rw [show Hit θ.val = Hit η.val from e]

/-- If `θ` presents `f : X_τ → Σ`, then `b·(−) ≫ θ` presents `f ∘ perMap b`: precomposition with
a tracker substitutes its output name into the stream. -/
theorem presents_perMap (h : PER.Tracker p ρ τ b)
    {f : Assembly.quotientObject (perAssembly.{u, v} (p := p) τ) ⟶ sigmaObject.{u, v} p}
    {θ : perCover.{u, v} (p := p) τ ⟶ streams.{u, v} p}
    (hθ : Assembly.quotientMap θ ≫ presentStream p = Assembly.quotientMap (perQuotient τ) ≫ f) :
    Assembly.quotientMap (perCoverMap h ≫ θ) ≫ presentStream p =
      Assembly.quotientMap (perQuotient ρ) ≫ Assembly.quotientMap (perMap ρ τ b h) ≫ f := by
  have mc : ∀ {X Y Z : Assembly.{u, max u v} p} (g : X ⟶ Y) (k : Y ⟶ Z),
      Assembly.quotientMap (g ≫ k) = Assembly.quotientMap g ≫ Assembly.quotientMap k :=
    fun g k => Assembly.embedding.map_comp g k
  rw [mc, Category.assoc, hθ, ← Category.assoc, ← mc, perCoverMap_perQuotient, mc,
    Category.assoc]

/-- **Theorem 4.14**, naturality: the finite-hit classification commutes with precomposition by
a tracked map `perMap b : X_ρ → X_τ`, acting on streams by substituting the output name. -/
theorem finiteHitClassification_natural (h : PER.Tracker p ρ τ b)
    (f : Assembly.quotientObject (perAssembly.{u, v} (p := p) τ) ⟶ sigmaObject.{u, v} p) :
    finiteHitClassification ρ (Assembly.quotientMap (perMap ρ τ b h) ≫ f) =
      precomposeStreams h (finiteHitClassification τ f) := by
  exact (finiteHitClassification_spec _ _ ((exists_stream_of_map f).choose_spec.1.comp h)
    (presents_perMap h (exists_stream_of_map f).choose_spec.2)).trans rfl

end EffectiveDomainTheory.Relative
