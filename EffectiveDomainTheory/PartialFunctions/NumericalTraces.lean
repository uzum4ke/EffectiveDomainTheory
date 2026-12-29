import EffectiveDomainTheory.PartialFunctions.RelativeEnumeration

/-!
# Semidecidable predicates as traces of c.e. sets (§28)

The introduction of §28 translates semidecidability into a condition on names. Let `P` be a
partitioned assembly over a numerical algebra, for example over `K₁`. The hit supports of the
tracked families of streams on `P` are the inverse images, along the names of `P`, of the domains
`W_e = {a | e · a is defined}` of the programs (`Relative.IsNumerical.exists_hit_iff`). So for a
partial equivalence relation `ρ` the `Σ`-predicates on `X_ρ` are the `ρ`-invariant traces of c.e.
sets on the valid names `|ρ|` (`Relative.IsNumerical.traceEquiv`).
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe v

namespace EffectiveDomainTheory.Relative

open CategoryTheory CategoryTheory.Limits
open EffectiveTopos EffectiveTopos.Computability EffectiveTopos.Realizability
open EffectiveTopos.RealizabilityObject Programs

variable {p : RelativePCA ℕ}

/-- `S` is the inverse image along the names of `P` of the domain of a permitted program. -/
def IsProgramTrace {P : Assembly.{0, v} p} (S : Set P) : Prop :=
  ∃ e ∈ p.permitted, ∀ (a : ℕ) (x : P), P.realizes a x → (x ∈ S ↔ (p.app e a).Dom)

namespace IsNumerical

variable (p) in
/-- `a ↦ c · e · a`. -/
def acceptCode (c e : ℕ) : ℕ :=
  p.abstract (0 : Fin 1) (fun _ => p.k) (.app (.app (.atom c) (.atom e)) (.var 0))

theorem acceptCode_mem {c e : ℕ} (hc : c ∈ p.permitted) (he : e ∈ p.permitted) :
    acceptCode p c e ∈ p.permitted :=
  RelativePCA.abstract_mem _ (fun _ => p.k_mem) ⟨⟨hc, he⟩, trivial⟩

theorem app_acceptCode (c e a : ℕ) : p.app (acceptCode p c e) a = app₂ p c e a := by
  simp [acceptCode, p.app_abstract, PartialCombinatoryAlgebra.evaluate, app₂]

/-- **§28**: the hit support of a tracked family of streams is the trace of a c.e. set. The
program searches the stream. -/
theorem isProgramTrace_hit (h : IsNumerical p) {P : Assembly.{0, v} p}
    (θ : P ⟶ streams.{0, v} p) : IsProgramTrace (Hit θ) := by
  obtain ⟨e, heB, he⟩ := h.halt
  obtain ⟨t, htB, ht⟩ := stream_family_name θ
  refine ⟨p.compose e t, by permitted, fun a x ha => ?_⟩
  obtain ⟨c, hc, hs⟩ := ht a x ha
  rw [p.app_compose, Part.eq_some_iff.mpr hc, Part.bind_some]
  exact (he c _ hs).symm

/-- **§28, conversely**: bounded simulation of a program gives a tracked family of streams whose
hit support is the trace of its domain. -/
theorem exists_hit_of_isProgramTrace (h : IsNumerical p) {P : Assembly.{0, v} p}
    [Assembly.IsPartitioned P] {S : Set P} (hS : IsProgramTrace S) :
    ∃ θ : P ⟶ streams.{0, v} p, Hit θ = S := by
  obtain ⟨e, heB, he⟩ := hS
  obtain ⟨c, hcB, hc⟩ := h.accept
  choose d s hd hs hit using hc
  refine ⟨{
    toFun := fun x => mkStream (s e (P.inhabited x).choose) ⟨_, hs _ _⟩
    tracked := ⟨acceptCode p c e, acceptCode_mem hcB heB, fun a x ha => ?_⟩ }, Set.ext fun x =>
      (hit _ _).trans (he _ x (P.inhabited x).choose_spec).symm⟩
  have hx := Assembly.IsPartitioned.unique_realizer x _ _ (P.inhabited x).choose_spec ha
  refine ⟨d e a, ?_, (streams_realizes_iff _ _).mpr ?_⟩
  · rw [app_acceptCode]
    exact hd _ _
  · change StreamName p (d e a) (s e (P.inhabited x).choose)
    rw [hx]
    exact hs _ _

/-- **§28**: on a partitioned assembly `P` the hit supports are exactly the inverse images
`ε_P⁻¹(W)` of the c.e. sets `W`. -/
theorem exists_hit_iff (h : IsNumerical p) {P : Assembly.{0, v} p} [Assembly.IsPartitioned P]
    (S : Set P) : (∃ θ : P ⟶ streams.{0, v} p, Hit θ = S) ↔ IsProgramTrace S :=
  ⟨fun ⟨θ, hθ⟩ => hθ ▸ h.isProgramTrace_hit θ, h.exists_hit_of_isProgramTrace⟩

/-- **§28**: Theorem 4.14 identifies the `Σ`-predicates on `X_ρ` with the `ρ`-invariant traces of
c.e. sets on the valid names `|ρ|`. -/
def traceEquiv (h : IsNumerical p) (ρ : PER ℕ) :
    (Assembly.quotientObject (perAssembly.{0, v} (p := p) ρ) ⟶ sigmaObject.{0, v} p) ≃
      {S : Set (perCover.{0, v} (p := p) ρ) //
        (∀ a b : perCover.{0, v} (p := p) ρ, ρ.rel a.down.val b.down.val → a ∈ S → b ∈ S) ∧
          IsProgramTrace S} :=
  (finiteHitClassification ρ).trans (Equiv.ofBijective
    (Quotient.lift (fun θ => ⟨Hit θ.val, θ.property, h.isProgramTrace_hit θ.val⟩)
      fun _ _ e => Subtype.ext e)
    ⟨by
      rintro ⟨θ⟩ ⟨η⟩ e
      exact Quotient.sound (congrArg Subtype.val e), by
      rintro ⟨S, hS, hW⟩
      obtain ⟨θ, rfl⟩ := h.exists_hit_of_isProgramTrace hW
      exact ⟨Quotient.mk _ ⟨θ, hS⟩, rfl⟩⟩)

/-- The trace of a predicate is the hit support of every stream that presents it. -/
theorem traceEquiv_spec (h : IsNumerical p) {ρ : PER ℕ}
    (f : Assembly.quotientObject (perAssembly.{0, v} (p := p) ρ) ⟶ sigmaObject.{0, v} p)
    (θ : perCover.{0, v} (p := p) ρ ⟶ streams.{0, v} p) (hθ : SupportInvariant ρ θ)
    (hf : Assembly.quotientMap θ ≫ presentStream p = Assembly.quotientMap (perQuotient ρ) ≫ f) :
    (h.traceEquiv ρ f).val = Hit θ := by
  have k := finiteHitClassification_spec f θ hθ hf
  rw [traceEquiv, Equiv.trans_apply, k]
  rfl

end IsNumerical

end EffectiveDomainTheory.Relative
