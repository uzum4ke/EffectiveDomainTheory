import EffectiveDomainTheory.Semidecidability.RelativeModest

/-!
# The function PER of Lemma 4.9

The proof of Lemma 4.9 presents the exponential `X_τ^{X_ρ}` by a function PER. Its support
consists of the names `a ∈ A` that are defined and `τ`-valid on `|ρ|` and respect `ρ`. Two such
names are related when they agree up to `τ` on every valid input (`functionPER`).

`kernelPER_exponential` identifies this PER with the kernel PER of the exponential assembly,
whose elements are the functions with an ambient tracker and whose realizers are their
trackers. So the function PER presents `X_τ^{X_ρ}`, and the exponential is modest
(`IsModestObject.exponential`).
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v

namespace EffectiveDomainTheory.Relative

open EffectiveTopos EffectiveTopos.Computability EffectiveTopos.Realizability
open CategoryTheory

variable {A : Type u} {p : RelativePCA A}

/-- Two names of the same element of `X_τ` are `τ`-related. -/
theorem perAssembly_rel_of_realizes (τ : PER A) {c c' : A} {y : perAssembly.{u, v} (p := p) τ}
    (hc : (perAssembly.{u, v} (p := p) τ).realizes c y)
    (hc' : (perAssembly.{u, v} (p := p) τ).realizes c' y) : τ.rel c c' := by
  obtain ⟨h, e⟩ := hc
  obtain ⟨h', e'⟩ := hc'
  exact Quotient.exact (e.trans e'.symm)

/-- A name `τ`-related to a name of `y` is a name of `y`. -/
theorem perAssembly_realizes_of_rel (τ : PER A) {c c' : A} {y : perAssembly.{u, v} (p := p) τ}
    (hc : (perAssembly.{u, v} (p := p) τ).realizes c y) (r : τ.rel c c') :
    (perAssembly.{u, v} (p := p) τ).realizes c' y := by
  obtain ⟨h, e⟩ := hc
  refine ⟨τ.right_mem r, Eq.trans ?_ e⟩
  exact Quotient.sound (τ.symm r)

/-- **Lemma 4.9**, the function PER: the kernel PER of the exponential `X_τ^{X_ρ}` is the
function PER of `ρ` and `τ`. -/
theorem kernelPER_exponential (ρ τ : PER A) (a a' : A) :
    (kernelPER (Assembly.exponential (perAssembly.{u, v} (p := p) ρ)
      (perAssembly.{u, v} (p := p) τ))).rel a a' ↔ (functionPER (p := p) ρ τ).rel a a' := by
  constructor
  · rintro ⟨f, ha, ha'⟩
    have key : ∀ {r : A}, Assembly.Tracks r f → ∀ x x', ρ.rel x x' →
        ∃ c c', c ∈ p.app r x ∧ c' ∈ p.app r x' ∧ τ.rel c c' := by
      intro r hr x x' hxx'
      have hx := (perAssembly_realizes_iff (p := p) ρ x x' (ρ.right_mem hxx')).mpr hxx'
      have hx' := (perAssembly_realizes_iff (p := p) ρ x' x' (ρ.right_mem hxx')).mpr
        (ρ.right_mem hxx')
      obtain ⟨c, hc, hcy⟩ := hr x _ hx
      obtain ⟨c', hc', hcy'⟩ := hr x' _ hx'
      exact ⟨c, c', hc, hc', perAssembly_rel_of_realizes τ hcy hcy'⟩
    refine ⟨key ha, key ha', fun x hx => ?_⟩
    have hxr : (perAssembly.{u, v} (p := p) ρ).realizes x (ULift.up (Quotient.mk _ ⟨x, hx⟩)) :=
      ⟨hx, rfl⟩
    obtain ⟨c, hc, hcy⟩ := ha x _ hxr
    obtain ⟨c', hc', hcy'⟩ := ha' x _ hxr
    exact ⟨c, c', hc, hc', perAssembly_rel_of_realizes τ hcy hcy'⟩
  · rintro ⟨h, h', e⟩
    let g : ρ.support → τ.support := fun x =>
      ⟨(h x x x.property).choose, τ.left_mem (h x x x.property).choose_spec.choose_spec.2.2⟩
    have hg : ∀ (x : ρ.support) {c : A}, c ∈ p.app a x.val → (g x).val = c := fun x _ hc =>
      Part.mem_unique (h x x x.property).choose_spec.choose_spec.1 hc
    let F : perAssembly.{u, v} (p := p) ρ → perAssembly.{u, v} (p := p) τ := fun x =>
      ULift.up (Quotient.map g (fun x y hxy => by
        obtain ⟨c, c', hc, hc', r⟩ := h x y hxy
        change τ.rel (g x).val (g y).val
        rw [hg x hc, hg y hc']
        exact r) x.down)
    have hF : ∀ (b : A) (hb : b ∈ ρ.support) (c : A), c ∈ p.app a b →
        (perAssembly.{u, v} (p := p) τ).realizes c (F (ULift.up (Quotient.mk _ ⟨b, hb⟩))) := by
      intro b hb c hc
      have hgc : (g ⟨b, hb⟩).val = c := hg ⟨b, hb⟩ hc
      refine ⟨hgc ▸ (g ⟨b, hb⟩).property, ?_⟩
      change Quotient.mk _ _ = Quotient.mk _ (g ⟨b, hb⟩)
      exact congrArg _ (Subtype.ext hgc.symm)
    have tr : Assembly.Tracks a F := by
      rintro b ⟨x⟩ ⟨hb, hx⟩
      dsimp only at hx
      subst hx
      obtain ⟨c, -, hc, -, -⟩ := h b b hb
      exact ⟨c, hc, hF b hb c hc⟩
    have tr' : Assembly.Tracks a' F := by
      rintro b ⟨x⟩ ⟨hb, hx⟩
      dsimp only at hx
      subst hx
      obtain ⟨c, c', hc, hc', r⟩ := e b hb
      exact ⟨c', hc', perAssembly_realizes_of_rel τ (hF b hb c hc) r⟩
    exact ⟨⟨F, a, tr⟩, tr, tr'⟩

end EffectiveDomainTheory.Relative
