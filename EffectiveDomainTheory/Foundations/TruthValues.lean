import EffectiveDomainTheory.OrderTheory.Presheaves

/-!
# The internal Ω-frame

Tensor, unit, residual and internal join are classifier arrows. In
particular, truth and the order on truth values are tested in arbitrary
contexts, even in a topos with only two global truth values.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory.Truth

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open IndexedLogic InternalLogic

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω Γ Δ : C} (ρ : SubobjectRepresentableBy Ω)

abbrev value : Subobject Ω := ρ.homEquiv (𝟙 Ω)
abbrev name (F : Subobject Γ) : Γ ⟶ Ω := ρ.homEquiv.symm F
abbrev Holds (p : Γ ⟶ Ω) := (value ρ).Factors p

theorem pull_value (f : Γ ⟶ Ω) : pull f (value ρ) = ρ.homEquiv f := by
  have h := (classified_comp ρ f (𝟙 Ω)).symm
  simpa only [Category.comp_id] using h

@[simp] theorem holds_name (F : Subobject Γ) (e : Δ ⟶ Γ) :
    Holds ρ (e ≫ name ρ F) ↔ F.Factors e := by
  have h : ρ.homEquiv (name ρ F) = F := ρ.homEquiv.apply_symm_apply F
  change (value ρ).Factors (e ≫ name ρ F) ↔ _
  rw [← holds_pull (name ρ F), pull_value, h]

private abbrev implicationMatrix : Subobject (Ω ⊗ Ω) :=
  implies ρ (pull (fst Ω Ω) (value ρ)) (pull (snd Ω Ω) (value ρ))

private theorem implicationMatrix_holds (a b : Γ ⟶ Ω) :
    (implicationMatrix ρ).Factors (lift a b) ↔
      ∀ ⦃T : C⦄ (e : T ⟶ Γ), Holds ρ (e ≫ a) → Holds ρ (e ≫ b) := by
  simp only [implicationMatrix, holds_implies, holds_pull, Category.assoc, lift_fst, lift_snd,
    lift_fst_assoc, lift_snd_assoc]

abbrev obj : OmegaCat ρ :=
  OmegaCat.ofMatrix (implicationMatrix ρ)
    (by intro T a; exact (implicationMatrix_holds ..).mpr fun _ _ h => h)
    (by
      intro T a b c h k
      exact (implicationMatrix_holds ..).mpr fun _ e ha =>
        (implicationMatrix_holds ..).mp k e ((implicationMatrix_holds ..).mp h e ha))

theorem relates_iff (a b : Γ ⟶ Ω) :
    (obj ρ).relates a b ↔ ∀ ⦃T : C⦄ (e : T ⟶ Γ), Holds ρ (e ≫ a) → Holds ρ (e ≫ b) := by
  have hh : (obj ρ).matrix = implicationMatrix ρ := ρ.homEquiv.apply_symm_apply _
  unfold OmegaCat.relates
  rw [hh]
  exact implicationMatrix_holds ρ a b

theorem relates_iff_le (a b : Γ ⟶ Ω) :
    (obj ρ).relates a b ↔ pull a (value ρ) ≤ pull b (value ρ) := by
  rw [relates_iff, le_iff_holds]
  simp only [holds_pull]

theorem separated : (obj ρ).IsSeparated := by
  intro T a b h k
  have hh := le_antisymm ((relates_iff_le ..).mp h) ((relates_iff_le ..).mp k)
  rw [pull_value, pull_value] at hh
  exact ρ.homEquiv.injective hh

def top : 𝟙_ C ⟶ Ω := name ρ ⊤

def tensor : Ω ⊗ Ω ⟶ Ω :=
  name ρ (pull (fst Ω Ω) (value ρ) ⊓ pull (snd Ω Ω) (value ρ))

def residual : Ω ⊗ Ω ⟶ Ω := name ρ (implicationMatrix ρ)

theorem holds_tensor (a b : Γ ⟶ Ω) : Holds ρ (lift a b ≫ tensor ρ) ↔ Holds ρ a ∧ Holds ρ b := by
  rw [tensor, holds_name]
  simp only [holds_inf, holds_pull, lift_fst, lift_snd]

theorem holds_residual (a b : Γ ⟶ Ω) :
    Holds ρ (lift a b ≫ residual ρ) ↔ (obj ρ).relates a b := by
  rw [residual, holds_name, implicationMatrix_holds, relates_iff]

def indexedJoin (F : Subobject (Ω ⊗ Γ)) : Γ ⟶ Ω :=
  name ρ (existsOn Ω (F ⊓ pull (fst Ω Γ) (value ρ)))

def join : Power (Ω := Ω) Ω ⟶ Ω := indexedJoin ρ (Family.universal ρ Ω)

theorem holds_indexedJoin (F : Subobject (Ω ⊗ Γ)) (g : Δ ⟶ Γ) :
    Holds ρ (g ≫ indexedJoin ρ F) ↔ Locally Δ (fun T e =>
      ∃ a : T ⟶ Ω, Family.Holds F a (e ≫ g) ∧ Holds ρ a) := by
  rw [indexedJoin, holds_name, holds_existsOn]
  simp only [holds_inf, holds_pull, lift_fst]

/-- The join is the internal least upper bound of the indexed truth values. -/
theorem indexedJoin_le (F : Subobject (Ω ⊗ Γ)) (g : Δ ⟶ Γ) (a : Δ ⟶ Ω) :
    (obj ρ).relates (g ≫ indexedJoin ρ F) a ↔ ∀ ⦃T : C⦄ (e : T ⟶ Δ) (b : T ⟶ Ω),
      Family.Holds F b (e ≫ g) → (obj ρ).relates b (e ≫ a) := by
  rw [relates_iff]
  constructor
  · intro h T e b hb
    apply (relates_iff ..).mpr
    intro U d hd
    rw [← Category.assoc d e a]
    apply h (d ≫ e)
    rw [← Category.assoc, holds_indexedJoin]
    exact Locally.here ⟨d ≫ b, by
      simpa only [Category.id_comp, Category.assoc] using And.intro (Family.reindex d hb) hd⟩
  · intro h T e he
    rw [← Category.assoc, holds_indexedJoin] at he
    obtain ⟨U, d, hd, b, hb, ht⟩ := he
    have h' := (relates_iff ..).mp (h (d ≫ e) b (by simpa only [Category.assoc] using hb)) (𝟙 U)
    simp only [Category.id_comp] at h'
    exact holds_of_cover d (by simpa only [Category.assoc] using h' ht)

end EffectiveDomainTheory.Truth
