import EffectiveDomainTheory.Foundations.TruthValues
import EffectiveDomainTheory.OrderTheory.UpperPredicates

/-!
# Internal frames over the classifier (§7)

The underlying order is Ω-enriched. The three operations have internal
carriers and uniform universal properties. The distributivity field is
the least-upper-bound property of the join of the indexed meets.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open IndexedLogic InternalLogic

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω Γ : C}

structure InternalFrame (ρ : SubobjectRepresentableBy Ω) where
  obj : OmegaCat ρ
  separated : obj.IsSeparated
  top : 𝟙_ C ⟶ obj.carrier
  meet : obj.carrier ⊗ obj.carrier ⟶ obj.carrier
  join : Power (Ω := Ω) obj.carrier ⟶ obj.carrier
  top_spec {Γ : C} (p : Γ ⟶ obj.carrier) : obj.relates p (toUnit Γ ≫ top)
  meet_spec {Γ : C} (p a b : Γ ⟶ obj.carrier) :
    obj.relates p (lift a b ≫ meet) ↔ obj.relates p a ∧ obj.relates p b
  join_spec {Γ : C} (S : Γ ⟶ Power (Ω := Ω) obj.carrier) (p : Γ ⟶ obj.carrier) :
    obj.relates (S ≫ join) p ↔ ∀ ⦃T : C⦄ (e : T ⟶ Γ) (x : T ⟶ obj.carrier),
      Family.Holds (Family.universal ρ obj.carrier) x (e ≫ S) → obj.relates x (e ≫ p)
  distribute {Γ : C} (a b : Γ ⟶ obj.carrier) (S : Γ ⟶ Power (Ω := Ω) obj.carrier) :
    obj.relates (lift a (S ≫ join) ≫ meet) b ↔ ∀ ⦃T : C⦄ (e : T ⟶ Γ) (x : T ⟶ obj.carrier),
      Family.Holds (Family.universal ρ obj.carrier) x (e ≫ S) →
        obj.relates (lift (e ≫ a) x ≫ meet) (e ≫ b)

namespace InternalFrame

variable {ρ : SubobjectRepresentableBy Ω}

abbrev joinFamily (L : InternalFrame ρ) (S : Subobject (L.obj.carrier ⊗ Γ)) :
    Γ ⟶ L.obj.carrier := classify ρ S ≫ L.join

theorem joinFamily_spec (L : InternalFrame ρ) (S : Subobject (L.obj.carrier ⊗ Γ))
    (p : Γ ⟶ L.obj.carrier) :
    L.obj.relates (L.joinFamily S) p ↔ ∀ ⦃T : C⦄ (e : T ⟶ Γ) (x : T ⟶ L.obj.carrier),
      Family.Holds S x e → L.obj.relates x (e ≫ p) := by
  rw [joinFamily, L.join_spec]
  have test {T : C} (e : T ⟶ Γ) (x : T ⟶ L.obj.carrier) :
      Family.Holds (Family.universal ρ L.obj.carrier) x (e ≫ classify ρ S) ↔
        Family.Holds S x e := by
    rw [← Family.holds_changeParam, Family.universal_classify]
  simp only [test]

abbrev truth (ρ : SubobjectRepresentableBy Ω) : InternalFrame ρ where
  obj := Truth.obj ρ
  separated := Truth.separated ρ
  top := Truth.top ρ
  meet := Truth.tensor ρ
  join := Truth.join ρ
  top_spec := by
    intro T p
    apply (Truth.relates_iff ..).mpr
    intro U e _
    rw [← Category.assoc, Truth.top, Truth.holds_name]
    exact holds_top _
  meet_spec := by
    intro T p a b
    simp only [Truth.relates_iff]
    constructor
    · intro h
      have hh {U : C} (e : U ⟶ T) (hp : Truth.Holds ρ (e ≫ p)) :=
        (Truth.holds_tensor ..).mp (by
          simpa only [← Category.assoc e, comp_lift] using h e hp)
      exact ⟨fun _ e hp => (hh e hp).1, fun _ e hp => (hh e hp).2⟩
    · rintro ⟨h, k⟩ U e hp
      rw [← Category.assoc e, comp_lift, Truth.holds_tensor]
      exact ⟨h e hp, k e hp⟩
  join_spec := by
    intro T S p
    exact Truth.indexedJoin_le ρ (Family.universal ρ Ω) S p
  distribute := by
    intro T a b S
    rw [Truth.relates_iff]
    constructor
    · intro h U e x hx
      apply (Truth.relates_iff ..).mpr
      intro V d hd
      rw [← Category.assoc d e b]
      apply h (d ≫ e)
      rw [← Category.assoc (d ≫ e), comp_lift, Truth.holds_tensor]
      have hh := (Truth.holds_tensor ..).mp (by
        simpa only [← Category.assoc d, comp_lift] using hd)
      refine ⟨by simpa only [Category.assoc] using hh.1, ?_⟩
      rw [← Category.assoc ((d ≫ e)), Truth.join, Truth.holds_indexedJoin]
      exact Locally.here ⟨d ≫ x, by
        simpa only [Category.id_comp, Category.assoc] using And.intro (Family.reindex d hx) hh.2⟩
    · intro h U e he
      rw [← Category.assoc e, comp_lift, Truth.holds_tensor] at he
      obtain ⟨ha, hS⟩ := he
      rw [← Category.assoc e, Truth.join, Truth.holds_indexedJoin] at hS
      obtain ⟨V, d, hd, x, hx, htrue⟩ := hS
      apply holds_of_cover d
      have hh := (Truth.relates_iff ..).mp (h (d ≫ e) x (by
        simpa only [Category.assoc] using hx)) (𝟙 V)
      simp only [Category.id_comp] at hh
      rw [← Category.assoc d e b]
      apply hh
      exact (Truth.holds_tensor ..).mpr ⟨by
        simpa only [Category.assoc] using holds_precomp ha d, htrue⟩

abbrev up (P : OmegaCat ρ) : InternalFrame ρ where
  obj := Upper.obj P
  separated := Upper.separated P
  top := Upper.top P
  meet := Upper.meet P
  join := Upper.join P
  top_spec := by
    intro T p
    apply (Upper.relates_iff ..).mpr
    intro U e a _
    rw [← Category.assoc e]
    exact Upper.mem_top P a _
  meet_spec := by
    intro T p a b
    simp only [Upper.relates_iff]
    constructor
    · intro h
      have hh {U : C} (e : U ⟶ T) (x : U ⟶ P.carrier) (hp : Upper.Mem P x (e ≫ p)) :=
        (Upper.mem_meet ..).mp (by simpa only [← Category.assoc e, comp_lift] using h e x hp)
      exact ⟨fun _ e x hp => (hh e x hp).1, fun _ e x hp => (hh e x hp).2⟩
    · rintro ⟨h, k⟩ U e x hp
      rw [← Category.assoc e, comp_lift, Upper.mem_meet]
      exact ⟨h e x hp, k e x hp⟩
  join_spec := by
    intro T S p
    exact Upper.union_le_iff P (Family.universal ρ (Upper.obj P).carrier) S p
  distribute := by
    intro T a b S
    rw [Upper.relates_iff]
    constructor
    · intro h U e x hx
      apply (Upper.relates_iff ..).mpr
      intro V d p hp
      rw [← Category.assoc d e b]
      apply h (d ≫ e) p
      rw [← Category.assoc (d ≫ e), comp_lift, Upper.mem_meet]
      have hh := (Upper.mem_meet ..).mp (by
        simpa only [← Category.assoc d, comp_lift] using hp)
      refine ⟨by simpa only [Category.assoc] using hh.1, ?_⟩
      rw [← Category.assoc (d ≫ e), Upper.join, Upper.mem_union]
      exact Locally.here ⟨d ≫ x, by
        simpa only [Category.id_comp, Category.assoc] using And.intro (Family.reindex d hx) hh.2⟩
    · intro h U e p hp
      rw [← Category.assoc e, comp_lift, Upper.mem_meet] at hp
      obtain ⟨ha, hS⟩ := hp
      rw [← Category.assoc e, Upper.join, Upper.mem_union] at hS
      obtain ⟨V, d, hd, x, hx, hpx⟩ := hS
      apply Family.reflect d
      have hh := (Upper.relates_iff ..).mp (h (d ≫ e) x (by
        simpa only [Category.assoc] using hx)) (𝟙 V) (d ≫ p)
      simp only [Category.id_comp] at hh
      rw [← Category.assoc d e b]
      apply hh
      exact (Upper.mem_meet ..).mpr ⟨by
        simpa only [Category.assoc] using Family.reindex d ha, hpx⟩

end InternalFrame

end EffectiveDomainTheory
