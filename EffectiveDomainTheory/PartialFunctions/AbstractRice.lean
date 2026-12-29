import EffectiveDomainTheory.Realizers.EffectiveBasisHomObjects

/-!
# The abstract Rice theorem (Theorem 32.2)

*Theorem 32.2.* Let `D` be an effective dcpo with an effective least element `⊥ : 1 → D`, and
let `K` be an effective dcpo whose underlying order is discrete. Precomposition with
`! : D → 1` is an isomorphism of hom-objects `C(1, K) ≅ C(D, K)`. Its inverse is
precomposition with `⊥`.

The proof is the manuscript's. `⊥ ! ≤ id_D` gives `d ⊥ ! ≤ d` for every effective `d : D → K`,
and discreteness of `K` turns this inequality into an equality. On hom-objects the argument is
carried out for a family `d` over an arbitrary parameter, so the isomorphism is internal
(`riceIso`). Externally, every effective map from `D` into a discrete effective dcpo is
constant with value `d ⊥` (`eq_const_of_discrete`).

* `HasEffectiveBottom D` is an effective map `⊥ : 1 → D` below every element, in every context.
* `IsDiscrete K` says that the order of `K` is equality, in every context.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality IndexedLogic OmegaCat

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω Γ : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}

namespace ObservedDcpo

variable {X Y : ObservedDcpo ρ σ}

/-- Members of the hom-object of effective maps are monotone. -/
theorem valueAt_monotone (F : Γ ⟶ (homObject X Y).carrier) {x y : Γ ⟶ X.dcpo.A.carrier}
    (h : X.dcpo.A.relates x y) :
    Y.dcpo.A.relates (valueAt X Y F x) (valueAt X Y F y) := by
  rw [valueAt_eq, valueAt_eq]
  simpa only [Category.id_comp, Scott.valueAt, Scott.functionCode, Category.assoc] using
    (functorLocus_holds _).mp
      (Subobject.factors_comp_arrow (scottFamily F ≫ (Scott.locus X.dcpo Y.dcpo).arrow))
      (𝟙 Γ) x y h

/-- An effective least element: an effective map `⊥ : 1 → D` below every element, in every
context. -/
structure HasEffectiveBottom (D : ObservedDcpo ρ σ) where
  /-- The least element as an effective map from the terminal effective dcpo. -/
  bot : terminal ⟶ D
  /-- `⊥ ≤ x` for every generalized element `x`. -/
  bot_le : ∀ ⦃T : C⦄ (x : T ⟶ D.dcpo.A.carrier),
    D.dcpo.A.relates (toUnit T ≫ bot.map.f.arrow) x

/-- The order of `K` is equality, in every context. -/
def IsDiscrete (K : ObservedDcpo ρ σ) : Prop :=
  ∀ ⦃T : C⦄ {x y : T ⟶ K.dcpo.A.carrier}, K.dcpo.A.relates x y → x = y

variable {D K : ObservedDcpo ρ σ}

theorem bot_toTerminal (hb : HasEffectiveBottom D) : hb.bot ≫ toTerminal D = 𝟙 _ :=
  terminalIsTerminal.hom_ext _ _

/-- `d ⊥ ! = d` for every family `d` of effective maps into a discrete `K`. -/
private theorem homPre_bot_homPre (hb : HasEffectiveBottom D) (hK : IsDiscrete K) :
    homPre K hb.bot ≫ homPre K (toTerminal D) = 𝟙 _ := by
  apply OmegaFunctor.ext
  rw [OmegaFunctor.arrow_comp, OmegaFunctor.arrow_id]
  refine homObject_ext fun T e x => ?_
  rw [← Category.assoc, valueAt_homPre, valueAt_homPre, Category.comp_id]
  apply hK
  have hx : x ≫ (toTerminal D).map.f.arrow = toUnit T :=
    Subsingleton.elim (α := T ⟶ 𝟙_ C) _ _
  rw [Category.assoc, ← Category.assoc x, hx]
  exact valueAt_monotone e (hb.bot_le x)

variable (K) in
/-- **Theorem 32.2 (abstract Rice theorem).** If `D` has an effective least element and `K` is
discrete, precomposition with `! : D → 1` is an isomorphism of hom-objects
`C(1, K) ≅ C(D, K)`, with inverse precomposition with `⊥`. -/
def riceIso (hb : HasEffectiveBottom D) (hK : IsDiscrete K) :
    homObject terminal K ≅ homObject D K where
  hom := homPre K (toTerminal D)
  inv := homPre K hb.bot
  hom_inv_id := homPre_retract (bot_toTerminal hb)
  inv_hom_id := homPre_bot_homPre hb hK

@[simp] theorem riceIso_hom (hb : HasEffectiveBottom D) (hK : IsDiscrete K) :
    (riceIso K hb hK).hom = homPre K (toTerminal D) := rfl

/-- **Theorem 32.2**, externally: every effective map from `D` into a discrete effective dcpo is
constant, `d = d(⊥) ∘ !`. -/
theorem eq_const_of_discrete (hb : HasEffectiveBottom D) (hK : IsDiscrete K) (d : D ⟶ K) :
    d = toTerminal D ≫ hb.bot ≫ d := by
  apply Hom.ext
  apply Monad.Algebra.Hom.ext
  apply OmegaFunctor.ext
  have hx : (toTerminal D).map.f.arrow = toUnit D.dcpo.A.carrier :=
    Subsingleton.elim (α := D.dcpo.A.carrier ⟶ 𝟙_ C) _ _
  change d.map.f.arrow = (toTerminal D).map.f.arrow ≫ hb.bot.map.f.arrow ≫ d.map.f.arrow
  rw [hx]
  symm
  apply hK
  rw [← Category.assoc]
  simpa only [Category.id_comp] using d.map.f.map_rel (hb.bot_le (𝟙 D.dcpo.A.carrier))

end ObservedDcpo

end EffectiveDomainTheory
