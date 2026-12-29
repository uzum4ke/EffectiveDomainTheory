import EffectiveDomainTheory.PartialFunctions.Guarded.Histories

/-!
# Causal maps under substitution of parameters (§36.3)

A family of causal maps with parameters in `X` is a map of diagrams over `X` (`Causal X 𝒩 D E`).

* `InverseDiagram.reparam e A`: substitution of parameters along `e : Y → X`, with
  `InverseDiagram.lastOutput_reparam` and `InverseDiagram.outputs_reparam`.
* It preserves identities, composition and the maps `Hist F`
  (`InverseDiagram.reparam_id`, `InverseDiagram.reparam_comp`, `InverseDiagram.reparam_historyMap`)
  and is functorial in `e` (`InverseDiagram.reparam_self`, `InverseDiagram.reparam_reparam`).
* `InverseDiagram.outputs_id`, `InverseDiagram.outputs_comp`, `InverseDiagram.lastOutput_comp`: the
  prefix maps of identities and composites.
* `InverseDiagram.outputs_ext`: a causal map is determined by its prefix maps.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality IndexedLogic InternalLogic NumeralObject

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω : C} {ρ : SubobjectRepresentableBy Ω}
variable {S T X Y Z : C} {𝒩 : NumeralObject C} {D E F : OmegaCat ρ}

namespace InverseDiagram

/-! ## Identities and composites -/

@[simp] theorem outputs_id (w : T ⟶ 𝒩.Prefix D) (x : T ⟶ X) :
    outputs (𝟙 (historyDiagram X 𝒩 D)) w x = w := by
  rw [outputs, id_arrow]
  exact (congrArg prefixOf (Category.comp_id _)).trans (prefixOf_atPrefix _ _)

@[simp] theorem outputs_comp (A : Causal X 𝒩 D E) (B : Causal X 𝒩 E F) (w : T ⟶ 𝒩.Prefix D)
    (x : T ⟶ X) : outputs (A ≫ B) w x = outputs B (outputs A w x) x := by
  rw [outputs, comp_arrow, ← Category.assoc, atPrefix_comp, ← outputs]

@[simp] theorem lastOutput_id (w : T ⟶ 𝒩.Prefix D) (x : T ⟶ X) :
    lastOutput (𝟙 (historyDiagram X 𝒩 D)) w x = lastOf w := by
  rw [lastOutput, outputs_id]

@[simp] theorem lastOutput_comp (A : Causal X 𝒩 D E) (B : Causal X 𝒩 E F) (w : T ⟶ 𝒩.Prefix D)
    (x : T ⟶ X) : lastOutput (A ≫ B) w x = lastOutput B (outputs A w x) x := by
  rw [lastOutput, outputs_comp, lastOutput]

theorem outputs_ext {A B : Causal X 𝒩 D E} (h : ∀ ⦃T : C⦄ (w : T ⟶ 𝒩.Prefix D) (x : T ⟶ X),
    outputs A w x = outputs B w x) : A = B :=
  causal_ext fun _ w x => congrArg lastOf (h w x)

/-- The entries of the output prefix are the last outputs on the truncated inputs. -/
theorem entry_outputs_cut (A : Causal X 𝒩 D E) (w : T ⟶ 𝒩.Prefix D) (x : T ⟶ X) (i : T ⟶ 𝒩.N) :
    entry (outputs A w x) i = lastOutput A (lift i w ≫ 𝒩.cutPrefix D) x := by
  rw [← entry_min, outputs_len]
  exact entry_outputs (takes_cutPrefix w i)

/-! ## Substitution of parameters -/

/-- **Substitution of parameters** along `e : Y → X`. -/
def reparam (e : Y ⟶ X) (A : Causal X 𝒩 D E) : Causal Y 𝒩 D E :=
  causalOf (lastOutput A (fst _ _) (snd _ _ ≫ e)) fun T w w' m y h => by
    rw [comp_lastOutput, comp_lastOutput, lift_fst, lift_fst, lift_snd_assoc, lift_snd_assoc]
    exact lastOutput_mono h

@[simp] theorem lastOutput_reparam (e : Y ⟶ X) (A : Causal X 𝒩 D E) (w : T ⟶ 𝒩.Prefix D)
    (y : T ⟶ Y) : lastOutput (reparam e A) w y = lastOutput A w (y ≫ e) := by
  rw [reparam, lastOutput_causalOf, comp_lastOutput, lift_fst, lift_snd_assoc]

@[simp] theorem outputs_reparam (e : Y ⟶ X) (A : Causal X 𝒩 D E) (w : T ⟶ 𝒩.Prefix D)
    (y : T ⟶ Y) : outputs (reparam e A) w y = outputs A w (y ≫ e) := by
  refine prefix_ext (by rw [outputs_len, outputs_len]) fun S d i _ => ?_
  rw [comp_outputs, comp_outputs, entry_outputs_cut, entry_outputs_cut, lastOutput_reparam,
    Category.assoc]

theorem reparam_self (A : Causal X 𝒩 D E) : reparam (𝟙 X) A = A :=
  causal_ext fun _ w x => by rw [lastOutput_reparam, Category.comp_id]

theorem reparam_reparam (e : Y ⟶ X) (d : Z ⟶ Y) (A : Causal X 𝒩 D E) :
    reparam d (reparam e A) = reparam (d ≫ e) A :=
  causal_ext fun _ w x => by
    rw [lastOutput_reparam, lastOutput_reparam, lastOutput_reparam, Category.assoc]

theorem reparam_id (e : Y ⟶ X) :
    reparam e (𝟙 (historyDiagram X 𝒩 D)) = 𝟙 (historyDiagram Y 𝒩 D) :=
  causal_ext fun _ w x => by rw [lastOutput_reparam, lastOutput_id, lastOutput_id]

theorem reparam_comp (e : Y ⟶ X) (A : Causal X 𝒩 D E) (B : Causal X 𝒩 E F) :
    reparam e (A ≫ B) = reparam e A ≫ reparam e B :=
  causal_ext fun _ w x => by
    rw [lastOutput_reparam, lastOutput_comp, lastOutput_comp, lastOutput_reparam, outputs_reparam]

theorem reparam_historyMap (e : Y ⟶ X) (F : D.carrier ⊗ X ⟶ E.carrier) (hF : IsMonotoneOver F)
    (hF' : IsMonotoneOver (D.carrier ◁ e ≫ F)) :
    reparam e (historyMap (𝒩 := 𝒩) F hF) = historyMap (D.carrier ◁ e ≫ F) hF' :=
  causal_ext fun _ w x => by
    rw [lastOutput_reparam, lastOutput_historyMap, lastOutput_historyMap, lift_whiskerLeft_assoc]

end InverseDiagram

end EffectiveDomainTheory
