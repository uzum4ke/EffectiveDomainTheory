import EffectiveDomainTheory.Semidecidability.ConstantNames

/-!
# Agreement on global elements does not suffice for descent (§25)

By Lemma 25.7 a map on names descends exactly when it respects the witnesses of equality. It is not
enough that it respects equality on pairs of global elements. Let `T` be the assembly on two
elements with one common name (§6), and factor the classifier of the proper mono `2 ↪ T` as
`T ↠ Y ↪ Ω` by its regular image.

* `Relative.exists_quotient_of_global_agreement`: both global elements of `T` lie in the mono, so
  the cover `q : T ↠ Y` sends all global elements of `T` to one element, and yet `q` does not
  factor through `T ↠ 1`. So the identity on `T`, viewed as a map from the names of `T ↠ 1` to
  those of `q`, **respects equality on all external pairs but does not descend to `1 → Y`**.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v

namespace EffectiveDomainTheory.Relative

open EffectiveTopos EffectiveTopos.Computability EffectiveTopos.Realizability
open EffectiveTopos.RealizabilityObject EffectiveTopos.Partiality
open CategoryTheory CategoryTheory.Limits
open IndexedLogic InternalLogic

variable {A : Type u} {p : RelativePCA A} [Nontrivial A] {a₀ : A} (ha : a₀ ∈ p.permitted)

omit [Nontrivial A] in
/-- Every global element of `T` is one of the elements of its carrier. -/
theorem constantNamedPoint_surjective {X : Type (max u v)}
    (x : globalOne p ⟶ constantNamedObject X a₀) : ∃ b, x = constantNamedPoint X ha b := by
  obtain ⟨⟨b, hb⟩, rfl⟩ := assemblyPoint_surjective (constantNamed.{u, max u v} (p := p) X a₀) x
  exact ⟨b, rfl⟩

include ha in
/-- **Agreement on global elements is not enough for descent.** There is a cover `q : T ↠ Y` which
identifies all global elements of `T`, so that the identity on `T` respects equality on all
external pairs of names of `T ↠ 1`, but no map `f : 1 ⟶ Y` satisfies `(T ↠ 1) ≫ f = q`. -/
theorem exists_quotient_of_global_agreement :
    ∃ (Y : RealizabilityObject.{u, max u v} p)
      (q : constantNamedObject (p := p) (ULift.{max u v} Bool) a₀ ⟶ Y),
      IsRegularEpi q ∧
      IsRegularEpi (globalOneIsTerminal.from (constantNamedObject (p := p)
        (ULift.{max u v} Bool) a₀)) ∧
      (∀ x y : globalOne p ⟶ constantNamedObject (p := p) (ULift.{max u v} Bool) a₀,
        x ≫ globalOneIsTerminal.from _ = y ≫ globalOneIsTerminal.from _ →
          (x ≫ 𝟙 _) ≫ q = (y ≫ 𝟙 _) ≫ q) ∧
      ¬ ∃ f : globalOne p ⟶ Y, globalOneIsTerminal.from _ ≫ f = 𝟙 _ ≫ q := by
  let P := Subobject.mk (boolInclusion.{u, v} (p := p) ha)
  let χ := Truth.name truthRepresentation.{u, v} P
  have hx (x : globalOne p ⟶ constantNamedObject (p := p) (ULift.{max u v} Bool) a₀) :
      x ≫ χ = Truth.name truthRepresentation.{u, v} ⊤ := by
    obtain ⟨b, rfl⟩ := constantNamedPoint_surjective ha x
    rw [← Truth.name_pull]
    congr 1
    refine top_le_iff.mp (le_iff_holds.mpr fun S e _ => (holds_pull _ _ _).mpr ?_)
    exact holds_precomp (boolInclusion_contains ha b) e
  refine ⟨image χ, factorThruImage χ, inferInstance, ?_, fun x y _ => ?_, ?_⟩
  · have : IsSplitEpi (globalOneIsTerminal.from (constantNamedObject (p := p)
        (ULift.{max u v} Bool) a₀)) :=
      IsSplitEpi.mk' ⟨constantNamedPoint _ ha (ULift.up true), globalOneIsTerminal.hom_ext _ _⟩
    infer_instance
  · rw [Category.comp_id, Category.comp_id, ← cancel_mono (image.ι χ), Category.assoc,
      Category.assoc, image.fac, hx, hx]
  · rintro ⟨f, hf⟩
    refine boolInclusion_not_isIso ha ((Subobject.isIso_iff_mk_eq_top _).mpr ?_)
    let t := constantNamedPoint (p := p) (ULift.{max u v} Bool) ha (ULift.up true)
    have h₁ : χ = globalOneIsTerminal.from _ ≫ f ≫ image.ι χ := by
      rw [← Category.assoc, hf, Category.id_comp, image.fac]
    have h₂ : f ≫ image.ι χ = Truth.name truthRepresentation.{u, v} ⊤ := by
      refine Eq.trans ?_ (hx t)
      refine Eq.trans ?_ (congrArg (t ≫ ·) h₁).symm
      change _ = t ≫ globalOneIsTerminal.from _ ≫ f ≫ image.ι χ
      rw [← Category.assoc t, globalOneIsTerminal.hom_ext (t ≫ _) (𝟙 _), Category.id_comp]
    have h₃ := h₁.trans (congrArg (globalOneIsTerminal.from _ ≫ ·) h₂)
    refine top_le_iff.mp (le_iff_holds.mpr fun S e _ =>
      (Truth.holds_name truthRepresentation.{u, v} P e).mp ?_)
    have h₄ : e ≫ χ = (e ≫ globalOneIsTerminal.from _) ≫ Truth.name truthRepresentation ⊤ :=
      (congrArg (e ≫ ·) h₃).trans (Category.assoc ..).symm
    exact h₄ ▸ (Truth.holds_name truthRepresentation.{u, v} _ _).mpr (holds_top _)

end EffectiveDomainTheory.Relative
