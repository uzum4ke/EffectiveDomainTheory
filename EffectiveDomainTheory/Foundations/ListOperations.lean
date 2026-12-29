import EffectiveDomainTheory.Foundations.ListObjects

/-!
# Finite-list operations (§34.5)

The operations on finite lists used in Lemma 34.15: concatenation (`ListObject.append`), the action
of a map on the entries (`ListObject.map`), and **cutting and concatenating**. A list of elements
labelled by `U` or `V` is cut at its successive visits to `U` into blocks in `V`, and the blocks
are concatenated again. These are inverse isomorphisms `(U + V)* ≅ V* × (U × V*)*`
(`ListObject.cut`, `ListObject.join`, `ListObject.cutIso`). Empty blocks are retained.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality IndexedLogic InternalLogic

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω : C} {ρ : SubobjectRepresentableBy Ω}
variable {S T W X Y Z Γ Δ : C}

namespace ListObject

variable [HasFiniteCoproducts C] {𝒩 : NumeralObject C} {A B U V : C}

/-! ## Finite-list operations -/

/-- **Concatenation** `l ++ m`. -/
def append : obj ρ 𝒩 A ⊗ obj ρ 𝒩 A ⟶ obj ρ 𝒩 A :=
  recP (𝟙 _) (lift (fst _ _ ≫ fst _ _) (snd _ _) ≫ cons)

theorem nil_append (m : T ⟶ obj ρ 𝒩 A) : lift (toUnit T ≫ nil ρ 𝒩 A) m ≫ append = m := by
  rw [append, recP_nil, Category.comp_id]

theorem cons_append (a : T ⟶ A) (l m : T ⟶ obj ρ 𝒩 A) :
    lift (lift a l ≫ cons) m ≫ append = lift a (lift l m ≫ append) ≫ cons := by
  rw [append, recP_cons, ← Category.assoc, comp_lift, lift_fst_assoc, lift_fst, lift_snd]

attribute [irreducible] append

theorem append_nil (l : T ⟶ obj ρ 𝒩 A) : lift l (toUnit T ≫ nil ρ 𝒩 A) ≫ append = l := by
  have key := induction_eq (ρ := ρ) (𝒩 := 𝒩) (A := A) (Γ := 𝟙_ C)
    (f := lift (fst _ _) (toUnit _ ≫ nil ρ 𝒩 A) ≫ append) (g := fst _ _)
    (fun T γ => by
      rw [← Category.assoc, comp_lift, lift_fst, ← Category.assoc, comp_toUnit, nil_append])
    (fun T a l ih γ => by
      have ih' := ih (𝟙 T) γ
      rw [← Category.assoc, comp_lift, lift_fst, ← Category.assoc, comp_toUnit] at ih' ⊢
      rw [Category.id_comp] at ih'
      rw [cons_append, ih'])
  have k := congrArg (fun f => lift l (toUnit T) ≫ f) key
  simp only [lift_fst] at k
  rwa [← Category.assoc, comp_lift, lift_fst, ← Category.assoc, comp_toUnit] at k

/-- The action of `g : A → B` on the entries. -/
def map (g : A ⟶ B) : obj ρ 𝒩 A ⟶ obj ρ 𝒩 B :=
  rec (nil ρ 𝒩 B) (lift (fst _ _ ≫ g) (snd _ _) ≫ cons)

theorem nil_map (g : A ⟶ B) :
    (toUnit T ≫ nil ρ 𝒩 A) ≫ map g = toUnit T ≫ nil ρ 𝒩 B := by
  rw [Category.assoc, map, rec_nil]

theorem cons_map (g : A ⟶ B) (a : T ⟶ A) (l : T ⟶ obj ρ 𝒩 A) :
    (lift a l ≫ cons) ≫ map g = lift (a ≫ g) (l ≫ map g) ≫ cons := by
  rw [map, rec_cons, ← Category.assoc, comp_lift, lift_fst_assoc, lift_snd]

attribute [irreducible] map

/-! ## Cutting at the visits to `U` -/

variable (ρ 𝒩 U V) in
/-- A block in `V` followed by a list of visits to `U`, each with the following block in `V`. -/
abbrev Blocks : C := obj ρ 𝒩 V ⊗ obj ρ 𝒩 (U ⊗ obj ρ 𝒩 V)

/-- The first entry opens a new block when it is in `U`, and extends the first block when it is
in `V`. -/
def cutStep : (U ⨿ V) ⊗ Blocks ρ 𝒩 U V ⟶ Blocks ρ 𝒩 U V :=
  lift (snd _ _) (fst _ _) ≫ FiniteReturns.casesOn
    (lift (toUnit _ ≫ nil ρ 𝒩 V) (lift (lift (snd _ _) (fst _ _ ≫ fst _ _)) (fst _ _ ≫ snd _ _) ≫
      cons))
    (lift (lift (snd _ _) (fst _ _ ≫ fst _ _) ≫ cons) (fst _ _ ≫ snd _ _))

variable (ρ 𝒩 U V) in
/-- **Cutting a list at its successive visits to `U`.** -/
def cut : obj ρ 𝒩 (U ⨿ V) ⟶ Blocks ρ 𝒩 U V := rec (lift (nil ρ 𝒩 V) (nil ρ 𝒩 _)) cutStep

theorem cut_nil : (toUnit T ≫ nil ρ 𝒩 (U ⨿ V)) ≫ cut ρ 𝒩 U V =
    lift (toUnit T ≫ nil ρ 𝒩 V) (toUnit T ≫ nil ρ 𝒩 _) := by
  rw [Category.assoc, cut, rec_nil, comp_lift]

theorem cut_cons_inl (u : T ⟶ U) (l : T ⟶ obj ρ 𝒩 (U ⨿ V)) {b : T ⟶ obj ρ 𝒩 V}
    {r : T ⟶ obj ρ 𝒩 (U ⊗ obj ρ 𝒩 V)} (h : l ≫ cut ρ 𝒩 U V = lift b r) :
    (lift (u ≫ coprod.inl) l ≫ cons) ≫ cut ρ 𝒩 U V =
      lift (toUnit T ≫ nil ρ 𝒩 V) (lift (lift u b) r ≫ cons) := by
  rw [cut] at h ⊢
  rw [rec_cons, h, cutStep, ← Category.assoc, comp_lift, lift_snd, lift_fst,
    FiniteReturns.lift_inl_casesOn, comp_lift, ← Category.assoc, comp_toUnit, ← Category.assoc,
    comp_lift, comp_lift, lift_snd, lift_fst_assoc, lift_fst_assoc, lift_fst, lift_snd]

theorem cut_cons_inr (v : T ⟶ V) (l : T ⟶ obj ρ 𝒩 (U ⨿ V)) {b : T ⟶ obj ρ 𝒩 V}
    {r : T ⟶ obj ρ 𝒩 (U ⊗ obj ρ 𝒩 V)} (h : l ≫ cut ρ 𝒩 U V = lift b r) :
    (lift (v ≫ coprod.inr) l ≫ cons) ≫ cut ρ 𝒩 U V = lift (lift v b ≫ cons) r := by
  rw [cut] at h ⊢
  rw [rec_cons, h, cutStep, ← Category.assoc, comp_lift, lift_snd, lift_fst,
    FiniteReturns.lift_inr_casesOn, comp_lift, ← Category.assoc, comp_lift, lift_snd,
    lift_fst_assoc, lift_fst_assoc, lift_fst, lift_snd]

attribute [irreducible] cut

variable (ρ 𝒩 U V) in
/-- The concatenation of the visits to `U` with their blocks. -/
def joinVisits : obj ρ 𝒩 (U ⊗ obj ρ 𝒩 V) ⟶ obj ρ 𝒩 (U ⨿ V) :=
  rec (nil ρ 𝒩 _) (lift (fst _ _ ≫ fst _ _ ≫ coprod.inl)
    (lift (fst _ _ ≫ snd _ _ ≫ map coprod.inr) (snd _ _) ≫ append) ≫ cons)

theorem joinVisits_nil : (toUnit T ≫ nil ρ 𝒩 (U ⊗ obj ρ 𝒩 V)) ≫ joinVisits ρ 𝒩 U V =
    toUnit T ≫ nil ρ 𝒩 (U ⨿ V) := by
  rw [Category.assoc, joinVisits, rec_nil]

theorem joinVisits_cons (u : T ⟶ U) (b : T ⟶ obj ρ 𝒩 V) (r : T ⟶ obj ρ 𝒩 (U ⊗ obj ρ 𝒩 V)) :
    (lift (lift u b) r ≫ cons) ≫ joinVisits ρ 𝒩 U V = lift (u ≫ coprod.inl)
      (lift (b ≫ map coprod.inr) (r ≫ joinVisits ρ 𝒩 U V) ≫ append) ≫ cons := by
  rw [joinVisits, rec_cons, ← Category.assoc, comp_lift, lift_fst_assoc, lift_fst_assoc,
    ← Category.assoc _ _ append, comp_lift, lift_fst_assoc, lift_snd_assoc, lift_snd]

attribute [irreducible] joinVisits

variable (ρ 𝒩 U V) in
/-- **Concatenation of the blocks.** -/
def join : Blocks ρ 𝒩 U V ⟶ obj ρ 𝒩 (U ⨿ V) :=
  lift (fst _ _ ≫ map coprod.inr) (snd _ _ ≫ joinVisits ρ 𝒩 U V) ≫ append

theorem lift_join (b : T ⟶ obj ρ 𝒩 V) (r : T ⟶ obj ρ 𝒩 (U ⊗ obj ρ 𝒩 V)) :
    lift b r ≫ join ρ 𝒩 U V =
      lift (b ≫ map coprod.inr) (r ≫ joinVisits ρ 𝒩 U V) ≫ append := by
  rw [join, ← Category.assoc, comp_lift, lift_fst_assoc, lift_snd_assoc]

attribute [irreducible] join

/-- The first block is extended by the concatenation. -/
theorem append_cut (b : T ⟶ obj ρ 𝒩 V) (t : T ⟶ obj ρ 𝒩 (U ⨿ V)) :
    (lift (b ≫ map coprod.inr) t ≫ append) ≫ cut ρ 𝒩 U V =
      lift (lift b (t ≫ cut ρ 𝒩 U V ≫ fst _ _) ≫ append) (t ≫ cut ρ 𝒩 U V ≫ snd _ _) := by
  obtain ⟨F, hF⟩ : ∃ F : obj ρ 𝒩 V ⊗ obj ρ 𝒩 (U ⨿ V) ⟶ Blocks ρ 𝒩 U V,
      ∀ {T : C} (b : T ⟶ obj ρ 𝒩 V) (t : T ⟶ obj ρ 𝒩 (U ⨿ V)), lift b t ≫ F =
        (lift (b ≫ map coprod.inr) t ≫ append) ≫ cut ρ 𝒩 U V :=
    ⟨(lift (fst _ _ ≫ map coprod.inr) (snd _ _) ≫ append) ≫ cut ρ 𝒩 U V, fun b t => by
      rw [← Category.assoc, ← Category.assoc, comp_lift, lift_fst_assoc, lift_snd]⟩
  obtain ⟨G, hG⟩ : ∃ G : obj ρ 𝒩 V ⊗ obj ρ 𝒩 (U ⨿ V) ⟶ Blocks ρ 𝒩 U V,
      ∀ {T : C} (b : T ⟶ obj ρ 𝒩 V) (t : T ⟶ obj ρ 𝒩 (U ⨿ V)), lift b t ≫ G =
        lift (lift b (t ≫ cut ρ 𝒩 U V ≫ fst _ _) ≫ append) (t ≫ cut ρ 𝒩 U V ≫ snd _ _) :=
    ⟨lift (lift (fst _ _) (snd _ _ ≫ cut ρ 𝒩 U V ≫ fst _ _) ≫ append)
      (snd _ _ ≫ cut ρ 𝒩 U V ≫ snd _ _), fun b t => by
      rw [comp_lift, ← Category.assoc _ _ append, comp_lift, lift_fst, lift_snd_assoc,
        lift_snd_assoc]⟩
  have key : F = G := induction_eq
    (fun T t => by
      rw [hF, hG, nil_map, nil_append, nil_append]
      exact (Category.comp_id _).symm.trans
        ((congrArg _ lift_fst_snd.symm).trans ((comp_lift _ _ _).trans
          (by rw [Category.assoc, Category.assoc]))))
    (fun T v l ih t => by
      have ih' := ih (𝟙 T) t
      rw [hF, hG, Category.id_comp] at ih'
      rw [hF, hG, cons_map coprod.inr v l, cons_append, cons_append, cut_cons_inr _ _ ih'])
  rw [← hF, key, hG]

theorem joinVisits_cut (r : T ⟶ obj ρ 𝒩 (U ⊗ obj ρ 𝒩 V)) :
    (r ≫ joinVisits ρ 𝒩 U V) ≫ cut ρ 𝒩 U V = lift (toUnit T ≫ nil ρ 𝒩 V) r := by
  obtain ⟨F, hF⟩ : ∃ F : obj ρ 𝒩 (U ⊗ obj ρ 𝒩 V) ⊗ 𝟙_ C ⟶ Blocks ρ 𝒩 U V,
      ∀ {T : C} (r : T ⟶ obj ρ 𝒩 (U ⊗ obj ρ 𝒩 V)) (γ : T ⟶ 𝟙_ C), lift r γ ≫ F =
        (r ≫ joinVisits ρ 𝒩 U V) ≫ cut ρ 𝒩 U V :=
    ⟨fst _ _ ≫ joinVisits ρ 𝒩 U V ≫ cut ρ 𝒩 U V, fun r γ => by
      rw [lift_fst_assoc, Category.assoc]⟩
  obtain ⟨G, hG⟩ : ∃ G : obj ρ 𝒩 (U ⊗ obj ρ 𝒩 V) ⊗ 𝟙_ C ⟶ Blocks ρ 𝒩 U V,
      ∀ {T : C} (r : T ⟶ obj ρ 𝒩 (U ⊗ obj ρ 𝒩 V)) (γ : T ⟶ 𝟙_ C), lift r γ ≫ G =
        lift (toUnit T ≫ nil ρ 𝒩 V) r :=
    ⟨lift (snd _ _ ≫ nil ρ 𝒩 V) (fst _ _), fun r γ => by
      rw [comp_lift, lift_snd_assoc, lift_fst, toUnit_unique γ (toUnit _)]⟩
  have key : F = G := induction_eq
    (fun T γ => by rw [hF, hG, joinVisits_nil, cut_nil])
    (fun T w r ih γ => by
      have ih' := ih (𝟙 T) γ
      rw [hF, hG, Category.id_comp] at ih'
      obtain ⟨u, b, rfl⟩ : ∃ u b, w = lift u b := ⟨_, _, (comp_lift _ _ _ |>.symm.trans
        (by rw [lift_fst_snd, Category.comp_id])).symm⟩
      rw [hF, hG, joinVisits_cons]
      refine (cut_cons_inl u _ (b := b) (r := r) ?_)
      rw [append_cut, ← Category.assoc, ← Category.assoc, ih', lift_fst, lift_snd, append_nil])
  rw [← hF r (toUnit T), key, hG]

theorem join_cut (b : T ⟶ obj ρ 𝒩 V) (r : T ⟶ obj ρ 𝒩 (U ⊗ obj ρ 𝒩 V)) :
    (lift b r ≫ join ρ 𝒩 U V) ≫ cut ρ 𝒩 U V = lift b r := by
  rw [lift_join, append_cut, ← Category.assoc, ← Category.assoc, joinVisits_cut r, lift_fst,
    lift_snd, append_nil]

theorem cut_join (t : T ⟶ obj ρ 𝒩 (U ⨿ V)) :
    (t ≫ cut ρ 𝒩 U V) ≫ join ρ 𝒩 U V = t := by
  obtain ⟨F, hF⟩ : ∃ F : obj ρ 𝒩 (U ⨿ V) ⊗ 𝟙_ C ⟶ obj ρ 𝒩 (U ⨿ V),
      ∀ {T : C} (t : T ⟶ obj ρ 𝒩 (U ⨿ V)) (γ : T ⟶ 𝟙_ C), lift t γ ≫ F =
        (t ≫ cut ρ 𝒩 U V) ≫ join ρ 𝒩 U V :=
    ⟨fst _ _ ≫ cut ρ 𝒩 U V ≫ join ρ 𝒩 U V, fun t γ => by
      rw [lift_fst_assoc, Category.assoc]⟩
  have hbr : ∀ {T : C} (t : T ⟶ obj ρ 𝒩 (U ⨿ V)), ∃ b r, t ≫ cut ρ 𝒩 U V = lift b r :=
    fun t => ⟨_, _, (comp_lift _ _ _ |>.symm.trans
      (by rw [lift_fst_snd, Category.comp_id])).symm⟩
  have key : F = fst _ _ := induction_eq
    (fun T γ => by
      rw [hF, lift_fst, cut_nil, lift_join, nil_map, nil_append, joinVisits_nil])
    (fun T w t ih γ => by
      refine (FiniteSums.coprod_isDisjointUnion ρ U V).hom_ext_cases w (fun S e u hu => ?_)
        (fun S e v hv => ?_)
      · have ih' := ih e (e ≫ γ)
        obtain ⟨b, r, hbr⟩ := hbr (e ≫ t)
        rw [hF, lift_fst, hbr, lift_join] at ih'
        rw [← Category.assoc, ← Category.assoc, comp_lift, ← Category.assoc, comp_lift, hF,
          lift_fst, hu, cut_cons_inl u _ hbr, lift_join, nil_map, nil_append, joinVisits_cons,
          ih']
      · have ih' := ih e (e ≫ γ)
        obtain ⟨b, r, hbr⟩ := hbr (e ≫ t)
        rw [hF, lift_fst, hbr, lift_join] at ih'
        rw [← Category.assoc, ← Category.assoc, comp_lift, ← Category.assoc, comp_lift, hF,
          lift_fst, hv, cut_cons_inr v _ hbr, lift_join, cons_map, cons_append, ih'])
  rw [← hF t (toUnit T), key, lift_fst]

variable (ρ 𝒩 U V) in
/-- **Cutting and concatenation are inverse**: `(U + V)* ≅ V* × (U × V*)*`. -/
def cutIso : obj ρ 𝒩 (U ⨿ V) ≅ Blocks ρ 𝒩 U V where
  hom := cut ρ 𝒩 U V
  inv := join ρ 𝒩 U V
  hom_inv_id := by
    have k := cut_join (𝟙 (obj ρ 𝒩 (U ⨿ V)))
    rwa [Category.id_comp] at k
  inv_hom_id := by
    have k := join_cut (fst (obj ρ 𝒩 V) (obj ρ 𝒩 (U ⊗ obj ρ 𝒩 V))) (snd _ _)
    rwa [lift_fst_snd, Category.id_comp] at k

end ListObject

end EffectiveDomainTheory
