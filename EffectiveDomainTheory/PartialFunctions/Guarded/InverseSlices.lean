import EffectiveDomainTheory.PartialFunctions.Guarded.InverseExponentials

/-!
# Slices of the temporal category and substitution (§34.6)

* **Slices** (`InverseDiagram.sliceEquivalence`). `Seq(E)` is the category of inverse diagrams over
  `1`. An inverse diagram over `X` is the same as an object of the slice `Seq(E)/ΔX` over the
  constant diagram. The structure map sends `a` at stage `n` over `x` to `(n, x)`. So the results
  for inverse diagrams over `X` are results for this slice. In particular `▷` over `X` is the
  functor `▷_X`, whose zeroth component is `X`.
* **Substitution** along `u : X' → X` (`InverseDiagram.baseChange`) is pullback of every stage. It
  commutes with the later functor (`InverseDiagram.laterBaseChange`) and the pointing
  (`InverseDiagram.next_baseChange`).
* **Guarded fixed points commute with substitution in the base**
  (`InverseDiagram.baseChange_sharp`): `u*(h♯) = (u* h)♯`.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open IndexedLogic InternalLogic

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω : C} (ρ : SubobjectRepresentableBy Ω)
variable {S T X X' : C} {𝒩 : NumeralObject C}

namespace InverseDiagram

/-! ## Slices over constant diagrams -/

section Slices

/-- The diagram over `1` underlying a diagram over `X`. -/
def forgetBase (A : InverseDiagram 𝒩 X) : InverseDiagram 𝒩 (𝟙_ C) where
  total := A.total
  stage := A.stage
  base := toUnit _
  restrict := A.restrict
  restrict_stage := A.restrict_stage
  restrict_base := toUnit_unique _ _
  restrict_self := A.restrict_self
  restrict_trans := A.restrict_trans

variable (X 𝒩) in
/-- The constant diagram `ΔX` in `Seq(E)`. -/
abbrev delta : InverseDiagram 𝒩 (𝟙_ C) := constant 𝒩 (toUnit X)

/-- The structure map `a ↦ (stage a, base a)` to `ΔX`. -/
def structureMap (A : InverseDiagram 𝒩 X) : forgetBase A ⟶ delta X 𝒩 :=
  toConstant (p := toUnit X) (forgetBase A) A.base (toUnit_unique _ _)
    fun _ _ _ _ h => Res.base (A := A) h

variable (X 𝒩) in
/-- A diagram over `X` as an object of the slice over `ΔX`. -/
def toSlice : InverseDiagram 𝒩 X ⥤ Over (delta X 𝒩) where
  obj A := Over.mk (structureMap A)
  map {A B} f := Over.homMk ⟨f.arrow, f.stage, toUnit_unique _ _, f.natural⟩ (hom_ext (by
    change f.arrow ≫ lift B.stage B.base = lift A.stage A.base
    rw [comp_lift, f.stage, f.base]))
  map_id A := Over.OverMorphism.ext (hom_ext rfl)
  map_comp f g := Over.OverMorphism.ext (hom_ext rfl)

/-- The base point given by a morphism to `ΔX`. -/
def deltaBase {P : InverseDiagram 𝒩 (𝟙_ C)} (g : P ⟶ delta X 𝒩) : P.total ⟶ X :=
  (g.arrow : P.total ⟶ 𝒩.N ⊗ X) ≫ snd _ _

theorem delta_arrow {P : InverseDiagram 𝒩 (𝟙_ C)} (g : P ⟶ delta X 𝒩) :
    (g.arrow : P.total ⟶ 𝒩.N ⊗ X) = lift P.stage (deltaBase g) := by
  have h : (g.arrow : P.total ⟶ 𝒩.N ⊗ X) ≫ fst _ _ = P.stage := g.stage
  rw [deltaBase, ← h, ← comp_lift, lift_fst_snd]
  exact (Category.comp_id _).symm

theorem deltaBase_res {P : InverseDiagram 𝒩 (𝟙_ C)} (g : P ⟶ delta X 𝒩) {a b : T ⟶ P.total}
    {m : T ⟶ 𝒩.N} (h : P.Res a m b) : b ≫ deltaBase g = a ≫ deltaBase g := by
  have k : b ≫ (g.arrow : P.total ⟶ 𝒩.N ⊗ X) =
      lift m ((a ≫ (g.arrow : P.total ⟶ 𝒩.N ⊗ X)) ≫ snd _ _) :=
    ((constant_res (toUnit X) _ _ _).mp (g.natural h)).2
  rw [deltaBase, ← Category.assoc, k, lift_snd, Category.assoc]

/-- The generic restriction. -/
theorem generic_res (P : InverseDiagram 𝒩 X) : P.Res ((𝒩.below P.stage).arrow ≫ fst _ _)
    ((𝒩.below P.stage).arrow ≫ snd _ _) P.restrict :=
  ⟨𝟙 _, by rw [Category.id_comp, ← comp_lift, lift_fst_snd, Category.comp_id],
    Category.id_comp _⟩

/-- An object of the slice over `ΔX` as a diagram over `X`. -/
def ofSliceObj (P : Over (delta X 𝒩)) : InverseDiagram 𝒩 X where
  total := P.left.total
  stage := P.left.stage
  base := deltaBase P.hom
  restrict := P.left.restrict
  restrict_stage := P.left.restrict_stage
  restrict_base := by
    rw [deltaBase_res P.hom (generic_res P.left), Category.assoc]
  restrict_self := P.left.restrict_self
  restrict_trans := P.left.restrict_trans

variable (X 𝒩) in
/-- The inverse functor. -/
def ofSlice : Over (delta X 𝒩) ⥤ InverseDiagram 𝒩 X where
  obj P := ofSliceObj P
  map {P Q} f := ⟨f.left.arrow, f.left.stage, by
    have h : f.left.arrow ≫ (Q.hom.arrow : Q.left.total ⟶ 𝒩.N ⊗ X) = P.hom.arrow :=
      congrArg Hom.arrow (Over.w f)
    change f.left.arrow ≫ (Q.hom.arrow : Q.left.total ⟶ 𝒩.N ⊗ X) ≫ snd _ _ = P.hom.arrow ≫ _
    rw [← Category.assoc, h], f.left.natural⟩
  map_id P := hom_ext rfl
  map_comp f g := hom_ext rfl

theorem res_comp_id {P : InverseDiagram 𝒩 X} {a b : T ⟶ P.total} {m : T ⟶ 𝒩.N}
    (h : P.Res a m b) : P.Res (a ≫ 𝟙 P.total) m (b ≫ 𝟙 P.total) := by
  rw [Category.comp_id, Category.comp_id]
  exact h

/-- The unit of the equivalence. -/
def sliceUnit (A : InverseDiagram 𝒩 X) : A ≅ ofSliceObj ((toSlice X 𝒩).obj A) :=
  isoOfArrow ⟨𝟙 A.total, Category.id_comp _, (Category.id_comp _).trans (lift_snd _ _),
      fun _ _ _ _ h => by
        rw [Category.comp_id, Category.comp_id]
        exact h⟩ (𝟙 A.total) (Category.comp_id _) (Category.comp_id _)

/-- The counit of the equivalence. -/
def sliceCounit (P : Over (delta X 𝒩)) : (toSlice X 𝒩).obj (ofSliceObj P) ≅ P :=
  Over.isoMk (isoOfArrow (A := forgetBase (ofSliceObj P)) (B := P.left)
    ⟨𝟙 P.left.total, Category.id_comp _, toUnit_unique _ _, fun _ _ _ _ h =>
      res_comp_id (P := P.left) h⟩ (𝟙 P.left.total) (Category.comp_id _) (Category.comp_id _))
    (hom_ext ((Category.id_comp _).trans (delta_arrow P.hom)))

variable (X 𝒩) in
/-- **Inverse diagrams over `X` are the slice of `Seq(E)` over the constant diagram `ΔX`.** -/
def sliceEquivalence : InverseDiagram 𝒩 X ≌ Over (delta X 𝒩) :=
  CategoryTheory.Equivalence.mk (toSlice X 𝒩) (ofSlice X 𝒩)
    (NatIso.ofComponents sliceUnit fun _ =>
      hom_ext ((Category.comp_id _).trans (Category.id_comp _).symm))
    (NatIso.ofComponents sliceCounit fun _ =>
      Over.OverMorphism.ext (hom_ext ((Category.comp_id _).trans (Category.id_comp _).symm)))

end Slices

/-! ## Substitution in the base -/

section BaseChange

variable (u : X' ⟶ X)

/-- Restriction in a pullback along the base. -/
def BaseChangeRes (A : InverseDiagram 𝒩 X) ⦃T : C⦄ (w : T ⟶ pullback A.base u) (m : T ⟶ 𝒩.N)
    (w' : T ⟶ pullback A.base u) : Prop :=
  A.Res (w ≫ pullback.fst _ _) m (w' ≫ pullback.fst _ _) ∧
    w' ≫ pullback.snd _ _ = w ≫ pullback.snd _ _

theorem isRestriction_baseChange (A : InverseDiagram 𝒩 X) : IsRestriction (pullback A.base u)
    (pullback.fst _ _ ≫ A.stage) (pullback.snd _ _) (BaseChangeRes u A) where
  comp S T e w w' m h := by
    refine ⟨?_, ?_⟩
    · rw [Category.assoc, Category.assoc]
      exact h.1.comp e
    · rw [Category.assoc, Category.assoc, h.2]
  ex T w m h := by
    obtain ⟨a, ha⟩ := exists_res (A := A) (a := w ≫ pullback.fst _ _) (m := m)
      (by rwa [Category.assoc])
    refine ⟨pullback.lift a (w ≫ pullback.snd _ _) ?_, ?_, ?_⟩
    · rw [ha.base, Category.assoc, Category.assoc, pullback.condition]
    · rwa [pullback.lift_fst]
    · rw [pullback.lift_snd]
  unique T a b c m h h' := pullback.hom_ext (h.1.unique h'.1) (h.2.trans h'.2.symm)
  le T a b m h := by
    rw [← Category.assoc]
    exact h.1.le
  stage T a b m h := by
    rw [← Category.assoc]
    exact h.1.stage
  base T a b m h := h.2
  refl T a := by
    refine ⟨?_, rfl⟩
    rw [← Category.assoc]
    exact Res.refl _
  trans T a b c m k h h' := ⟨h.1.trans h'.1, h'.2.trans h.2⟩

/-- **Substitution in the base**: the pullback of every stage along `u : X' → X`. -/
def baseChange (A : InverseDiagram 𝒩 X) : InverseDiagram 𝒩 X' :=
  ofRelation (isRestriction_baseChange u A)

variable {A B Z : InverseDiagram 𝒩 X}

variable (A) in
/-- The projection `u*A → A`. -/
def baseProj : (baseChange u A).total ⟶ A.total := pullback.fst A.base u

theorem baseChange_res (w : T ⟶ (baseChange u A).total) (m : T ⟶ 𝒩.N)
    (w' : T ⟶ (baseChange u A).total) : (baseChange u A).Res w m w' ↔
      A.Res (w ≫ baseProj u A) m (w' ≫ baseProj u A) ∧
        w' ≫ (baseChange u A).base = w ≫ (baseChange u A).base :=
  ofRelation_res (isRestriction_baseChange u A) w m w'

@[reassoc] theorem baseProj_stage : baseProj u A ≫ A.stage = (baseChange u A).stage := rfl

@[reassoc] theorem baseProj_base : baseProj u A ≫ A.base = (baseChange u A).base ≫ u :=
  pullback.condition

theorem baseChange_hom_ext {w w' : T ⟶ (baseChange u A).total}
    (h₁ : w ≫ baseProj u A = w' ≫ baseProj u A)
    (h₂ : w ≫ (baseChange u A).base = w' ≫ (baseChange u A).base) : w = w' :=
  pullback.hom_ext h₁ h₂

/-- The elements of `u*A` over `x'` are the elements of `A` over `u x'`. -/
def baseLift (a : T ⟶ A.total) (x : T ⟶ X') (h : a ≫ A.base = x ≫ u) :
    T ⟶ (baseChange u A).total := pullback.lift a x h

@[reassoc (attr := simp)] theorem baseLift_proj (a : T ⟶ A.total) (x : T ⟶ X') (h) :
    baseLift u a x h ≫ baseProj u A = a := pullback.lift_fst _ _ _

@[reassoc (attr := simp)] theorem baseLift_base (a : T ⟶ A.total) (x : T ⟶ X') (h) :
    baseLift u a x h ≫ (baseChange u A).base = x := pullback.lift_snd _ _ _

@[simp] theorem baseLift_stage (a : T ⟶ A.total) (x : T ⟶ X') (h) :
    baseLift u a x h ≫ (baseChange u A).stage = a ≫ A.stage := by
  rw [← baseProj_stage, baseLift_proj_assoc]

/-- A morphism into `u*A` from an arrow into `A` over `u`. -/
def toBaseChange {P : InverseDiagram 𝒩 X'} (k : P.total ⟶ A.total) (hs : k ≫ A.stage = P.stage)
    (hb : k ≫ A.base = P.base ≫ u)
    (hr : ∀ ⦃T : C⦄ {a b : T ⟶ P.total} {m : T ⟶ 𝒩.N}, P.Res a m b →
      A.Res (a ≫ k) m (b ≫ k)) : P ⟶ baseChange u A where
  arrow := baseLift u k P.base hb
  stage := by rw [baseLift_stage, hs]
  base := baseLift_base _ _ _ _
  natural T a b m h := by
    rw [baseChange_res, Category.assoc, Category.assoc, Category.assoc, Category.assoc,
      baseLift_proj, baseLift_base]
    exact ⟨hr h, h.base⟩

theorem toBaseChange_proj {P : InverseDiagram 𝒩 X'} (k : P.total ⟶ A.total) (hs hb hr) :
    (toBaseChange (P := P) u k hs hb hr).arrow ≫ baseProj u A = k := baseLift_proj _ _ _ _

theorem baseProj_res {a b : T ⟶ (baseChange u A).total} {m : T ⟶ 𝒩.N}
    (h : (baseChange u A).Res a m b) : A.Res (a ≫ baseProj u A) m (b ≫ baseProj u A) :=
  ((baseChange_res u a m b).mp h).1

theorem hom_ext_proj {P : InverseDiagram 𝒩 X'} {f g : P ⟶ baseChange u A}
    (h : f.arrow ≫ baseProj u A = g.arrow ≫ baseProj u A) : f = g :=
  hom_ext (baseChange_hom_ext u h (f.base.trans g.base.symm))

/-- Substitution on morphisms. -/
def baseChangeMap (f : A ⟶ B) : baseChange u A ⟶ baseChange u B :=
  toBaseChange u (baseProj u A ≫ f.arrow) (by rw [Category.assoc, f.stage, baseProj_stage])
    (by rw [Category.assoc, f.base, baseProj_base]) fun _ _ _ _ h => by
      rw [← Category.assoc, ← Category.assoc]
      exact f.natural (baseProj_res u h)

@[reassoc] theorem baseChangeMap_proj (f : A ⟶ B) :
    (baseChangeMap u f).arrow ≫ baseProj u B = baseProj u A ≫ f.arrow :=
  toBaseChange_proj _ _ _ _ _

variable (𝒩) in
/-- **Substitution is a functor** `u* : Seq(E)/ΔX → Seq(E)/ΔX'`. -/
def baseChangeFunctor : InverseDiagram 𝒩 X ⥤ InverseDiagram 𝒩 X' where
  obj A := baseChange u A
  map f := baseChangeMap u f
  map_id A := hom_ext_proj u (by
    rw [baseChangeMap_proj, id_arrow, id_arrow]
    exact (Category.comp_id _).trans (Category.id_comp _).symm)
  map_comp f g := hom_ext_proj u (by
    rw [baseChangeMap_proj, comp_arrow, comp_arrow, Category.assoc, baseChangeMap_proj,
      baseChangeMap_proj_assoc])

/-- The comparison `u*A × u*B → u*(A × B)`. -/
def baseChangeProd (A B : InverseDiagram 𝒩 X) :
    baseChange u A ⊗ baseChange u B ⟶ baseChange u (A ⊗ B) :=
  toBaseChange u (pair ((fst (baseChange u A) (baseChange u B)).arrow ≫ baseProj u A)
      ((snd (baseChange u A) (baseChange u B)).arrow ≫ baseProj u B)
      (by rw [Category.assoc, Category.assoc, baseProj_stage, baseProj_stage, Hom.stage,
        Hom.stage])
      (by rw [Category.assoc, Category.assoc, baseProj_base, baseProj_base, ← Category.assoc,
        ← Category.assoc, Hom.base, Hom.base]))
    (by rw [pair_stage, Category.assoc, baseProj_stage, Hom.stage])
    (by rw [pair_base, Category.assoc, baseProj_base, ← Category.assoc, Hom.base])
    fun T a b m h => by
      rw [prod_res]
      simp only [Category.assoc, pair_fst, pair_snd]
      rw [← Category.assoc, ← Category.assoc, ← Category.assoc, ← Category.assoc]
      exact ⟨baseProj_res u (Hom.natural (fst (baseChange u A) (baseChange u B)) h),
        baseProj_res u (Hom.natural (snd (baseChange u A) (baseChange u B)) h)⟩

theorem baseChangeProd_proj (A B : InverseDiagram 𝒩 X) (w : T ⟶ _) :
    (w ≫ (baseChangeProd u A B).arrow) ≫ baseProj u (A ⊗ B) =
      pair ((w ≫ Hom.arrow (fst (baseChange u A) (baseChange u B))) ≫ baseProj u A)
        ((w ≫ Hom.arrow (snd (baseChange u A) (baseChange u B))) ≫ baseProj u B)
        (by rw [Category.assoc (w ≫ _), baseProj_stage, Category.assoc (w ≫ _), baseProj_stage,
          fst_stage, snd_stage])
        (by rw [Category.assoc (w ≫ _), baseProj_base, Category.assoc (w ≫ _), baseProj_base,
          ← Category.assoc, ← Category.assoc, fst_base, snd_base]) := by
  rw [Category.assoc, baseChangeProd, toBaseChange_proj, comp_pair]
  apply prod_hom_ext
  · rw [pair_fst, pair_fst, Category.assoc]
  · rw [pair_snd, pair_snd, Category.assoc]

/-! ### Substitution and the later functor -/

variable [HasFiniteCoproducts C]

variable (A) in
/-- The arrow `▷(u*A) → ▷A` over `u`, on total objects. -/
def laterProj : (later ρ (baseChange u A)).total ⟶ (later ρ A).total :=
  (coprod.map u (baseProj u A) : X' ⨿ (baseChange u A).total ⟶ X ⨿ A.total)

@[reassoc] theorem laterZero_proj : laterZero ρ (baseChange u A) ≫ laterProj ρ u A =
    u ≫ laterZero ρ A := coprod.inl_map _ _

@[reassoc] theorem laterSucc_proj : laterSucc ρ (baseChange u A) ≫ laterProj ρ u A =
    baseProj u A ≫ laterSucc ρ A := coprod.inr_map _ _

theorem zero_stage (B : InverseDiagram 𝒩 X) :
    laterZero ρ B ≫ (later ρ B).stage = 𝒩.zeroAt X := by
  have h := laterZero_stage ρ (A := B) (𝟙 X)
  rwa [Category.id_comp] at h

theorem succ_stage (B : InverseDiagram 𝒩 X) :
    laterSucc ρ B ≫ (later ρ B).stage = B.stage ≫ 𝒩.succ := by
  have h := laterSucc_stage ρ (A := B) (𝟙 B.total)
  rwa [Category.id_comp, Category.id_comp] at h

theorem zero_base (B : InverseDiagram 𝒩 X) : laterZero ρ B ≫ (later ρ B).base = 𝟙 X := by
  have h := laterZero_base ρ (A := B) (𝟙 X)
  rwa [Category.id_comp] at h

theorem succ_base (B : InverseDiagram 𝒩 X) :
    laterSucc ρ B ≫ (later ρ B).base = B.base := by
  have h := laterSucc_base ρ (A := B) (𝟙 B.total)
  rwa [Category.id_comp, Category.id_comp] at h

@[reassoc] theorem laterProj_stage :
    laterProj ρ u A ≫ (later ρ A).stage = (later ρ (baseChange u A)).stage := by
  refine (later_isDisjointUnion ρ (baseChange u A)).hom_ext ?_ ?_
  · rw [laterZero_proj_assoc, zero_stage, zero_stage, 𝒩.comp_zeroAt]
  · rw [laterSucc_proj_assoc, succ_stage, succ_stage, baseProj_stage_assoc]

@[reassoc] theorem laterProj_base :
    laterProj ρ u A ≫ (later ρ A).base = (later ρ (baseChange u A)).base ≫ u := by
  refine (later_isDisjointUnion ρ (baseChange u A)).hom_ext ?_ ?_
  · rw [laterZero_proj_assoc, zero_base, Category.comp_id, ← Category.assoc, zero_base,
      Category.id_comp]
  · rw [laterSucc_proj_assoc, succ_base, ← Category.assoc, succ_base, baseProj_base]

theorem laterProj_res {w w' : T ⟶ (later ρ (baseChange u A)).total} {m : T ⟶ 𝒩.N}
    (h : (later ρ (baseChange u A)).Res w m w') :
    (later ρ A).Res (w ≫ laterProj ρ u A) m (w' ≫ laterProj ρ u A) := by
  have hs : (w' ≫ laterProj ρ u A) ≫ (later ρ A).stage = m := by
    rw [Category.assoc, laterProj_stage, h.stage]
  rw [← hs, ← factors_resLocus]
  refine 𝒩.cases_on ρ m (fun S e he => ?_) (fun S e k hk => ?_)
  · rw [comp_lift, factors_resLocus, Category.assoc e, hs, he]
    have hz := h.comp e
    rw [he] at hz
    have k := later_res_zero ρ (e ≫ w ≫ laterProj ρ u A)
    have e₁ : e ≫ w' ≫ laterProj ρ u A =
        ((e ≫ w ≫ laterProj ρ u A) ≫ (later ρ A).base) ≫ laterZero ρ A := by
      rw [← Category.assoc, hz.unique (later_res_zero ρ (e ≫ w)), Category.assoc, laterZero_proj]
      simp only [Category.assoc, laterProj_base_assoc]
    rwa [e₁]
  · rw [comp_lift, factors_resLocus, Category.assoc e, hs, hk]
    have hz := h.comp e
    rw [hk] at hz
    have hle := hz.le
    obtain ⟨j, hj, -⟩ := 𝒩.exists_pred_of_succ_le hle
    obtain ⟨a, ha, -⟩ := later_succ ρ hj
    rw [ha] at hz
    obtain ⟨b, hb, hb'⟩ := later_res_succ ρ hz
    rw [← Category.assoc, ← Category.assoc, ha, hb', Category.assoc, laterSucc_proj,
      Category.assoc, laterSucc_proj, ← Category.assoc, ← Category.assoc]
    exact later_res_inr ρ (baseProj_res u hb)

variable (A) in
/-- The comparison `▷(u*A) → u*(▷A)`. -/
def laterBaseChangeHom : later ρ (baseChange u A) ⟶ baseChange u (later ρ A) :=
  toBaseChange u (laterProj ρ u A) (laterProj_stage ρ u) (laterProj_base ρ u)
    fun _ _ _ _ h => laterProj_res ρ u h

theorem laterBaseChangeHom_proj (w : T ⟶ (later ρ (baseChange u A)).total) :
    (w ≫ (laterBaseChangeHom ρ u A).arrow) ≫ baseProj u (later ρ A) = w ≫ laterProj ρ u A := by
  rw [Category.assoc, laterBaseChangeHom, toBaseChange_proj]

theorem exists_laterProj (w : T ⟶ (later ρ A).total) (x : T ⟶ X')
    (h : w ≫ (later ρ A).base = x ≫ u) : ∃ v : T ⟶ (later ρ (baseChange u A)).total,
      v ≫ laterProj ρ u A = w ∧ v ≫ (later ρ (baseChange u A)).base = x := by
  obtain ⟨v, h₁, h₂⟩ := (later_isDisjointUnion ρ A).exists_cases
    (D := (later ρ (baseChange u A)).total) w
    (P₁ := fun S e b => b ≫ laterProj ρ u A = e ≫ w ∧
      b ≫ (later ρ (baseChange u A)).base = e ≫ x)
    (P₂ := fun S e b => b ≫ laterProj ρ u A = e ≫ w ∧
      b ≫ (later ρ (baseChange u A)).base = e ≫ x)
    (fun S S' e d b h => ⟨by rw [Category.assoc, h.1, Category.assoc],
      by rw [Category.assoc, h.2, Category.assoc]⟩)
    (fun S S' e d b h => ⟨by rw [Category.assoc, h.1, Category.assoc],
      by rw [Category.assoc, h.2, Category.assoc]⟩)
    (fun S e y hy => by
      refine ⟨(e ≫ x) ≫ laterZero ρ (baseChange u A), ?_, laterZero_base ρ _⟩
      have hb : y = (e ≫ x) ≫ u := by
        rw [← laterZero_base ρ (A := A) y, ← hy, Category.assoc, h, Category.assoc]
      rw [Category.assoc, laterZero_proj, ← Category.assoc, ← hb, hy])
    (fun S e a ha => by
      have hb : a ≫ A.base = (e ≫ x) ≫ u := by
        rw [← laterSucc_base ρ a, ← ha, Category.assoc, h, Category.assoc]
      refine ⟨baseLift u a (e ≫ x) hb ≫ laterSucc ρ (baseChange u A), ?_, ?_⟩
      · rw [Category.assoc, laterSucc_proj, baseLift_proj_assoc, ha]
      · rw [laterSucc_base, baseLift_base])
  refine ⟨v, ?_, ?_⟩
  · refine (later_isDisjointUnion ρ A).hom_ext_cases w (fun S e y hy => ?_) (fun S e a ha => ?_)
    · rw [← Category.assoc, (h₁ e y hy).1]
    · rw [← Category.assoc, (h₂ e a ha).1]
  · refine (later_isDisjointUnion ρ A).hom_ext_cases w (fun S e y hy => ?_) (fun S e a ha => ?_)
    · rw [← Category.assoc, (h₁ e y hy).2]
    · rw [← Category.assoc, (h₂ e a ha).2]

theorem laterProj_ext {v v' : T ⟶ (later ρ (baseChange u A)).total}
    (h₁ : v ≫ laterProj ρ u A = v' ≫ laterProj ρ u A)
    (h₂ : v ≫ (later ρ (baseChange u A)).base = v' ≫ (later ρ (baseChange u A)).base) :
    v = v' := by
  have hs : v ≫ (later ρ (baseChange u A)).stage = v' ≫ (later ρ (baseChange u A)).stage := by
    rw [← laterProj_stage, ← Category.assoc, h₁, Category.assoc]
  refine 𝒩.hom_ext_on ρ (v ≫ (later ρ (baseChange u A)).stage) (fun S e he => ?_)
    (fun S e k hk => ?_)
  · rw [← Category.assoc] at he
    have he' : (e ≫ v') ≫ (later ρ (baseChange u A)).stage = 𝒩.zeroAt S := by
      rw [Category.assoc, ← hs, ← Category.assoc, he]
    rw [later_zero ρ he, later_zero ρ he', Category.assoc e v, h₂, ← Category.assoc e v']
  · obtain ⟨c, hc, -⟩ := later_succ ρ (w := e ≫ v) ((Category.assoc _ _ _).trans hk)
    obtain ⟨c', hc', -⟩ := later_succ ρ (w := e ≫ v') (n := k) (by
      rw [Category.assoc, ← hs, hk])
    rw [hc, hc']
    congr 1
    refine baseChange_hom_ext u ?_ ?_
    · apply (cancel_mono (laterSucc ρ A)).mp
      rw [Category.assoc, Category.assoc, ← laterSucc_proj, ← Category.assoc, ← Category.assoc,
        ← hc, ← hc', Category.assoc, Category.assoc, h₁]
    · rw [← laterSucc_base ρ c, ← laterSucc_base ρ c', ← hc, ← hc', Category.assoc, h₂,
        Category.assoc]

variable (A) in
theorem exists_laterBaseChange_inv : ∃ g : (baseChange u (later ρ A)).total ⟶
    (later ρ (baseChange u A)).total, (laterBaseChangeHom ρ u A).arrow ≫ g = 𝟙 _ ∧
      g ≫ (laterBaseChangeHom ρ u A).arrow = 𝟙 _ := by
  obtain ⟨g, h₁, h₂⟩ := exists_laterProj ρ u (baseProj u (later ρ A))
    (baseChange u (later ρ A)).base (baseProj_base u)
  have k := laterBaseChangeHom_proj ρ u (A := A) (𝟙 _)
  rw [Category.id_comp, Category.id_comp] at k
  refine ⟨g, laterProj_ext ρ u ?_ ?_, baseChange_hom_ext u ?_ ?_⟩
  · rw [Category.assoc, h₁, k, Category.id_comp]
  · rw [Category.assoc, h₂, Hom.base, Category.id_comp]
  · rw [Category.assoc, k, h₁, Category.id_comp]
  · rw [Category.assoc, Hom.base, h₂, Category.id_comp]

variable (A) in
/-- **Substitution commutes with the later functor**: `▷(u*A) ≅ u*(▷A)`. -/
def laterBaseChange : later ρ (baseChange u A) ≅ baseChange u (later ρ A) :=
  isoOfArrow (laterBaseChangeHom ρ u A) (exists_laterBaseChange_inv ρ u A).choose
    (exists_laterBaseChange_inv ρ u A).choose_spec.1
    (exists_laterBaseChange_inv ρ u A).choose_spec.2

/-- `next` over `u`. -/
theorem next_proj (a : T ⟶ (baseChange u A).total) :
    (a ≫ (next ρ (baseChange u A)).arrow) ≫ laterProj ρ u A =
      (a ≫ baseProj u A) ≫ (next ρ A).arrow := by
  have h₁ := laterProj_res ρ u (next_res ρ a)
  have h₂ := next_res ρ (a ≫ baseProj u A)
  rw [Category.assoc, laterSucc_proj, ← Category.assoc] at h₁
  have e : (a ≫ baseProj u A) ≫ A.stage = a ≫ (baseChange u A).stage := by
    rw [Category.assoc, baseProj_stage]
  rw [e] at h₂
  exact h₁.unique h₂

/-- **Substitution commutes with the pointing.** -/
theorem next_baseChange : next ρ (baseChange u A) ≫ (laterBaseChange ρ u A).hom =
    baseChangeMap u (next ρ A) := by
  apply hom_ext_proj u
  have k₁ := laterBaseChangeHom_proj ρ u (next ρ (baseChange u A)).arrow
  have k₂ := next_proj ρ u (𝟙 (baseChange u A).total)
  rw [Category.id_comp, Category.id_comp] at k₂
  exact k₁.trans (k₂.trans (baseChangeMap_proj u (next ρ A)).symm)

/-! ### Substitution and guarded fixed points -/

/-- The guarded equation `u*h : u*Z × ▷(u*A) → u*A`. -/
def equationBaseChange (h : Z ⊗ later ρ A ⟶ A) :
    baseChange u Z ⊗ later ρ (baseChange u A) ⟶ baseChange u A :=
  (baseChange u Z ◁ (laterBaseChange ρ u A).hom) ≫ baseChangeProd u Z (later ρ A) ≫
    baseChangeMap u h

/-- **Guarded fixed points commute with substitution in the base**: `u*(h♯) = (u*h)♯`. -/
theorem baseChange_sharp (h : Z ⊗ later ρ A ⟶ A) :
    baseChangeMap u (sharp ρ h) = sharp ρ (equationBaseChange ρ u h) := by
  refine eq_sharp (hom_ext_proj u ?_)
  let g := baseChangeMap u (sharp ρ h)
  have hg : g.arrow ≫ baseProj u A = baseProj u Z ≫ (sharp ρ h).arrow := baseChangeMap_proj u _
  let w : baseChange u Z ⟶ baseChange u Z ⊗ baseChange u (later ρ A) :=
    lift (𝟙 _) (g ≫ next ρ _) ≫ (baseChange u Z ◁ (laterBaseChange ρ u A).hom)
  have hw₁ : w.arrow ≫ Hom.arrow (fst (baseChange u Z) (baseChange u (later ρ A))) = 𝟙 _ := by
    have k : w ≫ fst _ _ = 𝟙 _ := by simp only [w, lift_whiskerLeft, lift_fst]
    exact congrArg Hom.arrow k
  have hw₂ : (w.arrow ≫ Hom.arrow (snd (baseChange u Z) (baseChange u (later ρ A)))) ≫
      baseProj u (later ρ A) =
      (baseProj u Z ≫ (sharp ρ h).arrow) ≫ (next ρ A).arrow := by
    have k : w ≫ snd _ _ = (g ≫ next ρ _) ≫ (laterBaseChange ρ u A).hom := by
      simp only [w, lift_whiskerLeft, lift_snd]
    rw [← comp_arrow, k, ← hg]
    exact (laterBaseChangeHom_proj ρ u _).trans (next_proj ρ u g.arrow)
  change ((lift (𝟙 _) (g ≫ next ρ _) ≫ (baseChange u Z ◁ (laterBaseChange ρ u A).hom) ≫
    baseChangeProd u Z (later ρ A) ≫ baseChangeMap u h).arrow) ≫ baseProj u A =
      g.arrow ≫ baseProj u A
  have e : lift (𝟙 _) (g ≫ next ρ _) ≫ (baseChange u Z ◁ (laterBaseChange ρ u A).hom) ≫
      baseChangeProd u Z (later ρ A) ≫ baseChangeMap u h =
        (w ≫ baseChangeProd u Z (later ρ A)) ≫ baseChangeMap u h := by
    simp only [w, Category.assoc]
  rw [e, comp_arrow, Category.assoc, baseChangeMap_proj, ← Category.assoc, comp_arrow,
    baseChangeProd_proj, hg, sharp_apply]
  refine congrArg (· ≫ h.arrow) (prod_hom_ext ?_ ?_)
  · rw [pair_fst, pair_fst, hw₁, Category.id_comp]
  · rw [pair_snd, pair_snd, hw₂]

end BaseChange

end InverseDiagram

end EffectiveDomainTheory
