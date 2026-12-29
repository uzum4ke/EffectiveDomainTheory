import EffectiveDomainTheory.PartialFunctions.Guarded.StagedAlgebras

/-!
# The shift of a staged computational algebra (§34.6)

Let `𝔸` be a staged algebra on an inverse diagram `A` over `X`.

* **`▷𝔸`** (`StagedAlgebra.later`) is the dependent product of the family `𝔸` along
  `(n, x) ↦ (n + 1, x)`: the order and the selected suprema of `▷A` are those of `𝔸` at the
  predecessor stage. Its restrictions are morphisms of algebras.
* **Stage zero is the terminal algebra** (`StagedAlgebra.laterZeroIso`), and **stage `n + 1` is the
  algebra `𝔸ₙ`** (`StagedAlgebra.laterSuccIso`), as families of algebras over `X` and `N × X`.
* A morphism `f : A → B` of diagrams is stagewise a morphism of algebras when
  `StagedAlgebra.IsAlgebraHom` holds. Then `▷f` is one (`StagedAlgebra.isAlgebraHom_laterMap`), and
  `next : A → ▷A` is one (`StagedAlgebra.isAlgebraHom_next`). So `▷` is a pointed endofunctor of the
  category of internal sequences of computational algebras (`StagedAlgebraCat.shift`,
  `StagedAlgebraCat.pointing`).
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open IndexedLogic InternalLogic Slice InverseDiagram

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] [∀ S : C, MonoidalClosed (Over S)] [HasFiniteCoproducts C]
variable {Ω : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}
variable {S T X : C} {𝒩 : NumeralObject C}

namespace StagedAlgebra

variable {A B : InverseDiagram 𝒩 X} (𝔸 : StagedAlgebra ρ σ A) (𝔹 : StagedAlgebra ρ σ B)

/-! ## The algebra of `▷A` -/

/-- The components of `▷A` in the algebra `𝔸`. -/
def evalAt : (reindex (shiftMap X 𝒩)).obj (family (InverseDiagram.later ρ A)) ⟶
    𝔸.algebra.A.carrier := component ρ A ≫ 𝔸.iso.inv

theorem value_evalAt {V : Over (𝒩.N ⊗ X)}
    (x : (push (shiftMap X 𝒩)).obj V ⟶ family (InverseDiagram.later ρ A)) :
    value 𝔸.evalAt x ≫ 𝔸.iso.hom = value (component ρ A) x := by
  simp only [value, evalAt, Category.assoc, Iso.inv_hom_id, Category.comp_id]

theorem evalAt_isDependentProduct : IsDependentProduct 𝔸.evalAt where
  ex W h := by
    obtain ⟨x, hx⟩ := (later_isDependentProduct ρ A).ex (h ≫ 𝔸.iso.hom)
    refine ⟨x, ?_⟩
    rw [evalAt, ← Category.assoc, hx, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  uniq W x y h := by
    refine (later_isDependentProduct ρ A).uniq ((cancel_mono 𝔸.iso.inv).mp ?_)
    rw [Category.assoc, Category.assoc]
    exact h

/-- The order and the suprema of `▷A`: the dependent product along the shift of the index. -/
def laterAlgebra : (JSigma ρ σ (𝒩.N ⊗ X)).Algebra := productAlgebra 𝔸.evalAt_isDependentProduct

/-- `▷A` is carried by its stages. -/
def laterIso : 𝔸.laterAlgebra.A.carrier ≅ family (InverseDiagram.later ρ A) := Iso.refl _

variable {𝔸}

theorem later_relates {W : Over (𝒩.N ⊗ X)} (x y : W ⟶ family (InverseDiagram.later ρ A)) :
    𝔸.laterAlgebra.A.relates x y ↔ ∀ ⦃V : Over (𝒩.N ⊗ X)⦄ (g : (push (shiftMap X 𝒩)).obj V ⟶ W),
      𝔸.algebra.A.relates (value 𝔸.evalAt (g ≫ x)) (value 𝔸.evalAt (g ≫ y)) :=
  relates_productOrder 𝔸.evalAt x y

/-- Components commute with restriction. -/
theorem restr_value {V V₁ : Over (𝒩.N ⊗ X)} {c : V.left ⟶ V₁.left}
    {x : (push (shiftMap X 𝒩)).obj V₁ ⟶ 𝔸.laterAlgebra.A.carrier}
    {y : (push (shiftMap X 𝒩)).obj V ⟶ 𝔸.laterAlgebra.A.carrier}
    (h : Restr (W₁ := (push (shiftMap X 𝒩)).obj V₁) (W₂ := (push (shiftMap X 𝒩)).obj V)
      (InverseDiagram.later ρ A) 𝔸.laterIso x c y) :
    Restr A 𝔸.iso (value 𝔸.evalAt x) c (value 𝔸.evalAt y) := by
  have hx : x ≫ 𝔸.laterIso.hom = x := Category.comp_id x
  have hy : y ≫ 𝔸.laterIso.hom = y := Category.comp_id y
  have k : (InverseDiagram.later ρ A).Res (c ≫ (x ≫ 𝔸.laterIso.hom).left)
      ((V.hom ≫ shiftMap X 𝒩) ≫ fst _ _) (y ≫ 𝔸.laterIso.hom).left := h
  rw [hx, hy, shift_stage] at k
  have k' := component_res ρ k
  unfold Restr
  rw [value_evalAt, value_evalAt]
  exact k'

omit [(S : C) → MonoidalClosed (Over S)] [HasFiniteCoproducts C] in
/-- An element of `▷A` at a successor stage, restricted to a successor stage, has its components
at the predecessors. -/
theorem exists_pred {W₁ W₂ V : Over (𝒩.N ⊗ X)} {c : W₂.left ⟶ W₁.left}
    (hle : 𝒩.le.Factors (lift (W₂.hom ≫ fst _ _) (c ≫ W₁.hom ≫ fst _ _)))
    (g : (push (shiftMap X 𝒩)).obj V ⟶ W₂) :
    ∃ (V₁ : Over (𝒩.N ⊗ X)) (h : (push (shiftMap X 𝒩)).obj V₁ ⟶ W₁) (c' : V.left ⟶ V₁.left),
      c' ≫ h.left = g.left ≫ c := by
  have hg : g.left ≫ W₂.hom = V.hom ≫ shiftMap X 𝒩 := Over.w g
  have k := 𝒩.le_precomp hle g.left
  rw [← Category.assoc, hg, shift_stage] at k
  obtain ⟨l, hl, -⟩ := 𝒩.exists_pred_of_succ_le k
  have hl' : (g.left ≫ c) ≫ W₁.hom ≫ fst _ _ = l ≫ 𝒩.succ := (Category.assoc _ _ _).trans hl
  exact ⟨_, succElt (g.left ≫ c) l hl', 𝟙 _, Category.id_comp _⟩

theorem later_mono {W₁ W₂ : Over (𝒩.N ⊗ X)} (c : W₂.left ⟶ W₁.left)
    {x x' : W₁ ⟶ 𝔸.laterAlgebra.A.carrier} {y y' : W₂ ⟶ 𝔸.laterAlgebra.A.carrier}
    (h : Restr (InverseDiagram.later ρ A) 𝔸.laterIso x c y)
    (h' : Restr (InverseDiagram.later ρ A) 𝔸.laterIso x' c y')
    (hx : 𝔸.laterAlgebra.A.relates x x') : 𝔸.laterAlgebra.A.relates y y' := by
  rw [later_relates] at hx ⊢
  intro V g
  obtain ⟨V₁, d, c', hc⟩ := exists_pred h.le g
  exact 𝔸.mono (restr_value (h.comp g d hc)) (restr_value (h'.comp g d hc)) (hx d)

/-- The components of a selected supremum of `▷A`: the supremum in `𝔸` of the components. -/
theorem value_laterSup {V W : Over (𝒩.N ⊗ X)} (g : (push (shiftMap X 𝒩)).obj V ⟶ W)
    (I : W ⟶ ((JSigma ρ σ _).obj 𝔸.laterAlgebra.A).carrier) :
    value 𝔸.evalAt (g ≫ I ≫ 𝔸.laterAlgebra.a.arrow) =
      ((ofS (g ≫ I) ≫ (admittedOmegaIso σ (shiftMap X 𝒩) 𝔸.laterAlgebra.A).hom.arrow) ≫
        ((JSigma ρ σ _).map (evalFunctor 𝔸.evalAt)).arrow) ≫ 𝔸.algebra.a.arrow := by
  refine (value_productSup 𝔸.evalAt_isDependentProduct g I).trans ?_
  simp only [componentSup, OmegaFunctor.arrow_comp, Category.assoc]
  rfl

theorem later_sup {W₁ W₂ : Over (𝒩.N ⊗ X)} (c : W₂.left ⟶ W₁.left)
    (I : W₁ ⟶ ((JSigma ρ σ _).obj 𝔸.laterAlgebra.A).carrier)
    {y z : W₂ ⟶ 𝔸.laterAlgebra.A.carrier}
    (h : Restr (InverseDiagram.later ρ A) 𝔸.laterIso (I ≫ 𝔸.laterAlgebra.a.arrow) c y)
    (hz : ∀ ⦃V : Over (𝒩.N ⊗ X)⦄ (e : V ⟶ W₂) ⦃V' : Over (𝒩.N ⊗ X)⦄ (d : V' ⟶ W₁)
      (c' : V.left ⟶ V'.left) (p : V' ⟶ 𝔸.laterAlgebra.A.carrier)
      (q : V ⟶ 𝔸.laterAlgebra.A.carrier), c' ≫ d.left = e.left ≫ c →
        (JSigma ρ σ _).Mem 𝔸.laterAlgebra.A p (d ≫ I) →
          Restr (InverseDiagram.later ρ A) 𝔸.laterIso p c' q →
            𝔸.laterAlgebra.A.relates q (e ≫ z)) : 𝔸.laterAlgebra.A.relates y z := by
  rw [later_relates]
  intro V g
  obtain ⟨V₁, g₁, c₁, hc₁⟩ := exists_pred h.le g
  have hr := restr_value (h.comp g g₁ hc₁)
  rw [value_laterSup] at hr
  refine 𝔸.sup_image (evalFunctor 𝔸.evalAt) hr fun U e U₁ d c' p q hc hp hpq => ?_
  -- the element of the ideal, and its restriction, in `▷A`
  have hp' := (mem_admittedOmegaIso 𝔸.laterAlgebra.A p (d ≫ ofS (g₁ ≫ I))).mp (by
    rw [Category.assoc]
    exact hp)
  rw [toS_comp, toS_ofS, ← Category.assoc] at hp'
  have hpq' : Restr A 𝔸.iso (value 𝔸.evalAt (toS p)) c' q := by
    rw [value_toS]
    exact hpq
  obtain ⟨r, hr'⟩ := exists_restr (A := InverseDiagram.later ρ A) (i := 𝔸.laterIso)
    (W₁ := (push (shiftMap X 𝒩)).obj U₁) (W₂ := (push (shiftMap X 𝒩)).obj U) (toS p) c' (by
      change 𝒩.le.Factors (lift ((U.hom ≫ shiftMap X 𝒩) ≫ fst _ _)
        (c' ≫ (U₁.hom ≫ shiftMap X 𝒩) ≫ fst _ _))
      rw [shift_stage, shift_stage, ← Category.assoc c', 𝒩.succ_le_succ_iff]
      exact hpq'.le) (by
      change c' ≫ (U₁.hom ≫ shiftMap X 𝒩) ≫ snd _ _ = (U.hom ≫ shiftMap X 𝒩) ≫ snd _ _
      rw [shift_base, shift_base]
      exact hpq'.base)
  obtain rfl : q = value 𝔸.evalAt r := hpq'.unique (restr_value hr')
  have k := hz ((push (shiftMap X 𝒩)).map e ≫ g) ((push (shiftMap X 𝒩)).map d ≫ g₁) c' (toS p) r (by
    change c' ≫ d.left ≫ g₁.left = (e.left ≫ g.left) ≫ c
    rw [← Category.assoc, hc, Category.assoc, Category.assoc]
    exact congrArg (e.left ≫ ·) hc₁) hp' hr'
  have k' := (later_relates _ _).mp k (𝟙 _)
  rwa [Category.id_comp, Category.id_comp, Category.assoc, value_comp] at k'

variable (𝔸)

/-- **The shift `▷𝔸` of an internal sequence of computational algebras is one.** -/
def later : StagedAlgebra ρ σ (InverseDiagram.later ρ A) :=
  ofElements 𝔸.laterAlgebra 𝔸.laterIso (fun _ _ c _ _ _ _ h h' hx => later_mono c h h' hx)
    (fun _ _ c I _ _ h hz => later_sup c I h hz)

@[simp] theorem later_algebra : 𝔸.later.algebra = 𝔸.laterAlgebra := rfl

/-! ## The stages of the shift -/

variable (X 𝒩) in
/-- The index `(0, x)`. -/
abbrev zeroMap : X ⟶ 𝒩.N ⊗ X := lift (𝒩.zeroAt X) (𝟙 X)

omit [∀ S : C, MonoidalClosed (Over S)] in
theorem later_zero_unique {W : Over X}
    (x y : W ⟶ (reindex (zeroMap X 𝒩)).obj (family (InverseDiagram.later ρ A))) : x = y := by
  have hx : ∀ z : W ⟶ (reindex (zeroMap X 𝒩)).obj (family (InverseDiagram.later ρ A)),
      (toS z).left = W.hom ≫ laterZero ρ A := by
    intro z
    have hs : (toS z).left ≫ (InverseDiagram.later ρ A).stage = 𝒩.zeroAt W.left := by
      rw [family_stage]
      change (W.hom ≫ zeroMap X 𝒩) ≫ fst _ _ = _
      rw [Category.assoc, lift_fst, 𝒩.comp_zeroAt]
    have hb : (toS z).left ≫ (InverseDiagram.later ρ A).base = W.hom := by
      rw [family_base]
      change (W.hom ≫ zeroMap X 𝒩) ≫ snd _ _ = _
      rw [Category.assoc, lift_snd, Category.comp_id]
    rw [InverseDiagram.later_zero ρ hs, hb]
  exact toS_injective (Over.OverMorphism.ext ((hx x).trans (hx y).symm))

/-- The carrier of stage zero of `▷𝔸` is the terminal object of the slice over `X`. -/
def laterZeroCarrier : (reindex (zeroMap X 𝒩)).obj 𝔸.laterAlgebra.A.carrier ≅ 𝟙_ (Over X) where
  hom := toUnit _
  inv := ofS (toFamily (A := InverseDiagram.later ρ A)
    (W := (push (zeroMap X 𝒩)).obj (𝟙_ (Over X))) (laterZero ρ A)
    (by
      change laterZero ρ A ≫ _ = (𝟙 X ≫ zeroMap X 𝒩) ≫ fst _ _
      rw [Category.id_comp, lift_fst, zero_stage])
    (by
      change laterZero ρ A ≫ _ = (𝟙 X ≫ zeroMap X 𝒩) ≫ snd _ _
      rw [Category.id_comp, lift_snd, zero_base]))
  hom_inv_id := later_zero_unique _ _
  inv_hom_id := toUnit_unique _ _

/-- **The shift replaces stage zero by the terminal algebra**: the algebra of `▷𝔸` at stage zero is
the terminal computational algebra of the slice over `X`. -/
def laterZeroIso : algebraObj (zeroMap X 𝒩) 𝔸.later.algebra ≅ (JSigma ρ σ X).terminalAlgebra :=
  (JSigma ρ σ X).algebraIsoOfIso (omegaIso (P := omegaObj (zeroMap X 𝒩) 𝔸.laterAlgebra.A)
    (Q := ((JSigma ρ σ X).terminalAlgebra).A) 𝔸.laterZeroCarrier fun W x y => by
      obtain rfl : x = y := later_zero_unique x y
      exact ⟨fun _ => OmegaCat.refl _ _, fun _ => OmegaCat.refl _ _⟩)

/-- The element of `▷A` at stage `n + 1` of the generic element of `𝔸` at stage `n`. -/
def succPoint : (push (shiftMap X 𝒩)).obj 𝔸.algebra.A.carrier ⟶
    family (InverseDiagram.later ρ A) :=
  toFamily (A := InverseDiagram.later ρ A)
    (W := (push (shiftMap X 𝒩)).obj 𝔸.algebra.A.carrier) (𝔸.iso.hom.left ≫ laterSucc ρ A)
    (by
      change _ = (𝔸.algebra.A.carrier.hom ≫ shiftMap X 𝒩) ≫ fst _ _
      rw [laterSucc_stage, shift_stage, family_stage])
    (by
      change _ = (𝔸.algebra.A.carrier.hom ≫ shiftMap X 𝒩) ≫ snd _ _
      rw [laterSucc_base, shift_base, family_base])

/-- The carrier of stage `n + 1` of `▷𝔸` is the carrier of `𝔸` at stage `n`. -/
def laterSuccCarrier :
    (reindex (shiftMap X 𝒩)).obj 𝔸.laterAlgebra.A.carrier ≅ 𝔸.algebra.A.carrier where
  hom := 𝔸.evalAt
  inv := ofS 𝔸.succPoint
  hom_inv_id := by
    apply toS_injective
    rw [toS_comp, toS_ofS]
    apply Over.OverMorphism.ext
    refine Eq.trans ?_ (component_spec ρ (A := A))
    change (component ρ A ≫ 𝔸.iso.inv).left ≫ 𝔸.iso.hom.left ≫ laterSucc ρ A = _
    rw [← Category.assoc, ← Over.comp_left, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  inv_hom_id := by
    refine (cancel_mono 𝔸.iso.hom).mp ?_
    refine (𝔸.value_evalAt 𝔸.succPoint).trans ?_
    rw [Category.id_comp]
    exact component_ext ρ (component_left ρ 𝔸.succPoint)

/-- **The algebra of `▷𝔸` at stage `n + 1` is the algebra of `𝔸` at stage `n`.** -/
def laterSuccIso : algebraObj (shiftMap X 𝒩) 𝔸.later.algebra ≅ 𝔸.algebra :=
  (JSigma ρ σ (𝒩.N ⊗ X)).algebraIsoOfIso
    (omegaIso (P := omegaObj (shiftMap X 𝒩) 𝔸.laterAlgebra.A) (Q := 𝔸.algebra.A)
      𝔸.laterSuccCarrier fun W x y => ⟨fun h => by
        rw [relates_omegaObj, later_relates]
        intro V g
        have hg : g.left ≫ W.hom = V.hom := (cancel_mono (shiftMap X 𝒩)).mp (by
          rw [Category.assoc]
          exact Over.w g)
        obtain ⟨g', hg'⟩ : ∃ g' : V ⟶ W, (push (shiftMap X 𝒩)).map g' = g :=
          ⟨Over.homMk g.left hg, Over.OverMorphism.ext rfl⟩
        rw [← hg', value_comp, value_comp, value_toS, value_toS]
        exact 𝔸.algebra.A.reindex _ h, fun h => (evalFunctor 𝔸.evalAt).map_rel h⟩)

theorem laterSuccIso_hom_arrow : 𝔸.laterSuccIso.hom.f.arrow = 𝔸.evalAt := rfl

/-! ## Morphisms of staged algebras -/

omit [HasFiniteCoproducts C] in
/-- A morphism of diagrams which is stagewise a morphism of algebras. -/
def IsAlgebraHom (f : A ⟶ B) : Prop :=
  ∃ h : 𝔸.algebra ⟶ 𝔹.algebra, h.f.arrow = 𝔸.iso.hom ≫ familyMap f ≫ 𝔹.iso.inv

omit [HasFiniteCoproducts C] in
theorem isAlgebraHom_id : 𝔸.IsAlgebraHom 𝔸 (𝟙 A) := by
  refine ⟨𝟙 _, ?_⟩
  have e : familyMap (𝟙 A) = 𝟙 (family A) := Over.OverMorphism.ext rfl
  rw [e, Category.id_comp, Iso.hom_inv_id]
  rfl

variable {𝔸 𝔹}

omit [HasFiniteCoproducts C] in
theorem IsAlgebraHom.comp {D : InverseDiagram 𝒩 X} {𝔻 : StagedAlgebra ρ σ D} {f : A ⟶ B}
    {g : B ⟶ D} (hf : 𝔸.IsAlgebraHom 𝔹 f) (hg : 𝔹.IsAlgebraHom 𝔻 g) :
    𝔸.IsAlgebraHom 𝔻 (f ≫ g) := by
  obtain ⟨h, hh⟩ := hf
  obtain ⟨k, hk⟩ := hg
  refine ⟨h ≫ k, ?_⟩
  have e : familyMap (f ≫ g) = familyMap f ≫ familyMap g := Over.OverMorphism.ext rfl
  change h.f.arrow ≫ k.f.arrow = _
  rw [hh, hk, e]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

omit [∀ S : C, MonoidalClosed (Over S)] in
/-- The components of `▷f` are those of `f`. -/
theorem component_natural (f : A ⟶ B) :
    (reindex (shiftMap X 𝒩)).map (familyMap (laterMap ρ f)) ≫ component ρ B =
      component ρ A ≫ familyMap f := by
  apply component_ext ρ
  have e₁ := component_left ρ (toS ((reindex (shiftMap X 𝒩)).map (familyMap (laterMap ρ f))))
  rw [value_toS] at e₁
  have e₂ : toS ((reindex (shiftMap X 𝒩)).map (familyMap (laterMap ρ f))) =
      toS (𝟙 ((reindex (shiftMap X 𝒩)).obj (family (InverseDiagram.later ρ A)))) ≫
        familyMap (laterMap ρ f) := by
    rw [← toS_comp_map, Category.id_comp]
  rw [e₁, e₂, Over.comp_left, ← component_spec, Over.comp_left, Category.assoc, Category.assoc]
  exact congrArg ((component ρ A).left ≫ ·) (laterSucc_map ρ f)

/-- **`▷` preserves stagewise morphisms of algebras.** -/
theorem isAlgebraHom_laterMap {f : A ⟶ B} (hf : 𝔸.IsAlgebraHom 𝔹 f) :
    𝔸.later.IsAlgebraHom 𝔹.later (laterMap ρ f) := by
  obtain ⟨h, hh⟩ := hf
  let φ : algebraObj (shiftMap X 𝒩) 𝔸.laterAlgebra ⟶ 𝔹.algebra :=
    productEval 𝔸.evalAt_isDependentProduct ≫ h
  refine ⟨productTranspose 𝔹.evalAt_isDependentProduct φ, ?_⟩
  apply 𝔹.evalAt_isDependentProduct.uniq
  have k := congrArg (fun t => t.f.arrow)
    (productTranspose_eval 𝔹.evalAt_isDependentProduct φ)
  refine Eq.trans k ?_
  change 𝔸.evalAt ≫ h.f.arrow = _
  have e : 𝔸.later.iso.hom ≫ familyMap (laterMap ρ f) ≫ 𝔹.later.iso.inv =
      familyMap (laterMap ρ f) :=
    (Category.id_comp _).trans (Category.comp_id _)
  rw [e, hh, evalAt, evalAt, ← Category.assoc ((reindex (shiftMap X 𝒩)).map _), component_natural]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

variable (𝔸)

/-- The map of families of `next : A → ▷A`. -/
def nextPoint : 𝔸.algebra.A.carrier ⟶ 𝔸.laterAlgebra.A.carrier :=
  𝔸.iso.hom ≫ familyMap (next ρ A)

/-- The component of `next x` is the restriction of `x` to the preceding stage. -/
theorem restr_next {V : Over (𝒩.N ⊗ X)}
    (x : (push (shiftMap X 𝒩)).obj V ⟶ 𝔸.algebra.A.carrier) :
    Restr A 𝔸.iso x (𝟙 V.left) (value 𝔸.evalAt (x ≫ 𝔸.nextPoint)) := by
  have hs : (x ≫ 𝔸.iso.hom).left ≫ A.stage = (V.hom ≫ fst _ _) ≫ 𝒩.succ :=
    (family_stage (x ≫ 𝔸.iso.hom)).trans (shift_stage V.hom)
  obtain ⟨b, hb⟩ := exists_res (A := A) (a := (x ≫ 𝔸.iso.hom).left) (m := V.hom ≫ fst _ _) (by
    rw [hs]
    exact 𝒩.le_succ (𝒩.le_refl _))
  have e₁ := next_succ ρ hs hb
  have e₂ := component_left ρ (x ≫ 𝔸.nextPoint)
  have e₃ : (x ≫ 𝔸.nextPoint).left = (x ≫ 𝔸.iso.hom).left ≫ (next ρ A).arrow := by
    rw [nextPoint, ← Category.assoc]
    rfl
  rw [e₃, e₁] at e₂
  have e₄ := (cancel_mono (laterSucc ρ A)).mp e₂
  unfold Restr
  rw [value_evalAt, e₄]
  change A.Res (𝟙 _ ≫ (x ≫ 𝔸.iso.hom).left) _ _
  rw [Category.id_comp]
  exact hb

theorem nextPoint_mono {W : Over (𝒩.N ⊗ X)} {x y : W ⟶ 𝔸.algebra.A.carrier}
    (h : 𝔸.algebra.A.relates x y) :
    𝔸.laterAlgebra.A.relates (x ≫ 𝔸.nextPoint) (y ≫ 𝔸.nextPoint) := by
  rw [later_relates]
  intro V g
  rw [← Category.assoc, ← Category.assoc]
  exact 𝔸.mono (𝔸.restr_next _) (𝔸.restr_next _) (𝔸.algebra.A.reindex g h)

/-- **The pointing `next : A → ▷A` is stagewise a morphism of algebras**: its semidecidable
components are the restrictions `Aₙ₊₁ → Aₙ`, and at zero it is the map to the terminal algebra. -/
theorem isAlgebraHom_next : 𝔸.IsAlgebraHom 𝔸.later (next ρ A) := by
  let f : 𝔸.algebra.A ⟶ 𝔸.laterAlgebra.A :=
    OmegaFunctor.ofArrow 𝔸.nextPoint fun _ _ _ h => 𝔸.nextPoint_mono h
  refine ⟨⟨f, ((JSigma ρ σ _).preservesSup_iff (X := 𝔸.algebra) (Y := 𝔸.laterAlgebra) f).mpr
    fun W I z => ⟨fun h U e p hp => ?_, fun h => ?_⟩⟩, ?_⟩
  · refine 𝔸.laterAlgebra.A.trans (f.map_rel ((JSigma ρ σ _).le_sup 𝔸.algebra hp)) ?_
    rw [Category.assoc, Category.assoc]
    exact 𝔸.laterAlgebra.A.reindex e h
  · rw [later_relates]
    intro V g
    have hr := 𝔸.restr_next (V := V) (g ≫ I ≫ 𝔸.algebra.a.arrow)
    have e₁ : (g ≫ I ≫ 𝔸.algebra.a.arrow) ≫ 𝔸.nextPoint =
        g ≫ I ≫ 𝔸.algebra.a.arrow ≫ f.arrow := by
      simp only [Category.assoc]
      rfl
    rw [e₁, ← Category.assoc g I 𝔸.algebra.a.arrow] at hr
    refine 𝔸.sup hr fun V' e V'' d c' p q hc hp hpq => ?_
    have hc' : c' ≫ d.left = e.left := hc.trans (Category.comp_id _)
    let t : (push (shiftMap X 𝒩)).obj V' ⟶ V'' := Over.homMk c' (by
      rw [← Over.w d, ← Category.assoc, hc']
      change e.left ≫ V.hom ≫ shiftMap X 𝒩 = V'.hom ≫ shiftMap X 𝒩
      rw [← Category.assoc, Over.w e])
    have htd : t ≫ d = (push (shiftMap X 𝒩)).map e := Over.OverMorphism.ext hc'
    have k := h (d ≫ g) p (by rw [Category.assoc]; exact hp)
    have k' := (later_relates _ _).mp k t
    have e₂ : value 𝔸.evalAt (t ≫ (d ≫ g) ≫ z) = e ≫ value 𝔸.evalAt (g ≫ z) := by
      rw [← value_comp, ← htd]
      simp only [Category.assoc]
    rw [e₂, ← Category.assoc t p] at k'
    have hq := hpq.comp (𝟙 V') t (c' := 𝟙 _) rfl
    rw [Category.id_comp] at hq
    rwa [← hq.unique (𝔸.restr_next (t ≫ p))] at k'
  · change 𝔸.nextPoint = 𝔸.iso.hom ≫ familyMap (next ρ A) ≫ 𝟙 _
    rw [Category.comp_id]
    rfl

end StagedAlgebra

/-! ## The category of staged algebras -/

/-- Internal sequences of computational algebras and stagewise morphisms of algebras, over the
constant base `X`. -/
structure StagedAlgebraCat (ρ : SubobjectRepresentableBy Ω) (σ : Subobject Ω) (𝒩 : NumeralObject C)
    (X : C) where
  /-- The inverse diagram. -/
  diagram : InverseDiagram 𝒩 X
  /-- Its algebras. -/
  staged : StagedAlgebra ρ σ diagram

namespace StagedAlgebraCat

omit [HasFiniteCoproducts C] in
instance : Category (StagedAlgebraCat ρ σ 𝒩 X) where
  Hom P Q := {f : P.diagram ⟶ Q.diagram // P.staged.IsAlgebraHom Q.staged f}
  id P := ⟨𝟙 _, P.staged.isAlgebraHom_id⟩
  comp f g := ⟨f.1 ≫ g.1, f.2.comp g.2⟩
  id_comp f := Subtype.ext (Category.id_comp f.1)
  comp_id f := Subtype.ext (Category.comp_id f.1)
  assoc f g h := Subtype.ext (Category.assoc f.1 g.1 h.1)

variable (ρ σ 𝒩 X) in
/-- **The shift on internal sequences of computational algebras.** -/
def shift : StagedAlgebraCat ρ σ 𝒩 X ⥤ StagedAlgebraCat ρ σ 𝒩 X where
  obj P := ⟨later ρ P.diagram, P.staged.later⟩
  map f := ⟨laterMap ρ f.1, StagedAlgebra.isAlgebraHom_laterMap f.2⟩
  map_id P := Subtype.ext ((laterFunctor ρ X 𝒩).map_id P.diagram)
  map_comp f g := Subtype.ext ((laterFunctor ρ X 𝒩).map_comp f.1 g.1)

variable (ρ σ 𝒩 X) in
/-- **The pointing of the shift**, through the restriction morphisms of algebras. -/
def pointing : 𝟭 (StagedAlgebraCat ρ σ 𝒩 X) ⟶ shift ρ σ X 𝒩 where
  app P := ⟨next ρ P.diagram, P.staged.isAlgebraHom_next⟩
  naturality _ _ f := Subtype.ext (next_natural ρ f.1)

end StagedAlgebraCat

end EffectiveDomainTheory
