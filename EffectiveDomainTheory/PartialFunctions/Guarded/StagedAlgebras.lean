import EffectiveDomainTheory.PartialFunctions.Guarded.LaterDependentProduct
import EffectiveDomainTheory.DomainTheory.RoundedPoints

/-!
# Staged computational algebras (§34.6)

§34.6: Domain algebras stage componentwise; the shift uses the terminal algebra at zero. Here an
internal sequence of computational algebras is a sequence of `JΣ`-algebras and algebra morphisms.
The submonad used here is the one constructed in `E` and its slices. No ideal submonad is
constructed in the temporal category.

* **Staged algebras** (`StagedAlgebra`). On an inverse diagram `A` over `X`: an algebra of `JΣ` in
  the slice over `N × X` carried by the family of stages of `A`, such that for `m ≤ n` and `x`, at
  every stage of definition `T`, the restriction `(n, x)* A → (m, x)* A` is a morphism of algebras
  in the slice over `T`. Equivalently the restrictions preserve the order and the selected suprema
  of generalized elements (`StagedAlgebra.mono`, `StagedAlgebra.sup`, `StagedAlgebra.ofElements`).
* The shift `▷` of a staged algebra is constructed in `StagedShift`.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open IndexedLogic InternalLogic Slice InverseDiagram

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] [∀ S : C, MonoidalClosed (Over S)]
variable {Ω : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}
variable {S T X : C} {𝒩 : NumeralObject C}

/-! ## Restriction between elements of an algebra over `N × X` -/

namespace InverseDiagram

variable (A : InverseDiagram 𝒩 X) {K : Over (𝒩.N ⊗ X)} (i : K ≅ family A)

/-- `y` is the restriction of `x ∘ c` to the stage of `y`, read through `i : K ≅ A`. -/
def Restr {W₁ W₂ : Over (𝒩.N ⊗ X)} (x : W₁ ⟶ K) (c : W₂.left ⟶ W₁.left) (y : W₂ ⟶ K) : Prop :=
  A.Res (c ≫ (x ≫ i.hom).left) (W₂.hom ≫ fst _ _) (y ≫ i.hom).left

variable {A i}
variable {W₁ W₂ V₁ V₂ : Over (𝒩.N ⊗ X)} {x : W₁ ⟶ K} {c : W₂.left ⟶ W₁.left} {y y' : W₂ ⟶ K}

omit [∀ S : C, MonoidalClosed (Over S)] in
theorem Restr.unique (h : Restr A i x c y) (h' : Restr A i x c y') : y = y' :=
  (cancel_mono i.hom).mp (Over.OverMorphism.ext (Res.unique h h'))

omit [∀ S : C, MonoidalClosed (Over S)] in
/-- Restriction is stable under substitution in both elements. -/
theorem Restr.comp (h : Restr A i x c y) (d : V₂ ⟶ W₂) (e : V₁ ⟶ W₁) {c' : V₂.left ⟶ V₁.left}
    (hc : c' ≫ e.left = d.left ≫ c) : Restr A i (e ≫ x) c' (d ≫ y) := by
  have k := Res.comp h d.left
  have e₁ : d.left ≫ c ≫ (x ≫ i.hom).left = c' ≫ ((e ≫ x) ≫ i.hom).left := by
    rw [Category.assoc e, Over.comp_left _ _ _ e, ← Category.assoc, ← Category.assoc, hc]
  have e₂ : d.left ≫ W₂.hom ≫ fst _ _ = V₂.hom ≫ fst _ _ := by rw [← Category.assoc, Over.w d]
  have e₃ : d.left ≫ (y ≫ i.hom).left = ((d ≫ y) ≫ i.hom).left := by
    rw [Category.assoc d, Over.comp_left _ _ _ d]
  rwa [e₁, e₂, e₃] at k

omit [∀ S : C, MonoidalClosed (Over S)] in
/-- Restrictions exist at smaller stages over the same base point. -/
theorem exists_restr (x : W₁ ⟶ K) (c : W₂.left ⟶ W₁.left)
    (hle : 𝒩.le.Factors (lift (W₂.hom ≫ fst _ _) (c ≫ W₁.hom ≫ fst _ _)))
    (hb : c ≫ W₁.hom ≫ snd _ _ = W₂.hom ≫ snd _ _) : ∃ y : W₂ ⟶ K, Restr A i x c y := by
  obtain ⟨b, hr⟩ := exists_res (A := A) (a := c ≫ (x ≫ i.hom).left) (m := W₂.hom ≫ fst _ _)
    (by rw [Category.assoc, family_stage]; exact hle)
  refine ⟨toFamily b hr.stage (by rw [hr.base, Category.assoc, family_base, hb]) ≫ i.inv, ?_⟩
  unfold Restr
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact hr

omit [∀ S : C, MonoidalClosed (Over S)] in
theorem Restr.le (h : Restr A i x c y) :
    𝒩.le.Factors (lift (W₂.hom ≫ fst _ _) (c ≫ W₁.hom ≫ fst _ _)) := by
  have k := Res.le h
  rwa [Category.assoc, family_stage] at k

omit [∀ S : C, MonoidalClosed (Over S)] in
theorem Restr.base (h : Restr A i x c y) : c ≫ W₁.hom ≫ snd _ _ = W₂.hom ≫ snd _ _ := by
  have k := Res.base h
  rw [Category.assoc, family_base, family_base] at k
  exact k.symm

end InverseDiagram

/-! ## Morphisms between two reindexings of an algebra -/

section StageArrow

variable {p q : T ⟶ S} {𝔸 : (JSigma ρ σ S).Algebra}

/-- The arrow of carriers of a morphism between two reindexings of an algebra. -/
def stageArrow (φ : algebraObj p 𝔸 ⟶ algebraObj q 𝔸) :
    (reindex p).obj 𝔸.A.carrier ⟶ (reindex q).obj 𝔸.A.carrier :=
  OmegaFunctor.arrow (P := omegaObj p 𝔸.A) (Q := omegaObj q 𝔸.A) φ.f

omit [MonoidalClosed C] in
theorem stageArrow_rel (φ : algebraObj p 𝔸 ⟶ algebraObj q 𝔸) {W : Over T}
    {x y : W ⟶ (reindex p).obj 𝔸.A.carrier} (h : 𝔸.A.relates (toS x) (toS y)) :
    𝔸.A.relates (toS (x ≫ stageArrow φ)) (toS (y ≫ stageArrow φ)) :=
  (relates_omegaObj 𝔸.A _ _).mp (OmegaFunctor.map_rel (P := omegaObj p 𝔸.A)
    (Q := omegaObj q 𝔸.A) φ.f ((relates_omegaObj 𝔸.A x y).mpr h))

omit [MonoidalClosed C] in
/-- The supremum of a selected ideal of `p* 𝔸`, as a supremum in `𝔸`. -/
theorem algebraObj_sup {W : Over T} (I : (push p).obj W ⟶ ((JSigma ρ σ S).obj 𝔸.A).carrier) :
    (ofS I ≫ (admittedOmegaIso σ p 𝔸.A).hom.arrow) ≫ (algebraObj p 𝔸).a.arrow =
      ofS (I ≫ 𝔸.a.arrow) := by
  have k : (admittedOmegaIso σ p 𝔸.A).hom.arrow ≫ (algebraObj p 𝔸).a.arrow =
      (reindex p).map 𝔸.a.arrow := congrArg OmegaFunctor.arrow (admittedOmegaIso_sup (u := p) 𝔸)
  rw [Category.assoc, k, ofS_comp_map]

/-- The upper bounds of the image of a selected ideal. -/
def IsStageSup (r : (reindex p).obj 𝔸.A.carrier ⟶ (reindex q).obj 𝔸.A.carrier) : Prop :=
  ∀ ⦃W : Over T⦄ (I : (push p).obj W ⟶ ((JSigma ρ σ S).obj 𝔸.A).carrier)
    (z : (push q).obj W ⟶ 𝔸.A.carrier),
    𝔸.A.relates (toS (ofS (I ≫ 𝔸.a.arrow) ≫ r)) z ↔
      ∀ ⦃U : Over T⦄ (e : U ⟶ W) (a : (push p).obj U ⟶ 𝔸.A.carrier),
        (JSigma ρ σ S).Mem 𝔸.A a ((push p).map e ≫ I) →
          𝔸.A.relates (toS (ofS a ≫ r)) ((push q).map e ≫ z)

omit [MonoidalClosed C] in
/-- The equation of an algebra morphism `p* 𝔸 → q* 𝔸`, at generalized elements of `𝔸`. -/
theorem isStageSup_iff (f : omegaObj p 𝔸.A ⟶ omegaObj q 𝔸.A) : IsStageSup (𝔸 := 𝔸) f.arrow ↔
    (JSigma ρ σ T).map f ≫ (algebraObj q 𝔸).a = (algebraObj p 𝔸).a ≫ f := by
  refine Iff.trans ?_
    ((JSigma ρ σ T).preservesSup_iff (X := algebraObj p 𝔸) (Y := algebraObj q 𝔸) f).symm
  have key : ∀ ⦃W : Over T⦄ (I : (push p).obj W ⟶ ((JSigma ρ σ S).obj 𝔸.A).carrier)
      (z : (push q).obj W ⟶ 𝔸.A.carrier),
      (𝔸.A.relates (toS (ofS (I ≫ 𝔸.a.arrow) ≫ f.arrow)) z ↔
        (omegaObj q 𝔸.A).relates ((ofS I ≫ (admittedOmegaIso σ p 𝔸.A).hom.arrow) ≫
          (algebraObj p 𝔸).a.arrow ≫ f.arrow) (ofS z)) ∧
      ((∀ ⦃U : Over T⦄ (e : U ⟶ W) (a : (push p).obj U ⟶ 𝔸.A.carrier),
        (JSigma ρ σ S).Mem 𝔸.A a ((push p).map e ≫ I) →
          𝔸.A.relates (toS (ofS a ≫ f.arrow)) ((push q).map e ≫ z)) ↔
        ∀ ⦃U : Over T⦄ (e : U ⟶ W) (a : U ⟶ (reindex p).obj 𝔸.A.carrier),
          (JSigma ρ σ T).Mem (omegaObj p 𝔸.A) a
            (e ≫ ofS I ≫ (admittedOmegaIso σ p 𝔸.A).hom.arrow) →
              (omegaObj q 𝔸.A).relates (a ≫ f.arrow) (e ≫ ofS z)) := by
    intro W I z
    constructor
    · rw [← Category.assoc, algebraObj_sup, relates_omegaObj, toS_ofS]
    · refine forall₂_congr fun U e => ⟨fun h a ha => ?_, fun h a ha => ?_⟩
      · rw [← Category.assoc, mem_admittedOmegaIso, toS_comp, toS_ofS] at ha
        have k := h (toS a) ha
        rw [ofS_toS] at k
        rw [← toS_ofS z, ← toS_comp e (ofS z)] at k
        exact (relates_omegaObj 𝔸.A _ _).mpr k
      · have k := h (ofS a) (by
          rw [← Category.assoc, mem_admittedOmegaIso, toS_comp, toS_ofS, toS_ofS]
          exact ha)
        rw [← toS_ofS z, ← toS_comp e (ofS z)]
        exact (relates_omegaObj 𝔸.A _ _).mp k
  constructor
  · intro h W J z
    have hJ : ofS (toS (J ≫ (admittedOmegaIso σ p 𝔸.A).inv.arrow)) ≫
        (admittedOmegaIso σ p 𝔸.A).hom.arrow = J := by
      have e₀ : (admittedOmegaIso σ p 𝔸.A).inv.arrow ≫ (admittedOmegaIso σ p 𝔸.A).hom.arrow =
          𝟙 _ := by rw [← OmegaFunctor.arrow_comp, Iso.inv_hom_id, OmegaFunctor.arrow_id]
      rw [ofS_toS, Category.assoc]
      exact (congrArg (J ≫ ·) e₀).trans (Category.comp_id J)
    have k := key (toS (J ≫ (admittedOmegaIso σ p 𝔸.A).inv.arrow)) (toS z)
    rw [hJ, ofS_toS z] at k
    exact (k.1.symm.trans (h _ _)).trans k.2
  · intro h W I z
    exact ((key I z).1.trans (h _ _)).trans (key I z).2.symm

omit [MonoidalClosed C] in
theorem stageArrow_sup (φ : algebraObj p 𝔸 ⟶ algebraObj q 𝔸) : IsStageSup (stageArrow φ) :=
  (isStageSup_iff φ.f).mpr φ.h

omit [MonoidalClosed C] in
/-- An arrow which preserves the order and the selected suprema is a morphism of algebras. -/
theorem exists_stageArrow (r : (reindex p).obj 𝔸.A.carrier ⟶ (reindex q).obj 𝔸.A.carrier)
    (hm : ∀ ⦃W : Over T⦄ (x y : W ⟶ (reindex p).obj 𝔸.A.carrier),
      𝔸.A.relates (toS x) (toS y) → 𝔸.A.relates (toS (x ≫ r)) (toS (y ≫ r)))
    (hs : IsStageSup r) : ∃ φ : algebraObj p 𝔸 ⟶ algebraObj q 𝔸, stageArrow φ = r := by
  let f : omegaObj p 𝔸.A ⟶ omegaObj q 𝔸.A := OmegaFunctor.ofArrow r fun W x y h =>
    (relates_omegaObj 𝔸.A _ _).mpr (hm x y ((relates_omegaObj 𝔸.A _ _).mp h))
  exact ⟨⟨f, (isStageSup_iff f).mp hs⟩, rfl⟩

end StageArrow

/-! ## Staged algebras -/

/-- **An internal sequence of computational algebras** on an inverse diagram: an algebra of `JΣ`
over `N × X` carried by the stages, whose restrictions are morphisms of algebras. -/
structure StagedAlgebra (ρ : SubobjectRepresentableBy Ω) (σ : Subobject Ω)
    (A : InverseDiagram 𝒩 X) where
  /-- The family of algebras. -/
  algebra : (JSigma ρ σ (𝒩.N ⊗ X)).Algebra
  /-- It is carried by the stages of the diagram. -/
  iso : algebra.A.carrier ≅ family A
  /-- The restriction `(n, x)* A → (m, x)* A` is a morphism of algebras, for `m ≤ n`. -/
  restricts : ∀ ⦃T : C⦄ (m n : T ⟶ 𝒩.N) (x : T ⟶ X), 𝒩.le.Factors (lift m n) →
    ∃ φ : algebraObj (lift n x) algebra ⟶ algebraObj (lift m x) algebra,
      ∀ ⦃W : Over T⦄ (a : W ⟶ (reindex (lift n x)).obj algebra.A.carrier),
        Restr A iso (toS a) (𝟙 W.left) (toS (a ≫ stageArrow φ))

namespace StagedAlgebra

variable {A B : InverseDiagram 𝒩 X}

section Elements

variable (𝔸 : StagedAlgebra ρ σ A)
variable {W₁ W₂ : Over (𝒩.N ⊗ X)} {c : W₂.left ⟶ W₁.left}

/-- Restriction from `W₁` to `W₂` is the restriction morphism at the stage of definition `W₂`. -/
theorem exists_hom (hle : 𝒩.le.Factors (lift (W₂.hom ≫ fst _ _) (c ≫ W₁.hom ≫ fst _ _)))
    (hb : c ≫ W₁.hom ≫ snd _ _ = W₂.hom ≫ snd _ _) :
    ∃ (p q : W₂.left ⟶ 𝒩.N ⊗ X) (φ : algebraObj p 𝔸.algebra ⟶ algebraObj q 𝔸.algebra)
      (g₁ : (push p).obj (Over.mk (𝟙 W₂.left)) ⟶ W₁)
      (g₂ : (push q).obj (Over.mk (𝟙 W₂.left)) ⟶ W₂), g₁.left = c ∧ g₂.left = 𝟙 W₂.left ∧
        ∀ ⦃U : Over W₂.left⦄ (a : (push p).obj U ⟶ 𝔸.algebra.A.carrier),
          Restr A 𝔸.iso a (𝟙 U.left) (toS (ofS a ≫ stageArrow φ)) := by
  obtain ⟨φ, hφ⟩ := 𝔸.restricts (W₂.hom ≫ fst _ _) (c ≫ W₁.hom ≫ fst _ _) (W₂.hom ≫ snd _ _) hle
  have e₁ : c ≫ W₁.hom = 𝟙 _ ≫ lift (c ≫ W₁.hom ≫ fst _ _) (W₂.hom ≫ snd _ _) := by
    rw [Category.id_comp, ← hb, ← comp_lift, ← comp_lift, lift_fst_snd, Category.comp_id]
  have e₂ : 𝟙 _ ≫ W₂.hom = 𝟙 _ ≫ lift (W₂.hom ≫ fst _ _) (W₂.hom ≫ snd _ _) := by
    rw [← comp_lift, lift_fst_snd, Category.comp_id]
  refine ⟨_, _, φ, Over.homMk c e₁, Over.homMk (𝟙 _) e₂, rfl, rfl, fun U a => ?_⟩
  have k := hφ (ofS a)
  rwa [toS_ofS] at k

/-- **Restriction is monotone** at generalized elements. -/
theorem mono {x x' : W₁ ⟶ 𝔸.algebra.A.carrier} {y y' : W₂ ⟶ 𝔸.algebra.A.carrier}
    (h : Restr A 𝔸.iso x c y) (h' : Restr A 𝔸.iso x' c y') (hx : 𝔸.algebra.A.relates x x') :
    𝔸.algebra.A.relates y y' := by
  obtain ⟨p, q, φ, g₁, g₂, hg₁, hg₂, hφ⟩ := 𝔸.exists_hom h.le h.base
  have hc : 𝟙 W₂.left ≫ g₁.left = g₂.left ≫ c := by rw [hg₁, hg₂]
  have e₁ := (hφ (g₁ ≫ x)).unique (h.comp g₂ g₁ hc)
  have e₂ := (hφ (g₁ ≫ x')).unique (h'.comp g₂ g₁ hc)
  have k := stageArrow_rel φ (x := ofS (g₁ ≫ x)) (y := ofS (g₁ ≫ x')) (by
    rw [toS_ofS, toS_ofS]
    exact 𝔸.algebra.A.reindex g₁ hx)
  rw [e₁, e₂] at k
  have : IsRegularEpi g₂ := (isRegularEpi_iff_left g₂).mpr (by
    rw [hg₂]; exact inferInstanceAs (IsRegularEpi (𝟙 W₂.left)))
  exact 𝔸.algebra.A.reflect g₂ k

/-- **Restriction preserves the selected suprema** at generalized elements: the restriction of
the supremum of `I` is the least upper bound of the restrictions of the elements of `I`. -/
theorem sup {I : W₁ ⟶ ((JSigma ρ σ _).obj 𝔸.algebra.A).carrier} {y z : W₂ ⟶ 𝔸.algebra.A.carrier}
    (h : Restr A 𝔸.iso (I ≫ 𝔸.algebra.a.arrow) c y)
    (hz : ∀ ⦃V : Over (𝒩.N ⊗ X)⦄ (e : V ⟶ W₂) ⦃V' : Over (𝒩.N ⊗ X)⦄ (d : V' ⟶ W₁)
      (c' : V.left ⟶ V'.left) (p : V' ⟶ 𝔸.algebra.A.carrier) (q : V ⟶ 𝔸.algebra.A.carrier),
        c' ≫ d.left = e.left ≫ c → (JSigma ρ σ _).Mem 𝔸.algebra.A p (d ≫ I) →
          Restr A 𝔸.iso p c' q → 𝔸.algebra.A.relates q (e ≫ z)) :
    𝔸.algebra.A.relates y z := by
  obtain ⟨p, q, φ, g₁, g₂, hg₁, hg₂, hφ⟩ := 𝔸.exists_hom h.le h.base
  have hc : 𝟙 W₂.left ≫ g₁.left = g₂.left ≫ c := by rw [hg₁, hg₂]
  have e₁ := (hφ ((g₁ ≫ I) ≫ 𝔸.algebra.a.arrow)).unique (by
    rw [Category.assoc]
    exact h.comp g₂ g₁ hc)
  have k := (stageArrow_sup φ (g₁ ≫ I) (g₂ ≫ z)).mpr fun U e a ha => by
    rw [← Category.assoc]
    rw [← Category.assoc] at ha
    refine hz ((push q).map e ≫ g₂) ((push p).map e ≫ g₁) (𝟙 U.left) a _ ?_ ha (hφ a)
    change 𝟙 U.left ≫ e.left ≫ g₁.left = (e.left ≫ g₂.left) ≫ c
    rw [hg₁, hg₂, Category.id_comp]
    exact congrArg (· ≫ c) (Category.comp_id e.left).symm
  rw [e₁] at k
  have : IsRegularEpi g₂ := (isRegularEpi_iff_left g₂).mpr (by
    rw [hg₂]; exact inferInstanceAs (IsRegularEpi (𝟙 W₂.left)))
  exact 𝔸.algebra.A.reflect g₂ k

/-- **Restriction preserves suprema of images**: let `f` be a monotone map into the algebra and `I`
a selected ideal of its source. The restriction of `⋁ f[I]` is the least upper bound of the
restrictions of the elements `f(p)`, `p ∈ I`. -/
theorem sup_image {P : OmegaCat (rho ρ (𝒩.N ⊗ X))} (f : P ⟶ 𝔸.algebra.A)
    {I : W₁ ⟶ ((JSigma ρ σ _).obj P).carrier} {y z : W₂ ⟶ 𝔸.algebra.A.carrier}
    (h : Restr A 𝔸.iso ((I ≫ ((JSigma ρ σ _).map f).arrow) ≫ 𝔸.algebra.a.arrow) c y)
    (hz : ∀ ⦃V : Over (𝒩.N ⊗ X)⦄ (e : V ⟶ W₂) ⦃V' : Over (𝒩.N ⊗ X)⦄ (d : V' ⟶ W₁)
      (c' : V.left ⟶ V'.left) (p : V' ⟶ P.carrier) (q : V ⟶ 𝔸.algebra.A.carrier),
        c' ≫ d.left = e.left ≫ c → (JSigma ρ σ _).Mem P p (d ≫ I) →
          Restr A 𝔸.iso (p ≫ f.arrow) c' q → 𝔸.algebra.A.relates q (e ≫ z)) :
    𝔸.algebra.A.relates y z := by
  refine 𝔸.sup h fun V e V' d c' p q hc hp hpq => ?_
  rw [← Category.assoc, (JSigma ρ σ _).mem_map] at hp
  obtain ⟨U, t, ht, p₀, hp₀, hle⟩ := hp
  -- the pullback of the cover along `c'`, as a stage over `V`
  have ht' : IsRegularEpi t.left := (isRegularEpi_iff_left t).mp ht
  let U' : Over (𝒩.N ⊗ X) := Over.mk (pullback.fst c' t.left ≫ V.hom)
  let t' : U' ⟶ V := Over.homMk (pullback.fst c' t.left)
  let s : U'.left ⟶ U.left := pullback.snd c' t.left
  have : IsRegularEpi t' := (isRegularEpi_iff_left t').mpr
    (inferInstanceAs (IsRegularEpi (pullback.fst c' t.left)))
  refine 𝔸.algebra.A.reflect t' ?_
  have hst : s ≫ t.left = t'.left ≫ c' := pullback.condition.symm
  have hpq' : Restr A 𝔸.iso (t ≫ p) s (t' ≫ q) := hpq.comp t' t hst
  obtain ⟨r, hr⟩ := exists_restr (A := A) (i := 𝔸.iso) (p₀ ≫ f.arrow) s hpq'.le hpq'.base
  have k := hz (t' ≫ e) (t ≫ d) s p₀ r (by
    change s ≫ t.left ≫ d.left = (t'.left ≫ e.left) ≫ c
    rw [← Category.assoc, hst, Category.assoc, hc, Category.assoc])
    (by rw [Category.assoc]; exact hp₀) hr
  rw [Category.assoc] at k
  exact 𝔸.algebra.A.trans (𝔸.mono hpq' hr hle) k

end Elements

/-! ### Recognition by generalized elements -/

section Recognition

variable (𝔸 : (JSigma ρ σ (𝒩.N ⊗ X)).Algebra) (i : 𝔸.A.carrier ≅ family A)

omit [∀ S : C, MonoidalClosed (Over S)] in
/-- The restriction arrow `(n, x)* A → (m, x)* A`. -/
theorem exists_restrictArrow {K : Over (𝒩.N ⊗ X)} (i : K ≅ family A) (m n : T ⟶ 𝒩.N) (x : T ⟶ X)
    (hle : 𝒩.le.Factors (lift m n)) :
    ∃ r : (reindex (lift n x)).obj K ⟶ (reindex (lift m x)).obj K,
      ∀ ⦃W : Over T⦄ (a : W ⟶ (reindex (lift n x)).obj K),
        Restr A i (toS a) (𝟙 W.left) (toS (a ≫ r)) := by
  let R := (reindex (lift n x)).obj K
  obtain ⟨y, hy⟩ := exists_restr (A := A) (i := i) (W₂ := (push (lift m x)).obj R) (toS (𝟙 R))
    (𝟙 R.left) (by
      have k := 𝒩.le_precomp hle R.hom
      have e₁ : R.hom ≫ m = (R.hom ≫ lift m x) ≫ fst _ _ := by rw [Category.assoc, lift_fst]
      have e₂ : R.hom ≫ n = 𝟙 R.left ≫ (R.hom ≫ lift n x) ≫ fst _ _ := by
        rw [Category.id_comp, Category.assoc, lift_fst]
      rw [e₁, e₂] at k
      exact k) (by
      change 𝟙 R.left ≫ (R.hom ≫ lift n x) ≫ snd _ _ = (R.hom ≫ lift m x) ≫ snd _ _
      rw [Category.id_comp, Category.assoc, Category.assoc, lift_snd, lift_snd])
  refine ⟨ofS y, fun W a => ?_⟩
  have k := hy.comp ((push (lift m x)).map a) ((push (lift n x)).map a) (c' := 𝟙 W.left) (by
    change 𝟙 _ ≫ a.left = a.left ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id])
  rwa [toS_eq_map, ← toS_ofS y, ← toS_comp] at k

/-- **Recognition of staged algebras.** Restrictions which preserve the order and the selected
suprema of generalized elements are morphisms of algebras. -/
def ofElements
    (hm : ∀ ⦃W₁ W₂ : Over (𝒩.N ⊗ X)⦄ (c : W₂.left ⟶ W₁.left) ⦃x x' : W₁ ⟶ 𝔸.A.carrier⦄
      ⦃y y' : W₂ ⟶ 𝔸.A.carrier⦄, Restr A i x c y → Restr A i x' c y' → 𝔸.A.relates x x' →
        𝔸.A.relates y y')
    (hs : ∀ ⦃W₁ W₂ : Over (𝒩.N ⊗ X)⦄ (c : W₂.left ⟶ W₁.left)
      (I : W₁ ⟶ ((JSigma ρ σ _).obj 𝔸.A).carrier) ⦃y z : W₂ ⟶ 𝔸.A.carrier⦄,
      Restr A i (I ≫ 𝔸.a.arrow) c y →
      (∀ ⦃V : Over (𝒩.N ⊗ X)⦄ (e : V ⟶ W₂) ⦃V' : Over (𝒩.N ⊗ X)⦄ (d : V' ⟶ W₁)
        (c' : V.left ⟶ V'.left) (p : V' ⟶ 𝔸.A.carrier) (q : V ⟶ 𝔸.A.carrier),
          c' ≫ d.left = e.left ≫ c → (JSigma ρ σ _).Mem 𝔸.A p (d ≫ I) → Restr A i p c' q →
            𝔸.A.relates q (e ≫ z)) → 𝔸.A.relates y z) : StagedAlgebra ρ σ A where
  algebra := 𝔸
  iso := i
  restricts T m n x hle := by
    obtain ⟨r, hr⟩ := exists_restrictArrow i m n x hle
    have hr' : ∀ ⦃U : Over T⦄ (a : (push (lift n x)).obj U ⟶ 𝔸.A.carrier),
        Restr A i a (𝟙 U.left) (toS (ofS a ≫ r)) := fun U a => by
      have k := hr (ofS a)
      rwa [toS_ofS] at k
    have hsr : IsStageSup (𝔸 := 𝔸) r := by
      intro W I z
      constructor
      · intro h U e a ha
        -- an element of the ideal lies below the supremum
        have h₁ : 𝔸.A.relates a ((push (lift n x)).map e ≫ I ≫ 𝔸.a.arrow) := by
          rw [← Category.assoc]
          exact (JSigma ρ σ _).le_sup 𝔸 ha
        have h₂ := (hr' (I ≫ 𝔸.a.arrow)).comp ((push (lift m x)).map e) ((push (lift n x)).map e)
          (c' := 𝟙 U.left) (by
            change 𝟙 U.left ≫ e.left = e.left ≫ 𝟙 W.left
            rw [Category.id_comp, Category.comp_id])
        exact 𝔸.A.trans (hm _ (hr' a) h₂ h₁) (𝔸.A.reindex _ h)
      · intro h
        refine hs (𝟙 W.left) I (hr' _) fun V e V' d c' p q hc hp hpq => ?_
        have hc' : c' ≫ d.left = e.left := hc.trans (Category.comp_id _)
        let U : Over T := Over.mk (e.left ≫ W.hom)
        let e₀ : U ⟶ W := Over.homMk e.left
        have hV : V.hom = U.hom ≫ lift m x := by
          rw [← Over.w e]
          exact (Category.assoc _ _ _).symm
        let t : V ⟶ (push (lift m x)).obj U :=
          Over.homMk (𝟙 _) ((Category.id_comp _).trans hV.symm)
        let s : (push (lift n x)).obj U ⟶ V' := Over.homMk c' (by
          rw [← Over.w d, ← Category.assoc, hc']
          exact (Category.assoc _ _ _).symm)
        have hsd : s ≫ d = (push (lift n x)).map e₀ := Over.OverMorphism.ext hc'
        have hte : t ≫ (push (lift m x)).map e₀ = e := Over.OverMorphism.ext (Category.id_comp _)
        have k := 𝔸.A.reindex t (h e₀ (s ≫ p) (by
          rw [← hsd, Category.assoc]
          exact (JSigma ρ σ _).mem_reindex hp s))
        rw [← Category.assoc t ((push (lift m x)).map e₀), hte] at k
        have hq := (hr' (s ≫ p)).comp t (𝟙 _) (c' := 𝟙 _) rfl
        have hq' := hpq.comp (𝟙 V) s (c' := 𝟙 _) rfl
        rw [Category.id_comp] at hq hq'
        rwa [← hq'.unique hq] at k
    obtain ⟨φ, hφ⟩ := exists_stageArrow (𝔸 := 𝔸) r
      (fun W a b hab => hm _ (hr a) (hr b) hab) hsr
    exact ⟨φ, fun W a => by rw [hφ]; exact hr a⟩

end Recognition

end StagedAlgebra

end EffectiveDomainTheory
