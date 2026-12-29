import EffectiveDomainTheory.DomainTheory.SubmonadFunctionObjects

/-!
# Cartesian closure of the computational algebras (§12, Theorem 12.2)

For an ideal submonad closed under products of selected ideals, `Alg(D)` is cartesian
closed, with exponential `[A, B]`, the algebra maps with pointwise order and pointwise
selected suprema. Lemma 12.1 supplies the closure for `JΣ`, so `AΣ = Alg(JΣ)` is cartesian
closed.

* Evaluation preserves the selected suprema of `[A, B] × A`: a selected ideal of the
  product is the product of its two projections, and directedness makes the diagonal
  cofinal.
* Transposition is verified at generalized elements, without treating a generalized
  element `c` of the first variable as an algebra map `1 → C`. The product ideal
  `↓c × I` is selected and has supremum `(c, a I)`, so each slice `h_c` is an algebra map,
  uniformly in `c`. Dually `K × ↓x` has supremum `(a K, x)`, so `λh` is an algebra map.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

universe u v

namespace EffectiveDomainTheory.IdealSubmonad

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open IndexedLogic OmegaFunctor

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω Γ : C} {ρ : SubobjectRepresentableBy Ω}
variable (D : IdealSubmonad ρ)

@[reassoc] theorem productSup_arrow_fst (X Y : D.Algebra) :
    (D.productSup X Y).arrow ≫ fst X.A.carrier Y.A.carrier =
      (D.map (X.A.first Y.A)).arrow ≫ X.a.arrow :=
  congrArg OmegaFunctor.arrow (D.productSup_first X Y)

@[reassoc] theorem productSup_arrow_snd (X Y : D.Algebra) :
    (D.productSup X Y).arrow ≫ snd X.A.carrier Y.A.carrier =
      (D.map (X.A.second Y.A)).arrow ≫ Y.a.arrow :=
  congrArg OmegaFunctor.arrow (D.productSup_second X Y)

/-- Directedness of a selected ideal of `P × Q` combines witnesses for its projections. -/
theorem projected_pair {P Q : OmegaCat ρ} (I : Γ ⟶ (D.obj (P.product Q)).carrier)
    (x : Γ ⟶ P.carrier) (y : Γ ⟶ Q.carrier)
    (hx : D.Mem P x (I ≫ (D.map (P.first Q)).arrow))
    (hy : D.Mem Q y (I ≫ (D.map (P.second Q)).arrow)) :
    Locally Γ (fun T e => ∃ p : T ⟶ (P.product Q).carrier,
      D.Mem (P.product Q) p (e ≫ I) ∧
        P.relates (e ≫ x) (p ≫ fst P.carrier Q.carrier) ∧
        Q.relates (e ≫ y) (p ≫ snd P.carrier Q.carrier)) := by
  have h₁ : (D.map (P.first Q)).arrow ≫ (D.locus P).arrow =
      (D.locus _).arrow ≫ (Ideal.completionFunctor.map (P.first Q)).arrow :=
    congrArg OmegaFunctor.arrow (D.map_incl _)
  have h₂ : (D.map (P.second Q)).arrow ≫ (D.locus Q).arrow =
      (D.locus _).arrow ≫ (Ideal.completionFunctor.map (P.second Q)).arrow :=
    congrArg OmegaFunctor.arrow (D.map_incl _)
  change Ideal.Mem P x ((I ≫ (D.map (P.first Q)).arrow) ≫ (D.locus P).arrow) at hx
  change Ideal.Mem Q y ((I ≫ (D.map (P.second Q)).arrow) ≫ (D.locus Q).arrow) at hy
  rw [Category.assoc, h₁, ← Category.assoc] at hx
  rw [Category.assoc, h₂, ← Category.assoc] at hy
  exact (Ideal.product_projected_pair P Q _ x y hx hy).map fun T e ⟨p, hp, hp₁, hp₂⟩ =>
    ⟨p, by simpa only [Mem, Category.assoc] using hp, hp₁, hp₂⟩

theorem value_relates (X Y : D.Algebra) {f g : Γ ⟶ (D.functionObject X Y).carrier}
    {x y : Γ ⟶ X.A.carrier} (hfg : (D.functionObject X Y).relates f g) (hxy : X.A.relates x y) :
    Y.A.relates (D.valueAt X Y f x) (D.valueAt X Y g y) := by
  have hf := (D.pointwise_iff X Y f g).mp hfg (𝟙 Γ) x
  have hg := (OmegaCat.functorLocus_holds ..).mp
    (Subobject.factors_comp_arrow (g ≫ (D.functionLocus X Y).arrow)) (𝟙 Γ) x y hxy
  exact Y.A.trans (by simpa only [Category.id_comp] using hf)
    (by simpa only [valueAt, functionCode, Category.id_comp, Category.assoc] using hg)

private def jointEval (X Y : D.Algebra) : (D.functionObject X Y).product X.A ⟶ Y.A :=
  OmegaFunctor.ofArrow (D.valueAt X Y (fst _ _) (snd _ _)) (by
    intro T a b hab
    have h := (OmegaCat.product_relates ..).mp hab
    simpa only [comp_valueAt] using D.value_relates X Y h.1 h.2)

/-- Theorem 12.2: evaluation `[A, B] × A → B` preserves the selected suprema. -/
def eval (X Y : D.Algebra) : D.productAlgebra (D.functionAlgebra X Y) X ⟶ Y where
  f := jointEval D X Y
  h := by
    apply (D.preservesSup_iff (X := D.productAlgebra (D.functionAlgebra X Y) X) (Y := Y)
      _).mpr
    intro T I z
    let F := D.functionAlgebra X Y
    let K : T ⟶ (D.obj F.A).carrier := I ≫ (D.map (F.A.first X.A)).arrow
    let J : T ⟶ (D.obj X.A).carrier := I ≫ (D.map (F.A.second X.A)).arrow
    have hs : I ≫ (D.productAlgebra F X).a.arrow ≫ (jointEval D X Y).arrow =
        D.valueAt X Y (K ≫ F.a.arrow) (J ≫ X.a.arrow) := by
      change I ≫ (D.productSup F X).arrow ≫ D.valueAt X Y (fst _ _) (snd _ _) = _
      rw [← Category.assoc, comp_valueAt]
      simp only [Category.assoc, productSup_arrow_fst, productSup_arrow_snd, K, J]
    rw [hs, D.value_functionSup X Y K, D.pointwiseValue_sup_le]
    constructor
    · intro h U e p hp
      have hx : D.Mem X.A (p ≫ snd F.A.carrier X.A.carrier) (e ≫ J) := by
        dsimp only [J]
        rw [← Category.assoc e]
        exact D.mem_map_of_mem (F.A.second X.A) hp
      have hf : D.Mem F.A (p ≫ fst F.A.carrier X.A.carrier) (e ≫ K) := by
        dsimp only [K]
        rw [← Category.assoc e]
        exact D.mem_map_of_mem (F.A.first X.A) hp
      have hv := (D.pointwiseValue_le ..).mp (h e _ hx) (𝟙 U) (p ≫ fst _ _)
      simp only [Category.id_comp] at hv
      change Y.A.relates (p ≫ D.valueAt X Y (fst _ _) (snd _ _)) (e ≫ z)
      rw [comp_valueAt]
      exact hv hf
    · intro h U e x hx
      apply (D.pointwiseValue_le ..).mpr
      intro V d g hg
      have hJ : D.Mem X.A (d ≫ x) (((d ≫ e) ≫ I) ≫ (D.map (F.A.second X.A)).arrow) := by
        simpa only [J, Category.assoc] using D.mem_reindex hx d
      have hK : D.Mem F.A g (((d ≫ e) ≫ I) ≫ (D.map (F.A.first X.A)).arrow) := by
        change D.Mem (D.functionObject X Y) g _
        simpa only [K, Category.assoc] using hg
      obtain ⟨W, b, hb, p, hp, hp₁, hp₂⟩ := D.projected_pair ((d ≫ e) ≫ I) g (d ≫ x) hK hJ
      have := hb
      apply Y.A.reflect b
      rw [comp_valueAt]
      exact Y.A.trans (D.value_relates X Y hp₁ hp₂) (by
        have hp' : D.Mem (F.A.product X.A) p ((b ≫ d ≫ e) ≫ I) := by
          simpa only [Category.assoc] using hp
        change Y.A.relates (D.valueAt X Y (p ≫ fst (D.functionObject X Y).carrier X.A.carrier)
          (p ≫ snd (D.functionObject X Y).carrier X.A.carrier)) _
        simpa only [jointEval, OmegaFunctor.ofArrow, comp_valueAt, Category.assoc] using
          h (b ≫ d ≫ e) p hp')

@[simp] theorem lift_eval (X Y : D.Algebra) (f : Γ ⟶ (D.functionObject X Y).carrier)
    (x : Γ ⟶ X.A.carrier) : lift f x ≫ (D.eval X Y).f.arrow = D.valueAt X Y f x := by
  change lift f x ≫ D.valueAt X Y (fst _ _) (snd _ _) = _
  rw [comp_valueAt, lift_fst, lift_snd]

variable {D}

/-- A selected product ideal `I × J` has supremum `(a I, b J)`, so an algebra map out of
a product preserves it. -/
private theorem productMap_le (hD : D.HasProducts) {B X Y : D.Algebra}
    (h : D.productAlgebra B X ⟶ Y)
    (I : Γ ⟶ (D.obj B.A).carrier) (J : Γ ⟶ (D.obj X.A).carrier) (z : Γ ⟶ Y.A.carrier) :
    Y.A.relates (lift (I ≫ B.a.arrow) (J ≫ X.a.arrow) ≫ h.f.arrow) z ↔
      ∀ ⦃T : C⦄ (e : T ⟶ Γ) (b : T ⟶ B.A.carrier) (x : T ⟶ X.A.carrier),
        D.Mem B.A b (e ≫ I) → D.Mem X.A x (e ≫ J) →
          Y.A.relates (lift b x ≫ h.f.arrow) (e ≫ z) := by
  have hh := (D.preservesSup_iff (X := D.productAlgebra B X) (Y := Y) h.f).mp h.h
    (lift I J ≫ productArrow hD B.A X.A) z
  rw [← Category.assoc (lift I J ≫ productArrow hD B.A X.A), productIdeal_sup] at hh
  refine hh.trans ⟨?_, ?_⟩
  · intro hb T e b x hb' hx'
    apply hb e (lift b x)
    change D.Mem (B.A.product X.A) _ _
    rw [← Category.assoc e, comp_lift, mem_productArrow, lift_fst, lift_snd]
    exact ⟨hb', hx'⟩
  · intro hb T e p hp
    change D.Mem (B.A.product X.A) p _ at hp
    rw [← Category.assoc e, comp_lift, mem_productArrow] at hp
    simpa only [lift_comp_fst_snd] using hb e _ _ hp.1 hp.2

theorem principal_sup (X : D.Algebra) (x : Γ ⟶ X.A.carrier) :
    (x ≫ (D.unit X.A).arrow) ≫ X.a.arrow = x := by
  have hu : D.unit X.A ≫ X.a = 𝟙 X.A := X.unit
  have h := congrArg (fun f : X.A ⟶ X.A => x ≫ f.arrow) hu
  simpa only [arrow_comp, arrow_id, Category.comp_id, Category.assoc] using h

/-- `↓c × I` has supremum `(c, a I)`. -/
private theorem productMap_right_le (hD : D.HasProducts) {B X Y : D.Algebra}
    (h : D.productAlgebra B X ⟶ Y)
    (b : Γ ⟶ B.A.carrier) (J : Γ ⟶ (D.obj X.A).carrier) (z : Γ ⟶ Y.A.carrier) :
    Y.A.relates (lift b (J ≫ X.a.arrow) ≫ h.f.arrow) z ↔
      ∀ ⦃T : C⦄ (e : T ⟶ Γ) (x : T ⟶ X.A.carrier), D.Mem X.A x (e ≫ J) →
        Y.A.relates (lift (e ≫ b) x ≫ h.f.arrow) (e ≫ z) := by
  rw [← principal_sup B b, productMap_le hD]
  simp only [principal_sup, ← Category.assoc _ b, D.mem_unit]
  constructor
  · exact fun he _ e x hx => he e _ x (B.A.refl _) hx
  · intro he T e p x hp hx
    have hmono : (B.A.product X.A).relates (lift p x) (lift (e ≫ b) x) := by
      rw [OmegaCat.product_relates, lift_fst, lift_fst, lift_snd, lift_snd]
      exact ⟨hp, X.A.refl x⟩
    exact Y.A.trans (h.f.map_rel hmono) (he e x hx)

/-- `K × ↓x` has supremum `(a K, x)`. -/
private theorem productMap_left_le (hD : D.HasProducts) {B X Y : D.Algebra}
    (h : D.productAlgebra B X ⟶ Y)
    (I : Γ ⟶ (D.obj B.A).carrier) (x : Γ ⟶ X.A.carrier) (z : Γ ⟶ Y.A.carrier) :
    Y.A.relates (lift (I ≫ B.a.arrow) x ≫ h.f.arrow) z ↔
      ∀ ⦃T : C⦄ (e : T ⟶ Γ) (b : T ⟶ B.A.carrier), D.Mem B.A b (e ≫ I) →
        Y.A.relates (lift b (e ≫ x) ≫ h.f.arrow) (e ≫ z) := by
  rw [← principal_sup X x, productMap_le hD]
  simp only [principal_sup, ← Category.assoc _ x, D.mem_unit]
  constructor
  · exact fun he _ e b hb => he e b _ hb (X.A.refl _)
  · intro he T e p y hp hy
    have hmono : (B.A.product X.A).relates (lift p y) (lift p (e ≫ x)) := by
      rw [OmegaCat.product_relates, lift_fst, lift_fst, lift_snd, lift_snd]
      exact ⟨B.A.refl p, hy⟩
    exact Y.A.trans (h.f.map_rel hmono) (he e p hp)

private def curryCode {B X Y : D.Algebra} (h : D.productAlgebra B X ⟶ Y) :
    B.A.carrier ⟶ OmegaCat.FunctionSpace X.A Y.A :=
  MonoidalClosed.curry (lift (snd _ _) (fst _ _) ≫ h.f.arrow)

private theorem eval_curryCode {B X Y : D.Algebra} (h : D.productAlgebra B X ⟶ Y)
    (b : Γ ⟶ B.A.carrier) (x : Γ ⟶ X.A.carrier) :
    OmegaCat.evalAt x (b ≫ curryCode h) = lift b x ≫ h.f.arrow := by
  have hh := MonoidalClosed.uncurry_curry
    (lift (snd X.A.carrier B.A.carrier) (fst X.A.carrier B.A.carrier) ≫ h.f.arrow)
  rw [MonoidalClosed.uncurry_eq] at hh
  change (X.A.carrier ◁ curryCode h) ≫ _ = _ at hh
  calc
    _ = lift x b ≫ ((X.A.carrier ◁ curryCode h) ≫ (ihom.ev X.A.carrier).app Y.A.carrier) := by
      rw [← Category.assoc, lift_whiskerLeft]
    _ = _ := by rw [hh, ← Category.assoc, comp_lift, lift_snd, lift_fst]

private theorem curryCode_mono {B X Y : D.Algebra} (h : D.productAlgebra B X ⟶ Y) :
    (OmegaCat.functorLocus X.A Y.A).Factors (curryCode h) := by
  apply (OmegaCat.functorLocus_holds ..).mpr
  intro T b x y hxy
  rw [eval_curryCode, eval_curryCode]
  apply h.f.map_rel
  exact (OmegaCat.product_relates ..).mpr (by
    simpa only [lift_fst, lift_snd] using And.intro (B.A.refl b) hxy)

private def curryMonotone {B X Y : D.Algebra} (h : D.productAlgebra B X ⟶ Y) :
    B.A.carrier ⟶ D.codes X Y :=
  (OmegaCat.functorLocus X.A Y.A).factorThru _ (curryCode_mono h)

private theorem eval_curryMonotone {B X Y : D.Algebra} (h : D.productAlgebra B X ⟶ Y)
    (b : Γ ⟶ B.A.carrier) (x : Γ ⟶ X.A.carrier) :
    OmegaCat.evalAt x (b ≫ curryMonotone h ≫ (OmegaCat.functorLocus X.A Y.A).arrow) =
      lift b x ≫ h.f.arrow := by
  have hs : curryMonotone h ≫ (OmegaCat.functorLocus X.A Y.A).arrow = curryCode h :=
    Subobject.factorThru_arrow _ _ _
  rw [hs, eval_curryCode]

/-- Every slice `h_c = h(c, −)` is an algebra map, uniformly in `c`. -/
private theorem curryMonotone_preserves (hD : D.HasProducts) {B X Y : D.Algebra}
    (h : D.productAlgebra B X ⟶ Y) : (D.functionLocus X Y).Factors (curryMonotone h) := by
  apply (D.functionLocus_holds ..).mpr
  intro T b J
  have hl : lift J (b ≫ curryMonotone h) ≫ D.evaluateSup X Y =
      lift b (J ≫ X.a.arrow) ≫ h.f.arrow := by
    simp only [evaluateSup, OmegaCat.comp_evalAt, Category.assoc, lift_fst_assoc,
      lift_snd_assoc]
    exact eval_curryMonotone ..
  have hle (z : T ⟶ Y.A.carrier) :
      Y.A.relates (lift J (b ≫ curryMonotone h) ≫ D.evaluateSup X Y) z ↔
      Y.A.relates (lift J (b ≫ curryMonotone h) ≫ D.supEvaluate X Y) z := by
    rw [hl, productMap_right_le hD, supEvaluate_le]
    have he {U : C} (e : U ⟶ T) (x : U ⟶ X.A.carrier) :
        OmegaCat.evalAt x (e ≫ (b ≫ curryMonotone h) ≫ (OmegaCat.functorLocus X.A Y.A).arrow) =
          lift (e ≫ b) x ≫ h.f.arrow := by
      simpa only [Category.assoc] using eval_curryMonotone h (e ≫ b) x
    simp only [he]
  exact D.algebra_separated Y ((hle _).mpr (Y.A.refl _)) ((hle _).mp (Y.A.refl _))

private def curryArrow (hD : D.HasProducts) {B X Y : D.Algebra}
    (h : D.productAlgebra B X ⟶ Y) : B.A.carrier ⟶ (D.functionObject X Y).carrier :=
  (D.functionLocus X Y).factorThru _ (curryMonotone_preserves hD h)

private theorem value_curryArrow (hD : D.HasProducts) {B X Y : D.Algebra}
    (h : D.productAlgebra B X ⟶ Y) (b : Γ ⟶ B.A.carrier) (x : Γ ⟶ X.A.carrier) :
    D.valueAt X Y (b ≫ curryArrow hD h) x = lift b x ≫ h.f.arrow := by
  have he : curryArrow hD h ≫ (D.functionLocus X Y).arrow = curryMonotone h :=
    Subobject.factorThru_arrow _ _ _
  have he' := congrArg (fun k => b ≫ k ≫ (OmegaCat.functorLocus X.A Y.A).arrow) he
  simp only [Category.assoc] at he'
  simp only [valueAt, functionCode, Category.assoc, he', eval_curryMonotone]

private def curryFunctor (hD : D.HasProducts) {B X Y : D.Algebra}
    (h : D.productAlgebra B X ⟶ Y) : B.A ⟶ (D.functionAlgebra X Y).A :=
  OmegaFunctor.ofArrow (curryArrow hD h) (by
    intro T a b hab
    apply (D.pointwise_iff ..).mpr
    intro U e x
    rw [← Category.assoc e, ← Category.assoc e, value_curryArrow, value_curryArrow]
    apply h.f.map_rel
    exact (OmegaCat.product_relates ..).mpr (by
      simpa only [lift_fst, lift_snd] using And.intro (B.A.reindex e hab) (X.A.refl x)))

/-- Theorem 12.2: the transpose `λh : C → [A, B]` is an algebra map. -/
def curry (hD : D.HasProducts) {B X Y : D.Algebra} (h : D.productAlgebra B X ⟶ Y) :
    B ⟶ D.functionAlgebra X Y where
  f := curryFunctor hD h
  h := by
    apply (D.preservesSup_iff (X := B) (Y := D.functionAlgebra X Y) _).mpr
    intro T I g
    change (D.functionObject X Y).relates (I ≫ B.a.arrow ≫ curryArrow hD h) g ↔ _
    rw [D.pointwise_iff X Y]
    constructor
    · intro hle U e b hb
      apply (D.pointwise_iff X Y ..).mpr
      intro V d x
      have h' := hle (d ≫ e) x
      rw [← Category.assoc (_ ≫ _), ← Category.assoc (_ ≫ I), value_curryArrow] at h'
      have hh := (productMap_left_le hD h ((d ≫ e) ≫ I) x
        (D.valueAt X Y ((d ≫ e) ≫ g) x)).mp h' (𝟙 V) (d ≫ b)
      simp only [Category.id_comp, Category.assoc] at hh
      change Y.A.relates (D.valueAt X Y (d ≫ (b ≫ curryArrow hD h)) x)
        (D.valueAt X Y (d ≫ e ≫ g) x)
      rw [← Category.assoc d, value_curryArrow]
      exact hh (by simpa only [Category.assoc] using D.mem_reindex hb d)
    · intro hle U e x
      rw [← Category.assoc e, ← Category.assoc (e ≫ I), value_curryArrow,
        productMap_left_le hD]
      intro V d b hb
      have h' := hle (d ≫ e) b (by simpa only [Category.assoc] using hb)
      have hv := (D.pointwise_iff X Y ..).mp h' (𝟙 V) (d ≫ x)
      simpa only [curryFunctor, OmegaFunctor.ofArrow, Category.id_comp, value_curryArrow,
        comp_valueAt, Category.assoc] using hv

@[simp] theorem value_curry (hD : D.HasProducts) {B X Y : D.Algebra}
    (h : D.productAlgebra B X ⟶ Y) (b : Γ ⟶ B.A.carrier) (x : Γ ⟶ X.A.carrier) :
    D.valueAt X Y (b ≫ (curry hD h).f.arrow) x = lift b x ≫ h.f.arrow :=
  value_curryArrow hD h b x

/-- Application: `g ↦ ev ∘ (g × id)`. -/
def uncurry {B X Y : D.Algebra} (g : B ⟶ D.functionAlgebra X Y) :
    D.productAlgebra B X ⟶ Y :=
  D.productLift (D.productFirst B X ≫ g) (D.productSecond B X) ≫ D.eval X Y

@[simp] theorem value_uncurry {B X Y : D.Algebra} (g : B ⟶ D.functionAlgebra X Y)
    (b : Γ ⟶ B.A.carrier) (x : Γ ⟶ X.A.carrier) :
    lift b x ≫ (uncurry g).f.arrow = D.valueAt X Y (b ≫ g.f.arrow) x := by
  change lift b x ≫ lift (fst _ _ ≫ g.f.arrow) (snd _ _) ≫ D.valueAt X Y (fst _ _) (snd _ _) = _
  rw [← Category.assoc (lift b x), comp_lift, lift_fst_assoc, lift_snd, comp_valueAt]
  let k : Γ ⟶ (D.functionObject X Y).carrier := b ≫ g.f.arrow
  change D.valueAt X Y (lift k x ≫ fst (D.functionObject X Y).carrier X.A.carrier)
    (lift k x ≫ snd (D.functionObject X Y).carrier X.A.carrier) = D.valueAt X Y k x
  rw [lift_fst, lift_snd]

/-- Extensionality in the exponential. -/
theorem function_hom_ext {B X Y : D.Algebra} {f g : B ⟶ D.functionAlgebra X Y}
    (h : ∀ ⦃T : C⦄ (b : T ⟶ B.A.carrier) (x : T ⟶ X.A.carrier),
      D.valueAt X Y (b ≫ f.f.arrow) x = D.valueAt X Y (b ≫ g.f.arrow) x) : f = g := by
  apply Monad.Algebra.Hom.ext
  apply OmegaFunctor.ext
  apply D.algebra_separated (D.functionAlgebra X Y)
  · apply (D.pointwise_iff ..).mpr
    intro T b x
    rw [h]
    exact Y.A.refl _
  · apply (D.pointwise_iff ..).mpr
    intro T b x
    rw [h]
    exact Y.A.refl _

@[simp] theorem uncurry_curry (hD : D.HasProducts) {B X Y : D.Algebra}
    (h : D.productAlgebra B X ⟶ Y) : uncurry (curry hD h) = h := by
  apply Monad.Algebra.Hom.ext
  apply OmegaFunctor.ext
  have hh := (value_uncurry (curry hD h) (fst B.A.carrier X.A.carrier)
    (snd B.A.carrier X.A.carrier)).trans (value_curry hD h (fst _ _) (snd _ _))
  simpa only [lift_fst_snd, Category.id_comp] using hh

@[simp] theorem curry_uncurry (hD : D.HasProducts) {B X Y : D.Algebra}
    (g : B ⟶ D.functionAlgebra X Y) : curry hD (uncurry g) = g := by
  apply function_hom_ext
  intro T b x
  rw [value_curry, value_uncurry]

/-- Transposition, a bijection between algebra maps `B × A → C` and `B → [A, C]`. -/
def exponentialHomEquiv (hD : D.HasProducts) (B X Y : D.Algebra) :
    (D.productAlgebra B X ⟶ Y) ≃ (B ⟶ D.functionAlgebra X Y) where
  toFun := curry hD
  invFun := uncurry
  left_inv := uncurry_curry hD
  right_inv := curry_uncurry hD

variable (D)

/-- `− × A` on algebras. -/
abbrev times (X : D.Algebra) : D.Algebra ⥤ D.Algebra where
  obj B := D.productAlgebra B X
  map {A B} f := D.productLift (D.productFirst A X ≫ f) (D.productSecond A X)
  map_id B := by
    apply D.product_hom_ext
    · simp only [productLift_first, Category.comp_id, Category.id_comp]
    · simp only [productLift_second, Category.id_comp]
  map_comp f g := by
    apply D.product_hom_ext
    · simp only [productLift_first, Category.assoc]
      rw [reassoc_of% productLift_first, Category.assoc]
    · simp only [Category.assoc, productLift_second]

variable {D}

private theorem exponential_natural (hD : D.HasProducts) (X A B Y : D.Algebra) (f : A ⟶ B)
    (h : D.productAlgebra B X ⟶ Y) :
    exponentialHomEquiv hD A X Y ((D.times X).map f ≫ h) =
      f ≫ exponentialHomEquiv hD B X Y h := by
  apply function_hom_ext
  intro T b x
  change D.valueAt X Y (b ≫ (curry hD ((D.times X).map f ≫ h)).f.arrow) x =
    D.valueAt X Y (b ≫ f.f.arrow ≫ (curry hD h).f.arrow) x
  rw [value_curry, ← Category.assoc b, value_curry]
  change lift b x ≫ lift (fst _ _ ≫ f.f.arrow) (snd _ _) ≫ h.f.arrow = _
  rw [← Category.assoc (lift b x), comp_lift, lift_fst_assoc, lift_snd]

/-- The exponential functor `[A, −]`. -/
def exponential (hD : D.HasProducts) (X : D.Algebra) : D.Algebra ⥤ D.Algebra :=
  Adjunction.rightAdjointOfEquiv (F := D.times X) (G_obj := D.functionAlgebra X)
    (fun B Y => exponentialHomEquiv hD B X Y) (exponential_natural hD X)

/-- Theorem 12.2: `− × A ⊣ [A, −]`. -/
def exponentialAdjunction (hD : D.HasProducts) (X : D.Algebra) :
    D.times X ⊣ exponential hD X :=
  Adjunction.adjunctionOfEquivRight (F := D.times X) (G_obj := D.functionAlgebra X)
    (fun B Y => exponentialHomEquiv hD B X Y) (exponential_natural hD X)

/-- Theorem 12.2: for a submonad closed under products of selected ideals, the category of
algebras is cartesian closed with the chosen exponentials `[A, B]`. -/
@[instance_reducible] def algebraMonoidalClosed (hD : D.HasProducts) :
    @MonoidalClosed D.Algebra _ D.algebraCartesian.toMonoidalCategory := by
  letI := D.algebraCartesian
  letI := BraidedCategory.ofCartesianMonoidalCategory (C := D.Algebra)
  refine ⟨fun X => ⟨exponential hD X, (exponentialAdjunction hD X).ofNatIsoLeft ?_⟩⟩
  refine (NatIso.ofComponents (fun B => Iso.refl (D.productAlgebra B X)) ?_).trans
    (BraidedCategory.tensorLeftIsoTensorRight X).symm
  intro B Y f
  change D.productLift (D.productFirst B X ≫ f) (D.productSecond B X) ≫
      𝟙 (D.productAlgebra Y X) = 𝟙 (D.productAlgebra B X) ≫ (f ▷ X)
  rw [Category.comp_id, Category.id_comp]
  apply D.product_hom_ext
  · exact (D.productLift_first ..).trans (whiskerRight_fst f X).symm
  · exact (D.productLift_second ..).trans (whiskerRight_snd f X).symm

end IdealSubmonad

/-! ## Theorem 12.2 for `JΣ` -/

namespace Admitted

open CategoryTheory

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω : C}

/-- The finite products of `AΣ`. -/
abbrev algebraCartesian (ρ : SubobjectRepresentableBy Ω) (σ : Subobject Ω) :
    CartesianMonoidalCategory (submonad ρ σ).Algebra :=
  (submonad ρ σ).algebraCartesian

/-- Theorem 12.2: `AΣ` is cartesian closed. Its exponential `[A, B]Σ` is the internal poset
of `JΣ`-algebra maps, with pointwise order and pointwise admitted suprema. -/
@[instance_reducible] def algebraMonoidalClosed (ρ : SubobjectRepresentableBy Ω)
    (σ : Subobject Ω) :
    @MonoidalClosed (submonad ρ σ).Algebra _ (algebraCartesian ρ σ).toMonoidalCategory :=
  IdealSubmonad.algebraMonoidalClosed (hasProducts σ)

end Admitted

end EffectiveDomainTheory
