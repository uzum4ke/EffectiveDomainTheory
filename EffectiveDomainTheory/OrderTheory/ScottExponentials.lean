import EffectiveDomainTheory.OrderTheory.ScottFunctionObjects

/-! # Cartesian closure of internal dcpos (Proposition 8.8) -/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

universe u v

namespace EffectiveDomainTheory.Scott

open CategoryTheory CategoryTheory.Limits Ideal
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open IndexedLogic

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω Γ : C} {ρ : SubobjectRepresentableBy Ω}

theorem value_relates (D E : Algebra ρ) {f g : Γ ⟶ (functionObject D E).carrier}
    {x y : Γ ⟶ D.A.carrier} (hfg : (functionObject D E).relates f g) (hxy : D.A.relates x y) :
    E.A.relates (valueAt D E f x) (valueAt D E g y) := by
  have hf := (pointwise_iff D E f g).mp hfg (𝟙 Γ) x
  have hg := (OmegaCat.functorLocus_holds ..).mp
    (Subobject.factors_comp_arrow (g ≫ (locus D E).arrow)) (𝟙 Γ) x y hxy
  exact E.A.trans (by simpa only [Category.id_comp] using hf)
    (by simpa only [valueAt, functionCode, Category.id_comp, Category.assoc] using hg)

private def jointEval (D E : Algebra ρ) : (functionObject D E).product D.A ⟶ E.A :=
  OmegaFunctor.ofArrow (valueAt D E (fst _ _) (snd _ _)) (by
    intro T a b hab
    have h := (OmegaCat.product_relates ..).mp hab
    simpa only [comp_valueAt] using value_relates D E h.1 h.2)

/-- Evaluation is Scott-continuous jointly, not just separately. The
diagonal of a directed ideal is cofinal among pairs of projected members. -/
def eval (D E : Algebra ρ) : productDcpo (functionDcpo D E) D ⟶ E where
  f := jointEval D E
  h := by
    apply (scott_iff_le (D := productDcpo (functionDcpo D E) D) (E := E) _).mpr
    intro T I z
    let F := functionDcpo D E
    let K : T ⟶ (obj F.A).carrier := I ≫ (completionFunctor.map (F.A.first D.A)).arrow
    let J : T ⟶ (obj D.A).carrier := I ≫ (completionFunctor.map (F.A.second D.A)).arrow
    have hs : I ≫ (productDcpo F D).a.arrow ≫ (jointEval D E).arrow =
        valueAt D E (K ≫ F.a.arrow) (J ≫ D.a.arrow) := by
      change I ≫ (productDcpo F D).a.arrow ≫ valueAt D E (fst _ _) (snd _ _) = _
      rw [← Category.assoc, comp_valueAt]
      simp only [Category.assoc, product_sup_fst, product_sup_snd, K, J]
    rw [hs, value_functionSup D E K, pointwiseValue_sup_le]
    constructor
    · intro h U e p hp
      have hx : Mem D.A (p ≫ snd F.A.carrier D.A.carrier) (e ≫ J) := by
        dsimp only [J]
        rw [← Category.assoc e]
        exact mem_lowerImage_of_mem (F.A.second D.A) hp
      have hf : Mem F.A (p ≫ fst F.A.carrier D.A.carrier) (e ≫ K) := by
        dsimp only [K]
        rw [← Category.assoc e]
        exact mem_lowerImage_of_mem (F.A.first D.A) hp
      have hv := (pointwiseValue_le ..).mp (h e _ hx) (𝟙 U) (p ≫ fst _ _)
      simp only [Category.id_comp] at hv
      change E.A.relates (p ≫ valueAt D E (fst _ _) (snd _ _)) (e ≫ z)
      rw [comp_valueAt]
      exact hv hf
    · intro h U e x hx
      apply (pointwiseValue_le ..).mpr
      intro V d g hg
      have hJ : Mem D.A (d ≫ x)
        (((d ≫ e) ≫ I) ≫ (completionFunctor.map (F.A.second D.A)).arrow) := by
        simpa only [J, Category.assoc] using mem_reindex D.A hx d
      have hK : Mem F.A g (((d ≫ e) ≫ I) ≫ (completionFunctor.map (F.A.first D.A)).arrow) := by
        change Mem (functionObject D E) g _
        simpa only [K, Category.assoc] using hg
      obtain ⟨W, b, hb, p, hp, hp₁, hp₂⟩ := projected_pair F D ((d ≫ e) ≫ I) g (d ≫ x) hK hJ
      apply E.A.reflect b
      rw [comp_valueAt]
      exact E.A.trans (value_relates D E hp₁ hp₂) (by
        have hp' : Mem (F.A.product D.A) p ((b ≫ d ≫ e) ≫ I) := by
          simpa only [Category.assoc] using hp
        change E.A.relates (valueAt D E (p ≫ fst (functionObject D E).carrier D.A.carrier)
          (p ≫ snd (functionObject D E).carrier D.A.carrier)) _
        simpa only [jointEval, OmegaFunctor.ofArrow, comp_valueAt, Category.assoc] using
          h (b ≫ d ≫ e) p hp')

private theorem productMap_le {B D E : Algebra ρ} (h : productDcpo B D ⟶ E)
    (I : Γ ⟶ (obj B.A).carrier) (J : Γ ⟶ (obj D.A).carrier) (z : Γ ⟶ E.A.carrier) :
    E.A.relates (lift (I ≫ B.a.arrow) (J ≫ D.a.arrow) ≫ h.f.arrow) z ↔
      ∀ ⦃T : C⦄ (e : T ⟶ Γ) (b : T ⟶ B.A.carrier) (x : T ⟶ D.A.carrier),
        Mem B.A b (e ≫ I) → Mem D.A x (e ≫ J) →
          E.A.relates (lift b x ≫ h.f.arrow) (e ≫ z) := by
  have hh := (scott_iff_le (D := productDcpo B D) (E := E) h.f).mp h.h
    (lift I J ≫ productIdeal B.A D.A) z
  rw [← Category.assoc (lift I J ≫ productIdeal B.A D.A), productIdeal_sup] at hh
  refine hh.trans ⟨?_, ?_⟩
  · intro hb T e b x hb' hx'
    apply hb e (lift b x)
    change Mem (B.A.product D.A) _ _
    rw [← Category.assoc e, comp_lift, mem_productIdeal, lift_fst, lift_snd]
    exact ⟨hb', hx'⟩
  · intro hb T e p hp
    change Mem (B.A.product D.A) p _ at hp
    rw [← Category.assoc e, comp_lift, mem_productIdeal] at hp
    simpa only [lift_comp_fst_snd] using hb e _ _ hp.1 hp.2

private theorem principal_sup (D : Algebra ρ) (x : Γ ⟶ D.A.carrier) :
    (x ≫ (yoneda D.A).arrow) ≫ D.a.arrow = x := by
  have hu := congrArg (fun f : D.A ⟶ D.A => x ≫ f.arrow) D.unit
  simpa only [OmegaFunctor.arrow_comp, OmegaFunctor.arrow_id, Category.comp_id, Category.assoc]
    using hu

private theorem productMap_right_le {B D E : Algebra ρ} (h : productDcpo B D ⟶ E)
    (b : Γ ⟶ B.A.carrier) (J : Γ ⟶ (obj D.A).carrier) (z : Γ ⟶ E.A.carrier) :
    E.A.relates (lift b (J ≫ D.a.arrow) ≫ h.f.arrow) z ↔
      ∀ ⦃T : C⦄ (e : T ⟶ Γ) (x : T ⟶ D.A.carrier), Mem D.A x (e ≫ J) →
        E.A.relates (lift (e ≫ b) x ≫ h.f.arrow) (e ≫ z) := by
  rw [← principal_sup B b, productMap_le]
  simp only [principal_sup, ← Category.assoc _ b, mem_yoneda]
  constructor
  · exact fun he _ e x hx => he e _ x (B.A.refl _) hx
  · intro he T e p x hp hx
    have hmono : (B.A.product D.A).relates (lift p x) (lift (e ≫ b) x) := by
      rw [OmegaCat.product_relates, lift_fst, lift_fst, lift_snd, lift_snd]
      exact ⟨hp, D.A.refl x⟩
    exact E.A.trans (h.f.map_rel hmono) (he e x hx)

private theorem productMap_left_le {B D E : Algebra ρ} (h : productDcpo B D ⟶ E)
    (I : Γ ⟶ (obj B.A).carrier) (x : Γ ⟶ D.A.carrier) (z : Γ ⟶ E.A.carrier) :
    E.A.relates (lift (I ≫ B.a.arrow) x ≫ h.f.arrow) z ↔
      ∀ ⦃T : C⦄ (e : T ⟶ Γ) (b : T ⟶ B.A.carrier), Mem B.A b (e ≫ I) →
        E.A.relates (lift b (e ≫ x) ≫ h.f.arrow) (e ≫ z) := by
  rw [← principal_sup D x, productMap_le]
  simp only [principal_sup, ← Category.assoc _ x, mem_yoneda]
  constructor
  · exact fun he _ e b hb => he e b _ hb (D.A.refl _)
  · intro he T e p y hp hy
    have hmono : (B.A.product D.A).relates (lift p y) (lift p (e ≫ x)) := by
      rw [OmegaCat.product_relates, lift_fst, lift_fst, lift_snd, lift_snd]
      exact ⟨B.A.refl p, hy⟩
    exact E.A.trans (h.f.map_rel hmono) (he e p hp)

private def curryCode {B D E : Algebra ρ} (h : productDcpo B D ⟶ E) :
    B.A.carrier ⟶ OmegaCat.FunctionSpace D.A E.A :=
  MonoidalClosed.curry (lift (snd _ _) (fst _ _) ≫ h.f.arrow)

private theorem eval_curryCode {B D E : Algebra ρ} (h : productDcpo B D ⟶ E)
    (b : Γ ⟶ B.A.carrier) (x : Γ ⟶ D.A.carrier) :
    OmegaCat.evalAt x (b ≫ curryCode h) = lift b x ≫ h.f.arrow := by
  have hh := MonoidalClosed.uncurry_curry
    (lift (snd D.A.carrier B.A.carrier) (fst D.A.carrier B.A.carrier) ≫ h.f.arrow)
  rw [MonoidalClosed.uncurry_eq] at hh
  change (D.A.carrier ◁ curryCode h) ≫ _ = _ at hh
  calc
    _ = lift x b ≫ ((D.A.carrier ◁ curryCode h) ≫ (ihom.ev D.A.carrier).app E.A.carrier) := by
      rw [← Category.assoc, lift_whiskerLeft]
    _ = _ := by rw [hh, ← Category.assoc, comp_lift, lift_snd, lift_fst]

private theorem curryCode_mono {B D E : Algebra ρ} (h : productDcpo B D ⟶ E) :
    (OmegaCat.functorLocus D.A E.A).Factors (curryCode h) := by
  apply (OmegaCat.functorLocus_holds ..).mpr
  intro T b x y hxy
  rw [eval_curryCode, eval_curryCode]
  apply h.f.map_rel
  exact (OmegaCat.product_relates ..).mpr (by
    simpa only [lift_fst, lift_snd] using And.intro (B.A.refl b) hxy)

private def curryMonotone {B D E : Algebra ρ} (h : productDcpo B D ⟶ E) : B.A.carrier ⟶ codes D E :=
  (OmegaCat.functorLocus D.A E.A).factorThru _ (curryCode_mono h)

private theorem eval_curryMonotone {B D E : Algebra ρ} (h : productDcpo B D ⟶ E)
    (b : Γ ⟶ B.A.carrier) (x : Γ ⟶ D.A.carrier) :
    OmegaCat.evalAt x (b ≫ curryMonotone h ≫ (OmegaCat.functorLocus D.A E.A).arrow) =
      lift b x ≫ h.f.arrow := by
  have hs : curryMonotone h ≫ (OmegaCat.functorLocus D.A E.A).arrow = curryCode h :=
    Subobject.factorThru_arrow _ _ _
  rw [hs, eval_curryCode]

private theorem curryMonotone_scott {B D E : Algebra ρ} (h : productDcpo B D ⟶ E) :
    (locus D E).Factors (curryMonotone h) := by
  apply (locus_holds ..).mpr
  intro T b J
  have hl : lift J (b ≫ curryMonotone h) ≫ evaluateSup D E =
    lift b (J ≫ D.a.arrow) ≫ h.f.arrow := by
    simp only [evaluateSup, OmegaCat.comp_evalAt, Category.assoc, lift_fst_assoc, lift_snd_assoc]
    exact eval_curryMonotone ..
  have hle (z : T ⟶ E.A.carrier) :
      E.A.relates (lift J (b ≫ curryMonotone h) ≫ evaluateSup D E) z ↔
      E.A.relates (lift J (b ≫ curryMonotone h) ≫ supEvaluate D E) z := by
    rw [hl, productMap_right_le, supEvaluate_le]
    have he {U : C} (e : U ⟶ T) (x : U ⟶ D.A.carrier) :
        OmegaCat.evalAt x (e ≫ (b ≫ curryMonotone h) ≫ (OmegaCat.functorLocus D.A E.A).arrow) =
          lift (e ≫ b) x ≫ h.f.arrow := by
      simpa only [Category.assoc] using eval_curryMonotone h (e ≫ b) x
    simp only [he]
  exact algebra_separated E ((hle _).mpr (E.A.refl _)) ((hle _).mp (E.A.refl _))

private def curryArrow {B D E : Algebra ρ} (h : productDcpo B D ⟶ E) :
    B.A.carrier ⟶ (functionObject D E).carrier :=
  (locus D E).factorThru _ (curryMonotone_scott h)

private theorem value_curryArrow {B D E : Algebra ρ} (h : productDcpo B D ⟶ E)
    (b : Γ ⟶ B.A.carrier) (x : Γ ⟶ D.A.carrier) :
    valueAt D E (b ≫ curryArrow h) x = lift b x ≫ h.f.arrow := by
  have he : curryArrow h ≫ (locus D E).arrow = curryMonotone h := Subobject.factorThru_arrow _ _ _
  have he' := congrArg (fun k => b ≫ k ≫ (OmegaCat.functorLocus D.A E.A).arrow) he
  simp only [Category.assoc] at he'
  simp only [valueAt, functionCode, Category.assoc, he', eval_curryMonotone]

private def curryFunctor {B D E : Algebra ρ} (h : productDcpo B D ⟶ E) :
    B.A ⟶ (functionDcpo D E).A :=
  OmegaFunctor.ofArrow (curryArrow h) (by
    intro T a b hab
    apply (pointwise_iff ..).mpr
    intro U e x
    rw [← Category.assoc e, ← Category.assoc e, value_curryArrow, value_curryArrow]
    apply h.f.map_rel
    exact (OmegaCat.product_relates ..).mpr (by
      simpa only [lift_fst, lift_snd] using And.intro (B.A.reindex e hab) (D.A.refl x)))

/-- Currying a Scott map into the represented Scott function object. -/
def curry {B D E : Algebra ρ} (h : productDcpo B D ⟶ E) : B ⟶ functionDcpo D E where
  f := curryFunctor h
  h := by
    apply (scott_iff_le (D := B) (E := functionDcpo D E) _).mpr
    intro T I g
    change (functionObject D E).relates (I ≫ B.a.arrow ≫ curryArrow h) g ↔ _
    rw [pointwise_iff D E]
    constructor
    · intro hle U e b hb
      apply (pointwise_iff D E ..).mpr
      intro V d x
      have h' := hle (d ≫ e) x
      rw [← Category.assoc (_ ≫ _), ← Category.assoc (_ ≫ I), value_curryArrow] at h'
      have hh := (productMap_left_le h ((d ≫ e) ≫ I) x (valueAt D E ((d ≫ e) ≫ g) x)).mp h'
        (𝟙 V) (d ≫ b)
      simp only [Category.id_comp, Category.assoc] at hh
      change E.A.relates (valueAt D E (d ≫ (b ≫ curryArrow h)) x) (valueAt D E (d ≫ e ≫ g) x)
      rw [← Category.assoc d, value_curryArrow]
      exact hh (by simpa only [Category.assoc] using mem_reindex B.A hb d)
    · intro hle U e x
      rw [← Category.assoc e, ← Category.assoc (e ≫ I), value_curryArrow, productMap_left_le]
      intro V d b hb
      have h' := hle (d ≫ e) b (by simpa only [Category.assoc] using hb)
      have hv := (pointwise_iff D E ..).mp h' (𝟙 V) (d ≫ x)
      simpa only [curryFunctor, OmegaFunctor.ofArrow, Category.id_comp, value_curryArrow,
        comp_valueAt, Category.assoc] using hv

@[simp] theorem value_curry {B D E : Algebra ρ} (h : productDcpo B D ⟶ E)
    (b : Γ ⟶ B.A.carrier) (x : Γ ⟶ D.A.carrier) :
    valueAt D E (b ≫ (curry h).f.arrow) x = lift b x ≫ h.f.arrow := value_curryArrow h b x

def uncurry {B D E : Algebra ρ} (g : B ⟶ functionDcpo D E) : productDcpo B D ⟶ E :=
  productLift (productFirst B D ≫ g) (productSecond B D) ≫ eval D E

@[simp] theorem value_uncurry {B D E : Algebra ρ} (g : B ⟶ functionDcpo D E)
    (b : Γ ⟶ B.A.carrier) (x : Γ ⟶ D.A.carrier) :
    lift b x ≫ (uncurry g).f.arrow = valueAt D E (b ≫ g.f.arrow) x := by
  change lift b x ≫ lift (fst _ _ ≫ g.f.arrow) (snd _ _) ≫ valueAt D E (fst _ _) (snd _ _) = _
  rw [← Category.assoc (lift b x), comp_lift, lift_fst_assoc, lift_snd, comp_valueAt]
  let k : Γ ⟶ (functionObject D E).carrier := b ≫ g.f.arrow
  change valueAt D E (lift k x ≫ fst (functionObject D E).carrier D.A.carrier)
    (lift k x ≫ snd (functionObject D E).carrier D.A.carrier) = valueAt D E k x
  rw [lift_fst, lift_snd]

private theorem function_hom_ext {B D E : Algebra ρ} {f g : B ⟶ functionDcpo D E}
    (h : ∀ ⦃T : C⦄ (b : T ⟶ B.A.carrier) (x : T ⟶ D.A.carrier),
      valueAt D E (b ≫ f.f.arrow) x = valueAt D E (b ≫ g.f.arrow) x) : f = g := by
  apply Monad.Algebra.Hom.ext
  apply OmegaFunctor.ext
  apply algebra_separated (functionDcpo D E)
  · apply (pointwise_iff ..).mpr
    intro T b x
    rw [h]
    exact E.A.refl _
  · apply (pointwise_iff ..).mpr
    intro T b x
    rw [h]
    exact E.A.refl _

@[simp] theorem uncurry_curry {B D E : Algebra ρ} (h : productDcpo B D ⟶ E) :
    uncurry (curry h) = h := by
  apply Monad.Algebra.Hom.ext
  apply OmegaFunctor.ext
  have hh := (value_uncurry (curry h) (fst B.A.carrier D.A.carrier)
    (snd B.A.carrier D.A.carrier)).trans
    (value_curry h (fst _ _) (snd _ _))
  simpa only [lift_fst_snd, Category.id_comp] using hh

@[simp] theorem curry_uncurry {B D E : Algebra ρ} (g : B ⟶ functionDcpo D E) :
    curry (uncurry g) = g := by
  apply function_hom_ext
  intro T b x
  rw [value_curry, value_uncurry]

def exponentialHomEquiv (B D E : Algebra ρ) :
    (productDcpo B D ⟶ E) ≃ (B ⟶ functionDcpo D E) where
  toFun := curry
  invFun := uncurry
  left_inv := uncurry_curry
  right_inv := curry_uncurry

abbrev times (D : Algebra ρ) : Algebra ρ ⥤ Algebra ρ where
  obj B := productDcpo B D
  map {A B} f := productLift (productFirst A D ≫ f) (productSecond A D)
  map_id B := by
    apply product_hom_ext
    · simp only [productLift_first, Category.comp_id, Category.id_comp]
    · simp only [productLift_second, Category.id_comp]
  map_comp f g := by
    apply product_hom_ext
    · simp only [productLift_first, Category.assoc]
      rw [reassoc_of% productLift_first, Category.assoc]
    · simp only [Category.assoc, productLift_second]

private theorem exponential_natural (D A B E : Algebra ρ) (f : A ⟶ B) (h : productDcpo B D ⟶ E) :
    exponentialHomEquiv A D E ((times D).map f ≫ h) = f ≫ exponentialHomEquiv B D E h := by
  apply function_hom_ext
  intro T b x
  change valueAt D E (b ≫ (curry ((times D).map f ≫ h)).f.arrow) x =
    valueAt D E (b ≫ f.f.arrow ≫ (curry h).f.arrow) x
  rw [value_curry, ← Category.assoc b, value_curry]
  change lift b x ≫ lift (fst _ _ ≫ f.f.arrow) (snd _ _) ≫ h.f.arrow = _
  rw [← Category.assoc (lift b x), comp_lift, lift_fst_assoc, lift_snd]

def exponential (D : Algebra ρ) : Algebra ρ ⥤ Algebra ρ :=
  Adjunction.rightAdjointOfEquiv (F := times D) (G_obj := functionDcpo D)
    (fun B E => exponentialHomEquiv B D E) (exponential_natural D)

/-- The exponential adjunction, for the chosen binary products of Scott dcpos. -/
def exponentialAdjunction (D : Algebra ρ) : times D ⊣ exponential D :=
  Adjunction.adjunctionOfEquivRight (F := times D) (G_obj := functionDcpo D)
    (fun B E => exponentialHomEquiv B D E) (exponential_natural D)

omit [MonoidalClosed C] in
private theorem unit_relates (x y : Γ ⟶ (OmegaCat.unitCategory ρ).carrier) :
    (OmegaCat.unitCategory ρ).relates x y := by
  have hm : (OmegaCat.unitCategory ρ).matrix = (⊤ : Subobject (𝟙_ C ⊗ 𝟙_ C)) :=
    ρ.homEquiv.apply_symm_apply _
  change (OmegaCat.unitCategory ρ).matrix.Factors (lift x y)
  rw [hm]
  exact holds_top _

def terminalDcpo (ρ : SubobjectRepresentableBy Ω) : Algebra ρ := by
  let U := OmegaCat.unitCategory ρ
  let sup : obj U ⟶ U := OmegaFunctor.ofArrow (toUnit _) (fun _ _ _ _ => unit_relates ..)
  exact algebraOfSup sup (fun _ x y _ _ => isTerminalTensorUnit.hom_ext x y) (by
    apply (OmegaFunctor.isAdjoint_iff ..).mpr
    intro T I x
    rw [relates_iff]
    simp only [← Category.assoc, mem_yoneda]
    exact ⟨fun _ _ _ _ _ => unit_relates .., fun _ => unit_relates ..⟩)

def terminalDcpoIsTerminal (ρ : SubobjectRepresentableBy Ω) : IsTerminal (terminalDcpo ρ) := by
  let t : ∀ D : Algebra ρ, D ⟶ terminalDcpo ρ := fun D =>
    { f := OmegaFunctor.ofArrow (toUnit _) (fun _ _ _ _ => unit_relates ..)
      h := OmegaFunctor.ext (isTerminalTensorUnit.hom_ext _ _) }
  exact IsTerminal.ofUniqueHom t (fun _ _ => Monad.Algebra.Hom.ext (OmegaFunctor.ext
    (isTerminalTensorUnit.hom_ext _ _)))

def productDcpoIsProduct (D E : Algebra ρ) :
    IsLimit (BinaryFan.mk (productFirst D E) (productSecond D E)) :=
  BinaryFan.isLimitMk (fun s => productLift s.fst s.snd)
    (fun s => productLift_first s.fst s.snd) (fun s => productLift_second s.fst s.snd)
    (fun s _ hl hr => product_hom_ext (hl.trans (productLift_first s.fst s.snd).symm)
      (hr.trans (productLift_second s.fst s.snd).symm))

abbrev dcpoCartesian (ρ : SubobjectRepresentableBy Ω) : CartesianMonoidalCategory (Algebra ρ) :=
  .ofChosenFiniteProducts ⟨asEmptyCone (terminalDcpo ρ), terminalDcpoIsTerminal ρ⟩
    (fun D E => ⟨BinaryFan.mk (productFirst D E) (productSecond D E), productDcpoIsProduct D E⟩)

/-- The Eilenberg–Moore category of the ordinary ideal monad is cartesian
closed with the chosen represented exponentials. -/
@[instance_reducible] def dcpoMonoidalClosed (ρ : SubobjectRepresentableBy Ω) :
    @MonoidalClosed (Algebra ρ) _ (dcpoCartesian ρ).toMonoidalCategory := by
  letI := dcpoCartesian ρ
  letI := BraidedCategory.ofCartesianMonoidalCategory (C := Algebra ρ)
  refine ⟨fun D => ⟨exponential D, (exponentialAdjunction D).ofNatIsoLeft ?_⟩⟩
  refine (NatIso.ofComponents (fun B => Iso.refl (productDcpo B D)) ?_).trans
    (BraidedCategory.tensorLeftIsoTensorRight D).symm
  intro B E f
  change productLift (productFirst B D ≫ f) (productSecond B D) ≫ 𝟙 (productDcpo E D) =
    𝟙 (productDcpo B D) ≫ (f ▷ D)
  rw [Category.comp_id, Category.id_comp]
  apply product_hom_ext
  · exact (productLift_first ..).trans (whiskerRight_fst f D).symm
  · exact (productLift_second ..).trans (whiskerRight_snd f D).symm

end EffectiveDomainTheory.Scott
