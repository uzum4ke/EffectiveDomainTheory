import EffectiveDomainTheory.Programs.PresentationFibration
import EffectiveDomainTheory.PartialFunctions.LawvereFixedPoints
import EffectiveDomainTheory.Semidecidability.Lifting
import EffectiveDomainTheory.Realizers.Signatures
import Mathlib.CategoryTheory.Quotient

/-!
# Presentation enhancement and the adequacy square (§38)

This file works over a functor `F : B ⥤ C` into a regular category with enough regular
projectives. The realizability instances are in `RelativeEnhancement`.

* `PresOver.Proj F`: presentations with projective names. It supplies implementation lifts and is
  not claimed to inherit the cartesian arrows of `PresOver F`.
* `isEquivalence_denFunctor`: the categorical content of **Theorem 38.21**. When `F` is faithful,
  projective presentations with implementations of equal denotation identified form a category
  equivalent to `B`. `isEquivalence_semFunctor` is the content of **Theorem 38.21**, where the
  semantic arrow is retained and `F` is arbitrary. `denRel_iff` compares the two relations.
* `exists_common_refinement`, `exists_refined_implementation`: independence of the choices.
* `ComputationalSignature`, `SemanticModel`, `ImplementedPresentation`: **Definition 38.20**.
* `Adequate`: the adequacy square (38.4) in `ParΣ`. `adequate_iff` separates agreement of
  definedness from agreement of values. `Adequate.compiler` is invariance under a compiler,
  `Adequate.reindex` the parameterized equation, and `adequate_coherence`,
  `semantic_eq_iff_obligations`, `code_obligations` the statements of §38.5.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe v₁ u₁ v u

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality CoherentSignature

variable {C : Type u} [Category.{v} C] {B : Type u₁} [Category.{v₁} B]

/-! ## Theorem 38.21: quotients of implementations -/

namespace PresOver

variable (F : B ⥤ C)

/-- Presentations with regular-projective names. -/
abbrev Proj := ObjectProperty.FullSubcategory fun P : PresOver F => RegularProjective P.names

/-- Two implementations have the same retained semantic component (Theorem 38.21). -/
def semRel : HomRel (Proj F) := fun _ _ φ ψ => φ.hom.base = ψ.hom.base

/-- Two implementations have the same denotation: they agree after the target interpretation
(Theorem 38.21). -/
def denRel : HomRel (Proj F) := fun _ Q φ ψ =>
  φ.hom.names ≫ Q.obj.cover = ψ.hom.names ≫ Q.obj.cover

variable {F}

/-- Equality of denotations is equality of the point maps, since the source cover is epic. -/
theorem denRel_iff {P Q : Proj F} (φ ψ : P ⟶ Q) :
    denRel F φ ψ ↔ F.map φ.hom.base = F.map ψ.hom.base := by
  have : Epi P.obj.cover := inferInstance
  rw [denRel, φ.hom.comm, ψ.hom.comm, cancel_epi]

theorem denRel_of_semRel {P Q : Proj F} {φ ψ : P ⟶ Q} (h : semRel F φ ψ) : denRel F φ ψ :=
  (denRel_iff φ ψ).mpr (congrArg F.map h)

/-- Equality of denotation is a factorization through the kernel pair of the target cover. -/
theorem denRel_iff_kernel [HasPullbacks C] {P Q : Proj F} (φ ψ : P ⟶ Q) :
    denRel F φ ψ ↔ ∃ t : P.obj.names ⟶ pullback Q.obj.cover Q.obj.cover,
      t ≫ pullback.fst _ _ = φ.hom.names ∧ t ≫ pullback.snd _ _ = ψ.hom.names :=
  (denRel_iff φ ψ).trans (same_denotation_iff φ.hom ψ.hom)

/-- When `F` is faithful, equality of denotation already detects the semantic component. -/
theorem denRel_iff_semRel [F.Faithful] {P Q : Proj F} (φ ψ : P ⟶ Q) :
    denRel F φ ψ ↔ semRel F φ ψ :=
  (denRel_iff φ ψ).trans ⟨fun h => F.map_injective h, fun h => congrArg F.map h⟩

instance : Congruence (semRel F) where
  equivalence := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩
  comp_left f _ _ h := congrArg (f.hom.base ≫ ·) h
  comp_right g h := congrArg (· ≫ g.hom.base) h

instance : Congruence (denRel F) where
  equivalence := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩
  comp_left f _ _ h := (denRel_iff _ _).mpr (by
    change F.map (f.hom.base ≫ _) = F.map (f.hom.base ≫ _)
    rw [F.map_comp, F.map_comp, (denRel_iff _ _).mp h])
  comp_right g h := (denRel_iff _ _).mpr (by
    change F.map (_ ≫ g.hom.base) = F.map (_ ≫ g.hom.base)
    rw [F.map_comp, F.map_comp, (denRel_iff _ _).mp h])

variable (F) in
/-- The projection of the quotient by the retained semantic arrow. -/
def semFunctor : CategoryTheory.Quotient (semRel F) ⥤ B :=
  CategoryTheory.Quotient.lift _ (ObjectProperty.ι _ ⋙ proj F) fun _ _ _ _ h => h

variable (F) in
/-- The projection of the quotient by equality of denotation. -/
def denFunctor [F.Faithful] : CategoryTheory.Quotient (denRel F) ⥤ B :=
  CategoryTheory.Quotient.lift _ (ObjectProperty.ι _ ⋙ proj F) fun _ _ φ ψ h =>
    (denRel_iff_semRel φ ψ).mp h

/-- Every object of `B` has a projective presentation. -/
theorem exists_proj (hC : EnoughRegularProjectives C) (b : B) : ∃ P : Proj F, P.obj.base = b := by
  obtain ⟨W, q, hW, hq⟩ := hC (F.obj b)
  exact ⟨⟨⟨b, W, q, hq⟩, hW⟩, rfl⟩

/-- **Theorem 38.21**, the categorical content. Projective presentations with the semantic arrow
retained, identified when the semantic arrows agree, are equivalent to `B`. -/
theorem isEquivalence_semFunctor (hC : EnoughRegularProjectives C) :
    (semFunctor F).IsEquivalence where
  faithful := ⟨fun {P Q} f g h => by
    obtain ⟨f, rfl⟩ := (CategoryTheory.Quotient.functor (semRel F)).map_surjective f
    obtain ⟨g, rfl⟩ := (CategoryTheory.Quotient.functor (semRel F)).map_surjective g
    exact CategoryTheory.Quotient.sound _ h⟩
  full := ⟨fun {P Q} f => by
    obtain ⟨φ, hφ⟩ := exists_implementation (P := P.as.obj) (Q := Q.as.obj) P.as.property f
    exact ⟨(CategoryTheory.Quotient.functor (semRel F)).map (ObjectProperty.homMk φ), hφ⟩⟩
  essSurj := ⟨fun b => by
    obtain ⟨P, rfl⟩ := exists_proj (F := F) hC b
    exact ⟨⟨P⟩, ⟨Iso.refl _⟩⟩⟩

/-- **Theorem 38.21**, the categorical content. When `F` is faithful, projective presentations with
implementations of equal denotation identified are equivalent to `B`. -/
theorem isEquivalence_denFunctor [F.Faithful] (hC : EnoughRegularProjectives C) :
    (denFunctor F).IsEquivalence where
  faithful := ⟨fun {P Q} f g h => by
    obtain ⟨f, rfl⟩ := (CategoryTheory.Quotient.functor (denRel F)).map_surjective f
    obtain ⟨g, rfl⟩ := (CategoryTheory.Quotient.functor (denRel F)).map_surjective g
    exact CategoryTheory.Quotient.sound _ ((denRel_iff_semRel f g).mpr h)⟩
  full := ⟨fun {P Q} f => by
    obtain ⟨φ, hφ⟩ := exists_implementation (P := P.as.obj) (Q := Q.as.obj) P.as.property f
    exact ⟨(CategoryTheory.Quotient.functor (denRel F)).map (ObjectProperty.homMk φ), hφ⟩⟩
  essSurj := ⟨fun b => by
    obtain ⟨P, rfl⟩ := exists_proj (F := F) hC b
    exact ⟨⟨P⟩, ⟨Iso.refl _⟩⟩⟩

/-! ### Independence of the choices -/

section Refinement

variable [Regular C]

/-- Two presentations of isomorphic objects have a common projective refinement, whose comparison
arrows interpret the identity and the given isomorphism. -/
theorem exists_common_refinement (hC : EnoughRegularProjectives C) (P Q : PresOver F)
    (e : P.base ≅ Q.base) : ∃ (R : Proj F) (h : R.obj.base = P.base) (a : R.obj ⟶ P)
      (b : R.obj ⟶ Q), a.base = eqToHom h ∧ b.base = eqToHom h ≫ e.hom ∧
        IsRegularEpi a.names ∧ IsRegularEpi b.names := by
  have hq : IsRegularEpi (Q.cover ≫ F.map e.inv) := isRegularEpi_comp_iso _ _
  obtain ⟨R, a, b, hR, ha, hb⟩ := PresAt.exists_projective_refinement hC
    (PresAt.mk P.cover) (PresAt.mk (Q.cover ≫ F.map e.inv))
  have wa : a.hom.left ≫ P.cover = R.obj.hom := Over.w a.hom
  have wb : b.hom.left ≫ Q.cover ≫ F.map e.inv = R.obj.hom := Over.w b.hom
  refine ⟨⟨⟨P.base, R.obj.left, R.obj.hom, R.property⟩, hR⟩, rfl,
    ⟨𝟙 _, a.hom.left, by rw [wa, F.map_id, Category.comp_id]⟩,
    ⟨e.hom, b.hom.left, ?_⟩, rfl, (Category.id_comp _).symm, ha, hb⟩
  refine Eq.trans ?_ (congrArg (· ≫ F.map e.hom) wb)
  simp [← F.map_comp]

/-- **Theorem 38.21**, independence of the choices. Two implementations of one semantic arrow
between two systems of covers are compared by an implementation on common projective
refinements. -/
theorem exists_refined_implementation (hC : EnoughRegularProjectives C) {P P' Q Q' : PresOver F}
    (hP : P.base = P'.base) (hQ : Q.base = Q'.base) (φ : P ⟶ Q) (φ' : P' ⟶ Q')
    (h : φ.base ≫ eqToHom hQ = eqToHom hP ≫ φ'.base) :
    ∃ (R S : Proj F) (a : R.obj ⟶ P) (a' : R.obj ⟶ P') (b : S.obj ⟶ Q) (b' : S.obj ⟶ Q')
      (ψ : R ⟶ S), IsRegularEpi a.names ∧ IsRegularEpi a'.names ∧ IsRegularEpi b.names ∧
        IsRegularEpi b'.names ∧ (ψ.hom ≫ b).base = (a ≫ φ).base ∧
          (ψ.hom ≫ b').base = (a' ≫ φ').base := by
  obtain ⟨R, hR, a, a', ha, ha', ea, ea'⟩ := exists_common_refinement hC P P' (eqToIso hP)
  obtain ⟨S, hS, b, b', hb, hb', eb, eb'⟩ := exists_common_refinement hC Q Q' (eqToIso hQ)
  obtain ⟨ψ, hψ⟩ := exists_implementation (Q := S.obj) R.property
    (eqToHom hR ≫ φ.base ≫ eqToHom hS.symm)
  refine ⟨R, S, a, a', b, b', ObjectProperty.homMk ψ, ea, ea', eb, eb', ?_, ?_⟩
  · change ψ.base ≫ b.base = a.base ≫ φ.base
    rw [hψ, ha, hb]
    simp
  · change ψ.base ≫ b'.base = a'.base ≫ φ'.base
    rw [hψ, ha', hb']
    simp [h]

end Refinement

end PresOver

/-! ## Definition 38.20: implemented presentations of a computational signature -/

section Signature

variable [Regular C] [CartesianMonoidalCategory C]

/-- A computational signature: sorts, total operations and `Σ`-partial operations, each with a
finite list of argument sorts and a result sort. -/
structure ComputationalSignature where
  /-- The sorts. -/
  Sorts : Type
  /-- The total operations. -/
  Total : Type*
  /-- The partial operations. -/
  Partial : Type*
  /-- Arguments of a total operation. -/
  totalArgs : Total → List Sorts
  /-- Result of a total operation. -/
  totalRes : Total → Sorts
  /-- Arguments of a partial operation. -/
  partialArgs : Partial → List Sorts
  /-- Result of a partial operation. -/
  partialRes : Partial → Sorts

theorem isRegularEpi_tensorHom {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y') [IsRegularEpi f]
    [IsRegularEpi g] : IsRegularEpi (f ⊗ₘ g) := by
  have s₁ : IsPullback (fst X Y) (f ▷ Y) f (fst X' Y) := by
    refine IsPullback.of_isLimit' ⟨by simp⟩ (PullbackCone.IsLimit.mk _
      (fun s => lift s.fst (s.snd ≫ snd X' Y)) (fun s => by simp) (fun s => ?_)
      (fun s m h₁ h₂ => ?_))
    · apply CartesianMonoidalCategory.hom_ext
      · simpa using s.condition
      · simp
    · apply CartesianMonoidalCategory.hom_ext
      · simpa using h₁
      · simpa using congrArg (· ≫ snd X' Y) h₂
  have s₂ : IsPullback (snd X' Y) (X' ◁ g) g (snd X' Y') := by
    refine IsPullback.of_isLimit' ⟨by simp⟩ (PullbackCone.IsLimit.mk _
      (fun s => lift (s.snd ≫ fst X' Y') s.fst) (fun s => by simp) (fun s => ?_)
      (fun s m h₁ h₂ => ?_))
    · apply CartesianMonoidalCategory.hom_ext
      · simp
      · simpa using s.condition
    · apply CartesianMonoidalCategory.hom_ext
      · simpa using congrArg (· ≫ fst X' Y') h₂
      · simpa using h₁
  have h₁ : IsRegularEpi (f ▷ Y) :=
    Regular.regularEpiIsStableUnderBaseChange.of_isPullback s₁ ‹IsRegularEpi f›
  have h₂ : IsRegularEpi (X' ◁ g) :=
    Regular.regularEpiIsStableUnderBaseChange.of_isPullback s₂ ‹IsRegularEpi g›
  have : f ⊗ₘ g = f ▷ Y ≫ X' ◁ g := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  rw [this]
  exact isRegularEpi_comp _ _

/-- The product of the covers of a list of sorts is a cover. -/
theorem isRegularEpi_ctxMap {S : Type} {X Y : S → C} (f : ∀ s, X s ⟶ Y s)
    (hf : ∀ s, IsRegularEpi (f s)) : (Γ : List S) → IsRegularEpi (ctxMap f Γ)
  | [] => by
    have : ctxMap f [] = 𝟙 _ := toUnit_unique _ _
    rw [this]
    infer_instance
  | s :: Γ => by
    have := isRegularEpi_ctxMap f hf Γ
    have := hf s
    rw [ctxMap_cons]
    exact isRegularEpi_tensorHom (ctxMap f Γ) (f s)

variable {Ω : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}
variable (hD : IsDominance ρ σ) (L : ∀ A : C, PartialMapClassifier ρ σ A)

/-- A semantic interpretation of a signature. -/
structure SemanticModel (S : ComputationalSignature) where
  /-- The semantic sorts. -/
  carrier : S.Sorts → C
  /-- The total operations. -/
  total : ∀ ω, ctx carrier (S.totalArgs ω) ⟶ carrier (S.totalRes ω)
  /-- The partial operations. -/
  partialOp : ∀ ω, ctx carrier (S.partialArgs ω) ⟶ (L (carrier (S.partialRes ω))).obj

/-- **Definition 38.20.** An implemented presentation: name presentations of the semantic sorts
together with implementations of the operations. A partial operation is implemented by a `Σ`-partial
map of names with the same domain and value after interpretation. -/
structure ImplementedPresentation {S : ComputationalSignature} (M : SemanticModel L S) where
  /-- Names of a sort. -/
  names : S.Sorts → C
  /-- Interpretation of names. -/
  cover : ∀ s, names s ⟶ M.carrier s
  regular : ∀ s, IsRegularEpi (cover s)
  /-- Implementations of total operations. -/
  total : ∀ ω, ctx names (S.totalArgs ω) ⟶ names (S.totalRes ω)
  total_comm : ∀ ω, total ω ≫ cover _ = ctxMap cover _ ≫ M.total ω
  /-- Implementations of partial operations. -/
  partialOp : ∀ ω, ctx names (S.partialArgs ω) ⟶ (L (names (S.partialRes ω))).obj
  partial_comm : ∀ ω, partialOp ω ≫ (PartialMapClassifier.liftingFunctor hD L).map (cover _) =
    ctxMap cover _ ≫ M.partialOp ω

end Signature

/-! ## The adequacy square (38.4) -/

section Adequacy

variable [Regular C] {Ω : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}
variable (hD : IsDominance ρ σ) (L : ∀ A : C, PartialMapClassifier ρ σ A)
variable {N N' A A' D Y S T W : C}

open PartialMapClassifier (liftingFunctor bind_value)

/-- **Equation (38.4).** A partial evaluator `u` on names implements `U` at the presentations `q`
of its input and `r` of its output: `r ∘ u = U ∘ q` in `ParΣ`. -/
def Adequate (q : N ⟶ A) (r : D ⟶ Y) (U : A ⟶ (L Y).obj) (u : N ⟶ (L D).obj) : Prop :=
  u ≫ (liftingFunctor hD L).map r = q ≫ U

/-- The value of a lifted arrow. -/
theorem lifting_map_value (r : D ⟶ Y) (w : W ⟶ (L D).obj) (y : W ⟶ Y) :
    w ≫ (liftingFunctor hD L).map r = y ≫ (L Y).defined ↔
      ∃ d : W ⟶ D, w = d ≫ (L D).defined ∧ d ≫ r = y := by
  refine (bind_value hD L (r ≫ (L Y).defined) w y).trans ?_
  refine exists_congr fun d => and_congr_right fun _ => ?_
  rw [← Category.assoc, cancel_mono]

/-- The domain of a partial map, as a subobject classified by `σ`. -/
def domainOf (u : N ⟶ (L D).obj) : Subobject N :=
  (Subobject.pullback u).obj (Subobject.mk (L D).defined)

theorem domainOf_admissible (u : N ⟶ (L D).obj) : Admissible ρ σ (domainOf L u) :=
  admissible_pullback ρ σ u (L D).admissible

theorem factors_domainOf (u : N ⟶ (L D).obj) (n : W ⟶ N) :
    (domainOf L u).Factors n ↔ ∃ d : W ⟶ D, n ≫ u = d ≫ (L D).defined := by
  constructor
  · intro h
    have k : (Subobject.mk (L D).defined).Factors (n ≫ u) := by
      have := (Subobject.isPullback u (Subobject.mk (L D).defined)).w
      refine (Subobject.factors_iff _ _).mpr ⟨(domainOf L u).factorThru n h ≫
        Subobject.pullbackπ u (Subobject.mk (L D).defined), ?_⟩
      change (_ ≫ _) ≫ (Subobject.mk (L D).defined).arrow = _
      rw [Category.assoc, this, ← Category.assoc]
      exact congrArg (· ≫ u) ((domainOf L u).factorThru_arrow n h)
    obtain ⟨d, hd⟩ := (Subobject.mk_factors_iff _ _).mp k
    exact ⟨d, hd.symm⟩
  · rintro ⟨d, hd⟩
    refine (Subobject.factors_iff _ _).mpr
      ⟨(Subobject.isPullback u (Subobject.mk (L D).defined)).lift
        (d ≫ (Subobject.underlyingIso (L D).defined).inv) n (by simp [hd]), ?_⟩
    exact (Subobject.isPullback u (Subobject.mk (L D).defined)).lift_snd _ _ _

/-- Interpretation of outputs does not change the domain. -/
theorem domainOf_map (r : D ⟶ Y) (u : N ⟶ (L D).obj) :
    domainOf L (u ≫ (liftingFunctor hD L).map r) = domainOf L u := by
  refine IndexedLogic.eq_of_holds fun W n => ?_
  rw [factors_domainOf, factors_domainOf]
  constructor
  · rintro ⟨y, hy⟩
    rw [← Category.assoc] at hy
    obtain ⟨d, hd, -⟩ := (lifting_map_value hD L r _ y).mp hy
    exact ⟨d, hd⟩
  · rintro ⟨d, hd⟩
    refine ⟨d ≫ r, ?_⟩
    rw [← Category.assoc]
    exact (lifting_map_value hD L r _ _).mpr ⟨d, hd, rfl⟩

/-- Two partial maps are equal exactly when they have the same classified domain and the same
values on it. -/
theorem partial_eq_iff (f g : N ⟶ (L Y).obj) : f = g ↔ domainOf L f = domainOf L g ∧
    ∀ ⦃W : C⦄ (n : W ⟶ N) (y y' : W ⟶ Y), n ≫ f = y ≫ (L Y).defined →
      n ≫ g = y' ≫ (L Y).defined → y = y' := by
  constructor
  · rintro rfl
    exact ⟨rfl, fun _ n y y' h h' => (cancel_mono (L Y).defined).mp (h.symm.trans h')⟩
  · rintro ⟨hd, hv⟩
    refine (L Y).hom_ext fun {W} n y => ?_
    have k : (∃ y, n ≫ f = y ≫ (L Y).defined) ↔ ∃ y, n ≫ g = y ≫ (L Y).defined := by
      rw [← factors_domainOf, ← factors_domainOf, hd]
    constructor
    · intro h
      obtain ⟨y', h'⟩ := k.mp ⟨y, h⟩
      rw [hv n y y' h h', h']
    · intro h
      obtain ⟨y', h'⟩ := k.mpr ⟨y, h⟩
      rw [← hv n y' y h' h, h']

variable {L hD}

/-- **Equation (38.4)** consists of agreement of definedness and agreement of the interpreted
values. -/
theorem adequate_iff {q : N ⟶ A} {r : D ⟶ Y} {U : A ⟶ (L Y).obj} {u : N ⟶ (L D).obj} :
    Adequate hD L q r U u ↔ domainOf L u = (Subobject.pullback q).obj (domainOf L U) ∧
      ∀ ⦃W : C⦄ (n : W ⟶ N) (d : W ⟶ D) (y : W ⟶ Y), n ≫ u = d ≫ (L D).defined →
        (n ≫ q) ≫ U = y ≫ (L Y).defined → d ≫ r = y := by
  have e : domainOf L (q ≫ U) = (Subobject.pullback q).obj (domainOf L U) :=
    Subobject.pullback_comp q U _
  rw [Adequate, partial_eq_iff, domainOf_map, e]
  refine and_congr_right fun _ => ⟨fun h W n d y hd hy => ?_, fun h W n y y' hy hy' => ?_⟩
  · refine h n (d ≫ r) y ?_ (by rw [← Category.assoc]; exact hy)
    rw [← Category.assoc]
    exact (lifting_map_value hD L r _ _).mpr ⟨d, hd, rfl⟩
  · rw [← Category.assoc] at hy
    obtain ⟨d, hd, rfl⟩ := (lifting_map_value hD L r _ y).mp hy
    exact h n d y' hd (by rw [Category.assoc]; exact hy')

/-- The adequacy equation determines the semantic operation, since the input cover is epic. -/
theorem Adequate.unique {q : N ⟶ A} [Epi q] {r : D ⟶ Y} {U U' : A ⟶ (L Y).obj}
    {u : N ⟶ (L D).obj} (h : Adequate hD L q r U u) (h' : Adequate hD L q r U' u) : U = U' :=
  (cancel_epi q).mp (h.symm.trans h')

/-- Two adequate evaluators for one semantic operation represent the same partial map. -/
theorem Adequate.same_denotation {q : N ⟶ A} {r : D ⟶ Y} {U : A ⟶ (L Y).obj}
    {u u' : N ⟶ (L D).obj} (h : Adequate hD L q r U u) (h' : Adequate hD L q r U u') :
    u ≫ (liftingFunctor hD L).map r = u' ≫ (liftingFunctor hD L).map r :=
  h.trans h'.symm

/-- **Section 7.1.4**, invariance of evaluation under a compiler. A compiler `c` is a map of
program names over the semantic map `f`. Composing (38.4) with it gives an adequate evaluator for
the reindexed operation. -/
theorem Adequate.compiler {q : N ⟶ A} {r : D ⟶ Y} {U : A ⟶ (L Y).obj} {u : N ⟶ (L D).obj}
    (h : Adequate hD L q r U u) {q' : N' ⟶ A'} (c : N' ⟶ N) (f : A' ⟶ A)
    (hc : c ≫ q = q' ≫ f) : Adequate hD L q' r (f ≫ U) (c ≫ u) := by
  rw [Adequate, Category.assoc, h, ← Category.assoc, hc, Category.assoc]

/-- **Section 7.1.4**, a compiler between two presentations of the same program object. -/
theorem Adequate.compiler_over {q : N ⟶ A} {r : D ⟶ Y} {U : A ⟶ (L Y).obj} {u : N ⟶ (L D).obj}
    (h : Adequate hD L q r U u) {q' : N' ⟶ A} (c : N' ⟶ N) (hc : c ≫ q = q') :
    Adequate hD L q' r U (c ≫ u) := by
  have := h.compiler (q' := q') c (𝟙 A) (by rw [hc, Category.comp_id])
  rwa [Category.id_comp] at this

/-- Adequacy of the program argument alone, with a fixed data presentation. -/
theorem Adequate.compiler_program [CartesianMonoidalCategory C] {Pr Pr' CP CP' CX X : C}
    {qP : CP ⟶ Pr} {qP' : CP' ⟶ Pr'} {qX : CX ⟶ X} {r : D ⟶ Y} {U : Pr ⊗ X ⟶ (L Y).obj}
    {u : CP ⊗ CX ⟶ (L D).obj} (h : Adequate hD L (qP ⊗ₘ qX) r U u) (c : CP' ⟶ CP)
    (f : Pr' ⟶ Pr) (hc : c ≫ qP = qP' ≫ f) :
    Adequate hD L (qP' ⊗ₘ qX) r (f ▷ X ≫ U) (c ▷ CX ≫ u) :=
  h.compiler (c ▷ CX) (f ▷ X) (by
    apply CartesianMonoidalCategory.hom_ext <;> simp [hc])

/-- Composition of adequate evaluators, in `ParΣ`. -/
theorem Adequate.comp {E Z : C} {q : N ⟶ A} {r : D ⟶ Y} {s : E ⟶ Z} {U : A ⟶ (L Y).obj}
    {V : Y ⟶ (L Z).obj} {u : N ⟶ (L D).obj} {w : D ⟶ (L E).obj} (h : Adequate hD L q r U u)
    (k : Adequate hD L r s V w) :
    Adequate hD L q s (U ≫ PartialMapClassifier.bind hD L V)
      (u ≫ PartialMapClassifier.bind hD L w) := by
  have e : PartialMapClassifier.bind hD L w ≫ (liftingFunctor hD L).map s =
      (liftingFunctor hD L).map r ≫ PartialMapClassifier.bind hD L V := by
    change PartialMapClassifier.bind hD L w ≫ PartialMapClassifier.bind hD L (s ≫ (L Z).defined) =
      PartialMapClassifier.bind hD L (r ≫ (L Y).defined) ≫ PartialMapClassifier.bind hD L V
    rw [PartialMapClassifier.bind_assoc, PartialMapClassifier.bind_assoc, Category.assoc,
      PartialMapClassifier.unit_bind]
    exact congrArg (PartialMapClassifier.bind hD L) k
  rw [Adequate, Category.assoc, e, ← Category.assoc, h, Category.assoc]

/-! ### Section 7.1.5: change of context -/

variable (π : A ⟶ S) (t : T ⟶ S)

/-- The family over `S` pulled back along `t : T → S`. -/
abbrev contextPull (U : A ⟶ (L Y).obj) : pullback t π ⟶ (L Y).obj := pullback.snd t π ≫ U

/-- The pulled-back family is the pullback of the domain mono and of the value map. -/
theorem contextPull_domain (U : A ⟶ (L Y).obj) :
    domainOf L (contextPull π t U) = (Subobject.pullback (pullback.snd t π)).obj (domainOf L U) :=
  Subobject.pullback_comp _ _ _

/-- The cartesian pullback `T ×_S N ↠ T ×_S A` of a name cover over the parameter object. -/
abbrev contextCover (q : N ⟶ A) : pullback t (q ≫ π) ⟶ pullback t π :=
  pullback.map t (q ≫ π) t π (𝟙 T) q (𝟙 S) (by simp) (by simp)

theorem contextCover_isPullback (q : N ⟶ A) :
    IsPullback (pullback.snd t (q ≫ π)) (contextCover π t q) q (pullback.snd t π) := by
  have e : contextCover π t q ≫ pullback.fst t π = pullback.fst t (q ≫ π) := by simp
  refine IsPullback.of_bot (v₂₁ := pullback.fst t π) (v₂₂ := π) (h₃₁ := t) ?_ (by simp)
    (IsPullback.of_hasPullback t π).flip
  rw [e]
  exact (IsPullback.of_hasPullback t (q ≫ π)).flip

instance (q : N ⟶ A) [h : IsRegularEpi q] : IsRegularEpi (contextCover π t q) :=
  Regular.regularEpiIsStableUnderBaseChange.of_isPullback (contextCover_isPullback π t q) h

/-- **Section 7.1.5.** The parameterized adequacy equation is the pullback of the original
equation, on the cartesian pullback of the cover and on every refinement `e` of it. -/
theorem Adequate.reindex {q : N ⟶ A} {r : D ⟶ Y} {U : A ⟶ (L Y).obj} {u : N ⟶ (L D).obj}
    (h : Adequate hD L q r U u) (e : W ⟶ pullback t (q ≫ π)) :
    Adequate hD L (e ≫ contextCover π t q) r (contextPull π t U)
      (e ≫ pullback.snd t (q ≫ π) ≫ u) := by
  have := h.compiler (q' := e ≫ contextCover π t q) (e ≫ pullback.snd t (q ≫ π))
    (pullback.snd t π) (by simp)
  rwa [Category.assoc] at this

/-- For two successive substitutions `R → T → S`, the iterated pullback and the pullback along the
composite are canonically isomorphic. -/
def contextIso {R : C} (s : R ⟶ T) :
    pullback s (pullback.fst t π) ≅ pullback (s ≫ t) π where
  hom := pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ pullback.snd _ _) (by
    rw [← Category.assoc, pullback.condition, Category.assoc, pullback.condition, Category.assoc])
  inv := pullback.lift (pullback.fst _ _)
    (pullback.lift (pullback.fst _ _ ≫ s) (pullback.snd _ _) (by
      rw [Category.assoc, pullback.condition])) (by simp)
  hom_inv_id := by
    refine pullback.hom_ext (by simp) (pullback.hom_ext ?_ (by simp))
    simp [pullback.condition]
  inv_hom_id := pullback.hom_ext (by simp) (by simp)

/-- The canonical isomorphism lies over the same semantic domain and value. -/
theorem contextIso_hom_contextPull {R : C} (s : R ⟶ T) (U : A ⟶ (L Y).obj) :
    (contextIso π t s).hom ≫ contextPull π (s ≫ t) U =
      contextPull (pullback.fst t π) s (contextPull π t U) := by
  simp [contextIso]

/-- **Section 7.1.5**, coherence of contextual adequacy. Take two presentations of one family of
partial maps, over isomorphic parameter objects and with independently chosen evaluators. On every
common refinement of the names the evaluators have the same classified extent, and their values
have the same interpretation. -/
theorem adequate_coherence {A₁ A₂ N₁ N₂ : C} (κ : A₁ ≅ A₂) {U₁ : A₁ ⟶ (L Y).obj}
    {U₂ : A₂ ⟶ (L Y).obj} (hU : κ.hom ≫ U₂ = U₁) {q₁ : N₁ ⟶ A₁} {q₂ : N₂ ⟶ A₂} {r : D ⟶ Y}
    {u₁ : N₁ ⟶ (L D).obj} {u₂ : N₂ ⟶ (L D).obj} (h₁ : Adequate hD L q₁ r U₁ u₁)
    (h₂ : Adequate hD L q₂ r U₂ u₂) (a : W ⟶ N₁) (b : W ⟶ N₂)
    (hab : a ≫ q₁ ≫ κ.hom = b ≫ q₂) : domainOf L (a ≫ u₁) = domainOf L (b ≫ u₂) ∧
      ∀ ⦃V : C⦄ (n : V ⟶ W) (d d' : V ⟶ D), n ≫ a ≫ u₁ = d ≫ (L D).defined →
        n ≫ b ≫ u₂ = d' ≫ (L D).defined → d ≫ r = d' ≫ r := by
  have e : (a ≫ u₁) ≫ (liftingFunctor hD L).map r = (b ≫ u₂) ≫ (liftingFunctor hD L).map r := by
    rw [Category.assoc, Category.assoc, h₁, h₂, ← hU, ← reassoc_of% hab]
  refine ⟨by rw [← domainOf_map hD L r, e, domainOf_map], fun V n d d' hd hd' => ?_⟩
  have k := (lifting_map_value hD L r (n ≫ a ≫ u₁) (d ≫ r)).mpr ⟨d, hd, rfl⟩
  have k' := (lifting_map_value hD L r (n ≫ b ≫ u₂) (d' ≫ r)).mpr ⟨d', hd', rfl⟩
  rw [Category.assoc, e, ← Category.assoc, k'] at k
  exact ((cancel_mono _).mp k).symm

/-- **Section 7.1.5**: two projective refinements of the covers over the iterated pullback and
over the pullback along the composite have a common projective refinement over the canonical
isomorphism. -/
theorem exists_common_context_refinement (hC : EnoughRegularProjectives C) {A₁ A₂ N₁ N₂ : C}
    (κ : A₁ ≅ A₂) (q₁ : N₁ ⟶ A₁) (q₂ : N₂ ⟶ A₂) [IsRegularEpi q₁] [IsRegularEpi q₂] :
    ∃ (W : C) (a : W ⟶ N₁) (b : W ⟶ N₂), RegularProjective W ∧ IsRegularEpi a ∧
      IsRegularEpi b ∧ a ≫ q₁ ≫ κ.hom = b ≫ q₂ := by
  have : IsRegularEpi (q₁ ≫ κ.hom) := isRegularEpi_comp_iso _ _
  obtain ⟨R, a, b, hR, ha, hb⟩ := PresAt.exists_projective_refinement hC
    (PresAt.mk (q₁ ≫ κ.hom)) (PresAt.mk q₂)
  exact ⟨R.obj.left, a.hom.left, b.hom.left, hR, ha, hb,
    (Over.w a.hom).trans (Over.w b.hom).symm⟩

/-- **Section 7.1.5**, descent of the obligations. An equation of semantic partial maps holds
exactly when, after a cover, the pulled-back domain classifiers are equal and the values agree on
the common domain. -/
theorem semantic_eq_iff_obligations (e : W ⟶ A) [Epi e] (U V : A ⟶ (L Y).obj) : U = V ↔
    (Subobject.pullback e).obj (domainOf L U) = (Subobject.pullback e).obj (domainOf L V) ∧
      ∀ ⦃T : C⦄ (n : T ⟶ W) (y y' : T ⟶ Y), (n ≫ e) ≫ U = y ≫ (L Y).defined →
        (n ≫ e) ≫ V = y' ≫ (L Y).defined → y = y' := by
  have h : ∀ U : A ⟶ (L Y).obj, domainOf L (e ≫ U) = (Subobject.pullback e).obj (domainOf L U) :=
    fun U => Subobject.pullback_comp e U _
  rw [← cancel_epi e, partial_eq_iff, h, h]
  simp only [Category.assoc]

/-- **Section 7.1.5**, the obligation of a compiler. Let `c : N → N'` be a map of program names
over `f : A → A'`. The semantic equation `U = U' ∘ f` holds exactly when, on a cover `e` of the
names, the classifiers of the two evaluators are equal and their values have the same
interpretation, that is, their pair factors through the kernel pair of the output cover. -/
theorem code_obligations {q : N ⟶ A} [Epi q] {q' : N' ⟶ A'} {r : D ⟶ Y} {U : A ⟶ (L Y).obj}
    {U' : A' ⟶ (L Y).obj} {u : N ⟶ (L D).obj} {u' : N' ⟶ (L D).obj}
    (h : Adequate hD L q r U u) (h' : Adequate hD L q' r U' u') (c : N ⟶ N') (f : A ⟶ A')
    (hc : c ≫ q' = q ≫ f) (e : W ⟶ N) [Epi e] : U = f ≫ U' ↔
      domainOf L (e ≫ u) = domainOf L (e ≫ c ≫ u') ∧
        ∀ ⦃T : C⦄ (n : T ⟶ W) (d d' : T ⟶ D), n ≫ e ≫ u = d ≫ (L D).defined →
          n ≫ e ≫ c ≫ u' = d' ≫ (L D).defined →
            ∃ k : T ⟶ pullback r r, k ≫ pullback.fst r r = d ∧ k ≫ pullback.snd r r = d' := by
  have h₁ : (e ≫ u) ≫ (liftingFunctor hD L).map r = (e ≫ q) ≫ U := by
    rw [Category.assoc, h, Category.assoc]
  have h₂ : (e ≫ c ≫ u') ≫ (liftingFunctor hD L).map r = (e ≫ q) ≫ f ≫ U' := by
    rw [Category.assoc, Category.assoc, h', reassoc_of% hc, Category.assoc]
  have : Epi (e ≫ q) := epi_comp _ _
  constructor
  · intro hU
    have k : (e ≫ u) ≫ (liftingFunctor hD L).map r =
        (e ≫ c ≫ u') ≫ (liftingFunctor hD L).map r := by rw [h₁, h₂, hU]
    refine ⟨by rw [← domainOf_map hD L r, k, domainOf_map], fun T n d d' hd hd' => ?_⟩
    have k₁ := (lifting_map_value hD L r (n ≫ e ≫ u) (d ≫ r)).mpr ⟨d, hd, rfl⟩
    have k₂ := (lifting_map_value hD L r (n ≫ e ≫ c ≫ u') (d' ≫ r)).mpr ⟨d', hd', rfl⟩
    rw [Category.assoc, k, ← Category.assoc, k₂] at k₁
    exact ⟨pullback.lift d d' ((cancel_mono _).mp k₁).symm, by simp, by simp⟩
  · rintro ⟨hd, hv⟩
    rw [← cancel_epi (e ≫ q), ← h₁, ← h₂, partial_eq_iff, domainOf_map, domainOf_map]
    refine ⟨hd, fun T n y y' hy hy' => ?_⟩
    rw [← Category.assoc] at hy hy'
    obtain ⟨d, hd₁, rfl⟩ := (lifting_map_value hD L r _ y).mp hy
    obtain ⟨d', hd₂, rfl⟩ := (lifting_map_value hD L r _ y').mp hy'
    obtain ⟨k, rfl, rfl⟩ := hv n d d' hd₁ hd₂
    rw [Category.assoc, Category.assoc, pullback.condition]

end Adequacy

end EffectiveDomainTheory
