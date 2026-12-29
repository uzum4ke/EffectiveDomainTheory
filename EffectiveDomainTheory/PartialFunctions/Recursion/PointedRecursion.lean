import EffectiveDomainTheory.PartialFunctions.Recursion.EffectiveRecursion
import EffectiveDomainTheory.PartialFunctions.Recursion.ConwayOperators

/-!
# Conway recursion on effectively pointed dcpos (§34.1, Theorem 34.4, Proposition 34.5)

`C⊥` is the full subcategory of effectively pointed dcpos (`EffectivelyPointed`); its arrows are all
effective maps and need not preserve `⊥`. Products of effectively pointed dcpos are effectively
pointed (`ObservedDcpo.prodBottom`), so `C⊥` has the finite products of `EDcpoΣ(E)`
(`EffectivelyPointed.cartesian`).

* **Theorem 34.4.** For overt `N`, `F ↦ F†` is a Conway operator on `C⊥`
  (`EffectivelyPointed.conway`): the fixed-point and parameter equations, dinaturality (34.3) and
  the double-dagger equation hold between effective maps. Hence `C⊥` with its cartesian product is a
  traced category (`EffectivelyPointed.trace`), with the trace (34.2)
  `Tr^D(h) = π_Y h ∘ ⟨id, (π_D h)†⟩` (`EffectivelyPointed.trace_eq`).
* **Proposition 34.5 (Bekić decomposition)** (`ObservedDcpo.dagger_bekic`): with
  `b(x, d) = μe. g(x, d, e)` and `a(x) = μd. f(x, d, b(x, d))`, the least simultaneous solution is
  `⟨f, g⟩†(x) = (a(x), b(x, a(x)))`.

The compatibility of these constructions with substitution in the ambient topos is proved in
`SliceRecursion`.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality IndexedLogic InternalLogic

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}
variable {T : C} {𝒩 : NumeralObject C}

namespace ObservedDcpo

variable {X Y D E : ObservedDcpo ρ σ}

/-- The one-point effective dcpo is effectively pointed. -/
def terminalBottom : HasEffectiveBottom (terminal : ObservedDcpo ρ σ) where
  bot := 𝟙 _
  bot_le T x := by
    have h : x = toUnit T ≫ arr (𝟙 (terminal : ObservedDcpo ρ σ)) :=
      Subsingleton.elim (α := T ⟶ 𝟙_ C) _ _
    rw [h]
    exact (OmegaCat.unitCategory ρ).refl _

/-- Products of effectively pointed dcpos are effectively pointed, with `⊥ = (⊥, ⊥)`. -/
def prodBottom (hD : HasEffectiveBottom D) (hE : HasEffectiveBottom E) :
    HasEffectiveBottom (prod D E) where
  bot := prodLift hD.bot hE.bot
  bot_le T x := (OmegaCat.product_relates ..).mpr ⟨by
    change D.dcpo.A.relates ((toUnit T ≫ lift hD.point hE.point) ≫ fst _ _) _
    rw [Category.assoc, lift_fst]
    exact hD.bot_le _, by
    change E.dcpo.A.relates ((toUnit T ≫ lift hD.point hE.point) ≫ snd _ _) _
    rw [Category.assoc, lift_snd]
    exact hE.bot_le _⟩

/-! ## Dinaturality, double dagger and Bekić for `F†` -/

variable (hN : Overt ρ σ 𝒩.N)

/-- **Dinaturality (34.3)**: `(g ∘ ⟨π_X, f⟩)† = g ∘ ⟨id_X, (f ∘ ⟨π_X, g⟩)†⟩`. -/
theorem dagger_dinatural (hD : HasEffectiveBottom D) (hE : HasEffectiveBottom E)
    (f : prod X D ⟶ E) (g : prod X E ⟶ D) :
    dagger hN (prodLift (prodFst X D) f ≫ g) hD =
      prodLift (𝟙 X) (dagger hN (prodLift (prodFst X E) g ≫ f) hE) ≫ g := by
  have hc : ∀ {D E : ObservedDcpo ρ σ} (f : prod X D ⟶ E) (g : prod X E ⟶ D) ⦃T : C⦄
      (x : T ⟶ X.dcpo.A.carrier) (d : T ⟶ D.dcpo.A.carrier),
      lift x d ≫ arr (prodLift (prodFst X D) f ≫ g) = lift x (lift x d ≫ arr f) ≫ arr g := by
    intro D E f g T x d
    change lift x d ≫ lift (fst _ _) (arr f) ≫ arr g = _
    rw [← Category.assoc, comp_lift, lift_fst]
  have h := IsLeastSolution.dinatural (P := X.dcpo.A) (Q := D.dcpo.A) (R := E.dcpo.A)
    (f := f.map.f) (g := g.map.f) (Ideal.algebra_separated D.dcpo) (hc f g) (hc g f)
    (dagger_isLeast hN (prodLift (prodFst X D) f ≫ g) hD)
    (dagger_isLeast hN (prodLift (prodFst X E) g ≫ f) hE) (𝟙 _)
  rw [Category.id_comp, Category.id_comp] at h
  exact hom_ext (OmegaFunctor.ext h)

/-- **The double-dagger equation**: `(h†)† = (h ∘ (id_X × Δ_D))†`. -/
theorem dagger_dagger (hD : HasEffectiveBottom D) (h : prod (prod X D) D ⟶ D) :
    dagger hN (dagger hN h hD) hD =
      dagger hN (prodLift (𝟙 (prod X D)) (prodSnd X D) ≫ h) hD := by
  have h' := IsLeastSolution.diagonal (P := X.dcpo.A) (Q := D.dcpo.A) (h := h.map.f)
    (k := (prodLift (𝟙 (prod X D)) (prodSnd X D) ≫ h).map.f)
    (Ideal.algebra_separated D.dcpo) (fun T x d => by
      change lift x d ≫ lift (𝟙 _) (snd _ _) ≫ arr h = _
      rw [← Category.assoc, comp_lift, lift_snd, Category.comp_id])
    (dagger_isLeast hN h hD) (dagger_isLeast hN (dagger hN h hD) hD)
    (dagger_isLeast hN (prodLift (𝟙 (prod X D)) (prodSnd X D) ≫ h) hD) (𝟙 _)
  rw [Category.id_comp, Category.id_comp] at h'
  exact hom_ext (OmegaFunctor.ext h')

/-- `(x, (d, e)) ↦ ((x, d), e)`. -/
abbrev prodAssocInv (X D E : ObservedDcpo ρ σ) : prod X (prod D E) ⟶ prod (prod X D) E :=
  prodLift (prodLift (prodFst _ _) (prodSnd X (prod D E) ≫ prodFst D E))
    (prodSnd X (prod D E) ≫ prodSnd D E)

/-- **Proposition 34.5 (Bekić decomposition).** For effective `f : X × D × E → D` and
`g : X × D × E → E`, put `b = g† : X × D → E` and `a = (f ∘ ⟨id, b⟩)† : X → D`. Then the least
simultaneous solution is `⟨f, g⟩† = ⟨a, b ∘ ⟨id, a⟩⟩`. -/
theorem dagger_bekic (hD : HasEffectiveBottom D) (hE : HasEffectiveBottom E)
    (f : prod (prod X D) E ⟶ D) (g : prod (prod X D) E ⟶ E) :
    letI b : prod X D ⟶ E := dagger hN g hE
    letI a : X ⟶ D := dagger hN (prodLift (𝟙 (prod X D)) b ≫ f) hD
    dagger hN (prodAssocInv X D E ≫ prodLift f g) (prodBottom hD hE) =
      prodLift a (prodLift (𝟙 X) a ≫ b) := by
  refine (eq_dagger hN _ _ ?_).symm
  refine IsLeastSolution.bekic (P := X.dcpo.A) (Q := D.dcpo.A) (R := E.dcpo.A)
    (f := f.map.f) (g := g.map.f)
    (fb := (prodLift (𝟙 (prod X D)) (dagger hN g hE) ≫ f).map.f)
    (fun T x d e => ?_) (dagger_isLeast hN g hE) (fun T x d => ?_)
    (dagger_isLeast hN (prodLift (𝟙 (prod X D)) (dagger hN g hE) ≫ f) hD)
  · change lift x (lift d e) ≫ lift (lift (fst _ _) (snd _ _ ≫ fst _ _)) (snd _ _ ≫ snd _ _) ≫
      lift (arr f) (arr g) = _
    rw [← Category.assoc, comp_lift, comp_lift, comp_lift, lift_fst, lift_snd_assoc, lift_fst,
      lift_snd_assoc, lift_snd]
  · change lift x d ≫ lift (𝟙 _) (arr (dagger hN g hE)) ≫ arr f = _
    rw [← Category.assoc, comp_lift, Category.comp_id]

end ObservedDcpo

open ObservedDcpo

/-! ## The category `C⊥` -/

/-- An effectively pointed dcpo: an effective dcpo with a least element which is an effective
point. -/
structure EffectivelyPointed (ρ : SubobjectRepresentableBy Ω) (σ : Subobject Ω) where
  /-- The underlying effective dcpo. -/
  obj : ObservedDcpo ρ σ
  /-- Its effective least element. -/
  bottom : HasEffectiveBottom obj

namespace EffectivelyPointed

/-- `C⊥`, the full subcategory of effectively pointed dcpos. Arrows need not preserve `⊥`. -/
instance : Category (EffectivelyPointed ρ σ) where
  Hom X Y := X.obj ⟶ Y.obj
  id X := 𝟙 X.obj
  comp {X Y Z} f g := (show X.obj ⟶ Y.obj from f) ≫ (show Y.obj ⟶ Z.obj from g)
  id_comp {X Y} f := Category.id_comp (show X.obj ⟶ Y.obj from f)
  comp_id {X Y} f := Category.comp_id (show X.obj ⟶ Y.obj from f)
  assoc {W X Y Z} f g h := Category.assoc (show W.obj ⟶ X.obj from f)
    (show X.obj ⟶ Y.obj from g) (show Y.obj ⟶ Z.obj from h)

/-- The inclusion `C⊥ ↪ EDcpoΣ(E)`. -/
def inclusion : EffectivelyPointed ρ σ ⥤ ObservedDcpo ρ σ where
  obj X := X.obj
  map f := f

/-- `C⊥` is a full subcategory. -/
def inclusionFullyFaithful : (inclusion (ρ := ρ) (σ := σ)).FullyFaithful where
  preimage f := f

/-- The one-point dcpo. -/
abbrev one : EffectivelyPointed ρ σ := ⟨ObservedDcpo.terminal, terminalBottom⟩

def oneIsTerminal : IsTerminal (one : EffectivelyPointed ρ σ) :=
  IsTerminal.ofUniqueHom (fun X => (toTerminal X.obj : X.obj ⟶ ObservedDcpo.terminal)) fun _ _ =>
    ObservedDcpo.terminalIsTerminal.hom_ext _ _

/-- The product of effectively pointed dcpos. -/
abbrev mul (X Y : EffectivelyPointed ρ σ) : EffectivelyPointed ρ σ :=
  ⟨ObservedDcpo.prod X.obj Y.obj, prodBottom X.bottom Y.bottom⟩

abbrev mulFst (X Y : EffectivelyPointed ρ σ) : mul X Y ⟶ X := prodFst X.obj Y.obj

abbrev mulSnd (X Y : EffectivelyPointed ρ σ) : mul X Y ⟶ Y := prodSnd X.obj Y.obj

def mulIsLimit (X Y : EffectivelyPointed ρ σ) : IsLimit (BinaryFan.mk (mulFst X Y) (mulSnd X Y)) :=
  BinaryFan.IsLimit.mk _ (fun f g => (prodLift f g : _ ⟶ ObservedDcpo.prod X.obj Y.obj))
    (fun f g => Hom.ext (Ideal.productLift_first f.map g.map))
    (fun f g => Hom.ext (Ideal.productLift_second f.map g.map))
    (fun f g _ h₁ h₂ => Hom.ext (Ideal.product_hom_ext
      ((congrArg Hom.map h₁).trans (Ideal.productLift_first f.map g.map).symm)
      ((congrArg Hom.map h₂).trans (Ideal.productLift_second f.map g.map).symm)))

/-- The finite products of `C⊥`. -/
instance cartesian : CartesianMonoidalCategory (EffectivelyPointed ρ σ) :=
  .ofChosenFiniteProducts ⟨asEmptyCone one, oneIsTerminal⟩
    (fun X Y => ⟨BinaryFan.mk (mulFst X Y) (mulSnd X Y), mulIsLimit X Y⟩)

theorem lift_eq {X Y Z : EffectivelyPointed ρ σ} (f : X ⟶ Y) (g : X ⟶ Z) :
    (lift f g : X ⟶ Y ⊗ Z) = (prodLift f g : X.obj ⟶ ObservedDcpo.prod Y.obj Z.obj) := rfl

theorem fst_eq (X Y : EffectivelyPointed ρ σ) : fst X Y = mulFst X Y := rfl

theorem snd_eq (X Y : EffectivelyPointed ρ σ) : snd X Y = mulSnd X Y := rfl

/-- `h × id` in `C⊥` is the map `(y, d) ↦ (h(y), d)`. -/
theorem whiskerRight_eq {X Y : EffectivelyPointed ρ σ} (h : Y ⟶ X) (A : EffectivelyPointed ρ σ) :
    h ▷ A =
      (prodMapLeft h A.obj : ObservedDcpo.prod Y.obj A.obj ⟶ ObservedDcpo.prod X.obj A.obj) := by
  change h ▷ A = lift (fst Y A ≫ h) (snd Y A)
  apply CartesianMonoidalCategory.hom_ext
  · rw [whiskerRight_fst, lift_fst]
  · rw [whiskerRight_snd, lift_snd]

/-- The symmetry `(x, y) ↦ (y, x)` of the cartesian product. -/
instance braided : BraidedCategory (EffectivelyPointed ρ σ) := .ofCartesianMonoidalCategory

/-- **Theorem 34.4: `F ↦ F†` is a Conway operator on `C⊥`** when `N` is overt. -/
def conway (hN : Overt ρ σ 𝒩.N) : ConwayOperator (EffectivelyPointed ρ σ) where
  dagger {X A} F := dagger hN (X := X.obj) (D := A.obj) F A.bottom
  fixed {X A} F := dagger_fixed hN (X := X.obj) (D := A.obj) F A.bottom
  param {X Y A} h F := by
    rw [whiskerRight_eq]
    exact dagger_param hN (X := X.obj) (Y := Y.obj) (D := A.obj) h F A.bottom
  dinatural {X A B} f g :=
    dagger_dinatural hN (X := X.obj) (D := A.obj) (E := B.obj) A.bottom B.bottom f g
  diagonal {X A} h := dagger_dagger hN (X := X.obj) (D := A.obj) A.bottom h

/-- **Theorem 34.4: `C⊥` with its cartesian product is a traced category.** -/
def trace (hN : Overt ρ σ 𝒩.N) : SymmetricTrace (EffectivelyPointed ρ σ) := (conway hN).trace

/-- **(34.2)** `Tr^D_{X,Y}(h) = π_Y h ∘ ⟨id_X, (π_D h)†⟩`. -/
theorem trace_eq (hN : Overt ρ σ 𝒩.N) {X Y : EffectivelyPointed ρ σ} (D : EffectivelyPointed ρ σ)
    (h : X ⊗ D ⟶ Y ⊗ D) :
    (trace hN).trace D h = lift (𝟙 X) ((conway hN).dagger (h ≫ snd Y D)) ≫ h ≫ fst Y D := rfl

end EffectivelyPointed

end EffectiveDomainTheory
