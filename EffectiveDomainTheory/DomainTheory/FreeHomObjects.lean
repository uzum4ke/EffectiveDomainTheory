import EffectiveDomainTheory.PartialFunctions.HomObjects

/-!
# The effective free extension on hom-objects (Proposition 13.6)

Proposition 13.6 restricts the free-extension bijection of the completion monad to observed
preorders and effective dcpos. As §15.2 uses it, the restriction identifies hom-objects as
well as hom-sets: restriction along the unit `y : P → Idl P` is an isomorphism of
Ω-categories

  `C(T̂(P, O_P), D) ≅ OPreΣ((P, O_P), (D, O_D))`,

natural in both arguments. Its inverse sends a family `f` to the family of extensions
`f♯(I) = ⊔ {f(p) | p ∈ I}`.

Both directions come from the external bijection applied with the power `D^Γ` as target: a
family over `Γ` is a map into `D^Γ` (`HomObjects`), and Proposition 13.6 for `D^Γ` is the
family version of Proposition 13.6 for `D`. Since the isomorphism is a map of Ω-categories,
it commutes with substitution in the parameter.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open IndexedLogic OmegaCat Ideal

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω Γ Δ T : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}

namespace ObservedPreorder

variable (X : ObservedPreorder ρ σ) (D : ObservedDcpo ρ σ)

/-- The free effective dcpo `T̂(P, O_P)` as an observed dcpo. -/
abbrev freeObs : ObservedDcpo ρ σ :=
  EffectiveDcpo.toObservedDcpo.obj (completionMonad.free.obj X)

/-- `(D, O_D)` as an observed preorder. -/
abbrev underlying : ObservedPreorder ρ σ := ObservedDcpo.toObservedPreorder.obj D

/-- The unit `y : P → Idl P` into the free effective dcpo. -/
abbrev unitArrow : X.carrier.carrier ⟶ (freeObs X).dcpo.A.carrier :=
  (Ideal.yoneda X.carrier).arrow

/-- Proposition 13.6 (external) for observed dcpos: restriction along the unit is an order
isomorphism `ODcpoΣ(T̂(P, O_P), E) ≅ OPreΣ((P, O_P), (E, O_E))`. -/
def freeRestrict (E : ObservedDcpo ρ σ) : (freeObs X ⟶ E) ≃o (X ⟶ underlying E) where
  toFun h := EffectiveDcpo.freeExtension X (EffectiveDcpo.ofObservedDcpo.obj E)
    (EffectiveDcpo.ofObservedDcpo.map h)
  invFun g := EffectiveDcpo.toObservedDcpo.map
    ((EffectiveDcpo.freeExtension X (EffectiveDcpo.ofObservedDcpo.obj E)).symm g)
  left_inv h := by
    change EffectiveDcpo.toObservedDcpo.map ((EffectiveDcpo.freeExtension X _).symm
      (EffectiveDcpo.freeExtension X _ (EffectiveDcpo.ofObservedDcpo.map h))) = h
    rw [OrderIso.symm_apply_apply]
    rfl
  right_inv g :=
    (EffectiveDcpo.freeExtension X (EffectiveDcpo.ofObservedDcpo.obj E)).apply_symm_apply g
  map_rel_iff' := (EffectiveDcpo.freeExtension X (EffectiveDcpo.ofObservedDcpo.obj E)).le_iff_le

variable {X D}

theorem freeRestrict_arrow {E : ObservedDcpo ρ σ} (h : freeObs X ⟶ E) :
    (freeRestrict X E h).map.arrow = unitArrow X ≫ h.map.f.arrow :=
  congrArg OmegaFunctor.arrow
    (EffectiveDcpo.freeExtension_map X _ (EffectiveDcpo.ofObservedDcpo.map h))

theorem freeRestrict_symm_map {E : ObservedDcpo ρ σ} (g : X ⟶ underlying E) :
    ((freeRestrict X E).symm g).map.f = Ideal.completionFunctor.map g.map ≫ E.dcpo.a := by
  change ((EffectiveDcpo.freeExtension X (EffectiveDcpo.ofObservedDcpo.obj E)).symm g).f.map = _
  rw [EffectiveDcpo.freeExtension_symm_map]
  rfl

theorem unitArrow_naturality {X' : ObservedPreorder ρ σ} (m : X' ⟶ X) :
    unitArrow X' ≫ (EffectiveDcpo.toObservedDcpo.map (completionMonad.free.map m)).map.f.arrow =
      m.map.arrow ≫ unitArrow X :=
  (congrArg (fun f => f.map.arrow) (completionMonad.η.naturality m)).symm

variable (X D)

private def restrictArrow :
    (ObservedDcpo.homObject (freeObs X) D).carrier ⟶ (homObject X (underlying D)).carrier :=
  ofPowerHom (freeRestrict X (ObservedDcpo.powerObs _ D)
    (ObservedDcpo.toPowerHom (X := freeObs X) (Y := D) (𝟙 _)))

variable {X D}

private theorem valueAt_restrictArrow (F : Γ ⟶ (ObservedDcpo.homObject (freeObs X) D).carrier)
    (x : Γ ⟶ X.carrier.carrier) :
    valueAt X (underlying D) (F ≫ restrictArrow X D) x =
      ObservedDcpo.valueAt (freeObs X) D F (x ≫ unitArrow X) := by
  rw [restrictArrow, valueAt_ofPowerHom, freeRestrict_arrow, ← Category.assoc,
    ObservedDcpo.powerAt_toPowerHom, Category.comp_id]

variable (X D)

/-- Restriction along the unit, `f ↦ f ∘ y`, on hom-objects. -/
def restrict :
    ObservedDcpo.homObject (freeObs X) D ⟶ homObject X (underlying D) :=
  OmegaFunctor.ofArrow (restrictArrow X D) fun T F G h => (homObject_relates ..).mpr
    fun U e x => by
      rw [← Category.assoc, valueAt_restrictArrow, ← Category.assoc, valueAt_restrictArrow]
      exact (ObservedDcpo.homObject_relates ..).mp h e _

variable {X D}

/-- The restriction of a family of effective maps out of `T̂P` is its value on principal
ideals: `(f ∘ y)(p) = f(↓p)`. -/
@[simp] theorem valueAt_restrict (F : Γ ⟶ (ObservedDcpo.homObject (freeObs X) D).carrier)
    (x : Γ ⟶ X.carrier.carrier) :
    valueAt X (underlying D) (F ≫ (restrict X D).arrow) x =
      ObservedDcpo.valueAt (freeObs X) D F (x ≫ unitArrow X) :=
  valueAt_restrictArrow F x

/-- Restriction is the external restriction `ODcpoΣ(T̂P, D^Γ) → OPreΣ(P, D^Γ)` on the
corresponding maps into the power. -/
theorem toPowerHom_restrict (F : Γ ⟶ (ObservedDcpo.homObject (freeObs X) D).carrier) :
    toPowerHom (F ≫ (restrict X D).arrow) =
      freeRestrict X (ObservedDcpo.powerObs Γ D) (ObservedDcpo.toPowerHom F) := by
  apply hom_ext
  apply OmegaFunctor.ext
  apply power_ext
  intro T e γ
  rw [powerAt_toPowerHom, ← Category.assoc γ, valueAt_restrict, freeRestrict_arrow,
    ← Category.assoc e, ObservedDcpo.powerAt_toPowerHom]

variable (X D)

private def extendArrow :
    (homObject X (underlying D)).carrier ⟶ (ObservedDcpo.homObject (freeObs X) D).carrier :=
  ObservedDcpo.ofPowerHom ((freeRestrict X (ObservedDcpo.powerObs _ D)).symm
    (toPowerHom (X := X) (Y := D) (𝟙 _)))

private theorem extendArrow_restrict : extendArrow X D ≫ (restrict X D).arrow = 𝟙 _ :=
  homObject_ext fun T e x => by
    rw [Category.comp_id, ← Category.assoc, valueAt_restrict, extendArrow,
      ObservedDcpo.valueAt_ofPowerHom, Category.assoc, ← freeRestrict_arrow,
      OrderIso.apply_symm_apply, powerAt_toPowerHom, Category.comp_id]

private theorem restrict_reflects ⦃T : C⦄
    (F G : T ⟶ (ObservedDcpo.homObject (freeObs X) D).carrier)
    (h : (homObject X (underlying D)).relates (F ≫ (restrict X D).arrow)
      (G ≫ (restrict X D).arrow)) :
    (ObservedDcpo.homObject (freeObs X) D).relates F G := by
  rw [← ObservedDcpo.toPowerHom_le_iff]
  have h' := (toPowerHom_le_iff _ _).mpr h
  rw [toPowerHom_restrict, toPowerHom_restrict] at h'
  exact (OrderIso.le_iff_le _).mp h'

/-- Proposition 13.6 on hom-objects: restriction along the unit is an isomorphism of
Ω-categories `C(T̂(P, O_P), D) ≅ OPreΣ((P, O_P), (D, O_D))`. -/
def freeHomIso : ObservedDcpo.homObject (freeObs X) D ≅ homObject X (underlying D) :=
  isoOfSection (restrict X D) (ObservedDcpo.homObject_separated _ _) (extendArrow X D)
    (extendArrow_restrict X D) (restrict_reflects X D)

@[simp] theorem freeHomIso_hom : (freeHomIso X D).hom = restrict X D := rfl

theorem freeHomIso_inv_arrow : (freeHomIso X D).inv.arrow = extendArrow X D := rfl

variable {X D}

/-- The extension formula: `f♯(I)` is the supremum of `{f(p) | p ∈ I}`, for every member of
the family. -/
theorem valueAt_freeHomIso_inv_le (G : Γ ⟶ (homObject X (underlying D)).carrier)
    (I : Γ ⟶ (freeObs X).dcpo.A.carrier) (z : Γ ⟶ D.dcpo.A.carrier) :
    D.dcpo.A.relates (ObservedDcpo.valueAt (freeObs X) D (G ≫ (freeHomIso X D).inv.arrow) I) z ↔
      ∀ ⦃T : C⦄ (e : T ⟶ Γ) (p : T ⟶ X.carrier.carrier), Ideal.Mem X.carrier p (e ≫ I) →
        D.dcpo.A.relates (valueAt X (underlying D) (e ≫ G) p) (e ≫ z) := by
  rw [freeHomIso_inv_arrow, extendArrow, ObservedDcpo.valueAt_ofPowerHom, freeRestrict_symm_map]
  refine (powerAt_pushSup_le (D := D.dcpo) (toPowerHom (X := X) (Y := D) (𝟙 _)).map I G z).trans
    ?_
  simp only [powerAt_toPowerHom, Category.comp_id]

/-- The extension of a family restricts to it. -/
@[simp] theorem valueAt_freeHomIso_inv (G : Γ ⟶ (homObject X (underlying D)).carrier)
    (x : Γ ⟶ X.carrier.carrier) :
    ObservedDcpo.valueAt (freeObs X) D (G ≫ (freeHomIso X D).inv.arrow) (x ≫ unitArrow X) =
      valueAt X (underlying D) G x := by
  rw [← valueAt_restrict, Category.assoc, freeHomIso_inv_arrow, extendArrow_restrict,
    Category.comp_id]

/-! ### Naturality -/

/-- Naturality in the effective dcpo: `(k ∘ f) ∘ y = k ∘ (f ∘ y)`. -/
theorem restrict_homPost {D' : ObservedDcpo ρ σ} (k : D ⟶ D') :
    ObservedDcpo.homPost (freeObs X) k ≫ restrict X D' =
      restrict X D ≫ homPost X (ObservedDcpo.toObservedPreorder.map k) := by
  apply OmegaFunctor.ext
  rw [OmegaFunctor.arrow_comp, OmegaFunctor.arrow_comp]
  refine homObject_ext (X := X) (Y := underlying D') fun T e x => ?_
  rw [← Category.assoc, valueAt_restrict, ← Category.assoc, valueAt_homPost, valueAt_restrict,
    ObservedDcpo.valueAt_homPost]

/-- Naturality in the observed preorder: `(f ∘ T̂m) ∘ y = (f ∘ y) ∘ m`. -/
theorem restrict_homPre {X' : ObservedPreorder ρ σ} (m : X' ⟶ X) :
    ObservedDcpo.homPre D (EffectiveDcpo.toObservedDcpo.map (completionMonad.free.map m)) ≫
        restrict X' D = restrict X D ≫ homPre (underlying D) m := by
  apply OmegaFunctor.ext
  rw [OmegaFunctor.arrow_comp, OmegaFunctor.arrow_comp]
  refine homObject_ext (X := X') (Y := underlying D) fun T e x => ?_
  rw [← Category.assoc, valueAt_restrict, ← Category.assoc, valueAt_homPre, valueAt_restrict,
    ObservedDcpo.valueAt_homPre, Category.assoc x, unitArrow_naturality, Category.assoc]

/-- Naturality of the isomorphism in the effective dcpo. -/
theorem freeHomIso_naturality {D' : ObservedDcpo ρ σ} (k : D ⟶ D') :
    ObservedDcpo.homPost (freeObs X) k ≫ (freeHomIso X D').hom =
      (freeHomIso X D).hom ≫ homPost X (ObservedDcpo.toObservedPreorder.map k) :=
  restrict_homPost k

/-- Naturality of the isomorphism in the observed preorder. -/
theorem freeHomIso_naturality_left {X' : ObservedPreorder ρ σ} (m : X' ⟶ X) :
    ObservedDcpo.homPre D (EffectiveDcpo.toObservedDcpo.map (completionMonad.free.map m)) ≫
        (freeHomIso X' D).hom = (freeHomIso X D).hom ≫ homPre (underlying D) m :=
  restrict_homPre m

end ObservedPreorder

end EffectiveDomainTheory
