import EffectiveDomainTheory.PartialFunctions.Recursion.PointedRecursion
import EffectiveDomainTheory.PartialFunctions.Slices.SliceIndexedExtension
import EffectiveDomainTheory.PartialFunctions.Slices.SliceNumerals

/-!
# Recursion commutes with substitution in the ambient topos (§34.1, Theorem 34.4)

Theorem 34.4 ends: "these constructions commute with substitution in the ambient topos". For
`u : T ⟶ S` let `u* : EDcpoΣ(E/S) → EDcpoΣ(E/T)` be the reindexing of Proposition 33.3.

* `u*` preserves finite products of effective dcpos (`prodObsIso`, `terminalObsIso`), and
  effective least elements (`observedBottom`).
* `N_S = N × S → S` is overt in `E/S` when `N` is overt (`overt_numerals`).
* **`u*(F†) = (u* F)†`** for `F : X × D → D` over `S`, with `u* F` read through
  `u*(X × D) ≅ u* X × u* D` (`observedMap_dagger`); `u*(F†)` is the least solution because
  elements of `u* X` over `T` are elements of `X` over `S`.
* `u*` restricts to `C⊥(E/S) → C⊥(E/T)` (`pointedFunctor`), and commutes with the Conway operator
  (`pointedFunctor_dagger`) and with the trace (34.2) (`pointedFunctor_trace`).
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory.Slice

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality IndexedLogic InternalLogic ObservedDcpo

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable {Ω : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω} {S T : C} {u : T ⟶ S}

/-! ## Overtness of the numerals of a slice -/

/-- **`N` is overt in every slice** when it is overt in `E`. -/
theorem overt_numerals [MonoidalClosed C] {𝒩 : NumeralObject C} (hN : Overt ρ σ 𝒩.N) (S : C) :
    Overt (rho ρ S) (sigma σ S) (numerals 𝒩 S).N := by
  intro W
  rw [preservesSemidecidable_iff_left]
  exact hN.projection S (IsPullback.of_hasPullback (snd 𝒩.N S) W.hom)

/-! ## Comparisons of underlying objects -/

variable (u) in
/-- `u*(X × Y) ≅ u* X × u* Y` in `E/T`. -/
def prodCarrierIso (X Y : Over S) :
    (reindex u).obj (X ⊗ Y) ≅ (reindex u).obj X ⊗ (reindex u).obj Y where
  hom := lift ((reindex u).map (fst X Y)) ((reindex u).map (snd X Y))
  inv := ofS (lift (toS (fst _ _)) (toS (snd _ _)))
  hom_inv_id := by
    apply toS_injective
    rw [toS_comp, toS_ofS, comp_lift, ← toS_comp, ← toS_comp, lift_fst, lift_snd]
    apply CartesianMonoidalCategory.hom_ext
    · rw [lift_fst, ← Category.id_comp ((reindex u).map (fst X Y)), toS_comp_map]
    · rw [lift_snd, ← Category.id_comp ((reindex u).map (snd X Y)), toS_comp_map]
  inv_hom_id := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, Category.id_comp]
      apply toS_injective
      rw [toS_comp_map, toS_ofS, lift_fst]
    · rw [Category.assoc, lift_snd, Category.id_comp]
      apply toS_injective
      rw [toS_comp_map, toS_ofS, lift_snd]

omit [CartesianMonoidalCategory C] in
/-- A pair of elements over `T`, read over `S`. -/
theorem toS_lift_prodCarrierIso_inv {X Y : Over S} {W : Over T} (x : W ⟶ (reindex u).obj X)
    (y : W ⟶ (reindex u).obj Y) :
    toS (lift x y ≫ (prodCarrierIso u X Y).inv) = lift (toS x) (toS y) := by
  change toS (lift x y ≫ ofS _) = _
  rw [toS_comp, toS_ofS, comp_lift, ← toS_comp, ← toS_comp, lift_fst, lift_snd]

variable [MonoidalClosed (Over S)] [MonoidalClosed (Over T)]

omit [MonoidalClosed (Over S)] [MonoidalClosed (Over T)] in
/-- The order of `u* P × u* Q` is the order of `u*(P × Q)`. -/
theorem prodCarrierIso_relates (P Q : OmegaCat (rho ρ S)) {W : Over T}
    (x y : W ⟶ (reindex u).obj (P.carrier ⊗ Q.carrier)) :
    ((omegaObj u P).product (omegaObj u Q)).relates
        (x ≫ (prodCarrierIso u P.carrier Q.carrier).hom)
        (y ≫ (prodCarrierIso u P.carrier Q.carrier).hom) ↔
      (omegaObj u (P.product Q)).relates x y := by
  have hf : ∀ z : W ⟶ (reindex u).obj (P.carrier ⊗ Q.carrier),
      toS ((z ≫ (prodCarrierIso u P.carrier Q.carrier).hom) ≫ fst _ _) = toS z ≫ fst _ _ :=
    fun z => by
      rw [← toS_comp_map, Category.assoc]; exact congrArg (fun k => toS (z ≫ k)) (lift_fst _ _)
  have hs : ∀ z : W ⟶ (reindex u).obj (P.carrier ⊗ Q.carrier),
      toS ((z ≫ (prodCarrierIso u P.carrier Q.carrier).hom) ≫ snd _ _) = toS z ≫ snd _ _ :=
    fun z => by
      rw [← toS_comp_map, Category.assoc]; exact congrArg (fun k => toS (z ≫ k)) (lift_snd _ _)
  have h₁ := OmegaCat.product_relates (P := omegaObj u P) (Q := omegaObj u Q)
    (x ≫ (prodCarrierIso u P.carrier Q.carrier).hom)
    (y ≫ (prodCarrierIso u P.carrier Q.carrier).hom)
  have h₂ := relates_omegaObj (P.product Q) x y
  have h₃ := OmegaCat.product_relates (P := P) (Q := Q) (toS x) (toS y)
  have h₄ := relates_omegaObj P ((x ≫ (prodCarrierIso u P.carrier Q.carrier).hom) ≫ fst _ _)
    ((y ≫ (prodCarrierIso u P.carrier Q.carrier).hom) ≫ fst _ _)
  have h₅ := relates_omegaObj Q ((x ≫ (prodCarrierIso u P.carrier Q.carrier).hom) ≫ snd _ _)
    ((y ≫ (prodCarrierIso u P.carrier Q.carrier).hom) ≫ snd _ _)
  rw [hf, hf] at h₄
  rw [hs, hs] at h₅
  exact h₁.trans ((and_congr h₄ h₅).trans (h₂.trans h₃).symm)

variable (u) in
/-- `u*(P × Q) ≅ u* P × u* Q` as internal Ω-categories. -/
def prodOmegaIso (P Q : OmegaCat (rho ρ S)) :
    omegaObj u (P.product Q) ≅ (omegaObj u P).product (omegaObj u Q) :=
  omegaIso (P := omegaObj u (P.product Q)) (Q := (omegaObj u P).product (omegaObj u Q))
    (prodCarrierIso u P.carrier Q.carrier) fun _ x y => prodCarrierIso_relates P Q x y

/-! ## `u*` preserves finite products of effective dcpos -/

section Products

variable (u) in
/-- The comparison `⟨u* π₁, u* π₂⟩ : u*(X × D) → u* X × u* D`. -/
def prodObsHom (X D : ObservedDcpo (rho ρ S) (sigma σ S)) :
    observedObj u (ObservedDcpo.prod X D) ⟶
      ObservedDcpo.prod (observedObj u X) (observedObj u D) :=
  prodLift (observedMap u (prodFst X D)) (observedMap u (prodSnd X D))

theorem prodObsHom_f (X D : ObservedDcpo (rho ρ S) (sigma σ S)) :
    (prodObsHom u X D).map.f = (prodOmegaIso u X.dcpo.A D.dcpo.A).hom :=
  OmegaFunctor.ext rfl

instance (X D : ObservedDcpo (rho ρ S) (sigma σ S)) : IsIso (prodObsHom u X D).map.f := by
  rw [prodObsHom_f]; infer_instance

instance (X D : ObservedDcpo (rho ρ S) (sigma σ S)) : IsIso (prodObsHom u X D).map :=
  Monad.algebra_iso_of_iso _ _

theorem inv_prodObsHom_f (X D : ObservedDcpo (rho ρ S) (sigma σ S)) :
    (inv (prodObsHom u X D).map).f = (prodOmegaIso u X.dcpo.A D.dcpo.A).inv := by
  rw [← cancel_epi (prodOmegaIso u X.dcpo.A D.dcpo.A).hom, Iso.hom_inv_id, ← prodObsHom_f,
    ← Monad.Algebra.comp_f, IsIso.hom_inv_id]
  rfl

variable (u) in
/-- The inverse comparison `u* X × u* D → u*(X × D)` of internal Ω-categories. -/
abbrev prodOmegaInv (X D : ObservedDcpo (rho ρ S) (sigma σ S)) :
    (prodDcpo (observedObj u X) (observedObj u D)).A ⟶ omegaObj u (prodDcpo X D).A :=
  (prodOmegaIso u X.dcpo.A D.dcpo.A).inv

theorem prodOmegaInv_first (X D : ObservedDcpo (rho ρ S) (sigma σ S)) :
    prodOmegaInv u X D ≫ omegaMap u (Ideal.productFirst X.dcpo D.dcpo).f =
      (Ideal.productFirst (observedObj u X).dcpo (observedObj u D).dcpo).f := by
  refine (Iso.inv_comp_eq (prodOmegaIso u X.dcpo.A D.dcpo.A)).mpr ?_
  exact OmegaFunctor.ext (lift_fst _ _).symm

theorem prodOmegaInv_second (X D : ObservedDcpo (rho ρ S) (sigma σ S)) :
    prodOmegaInv u X D ≫ omegaMap u (Ideal.productSecond X.dcpo D.dcpo).f =
      (Ideal.productSecond (observedObj u X).dcpo (observedObj u D).dcpo).f := by
  refine (Iso.inv_comp_eq (prodOmegaIso u X.dcpo.A D.dcpo.A)).mpr ?_
  exact OmegaFunctor.ext (lift_snd _ _).symm

/-- The reindexed rectangle `u*(π₁* U₁ ∧ π₂* U₂)`, with `Uᵢ = u* Vᵢ`. -/
theorem upS_rectangle (X D : ObservedDcpo (rho ρ S) (sigma σ S)) {W : Over T}
    (V₁ : W ⟶ (Upper.obj (omegaObj u X.dcpo.A)).carrier)
    (V₂ : W ⟶ (Upper.obj (omegaObj u D.dcpo.A)).carrier) :
    upS u (lift (V₁ ≫ Upper.comap (omegaMap u (Ideal.productFirst X.dcpo D.dcpo).f))
        (V₂ ≫ Upper.comap (omegaMap u (Ideal.productSecond X.dcpo D.dcpo).f)) ≫
          Upper.meet (omegaObj u (prodDcpo X D).A)) =
      lift (upS u V₁ ≫ Upper.comap (Ideal.productFirst X.dcpo D.dcpo).f)
        (upS u V₂ ≫ Upper.comap (Ideal.productSecond X.dcpo D.dcpo).f) ≫
          Upper.meet (prodDcpo X D).A :=
  (upS_meet (P := (prodDcpo X D).A) _ _).trans (congrArg₂ (fun a b => lift a b ≫ Upper.meet _)
    (upS_comap (Ideal.productFirst X.dcpo D.dcpo).f V₁)
    (upS_comap (Ideal.productSecond X.dcpo D.dcpo).f V₂))

omit [MonoidalClosed (Over S)] in
/-- Inverse images of rectangles: `g* (f₁* V₁ ∧ f₂* V₂) = (f₁ g)* V₁ ∧ (f₂ g)* V₂`. -/
theorem rectangle_comap {P Q₁ Q₂ R : OmegaCat (rho ρ T)} {f₁ : P ⟶ Q₁} {f₂ : P ⟶ Q₂} (g : R ⟶ P)
    {h₁ : R ⟶ Q₁} {h₂ : R ⟶ Q₂} (e₁ : g ≫ f₁ = h₁) (e₂ : g ≫ f₂ = h₂) {W : Over T}
    (V₁ : W ⟶ (Upper.obj Q₁).carrier) (V₂ : W ⟶ (Upper.obj Q₂).carrier) :
    (lift (V₁ ≫ Upper.comap f₁) (V₂ ≫ Upper.comap f₂) ≫ Upper.meet P) ≫ Upper.comap g =
      lift (V₁ ≫ Upper.comap h₁) (V₂ ≫ Upper.comap h₂) ≫ Upper.meet R := by
  subst e₁ e₂
  rw [Upper.meet_comap, Upper.comap_comp, Upper.comap_comp, Category.assoc, Category.assoc]

/-- The inverse comparison pulls a reindexed rectangle back to a rectangle. -/
theorem rectangle_prodOmegaInv (X D : ObservedDcpo (rho ρ S) (sigma σ S)) {W : Over T}
    (V₁ : W ⟶ (Upper.obj (omegaObj u X.dcpo.A)).carrier)
    (V₂ : W ⟶ (Upper.obj (omegaObj u D.dcpo.A)).carrier) :
    (lift (V₁ ≫ Upper.comap (omegaMap u (Ideal.productFirst X.dcpo D.dcpo).f))
        (V₂ ≫ Upper.comap (omegaMap u (Ideal.productSecond X.dcpo D.dcpo).f)) ≫
          Upper.meet (omegaObj u (prodDcpo X D).A)) ≫ Upper.comap (prodOmegaInv u X D) =
      lift (V₁ ≫ Upper.comap (Ideal.productFirst (observedObj u X).dcpo (observedObj u D).dcpo).f)
        (V₂ ≫ Upper.comap (Ideal.productSecond (observedObj u X).dcpo (observedObj u D).dcpo).f) ≫
          Upper.meet (prodDcpo (observedObj u X) (observedObj u D)).A :=
  rectangle_comap (prodOmegaInv u X D) (prodOmegaInv_first X D) (prodOmegaInv_second X D) V₁ V₂

/-- Reindexed rectangles are rectangles. -/
theorem obs_inv_prodObsHom (X D : ObservedDcpo (rho ρ S) (sigma σ S)) {W : Over T}
    (V : W ⟶ (Upper.obj (omegaObj u (prodDcpo X D).A)).carrier)
    (hV : (observedObj u (ObservedDcpo.prod X D)).obs.Factors V) :
    (ObservedDcpo.prod (observedObj u X) (observedObj u D)).obs.Factors
      (V ≫ Upper.comap (prodOmegaInv u X D)) := by
  change (obsT u (generated (sigma σ S) _ _)).Factors V at hV
  rw [obsT_generated] at hV
  refine preserves_of_generated (ObservedDcpo.prod (observedObj u X) (observedObj u D))
    (P := omegaObj u (prodDcpo X D).A) (prodOmegaInv u X D) (fun W V hV => ?_) hV
  rw [factors_obsT] at hV
  have hV' : Locally W fun W' e => ∃ a : (push u).obj W' ⟶ (X.obs : Over S) ⊗ (D.obs : Over S),
      a ≫ rectangle X D = (push u).map e ≫ upS u V := by
    refine (locally_push_iff (Q := fun V' e => ∃ a : V' ⟶ (X.obs : Over S) ⊗ (D.obs : Over S),
      a ≫ rectangle X D = e ≫ upS u V) (fun _ _ => Iff.rfl)).mpr ?_
    obtain ⟨V', e, he, a, ha, -⟩ := (holds_exists ..).mp hV
    exact ⟨V', e, he, a, ha⟩
  obtain ⟨W', e, _, a, ha⟩ := hV'
  apply holds_of_cover e
  obtain ⟨V₁, h₁⟩ := exists_upS (u := u) ((a ≫ fst _ _) ≫ X.obs.arrow)
  obtain ⟨V₂, h₂⟩ := exists_upS (u := u) ((a ≫ snd _ _) ≫ D.obs.arrow)
  have hO₁ : (obsT u X.obs).Factors V₁ := by
    rw [factors_obsT, h₁]; exact Subobject.factors_comp_arrow _
  have hO₂ : (obsT u D.obs).Factors V₂ := by
    rw [factors_obsT, h₂]; exact Subobject.factors_comp_arrow _
  have hr : a ≫ rectangle X D =
      lift (upS u V₁ ≫ Upper.comap (Ideal.productFirst X.dcpo D.dcpo).f)
        (upS u V₂ ≫ Upper.comap (Ideal.productSecond X.dcpo D.dcpo).f) ≫
          Upper.meet (prodDcpo X D).A := by
    rw [h₁, h₂, rectangle, comp_lift_assoc]
    simp only [Category.assoc]
  have key : e ≫ V = lift (V₁ ≫ Upper.comap (omegaMap u (Ideal.productFirst X.dcpo D.dcpo).f))
      (V₂ ≫ Upper.comap (omegaMap u (Ideal.productSecond X.dcpo D.dcpo).f)) ≫
        Upper.meet (omegaObj u (prodDcpo X D).A) :=
    upS_injective (u := u)
      ((upS_comp e V).symm.trans (ha.symm.trans (hr.trans (upS_rectangle X D V₁ V₂).symm)))
  rw [← Category.assoc, key, rectangle_prodOmegaInv]
  exact obs_meet _ ((prodFst (observedObj u X) (observedObj u D)).preserves V₁ hO₁)
    ((prodSnd (observedObj u X) (observedObj u D)).preserves V₂ hO₂)

variable (u) in
/-- **`u*` preserves binary products of effective dcpos**: `u*(X × D) ≅ u* X × u* D`. -/
def prodObsIso (X D : ObservedDcpo (rho ρ S) (sigma σ S)) :
    observedObj u (ObservedDcpo.prod X D) ≅
      ObservedDcpo.prod (observedObj u X) (observedObj u D) where
  hom := prodObsHom u X D
  inv := ⟨inv (prodObsHom u X D).map, fun _ V hV => by
    rw [inv_prodObsHom_f]
    exact obs_inv_prodObsHom X D V hV⟩
  hom_inv_id := ObservedDcpo.Hom.ext (IsIso.hom_inv_id (prodObsHom u X D).map)
  inv_hom_id := ObservedDcpo.Hom.ext (IsIso.inv_hom_id (prodObsHom u X D).map)

theorem prodObsIso_inv_arr (X D : ObservedDcpo (rho ρ S) (sigma σ S)) :
    arr (prodObsIso u X D).inv = (prodCarrierIso u X.dcpo.A.carrier D.dcpo.A.carrier).inv :=
  congrArg OmegaFunctor.arrow (inv_prodObsHom_f X D)

@[reassoc] theorem prodObsIso_hom_fst (X D : ObservedDcpo (rho ρ S) (sigma σ S)) :
    (prodObsIso u X D).hom ≫ prodFst (observedObj u X) (observedObj u D) =
      observedMap u (prodFst X D) :=
  (prodIsLimit (observedObj u X) (observedObj u D)).fac
    (BinaryFan.mk (observedMap u (prodFst X D)) (observedMap u (prodSnd X D))) ⟨.left⟩

@[reassoc] theorem prodObsIso_hom_snd (X D : ObservedDcpo (rho ρ S) (sigma σ S)) :
    (prodObsIso u X D).hom ≫ prodSnd (observedObj u X) (observedObj u D) =
      observedMap u (prodSnd X D) :=
  (prodIsLimit (observedObj u X) (observedObj u D)).fac
    (BinaryFan.mk (observedMap u (prodFst X D)) (observedMap u (prodSnd X D))) ⟨.right⟩

/-- `u* f` read through the product comparison, on a pair of elements. -/
theorem toS_lift_prodObsIso_inv {X D E : ObservedDcpo (rho ρ S) (sigma σ S)}
    (F : ObservedDcpo.prod X D ⟶ E) {W : Over T}
    (x : W ⟶ (reindex u).obj X.dcpo.A.carrier) (d : W ⟶ (reindex u).obj D.dcpo.A.carrier) :
    toS (lift x d ≫ arr ((prodObsIso u X D).inv ≫ observedMap u F)) =
      lift (toS x) (toS d) ≫ arr F := by
  change toS (lift x d ≫ arr (prodObsIso u X D).inv ≫ (reindex u).map (arr F)) = _
  rw [prodObsIso_inv_arr, ← Category.assoc, toS_comp_map]
  exact congrArg (· ≫ arr F) (toS_lift_prodCarrierIso_inv x d)

end Products

/-! ## `u*` preserves the terminal effective dcpo -/

section Terminal

variable (ρ σ u) in
/-- The comparison `u* 1 → 1`. -/
def terminalObsHom :
    observedObj u (terminal (ρ := rho ρ S) (σ := sigma σ S)) ⟶
      terminal (ρ := rho ρ T) (σ := sigma σ T) :=
  toTerminal _

variable (ρ u) in
/-- `u* 1 ≅ 1` as internal Ω-categories. -/
def terminalOmegaIso :
    omegaObj u (Ideal.terminalDcpo (rho ρ S)).A ≅ (Ideal.terminalDcpo (rho ρ T)).A :=
  omegaIso ((isTerminal_reindex u).uniqueUpToIso isTerminalTensorUnit) fun _ _ _ => by
    rw [relates_omegaObj]
    exact iff_of_true (OmegaCat.unitCategory_relates ..) (OmegaCat.unitCategory_relates ..)

theorem terminalObsHom_f :
    (terminalObsHom ρ σ u).map.f = (terminalOmegaIso ρ u).hom :=
  OmegaFunctor.ext (isTerminalTensorUnit.hom_ext _ _)

instance : IsIso (terminalObsHom ρ σ u).map.f := by
  rw [terminalObsHom_f]; infer_instance

instance : IsIso (terminalObsHom ρ σ u).map :=
  Monad.algebra_iso_of_iso _ _

theorem inv_terminalObsHom_f :
    (inv (terminalObsHom ρ σ u).map).f = (terminalOmegaIso ρ u).inv := by
  rw [← cancel_epi (terminalOmegaIso ρ u).hom, Iso.hom_inv_id, ← terminalObsHom_f (σ := σ),
    ← Monad.Algebra.comp_f, IsIso.hom_inv_id]
  rfl

variable (ρ σ u) in
/-- **`u*` preserves the terminal effective dcpo.** -/
def terminalObsIso :
    observedObj u (terminal (ρ := rho ρ S) (σ := sigma σ S)) ≅
      terminal (ρ := rho ρ T) (σ := sigma σ T) where
  hom := terminalObsHom ρ σ u
  inv := ⟨inv (terminalObsHom ρ σ u).map, fun _ V hV => by
    rw [inv_terminalObsHom_f]
    change (obsT u (generated (sigma σ S) _ _)).Factors V at hV
    rw [obsT_generated] at hV
    refine preserves_of_generated (terminal (ρ := rho ρ T) (σ := sigma σ T))
      (terminalOmegaIso ρ u).inv (fun W V hV => ?_) hV
    rw [factors_obsT, Upper.factors_topGenerator] at hV
    have h : V = toUnit W ≫ Upper.top _ := upS_injective (u := u) (by rw [hV, upS_top])
    rw [h, Category.assoc, Upper.top_comap]
    exact obs_top _ W⟩
  hom_inv_id := ObservedDcpo.Hom.ext (IsIso.hom_inv_id (terminalObsHom ρ σ u).map)
  inv_hom_id := ObservedDcpo.Hom.ext (IsIso.inv_hom_id (terminalObsHom ρ σ u).map)

end Terminal

/-! ## `u*(F†) = (u* F)†` -/

section Dagger

variable {X D : ObservedDcpo (rho ρ S) (sigma σ S)}

variable (u) in
/-- **`u*` preserves effective least elements.** -/
def observedBottom (hb : HasEffectiveBottom D) : HasEffectiveBottom (observedObj u D) where
  bot := (terminalObsIso ρ σ u).inv ≫ observedMap u hb.bot
  bot_le W d := by
    change (omegaObj u D.dcpo.A).relates
      (toUnit W ≫ arr (terminalObsIso ρ σ u).inv ≫ (reindex u).map hb.point) d
    rw [relates_omegaObj, ← Category.assoc, toS_comp_map]
    have h : toS (toUnit W ≫ arr (terminalObsIso ρ σ u).inv) = toUnit ((push u).obj W) :=
      isTerminalTensorUnit.hom_ext _ _
    rw [h]
    exact hb.bot_le (toS d)

variable (u) in
/-- `u* F` for `F : X × D → D`, read through `u*(X × D) ≅ u* X × u* D`. -/
abbrev reindexStep (F : ObservedDcpo.prod X D ⟶ D) :
    ObservedDcpo.prod (observedObj u X) (observedObj u D) ⟶ observedObj u D :=
  (prodObsIso u X D).inv ≫ observedMap u F

/-- A least solution over `S` reindexes to a least solution over `T`. -/
theorem isLeastSolution_reindex {F : ObservedDcpo.prod X D ⟶ D} {g : X ⟶ D}
    (hg : IsLeastSolution (P := X.dcpo.A) (Q := D.dcpo.A) F.map.f (arr g)) :
    IsLeastSolution (P := (observedObj u X).dcpo.A) (Q := (observedObj u D).dcpo.A)
      (reindexStep u F).map.f (arr (observedMap u g)) where
  fixed W x := by
    apply toS_injective
    refine (toS_lift_prodObsIso_inv F x _).trans ?_
    change lift (toS x) (toS (x ≫ (reindex u).map (arr g))) ≫ arr F =
      toS (x ≫ (reindex u).map (arr g))
    rw [toS_comp_map]
    exact hg.fixed (toS x)
  least W x d h := by
    have h' : D.dcpo.A.relates (lift (toS x) (toS d) ≫ arr F) (toS d) := by
      rw [← toS_lift_prodObsIso_inv F x d]
      exact (relates_omegaObj D.dcpo.A _ _).mp h
    refine (relates_omegaObj D.dcpo.A _ _).mpr ?_
    have e : toS (x ≫ arr (observedMap u g)) = toS x ≫ arr g := toS_comp_map x (arr g)
    rw [e]
    exact hg.least (toS x) (toS d) h'

/-- **Theorem 34.4, substitution in the ambient topos**: `u*(F†) = (u* F)†`, for any overt
natural numbers objects of the two slices. -/
theorem observedMap_dagger {𝒩 : NumeralObject (Over S)} {𝒩' : NumeralObject (Over T)}
    (hN : Overt (rho ρ S) (sigma σ S) 𝒩.N) (hN' : Overt (rho ρ T) (sigma σ T) 𝒩'.N)
    (F : ObservedDcpo.prod X D ⟶ D) (hb : HasEffectiveBottom D) :
    observedMap u (dagger hN F hb) = dagger hN' (reindexStep u F) (observedBottom u hb) :=
  eq_dagger hN' _ _ (isLeastSolution_reindex (dagger_isLeast hN F hb))

end Dagger

/-! ## The reindexing of `C⊥` -/

section Pointed

variable (ρ σ u) in
/-- **`u* : C⊥(E/S) → C⊥(E/T)`.** -/
def pointedFunctor :
    EffectivelyPointed (rho ρ S) (sigma σ S) ⥤ EffectivelyPointed (rho ρ T) (sigma σ T) where
  obj D := ⟨observedObj u D.obj, observedBottom u D.bottom⟩
  map f := observedMap u f
  map_id D := (observedFunctor ρ σ u).map_id D.obj
  map_comp {X Y Z} f g :=
    (observedFunctor ρ σ u).map_comp (X := X.obj) (Y := Y.obj) (Z := Z.obj) f g

variable (u) in
/-- `u*(X × D) ≅ u* X × u* D` in `C⊥`. -/
def pointedProdIso (X D : EffectivelyPointed (rho ρ S) (sigma σ S)) :
    (pointedFunctor ρ σ u).obj (X ⊗ D) ≅
      (pointedFunctor ρ σ u).obj X ⊗ (pointedFunctor ρ σ u).obj D where
  hom := (prodObsIso u X.obj D.obj).hom
  inv := (prodObsIso u X.obj D.obj).inv
  hom_inv_id := (prodObsIso u X.obj D.obj).hom_inv_id
  inv_hom_id := (prodObsIso u X.obj D.obj).inv_hom_id

variable {X Y D : EffectivelyPointed (rho ρ S) (sigma σ S)}

@[reassoc] theorem pointedProdIso_hom_fst :
    (pointedProdIso u X D).hom ≫ fst _ _ = (pointedFunctor ρ σ u).map (fst X D) :=
  prodObsIso_hom_fst X.obj D.obj

@[reassoc] theorem pointedProdIso_hom_snd :
    (pointedProdIso u X D).hom ≫ snd _ _ = (pointedFunctor ρ σ u).map (snd X D) :=
  prodObsIso_hom_snd X.obj D.obj

theorem lift_pointedProdIso_inv (f : X ⟶ Y) (g : X ⟶ D) :
    lift ((pointedFunctor ρ σ u).map f) ((pointedFunctor ρ σ u).map g) ≫
      (pointedProdIso u Y D).inv = (pointedFunctor ρ σ u).map (lift f g) := by
  rw [Iso.comp_inv_eq]
  apply CartesianMonoidalCategory.hom_ext
  · rw [lift_fst, Category.assoc, pointedProdIso_hom_fst, ← Functor.map_comp, lift_fst]
  · rw [lift_snd, Category.assoc, pointedProdIso_hom_snd, ← Functor.map_comp, lift_snd]

variable {𝒩 : NumeralObject (Over S)} {𝒩' : NumeralObject (Over T)}
variable (hN : Overt (rho ρ S) (sigma σ S) 𝒩.N) (hN' : Overt (rho ρ T) (sigma σ T) 𝒩'.N)

/-- **The Conway operator of `C⊥` commutes with substitution**: `u*(F†) = (u* F)†`. -/
theorem pointedFunctor_dagger (F : X ⊗ D ⟶ D) :
    (pointedFunctor ρ σ u).map ((EffectivelyPointed.conway hN).dagger F) =
      (EffectivelyPointed.conway hN').dagger
        ((pointedProdIso u X D).inv ≫ (pointedFunctor ρ σ u).map F) :=
  observedMap_dagger hN hN' F D.bottom

/-- **The trace (34.2) of `C⊥` commutes with substitution**: `u*(Tr^D h) = Tr^{u* D}(u* h)`. -/
theorem pointedFunctor_trace (h : X ⊗ D ⟶ Y ⊗ D) :
    (pointedFunctor ρ σ u).map ((EffectivelyPointed.trace hN).trace D h) =
      (EffectivelyPointed.trace hN').trace ((pointedFunctor ρ σ u).obj D)
        ((pointedProdIso u X D).inv ≫ (pointedFunctor ρ σ u).map h ≫
          (pointedProdIso u Y D).hom) := by
  rw [EffectivelyPointed.trace_eq, EffectivelyPointed.trace_eq]
  simp only [Category.assoc, pointedProdIso_hom_fst, pointedProdIso_hom_snd, ← Functor.map_comp]
  rw [← pointedFunctor_dagger hN hN', ← CategoryTheory.Functor.map_id,
    ← Category.assoc (lift ((pointedFunctor ρ σ u).map _) _), lift_pointedProdIso_inv,
    ← Functor.map_comp]

end Pointed

end EffectiveDomainTheory.Slice
