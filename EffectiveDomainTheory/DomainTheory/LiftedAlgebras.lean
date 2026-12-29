import EffectiveDomainTheory.DomainTheory.PartialDistributive
import EffectiveDomainTheory.DomainTheory.LiftedPoints
import EffectiveDomainTheory.DomainTheory.PointMonad
import EffectiveDomainTheory.DomainTheory.RoundedPoints

/-!
# Partiality on computational domains (§23, Corollary 23.2)

The distributive law `λ : JΣ LΣ ⇒ LΣ JΣ` of Theorem 23.1 lifts `LΣ` to the algebras of `JΣ`.

* `MonadDistributiveLaw.liftedMonad`: for any distributive law `T S ⇒ S T`, the monad `S`
  lifts to `T`-algebras, sending `(A, a)` to `(S A, T S A → S T A → S A)`. The algebra laws
  are the two `T`-equations of the law (with naturality), and the unit and multiplication of
  `S` are algebra maps by the two `S`-equations. The monad laws are those of `S`.
* `Partial.algebraMonad`: **Corollary 23.2**, partiality lifts to a monad on `AΣ = Alg(JΣ)`,
  with algebra map `JΣ LΣ A --λ_A--> LΣ JΣ A --LΣ a--> LΣ A`, where `λ` is
  `Partial.idealLambda` (`Partial.algebraMonad_obj_a`).
  It sends an admitted ideal `I` of partial elements to the partial element with extent
  `χ_I(def)` and, under it, value the supremum of the values of the defined members of `I`
  (`Partial.algebraMonad_a_value`).
* `Partial.comparisonIso`: under the semantic comparison `K` (Theorem 18.1, through
  Theorem 13.5), the partiality isomorphism `PtΣ(D⊥) ≅ LΣ PtΣ D` of (22.1) is an isomorphism of
  `JΣ`-algebras `K(D⊥) ≅ L̃Σ(K D)`. The isomorphism of points is order-preserving in both
  directions (`Partial.lambdaOrderIso`), and on algebras an order isomorphism of carriers
  preserves the selected suprema (`IdealSubmonad.algebraIsoOfIso`). As in the manuscript, the
  semantic supremum in `D⊥` of an admitted ideal of effective partial points has extent
  `χ_I(def)` and, when defined, the supremum of the same value ideal
  (`Partial.comparison_sup_value`).
* The isomorphism is natural and carries the unit and multiplication of domain lifting to those
  of the lifted monad (`Partial.comparisonNatIso`, `Partial.comparisonIso_eta`,
  `Partial.comparisonIso_mult`). Its carrier map is `Partial.lambda`
  (`Partial.comparisonIso_hom_f_arrow`). Parameter strength agrees: `Partial.lambda_strength`
  carries the strength of domain lifting to the strength of `LΣ`, because a total parameter
  changes neither the extent nor the value.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality IndexedLogic InternalLogic

/-! ## Lifting a monad to algebras along a distributive law -/

namespace MonadDistributiveLaw

variable {𝒞 : Type u} [Category.{v} 𝒞] {T S : Monad 𝒞} (l : MonadDistributiveLaw T S)

/-- The lifted algebra `(S A, T S A --λ_A--> S T A --S a--> S A)`. -/
@[simps] def liftObj (X : T.Algebra) : T.Algebra where
  A := S.obj X.A
  a := l.app.app X.A ≫ S.map X.a
  unit := by
    rw [← Category.assoc, l.unit_left, ← Functor.map_comp, X.unit]
    exact S.toFunctor.map_id X.A
  assoc := by
    have hn : T.map (S.map X.a) ≫ l.app.app X.A = l.app.app (T.obj X.A) ≫ S.map (T.map X.a) :=
      l.app.naturality X.a
    calc T.μ.app (S.obj X.A) ≫ l.app.app X.A ≫ S.map X.a
        = T.map (l.app.app X.A) ≫ l.app.app (T.obj X.A) ≫ S.map (T.μ.app X.A ≫ X.a) := by
          rw [Functor.map_comp, reassoc_of% (l.mult_left X.A)]
      _ = T.map (l.app.app X.A) ≫ l.app.app (T.obj X.A) ≫ S.map (T.map X.a) ≫ S.map X.a := by
          rw [X.assoc, Functor.map_comp]
      _ = T.map (l.app.app X.A) ≫ T.map (S.map X.a) ≫ l.app.app X.A ≫ S.map X.a := by
          rw [reassoc_of% hn]
      _ = T.map (l.app.app X.A ≫ S.map X.a) ≫ l.app.app X.A ≫ S.map X.a := by
          rw [Functor.map_comp, Category.assoc]

/-- `S f` is a map of the lifted algebras, by naturality of `λ`. -/
@[simps] def liftMap {X Y : T.Algebra} (f : X ⟶ Y) : l.liftObj X ⟶ l.liftObj Y where
  f := S.map f.f
  h := by
    have hn : T.map (S.map f.f) ≫ l.app.app Y.A = l.app.app X.A ≫ S.map (T.map f.f) :=
      l.app.naturality f.f
    change T.map (S.map f.f) ≫ l.app.app Y.A ≫ S.map Y.a =
      (l.app.app X.A ≫ S.map X.a) ≫ S.map f.f
    rw [reassoc_of% hn, ← Functor.map_comp, f.h, Functor.map_comp, Category.assoc]

/-- The unit of `S` is a map of algebras, by the unit equation `λ ∘ T η^S = η^S`. -/
@[simps] def liftEta (X : T.Algebra) : X ⟶ l.liftObj X where
  f := S.η.app X.A
  h := by
    change T.map (S.η.app X.A) ≫ l.app.app X.A ≫ S.map X.a = X.a ≫ S.η.app X.A
    rw [reassoc_of% (l.unit_right X.A)]
    exact (S.η.naturality X.a).symm

/-- The multiplication of `S` is a map of algebras, by the multiplication equation
`λ ∘ T μ^S = μ^S ∘ S λ ∘ λ`. -/
@[simps] def liftMu (X : T.Algebra) : l.liftObj (l.liftObj X) ⟶ l.liftObj X where
  f := S.μ.app X.A
  h := by
    have hμ : S.map (S.map X.a) ≫ S.μ.app X.A = S.μ.app (T.obj X.A) ≫ S.map X.a :=
      S.μ.naturality X.a
    change T.map (S.μ.app X.A) ≫ l.app.app X.A ≫ S.map X.a =
      (l.app.app (S.obj X.A) ≫ S.map (l.app.app X.A ≫ S.map X.a)) ≫ S.μ.app X.A
    rw [reassoc_of% (l.mult_right X.A), Functor.map_comp, ← hμ]
    simp only [Category.assoc]

/-- A distributive law `T S ⇒ S T` lifts `S` to a monad on `T`-algebras. -/
def liftedMonad : Monad T.Algebra where
  obj := l.liftObj
  map := l.liftMap
  map_id X := Monad.Algebra.Hom.ext (S.toFunctor.map_id X.A)
  map_comp f g := Monad.Algebra.Hom.ext (S.toFunctor.map_comp f.f g.f)
  η := { app := l.liftEta
         naturality := fun _ _ f => Monad.Algebra.Hom.ext (S.η.naturality f.f) }
  μ := { app := l.liftMu
         naturality := fun _ _ f => Monad.Algebra.Hom.ext (S.μ.naturality f.f) }
  assoc X := Monad.Algebra.Hom.ext (S.assoc X.A)
  left_unit X := Monad.Algebra.Hom.ext (S.left_unit X.A)
  right_unit X := Monad.Algebra.Hom.ext (S.right_unit X.A)

/-! The lifted monad lies over `S`. -/

@[simp] theorem liftedMonad_obj (X : T.Algebra) : l.liftedMonad.obj X = l.liftObj X := rfl

@[simp] theorem liftedMonad_map_f {X Y : T.Algebra} (f : X ⟶ Y) :
    (l.liftedMonad.map f).f = S.map f.f := rfl

@[simp] theorem liftedMonad_η_f (X : T.Algebra) : (l.liftedMonad.η.app X).f = S.η.app X.A := rfl

@[simp] theorem liftedMonad_μ_f (X : T.Algebra) : (l.liftedMonad.μ.app X).f = S.μ.app X.A := rfl

end MonadDistributiveLaw

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω Γ T : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}

/-- Membership in the image of a selected ideal under an isomorphism. -/
theorem IdealSubmonad.mem_map_iso (D : IdealSubmonad ρ) {P Q : OmegaCat ρ} (φ : P ≅ Q)
    (I : Γ ⟶ (D.obj P).carrier) (q : Γ ⟶ Q.carrier) :
    D.Mem Q q (I ≫ (D.map φ.hom).arrow) ↔ D.Mem P (q ≫ φ.inv.arrow) I := by
  constructor
  · intro h
    have h' := D.mem_map_of_mem φ.inv h
    rwa [Category.assoc, ← OmegaFunctor.arrow_comp, ← D.map_comp, φ.hom_inv_id, D.map_id,
      OmegaFunctor.arrow_id, Category.comp_id] at h'
  · intro h
    have h' := D.mem_map_of_mem φ.hom h
    rwa [Category.assoc, ← OmegaFunctor.arrow_comp, φ.inv_hom_id, OmegaFunctor.arrow_id,
      Category.comp_id] at h'

namespace Partial

open PartialMapClassifier
open ObservedDcpo (pts)

variable (hD : IsDominance ρ σ) (L : ∀ A : C, PartialMapClassifier ρ σ A)

/-! ## Corollary 23.2: partiality on `AΣ` -/

/-- **Corollary 23.2:** partiality lifts to a monad on `AΣ = Alg(JΣ)`. -/
abbrev algebraMonad : Monad (Admitted.monad ρ σ).Algebra :=
  (distributiveLaw hD L).liftedMonad

@[simp] theorem algebraMonad_obj_A (X : (Admitted.monad ρ σ).Algebra) :
    ((algebraMonad hD L).obj X).A = obj L X.A := rfl

/-- **Corollary 23.2:** the algebra map at `(A, a)` is `JΣ LΣ A --λ_A--> LΣ JΣ A --LΣ a--> LΣ A`. -/
theorem algebraMonad_obj_a (X : (Admitted.monad ρ σ).Algebra) :
    ((algebraMonad hD L).obj X).a = idealLambda hD L X.A ≫ (Partial.monad hD L).map X.a := rfl

/-- The lifted algebra map sends `I` to the partial element with extent `χ_I(def)` and, under
it, value the supremum in `A` of the values of the defined members of `I`. -/
theorem algebraMonad_a_value (X : (Admitted.monad ρ σ).Algebra)
    (I : Γ ⟶ ((Admitted.submonad ρ σ).obj (obj L X.A)).carrier) (x : Γ ⟶ X.A.carrier) :
    I ≫ ((algebraMonad hD L).obj X).a.arrow = x ≫ (L X.A.carrier).defined ↔
      Locally Γ (fun T e => ∃ y : T ⟶ X.A.carrier,
        (Admitted.submonad ρ σ).Mem (obj L X.A) (y ≫ (L X.A.carrier).defined) (e ≫ I)) ∧
      ∃ K : Γ ⟶ ((Admitted.submonad ρ σ).obj X.A).carrier,
        (∀ ⦃T : C⦄ (e : T ⟶ Γ) (a : T ⟶ X.A.carrier),
          (Admitted.submonad ρ σ).Mem X.A a (e ≫ K) ↔
            (Admitted.submonad ρ σ).Mem (obj L X.A) (a ≫ (L X.A.carrier).defined) (e ≫ I)) ∧
        x = K ≫ X.a.arrow := by
  change I ≫ (idealLambda hD L X.A).arrow ≫ (liftingFunctor hD L).map X.a.arrow = _ ↔ _
  rw [← Category.assoc, map_value hD]
  constructor
  · rintro ⟨K, hK, rfl⟩
    obtain ⟨hext, hval⟩ := (idealLambda_value hD I K).mp hK
    exact ⟨hext, K, hval, rfl⟩
  · rintro ⟨hext, K, hval, rfl⟩
    exact ⟨K, (idealLambda_value hD I K).mpr ⟨hext, hval⟩, rfl⟩

/-! ## The semantic comparison -/

/-- The semantic comparison `K : EDcpoΣ → AΣ` of Theorem 18.1, on observed dcpos through
Theorem 13.5: `K D = (PtΣ D, sup)`. -/
abbrev pointAlgebra : ObservedDcpo ρ σ ⥤ (Admitted.monad ρ σ).Algebra :=
  EffectiveDcpo.ofObservedDcpo ⋙ pointComparison hD

variable (X : ObservedDcpo ρ σ)

/-- `λ_D` is monotone for the orders of `PtΣ(D⊥) ⊆ D⊥` and of `LΣ PtΣ D`. -/
theorem lambda_monotone {a b : Γ ⟶ (pts (observed X) : C)}
    (h : ((pointAlgebra hD).obj (observed X)).A.relates a b) :
    (obj L ((pointAlgebra hD).obj X).A).relates (a ≫ lambda X hD L) (b ≫ lambda X hD L) := by
  have h' := (OmegaCat.induced_relates (obj (omegaLift ρ) X.dcpo.A) (pts (observed X)).arrow
    a b).mp h
  refine (Partial.relates_iff _ _).mpr fun S e y hy => ?_
  have hy' := (lambda_value hD L (e ≫ a) y).mp ((Category.assoc _ _ _).trans hy)
  obtain ⟨x, hx, hyx⟩ := (Partial.relates_iff _ _).mp h' e (y ≫ (pts X).arrow)
    ((Category.assoc _ _ _).symm.trans hy')
  have hpt : (pts X).Factors x := factors_of_value hD ((Category.assoc _ _ _).trans hx)
  refine ⟨(pts X).factorThru x hpt,
    (Category.assoc _ _ _).symm.trans ((lambda_value hD L (e ≫ b) _).mpr ?_),
    (OmegaCat.induced_relates X.dcpo.A (pts X).arrow _ _).mpr ?_⟩
  · rw [Subobject.factorThru_arrow, Category.assoc]
    exact hx
  · rw [Subobject.factorThru_arrow]
    exact hyx

/-- `λ_D⁻¹` is monotone. -/
theorem lambdaInv_monotone {a b : Γ ⟶ (L (pts X : C)).obj}
    (h : (obj L ((pointAlgebra hD).obj X).A).relates a b) :
    ((pointAlgebra hD).obj (observed X)).A.relates (a ≫ lambdaInv X hD L)
      (b ≫ lambdaInv X hD L) := by
  refine (OmegaCat.induced_relates (obj (omegaLift ρ) X.dcpo.A) (pts (observed X)).arrow
    _ _).mpr ((Partial.relates_iff _ _).mpr fun S e x hx => ?_)
  have hx' : (e ≫ a) ≫ lambdaInv X hD L ≫ (pts (observed X)).arrow =
      x ≫ (omegaLift ρ X.dcpo.A.carrier).defined := by
    simpa only [Category.assoc] using hx
  obtain ⟨y, hy, rfl⟩ := (lambdaInv_value hD L (e ≫ a) x).mp hx'
  obtain ⟨y', hy', hyy'⟩ := (Partial.relates_iff _ _).mp h e y hy
  refine ⟨y' ≫ (pts X).arrow, ?_, (OmegaCat.induced_relates X.dcpo.A (pts X).arrow y y').mp hyy'⟩
  have k := (lambdaInv_value hD L (e ≫ b) (y' ≫ (pts X).arrow)).mpr ⟨y', hy', rfl⟩
  simpa only [Category.assoc] using k

/-- (22.1) as an isomorphism of posets: `PtΣ(D⊥) ≅ LΣ PtΣ D`. -/
def lambdaOrderIso :
    ((pointAlgebra hD).obj (observed X)).A ≅ obj L ((pointAlgebra hD).obj X).A :=
  OmegaCat.isoOfArrows (lambda X hD L) (lambdaInv X hD L)
    (fun _ _ _ h => lambda_monotone hD L X h) (fun _ _ _ h => lambdaInv_monotone hD L X h)
    (lambda_lambdaInv X hD L) (lambdaInv_lambda X hD L)

@[simp] theorem lambdaOrderIso_hom_arrow : (lambdaOrderIso hD L X).hom.arrow = lambda X hD L :=
  rfl

@[simp] theorem lambdaOrderIso_inv_arrow :
    (lambdaOrderIso hD L X).inv.arrow = lambdaInv X hD L := rfl

/-- **Corollary 23.2:** under the semantic comparison `PtΣ(D⊥) ≅ LΣ PtΣ D`, the lifted algebra
structure is the one induced by semantic domain lifting: the partiality isomorphism is an
isomorphism of `JΣ`-algebras `K(D⊥) ≅ L̃Σ(K D)`. -/
def comparisonIso :
    (pointAlgebra hD).obj (observed X) ≅ (algebraMonad hD L).obj ((pointAlgebra hD).obj X) :=
  (Admitted.submonad ρ σ).algebraIsoOfIso (lambdaOrderIso hD L X)

@[simp] theorem comparisonIso_hom_f_arrow :
    (comparisonIso hD L X).hom.f.arrow = lambda X hD L := rfl

@[simp] theorem comparisonIso_inv_f_arrow :
    (comparisonIso hD L X).inv.f.arrow = lambdaInv X hD L := rfl

/-- The algebra-map equation of the comparison: the semantic supremum in `D⊥`, read through
`λ`, is the lifted algebra map. -/
theorem comparison_sup :
    (Admitted.monad ρ σ).map (lambdaOrderIso hD L X).hom ≫
        ((algebraMonad hD L).obj ((pointAlgebra hD).obj X)).a =
      ((pointAlgebra hD).obj (observed X)).a ≫ (lambdaOrderIso hD L X).hom :=
  (comparisonIso hD L X).hom.h

/-- The total effective points of `D⊥` are the images of the effective points of `D`. -/
theorem defined_lambdaInv :
    (L (pts X : C)).defined ≫ lambdaInv X hD L = ObservedDcpo.pointsFunctor.map (etaObs X) := by
  rw [← lambda_eta X hD L, Category.assoc, lambda_lambdaInv]
  exact Category.comp_id _

/-- The calculation of Corollary 23.2: the semantic supremum of an admitted ideal `I` of
effective points of `D⊥` is defined exactly over `χ_I(def)`, and there its value is the
supremum in `PtΣ D` of the values of the defined members of `I`. -/
theorem comparison_sup_value
    (I : Γ ⟶ ((Admitted.submonad ρ σ).obj ((pointAlgebra hD).obj (observed X)).A).carrier)
    (y : Γ ⟶ (pts X : C)) :
    I ≫ ((pointAlgebra hD).obj (observed X)).a.arrow ≫ lambda X hD L =
        y ≫ (L (pts X : C)).defined ↔
      Locally Γ (fun T e => ∃ z : T ⟶ (pts X : C),
        (Admitted.submonad ρ σ).Mem ((pointAlgebra hD).obj (observed X)).A
          (z ≫ ObservedDcpo.pointsFunctor.map (etaObs X)) (e ≫ I)) ∧
      ∃ K : Γ ⟶ ((Admitted.submonad ρ σ).obj ((pointAlgebra hD).obj X).A).carrier,
        (∀ ⦃T : C⦄ (e : T ⟶ Γ) (z : T ⟶ (pts X : C)),
          (Admitted.submonad ρ σ).Mem ((pointAlgebra hD).obj X).A z (e ≫ K) ↔
            (Admitted.submonad ρ σ).Mem ((pointAlgebra hD).obj (observed X)).A
              (z ≫ ObservedDcpo.pointsFunctor.map (etaObs X)) (e ≫ I)) ∧
        y = K ≫ ((pointAlgebra hD).obj X).a.arrow := by
  have hsup : ((Admitted.submonad ρ σ).map (lambdaOrderIso hD L X).hom).arrow ≫
      ((algebraMonad hD L).obj ((pointAlgebra hD).obj X)).a.arrow =
    ((pointAlgebra hD).obj (observed X)).a.arrow ≫ lambda X hD L :=
    congrArg OmegaFunctor.arrow (comparison_sup hD L X)
  have hmem : ∀ ⦃T : C⦄ (e : T ⟶ Γ) (z : T ⟶ ((pointAlgebra hD).obj X).A.carrier),
      (Admitted.submonad ρ σ).Mem (obj L ((pointAlgebra hD).obj X).A)
          (z ≫ (L ((pointAlgebra hD).obj X).A.carrier).defined)
          (e ≫ I ≫ ((Admitted.submonad ρ σ).map (lambdaOrderIso hD L X).hom).arrow) ↔
        (Admitted.submonad ρ σ).Mem ((pointAlgebra hD).obj (observed X)).A
          (z ≫ ObservedDcpo.pointsFunctor.map (etaObs X)) (e ≫ I) := by
    intro T e z
    have h := (Admitted.submonad ρ σ).mem_map_iso (lambdaOrderIso hD L X) (e ≫ I)
      (z ≫ (L ((pointAlgebra hD).obj X).A.carrier).defined)
    have hz : (z ≫ (L ((pointAlgebra hD).obj X).A.carrier).defined) ≫
        (lambdaOrderIso hD L X).inv.arrow = z ≫ ObservedDcpo.pointsFunctor.map (etaObs X) := by
      rw [Category.assoc]
      exact congrArg (z ≫ ·) (defined_lambdaInv hD L X)
    rw [hz, Category.assoc] at h
    exact h
  rw [← hsup, ← Category.assoc]
  refine (algebraMonad_a_value hD L ((pointAlgebra hD).obj X) _ y).trans ?_
  simp only [hmem]
  exact Iff.rfl

/-! ## Naturality and the monad structure -/

variable {X} in
/-- The comparison is natural. -/
theorem comparisonIso_natural {Y : ObservedDcpo ρ σ} (f : X ⟶ Y) :
    (pointAlgebra hD).map (mapObs f) ≫ (comparisonIso hD L Y).hom =
      (comparisonIso hD L X).hom ≫ (algebraMonad hD L).map ((pointAlgebra hD).map f) :=
  Monad.Algebra.Hom.ext (OmegaFunctor.ext (lambda_natural hD L f))

/-- The comparison carries the unit of domain lifting to the unit of the lifted monad. -/
theorem comparisonIso_eta :
    (pointAlgebra hD).map (etaObs X) ≫ (comparisonIso hD L X).hom =
      (algebraMonad hD L).η.app ((pointAlgebra hD).obj X) :=
  Monad.Algebra.Hom.ext (OmegaFunctor.ext (lambda_eta X hD L))

/-- The comparison carries the multiplication of domain lifting to that of the lifted monad. -/
theorem comparisonIso_mult :
    (pointAlgebra hD).map (multObs X) ≫ (comparisonIso hD L X).hom =
      (comparisonIso hD L (observed X)).hom ≫
        (algebraMonad hD L).map (comparisonIso hD L X).hom ≫
          (algebraMonad hD L).μ.app ((pointAlgebra hD).obj X) :=
  Monad.Algebra.Hom.ext (OmegaFunctor.ext (lambda_mult X hD L))

/-- **Corollary 23.2**, naturally in the observed dcpo: `K(D⊥) ≅ L̃Σ(K D)`. -/
def comparisonNatIso :
    (observedMonad ρ σ).toFunctor ⋙ pointAlgebra hD ≅
      pointAlgebra hD ⋙ (algebraMonad hD L).toFunctor :=
  NatIso.ofComponents (comparisonIso hD L) fun f => comparisonIso_natural hD L f

end Partial

end EffectiveDomainTheory
