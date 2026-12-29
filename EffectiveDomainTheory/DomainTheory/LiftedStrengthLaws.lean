import EffectiveDomainTheory.DomainTheory.LiftedStrength

/-!
# Domain lifting is a commutative strong monad (Proposition 22.3)

* `Partial.observedCartesian`: the finite products of Proposition 14.5, chosen as a cartesian
  monoidal structure on effective dcpos. Its structure maps have the underlying arrows of the
  products of `E` (`Partial.associator_hom_arrow` and the lemmas before it).
* `Partial.observedStrength`: the strength and monad equations. They hold on extents and
  values: keeping a parameter commutes with substituting a true extent and with flattening
  dependent extents.
* `Partial.observedStrength_isCommutative`: the two induced maps `D⊥ × E⊥ → (D × E)⊥` both
  have extent `p ∧ q` and value `(x, y)` under that extent, so they are equal
  (`PartialMapClassifier.leftDouble_value`, `PartialMapClassifier.rightDouble_value`).
* `Partial.lambda_strength`: `λ` keeps these extents and values, now with their
  `Σ`-classification at effective points. So the formula for strength agrees with that of `LΣ`
  after the product comparison for `PtΣ`.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality IndexedLogic InternalLogic

/-! ## Commutative strengths -/

section Commutative

variable {K : Type*} [Category K] [CartesianMonoidalCategory K] {M : Monad K}

/-- The costrength `M X × Y → M(X × Y)`, obtained from the strength by the symmetry. -/
def costrength (st : TensorialStrength M) (X Y : K) : M.obj X ⊗ Y ⟶ M.obj (X ⊗ Y) :=
  lift (snd _ _) (fst _ _) ≫ st.app Y X ≫ M.map (lift (snd _ _) (fst _ _))

/-- The double strength that runs the first computation first. -/
def leftDoubleStrength (st : TensorialStrength M) (X Y : K) :
    M.obj X ⊗ M.obj Y ⟶ M.obj (X ⊗ Y) :=
  costrength st X (M.obj Y) ≫ M.map (st.app X Y) ≫ M.μ.app (X ⊗ Y)

/-- The double strength that runs the second computation first. -/
def rightDoubleStrength (st : TensorialStrength M) (X Y : K) :
    M.obj X ⊗ M.obj Y ⟶ M.obj (X ⊗ Y) :=
  st.app (M.obj X) Y ≫ M.map (costrength st X Y) ≫ M.μ.app (X ⊗ Y)

/-- A strong monad is commutative when its two double strengths agree. -/
def IsCommutativeStrength (st : TensorialStrength M) : Prop :=
  ∀ X Y : K, leftDoubleStrength st X Y = rightDoubleStrength st X Y

end Commutative

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable {Ω Γ T : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}

/-! ## Values of the strengths of a partial map classifier -/

namespace PartialMapClassifier

variable (D : IsDominance ρ σ) (L : ∀ A : C, PartialMapClassifier ρ σ A) {X Y : C}

theorem strength_map_snd (X Y : C) :
    strength L X Y ≫ (liftingFunctor D L).map (snd X Y) = snd X (L Y).obj := by
  apply (L Y).hom_ext
  intro T u y
  rw [← Category.assoc, Partial.map_value]
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ((Partial.strength_value L u w).mp hw).2
  · intro h
    refine ⟨lift (u ≫ fst _ _) y, (Partial.strength_value L u _).mpr ?_, (lift_snd _ _).symm⟩
    rw [lift_fst, lift_snd]
    exact ⟨rfl, h⟩

theorem costrength_value (u : Γ ⟶ (L X).obj ⊗ Y) (w : Γ ⟶ X ⊗ Y) :
    u ≫ costrength (liftingStrength D L) X Y = w ≫ (L (X ⊗ Y)).defined ↔
      u ≫ fst _ _ = (w ≫ fst _ _) ≫ (L X).defined ∧ u ≫ snd _ _ = w ≫ snd _ _ := by
  change u ≫ lift (snd _ _) (fst _ _) ≫ strength L Y X ≫
    (liftingFunctor D L).map (lift (snd _ _) (fst _ _)) = _ ↔ _
  rw [← Category.assoc, ← Category.assoc, Partial.map_value]
  constructor
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨h₁, h₂⟩ := (Partial.strength_value L _ v).mp hv
    simp only [Category.assoc, lift_fst, lift_snd] at h₁ h₂ ⊢
    exact ⟨h₂, h₁⟩
  · rintro ⟨h₁, h₂⟩
    refine ⟨lift (w ≫ snd _ _) (w ≫ fst _ _), (Partial.strength_value L _ _).mpr ?_, ?_⟩
    · simp only [Category.assoc, lift_fst, lift_snd]
      exact ⟨h₂, by rw [h₁, Category.assoc]⟩
    · apply CartesianMonoidalCategory.hom_ext <;> simp

/-- The first double strength has extent `p ∧ q` and value `(x, y)`. -/
theorem leftDouble_value (u : Γ ⟶ (L X).obj ⊗ (L Y).obj) (w : Γ ⟶ X ⊗ Y) :
    u ≫ leftDoubleStrength (liftingStrength D L) X Y = w ≫ (L (X ⊗ Y)).defined ↔
      u ≫ fst _ _ = (w ≫ fst _ _) ≫ (L X).defined ∧
        u ≫ snd _ _ = (w ≫ snd _ _) ≫ (L Y).defined := by
  change u ≫ costrength (liftingStrength D L) X (L Y).obj ≫
    (liftingFunctor D L).map (strength L X Y) ≫ bind D L (𝟙 (L (X ⊗ Y)).obj) = _ ↔ _
  rw [← Category.assoc, ← Category.assoc, Partial.mult_value]
  constructor
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨v, hv, hvw⟩ := (Partial.map_value D _ _ _).mp hb
    obtain ⟨h₁, h₂⟩ := (costrength_value D L u v).mp hv
    obtain ⟨k₁, k₂⟩ := (Partial.strength_value L v w).mp hvw.symm
    exact ⟨by rw [h₁, k₁], by rw [h₂, k₂]⟩
  · rintro ⟨h₁, h₂⟩
    refine ⟨_, (Partial.map_value D _ _ _).mpr ⟨lift (w ≫ fst _ _) (u ≫ snd _ _),
      (costrength_value D L u _).mpr ?_, ((Partial.strength_value L _ w).mpr ?_).symm⟩, rfl⟩
    · simp only [lift_fst, lift_snd]
      exact ⟨h₁, trivial⟩
    · simp only [lift_fst, lift_snd]
      exact ⟨trivial, h₂⟩

/-- The second double strength has the same extent and value. -/
theorem rightDouble_value (u : Γ ⟶ (L X).obj ⊗ (L Y).obj) (w : Γ ⟶ X ⊗ Y) :
    u ≫ rightDoubleStrength (liftingStrength D L) X Y = w ≫ (L (X ⊗ Y)).defined ↔
      u ≫ fst _ _ = (w ≫ fst _ _) ≫ (L X).defined ∧
        u ≫ snd _ _ = (w ≫ snd _ _) ≫ (L Y).defined := by
  change u ≫ strength L (L X).obj Y ≫
    (liftingFunctor D L).map (costrength (liftingStrength D L) X Y) ≫
      bind D L (𝟙 (L (X ⊗ Y)).obj) = _ ↔ _
  rw [← Category.assoc, ← Category.assoc, Partial.mult_value]
  constructor
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨v, hv, hvw⟩ := (Partial.map_value D _ _ _).mp hb
    obtain ⟨h₁, h₂⟩ := (Partial.strength_value L u v).mp hv
    obtain ⟨k₁, k₂⟩ := (costrength_value D L v w).mp hvw.symm
    exact ⟨by rw [h₁, k₁], by rw [h₂, k₂]⟩
  · rintro ⟨h₁, h₂⟩
    refine ⟨_, (Partial.map_value D _ _ _).mpr ⟨lift (u ≫ fst _ _) (w ≫ snd _ _),
      (Partial.strength_value L u _).mpr ?_, ((costrength_value D L _ w).mpr ?_).symm⟩, rfl⟩
    · simp only [lift_fst, lift_snd]
      exact ⟨trivial, h₂⟩
    · simp only [lift_fst, lift_snd]
      exact ⟨h₁, trivial⟩

/-- The strength of a dominance-classified lift is commutative. -/
theorem liftingStrength_isCommutative : IsCommutativeStrength (liftingStrength D L) := by
  intro X Y
  apply (L (X ⊗ Y)).hom_ext
  intro T u w
  rw [leftDouble_value, rightDouble_value]

end PartialMapClassifier

/-! ## Effective dcpos as a cartesian monoidal category -/

namespace Partial

open PartialMapClassifier
open ObservedDcpo (pts)

variable [MonoidalClosed C]

/-- The finite products of effective dcpos (Proposition 14.5), chosen. -/
instance observedCartesian : CartesianMonoidalCategory (ObservedDcpo ρ σ) :=
  .ofChosenFiniteProducts ⟨asEmptyCone ObservedDcpo.terminal, ObservedDcpo.terminalIsTerminal⟩
    (fun X Y => ⟨BinaryFan.mk (ObservedDcpo.prodFst X Y) (ObservedDcpo.prodSnd X Y),
      ObservedDcpo.prodIsLimit X Y⟩)

variable {X Y Z A : ObservedDcpo ρ σ}

@[simp] theorem comp_arrow (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).map.f.arrow = f.map.f.arrow ≫ g.map.f.arrow := rfl

@[simp] theorem id_arrow (X : ObservedDcpo ρ σ) : (𝟙 X : X ⟶ X).map.f.arrow = 𝟙 _ := rfl

variable (X Y) in
@[simp] theorem fst_arrow : (fst X Y).map.f.arrow = fst X.dcpo.A.carrier Y.dcpo.A.carrier := rfl

variable (X Y) in
@[simp] theorem snd_arrow : (snd X Y).map.f.arrow = snd X.dcpo.A.carrier Y.dcpo.A.carrier := rfl

/-- An effective map into a product is determined on carriers by its projections. -/
theorem arrow_ext {k : A ⟶ X ⊗ Y}
    {m : A.dcpo.A.carrier ⟶ X.dcpo.A.carrier ⊗ Y.dcpo.A.carrier}
    (h₁ : (k ≫ fst X Y).map.f.arrow = m ≫ fst _ _) (h₂ : (k ≫ snd X Y).map.f.arrow = m ≫ snd _ _) :
    k.map.f.arrow = m :=
  CartesianMonoidalCategory.hom_ext (X := X.dcpo.A.carrier) (Y := Y.dcpo.A.carrier)
    k.map.f.arrow m h₁ h₂

@[simp] theorem lift_arrow (f : A ⟶ X) (g : A ⟶ Y) :
    (lift f g).map.f.arrow = lift f.map.f.arrow g.map.f.arrow :=
  arrow_ext (by rw [lift_fst, lift_fst]) (by rw [lift_snd, lift_snd])

variable (X) in
@[simp] theorem whiskerLeft_arrow (g : Y ⟶ Z) :
    (X ◁ g).map.f.arrow = X.dcpo.A.carrier ◁ g.map.f.arrow :=
  arrow_ext (by rw [whiskerLeft_fst, whiskerLeft_fst]; rfl)
    (by rw [whiskerLeft_snd, whiskerLeft_snd]; rfl)

@[simp] theorem tensorHom_arrow {X' Y' : ObservedDcpo ρ σ} (f : X ⟶ X') (g : Y ⟶ Y') :
    (f ⊗ₘ g).map.f.arrow = f.map.f.arrow ⊗ₘ g.map.f.arrow :=
  arrow_ext (by rw [tensorHom_fst, tensorHom_fst]; rfl) (by rw [tensorHom_snd, tensorHom_snd]; rfl)

variable (X Y Z) in
@[simp] theorem associator_hom_arrow :
    (α_ X Y Z).hom.map.f.arrow = (α_ X.dcpo.A.carrier Y.dcpo.A.carrier Z.dcpo.A.carrier).hom :=
  arrow_ext (by
      rw [associator_hom_fst]
      exact (associator_hom_fst X.dcpo.A.carrier Y.dcpo.A.carrier Z.dcpo.A.carrier).symm)
    (arrow_ext (k := (α_ X Y Z).hom ≫ snd _ _)
      (by
        rw [Category.assoc (α_ X Y Z).hom, associator_hom_snd_fst]
        exact ((Category.assoc _ _ _).trans (associator_hom_snd_fst X.dcpo.A.carrier
          Y.dcpo.A.carrier Z.dcpo.A.carrier)).symm)
      (by
        rw [Category.assoc (α_ X Y Z).hom, associator_hom_snd_snd]
        exact ((Category.assoc _ _ _).trans (associator_hom_snd_snd X.dcpo.A.carrier
          Y.dcpo.A.carrier Z.dcpo.A.carrier)).symm))

variable (X) in
@[simp] theorem leftUnitor_hom_arrow :
    (λ_ X).hom.map.f.arrow = snd (𝟙_ (ObservedDcpo ρ σ)).dcpo.A.carrier X.dcpo.A.carrier := by
  rw [leftUnitor_hom]
  rfl

variable (X) in
@[simp] theorem observedMonad_η_app_arrow :
    ((observedMonad ρ σ).η.app X).map.f.arrow = (omegaLift ρ X.dcpo.A.carrier).defined := rfl

variable (X) in
@[simp] theorem observedMonad_μ_app_arrow :
    ((observedMonad ρ σ).μ.app X).map.f.arrow =
      bind isDominance_top (omegaLift ρ) (𝟙 (omegaLift ρ X.dcpo.A.carrier).obj) := rfl

@[simp] theorem observedMonad_map_f_arrow (f : X ⟶ Y) :
    ((observedMonad ρ σ).map f).map.f.arrow =
      (liftingFunctor isDominance_top (omegaLift ρ)).map f.map.f.arrow := rfl

variable (X Y) in
@[simp] theorem strengthObs_arrow' :
    (strengthObs X Y : X ⊗ observed Y ⟶ observed (X ⊗ Y)).map.f.arrow =
      strength (omegaLift ρ) X.dcpo.A.carrier Y.dcpo.A.carrier := rfl

/-! ## The strength and monad equations -/

/-- Proposition 22.3: domain lifting is a strong monad on `EDcpoΣ(E)`. The equations hold on
extents and values, where they are those of the Ω-extent lift. -/
def observedStrength : TensorialStrength (observedMonad ρ σ) where
  app X Y := strengthObs X Y
  natural f g := ObservedDcpo.hom_ext (OmegaFunctor.ext (by
    simp only [comp_arrow, tensorHom_arrow, strengthObs_arrow', observedMonad_map_f_arrow]
    exact (liftingStrength isDominance_top (omegaLift ρ)).natural f.map.f.arrow g.map.f.arrow))
  unitor Y := ObservedDcpo.hom_ext (OmegaFunctor.ext (by
    simp only [comp_arrow, strengthObs_arrow', observedMonad_map_f_arrow, leftUnitor_hom_arrow]
    exact strength_map_snd isDominance_top (omegaLift ρ) _ _))
  associator X Y Z := ObservedDcpo.hom_ext (OmegaFunctor.ext (by
    simp only [comp_arrow, strengthObs_arrow', observedMonad_map_f_arrow, associator_hom_arrow,
      whiskerLeft_arrow]
    exact (liftingStrength isDominance_top (omegaLift ρ)).associator _ _ _))
  unit X Y := ObservedDcpo.hom_ext (OmegaFunctor.ext (by
    simp only [comp_arrow, strengthObs_arrow', whiskerLeft_arrow, observedMonad_η_app_arrow]
    exact (liftingStrength isDominance_top (omegaLift ρ)).unit _ _))
  multiplication X Y := ObservedDcpo.hom_ext (OmegaFunctor.ext (by
    simp only [comp_arrow, strengthObs_arrow', whiskerLeft_arrow, observedMonad_μ_app_arrow,
      observedMonad_map_f_arrow]
    exact (liftingStrength isDominance_top (omegaLift ρ)).multiplication _ _))

theorem observedStrength_app_arrow (X Y : ObservedDcpo ρ σ) :
    (observedStrength.app X Y).map.f.arrow =
      strength (omegaLift ρ) X.dcpo.A.carrier Y.dcpo.A.carrier := rfl

/-- Proposition 22.3: domain lifting is commutative. -/
theorem observedStrength_isCommutative :
    IsCommutativeStrength (observedStrength (ρ := ρ) (σ := σ)) := by
  intro X Y
  apply ObservedDcpo.hom_ext
  apply OmegaFunctor.ext
  have h := liftingStrength_isCommutative isDominance_top (omegaLift ρ) X.dcpo.A.carrier
    Y.dcpo.A.carrier
  unfold leftDoubleStrength rightDoubleStrength costrength at h ⊢
  simp only [comp_arrow, lift_arrow, fst_arrow, snd_arrow, observedStrength_app_arrow,
    observedMonad_map_f_arrow, observedMonad_μ_app_arrow]
  exact h

/-! ## `λ` preserves strength -/

/-- The calculation behind `lambda_strength`, over arbitrary subobjects `PA ↪ A`, `PB ↪ B`,
`PAB ↪ A × B` and `PALB ↪ A × B⊥` whose projections are compatible and where `PAB` contains the
pairs. A point of `PALB` has a strength with extent classified by a point of `PAB` exactly when its
first coordinate is in `PA` and its second is a total point of `PB`. -/
theorem strength_points_iff {A B T : C} {PA : Subobject A} {PB : Subobject B}
    {PLB : Subobject (omegaLift ρ B).obj} {PAB : Subobject (A ⊗ B)}
    {PALB : Subobject (A ⊗ (omegaLift ρ B).obj)}
    (p₁ : (PAB : C) ⟶ PA) (p₂ : (PAB : C) ⟶ PB)
    (hp₁ : p₁ ≫ PA.arrow = PAB.arrow ≫ fst _ _) (hp₂ : p₂ ≫ PB.arrow = PAB.arrow ≫ snd _ _)
    (hpair : ∀ {W : C} (u : W ⟶ PA) (v : W ⟶ PB),
      PAB.Factors (lift (u ≫ PA.arrow) (v ≫ PB.arrow)))
    (q₁ : (PALB : C) ⟶ PA) (q₂ : (PALB : C) ⟶ PLB)
    (hq₁ : q₁ ≫ PA.arrow = PALB.arrow ≫ fst _ _) (hq₂ : q₂ ≫ PLB.arrow = PALB.arrow ≫ snd _ _)
    (x : T ⟶ PALB) (w : T ⟶ (PA : C) ⊗ (PB : C)) :
    (∃ v : T ⟶ PAB, (x ≫ PALB.arrow) ≫ strength (omegaLift ρ) A B =
        (v ≫ PAB.arrow) ≫ (omegaLift ρ (A ⊗ B)).defined ∧ w = v ≫ lift p₁ p₂) ↔
      x ≫ q₁ = w ≫ fst _ _ ∧
        (x ≫ q₂) ≫ PLB.arrow = ((w ≫ snd _ _) ≫ PB.arrow) ≫ (omegaLift ρ B).defined := by
  constructor
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨h₁, h₂⟩ := (Partial.strength_value (omegaLift ρ) _ _).mp hv
    refine ⟨(cancel_mono PA.arrow).mp ?_, ?_⟩
    · simp only [Category.assoc, lift_fst_assoc, hp₁, hq₁]
      simpa only [Category.assoc] using h₁
    · simp only [Category.assoc, lift_snd_assoc, reassoc_of% hp₂, hq₂]
      simpa only [Category.assoc] using h₂
  · rintro ⟨h₁, h₂⟩
    have h₁' : x ≫ PALB.arrow ≫ fst _ _ = w ≫ fst _ _ ≫ PA.arrow := by
      rw [← hq₁, ← Category.assoc, h₁, Category.assoc]
    have h₂' : x ≫ PALB.arrow ≫ snd _ _ = w ≫ snd _ _ ≫ PB.arrow ≫ (omegaLift ρ B).defined := by
      rw [← hq₂, ← Category.assoc, h₂]
      simp only [Category.assoc]
    refine ⟨PAB.factorThru _ (hpair (w ≫ fst _ _) (w ≫ snd _ _)), ?_, ?_⟩
    · refine (Partial.strength_value (omegaLift ρ) _ _).mpr ⟨?_, ?_⟩
      · simpa only [Category.assoc, Subobject.factorThru_arrow_assoc, lift_fst] using h₁'
      · simpa only [Category.assoc, Subobject.factorThru_arrow_assoc, lift_snd_assoc] using h₂'
    · apply CartesianMonoidalCategory.hom_ext
      · apply (cancel_mono PA.arrow).mp
        simp only [Category.assoc, hp₁, Subobject.factorThru_arrow_assoc, lift_fst]
      · apply (cancel_mono PB.arrow).mp
        simp only [Category.assoc, hp₂, Subobject.factorThru_arrow_assoc, lift_snd]

/-- Proposition 22.3: under the product comparison `PtΣ(D × E) ≅ PtΣ(D) × PtΣ(E)`, `λ` carries
the strength of domain lifting to the strength of `LΣ`. -/
theorem lambda_strength (hD : IsDominance ρ σ) (L : ∀ A : C, PartialMapClassifier ρ σ A)
    (X Y : ObservedDcpo ρ σ) :
    ObservedDcpo.pointsFunctor.map (strengthObs X Y) ≫ lambda (ObservedDcpo.prod X Y) hD L ≫
        (liftingFunctor hD L).map (lift (ObservedDcpo.pointsFunctor.map (ObservedDcpo.prodFst X Y))
          (ObservedDcpo.pointsFunctor.map (ObservedDcpo.prodSnd X Y))) =
      lift (ObservedDcpo.pointsFunctor.map (ObservedDcpo.prodFst X (observed Y)))
          (ObservedDcpo.pointsFunctor.map (ObservedDcpo.prodSnd X (observed Y)) ≫
            lambda Y hD L) ≫
        strength L (pts X : C) (pts Y : C) := by
  apply (L _).hom_ext
  intro T x w
  have hl : x ≫ ObservedDcpo.pointsFunctor.map (strengthObs X Y) ≫
        lambda (ObservedDcpo.prod X Y) hD L ≫ (liftingFunctor hD L).map
          (lift (ObservedDcpo.pointsFunctor.map (ObservedDcpo.prodFst X Y))
            (ObservedDcpo.pointsFunctor.map (ObservedDcpo.prodSnd X Y))) =
        w ≫ (L ((pts X : C) ⊗ (pts Y : C))).defined ↔
      ∃ v : T ⟶ (pts (ObservedDcpo.prod X Y) : C),
        (x ≫ (pts (ObservedDcpo.prod X (observed Y))).arrow) ≫
            strength (omegaLift ρ) X.dcpo.A.carrier Y.dcpo.A.carrier =
          (v ≫ (pts (ObservedDcpo.prod X Y)).arrow) ≫
            (omegaLift ρ (X.dcpo.A.carrier ⊗ Y.dcpo.A.carrier)).defined ∧
        w = v ≫ lift (ObservedDcpo.pointsFunctor.map (ObservedDcpo.prodFst X Y))
          (ObservedDcpo.pointsFunctor.map (ObservedDcpo.prodSnd X Y)) := by
    rw [← Category.assoc, ← Category.assoc]
    refine (map_value hD (L := L) _ _ _).trans (exists_congr fun v => and_congr ?_ Iff.rfl)
    rw [lambda_value, Category.assoc x, ObservedDcpo.pointsFunctor_map_arrow, ← Category.assoc x]
    exact Iff.rfl
  have hr : x ≫ lift (ObservedDcpo.pointsFunctor.map (ObservedDcpo.prodFst X (observed Y)))
        (ObservedDcpo.pointsFunctor.map (ObservedDcpo.prodSnd X (observed Y)) ≫
          lambda Y hD L) ≫ strength L (pts X : C) (pts Y : C) =
        w ≫ (L ((pts X : C) ⊗ (pts Y : C))).defined ↔
      x ≫ ObservedDcpo.pointsFunctor.map (ObservedDcpo.prodFst X (observed Y)) = w ≫ fst _ _ ∧
        (x ≫ ObservedDcpo.pointsFunctor.map (ObservedDcpo.prodSnd X (observed Y))) ≫
            (pts (observed Y)).arrow =
          ((w ≫ snd _ _) ≫ (pts Y).arrow) ≫ (omegaLift ρ Y.dcpo.A.carrier).defined := by
    refine (Category.assoc _ _ _).symm.congr_left.trans
      ((Partial.strength_value L _ _).trans (and_congr ?_ ?_))
    · simp only [Category.assoc, lift_fst]
      exact Iff.rfl
    · refine Iff.trans ?_ (lambda_value hD L _ _)
      simp only [Category.assoc, lift_snd]
      exact Iff.rfl
  refine hl.trans (Iff.trans ?_ hr.symm)
  exact strength_points_iff
    (ObservedDcpo.pointsFunctor.map (ObservedDcpo.prodFst X Y))
    (ObservedDcpo.pointsFunctor.map (ObservedDcpo.prodSnd X Y))
    (ObservedDcpo.pointsFunctor_map_arrow _) (ObservedDcpo.pointsFunctor_map_arrow _)
    (fun u v => ObservedDcpo.pairPoint_factors hD u v)
    (ObservedDcpo.pointsFunctor.map (ObservedDcpo.prodFst X (observed Y)))
    (ObservedDcpo.pointsFunctor.map (ObservedDcpo.prodSnd X (observed Y)))
    (ObservedDcpo.pointsFunctor_map_arrow _) (ObservedDcpo.pointsFunctor_map_arrow _) x w

end Partial

end EffectiveDomainTheory
