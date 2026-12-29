import EffectiveDomainTheory.PartialFunctions.TypedComposition
import EffectiveDomainTheory.DomainTheory.LiftedPoints

/-!
# Effective points of the function object (§30, (30.2))

Let `LΣ` be a `Σ`-partial map classifier. Every numeral is an effective point of `N`
(`FunctionObject.numerals_points`), so `PtΣ(N) = N`.

* **The semantic partial evaluator** `U_sem : PtΣ(F) × N ⇀ N` (`FunctionObject.usem`) is
  obtained from Theorem 22.2. Evaluation sends effective points to effective points of `N⊥`
  (`FunctionObject.evPoint`), and `λ_N : PtΣ(N⊥) ≅ LΣ PtΣ(N)` reads the result as a `Σ`-partial
  numeral. `U_sem(I, n) = η m ⇔ (n, m) ∈ R_I` (`FunctionObject.usem_value`). **Its domain
  predicate is jointly `Σ`-classified** (`FunctionObject.usem_extent_admissible`): `U_sem` is
  defined at `(I, n)` exactly when `R_I` has a value at `n` (`FunctionObject.factors_usem_extent`).
* **Conversely, a family `φ` of `Σ`-partial numerical values has a `Σ`-classified graph**: conjoin
  its extent with equality to the specified numeral, using dominance
  (`FunctionObject.admissible_graph_defined`, `FunctionObject.admissible_partialFamily`).
  Membership of a finite graph in the ideal of finite subgraphs of `φ` (`FunctionObject.ofPartial`)
  is a finite conjunction of such predicates (`FunctionObject.mem_ofPartial`). The ideal is
  therefore `Σ`-classified, hence an effective point by Theorem 19.10
  (`FunctionObject.ofPartial_points`).
* **(30.2)** `PtΣ(F) ≅ (LΣ N)^N` (`FunctionObject.pointsIso`): `I ↦ (n ↦ U_sem(I, n))`
  (`FunctionObject.pointsHom_value`), with inverse sending `φ` to the finite subgraphs of its graph
  (`FunctionObject.mem_graph_pointsInv`). The construction is internal, hence uniform in
  parameters.
* **At effective points, composition is composition of `Σ`-partial functions**
  (`FunctionObject.compPt`, `FunctionObject.usem_compPt_value`).
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality IndexedLogic InternalLogic PartialMapClassifier

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}
variable {Γ S T Z : C}

namespace FunctionObject

open FinitePower FiniteGraph
open ObservedDcpo (pts)

variable (𝒩 : NumeralObject C) (hD : IsDominance ρ σ)

/-! ## Effective points of `N` -/

/-- **Every numeral is an effective point**: `PtΣ(N) = N` for the observations `Σ^N`. -/
theorem numerals_points (x : Γ ⟶ 𝒩.N) : (pts (numeralsObs σ 𝒩 hD)).Factors x :=
  (Points.factors_points_iff _).mpr fun T e U hU => by
    obtain ⟨u, rfl⟩ := (SemidecidableUpper.factors_uppers U).mp hU
    exact SemidecidableUpper.admissible_value_toUpper u _

variable (σ) in
/-- A numeral as an effective point of `N`. -/
def numeralPoint : 𝒩.N ⟶ (pts (numeralsObs σ 𝒩 hD) : C) :=
  (pts (numeralsObs σ 𝒩 hD)).factorThru (𝟙 _) (numerals_points 𝒩 hD _)

@[reassoc (attr := simp)] theorem numeralPoint_arrow :
    numeralPoint σ 𝒩 hD ≫ (pts (numeralsObs σ 𝒩 hD)).arrow = 𝟙 _ :=
  Subobject.factorThru_arrow _ _ _

/-! ## The semantic partial evaluator -/

/-- Effective maps send effective points to effective points. -/
theorem factors_pts_comp {X Y : ObservedDcpo ρ σ} (f : X ⟶ Y) {x : Γ ⟶ X.dcpo.A.carrier}
    (hx : (pts X).Factors x) : (pts Y).Factors (x ≫ f.map.f.arrow) := by
  rw [← Subobject.factorThru_arrow _ _ hx, Category.assoc,
    ← ObservedDcpo.pointsFunctor_map_arrow f, ← Category.assoc]
  exact Subobject.factors_comp_arrow _

variable (hbot : σ.Factors (Truth.bot ρ)) (hN : Overt ρ σ 𝒩.N)

variable (σ) in
/-- Evaluation on effective points, `PtΣ(F) × N → PtΣ(N⊥)`. -/
def evPoint : (pts (observed σ 𝒩 hD) : C) ⊗ 𝒩.N ⟶ (pts (liftedObs σ 𝒩 hD) : C) :=
  (pts (liftedObs σ 𝒩 hD)).factorThru
    (lift (fst _ _ ≫ (pts (observed σ 𝒩 hD)).arrow) (snd _ _) ≫ (ev σ 𝒩 hD hbot hN).map.f.arrow)
    (factors_pts_comp (ev σ 𝒩 hD hbot hN) (by
      have k := ObservedDcpo.pairPoint_factors hD
        (fst (pts (observed σ 𝒩 hD) : C) 𝒩.N) (snd _ _ ≫ numeralPoint σ 𝒩 hD)
      simpa only [ObservedDcpo.pairPoint, Category.assoc, numeralPoint_arrow,
        Category.comp_id] using k))

@[reassoc (attr := simp)] theorem evPoint_arrow :
    evPoint σ 𝒩 hD hbot hN ≫ (pts (liftedObs σ 𝒩 hD)).arrow =
      lift (fst _ _ ≫ (pts (observed σ 𝒩 hD)).arrow) (snd _ _) ≫
        (ev σ 𝒩 hD hbot hN).map.f.arrow :=
  Subobject.factorThru_arrow _ _ _

variable (L : ∀ A : C, PartialMapClassifier ρ σ A)

variable (σ) in
/-- **The semantic partial evaluator** `U_sem : PtΣ(F) × N ⇀ N` (§30), obtained from
Theorem 22.2: evaluate in `PtΣ(N⊥)`, read the result in `LΣ PtΣ(N)` by `λ_N`, and identify
`PtΣ(N) = N`. -/
def usem : (pts (observed σ 𝒩 hD) : C) ⊗ 𝒩.N ⟶ (L 𝒩.N).obj :=
  evPoint σ 𝒩 hD hbot hN ≫ Partial.lambda (numeralsObs σ 𝒩 hD) hD L ≫
    (liftingFunctor hD L).map (pts (numeralsObs σ 𝒩 hD)).arrow

/-- `U_sem(I, n) = η m ⇔ (n, m) ∈ R_I`. -/
theorem usem_value (I : T ⟶ (pts (observed σ 𝒩 hD) : C)) (n m : T ⟶ 𝒩.N) :
    lift I n ≫ usem σ 𝒩 hD hbot hN L = m ≫ (L 𝒩.N).defined ↔
      Mem ρ (lift n m) ((I ≫ (pts (observed σ 𝒩 hD)).arrow) ≫ graph ρ 𝒩) := by
  have hl : ∀ y : T ⟶ (pts (numeralsObs σ 𝒩 hD) : C),
      (lift I n ≫ evPoint σ 𝒩 hD hbot hN) ≫ Partial.lambda (numeralsObs σ 𝒩 hD) hD L =
          y ≫ (L _).defined ↔
        Mem ρ (lift n (y ≫ (pts (numeralsObs σ 𝒩 hD)).arrow))
          ((I ≫ (pts (observed σ 𝒩 hD)).arrow) ≫ graph ρ 𝒩) := by
    intro y
    refine (Partial.lambda_value (X := numeralsObs σ 𝒩 hD) hD L _ y).trans ?_
    have e : (lift I n ≫ evPoint σ 𝒩 hD hbot hN) ≫ (pts (liftedObs σ 𝒩 hD)).arrow =
        lift (I ≫ (pts (observed σ 𝒩 hD)).arrow) n ≫ (evalDcpo ρ 𝒩).f.arrow := by
      rw [Category.assoc, evPoint_arrow, comp_lift_assoc, lift_fst_assoc, lift_snd]
      rfl
    exact (Eq.congr_left e).trans (evalDcpo_eq_iff 𝒩 _ n _)
  rw [usem, ← Category.assoc, ← Category.assoc, Partial.map_value]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (hl y).mp hy
  · intro h
    refine ⟨m ≫ numeralPoint σ 𝒩 hD, (hl _).mpr ?_, by
      rw [Category.assoc, numeralPoint_arrow, Category.comp_id]⟩
    rwa [Category.assoc, numeralPoint_arrow, Category.comp_id]

/-- **The domain predicate of `U_sem` is jointly `Σ`-classified**: it is the extent of a map into
the `Σ`-partial map classifier. -/
theorem usem_extent_admissible :
    Admissible ρ σ (Partial.extent (L := L) (usem σ 𝒩 hD hbot hN L)) :=
  Partial.extent_admissible _

/-- `U_sem` is defined at `(I, n)` exactly when `R_I` has a value at `n`. -/
theorem factors_usem_extent (I : T ⟶ (pts (observed σ 𝒩 hD) : C)) (n : T ⟶ 𝒩.N) :
    (Partial.extent (L := L) (usem σ 𝒩 hD hbot hN L)).Factors (lift I n) ↔
      ∃ m : T ⟶ 𝒩.N, Mem ρ (lift n m) ((I ≫ (pts (observed σ 𝒩 hD)).arrow) ≫ graph ρ 𝒩) := by
  rw [Partial.factors_extent]
  exact exists_congr fun m => usem_value 𝒩 hD hbot hN L I n m

/-! ## `Σ`-partial families of numerals as effective points -/

include hD in
/-- The graph `{(y, a) | a = η y}` of the unit of `LΣ` on `N` is `Σ`-classified: it is the
diagonal of `N`, decidable, followed by the domain inclusion of `LΣ`. -/
theorem admissible_graph_defined (hbot : σ.Factors (Truth.bot ρ)) :
    Admissible ρ σ (Partial.graph L 𝒩.N) := by
  have : Mono (lift (𝟙 𝒩.N) (𝟙 𝒩.N)) := mono_of_mono_fac (lift_fst (𝟙 𝒩.N) (𝟙 𝒩.N))
  have : Mono (𝒩.N ◁ (L 𝒩.N).defined) :=
    (InternalLogic.projection_pullback 𝒩.N (L 𝒩.N).defined).mono_fst_of_mono inferInstance
  have e : Partial.graph L 𝒩.N =
      Subobject.mk (lift (𝟙 𝒩.N) (𝟙 𝒩.N) ≫ (𝒩.N ◁ (L 𝒩.N).defined)) :=
    Subobject.mk_eq_mk_of_comm _ _ (Iso.refl _) (by
      rw [Iso.refl_hom, Category.id_comp, lift_whiskerLeft, Category.id_comp])
  have h₂ : Admissible ρ σ (Subobject.mk (𝒩.N ◁ (L 𝒩.N).defined)) := by
    rw [← Subobject.pullback_obj_mk (InternalLogic.projection_pullback 𝒩.N (L 𝒩.N).defined).flip]
    exact admissible_pullback ρ σ _ (L 𝒩.N).admissible
  have h₁ : Admissible ρ σ (Subobject.mk (lift (𝟙 𝒩.N) (𝟙 𝒩.N))) := 𝒩.admissible_eq hD hbot
  rw [e]
  exact hD.comp _ _ h₁ h₂

variable {L}

/-- `{((n, m), z) | φ(n, z) = η m}` for a `Σ`-partial family `φ : N × Z ⇀ N`. -/
def partialFamily (φ : 𝒩.N ⊗ Z ⟶ (L 𝒩.N).obj) : Subobject ((𝒩.N ⊗ 𝒩.N) ⊗ Z) :=
  pull (lift (fst _ _ ≫ snd _ _) (lift (fst _ _ ≫ fst _ _) (snd _ _) ≫ φ)) (Partial.graph L 𝒩.N)

omit [MonoidalClosed C] in
theorem holds_partialFamily (φ : 𝒩.N ⊗ Z ⟶ (L 𝒩.N).obj) (p : T ⟶ 𝒩.N ⊗ 𝒩.N) (z : T ⟶ Z) :
    (partialFamily 𝒩 φ).Factors (lift p z) ↔
      lift (p ≫ fst _ _) z ≫ φ = (p ≫ snd _ _) ≫ (L 𝒩.N).defined := by
  rw [partialFamily, holds_pull, comp_lift, Partial.factors_graph, lift_fst_assoc, comp_lift_assoc,
    lift_fst_assoc, lift_snd]

include hD in
/-- **A `Σ`-partial family has a `Σ`-classified graph**: conjoin its extent with equality to the
specified numeral, using dominance. -/
theorem admissible_partialFamily (hbot : σ.Factors (Truth.bot ρ))
    (φ : 𝒩.N ⊗ Z ⟶ (L 𝒩.N).obj) : Admissible ρ σ (partialFamily 𝒩 φ) :=
  admissible_pullback ρ σ _ (admissible_graph_defined 𝒩 hD L hbot)

/-- The graph of a `Σ`-partial family, as a partial graph. -/
def partialGraph (φ : 𝒩.N ⊗ Z ⟶ (L 𝒩.N).obj) : Z ⟶ (functionalLocus ρ 𝒩 : C) :=
  (functionalLocus ρ 𝒩).factorThru (classify ρ (partialFamily 𝒩 φ))
    ((factors_functionalLocus 𝒩 _).mpr fun S e p q hp hq hpq => by
      rw [mem_classify] at hp hq
      change (partialFamily 𝒩 φ).Factors _ at hp hq
      rw [holds_partialFamily] at hp hq
      rw [hpq, hp] at hq
      exact (cancel_mono (L 𝒩.N).defined).mp hq.symm)

theorem mem_partialGraph (φ : 𝒩.N ⊗ Z ⟶ (L 𝒩.N).obj) (p : T ⟶ 𝒩.N ⊗ 𝒩.N) (z : T ⟶ Z) :
    Mem ρ p (z ≫ partialGraph 𝒩 φ ≫ (functionalLocus ρ 𝒩).arrow) ↔
      lift (p ≫ fst _ _) z ≫ φ = (p ≫ snd _ _) ≫ (L 𝒩.N).defined := by
  rw [partialGraph, Subobject.factorThru_arrow, mem_classify]
  exact holds_partialFamily 𝒩 φ p z

/-- The ideal of finite subgraphs of the graph of a `Σ`-partial family. -/
def ofPartial (φ : 𝒩.N ⊗ Z ⟶ (L 𝒩.N).obj) : Z ⟶ carrier ρ 𝒩 :=
  partialGraph 𝒩 φ ≫ subgraphs ρ 𝒩

theorem mem_graph_ofPartial (φ : 𝒩.N ⊗ Z ⟶ (L 𝒩.N).obj) (z : T ⟶ Z) (n m : T ⟶ 𝒩.N) :
    Mem ρ (lift n m) ((z ≫ ofPartial 𝒩 φ) ≫ graph ρ 𝒩) ↔
      lift n z ≫ φ = m ≫ (L 𝒩.N).defined := by
  rw [ofPartial, Category.assoc, Category.assoc, subgraphs_graph, mem_partialGraph, lift_fst,
    lift_snd]

theorem mem_ofPartial (φ : 𝒩.N ⊗ Z ⟶ (L 𝒩.N).obj) (g : T ⟶ (FiniteGraph.obj ρ 𝒩).carrier)
    (z : T ⟶ Z) :
    (pres ρ 𝒩).Mem g (z ≫ ofPartial 𝒩 φ) ↔
      (FinitePower.forallMem ρ (partialFamily 𝒩 φ)).Factors
        (lift (g ≫ FiniteGraph.code ρ 𝒩) z) := by
  rw [ofPartial, ← Category.assoc, mem_subgraphs, FinitePower.holds_forallMem]
  refine forall_congr' fun S => forall_congr' fun e => forall_congr' fun p => imp_congr Iff.rfl ?_
  simp only [Category.assoc]
  rw [← Category.assoc e z, mem_partialGraph, holds_partialFamily]

/-- **Membership of a finite graph is a finite conjunction of `Σ`-predicates**, so the ideal of
finite subgraphs of a `Σ`-partial family is `Σ`-classified: an effective point of `F`. -/
theorem ofPartial_points (hbot : σ.Factors (Truth.bot ρ)) (hN : Overt ρ σ 𝒩.N)
    (φ : 𝒩.N ⊗ Z ⟶ (L 𝒩.N).obj) : (pts (observed σ 𝒩 hD)).Factors (ofPartial 𝒩 φ) := by
  have e : pts (observed σ 𝒩 hD) = (pres ρ 𝒩).sigmaRounded σ :=
    AbstractBasis.points_eq hD (isEffective 𝒩 hD hbot hN)
  rw [e, AbstractBasis.factors_sigmaRounded_iff]
  have hK : ∀ ⦃T : C⦄ (x : T ⟶ 𝒩.N ⊗ 𝒩.N) (γ : T ⟶ Z),
      σ.Factors (lift x γ ≫ Truth.name ρ (partialFamily 𝒩 φ)) := by
    intro T x γ
    refine holds_precomp ?_ _
    rw [Truth.sigma_iff_admissible, Truth.homEquiv_name]
    exact admissible_partialFamily 𝒩 hD hbot φ
  have hall := FinitePower.forallMem_sigma 𝒩 hD hK (code_finite 𝒩 (fst _ _)) (snd _ Z)
  have hm : (pres ρ 𝒩).memberFamily (ofPartial 𝒩 φ) =
      ρ.homEquiv (lift (fst _ _ ≫ FiniteGraph.code ρ 𝒩) (snd _ _) ≫
        Truth.name ρ (FinitePower.forallMem ρ (partialFamily 𝒩 φ))) := by
    rw [← Truth.name_pull, Truth.homEquiv_name]
    apply eq_of_holds
    intro T k
    rw [← lift_comp_fst_snd k]
    refine (AbstractBasis.holds_memberFamily (R := pres ρ 𝒩) (ofPartial 𝒩 φ) _ _).trans
      ?_
    rw [mem_ofPartial, holds_pull, comp_lift, lift_fst_assoc, lift_snd]
  rw [hm, ← Truth.sigma_iff_admissible]
  exact hall

variable (σ) in
/-- A `Σ`-partial family of numerals as an effective point of `F`. -/
def ofPartialPt (hbot : σ.Factors (Truth.bot ρ)) (hN : Overt ρ σ 𝒩.N)
    (φ : 𝒩.N ⊗ Z ⟶ (L 𝒩.N).obj) : Z ⟶ (pts (observed σ 𝒩 hD) : C) :=
  (pts (observed σ 𝒩 hD)).factorThru (ofPartial 𝒩 φ) (ofPartial_points 𝒩 hD hbot hN φ)

theorem ofPartialPt_arrow (hbot : σ.Factors (Truth.bot ρ))
    (hN : Overt ρ σ 𝒩.N) (φ : 𝒩.N ⊗ Z ⟶ (L 𝒩.N).obj) :
    ofPartialPt σ 𝒩 hD (L := L) hbot hN φ ≫ (pts (observed σ 𝒩 hD)).arrow =
      ofPartial (L := L) 𝒩 φ :=
  Subobject.factorThru_arrow _ _ _

/-! ## (30.2): `PtΣ(F) ≅ (LΣ N)^N` -/

omit [Regular C] in
/-- Evaluation of an uncurried composite. -/
theorem lift_uncurry_comp {Y Y' X : C} (n : T ⟶ 𝒩.N) (x : T ⟶ Y) (f : Y ⟶ Y')
    (k : Y' ⟶ (ihom 𝒩.N).obj X) :
    lift n x ≫ MonoidalClosed.uncurry (f ≫ k) = lift n (x ≫ f) ≫ MonoidalClosed.uncurry k := by
  rw [MonoidalClosed.uncurry_natural_left, ← Category.assoc, lift_whiskerLeft]

variable (L)

variable (σ) in
/-- `I ↦ (n ↦ U_sem(I, n))`. -/
def pointsHom (hbot : σ.Factors (Truth.bot ρ)) (hN : Overt ρ σ 𝒩.N) :
    (pts (observed σ 𝒩 hD) : C) ⟶ (ihom 𝒩.N).obj (L 𝒩.N).obj :=
  MonoidalClosed.curry (lift (snd 𝒩.N (pts (observed σ 𝒩 hD) : C))
    (fst 𝒩.N (pts (observed σ 𝒩 hD) : C)) ≫ usem σ 𝒩 hD hbot hN L)

variable (σ) in
/-- A family of `Σ`-partial numerical values goes to the ideal of finite subgraphs of its graph. -/
def pointsInv (hbot : σ.Factors (Truth.bot ρ)) (hN : Overt ρ σ 𝒩.N) :
    (ihom 𝒩.N).obj (L 𝒩.N).obj ⟶ (pts (observed σ 𝒩 hD) : C) :=
  ofPartialPt σ 𝒩 hD (L := L) hbot hN (MonoidalClosed.uncurry (𝟙 ((ihom 𝒩.N).obj (L 𝒩.N).obj)))

theorem pointsHom_value (hbot : σ.Factors (Truth.bot ρ)) (hN : Overt ρ σ 𝒩.N)
    (x : T ⟶ (pts (observed σ 𝒩 hD) : C)) (n m : T ⟶ 𝒩.N) :
    lift n x ≫ MonoidalClosed.uncurry (pointsHom σ 𝒩 hD L hbot hN) = m ≫ (L 𝒩.N).defined ↔
      Mem ρ (lift n m) ((x ≫ (pts (observed σ 𝒩 hD)).arrow) ≫ graph ρ 𝒩) := by
  rw [pointsHom, MonoidalClosed.uncurry_curry, ← Category.assoc, comp_lift, lift_fst, lift_snd]
  exact usem_value 𝒩 hD hbot hN L x n m

theorem mem_graph_pointsInv (hbot : σ.Factors (Truth.bot ρ)) (hN : Overt ρ σ 𝒩.N)
    (φ : T ⟶ (ihom 𝒩.N).obj (L 𝒩.N).obj) (n m : T ⟶ 𝒩.N) :
    Mem ρ (lift n m) ((φ ≫ pointsInv σ 𝒩 hD L hbot hN ≫ (pts (observed σ 𝒩 hD)).arrow) ≫
        graph ρ 𝒩) ↔
      lift n φ ≫ MonoidalClosed.uncurry (𝟙 _) = m ≫ (L 𝒩.N).defined := by
  rw [pointsInv, ofPartialPt_arrow]
  exact mem_graph_ofPartial 𝒩 _ φ n m

variable (σ) in
/-- **(30.2)**: `PtΣ(F) ≅ (LΣ N)^N`. An effective point `I` goes to `n ↦ U_sem(I, n)`; a family
of `Σ`-partial numerical values goes to the ideal of finite subgraphs of its graph. The
construction is internal, hence uniform in parameters. -/
def pointsIso (hbot : σ.Factors (Truth.bot ρ)) (hN : Overt ρ σ 𝒩.N) :
    (pts (observed σ 𝒩 hD) : C) ≅ (ihom 𝒩.N).obj (L 𝒩.N).obj where
  hom := pointsHom σ 𝒩 hD L hbot hN
  inv := pointsInv σ 𝒩 hD L hbot hN
  hom_inv_id := by
    apply (cancel_mono (pts (observed σ 𝒩 hD)).arrow).mp
    apply carrier_ext
    intro S e n m
    have k := mem_graph_pointsInv 𝒩 hD L hbot hN (e ≫ pointsHom σ 𝒩 hD L hbot hN) n m
    have k' := pointsHom_value 𝒩 hD L hbot hN e n m
    have h₂ : lift n (e ≫ pointsHom σ 𝒩 hD L hbot hN) ≫ MonoidalClosed.uncurry (𝟙 _) =
        lift n e ≫ MonoidalClosed.uncurry (pointsHom σ 𝒩 hD L hbot hN) := by
      rw [← lift_uncurry_comp, Category.comp_id]
    have e₁ : e ≫ (pointsHom σ 𝒩 hD L hbot hN ≫ pointsInv σ 𝒩 hD L hbot hN) ≫
        (pts (observed σ 𝒩 hD)).arrow = (e ≫ pointsHom σ 𝒩 hD L hbot hN) ≫
          pointsInv σ 𝒩 hD L hbot hN ≫ (pts (observed σ 𝒩 hD)).arrow := by
      simp only [Category.assoc]
    rw [e₁, Category.id_comp]
    exact k.trans ((Eq.congr_left h₂).trans k')
  inv_hom_id := by
    apply MonoidalClosed.uncurry_injective
    apply (L 𝒩.N).hom_ext
    intro W w m
    rw [← lift_comp_fst_snd w, lift_uncurry_comp, pointsHom_value]
    rw [Category.assoc (w ≫ snd _ _)]
    exact mem_graph_pointsInv 𝒩 hD L hbot hN (w ≫ snd _ _) _ m

theorem pointsIso_hom : (pointsIso σ 𝒩 hD L hbot hN).hom = pointsHom σ 𝒩 hD L hbot hN := rfl

theorem pointsIso_inv : (pointsIso σ 𝒩 hD L hbot hN).inv = pointsInv σ 𝒩 hD L hbot hN := rfl

/-! ## Composition at effective points -/

variable (σ) in
/-- Composition restricts to effective points. -/
def compPt (hbot : σ.Factors (Truth.bot ρ)) (hN : Overt ρ σ 𝒩.N)
    (I J : T ⟶ (pts (observed σ 𝒩 hD) : C)) : T ⟶ (pts (observed σ 𝒩 hD) : C) :=
  (pts (observed σ 𝒩 hD)).factorThru
    (lift (I ≫ (pts (observed σ 𝒩 hD)).arrow) (J ≫ (pts (observed σ 𝒩 hD)).arrow) ≫
      (comp σ 𝒩 hD hbot hN).map.f.arrow)
    (factors_pts_comp (comp σ 𝒩 hD hbot hN) (ObservedDcpo.pairPoint_factors hD I J))

theorem compPt_arrow (hbot : σ.Factors (Truth.bot ρ)) (hN : Overt ρ σ 𝒩.N)
    (I J : T ⟶ (pts (observed σ 𝒩 hD) : C)) :
    compPt σ 𝒩 hD hbot hN I J ≫ (pts (observed σ 𝒩 hD)).arrow =
      lift (I ≫ (pts (observed σ 𝒩 hD)).arrow) (J ≫ (pts (observed σ 𝒩 hD)).arrow) ≫
        (comp σ 𝒩 hD hbot hN).map.f.arrow :=
  Subobject.factorThru_arrow _ _ _

/-- **At effective points, composition is composition of `Σ`-partial functions**:
`U_sem(f ∘ g, n) = η m ⇔ ∃k [U_sem(g, n) = η k ∧ U_sem(f, k) = η m]`. -/
theorem usem_compPt_value (hbot : σ.Factors (Truth.bot ρ)) (hN : Overt ρ σ 𝒩.N)
    (I J : T ⟶ (pts (observed σ 𝒩 hD) : C)) (n m : T ⟶ 𝒩.N) :
    lift (compPt σ 𝒩 hD hbot hN I J) n ≫ usem σ 𝒩 hD hbot hN L = m ≫ (L 𝒩.N).defined ↔
      ∃ k : T ⟶ 𝒩.N, lift J n ≫ usem σ 𝒩 hD hbot hN L = k ≫ (L 𝒩.N).defined ∧
        lift I k ≫ usem σ 𝒩 hD hbot hN L = m ≫ (L 𝒩.N).defined := by
  rw [usem_value, compPt_arrow, mem_graph_comp]
  exact exists_congr fun k => and_congr (usem_value 𝒩 hD hbot hN L J n k).symm
    (usem_value 𝒩 hD hbot hN L I k m).symm

end FunctionObject

end EffectiveDomainTheory
