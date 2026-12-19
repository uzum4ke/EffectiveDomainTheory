import EffectiveDomainTheory.ComputationDomains
import EffectiveDomainTheory.SyntheticFixedPoints
import EffectiveDomainTheory.TotalityExample
import EffectiveDomainTheory.PredicateTransformers
import EffectiveDomainTheory.AlgebraRecursion

/-!
# Halting as observation of evaluation, and intrinsic Rice (§6.7.1, Theorem 6.37)

* **Termination.** `Partial.definedness : LΣ Y → Σ` is the classified domain. For a partial
  computation `f : D ⇀ E` the observation `Partial.termination f = f⋄(⊤)` of `D` holds at `x`
  exactly when `f(x)` is defined (`Partial.mem_termination`), and at effective points it is the
  composite `PtΣ(D) → PtΣ(E⊥) ≅ LΣ PtΣ(E) → Σ` (`Partial.observe_termination`). For an evaluation
  `ev : F × X ⇀ Y` this is the displayed map `H_{X,Y}` (`Partial.haltingOf`,
  `Partial.haltingOf_eq_observe`).
* **On the typed function object** it is `H : P × N → Σ`, `H(f, n) = def(f(n))`
  (`FunctionObject.halting`, `FunctionObject.holds_halting`). The descriptions agree: `H` is
  `H_{N,N}` for the evaluation of `F` (`FunctionObject.haltingOf_ev`), and under (6.2) it is
  evaluation `(LΣ N)^N × N → LΣ N` followed by `def` (`FunctionObject.halting_partialFunctions`).
* **Theorem 6.37.** Under the model principles of §6.6.2:
  * every decision `P → 2` and every decision `W → 2`, with parameters, is constant
    (`ModelPrinciples.decision_computation`, `ModelPrinciples.decision_subsets`), so that the
    constants are an isomorphism `2 ≅ 2^P` (`ModelPrinciples.isIso_constants`);
  * `H` has no Boolean classifier (`ModelPrinciples.halting_no_classifier`), no complement
    (`ModelPrinciples.halting_no_complement`), and its negation is not a `Σ`-predicate
    (`ModelPrinciples.halting_neg_not_admissible`);
  * definedness on `LΣ N` has the same properties (`ModelPrinciples.defined_no_classifier`,
    `ModelPrinciples.defined_no_complement`, `ModelPrinciples.defined_neg_not_admissible`).

The negative statements are the internal ones: a context in which there is a classifier or a
complement is degenerate.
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
variable {S T X Y Γ Δ : C}

/-! ## Complementary predicates -/

namespace Truth

variable (ρ) in
/-- `P` and `Q` are complementary: they are disjoint and their union is everything. -/
structure IsComplementary (P Q : Subobject Γ) : Prop where
  /-- No element lies in both. -/
  disjoint : ∀ ⦃T : C⦄ (x : T ⟶ Γ), P.Factors x → Q.Factors x → Degenerate ρ T
  /-- Every element lies in one of them. -/
  cover : disj ρ P Q = ⊤

/-- **Complementary predicates induce a map to `2`**: their disjoint union is the whole object, so
the two constant Boolean maps descend to a decision. -/
theorem IsComplementary.isDecidable {P Q : Subobject Γ} (h : IsComplementary ρ P Q) :
    IsDecidable ρ P := by
  refine (isDecidable_iff P).mpr fun T x r h₁ h₀ => ?_
  have hc : (disj ρ P Q).Factors x := by
    rw [h.cover]
    exact Subobject.top_factors x
  have k := (holds_disj P Q x).mp hc (𝟙 T) r
  simp only [Category.id_comp] at k
  exact k h₁ fun S e hq => h₀ e fun V d hp => h.disjoint _ hp (holds_precomp hq d)

end Truth

/-- A `Σ`-valued map holds exactly on the predicate it classifies. -/
theorem holds_homEquiv_iff (c : X ⟶ (σ : C)) (x : T ⟶ X) :
    (ρ.homEquiv (c ≫ σ.arrow)).Factors x ↔ Truth.Holds ρ (x ≫ c ≫ σ.arrow) :=
  (Truth.holds_comp x (c ≫ σ.arrow)).symm

namespace ModelPrinciples

variable {𝒩 : NumeralObject C} (hM : ModelPrinciples ρ σ 𝒩)
include hM

/-- The members of `Σ` are closed under finite disjunction. -/
theorem admissible_disj {P Q : Subobject Γ} (hP : Admissible ρ σ P) (hQ : Admissible ρ σ Q) :
    Admissible ρ σ (Truth.disj ρ P Q) := by
  obtain ⟨p, hp⟩ := (admissible_iff_factor ..).mp hP
  obtain ⟨q, hq⟩ := (admissible_iff_factor ..).mp hQ
  have hd : Truth.IsDecidable ρ (Two.support (ρ := ρ) (fst (Two.obj ρ).carrier Γ)) :=
    Two.isDecidable_support _
  let c : (Two.obj ρ).carrier ⊗ Γ ⟶ (σ : C) := Truth.cond hd (snd _ _ ≫ p) (snd _ _ ≫ q)
  have hc : Admissible ρ σ (ρ.homEquiv (c ≫ σ.arrow)) :=
    (Positive.admissible_homEquiv_iff _).mpr (Subobject.factors_comp_arrow c)
  have h₁ : ∀ {T : C} (b : T ⟶ (Two.obj ρ).carrier) (x : T ⟶ Γ), b = toUnit T ≫ Two.one ρ →
      ((ρ.homEquiv (c ≫ σ.arrow)).Factors (lift b x) ↔ P.Factors x) := by
    intro T b x hb
    have e : lift b x ≫ c = x ≫ p := by
      have k := Truth.cond_pos hd (snd (Two.obj ρ).carrier Γ ≫ p) (snd _ _ ≫ q) (x := lift b x)
        ((Two.holds_support _ _).mpr (by rw [lift_fst, hb]))
      rw [lift_snd_assoc] at k
      exact k
    rw [holds_homEquiv_iff, ← Category.assoc, e, Category.assoc, hp]
    exact Truth.holds_name (ρ := ρ) P x
  have h₀ : ∀ {T : C} (b : T ⟶ (Two.obj ρ).carrier) (x : T ⟶ Γ), b = toUnit T ≫ Two.zero ρ →
      ((ρ.homEquiv (c ≫ σ.arrow)).Factors (lift b x) ↔ Q.Factors x) := by
    intro T b x hb
    have e : lift b x ≫ c = x ≫ q := by
      have k := Truth.cond_neg hd (snd (Two.obj ρ).carrier Γ ≫ p) (snd _ _ ≫ q) (x := lift b x)
        ((Two.not_holds_support _ _).mpr (by rw [lift_fst, hb]))
      rw [lift_snd_assoc] at k
      exact k
    rw [holds_homEquiv_iff, ← Category.assoc, e, Category.assoc, hq]
    exact Truth.holds_name (ρ := ρ) Q x
  have e : Truth.disj ρ P Q = existsOn (Two.obj ρ).carrier (ρ.homEquiv (c ≫ σ.arrow)) := by
    apply eq_of_holds
    intro T x
    rw [holds_existsOn]
    constructor
    · intro h
      let F : Subobject Γ := existsOn (Two.obj ρ).carrier (ρ.homEquiv (c ≫ σ.arrow))
      have hF : F.Factors x := FiniteSums.disj_cases h
        (fun S e he => (holds_existsOn ..).mpr (Locally.here ⟨toUnit S ≫ Two.one ρ, (h₁ _ _ rfl).mpr
          (by rwa [Category.id_comp])⟩))
        (fun S e he => (holds_existsOn ..).mpr (Locally.here ⟨toUnit S ≫ Two.zero ρ,
          (h₀ _ _ rfl).mpr (by rwa [Category.id_comp])⟩))
      exact (holds_existsOn ..).mp hF
    · rintro ⟨S, q', hq', b, hb⟩
      refine holds_of_cover q' ((hd.by_cases (R := Truth.disj ρ P Q) (w := q' ≫ x)
        (lift b (q' ≫ x)) (fun V d hd' => ?_) fun V d hd' => ?_))
      · rw [Two.holds_support, Category.assoc, lift_fst] at hd'
        have k := holds_precomp hb d
        rw [comp_lift, h₁ _ _ hd'] at k
        exact (Truth.holds_disj P Q _).mpr fun W a r hp _ => by
          simpa only [Category.id_comp] using hp (𝟙 W) (by
            simpa only [Category.id_comp] using holds_precomp k a)
      · rw [Two.not_holds_support, Category.assoc, lift_fst] at hd'
        have k := holds_precomp hb d
        rw [comp_lift, h₀ _ _ hd'] at k
        exact (Truth.holds_disj P Q _).mpr fun W a r _ hp => by
          simpa only [Category.id_comp] using hp (𝟙 W) (by
            simpa only [Category.id_comp] using holds_precomp k a)
  rw [e]
  exact hM.overt_two.admissible_existsOn hc

/-- **A `Σ`-predicate whose negation is a `Σ`-predicate is decidable**: their union is a
`Σ`-predicate, and it is `¬¬`-dense. -/
theorem isDecidable_of_admissible_neg {P : Subobject Γ} (hP : Admissible ρ σ P)
    (hN : Admissible ρ σ (Truth.neg ρ P)) : Truth.IsDecidable ρ P := by
  refine (Truth.IsComplementary.isDecidable (Q := Truth.neg ρ P)
    ⟨fun T x h h' => Truth.degenerate_of_neg h' h, top_le_iff.mp (Subobject.le_of_factors ?_)⟩)
  refine hM.of_not_not (hM.admissible_disj hP hN) ((Truth.holds_neg ..).mpr fun S e h => ?_)
  have inl : ∀ {V : C} (y : V ⟶ Γ), P.Factors y → (Truth.disj ρ P (Truth.neg ρ P)).Factors y :=
    fun y hy => (Truth.holds_disj ..).mpr fun W a r hp _ => by
      simpa only [Category.id_comp] using hp (𝟙 W) (by
        simpa only [Category.id_comp] using holds_precomp hy a)
  have inr : ∀ {V : C} (y : V ⟶ Γ), (Truth.neg ρ P).Factors y →
      (Truth.disj ρ P (Truth.neg ρ P)).Factors y :=
    fun y hy => (Truth.holds_disj ..).mpr fun W a r _ hp => by
      simpa only [Category.id_comp] using hp (𝟙 W) (by
        simpa only [Category.id_comp] using holds_precomp hy a)
  refine Truth.degenerate_of_neg h (inr _ ((Truth.holds_neg ..).mpr fun V d hp => ?_))
  exact Truth.degenerate_of_neg (holds_precomp h d) (inl _ hp)

end ModelPrinciples

/-! ## Termination -/

namespace Partial

open ObservedDcpo (pts)
open AlgebraRecursion (pairPoints lift_pairPoints)
open PartialMapClassifier (liftingFunctor)

variable (L : ∀ A : C, PartialMapClassifier ρ σ A)

/-- **`def : LΣ Y → Σ`**, the classified domain of a partial element. -/
def definedness (Y : C) : (L Y).obj ⟶ (σ : C) :=
  σ.factorThru (defMap L Y) (by
    obtain ⟨d, hd⟩ := defMap_factors (L := L) (Y := Y)
    rw [← hd]
    exact Subobject.factors_comp_arrow d)

omit [CartesianMonoidalCategory C] [MonoidalClosed C] in
@[reassoc (attr := simp)] theorem definedness_arrow (Y : C) :
    definedness L Y ≫ σ.arrow = defMap L Y := Subobject.factorThru_arrow _ _ _

variable {L}

theorem holds_definedness (a : T ⟶ (L Y).obj) :
    Truth.Holds ρ (a ≫ definedness L Y ≫ σ.arrow) ↔ ∃ y : T ⟶ Y, a = y ≫ (L Y).defined := by
  rw [definedness_arrow, holds_defMap]

/-- Two families of members of `Σ` agree when they hold at the same elements. -/
theorem sigma_ext {a b : X ⟶ (σ : C)} (h : ∀ ⦃T : C⦄ (x : T ⟶ X),
    Truth.Holds ρ (x ≫ a ≫ σ.arrow) ↔ Truth.Holds ρ (x ≫ b ≫ σ.arrow)) : a = b := by
  apply (cancel_mono σ.arrow).mp
  apply ρ.homEquiv.injective
  apply eq_of_holds
  intro T x
  rw [holds_homEquiv_iff, holds_homEquiv_iff]
  exact h x

/-- Definedness is natural in the values. -/
@[reassoc] theorem map_definedness (hD : IsDominance ρ σ) (g : X ⟶ Y) :
    (liftingFunctor hD L).map g ≫ definedness L Y = definedness L X := by
  refine sigma_ext (ρ := ρ) fun T a => ?_
  rw [Category.assoc, ← Category.assoc a, holds_definedness, holds_definedness]
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨x, hx, -⟩ := (map_value ..).mp hy
    exact ⟨x, hx⟩
  · rintro ⟨x, hx⟩
    exact ⟨x ≫ g, (map_value ..).mpr ⟨x, hx, rfl⟩⟩

variable {D E F G : ObservedDcpo ρ σ}

/-- **Termination of a partial computation `f : D ⇀ E`**, the observation `f⋄(⊤)` of `D`. -/
def termination (f : D ⟶ observed E) : 𝟙_ C ⟶ (D.obs : C) :=
  E.obs.factorThru (Upper.top E.dcpo.A) (by
    simpa only [toUnit_unit, Category.id_comp] using
      (holds_globalFamily ..).mp (E.isObservation.top (toUnit (𝟙_ C)))) ≫ diamond f

theorem termination_arrow (f : D ⟶ observed E) :
    termination f ≫ D.obs.arrow = Upper.top E.dcpo.A ≫ diamondUp f := by
  rw [termination, Category.assoc, diamond_arrow, Subobject.factorThru_arrow_assoc]

/-- **Termination is observed together with evaluation**: `f⋄(⊤)` holds at `x` exactly when `f(x)`
is defined. -/
theorem mem_termination (f : D ⟶ observed E) (x : T ⟶ D.dcpo.A.carrier) (t : T ⟶ 𝟙_ C) :
    Upper.Mem D.dcpo.A x (t ≫ termination f ≫ D.obs.arrow) ↔ ∃ y : T ⟶ E.dcpo.A.carrier,
      x ≫ partialArrow f = y ≫ (omegaLift ρ E.dcpo.A.carrier).defined := by
  rw [termination_arrow, toUnit_unique t (toUnit T), ← Category.assoc]
  exact mem_diamondUp_top f x

/-- At effective points, termination is the composite `PtΣ(D) → PtΣ(E⊥) ≅ LΣ PtΣ(E) → Σ`. -/
theorem observe_termination (hD : IsDominance ρ σ) (f : D ⟶ observed E) :
    lift (toUnit _ ≫ termination f) (𝟙 _) ≫ Points.observe σ D.dcpo.A D.obs =
      ObservedDcpo.pointsFunctor.map f ≫ lambda E hD L ≫ definedness L (pts E : C) := by
  refine sigma_ext (ρ := ρ) fun T x => ?_
  have h₁ : x ≫ (lift (toUnit _ ≫ termination f) (𝟙 _) ≫ Points.observe σ D.dcpo.A D.obs) ≫
      σ.arrow = ρ.homEquiv.symm (Points.value D.dcpo.A (x ≫ (pts D).arrow)
        ((toUnit T ≫ termination f) ≫ D.obs.arrow)) := by
    rw [← Points.observe_value, Category.assoc, comp_lift_assoc, Category.comp_id,
      comp_toUnit_assoc]
  have h₂ : (x ≫ ObservedDcpo.pointsFunctor.map f) ≫ (pts (observed E)).arrow =
      (x ≫ (pts D).arrow) ≫ partialArrow f := by
    rw [Category.assoc, ObservedDcpo.pointsFunctor_map_arrow, partialArrow_def, Category.assoc]
  have h₃ : Truth.Holds ρ (ρ.homEquiv.symm (Points.value D.dcpo.A (x ≫ (pts D).arrow)
      ((toUnit T ≫ termination f) ≫ D.obs.arrow))) ↔ ∃ y : T ⟶ E.dcpo.A.carrier,
        (x ≫ (pts D).arrow) ≫ partialArrow f = y ≫ (omegaLift ρ E.dcpo.A.carrier).defined := by
    have k := Truth.holds_name (ρ := ρ) (Points.value D.dcpo.A (x ≫ (pts D).arrow)
      ((toUnit T ≫ termination f) ≫ D.obs.arrow)) (𝟙 T)
    rw [Category.id_comp, Points.factors_value, Category.id_comp, Category.id_comp] at k
    refine k.trans ?_
    rw [Category.assoc (toUnit T)]
    exact mem_termination f _ _
  have h₄ : x ≫ (ObservedDcpo.pointsFunctor.map f ≫ lambda E hD L ≫
      definedness L (pts E : C)) ≫ σ.arrow = ((x ≫ ObservedDcpo.pointsFunctor.map f) ≫
        lambda E hD L) ≫ definedness L (pts E : C) ≫ σ.arrow := by
    simp only [Category.assoc]
  rw [h₁, h₃, h₄, holds_definedness]
  constructor
  · rintro ⟨y, hy⟩
    have hy' := factors_of_value (hD := hD) (h₂.trans hy)
    refine ⟨(pts E).factorThru y hy', (lambda_value hD L _ _).mpr ?_⟩
    rw [Subobject.factorThru_arrow, h₂, hy]
  · rintro ⟨y, hy⟩
    exact ⟨y ≫ (pts E).arrow, h₂.symm.trans ((lambda_value hD L _ _).mp hy)⟩

/-- An effective map of two arguments, at a pair of effective points. -/
theorem lift_pairPoints_map (hD : IsDominance ρ σ) (f : ObservedDcpo.prod F D ⟶ G)
    (u : T ⟶ (pts F : C)) (v : T ⟶ (pts D : C)) :
    (lift u v ≫ pairPoints hD F D ≫ ObservedDcpo.pointsFunctor.map f) ≫ (pts G).arrow =
      lift (u ≫ (pts F).arrow) (v ≫ (pts D).arrow) ≫ f.map.f.arrow := by
  rw [Category.assoc, Category.assoc, ObservedDcpo.pointsFunctor_map_arrow,
    ← Category.assoc (pairPoints hD F D), ← Category.assoc (lift u v), lift_pairPoints]

variable (L) in
/-- **The displayed composite `H_{X,Y} : [X, LΣ Y]Σ × X → LΣ Y → Σ`** for an evaluation
`ev : F × X ⇀ Y`, on effective points. -/
def haltingOf (hD : IsDominance ρ σ) (ev : ObservedDcpo.prod F D ⟶ observed E) :
    (pts F : C) ⊗ (pts D : C) ⟶ (σ : C) :=
  (pairPoints hD F D ≫ ObservedDcpo.pointsFunctor.map ev ≫ lambda E hD L) ≫
    definedness L (pts E : C)

/-- `H_{X,Y}` is an observation of `[X, LΣ Y]Σ × X`. -/
theorem haltingOf_eq_observe (hD : IsDominance ρ σ) (ev : ObservedDcpo.prod F D ⟶ observed E) :
    haltingOf L hD ev = pairPoints hD F D ≫ lift (toUnit _ ≫ termination ev) (𝟙 _) ≫
      Points.observe σ (ObservedDcpo.prod F D).dcpo.A (ObservedDcpo.prod F D).obs := by
  rw [observe_termination (L := L) hD, haltingOf]
  simp only [Category.assoc]

end Partial

/-! ## Halting on the typed function object -/

namespace FunctionObject

open FinitePower FiniteGraph
open ObservedDcpo (pts)
open AlgebraRecursion (pairPoints lift_pairPoints)

variable (𝒩 : NumeralObject C) (hD : IsDominance ρ σ)
variable (hbot : σ.Factors (Truth.bot ρ)) (hN : Overt ρ σ 𝒩.N)
variable (L : ∀ A : C, PartialMapClassifier ρ σ A)

variable (σ) in
/-- **`H : P × N → Σ`, `H(f, n) = def(f(n))`.** -/
def halting : (pts (observed σ 𝒩 hD) : C) ⊗ 𝒩.N ⟶ (σ : C) :=
  usem σ 𝒩 hD hbot hN L ≫ Partial.definedness L 𝒩.N

/-- `H(f, n)` holds exactly when `f` has a value at `n`. -/
theorem holds_halting (I : T ⟶ (pts (observed σ 𝒩 hD) : C)) (n : T ⟶ 𝒩.N) :
    Truth.Holds ρ (lift I n ≫ halting σ 𝒩 hD hbot hN L ≫ σ.arrow) ↔
      ∃ m : T ⟶ 𝒩.N, Mem ρ (lift n m) ((I ≫ (pts (observed σ 𝒩 hD)).arrow) ≫ graph ρ 𝒩) := by
  rw [halting, Category.assoc, ← Category.assoc, Partial.holds_definedness]
  exact exists_congr fun m => usem_value 𝒩 hD hbot hN L I n m

/-- `H` classifies the domain of the semantic partial evaluator. -/
theorem holds_halting_iff_extent (x : T ⟶ (pts (observed σ 𝒩 hD) : C) ⊗ 𝒩.N) :
    Truth.Holds ρ (x ≫ halting σ 𝒩 hD hbot hN L ≫ σ.arrow) ↔
      (Partial.extent (L := L) (usem σ 𝒩 hD hbot hN L)).Factors x := by
  rw [halting, Category.assoc, ← Category.assoc, Partial.holds_definedness,
    Partial.factors_extent]

/-- **`H` is `H_{N,N}`** for the evaluation `F × N ⇀ N` of the function object, under
`PtΣ(N) = N`. -/
theorem haltingOf_ev :
    ((pts (observed σ 𝒩 hD) : C) ◁ numeralPoint σ 𝒩 hD) ≫
        Partial.haltingOf (F := observed σ 𝒩 hD) (D := numeralsObs σ 𝒩 hD)
          (E := numeralsObs σ 𝒩 hD) L hD (ev σ 𝒩 hD hbot hN) =
      halting σ 𝒩 hD hbot hN L := by
  have h : lift (fst (pts (observed σ 𝒩 hD) : C) 𝒩.N) (snd _ _ ≫ numeralPoint σ 𝒩 hD) ≫
      pairPoints hD (observed σ 𝒩 hD) (numeralsObs σ 𝒩 hD) ≫
        ObservedDcpo.pointsFunctor.map (ev σ 𝒩 hD hbot hN) = evPoint σ 𝒩 hD hbot hN := by
    apply (cancel_mono (pts (liftedObs σ 𝒩 hD)).arrow).mp
    refine (Partial.lift_pairPoints_map (G := liftedObs σ 𝒩 hD) hD (ev σ 𝒩 hD hbot hN) _ _).trans ?_
    rw [evPoint_arrow, Category.assoc, numeralPoint_arrow, Category.comp_id]
  have e₁ : ((pts (observed σ 𝒩 hD) : C) ◁ numeralPoint σ 𝒩 hD) =
      lift (fst _ _) (snd _ _ ≫ numeralPoint σ 𝒩 hD) := by
    rw [← lift_whiskerLeft, lift_fst_snd, Category.id_comp]
  rw [halting, usem, e₁, Partial.haltingOf, ← h]
  simp only [Category.assoc]
  exact congrArg (fun k => lift (fst _ _) (snd _ _ ≫ numeralPoint σ 𝒩 hD) ≫
    pairPoints hD (observed σ 𝒩 hD) (numeralsObs σ 𝒩 hD) ≫
      ObservedDcpo.pointsFunctor.map (ev σ 𝒩 hD hbot hN) ≫
        Partial.lambda (numeralsObs σ 𝒩 hD) hD L ≫ k)
    (Partial.map_definedness (L := L) hD (pts (numeralsObs σ 𝒩 hD)).arrow).symm

/-- **The two descriptions agree under (6.2)**: for `f ∈ (LΣ N)^N`, `H(f, n) = def(f(n))`. -/
theorem halting_partialFunctions :
    ((pointsIso σ 𝒩 hD L hbot hN).hom ▷ 𝒩.N) ≫
        lift (snd _ _) (fst _ _) ≫ MonoidalClosed.uncurry (𝟙 ((ihom 𝒩.N).obj (L 𝒩.N).obj)) ≫
          Partial.definedness L 𝒩.N = halting σ 𝒩 hD hbot hN L := by
  have h : ((pointsIso σ 𝒩 hD L hbot hN).hom ▷ 𝒩.N) ≫
      lift (snd _ _) (fst _ _) ≫ MonoidalClosed.uncurry (𝟙 ((ihom 𝒩.N).obj (L 𝒩.N).obj)) =
        usem σ 𝒩 hD hbot hN L := by
    rw [comp_lift_assoc, whiskerRight_snd, whiskerRight_fst, pointsIso_hom, ← lift_uncurry_comp,
      Category.comp_id, pointsHom, MonoidalClosed.uncurry_curry, comp_lift_assoc, lift_snd,
      lift_fst, lift_fst_snd, Category.id_comp]
  rw [halting, ← h]
  simp only [Category.assoc]

/-! ### The nowhere-defined function and the total constant functions -/

variable (σ) in
/-- The nowhere-defined function. -/
def undefined : 𝟙_ C ⟶ (pts (observed σ 𝒩 hD) : C) :=
  (pts (observed σ 𝒩 hD)).factorThru (FiniteGraph.empty ρ 𝒩 ≫ (pres ρ 𝒩).basic.arrow)
    (holds_precomp (ApproximationPresentation.basic_mem_points hD
      (isSearchable 𝒩 hD hbot hN)) _)

theorem undefined_arrow : undefined σ 𝒩 hD hbot hN ≫ (pts (observed σ 𝒩 hD)).arrow =
    FiniteGraph.empty ρ 𝒩 ≫ (pres ρ 𝒩).basic.arrow := Subobject.factorThru_arrow _ _ _

/-- The graph of the nowhere-defined function is empty. -/
theorem mem_undefined (p : T ⟶ 𝒩.N ⊗ 𝒩.N) (t : T ⟶ 𝟙_ C) :
    Mem ρ p (((t ≫ undefined σ 𝒩 hD hbot hN) ≫ (pts (observed σ 𝒩 hD)).arrow) ≫ graph ρ 𝒩) ↔
      Truth.Degenerate ρ T := by
  rw [Category.assoc t, undefined_arrow, ← Category.assoc t, mem_graph_basic, Category.assoc,
    mem_empty_iff]

/-- The nowhere-defined function is the least element of `P`. -/
theorem undefined_le (I : T ⟶ (pts (observed σ 𝒩 hD) : C)) :
    (computation σ 𝒩 hD).relates (toUnit T ≫ undefined σ 𝒩 hD hbot hN) I := by
  refine (OmegaCat.induced_relates ..).mpr ((rounded_relates_iff_graph 𝒩 _ _).mpr
    fun S e p hp => ?_)
  have h := (mem_undefined 𝒩 hD hbot hN p (e ≫ toUnit T)).mp (by
    simpa only [Category.assoc] using hp)
  exact h.factors _ _

variable (σ) in
/-- The total constant function with value `k`. -/
def constantFn : 𝒩.N ⟶ (pts (observed σ 𝒩 hD) : C) :=
  ofPartialPt σ 𝒩 hD (L := L) hbot hN (snd 𝒩.N 𝒩.N ≫ (L 𝒩.N).defined)

theorem mem_constantFn (n m k : T ⟶ 𝒩.N) :
    Mem ρ (lift n m) (((k ≫ constantFn σ 𝒩 hD hbot hN L) ≫ (pts (observed σ 𝒩 hD)).arrow) ≫
      graph ρ 𝒩) ↔ k = m := by
  rw [Category.assoc k, constantFn, ofPartialPt_arrow, mem_graph_ofPartial, lift_snd_assoc]
  exact cancel_mono _

end FunctionObject

/-! ## Theorem 6.37 -/

namespace ModelPrinciples

open FunctionObject
open ObservedDcpo (pts)

variable {𝒩 : NumeralObject C} (hM : ModelPrinciples ρ σ 𝒩) [HasFiniteCoproducts C]
variable {D : OmegaCat ρ}
include hM

/-- **Intrinsic Rice**: a decision on a countably generated pointed `ω`-cppo, with parameters, is
constant. -/
theorem decision_constant (hD : 𝒩.IsCountablyGenerated D)
    (d : D.carrier ⊗ Γ ⟶ (Two.obj ρ).carrier) :
    ∃! c : Γ ⟶ (Two.obj ρ).carrier, d = snd D.carrier Γ ≫ c := by
  obtain ⟨b, -⟩ := hD.pointed
  have : IsRegularEpi (toUnit D.carrier) := isRegularEpi_of_section b (toUnit_unique _ _)
  exact FixedPoints.decision_constant (hM.hasFixedPoints hD) d

/-- The constants are an isomorphism `2 ≅ 2^D`. -/
theorem isIso_constants (hD : 𝒩.IsCountablyGenerated D) :
    IsIso (MonoidalClosed.curry (snd D.carrier (Two.obj ρ).carrier)) := by
  obtain ⟨b, -⟩ := hD.pointed
  obtain ⟨c, hc, -⟩ := hM.decision_constant hD
    (MonoidalClosed.uncurry (𝟙 ((ihom D.carrier).obj (Two.obj ρ).carrier)))
  refine ⟨c, ?_, ?_⟩
  · have k : D.carrier ◁ MonoidalClosed.curry (snd D.carrier (Two.obj ρ).carrier) ≫
        snd _ _ ≫ c = snd _ _ := by
      rw [← hc, ← MonoidalClosed.uncurry_natural_left, Category.comp_id,
        MonoidalClosed.uncurry_curry]
    have k' := congrArg (lift (toUnit _ ≫ b) (𝟙 _) ≫ ·) k
    simp only [lift_whiskerLeft_assoc, lift_snd_assoc, lift_snd, Category.id_comp] at k'
    exact k'
  · apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry, whiskerLeft_snd, ← hc]

/-- A decidable predicate on `D` does not distinguish elements. -/
theorem decidable_iff (hD : 𝒩.IsCountablyGenerated D) {P : Subobject (D.carrier ⊗ Γ)}
    (hP : Truth.IsDecidable ρ P) (x y : T ⟶ D.carrier) (γ : T ⟶ Γ) :
    P.Factors (lift x γ) ↔ P.Factors (lift y γ) := by
  have k := FixedPoints.decision_eq (hM.hasFixedPoints hD) (Two.ofDecidable hP) x y γ
  rw [← Two.support_ofDecidable hP, Two.holds_support, Two.holds_support, k]

/-- **Theorem 6.37: every internal decision `P → 2` is constant.** -/
theorem decision_computation
    (d : (FunctionObject.computation σ 𝒩 hM.dominance).carrier ⊗ Γ ⟶ (Two.obj ρ).carrier) :
    ∃! c : Γ ⟶ (Two.obj ρ).carrier, d = snd _ Γ ≫ c :=
  hM.decision_constant hM.isDomain_computation.isCountablyGenerated d

/-- **Theorem 6.37: every internal decision `W → 2` is constant.** -/
theorem decision_subsets
    (d : (EnumerableSubsets.computation σ 𝒩 hM.dominance).carrier ⊗ Γ ⟶ (Two.obj ρ).carrier) :
    ∃! c : Γ ⟶ (Two.obj ρ).carrier, d = snd _ Γ ≫ c :=
  hM.decision_constant hM.isDomain_subsets.isCountablyGenerated d

variable (L : ∀ A : C, PartialMapClassifier ρ σ A)

/-- Evaluation of the members of `P` at the numeral zero. -/
private def atZero : (pts (observed σ 𝒩 hM.dominance) : C) ⟶ (L 𝒩.N).obj :=
  lift (𝟙 _) (𝒩.zeroAt _) ≫ usem σ 𝒩 hM.dominance hM.bot_mem hM.overt L

/-- A decision of definedness at a fixed numeral would distinguish the nowhere-defined function
from a total constant function. -/
private theorem degenerate_of_atZero
    (h : Truth.IsDecidable ρ (pull (fst (pts (observed σ 𝒩 hM.dominance) : C) Γ ≫ hM.atZero L)
      (Subobject.mk (L 𝒩.N).defined))) : Truth.Degenerate ρ Γ := by
  have hv : ∀ (I : Γ ⟶ (pts (observed σ 𝒩 hM.dominance) : C)),
      (pull (fst (pts (observed σ 𝒩 hM.dominance) : C) Γ ≫ hM.atZero L)
        (Subobject.mk (L 𝒩.N).defined)).Factors (lift I (𝟙 Γ)) ↔ ∃ m : Γ ⟶ 𝒩.N,
          FinitePower.Mem ρ (lift (𝒩.zeroAt Γ) m)
            ((I ≫ (pts (observed σ 𝒩 hM.dominance)).arrow) ≫ graph ρ 𝒩) := by
    intro I
    have e : lift I (𝟙 Γ) ≫ fst _ _ ≫ hM.atZero L =
        lift I (𝒩.zeroAt Γ) ≫ usem σ 𝒩 hM.dominance hM.bot_mem hM.overt L := by
      rw [lift_fst_assoc, atZero, comp_lift_assoc, Category.comp_id, 𝒩.comp_zeroAt]
    rw [holds_pull, e, Subobject.mk_factors_iff]
    refine exists_congr fun m => Iff.trans ?_
      (usem_value 𝒩 hM.dominance hM.bot_mem hM.overt L I (𝒩.zeroAt Γ) m)
    exact eq_comm
  have k := hM.decidable_iff hM.isDomain_computation.isCountablyGenerated h
    (𝒩.zeroAt Γ ≫ constantFn σ 𝒩 hM.dominance hM.bot_mem hM.overt L)
    (toUnit Γ ≫ undefined σ 𝒩 hM.dominance hM.bot_mem hM.overt) (𝟙 Γ)
  obtain ⟨m, hm⟩ := (hv _).mp (k.mp ((hv _).mpr ⟨𝒩.zeroAt Γ, (mem_constantFn ..).mpr rfl⟩))
  exact (mem_undefined ..).mp hm

/-! ### Definedness on `LΣ N` -/

variable (Γ) in
/-- Definedness on `LΣ N`, in the context `Γ`. -/
abbrev definedIn : Subobject ((L 𝒩.N).obj ⊗ Γ) :=
  pull (fst (L 𝒩.N).obj Γ) (Subobject.mk (L 𝒩.N).defined)

/-- **Theorem 6.37: definedness on `LΣ N` is not decidable.** A classifier pulls back along
evaluation at a numeral to a classifier for `H` at that numeral. -/
theorem defined_not_decidable
    (h : Truth.IsDecidable ρ (pull (fst (L 𝒩.N).obj Γ) (Subobject.mk (L 𝒩.N).defined))) :
    Truth.Degenerate ρ Γ := by
  refine hM.degenerate_of_atZero L ((h.pull (hM.atZero L ▷ Γ)).of_eq ?_)
  rw [Points.pull_pull, whiskerRight_fst]

/-- Definedness on `LΣ N` has no Boolean classifier. -/
theorem defined_no_classifier (b : (L 𝒩.N).obj ⊗ Γ ⟶ (Two.obj ρ).carrier)
    (h : Two.support b = pull (fst (L 𝒩.N).obj Γ) (Subobject.mk (L 𝒩.N).defined)) :
    Truth.Degenerate ρ Γ :=
  hM.defined_not_decidable L ((Two.isDecidable_support b).of_eq h)

/-- Definedness on `LΣ N` has no complement, in particular no complementary `Σ`-predicate. -/
theorem defined_no_complement {K : Subobject ((L 𝒩.N).obj ⊗ Γ)}
    (h : Truth.IsComplementary ρ
      (pull (fst (L 𝒩.N).obj Γ) (Subobject.mk (L 𝒩.N).defined)) K) : Truth.Degenerate ρ Γ :=
  hM.defined_not_decidable L h.isDecidable

/-- Undefinedness on `LΣ N` is not a `Σ`-predicate. -/
theorem defined_neg_not_admissible
    (h : Admissible ρ σ (Truth.neg ρ
      (pull (fst (L 𝒩.N).obj Γ) (Subobject.mk (L 𝒩.N).defined)))) : Truth.Degenerate ρ Γ :=
  hM.defined_not_decidable L (hM.isDecidable_of_admissible_neg
    (admissible_pullback ρ σ _ (L 𝒩.N).admissible) h)

/-! ### Halting -/

/-- **Theorem 6.37: halting is not decidable.** -/
theorem halting_not_decidable (h : Truth.IsDecidable ρ
    (pull (fst ((pts (observed σ 𝒩 hM.dominance) : C) ⊗ 𝒩.N) Γ)
      (Partial.extent (L := L) (usem σ 𝒩 hM.dominance hM.bot_mem hM.overt L)))) :
    Truth.Degenerate ρ Γ := by
  refine hM.degenerate_of_atZero L ((h.pull
    (lift (lift (fst _ _) (𝒩.zeroAt _)) (snd _ _))).of_eq ?_)
  rw [Partial.extent, Points.pull_pull, Points.pull_pull, lift_fst, atZero, comp_lift_assoc,
    Category.comp_id, 𝒩.comp_zeroAt]

/-- **The termination observation `H : P × N → Σ` has no Boolean classifier.** -/
theorem halting_no_classifier
    (b : ((pts (observed σ 𝒩 hM.dominance) : C) ⊗ 𝒩.N) ⊗ Γ ⟶ (Two.obj ρ).carrier)
    (h : ∀ ⦃T : C⦄ (x : T ⟶ (pts (observed σ 𝒩 hM.dominance) : C) ⊗ 𝒩.N) (γ : T ⟶ Γ),
      lift x γ ≫ b = toUnit T ≫ Two.one ρ ↔
        Truth.Holds ρ (x ≫ halting σ 𝒩 hM.dominance hM.bot_mem hM.overt L ≫ σ.arrow)) :
    Truth.Degenerate ρ Γ := by
  refine hM.halting_not_decidable L ((Two.isDecidable_support b).of_eq (Matrix.eq_of_pairs
    fun T x γ => ?_))
  rw [Two.holds_support, h, holds_halting_iff_extent, holds_pull, lift_fst]

/-- **`H` has no complement**, in particular no complementary `Σ`-predicate. -/
theorem halting_no_complement
    {K : Subobject (((pts (observed σ 𝒩 hM.dominance) : C) ⊗ 𝒩.N) ⊗ Γ)}
    (h : Truth.IsComplementary ρ (pull (fst ((pts (observed σ 𝒩 hM.dominance) : C) ⊗ 𝒩.N) Γ)
      (Partial.extent (L := L) (usem σ 𝒩 hM.dominance hM.bot_mem hM.overt L))) K) :
    Truth.Degenerate ρ Γ :=
  hM.halting_not_decidable L h.isDecidable

/-- Divergence is not a `Σ`-predicate on `P × N`. -/
theorem halting_neg_not_admissible (h : Admissible ρ σ (Truth.neg ρ
    (pull (fst ((pts (observed σ 𝒩 hM.dominance) : C) ⊗ 𝒩.N) Γ)
      (Partial.extent (L := L) (usem σ 𝒩 hM.dominance hM.bot_mem hM.overt L))))) :
    Truth.Degenerate ρ Γ :=
  hM.halting_not_decidable L (hM.isDecidable_of_admissible_neg
    (admissible_pullback ρ σ _ (usem_extent_admissible 𝒩 hM.dominance hM.bot_mem hM.overt L)) h)

end ModelPrinciples

end EffectiveDomainTheory
