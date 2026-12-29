import EffectiveDomainTheory.PartialFunctions.ComputationDomains
import EffectiveDomainTheory.PartialFunctions.CountableObjects
import EffectiveDomainTheory.PartialFunctions.Guarded.PrefixAlgebras

/-!
# The computation objects and their generating posets (§36, before Lemma 36.8)

For the finite-observation results `X, Y, D` range over the finite products of `P`, `W`, `Σ` and
`1`. The products are named by `ComputationShape`.

* `NumeralObject.generators s`: the generating poset, that is the finite graphs, the finite
  subsets, the chain `2`, the point `1`, and their products.
* `NumeralObject.computationObject s`: the computation object with its order, and
  `NumeralObject.computationIso : JΣ K_s ≅ X_s`.
* `NumeralObject.isFiniteData_generators`: the generating posets have a uniform enumeration by
  numerals, decidable order and a least element.
* `NumeralObject.leastGenerator s`: the least generator is the empty graph, the empty set, the lower
  truth value, the unique element, and tuples of these. Its principal ideal is least
  (`leastGenerator_principal`), since every ideal is inhabited and lower.
* `NumeralObject.computationAlgebra s`, `NumeralObject.computationApproximation s`: the computation
  object as an algebra of admitted ideals, and its approximation map, left adjoint to suprema.
* `IdealSubmonad.compactPartIso`, `NumeralObject.computationCompactsIso`: **the compact part
  `K(X_s)`, computed by the equalizer of the approximation map and the unit, is the generating
  poset** `K_s`.
* `NumeralObject.semanticObject s` and `NumeralObject.semanticIso : Idl K_s ≅ X_s^all`: the semantic
  completions, that is the domain of partial functions, `Ω^N`, `Ω`, `1`, and their products.
* `NumeralObject.computationPrefixesIso`, `NumeralObject.semanticPrefixesIso`: Lemma 36.8 for these
  objects, `C_n X ≅ JΣ (C_n K)` and `C_n X^all ≅ Idl (C_n K)`, uniformly in `n`.
* `NumeralObject.compact_prefix_iff`: the ordinary compact elements among the semantic prefixes are
  the same basic prefixes.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality IndexedLogic InternalLogic AbstractBasis OmegaFunctor

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}
variable {S T Γ : C}

/-! ## The compact part of an algebra on given ideals -/

namespace IdealSubmonad

variable {D : IdealSubmonad ρ} {K : OmegaCat ρ} {X : D.Algebra} {t : X.A ⟶ D.obj X.A}

/-- **The compact part of an algebra whose order is `D K` is `K`.** Any structure map of an algebra
is adjoint to the unit, so the order isomorphism is one of algebras. -/
def compactPartIso (φ : D.obj K ≅ X.A) (sep : K.IsSeparated) (ht : IsAdjoint t X.a) :
    K ≅ D.compacts X t :=
  D.freeCompactsIso sep ≪≫ D.compactIso (X := X) (Y := D.monad.free.obj K) (D.free_adjoint K) ht
    (D.algebraIsoOfIso (X := D.monad.free.obj K) (Y := X) φ)

/-- The compact elements are the principal ideals. -/
theorem compactPartIso_inclusion (φ : D.obj K ≅ X.A) (sep : K.IsSeparated)
    (ht : IsAdjoint t X.a) :
    (compactPartIso φ sep ht).hom ≫ D.compactInclusion X t = D.unit K ≫ φ.hom := by
  rw [compactPartIso, Iso.trans_hom, Category.assoc, compactIso_hom_inclusion]
  exact (Category.assoc ..).symm.trans
    (congrArg (· ≫ φ.hom) (D.freeCompactsHom_inclusion K))

/-- Such an algebra is algebraic. -/
theorem isAlgebraic_of_iso (φ : D.obj K ≅ X.A) (sep : K.IsSeparated) : D.IsAlgebraic X :=
  ⟨K, sep, ⟨D.algebraIsoOfIso (X := D.monad.free.obj K) (Y := X) φ⟩⟩

variable (D) in
/-- An algebra structure transported along an isomorphism of ordered objects. -/
def algebraOfIso {P : OmegaCat ρ} {X : D.Algebra} (φ : P ≅ X.A) : D.Algebra :=
  D.algebraOfSup ((D.map φ.hom ≫ X.a) ≫ φ.inv) (fun T x y h h' => by
      have e : φ.hom.arrow ≫ φ.inv.arrow = 𝟙 _ := congrArg OmegaFunctor.arrow φ.hom_inv_id
      have k := congrArg (· ≫ φ.inv.arrow) (D.algebra_separated X (φ.hom.map_rel h)
        (φ.hom.map_rel h'))
      have hx : ∀ z : T ⟶ P.carrier, (z ≫ φ.hom.arrow) ≫ φ.inv.arrow = z := fun z =>
        (Category.assoc ..).trans ((congrArg (z ≫ ·) e).trans (Category.comp_id z))
      exact (hx x).symm.trans (k.trans (hx y)))
    (by
      have h₁ : IsAdjoint (D.map φ.hom ≫ X.a) (D.unit X.A ≫ D.map φ.inv) :=
        Ideal.adjoint_comp (D.adjoint_map (OmegaFunctor.isAdjoint_of_iso φ))
          (D.algebra_sup_adjoint X)
      have h₂ := Ideal.adjoint_comp h₁ (OmegaFunctor.isAdjoint_of_iso φ.symm)
      have e : φ.hom ≫ D.unit X.A ≫ D.map φ.inv = D.unit P := by
        have hn : φ.inv ≫ D.unit P = D.unit X.A ≫ D.map φ.inv := D.monad.η.naturality φ.inv
        rw [← hn, Iso.hom_inv_id_assoc]
      rw [← e]
      exact h₂)

variable (D) in
/-- The transported algebra has a left adjoint of its structure map when the given one has. -/
theorem algebraOfIso_adjoint {P : OmegaCat ρ} (φ : P ≅ X.A) (ht : IsAdjoint t X.a) :
    IsAdjoint (φ.hom ≫ t ≫ D.map φ.inv) (D.algebraOfIso φ).a :=
  Ideal.adjoint_comp (OmegaFunctor.isAdjoint_of_iso φ)
    (Ideal.adjoint_comp ht (D.adjoint_map (OmegaFunctor.isAdjoint_of_iso φ.symm)))

end IdealSubmonad

/-- **Finite products of ideals.** `Idl (P × Q) ≅ Idl P × Idl Q`. -/
def Ideal.productIso (P Q : OmegaCat ρ) :
    Ideal.obj (P.product Q) ≅ (Ideal.obj P).product (Ideal.obj Q) :=
  OmegaCat.isoOfSection (OmegaCat.pair (Ideal.completionFunctor.map (P.first Q))
      (Ideal.completionFunctor.map (P.second Q))) (Ideal.separated _) (Ideal.productIdeal P Q)
    (CartesianMonoidalCategory.hom_ext _ _
      (by
        have h := Ideal.productIdeal_fst P Q (fst _ _) (snd _ _)
        rw [CartesianMonoidalCategory.lift_fst_snd, Category.id_comp] at h
        exact ((Category.assoc ..).trans (congrArg _ (lift_fst _ _))).trans
          (h.trans (Category.id_comp _).symm))
      (by
        have h := Ideal.productIdeal_snd P Q (fst _ _) (snd _ _)
        rw [CartesianMonoidalCategory.lift_fst_snd, Category.id_comp] at h
        exact ((Category.assoc ..).trans (congrArg _ (lift_snd _ _))).trans
          (h.trans (Category.id_comp _).symm)))
    (fun T I J h => by
      have h' := (OmegaCat.product_relates _ _).mp h
      have h₁ : (Ideal.obj P).relates (I ≫ (Ideal.completionFunctor.map (P.first Q)).arrow)
          (J ≫ (Ideal.completionFunctor.map (P.first Q)).arrow) := by
        have k := h'.1
        rw [Category.assoc, Category.assoc] at k
        have e := lift_fst (Ideal.completionFunctor.map (P.first Q)).arrow
          (Ideal.completionFunctor.map (P.second Q)).arrow
        exact cast (congrArg₂ (Ideal.obj P).relates (congrArg (I ≫ ·) e) (congrArg (J ≫ ·) e)) k
      have h₂ : (Ideal.obj Q).relates (I ≫ (Ideal.completionFunctor.map (P.second Q)).arrow)
          (J ≫ (Ideal.completionFunctor.map (P.second Q)).arrow) := by
        have k := h'.2
        rw [Category.assoc, Category.assoc] at k
        have e := lift_snd (Ideal.completionFunctor.map (P.first Q)).arrow
          (Ideal.completionFunctor.map (P.second Q)).arrow
        exact cast (congrArg₂ (Ideal.obj Q).relates (congrArg (I ≫ ·) e) (congrArg (J ≫ ·) e)) k
      rw [← Ideal.productIdeal_projections P Q I, ← Ideal.productIdeal_projections P Q J]
      refine (Ideal.relates_iff ..).mpr fun S e p hp => ?_
      rw [← Category.assoc, comp_lift, Ideal.mem_productIdeal] at hp ⊢
      exact ⟨(Ideal.relates_iff ..).mp h₁ e _ hp.1, (Ideal.relates_iff ..).mp h₂ e _ hp.2⟩)

variable (ρ) in
/-- `Idl 1 ≅ 1`: the unique inhabited ideal of the point. -/
def Ideal.unitIso : Ideal.obj (OmegaCat.unitCategory ρ) ≅ OmegaCat.unitCategory ρ where
  hom := OmegaFunctor.ofArrow (toUnit _) (fun _ _ _ _ => OmegaCat.unitCategory_relates ..)
  inv := Ideal.yoneda _
  hom_inv_id := OmegaFunctor.ext ((Ideal.unit_ideal_eq (𝟙 _)).symm)
  inv_hom_id := OmegaFunctor.ext (isTerminalTensorUnit.hom_ext _ _)

/-- Every ideal of a poset is rounded for its algebraic presentation. -/
def idealRoundedIso (B : OmegaCat ρ) : Ideal.obj B ≅ (algebraic ρ B).rounded where
  hom := (algebraic ρ B).proj
  inv := (algebraic ρ B).incl
  hom_inv_id := (algebraic ρ B).proj_incl.trans (algebraic_ext B)
  inv_hom_id := congrArg (fun f => f.f) (algebraic ρ B).inclScott_projScott

/-- The names of the finite products of `P`, `W`, `Σ` and `1`. -/
inductive ComputationShape
  /-- The computation object `P` of partial computable functions. -/
  | graphs
  /-- The computation object `W` of enumerable subsets. -/
  | subsets
  /-- The semidecidable truth values `Σ`. -/
  | truth
  /-- The terminal object `1`. -/
  | unit
  /-- A binary product. -/
  | prod (s t : ComputationShape)

namespace NumeralObject

/-! ## The generating posets -/

section Data

variable (𝒩 : NumeralObject C)

/-- The chain `2`. -/
theorem isFiniteData_two : 𝒩.IsFiniteData (Two.obj ρ) := by
  let hdec : Truth.IsDecidable ρ (pull (lift (𝟙 𝒩.N) (𝒩.zeroAt 𝒩.N)) (graph (𝟙 𝒩.N))) :=
    (𝒩.isDecidable_graph (ρ := ρ)).pull _
  refine ⟨⟨Truth.cond hdec (toUnit _ ≫ Two.zero ρ) (toUnit _ ≫ Two.one ρ),
    (isRegularEpi_iff_locally _).mpr fun T x => ?_⟩, Two.obj_separated, Two.isDecidable_matrix,
    ⟨Two.zero ρ, fun _ => Two.zero_le⟩⟩
  let hx : Truth.IsDecidable ρ (pull (lift (toUnit T ≫ Two.one ρ) x) (Two.obj ρ).matrix) :=
    Two.isDecidable_matrix.pull _
  let n : T ⟶ 𝒩.N := Truth.cond hx (𝒩.zeroAt T ≫ 𝒩.succ) (𝒩.zeroAt T)
  refine Locally.here ⟨n, ?_⟩
  rw [Category.id_comp]
  let Q : Subobject T := pull (lift (n ≫ Truth.cond hdec (toUnit _ ≫ Two.zero ρ)
    (toUnit _ ≫ Two.one ρ)) x) (graph (𝟙 _))
  have key : Q.Factors (𝟙 T) := by
    refine Two.cases x Q (fun S e he => ?_) (fun S e he => ?_)
    · have h₁ : e ≫ n = 𝒩.zeroAt S ≫ 𝒩.succ := by
        rw [Truth.cond_pos hx _ _ ((holds_pull ..).mpr ?_), ← Category.assoc, 𝒩.comp_zeroAt]
        rw [comp_lift, comp_toUnit_assoc, he]
        exact (Two.obj ρ).refl _
      rw [holds_pull, comp_lift, factors_graph_id, ← Category.assoc, h₁, he,
        Truth.cond_neg hdec _ _ ((Truth.holds_neg ..).mpr fun V d hd => ?_), comp_toUnit_assoc]
      rw [holds_pull, comp_lift, factors_graph_id, Category.comp_id, 𝒩.comp_zeroAt,
        ← Category.assoc] at hd
      exact 𝒩.degenerate_of_zero_eq_succ ρ hd.symm
    · have h₁ : e ≫ n = 𝒩.zeroAt S := by
        rw [Truth.cond_neg hx _ _ ((Truth.holds_neg ..).mpr fun V d hd => ?_), 𝒩.comp_zeroAt]
        rw [holds_pull, comp_lift, comp_toUnit_assoc, Category.assoc, he, comp_toUnit_assoc] at hd
        exact Two.degenerate_of_one_le_zero hd
      rw [holds_pull, comp_lift, factors_graph_id, ← Category.assoc, h₁, he,
        Truth.cond_pos hdec _ _ ((holds_pull ..).mpr ?_), comp_toUnit_assoc]
      rw [comp_lift, factors_graph_id, Category.comp_id, 𝒩.comp_zeroAt]
  rw [holds_pull, Category.id_comp, factors_graph_id] at key
  exact key

/-- The point `1`. -/
theorem isFiniteData_unit : 𝒩.IsFiniteData (OmegaCat.unitCategory ρ) := by
  refine ⟨⟨toUnit _, (isRegularEpi_iff_locally _).mpr fun T x =>
    Locally.here ⟨𝒩.zeroAt T, toUnit_unique _ _⟩⟩, by
      intro T x y _ _; exact toUnit_unique (X := T) x y, ?_,
    ⟨𝟙 _, fun _ x => OmegaCat.unitCategory_relates _ x⟩⟩
  exact Truth.isDecidable_top.of_eq (Matrix.eq_of_pairs fun T x y =>
    iff_of_true (holds_top _) (OmegaCat.unitCategory_relates x y))

variable {𝒩}

/-- **Pairing indices enumerates products**, and the product order is decidable by comparison
of components. -/
theorem IsFiniteData.prod {B B' : OmegaCat ρ} (h : 𝒩.IsFiniteData B) (h' : 𝒩.IsFiniteData B') :
    𝒩.IsFiniteData (B.product B') := by
  obtain ⟨ν, hν⟩ := h.enumerated
  obtain ⟨ν', hν'⟩ := h'.enumerated
  obtain ⟨b, hb⟩ := h.pointed
  obtain ⟨b', hb'⟩ := h'.pointed
  refine ⟨⟨𝒩.walk ≫ lift (fst _ _ ≫ ν) (snd _ _ ≫ ν'), (isRegularEpi_iff_locally _).mpr
    fun T x => ?_⟩, OmegaCat.product_separated h.separated h'.separated, ?_,
    ⟨lift b b', fun T x => ?_⟩⟩
  · refine ((isRegularEpi_iff_locally ν).mp hν (x ≫ fst _ _)).bind fun S e ⟨m, hm⟩ => ?_
    refine ((isRegularEpi_iff_locally ν').mp hν' (e ≫ x ≫ snd _ _)).bind fun V d ⟨m', hm'⟩ => ?_
    refine (𝒩.walk_surjective ρ (lift (d ≫ m) m')).map fun U c ⟨n, hn⟩ => ⟨n, ?_⟩
    rw [← Category.assoc, hn, comp_lift, comp_lift, lift_fst_assoc, lift_snd_assoc,
      Category.assoc c m', hm', Category.assoc c (d ≫ m), Category.assoc d m, hm]
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp only [lift_fst, Category.assoc]
    · simp only [lift_snd, Category.assoc]
  · refine ((h.decidable.pull (lift (fst _ _ ≫ fst _ _) (snd _ _ ≫ fst _ _))).inf
      (h'.decidable.pull (lift (fst _ _ ≫ snd _ _) (snd _ _ ≫ snd _ _)))).of_eq
        (Matrix.eq_of_pairs fun T x y => ?_)
    refine Iff.trans ?_ (OmegaCat.product_relates x y).symm
    rw [holds_inf, holds_pull, holds_pull, comp_lift, comp_lift, lift_fst_assoc, lift_snd_assoc,
      lift_fst_assoc, lift_snd_assoc]
  · refine (OmegaCat.product_relates _ _).mpr ?_
    rw [Category.assoc, Category.assoc, lift_fst, lift_snd]
    exact ⟨hb _, hb' _⟩

end Data

/-! ## The computation objects -/

section Shapes

variable (ρ) (𝒩 : NumeralObject C)

/-- **The generating poset `K_X`**: finite graphs, finite subsets, the chain `2`, the point `1`, and
products of these. -/
def generators : ComputationShape → OmegaCat ρ
  | .graphs => FiniteGraph.obj ρ 𝒩
  | .subsets => EnumerableSubsets.basis ρ 𝒩
  | .truth => Two.obj ρ
  | .unit => OmegaCat.unitCategory ρ
  | .prod s t => (generators s).product (generators t)

/-- **The generating posets are finite data**: they have a uniform enumeration by numerals,
decidable order and a least element. -/
theorem isFiniteData_generators : ∀ s, 𝒩.IsFiniteData (generators ρ 𝒩 s)
  | .graphs => 𝒩.isFiniteData_graphs
  | .subsets => 𝒩.isFiniteData_subsets
  | .truth => 𝒩.isFiniteData_two
  | .unit => 𝒩.isFiniteData_unit
  | .prod s t => (isFiniteData_generators s).prod (isFiniteData_generators t)

/-- **The least generators**: the empty graph, the empty set, the lower truth value, the unique
element, and tuples of these. -/
def leastGenerator : ∀ s, 𝟙_ C ⟶ (generators ρ 𝒩 s).carrier
  | .graphs => FiniteGraph.empty ρ 𝒩
  | .subsets => EnumerableSubsets.bot ρ 𝒩
  | .truth => Two.zero ρ
  | .unit => 𝟙 _
  | .prod s t => lift (leastGenerator s) (leastGenerator t)

theorem leastGenerator_le : ∀ s ⦃T : C⦄ (a : T ⟶ (generators ρ 𝒩 s).carrier),
    (generators ρ 𝒩 s).relates (toUnit T ≫ leastGenerator ρ 𝒩 s) a
  | .graphs, _, _ => FiniteGraph.empty_le 𝒩 _
  | .subsets, _, _ => EnumerableSubsets.bot_le 𝒩 _
  | .truth, _, a => Two.zero_le a
  | .unit, _, a => OmegaCat.unitCategory_relates _ a
  | .prod s t, T, a => (OmegaCat.product_relates _ _).mpr (by
      have h₁ := leastGenerator_le s (a ≫ fst _ _)
      have h₂ := leastGenerator_le t (a ≫ snd _ _)
      refine ⟨?_, ?_⟩
      · rw [Category.assoc, leastGenerator, lift_fst]
        exact h₁
      · rw [Category.assoc, leastGenerator, lift_snd]
        exact h₂)

variable (σ) in
/-- **The principal ideal of the least generator is least**, because every ideal is inhabited and
lower. -/
theorem leastGenerator_principal (s : ComputationShape)
    (I : T ⟶ ((Admitted.submonad ρ σ).obj (generators ρ 𝒩 s)).carrier) :
    ((Admitted.submonad ρ σ).obj (generators ρ 𝒩 s)).relates
      (toUnit T ≫ leastGenerator ρ 𝒩 s ≫ ((Admitted.submonad ρ σ).unit _).arrow) I := by
  rw [← Category.assoc, IdealSubmonad.unit_relates]
  exact mem_bot (leastGenerator_le ρ 𝒩 s) (I ≫ ((Admitted.submonad ρ σ).locus _).arrow)

variable {ρ} (hD : IsDominance ρ σ)

/-- **The computation objects** with their orders: `P`, `W`, `Σ`, `1` and their products. -/
def computationObject : ComputationShape → OmegaCat ρ
  | .graphs => FunctionObject.computation σ 𝒩 hD
  | .subsets => EnumerableSubsets.computation σ 𝒩 hD
  | .truth => SemidecidableUpper.sigma ρ σ
  | .unit => OmegaCat.unitCategory ρ
  | .prod s t => (computationObject s).product (computationObject t)

/-- The product of two order isomorphisms. -/
def productCongr {P P' Q Q' : OmegaCat ρ} (φ : P ≅ P') (ψ : Q ≅ Q') :
    P.product Q ≅ P'.product Q' where
  hom := OmegaCat.pair (P.first Q ≫ φ.hom) (P.second Q ≫ ψ.hom)
  inv := OmegaCat.pair (P'.first Q' ≫ φ.inv) (P'.second Q' ≫ ψ.inv)
  hom_inv_id := OmegaCat.product_hom_ext (by simp) (by simp)
  inv_hom_id := OmegaCat.product_hom_ext (by simp) (by simp)

end Shapes

section Computation

variable {𝒩 : NumeralObject C} (hM : ModelPrinciples ρ σ 𝒩)

/-- **The computation objects are the admitted ideals of their generating posets**:
`JΣ G ≅ P`, `JΣ Fin(N) ≅ W`, `JΣ 2 ≅ Σ`, `JΣ 1 ≅ 1`, and products of these. -/
def computationIso : ∀ s, (Admitted.submonad ρ σ).obj (generators ρ 𝒩 s) ≅
    computationObject 𝒩 hM.dominance s
  | .graphs => (FunctionObject.computationIso 𝒩 hM.dominance hM.bot_mem hM.overt).symm
  | .subsets => (EnumerableSubsets.computationIso 𝒩 hM.dominance hM.bot_mem hM.overt).symm
  | .truth => Two.freeSigmaIso hM.dominance hM.bot_mem
      (hM.isSemidecidableBasis_of_data 𝒩.isFiniteData_two).overt
  | .unit => Admitted.unitIso ρ σ
  | .prod s t => Admitted.productIso ρ σ _ _ ≪≫ productCongr (computationIso s) (computationIso t)

/-- **The computation objects are algebras of admitted ideals**: `P`, `W`, `Σ`, `1` and their
products, with their orders. The structure is unique, since it is left adjoint to the unit. -/
def computationAlgebra (s : ComputationShape) : (Admitted.submonad ρ σ).Algebra :=
  (Admitted.submonad ρ σ).algebraOfIso
    (X := (Admitted.submonad ρ σ).monad.free.obj (generators ρ 𝒩 s)) (computationIso hM s).symm

theorem computationAlgebra_A (s : ComputationShape) :
    (computationAlgebra hM s).A = computationObject 𝒩 hM.dominance s := rfl

/-- **The approximation map** `X → JΣ X` of a computation object. -/
def computationApproximation (s : ComputationShape) :
    computationObject 𝒩 hM.dominance s ⟶
      (Admitted.submonad ρ σ).obj (computationObject 𝒩 hM.dominance s) :=
  (computationIso hM s).inv ≫
    (Admitted.submonad ρ σ).map ((Admitted.submonad ρ σ).unit (generators ρ 𝒩 s)) ≫
      (Admitted.submonad ρ σ).map (computationIso hM s).hom

/-- The approximation map is left adjoint to the supremum map. -/
theorem computationApproximation_adjoint (s : ComputationShape) :
    IsAdjoint (computationApproximation hM s) (computationAlgebra hM s).a :=
  (Admitted.submonad ρ σ).algebraOfIso_adjoint
    (X := (Admitted.submonad ρ σ).monad.free.obj (generators ρ 𝒩 s)) (computationIso hM s).symm
    ((Admitted.submonad ρ σ).free_adjoint (generators ρ 𝒩 s))

/-- **The compact part `K_X = K(X)`** of a computation object, computed by the equalizer of the
approximation map and the unit, **is the generating poset**. -/
def computationCompactsIso (s : ComputationShape) :
    generators ρ 𝒩 s ≅ (Admitted.submonad ρ σ).compacts (computationAlgebra hM s)
      (computationApproximation hM s) :=
  IdealSubmonad.compactPartIso (X := computationAlgebra hM s) (computationIso hM s)
    (𝒩.isFiniteData_generators ρ s).separated (computationApproximation_adjoint hM s)

/-- The compact elements are the principal ideals of the generators. -/
theorem computationCompactsIso_inclusion (s : ComputationShape) :
    (computationCompactsIso hM s).hom ≫ (Admitted.submonad ρ σ).compactInclusion
        (computationAlgebra hM s) (computationApproximation hM s) =
      (Admitted.submonad ρ σ).unit (generators ρ 𝒩 s) ≫ (computationIso hM s).hom :=
  IdealSubmonad.compactPartIso_inclusion (X := computationAlgebra hM s) (computationIso hM s)
    (𝒩.isFiniteData_generators ρ s).separated (computationApproximation_adjoint hM s)

/-- **The computation objects are domains.** -/
theorem isDomain_computationObject [HasFiniteCoproducts C] (s : ComputationShape) :
    𝒩.IsDomain (computationObject 𝒩 hM.dominance s) := by
  have h := 𝒩.isFiniteData_generators ρ s
  obtain ⟨ν, hν⟩ := h.enumerated
  exact (hM.isDomain_admitted ν h.separated h.decidable h.pointed).of_iso (computationIso hM s)

/-- **Lemma 36.8 for the computation objects:** `C_n X ≅ JΣ (C_n K_X)`, uniformly in `n`. -/
def computationPrefixesIso (s : ComputationShape) :
    𝒩.prefixOrder (computationObject 𝒩 hM.dominance s) ≅
      (Admitted.submonad ρ σ).obj (𝒩.prefixOrder (generators ρ 𝒩 s)) :=
  𝒩.mapPrefixIso (computationIso hM s).symm ≪≫
    admittedPrefixesIso hM (𝒩.isFiniteData_generators ρ s) (leastGenerator_le ρ 𝒩 s)

end Computation

section Semantic

variable (ρ) (𝒩 : NumeralObject C)

/-- **The semantic completions** `X^all = F K_X`: the domain of partial functions, `Ω^N`, the truth
values `Ω`, the point, and their products. -/
def semanticObject : ComputationShape → OmegaCat ρ
  | .graphs => (FunctionObject.pres ρ 𝒩).rounded
  | .subsets => EnumerableSubsets.subsets ρ 𝒩
  | .truth => Truth.obj ρ
  | .unit => OmegaCat.unitCategory ρ
  | .prod s t => (semanticObject s).product (semanticObject t)

/-- **The semantic completions are the ideal completions of the generating posets**:
`Idl G ≅ F`, `Idl Fin(N) ≅ Ω^N`, `Idl 2 ≅ Ω`, `Idl 1 ≅ 1`, and products of these. -/
def semanticIso : ∀ s, Ideal.obj (generators ρ 𝒩 s) ≅ semanticObject ρ 𝒩 s
  | .graphs => idealRoundedIso (FiniteGraph.obj ρ 𝒩)
  | .subsets => idealRoundedIso (EnumerableSubsets.basis ρ 𝒩) ≪≫ EnumerableSubsets.unionIso ρ 𝒩
  | .truth => Two.idealIso ρ
  | .unit => Ideal.unitIso ρ
  | .prod s t => Ideal.productIso _ _ ≪≫ productCongr (semanticIso s) (semanticIso t)

/-- **Lemma 36.8 for the semantic completions:** `C_n X^all ≅ Idl (C_n K_X)`, uniformly in `n`. -/
def semanticPrefixesIso (s : ComputationShape) :
    𝒩.prefixOrder (semanticObject ρ 𝒩 s) ≅ Ideal.obj (𝒩.prefixOrder (generators ρ 𝒩 s)) :=
  𝒩.mapPrefixIso (semanticIso ρ 𝒩 s).symm ≪≫
    prefixIdealsIso (𝒩.isFiniteData_generators ρ s).separated (leastGenerator_le ρ 𝒩 s)

end Semantic

/-! ## The ordinary compact prefixes -/

section Compact

variable {𝒩 : NumeralObject C} {K : OmegaCat ρ} {b : 𝟙_ C ⟶ K.carrier} (sep : K.IsSeparated)
  (hb : ∀ ⦃T : C⦄ (a : T ⟶ K.carrier), K.relates (toUnit T ≫ b) a)

/-- The prefix of principal ideals of a basic prefix corresponds to its principal ideal. -/
theorem mapPrefix_yoneda_prefixIdeal :
    𝒩.mapPrefixArrow (Ideal.yoneda K) ≫ prefixIdeal hb =
      (Ideal.yoneda (𝒩.prefixOrder K)).arrow := by
  refine Ideal.ext (𝒩.prefixOrder K) fun S g g' => ?_
  rw [← Category.assoc]
  refine (mem_prefixIdeal hb g' _).trans
    (Iff.trans ?_ (Ideal.mem_yoneda (𝒩.prefixOrder K) g' g).symm)
  refine Iff.trans ?_ (𝒩.prefixOrder_relates K g' g).symm
  rw [Category.assoc, mapPrefixArrow_len]
  refine and_congr_right fun _ => forall_congr' fun V => forall_congr' fun d =>
    forall_congr' fun i => ?_
  rw [← Category.assoc, entry_mapPrefix, Ideal.mem_yoneda]

include sep in
/-- **The ordinary compact prefixes are the basic prefixes**, by Proposition 9.4: a prefix of
ideals is compact in the completion exactly when it is the prefix of the principal ideals of a basic
prefix. -/
theorem compact_prefix_iff (x : T ⟶ 𝒩.Prefix (Ideal.obj K)) :
    (Ideal.compactLocus (Ideal.completionMonad.free.obj (𝒩.prefixOrder K))).Factors
        (x ≫ prefixIdeal hb) ↔
      ∃ g : T ⟶ 𝒩.Prefix K, x = g ≫ 𝒩.mapPrefixArrow (Ideal.yoneda K) := by
  constructor
  · intro h
    let y : 𝒩.Prefix K ⟶ (Ideal.obj (𝒩.prefixOrder K)).carrier :=
      (Ideal.yoneda (𝒩.prefixOrder K)).arrow
    have hy : ∀ {S : C} (g : S ⟶ 𝒩.Prefix K) (J : S ⟶ (Ideal.obj (𝒩.prefixOrder K)).carrier),
        (pull (lift (fst _ _ ≫ y) (snd _ _)) (graph (𝟙 _))).Factors (lift g J) ↔ g ≫ y = J := by
      intro S g J
      rw [holds_pull, comp_lift, factors_graph_id, lift_fst_assoc, lift_snd]
    have inj : ∀ {S : C} (g g' : S ⟶ 𝒩.Prefix K), g ≫ y = g' ≫ y → g = g' := by
      intro S g g' h
      have r : (Ideal.obj (𝒩.prefixOrder K)).relates (g ≫ y) (g' ≫ y) := by
        rw [h]; exact (Ideal.obj (𝒩.prefixOrder K)).refl _
      have r' : (Ideal.obj (𝒩.prefixOrder K)).relates (g' ≫ y) (g ≫ y) := by
        rw [h]; exact (Ideal.obj (𝒩.prefixOrder K)).refl _
      exact prefixOrder_separated sep ((Ideal.yoneda_fullyFaithful (𝒩.prefixOrder K) g g').mp r)
        ((Ideal.yoneda_fullyFaithful (𝒩.prefixOrder K) g' g).mp r')
    obtain ⟨g, hg⟩ := exists_of_locally_unique
      (pull (lift (fst _ _ ≫ y) (snd _ _)) (graph (𝟙 _))) (x ≫ prefixIdeal hb)
      (fun S e g g' h h' => inj g g' (((hy _ _).mp h).trans ((hy _ _).mp h').symm))
      ((Ideal.compact_locally_principal (𝒩.prefixOrder K) _ h).map
        fun V e ⟨p, hp⟩ => ⟨p, (hy _ _).mpr hp.symm⟩)
    refine ⟨g, ?_⟩
    have k := (congrArg (g ≫ ·) (mapPrefix_yoneda_prefixIdeal (𝒩 := 𝒩) hb)).trans
      ((hy _ _).mp hg)
    have k' := congrArg (· ≫ idealPrefix sep hb) k
    simp only [Category.assoc, prefixIdeal_idealPrefix, Category.comp_id] at k'
    exact k'.symm
  · rintro ⟨g, rfl⟩
    rw [Category.assoc, mapPrefix_yoneda_prefixIdeal]
    exact Ideal.principal_compact (𝒩.prefixOrder K) g

end Compact

end NumeralObject

end EffectiveDomainTheory
