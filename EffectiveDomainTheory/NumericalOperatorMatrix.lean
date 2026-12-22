import EffectiveDomainTheory.NumericalOperatorExamples

/-!
# The matrix of the internal Myhill–Shepherdson extension ((44.2), (44.3), Corollary 44.3)

The proof of Theorem 44.2 defines the semidecidable relation `M(b, c) ⇔ c ⊆ F(b)` on finite
graphs (44.2), where `b` is read through its canonical index `j(b)`, and extends it by Theorem 20.1
to the effective map `F(I)(c) ⇔ ∃b [I(b) ∧ M(b, c)]` (44.3). Corollary 44.3 says that the unique
extension "is given by the union of its values on finite subsets of the argument". This file
proves these statements for the internal extensions of `NumericalOperators`, at every ideal of
finite data and in every context. The Set-level operators `CodeData.extIdeal`, `CodeData.extOp`
and `CodeData.extOpSubsets` of that file are the same formulas read on external code ideals.

* `ApproximationPresentation.mem_map_iff_basic`: a Scott-continuous map out of a rounded
  completion is the union of its values on the basic points, `c ∈ F(I) ⇔ ∃b [I(b) ∧ c ∈ F(r(b))]`.
  The proof uses (19.2), `I = ⋁_{b ∈ I} r(b)`, preservation of this supremum, and Theorem 19.2:
  directed suprema of rounded ideals are unions.
* `mem_map_iff_principal`: for every effective map `F → F`, `c ⊆ F(I) ⇔ ∃b [I(b) ∧ c ⊆ F(↓b)]`,
  and `mem_map_iff_principal_subsets` for `W → W`.
* `myhillShepherdson_mem_iff`: **(44.2)–(44.3) for the extension of Theorem 44.2**. If `F`
  restricts to `t` on the program cover, then `c ⊆ F(I) ⇔ ∃b [I(b) ∧ c ⊆ φ_{t(j(b))}]`. Its
  matrix is `M(b, c) ⇔ c ⊆ F(b)` at the canonical index `j(b)`.
* `myhillShepherdson_matrix`: **Theorem 44.2 with its matrix**. The unique extension exists, and
  it satisfies (44.3) with the matrix (44.2).
* `myhillShepherdson_subsets_union`: **Corollary 44.3 as stated**. The unique effective
  Scott-continuous extension of a tracked extensional operation on indices of c.e. sets is the
  union of its values on the finite subsets of the argument.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open IndexedLogic InternalLogic

/-! ## Scott-continuous maps are unions of their values on basic points -/

section Generic

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω : C} {ρ : SubobjectRepresentableBy Ω} {Γ : C}

namespace ApproximationPresentation

variable {R R' : ApproximationPresentation ρ}

/-- **A Scott-continuous map is the union of its values on basic points**:
`c ∈ F(I) ⇔ ∃b [I(b) ∧ c ∈ F(r(b))]`. By (19.2) `I = ⋁_{b ∈ I} r(b)`; `F` preserves this
supremum, and directed suprema of rounded ideals are unions (Theorem 19.2). -/
theorem mem_map_iff_basic (F : R.completion ⟶ R'.completion) (I : Γ ⟶ R.rounded.carrier)
    (c : Γ ⟶ R'.B.carrier) :
    R'.Mem c (I ≫ F.f.arrow) ↔ Locally Γ (fun T e => ∃ b : T ⟶ R.B.carrier,
      R.Mem b (e ≫ I) ∧ R'.Mem (e ≫ c) (b ≫ R.basic.arrow ≫ F.f.arrow)) := by
  have hincl : R.incl.arrow = R.locus.arrow := rfl
  have hh : R.sup.arrow ≫ F.f.arrow =
      (Ideal.completionFunctor.map F.f).arrow ≫ R'.sup.arrow := by
    have k := congrArg OmegaFunctor.arrow F.h
    simpa only [OmegaFunctor.arrow_comp] using k.symm
  have hI : I ≫ F.f.arrow = ((I ≫ R.incl.arrow) ≫
      (Ideal.completionFunctor.map (R.basic ≫ F.f)).arrow) ≫ R'.sup.arrow := by
    conv_lhs => rw [← R.reconstruct_apply I]
    rw [Functor.map_comp]
    simp only [OmegaFunctor.arrow_comp, Category.assoc, hh]
  rw [hI, R'.mem_sup]
  constructor
  · intro h
    refine h.bind fun S e ⟨J, hJ, hc⟩ => ?_
    simp only [← Category.assoc] at hJ
    rw [Ideal.mem_lowerImage] at hJ
    refine hJ.map fun V d ⟨b, hb, hle⟩ => ⟨b, ?_, ?_⟩
    · rw [hincl] at hb
      simpa only [ApproximationPresentation.Mem, Category.assoc] using hb
    · have k := (R'.rounded_relates _ _).mp hle (𝟙 V) (d ≫ e ≫ c)
        (by simpa only [Category.id_comp, Category.assoc] using hc.reindex d)
      simpa only [Category.id_comp, OmegaFunctor.arrow_comp, Category.assoc] using k
  · intro h
    refine h.map fun S e ⟨b, hb, hc⟩ => ⟨b ≫ R.basic.arrow ≫ F.f.arrow, ?_, hc⟩
    have k := Ideal.mem_lowerImage_of_mem (R.basic ≫ F.f) (I := e ≫ I ≫ R.incl.arrow) (p := b)
      (by rw [hincl]; simpa only [ApproximationPresentation.Mem, Category.assoc] using hb)
    simpa only [OmegaFunctor.arrow_comp, Category.assoc] using k

end ApproximationPresentation

end Generic

/-! ## Effective maps of `F` and `W` -/

namespace Relative

open EffectiveTopos EffectiveTopos.Computability EffectiveTopos.Realizability
open EffectiveTopos.RealizabilityObject
open EffectiveTopos.Partiality
open Programs
open Oracle (TotalIn)
open ObservedDcpo (pts ptMap')

variable {p : RelativePCA ℕ} {o : Registers.Syntax}
variable (R : RegisterRealization p o)

/-- The principal ideals `b ↦ ↓b` of finite graphs, as effective points of `F`. -/
def graphPrincipal : Gr.{v} p ⟶ PC.{v} R :=
  R.numerical.modelPrinciples.principal (modelNumerals.{0, v} p).isFiniteData_graphs

/-- The principal ideals `b ↦ ↓b` of finite subsets, as effective points of `W`. -/
def subsetPrincipal :
    (EnumerableSubsets.basis truthRepresentation (modelNumerals.{0, v} p)).carrier ⟶ PW.{v} R :=
  R.numerical.modelPrinciples.principal (modelNumerals.{0, v} p).isFiniteData_subsets

theorem graphPrincipal_arrow : graphPrincipal R ≫ pcArrow p R =
    (FunctionObject.pres truthRepresentation (modelNumerals.{0, v} p)).basic.arrow :=
  R.numerical.modelPrinciples.principal_arrow (modelNumerals.{0, v} p).isFiniteData_graphs

theorem subsetPrincipal_arrow : subsetPrincipal R ≫ pwArrow R =
    (EnumerableSubsets.pres truthRepresentation (modelNumerals.{0, v} p)).basic.arrow :=
  R.numerical.modelPrinciples.principal_arrow (modelNumerals.{0, v} p).isFiniteData_subsets

/-- `q(j(b)) = ↓b`. -/
theorem graphCode_graphPrincipal (D : CodeData.{v} R) :
    graphCode R D.tracked_δ D.enumEqDecision D.tracked_E ≫ programCover R = graphPrincipal R :=
  graphCode_principal R D.graphDecision D.tracked_δ D.enumEqDecision D.tracked_E

/-- **(44.3) for every effective map `F → F`**: `c ⊆ F(I) ⇔ ∃b [I(b) ∧ c ⊆ F(↓b)]`, for every
ideal `I` of finite graphs, in every context. -/
theorem mem_map_iff_principal (F : FObs.{v} R ⟶ FObs.{v} R) {T : RealizabilityObject.{0, v} p}
    (I : T ⟶ FunctionObject.carrier truthRepresentation (modelNumerals.{0, v} p))
    (c : T ⟶ Gr.{v} p) :
    (FunctionObject.pres truthRepresentation (modelNumerals.{0, v} p)).Mem c
        (I ≫ F.map.f.arrow) ↔
      Locally T (fun S e => ∃ b : S ⟶ Gr.{v} p,
        (FunctionObject.pres truthRepresentation (modelNumerals.{0, v} p)).Mem b (e ≫ I) ∧
        (FunctionObject.pres truthRepresentation (modelNumerals.{0, v} p)).Mem (e ≫ c)
          ((b ≫ graphPrincipal R ≫ ptMap' F) ≫ pcArrow p R)) := by
  have k₂ : ptMap' F ≫ pcArrow p R = pcArrow p R ≫ F.map.f.arrow := ObservedDcpo.ptMap'_arrow F
  have hb : ∀ {S : RealizabilityObject.{0, v} p} (b : S ⟶ Gr.{v} p),
      b ≫ (FunctionObject.pres truthRepresentation (modelNumerals.{0, v} p)).basic.arrow ≫
          F.map.f.arrow = (b ≫ graphPrincipal R ≫ ptMap' F) ≫ pcArrow p R := by
    intro S b
    rw [← graphPrincipal_arrow R]
    simp only [Category.assoc, k₂]
  rw [ApproximationPresentation.mem_map_iff_basic F.map]
  exact Iff.of_eq (congrArg (Locally T) (funext fun S => funext fun e => by simp only [hb]))

/-- **The union formula for every effective map `W → W`**: `c ⊆ F(A) ⇔ ∃b [A(b) ∧ c ⊆ F(↓b)]`
over finite subsets `b`, `c`, for every ideal `A` of finite subsets, in every context. -/
theorem mem_map_iff_principal_subsets (F : WObs.{v} R ⟶ WObs.{v} R)
    {T : RealizabilityObject.{0, v} p}
    (I : T ⟶ EnumerableSubsets.carrier truthRepresentation (modelNumerals.{0, v} p))
    (c : T ⟶ (EnumerableSubsets.basis truthRepresentation (modelNumerals.{0, v} p)).carrier) :
    (EnumerableSubsets.pres truthRepresentation (modelNumerals.{0, v} p)).Mem c
        (I ≫ F.map.f.arrow) ↔
      Locally T (fun S e => ∃ b : S ⟶
          (EnumerableSubsets.basis truthRepresentation (modelNumerals.{0, v} p)).carrier,
        (EnumerableSubsets.pres truthRepresentation (modelNumerals.{0, v} p)).Mem b (e ≫ I) ∧
        (EnumerableSubsets.pres truthRepresentation (modelNumerals.{0, v} p)).Mem (e ≫ c)
          ((b ≫ subsetPrincipal R ≫ ptMap' F) ≫ pwArrow R)) := by
  have k₂ : ptMap' F ≫ pwArrow R = pwArrow R ≫ F.map.f.arrow := ObservedDcpo.ptMap'_arrow F
  have hb : ∀ {S : RealizabilityObject.{0, v} p}
      (b : S ⟶ (EnumerableSubsets.basis truthRepresentation (modelNumerals.{0, v} p)).carrier),
      b ≫ (EnumerableSubsets.pres truthRepresentation (modelNumerals.{0, v} p)).basic.arrow ≫
          F.map.f.arrow = (b ≫ subsetPrincipal R ≫ ptMap' F) ≫ pwArrow R := by
    intro S b
    rw [← subsetPrincipal_arrow R]
    simp only [Category.assoc, k₂]
  rw [ApproximationPresentation.mem_map_iff_basic F.map]
  exact Iff.of_eq (congrArg (Locally T) (funext fun S => funext fun e => by simp only [hb]))

/-! ## Theorem 44.2 and Corollary 44.3 with their matrices -/

/-- **(44.2)–(44.3) for the Myhill–Shepherdson extension.** If an effective map `F : F → F`
restricts to `t` on the program cover, `F(q(e)) = q(t(e))`, then
`c ⊆ F(I) ⇔ ∃b [I(b) ∧ M(b, c)]` for every ideal `I`, where `M(b, c) ⇔ c ⊆ φ_{t(j(b))}` is the
matrix (44.2) at the canonical index `j(b)` of the finite graph `b`. -/
theorem myhillShepherdson_mem_iff (D : CodeData.{v} R) {t : ℕ → ℕ} (ht : Tracked p t)
    {F : FObs.{v} R ⟶ FObs.{v} R}
    (hF : programCover R ≫ ptMap' F = numQ (numeralsMap.{v} t ht) ≫ programCover R)
    {T : RealizabilityObject.{0, v} p}
    (I : T ⟶ FunctionObject.carrier truthRepresentation (modelNumerals.{0, v} p))
    (c : T ⟶ Gr.{v} p) :
    (FunctionObject.pres truthRepresentation (modelNumerals.{0, v} p)).Mem c
        (I ≫ F.map.f.arrow) ↔
      Locally T (fun S e => ∃ b : S ⟶ Gr.{v} p,
        (FunctionObject.pres truthRepresentation (modelNumerals.{0, v} p)).Mem b (e ≫ I) ∧
        (FunctionObject.pres truthRepresentation (modelNumerals.{0, v} p)).Mem (e ≫ c)
          ((b ≫ graphCode R D.tracked_δ D.enumEqDecision D.tracked_E ≫
            numQ (numeralsMap.{v} t ht) ≫ programCover R) ≫ pcArrow p R)) := by
  have hb : ∀ {S : RealizabilityObject.{0, v} p} (b : S ⟶ Gr.{v} p),
      b ≫ graphPrincipal R ≫ ptMap' F =
        b ≫ graphCode R D.tracked_δ D.enumEqDecision D.tracked_E ≫
          numQ (numeralsMap.{v} t ht) ≫ programCover R := by
    intro S b
    rw [← graphCode_graphPrincipal R D, Category.assoc, hF]
  rw [mem_map_iff_principal R F]
  exact Iff.of_eq (congrArg (Locally T) (funext fun S => funext fun e => by simp only [hb]))

/-- **Theorem 44.2 with its finite-information matrix.** For a total recursive `t` that is
extensional, the induced operation on partial recursive functions has a unique effective
Scott-continuous extension `F → F`. The extension is given by (44.3) with the matrix (44.2):
`c ⊆ F(I) ⇔ ∃b [I(b) ∧ c ⊆ φ_{t(j(b))}]`, for every ideal `I` of finite graphs. -/
theorem myhillShepherdson_matrix (D : CodeData.{v} R) {t : ℕ → ℕ} (ht : Tracked p t)
    (hext : ∀ e d, ProgEq o e d → ProgEq o (t e) (t d)) :
    ∃! F : FObs.{v} R ⟶ FObs.{v} R,
      programCover R ≫ ptMap' F = numQ (numeralsMap.{v} t ht) ≫ programCover R ∧
      ∀ {T : RealizabilityObject.{0, v} p}
        (I : T ⟶ FunctionObject.carrier truthRepresentation (modelNumerals.{0, v} p))
        (c : T ⟶ Gr.{v} p),
        (FunctionObject.pres truthRepresentation (modelNumerals.{0, v} p)).Mem c
            (I ≫ F.map.f.arrow) ↔
          Locally T (fun S e => ∃ b : S ⟶ Gr.{v} p,
            (FunctionObject.pres truthRepresentation (modelNumerals.{0, v} p)).Mem b (e ≫ I) ∧
            (FunctionObject.pres truthRepresentation (modelNumerals.{0, v} p)).Mem (e ≫ c)
              ((b ≫ graphCode R D.tracked_δ D.enumEqDecision D.tracked_E ≫
                numQ (numeralsMap.{v} t ht) ≫ programCover R) ≫ pcArrow p R)) := by
  obtain ⟨F, hF, hu⟩ := myhillShepherdson R ht hext
  exact ⟨F, ⟨hF, fun I c => myhillShepherdson_mem_iff R D ht hF I c⟩, fun G hG => hu G hG.1⟩

/-- **Corollary 44.3 as stated.** Every tracked operation on indices of c.e. sets that respects
`W_e = W_d` has a unique effective Scott-continuous extension `W → W`. It is given by the union
of its values on the finite subsets of the argument: `c ⊆ F(A) ⇔ ∃b [A(b) ∧ c ⊆ F(↓b)]`, for
every ideal `A` of finite subsets. -/
theorem myhillShepherdson_subsets_union {t : ℕ → ℕ} (ht : Tracked p t)
    (hext : ∀ e d, DomEq o e d → DomEq o (t e) (t d)) :
    ∃! F : WObs.{v} R ⟶ WObs.{v} R,
      subsetsCover R ≫ ptMap' F = numQ (numeralsMap.{v} t ht) ≫ subsetsCover R ∧
      ∀ {T : RealizabilityObject.{0, v} p}
        (I : T ⟶ EnumerableSubsets.carrier truthRepresentation (modelNumerals.{0, v} p))
        (c : T ⟶ (EnumerableSubsets.basis truthRepresentation (modelNumerals.{0, v} p)).carrier),
        (EnumerableSubsets.pres truthRepresentation (modelNumerals.{0, v} p)).Mem c
            (I ≫ F.map.f.arrow) ↔
          Locally T (fun S e => ∃ b : S ⟶
              (EnumerableSubsets.basis truthRepresentation (modelNumerals.{0, v} p)).carrier,
            (EnumerableSubsets.pres truthRepresentation (modelNumerals.{0, v} p)).Mem b
              (e ≫ I) ∧
            (EnumerableSubsets.pres truthRepresentation (modelNumerals.{0, v} p)).Mem (e ≫ c)
              ((b ≫ subsetPrincipal R ≫ ptMap' F) ≫ pwArrow R)) := by
  obtain ⟨F, hF, hu⟩ := myhillShepherdson_subsets R ht hext
  exact ⟨F, ⟨hF, fun I c => mem_map_iff_principal_subsets R F I c⟩, fun G hG => hu G hG.1⟩

end Relative

end EffectiveDomainTheory
