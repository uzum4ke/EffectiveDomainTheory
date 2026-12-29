import EffectiveDomainTheory.RoundedPoints
import EffectiveDomainTheory.SierpinskiDomain
import EffectiveDomainTheory.AlgebraicCompletion
import EffectiveDomainTheory.SetDcpos
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Field.Basic

/-!
# Rounded rational cuts (Example 19.13)

Example 19.13 takes the rationals `Q` with their usual order and `ρ(a, b) ⇔ a < b`. The
argument uses only the following properties. `<` refines `≤` and is compatible with it, and is
irreflexive. The order is total, dense and has no endpoints. `Q` is overt (it has an
effective enumeration) and `<` is `Σ`-classified (it is decidable). `Q` has the point `0`.
`RationalOrder` collects exactly these properties, read internally. Falsity is degeneracy of
the context (`Truth.Degenerate`, `⊥ = ∀r. r`). Totality `a ≤ b ∨ b ≤ a` is the impredicative
disjunction, stated in its elimination form.

From these properties:

* `(Q, <)` is a searchable approximation presentation. Each strict lower ray is an inhabited
  directed lower set, and density gives `ρ = ρ ∘ ρ` (`RationalOrder.isSearchable`).
* Its rounded ideals are the inhabited lower cuts with no greatest element, and the whole of
  `Q` is allowed (`RationalOrder.exists_member_iff_isCut`, `RationalOrder.whole`). Directed joins
  are unions, the basic point at `b` is `(−∞, b)`, and `I = ⋁_{b∈I} (−∞, b)`.
* There are no compact elements (`RationalOrder.compactLocus_eq_falsum`). Since the domain has
  the point `(−∞, 0)`, it is not algebraic in a nondegenerate topos
  (`RationalOrder.not_isAlgebraic`).
* The effective points are the semidecidable inhabited lower cuts, and `δ_a(I)` is the positive
  test that the cut contains `a` (`RationalOrder.exists_point_iff_isCut`,
  `RationalOrder.coordinate_obs`).

The rationals of Set, with `Σ = Ω`, satisfy the hypotheses (`SetModel.rationalOrder`). There
the rational-cut domain is not algebraic (`SetModel.rationalCuts_not_isAlgebraic`).
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality IndexedLogic InternalLogic

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω Γ Δ : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}

/-- A degenerate cover of the context makes the context degenerate. -/
theorem Truth.Degenerate.of_cover {S T : C} (e : S ⟶ T) [IsRegularEpi e]
    (h : Truth.Degenerate ρ S) : Truth.Degenerate ρ T := by
  have hf : (Truth.falsum ρ T).Factors (e ≫ 𝟙 T) := by
    rw [Category.comp_id]
    exact (Truth.holds_falsum ρ e).mpr h
  exact (Truth.holds_falsum ρ (𝟙 T)).mp (holds_of_cover e hf)

/-- Example 19.13: the properties of the rationals `(Q, ≤, <)` that the example uses. -/
structure RationalOrder (ρ : SubobjectRepresentableBy Ω) (σ : Subobject Ω) where
  /-- The rationals with their usual order `≤`. -/
  Q : OmegaCat ρ
  /-- Strict inequality `a < b`, the smaller argument first. -/
  lt : Subobject (Q.carrier ⊗ Q.carrier)
  le_of_lt {Γ : C} {a b : Γ ⟶ Q.carrier} : lt.Factors (lift a b) → Q.relates a b
  lt_of_le_of_lt {Γ : C} {a b c : Γ ⟶ Q.carrier} :
    Q.relates a b → lt.Factors (lift b c) → lt.Factors (lift a c)
  lt_of_lt_of_le {Γ : C} {a b c : Γ ⟶ Q.carrier} :
    lt.Factors (lift a b) → Q.relates b c → lt.Factors (lift a c)
  /-- `¬ (a < a)`. -/
  irrefl {Γ : C} (a : Γ ⟶ Q.carrier) : lt.Factors (lift a a) → Truth.Degenerate ρ Γ
  /-- Totality `a ≤ b ∨ b ≤ a`, in elimination form. -/
  total {Γ : C} (a b : Γ ⟶ Q.carrier) (P : Subobject Γ) :
    (∀ ⦃S : C⦄ (e : S ⟶ Γ), Q.relates (e ≫ a) (e ≫ b) → P.Factors e) →
    (∀ ⦃S : C⦄ (e : S ⟶ Γ), Q.relates (e ≫ b) (e ≫ a) → P.Factors e) → P.Factors (𝟙 Γ)
  /-- There is no least rational. -/
  exists_lt {Γ : C} (b : Γ ⟶ Q.carrier) :
    Locally Γ (fun _ e => ∃ a : _ ⟶ Q.carrier, lt.Factors (lift a (e ≫ b)))
  /-- There is no greatest rational. -/
  exists_gt {Γ : C} (a : Γ ⟶ Q.carrier) :
    Locally Γ (fun _ e => ∃ b : _ ⟶ Q.carrier, lt.Factors (lift (e ≫ a) b))
  /-- Density of the rational order. -/
  dense {Γ : C} {a b : Γ ⟶ Q.carrier} : lt.Factors (lift a b) →
    Locally Γ (fun _ e => ∃ c : _ ⟶ Q.carrier,
      lt.Factors (lift (e ≫ a) c) ∧ lt.Factors (lift c (e ≫ b)))
  /-- The rationals have an effective enumeration, so they are overt. -/
  overt : Overt ρ σ Q.carrier
  /-- Strict inequality is decidable, hence `Σ`-classified. -/
  classified : Admissible ρ σ lt
  /-- The rational `0`. -/
  zero : 𝟙_ C ⟶ Q.carrier

namespace RationalOrder

variable (O : RationalOrder ρ σ)

omit [MonoidalClosed C] in
theorem lt_trans {a b c : Γ ⟶ O.Q.carrier} (h : O.lt.Factors (lift a b))
    (h' : O.lt.Factors (lift b c)) : O.lt.Factors (lift a c) :=
  O.lt_of_le_of_lt (O.le_of_lt h) h'

omit [MonoidalClosed C] in
/-- Two members of a lower family have an upper bound in it: the larger of the two. -/
theorem upperBound {J : C} (F : Subobject (O.Q.carrier ⊗ J)) {j : Γ ⟶ J}
    {a b : Γ ⟶ O.Q.carrier} (ha : Family.Holds F a j) (hb : Family.Holds F b j) :
    Locally Γ (fun _ e => ∃ c : _ ⟶ O.Q.carrier, Family.Holds F c (e ≫ j) ∧
      O.Q.relates (e ≫ a) c ∧ O.Q.relates (e ≫ b) c) := by
  let G : Subobject (O.Q.carrier ⊗ Γ) :=
    pull (lift (fst _ _) (snd _ _ ≫ j)) F ⊓
      (pull (lift (snd _ _ ≫ a) (fst _ _)) O.Q.matrix ⊓
        pull (lift (snd _ _ ≫ b) (fst _ _)) O.Q.matrix)
  have hG : ∀ {S : C} (c : S ⟶ O.Q.carrier) (e : S ⟶ Γ), G.Factors (lift c e) ↔
      Family.Holds F c (e ≫ j) ∧ O.Q.relates (e ≫ a) c ∧ O.Q.relates (e ≫ b) c := by
    intro S c e
    simp only [G, holds_inf, holds_pull, comp_lift, lift_fst, lift_snd_assoc]
  have hP := O.total a b (existsOn O.Q.carrier G)
    (fun S e hab => (holds_existsOn ..).mpr (Locally.here ⟨e ≫ b, (hG ..).mpr (by
      simpa only [Category.id_comp] using
        And.intro (Family.reindex e hb) (And.intro hab (O.Q.refl (e ≫ b))))⟩))
    (fun S e hba => (holds_existsOn ..).mpr (Locally.here ⟨e ≫ a, (hG ..).mpr (by
      simpa only [Category.id_comp] using
        And.intro (Family.reindex e ha) (And.intro (O.Q.refl (e ≫ a)) hba))⟩))
  exact ((holds_existsOn ..).mp hP).map fun S e ⟨c, hc⟩ => ⟨c, (hG c e).mp (by
    simpa only [Category.comp_id] using hc)⟩

/-! ## The presentation -/

omit [MonoidalClosed C] in
/-- Example 19.13: each strict lower ray `(−∞, b)` is an inhabited directed lower set. -/
theorem ray_isIdeal : Ideal.IsIdeal O.Q O.lt where
  lower _ _ _ hab hb := O.lt_of_le_of_lt hab hb
  inhabited j := O.exists_lt j
  directed _ _ _ ha hb := O.upperBound O.lt ha hb

/-- `b ↦ (−∞, b)`. -/
def ray : O.Q ⟶ Ideal.obj O.Q :=
  OmegaFunctor.ofArrow (Ideal.encode O.Q O.lt O.ray_isIdeal) (by
    intro T b b' hbb'
    apply (Ideal.relates_iff ..).mpr
    intro V e a ha
    simp only [← Category.assoc e, Ideal.mem_encode] at ha ⊢
    exact O.lt_of_lt_of_le ha (O.Q.reindex e hbb'))

@[simp] theorem mem_ray (a b : Γ ⟶ O.Q.carrier) :
    Ideal.Mem O.Q a (b ≫ O.ray.arrow) ↔ O.lt.Factors (lift a b) :=
  Ideal.mem_encode O.Q O.lt O.ray_isIdeal a b

theorem ray_le_yoneda : O.ray ≤ Ideal.yoneda O.Q := by
  intro T b
  apply (Ideal.relates_iff ..).mpr
  intro V e a ha
  rw [← Category.assoc, mem_ray] at ha
  rw [← Category.assoc, Ideal.mem_yoneda]
  exact O.le_of_lt ha

/-- Example 19.13: density of the rational order gives `ρ = ρ ∘ ρ`. -/
theorem ray_idempotent : O.ray ≫ Ideal.extend O.ray = O.ray := by
  apply OmegaFunctor.ext
  apply Ideal.ext O.Q
  intro T b a
  change Ideal.Mem O.Q a (b ≫ O.ray.arrow ≫ (Ideal.extend O.ray).arrow) ↔ _
  rw [← Category.assoc, Ideal.mem_extend, mem_ray]
  constructor
  · rintro ⟨V, d, hd, c, hc, hac⟩
    rw [← Category.assoc, mem_ray] at hc
    rw [mem_ray] at hac
    exact holds_of_cover d (by rw [comp_lift]; exact O.lt_trans hac hc)
  · intro hab
    refine (O.dense hab).map fun V d ⟨c, hac, hcb⟩ => ⟨c, ?_, ?_⟩
    · rw [← Category.assoc, mem_ray]
      exact hcb
    · rw [mem_ray]
      exact hac

/-- Example 19.13: the approximation presentation `(Q, <)`. -/
abbrev presentation : ApproximationPresentation ρ where
  B := O.Q
  r := O.ray
  le_yoneda := O.ray_le_yoneda
  idempotent := O.ray_idempotent

/-- `ρ(a, b) ⇔ a < b`. -/
theorem approx_iff (a b : Γ ⟶ O.Q.carrier) :
    O.presentation.Approx a b ↔ O.lt.Factors (lift a b) :=
  O.mem_ray a b

theorem presentation_relation : O.presentation.relation = O.lt :=
  Matrix.eq_of_pairs fun _ a b =>
    (ApproximationPresentation.relation_holds _ a b).trans (O.approx_iff a b)

/-- **Example 19.13.** `(Q, <)` is a searchable approximation presentation. -/
theorem isSearchable : O.presentation.IsSearchable σ where
  overt := O.overt
  classified := by
    rw [presentation_relation]
    exact O.classified

/-! ## Rounded ideals are lower cuts -/

/-- A family of inhabited lower cuts with no greatest element. -/
structure IsCut {J : C} (F : Subobject (O.Q.carrier ⊗ J)) : Prop where
  inhabited {T : C} (j : T ⟶ J) :
    Locally T (fun _ e => ∃ a : _ ⟶ O.Q.carrier, Family.Holds F a (e ≫ j))
  lower {T : C} (j : T ⟶ J) {a b : T ⟶ O.Q.carrier} :
    O.Q.relates a b → Family.Holds F b j → Family.Holds F a j
  noGreatest {T : C} (j : T ⟶ J) {a : T ⟶ O.Q.carrier} : Family.Holds F a j →
    Locally T (fun _ e => ∃ b : _ ⟶ O.Q.carrier,
      Family.Holds F b (e ≫ j) ∧ O.lt.Factors (lift (e ≫ a) b))

variable {O}

omit [MonoidalClosed C] in
/-- An inhabited lower cut is directed, by totality. -/
theorem IsCut.isIdeal {J : C} {F : Subobject (O.Q.carrier ⊗ J)} (h : O.IsCut F) :
    Ideal.IsIdeal O.Q F where
  lower := h.lower
  inhabited := h.inhabited
  directed _ _ _ ha hb := O.upperBound F ha hb

variable (O)

/-- The membership family of a rounded ideal is a cut. -/
theorem isCut_memberFamily (I : Γ ⟶ O.presentation.rounded.carrier) :
    O.IsCut (O.presentation.memberFamily I) where
  inhabited j := (Ideal.isIdeal O.Q (I ≫ O.presentation.locus.arrow)).inhabited j
  lower j _ _ hab hb := (Ideal.isIdeal O.Q (I ≫ O.presentation.locus.arrow)).lower j hab hb
  noGreatest j a ha := by
    rw [ApproximationPresentation.holds_memberFamily] at ha
    refine ((O.presentation.mem_iff_rounded _ a).mp ha).map fun V e ⟨b, hb, hab⟩ =>
      ⟨b, ?_, (O.approx_iff ..).mp hab⟩
    rw [ApproximationPresentation.holds_memberFamily, Category.assoc]
    exact hb

/-- The code of a cut is a rounded ideal. -/
theorem factors_locus_of_isCut {F : Subobject (O.Q.carrier ⊗ Γ)} (h : O.IsCut F) :
    O.presentation.locus.Factors (Ideal.encode O.Q F h.isIdeal) := by
  apply (O.presentation.factors_locus_iff_rounded _).mpr
  intro T e a ha
  rw [Ideal.mem_encode] at ha
  refine (h.noGreatest e ha).map fun V d ⟨b, hb, hab⟩ => ⟨b, ?_, (O.approx_iff ..).mpr hab⟩
  rw [← Category.assoc, Ideal.mem_encode]
  exact hb

/-- The rounded ideal of a cut. -/
def ofCut {F : Subobject (O.Q.carrier ⊗ Γ)} (h : O.IsCut F) : Γ ⟶ O.presentation.rounded.carrier :=
  O.presentation.locus.factorThru _ (O.factors_locus_of_isCut h)

theorem mem_ofCut {F : Subobject (O.Q.carrier ⊗ Γ)} (h : O.IsCut F) (a : Δ ⟶ O.Q.carrier)
    (e : Δ ⟶ Γ) : O.presentation.Mem a (e ≫ O.ofCut h) ↔ Family.Holds F a e := by
  change Ideal.Mem O.Q a ((e ≫ O.ofCut h) ≫ O.presentation.locus.arrow) ↔ _
  rw [Category.assoc, ofCut, Subobject.factorThru_arrow, Ideal.mem_encode]

/-- **Example 19.13.** The rounded ideals are exactly the inhabited lower cuts with no greatest
element: a family on `Q` is the membership of a rounded ideal exactly when it is such a cut. -/
theorem exists_member_iff_isCut (F : Subobject (O.Q.carrier ⊗ Γ)) :
    (∃ I : Γ ⟶ O.presentation.rounded.carrier, O.presentation.memberFamily I = F) ↔ O.IsCut F := by
  constructor
  · rintro ⟨I, rfl⟩
    exact O.isCut_memberFamily I
  · intro h
    refine ⟨O.ofCut h, Matrix.eq_of_pairs fun _ a e => ?_⟩
    change Family.Holds _ a e ↔ Family.Holds F a e
    rw [ApproximationPresentation.holds_memberFamily, mem_ofCut]

omit [MonoidalClosed C] in
/-- The whole of `Q` is a cut. -/
theorem isCut_top : O.IsCut (⊤ : Subobject (O.Q.carrier ⊗ 𝟙_ C)) where
  inhabited _ := Locally.here ⟨toUnit _ ≫ O.zero, holds_top _⟩
  lower _ _ _ _ _ := holds_top _
  noGreatest _ a _ := (O.exists_gt a).map fun _ _ ⟨b, hab⟩ => ⟨b, holds_top _, hab⟩

/-- Example 19.13: the whole of `Q` is allowed as a rounded ideal. -/
def whole : 𝟙_ C ⟶ O.presentation.rounded.carrier := O.ofCut O.isCut_top

@[simp] theorem mem_whole (a : Γ ⟶ O.Q.carrier) (e : Γ ⟶ 𝟙_ C) :
    O.presentation.Mem a (e ≫ O.whole) :=
  (O.mem_ofCut O.isCut_top a e).mpr (holds_top _)

/-- Example 19.13: the basic point at `b` is `(−∞, b)`. -/
@[simp] theorem mem_basic (a b : Γ ⟶ O.Q.carrier) :
    O.presentation.Mem a (b ≫ O.presentation.basic.arrow) ↔ O.lt.Factors (lift a b) :=
  (O.presentation.mem_basic a b).trans (O.approx_iff a b)

/-- Example 19.13: directed joins are unions. -/
theorem mem_sup (K : Γ ⟶ (Ideal.obj O.presentation.rounded).carrier) (b : Γ ⟶ O.Q.carrier) :
    O.presentation.Mem b (K ≫ O.presentation.sup.arrow) ↔ Locally Γ (fun T e =>
      ∃ I : T ⟶ O.presentation.rounded.carrier,
        Ideal.Mem O.presentation.rounded I (e ≫ K) ∧ O.presentation.Mem (e ≫ b) I) :=
  O.presentation.mem_sup K b

/-- Example 19.13: every rounded cut is `I = ⋁_{b∈I} (−∞, b)`. -/
theorem reconstruct (I : Γ ⟶ O.presentation.rounded.carrier) :
    I ≫ (O.presentation.incl ≫ Ideal.completionFunctor.map O.presentation.basic ≫
      O.presentation.sup).arrow = I :=
  O.presentation.reconstruct_apply I

/-! ## No compact elements -/

/-- Example 19.13: compactness of `I` applied to `I = ⋁_{b∈I} (−∞, b)` gives `b ∈ I` with
`I ⊆ (−∞, b)`, contradicting `b ≮ b`. -/
theorem compact_degenerate (I : Γ ⟶ O.presentation.rounded.carrier)
    (h : (Ideal.compactLocus O.presentation.completion).Factors I) : Truth.Degenerate ρ Γ := by
  have hJ : (I ≫ (O.presentation.incl ≫
      Ideal.completionFunctor.map O.presentation.basic).arrow) ≫ O.presentation.sup.arrow = I := by
    conv_rhs => rw [← O.reconstruct I]
    simp only [OmegaFunctor.arrow_comp, Category.assoc]
  have hm := (Ideal.wayBelow_iff O.presentation.completion I I).mp
    ((Ideal.compact_iff O.presentation.completion I).mp h) (𝟙 Γ)
    (I ≫ (O.presentation.incl ≫ Ideal.completionFunctor.map O.presentation.basic).arrow) (by
      rw [Category.id_comp]
      change O.presentation.rounded.relates I (_ ≫ O.presentation.sup.arrow)
      rw [hJ]
      exact O.presentation.rounded.refl I)
  rw [Category.id_comp] at hm
  have hm' : Ideal.Mem O.presentation.rounded I ((I ≫ O.presentation.incl.arrow) ≫
      (Ideal.completionFunctor.map O.presentation.basic).arrow) := by
    simpa only [OmegaFunctor.arrow_comp, Category.assoc] using hm
  obtain ⟨V, e, he, b, hb, hIb⟩ := (Ideal.mem_lowerImage ..).mp hm'
  have hbI : O.presentation.Mem b (e ≫ I) := by
    change Ideal.Mem O.Q b ((e ≫ I) ≫ O.presentation.locus.arrow)
    rw [Category.assoc]
    exact hb
  have hbb := (O.presentation.rounded_relates _ _).mp hIb (𝟙 V) b
    (by rw [Category.id_comp]; exact hbI)
  rw [Category.id_comp, O.mem_basic] at hbb
  exact Truth.Degenerate.of_cover e (O.irrefl b hbb)

/-- **Example 19.13.** There are no compact elements: the compact locus is `⊥ = ∀r. r`. -/
theorem compactLocus_eq_falsum :
    Ideal.compactLocus O.presentation.completion = Truth.falsum ρ _ := by
  apply le_antisymm
  · exact le_iff_holds.mpr fun _ I h => (Truth.holds_falsum ρ I).mpr (O.compact_degenerate I h)
  · exact le_iff_holds.mpr fun _ I h => ((Truth.holds_falsum ρ I).mp h).factors _ I

/-- The point `(−∞, 0)`. -/
def zeroPoint : 𝟙_ C ⟶ O.presentation.rounded.carrier := O.zero ≫ O.presentation.basic.arrow

/-- **Example 19.13.** Since the domain has the point `(−∞, 0)`, it is not algebraic unless the
topos is degenerate. -/
theorem not_isAlgebraic (hnd : ¬ Truth.Degenerate ρ (𝟙_ C)) :
    ¬ Ideal.IsAlgebraic O.presentation.completion := by
  intro h
  obtain ⟨V, e, he, k, -⟩ := h.ideal.inhabited O.zeroPoint
  have hk : (Ideal.compactLocus O.presentation.completion).Factors
      (k ≫ (Ideal.compactInclusion O.presentation.completion).arrow) :=
    Subobject.factors_comp_arrow k
  exact hnd (Truth.Degenerate.of_cover e (O.compact_degenerate _ hk))

/-- **Example 19.13.** The rounded rational-cut domain is continuous and searchable, and has no
compact elements. -/
theorem continuous_isSearchable_compactLocus :
    Ideal.IsContinuous O.presentation.completion ∧ O.presentation.IsSearchable σ ∧
      Ideal.compactLocus O.presentation.completion = Truth.falsum ρ _ :=
  ⟨O.presentation.continuous, O.isSearchable, O.compactLocus_eq_falsum⟩

/-- Example 19.13 as an effective continuous dcpo (Lemma 19.8). -/
abbrev effective (hD : IsDominance ρ σ) : ContinuousEffectiveDcpo ρ σ :=
  O.presentation.effectiveContinuous hD

/-! ## Effective points -/

/-- Example 19.13, by Theorem 19.10: a rounded cut is an effective point exactly when its
membership is semidecidable. -/
theorem factors_points_iff (hD : IsDominance ρ σ) (I : Γ ⟶ O.presentation.rounded.carrier) :
    (Points.points σ O.presentation.rounded (O.presentation.obs σ)).Factors I ↔
      Admissible ρ σ (O.presentation.memberFamily I) := by
  rw [O.presentation.points_eq hD O.isSearchable, O.presentation.factors_sigmaRounded_iff]

/-- **Example 19.13.** The effective points are exactly the semidecidable inhabited lower cuts. -/
theorem exists_point_iff_isCut (hD : IsDominance ρ σ) (F : Subobject (O.Q.carrier ⊗ Γ)) :
    (∃ I : Γ ⟶ O.presentation.rounded.carrier,
        (Points.points σ O.presentation.rounded (O.presentation.obs σ)).Factors I ∧
          O.presentation.memberFamily I = F) ↔
      O.IsCut F ∧ Admissible ρ σ F := by
  constructor
  · rintro ⟨I, hI, rfl⟩
    exact ⟨O.isCut_memberFamily I, (O.factors_points_iff hD I).mp hI⟩
  · rintro ⟨h, hF⟩
    obtain ⟨I, hI⟩ := (O.exists_member_iff_isCut F).mpr h
    exact ⟨I, (O.factors_points_iff hD I).mpr (hI ▸ hF), hI⟩

/-- **Example 19.13.** `δ_a(I)` is the positive test that the cut contains `a`: it is a specified
observation, uniformly in `a`. -/
theorem coordinate_obs (a : Γ ⟶ O.Q.carrier) :
    (O.presentation.obs σ).Factors (a ≫ O.presentation.coordinate) ∧
      ∀ I : Γ ⟶ O.presentation.rounded.carrier,
        (Upper.Mem O.presentation.rounded I (a ≫ O.presentation.coordinate) ↔
          O.presentation.Mem a I) :=
  ⟨O.presentation.coordinate_mem_obs_at O.isSearchable a,
    fun I => O.presentation.mem_coordinate a I⟩

end RationalOrder

/-! ## The rationals of Set -/

namespace SetModel

/-- In Set the terminal context is not degenerate. -/
theorem not_degenerate : ¬ Truth.Degenerate truthRepresentation.{u} (𝟙_ (Type u)) := fun h =>
  (holds_iff _).mp (h (𝟙 _) (TypeCat.ofHom fun _ => ULift.up False)) PUnit.unit

/-- Strict inequality of the rationals, as a subobject of `ℚ × ℚ`. -/
abbrev ratLt : Subobject (ℚ ⊗ ℚ) := classified (X := ℚ ⊗ ℚ) fun p : ℚ × ℚ => p.1 < p.2

theorem ratLt_iff {Γ : Type} (a b : Γ ⟶ ℚ) : ratLt.Factors (lift a b) ↔ ∀ γ, a γ < b γ := by
  rw [factors_classified]
  exact Iff.rfl

/-- **Example 19.13** in Set: the rationals with `Σ = Ω` satisfy the hypotheses. -/
def rationalOrder : RationalOrder truthRepresentation.{0} sigma.{0} where
  Q := ofOrder ℚ
  lt := ratLt
  le_of_lt h := (ofOrder_relates _ _).mpr fun γ => le_of_lt ((ratLt_iff _ _).mp h γ)
  lt_of_le_of_lt h h' := (ratLt_iff _ _).mpr fun γ =>
    lt_of_le_of_lt ((ofOrder_relates _ _).mp h γ) ((ratLt_iff _ _).mp h' γ)
  lt_of_lt_of_le h h' := (ratLt_iff _ _).mpr fun γ =>
    lt_of_lt_of_le ((ratLt_iff _ _).mp h γ) ((ofOrder_relates _ _).mp h' γ)
  irrefl a h _ e _ := (holds_iff _).mpr fun s => absurd ((ratLt_iff _ _).mp h (e s)) (lt_irrefl _)
  total a b P h₁ h₂ := by
    apply (factors_iff_points P (𝟙 _)).mpr
    intro γ
    rcases le_total (a γ) (b γ) with hab | hba
    · exact h₁ (point γ) ((ofOrder_relates _ _).mpr fun _ => hab)
    · exact h₂ (point γ) ((ofOrder_relates _ _).mpr fun _ => hba)
  exists_lt b := Locally.here ⟨TypeCat.ofHom fun γ => b γ - 1,
    (ratLt_iff _ _).mpr fun γ => sub_one_lt (b γ)⟩
  exists_gt a := Locally.here ⟨TypeCat.ofHom fun γ => a γ + 1,
    (ratLt_iff _ _).mpr fun γ => lt_add_one (a γ)⟩
  dense {_ a b} h := Locally.here ⟨TypeCat.ofHom fun γ => (a γ + b γ) / 2,
    (ratLt_iff _ _).mpr fun γ => left_lt_add_div_two.mpr ((ratLt_iff _ _).mp h γ),
    (ratLt_iff _ _).mpr fun γ => add_div_two_lt_right.mpr ((ratLt_iff _ _).mp h γ)⟩
  overt := overt ℚ
  classified := by
    rw [sigma_eq_top]
    exact admissible_all _ _
  zero := point 0

/-- Example 19.13 in Set: the rational-cut domain is not algebraic. -/
theorem rationalCuts_not_isAlgebraic :
    ¬ Ideal.IsAlgebraic rationalOrder.presentation.completion :=
  rationalOrder.not_isAlgebraic not_degenerate

end SetModel

end EffectiveDomainTheory
