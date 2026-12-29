import EffectiveDomainTheory.PartialFunctions.LawvereFixedPoints

/-!
# Countable objects and countable families (§35.2)

A subobject `I ⊆ B` is **countable** when internally there is a map `e : N → 1 + B` whose
non-dummy values have image exactly `I`. This is a property of `I`, not a selected enumeration.

* `NumeralObject.exists_section`: an enumeration `ν : N ↠ X` of an object with decidable equality
  has a section, by least-index search. In particular there is a pairing `N × N → N` which is a
  section of the diagonal walk (`NumeralObject.pair`, `NumeralObject.pair_walk`).
* `ModelPrinciples.exists_decidable_family_of_cover`: a `Σ`-family indexed by such an `X` is
  locally `P(x) ⇔ ∃k. D(k, x)` for one decidable family `D`.
* `NumeralObject.Enumerates`: `e : N × Γ → 1 + B` enumerates the family `I ⊆ B × Γ`;
  `NumeralObject.IsCountableFamily`: `I` is countable, in the context `Γ`;
  `NumeralObject.IsCountable`: the object `B` is countable. All are stable under substitution.
* `NumeralObject.isCountable_of_cover`: an object enumerated by `N ↠ B` is countable; a countable
  object with a point is enumerated without dummy values, in a context which covers the terminal
  object (`NumeralObject.IsCountable.exists_enumeration`).
* `NumeralObject.Enumerates.admissible`: a countable family in an object with decidable equality is
  `Σ`-classified, by overtness of `N`.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality IndexedLogic InternalLogic FunctionValue

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}
variable {B S T X Y Z Γ Δ : C}

/-! ## Decidable equality -/

/-- Decidable equality, as a statement about the truth value of `a = b`. -/
theorem isDecidable_graph_iff : Truth.IsDecidable ρ (graph (𝟙 X)) ↔
    ∀ ⦃T : C⦄ (a b : T ⟶ X),
      (Truth.decidable ρ).Factors (lift a b ≫ Truth.name ρ (graph (𝟙 X))) := by
  have h := Truth.decidable_iff_isDecidable (ρ := ρ) (Truth.name ρ (graph (𝟙 X)))
  rw [Truth.homEquiv_name] at h
  rw [← h]
  refine ⟨fun k T a b => holds_precomp k _, fun k => ?_⟩
  have k := k (fst X X) (snd X X)
  rwa [lift_fst_snd, Category.id_comp] at k

/-- A preorder which is separated and decidable has decidable equality. -/
theorem isDecidable_graph_of_order {P : OmegaCat ρ} (sep : P.IsSeparated)
    (h : Truth.IsDecidable ρ P.matrix) : Truth.IsDecidable ρ (graph (𝟙 P.carrier)) := by
  have e : graph (𝟙 P.carrier) = P.matrix ⊓ pull (lift (snd _ _) (fst _ _)) P.matrix :=
    Matrix.eq_of_pairs fun T x y => by
      rw [factors_graph_id, holds_inf, holds_pull, comp_lift, lift_fst, lift_snd]
      refine ⟨?_, fun k => sep k.1 k.2⟩
      rintro rfl
      exact ⟨P.refl x, P.refl x⟩
  rw [e]
  exact h.inf (h.pull _)

namespace NumeralObject

variable (𝒩 : NumeralObject C)

/-! ## Sections of enumerations -/

/-- **An enumeration of an object with decidable equality has a section**: take the least index. -/
theorem exists_section (ν : 𝒩.N ⟶ X) [IsRegularEpi ν]
    (hX : Truth.IsDecidable ρ (graph (𝟙 X))) : ∃ s : X ⟶ 𝒩.N, s ≫ ν = 𝟙 X := by
  let P : Subobject (𝒩.N ⊗ X) := pull (ν ▷ X) (graph (𝟙 X))
  have hP : ∀ {T : C} (n : T ⟶ 𝒩.N) (x : T ⟶ X), P.Factors (lift n x) ↔ n ≫ ν = x := by
    intro T n x
    rw [holds_pull, lift_whiskerRight, factors_graph_id]
  have h : existsOn 𝒩.N P = ⊤ := eq_of_holds fun T x => by
    simp only [holds_existsOn, hP, holds_top, iff_true]
    exact (isRegularEpi_iff_locally ν).mp inferInstance x
  refine ⟨least (hX.pull (ν ▷ X)) h, ?_⟩
  have k := (hP _ _).mp (least_spec (hX.pull (ν ▷ X)) h (𝟙 X))
  rwa [Category.id_comp] at k

/-- The walk along the diagonals is a regular epimorphism. -/
theorem isRegularEpi_walk (ρ : SubobjectRepresentableBy Ω) : IsRegularEpi 𝒩.walk :=
  (isRegularEpi_iff_locally _).mpr fun _ p => 𝒩.walk_surjective ρ p

theorem isDecidable_eqPair : Truth.IsDecidable ρ (graph (𝟙 (𝒩.N ⊗ 𝒩.N))) :=
  isDecidable_graph_iff.mpr (FiniteGraph.decidable_eqPair 𝒩)

private theorem exists_pair (ρ : SubobjectRepresentableBy Ω) :
    ∃ s : 𝒩.N ⊗ 𝒩.N ⟶ 𝒩.N, s ≫ 𝒩.walk = 𝟙 _ :=
  have := 𝒩.isRegularEpi_walk ρ
  𝒩.exists_section 𝒩.walk (𝒩.isDecidable_eqPair (ρ := ρ))

/-- A pairing function: the first stage at which the walk reaches a pair. -/
def pair (ρ : SubobjectRepresentableBy Ω) : 𝒩.N ⊗ 𝒩.N ⟶ 𝒩.N := (𝒩.exists_pair ρ).choose

@[reassoc (attr := simp)]
theorem pair_walk (ρ : SubobjectRepresentableBy Ω) : 𝒩.pair ρ ≫ 𝒩.walk = 𝟙 _ :=
  (𝒩.exists_pair ρ).choose_spec

end NumeralObject

namespace ModelPrinciples

variable {𝒩 : NumeralObject C} (hM : ModelPrinciples ρ σ 𝒩)
include hM

/-- A `Σ`-family indexed by an object which `N` enumerates is locally given by one decidable
family of sequences. -/
theorem exists_decidable_family_of_cover (ν : 𝒩.N ⟶ X) [IsRegularEpi ν]
    (hX : Truth.IsDecidable ρ (graph (𝟙 X))) {P : Subobject (X ⊗ Γ)} (hP : Admissible ρ σ P) :
    Locally Γ (fun S q => ∃ D : Subobject (𝒩.N ⊗ (X ⊗ S)), Truth.IsDecidable ρ D ∧
      pull (X ◁ q) P = existsOn 𝒩.N D) := by
  obtain ⟨s, hs⟩ := 𝒩.exists_section ν hX
  refine (hM.exists_decidable_family (admissible_pullback ρ σ (ν ▷ Γ) hP)).map
    fun S q ⟨D, hD, h⟩ => ⟨pull (𝒩.N ◁ (s ▷ S)) D, hD.pull _, ?_⟩
  rw [← existsOn_substitute, ← h]
  refine Matrix.eq_of_pairs fun T x t => ?_
  simp only [holds_pull, lift_whiskerLeft, lift_whiskerRight, Category.assoc, hs,
    Category.comp_id]

end ModelPrinciples

/-! ## Enumerations with values in `1 + B` -/

namespace NumeralObject

variable (𝒩 : NumeralObject C) [HasFiniteCoproducts C]

variable {𝒩} in
/-- The non-dummy values of `e : N × Γ → 1 + B` are exactly the members of the family `I`:
`I(b, γ) ⇔ ∃n. e(n, γ) = inr(b)`. -/
def Enumerates (e : 𝒩.N ⊗ Γ ⟶ 𝟙_ C ⨿ B) (I : Subobject (B ⊗ Γ)) : Prop :=
  ∀ ⦃T : C⦄ (b : T ⟶ B) (γ : T ⟶ Γ), I.Factors (lift b γ) ↔ Locally T (fun S d =>
    ∃ n : S ⟶ 𝒩.N, lift n (d ≫ γ) ≫ e = (d ≫ b) ≫ coprod.inr)

/-- The family `I ⊆ B × Γ` is **countable**: internally there is an enumeration. -/
def IsCountableFamily (I : Subobject (B ⊗ Γ)) : Prop :=
  Locally Γ (fun S q => ∃ e : 𝒩.N ⊗ S ⟶ 𝟙_ C ⨿ B, Enumerates e (pull (B ◁ q) I))

/-- The object `B` is countable. -/
def IsCountable (B : C) : Prop := 𝒩.IsCountableFamily (⊤ : Subobject (B ⊗ 𝟙_ C))

variable {𝒩}

omit [MonoidalClosed C] in
theorem Enumerates.substitute {e : 𝒩.N ⊗ Γ ⟶ 𝟙_ C ⨿ B} {I : Subobject (B ⊗ Γ)}
    (h : Enumerates e I) (f : Δ ⟶ Γ) : Enumerates (𝒩.N ◁ f ≫ e) (pull (B ◁ f) I) :=
  fun T b γ => by
    rw [holds_pull, lift_whiskerLeft, h]
    simp only [← Category.assoc, lift_whiskerLeft]

omit [Regular C] [MonoidalClosed C] in
/-- The enumerated family is determined by the enumeration. -/
theorem Enumerates.unique {e : 𝒩.N ⊗ Γ ⟶ 𝟙_ C ⨿ B} {I J : Subobject (B ⊗ Γ)}
    (hI : Enumerates e I) (hJ : Enumerates e J) : I = J :=
  Matrix.eq_of_pairs fun _ b γ => (hI b γ).trans (hJ b γ).symm

omit [MonoidalClosed C] in
/-- An emitted value is a member. -/
theorem Enumerates.mem {e : 𝒩.N ⊗ Γ ⟶ 𝟙_ C ⨿ B} {I : Subobject (B ⊗ Γ)} (h : Enumerates e I)
    {n : T ⟶ 𝒩.N} {γ : T ⟶ Γ} {b : T ⟶ B} (hb : lift n γ ≫ e = b ≫ coprod.inr) :
    I.Factors (lift b γ) :=
  (h b γ).mpr (Locally.here ⟨n, by rw [Category.id_comp, Category.id_comp, hb]⟩)

omit [MonoidalClosed C] in
/-- Countability is stable under substitution. -/
theorem IsCountableFamily.substitute {I : Subobject (B ⊗ Γ)} (h : 𝒩.IsCountableFamily I)
    (f : Δ ⟶ Γ) : 𝒩.IsCountableFamily (pull (B ◁ f) I) := by
  obtain ⟨S, q, hq, e, he⟩ := h
  refine ⟨pullback q f, pullback.snd q f, inferInstance, 𝒩.N ◁ pullback.fst q f ≫ e, ?_⟩
  have k := he.substitute (pullback.fst q f)
  have hI : pull (B ◁ pullback.fst q f) (pull (B ◁ q) I) =
      pull (B ◁ pullback.snd q f) (pull (B ◁ f) I) := Matrix.eq_of_pairs fun T b t => by
    simp only [holds_pull, lift_whiskerLeft, Category.assoc, pullback.condition]
  rwa [hI] at k

omit [MonoidalClosed C] in
/-- Countability is an existential property, so it descends along a cover of the context. -/
theorem IsCountableFamily.of_cover {I : Subobject (B ⊗ Γ)} (q : Δ ⟶ Γ) [IsRegularEpi q]
    (h : 𝒩.IsCountableFamily (pull (B ◁ q) I)) : 𝒩.IsCountableFamily I := by
  obtain ⟨S, p, hp, e, he⟩ := h
  refine ⟨S, p ≫ q, inferInstance, e, ?_⟩
  have hI : pull (B ◁ p) (pull (B ◁ q) I) = pull (B ◁ (p ≫ q)) I :=
    Matrix.eq_of_pairs fun T b t => by simp only [holds_pull, lift_whiskerLeft, Category.assoc]
  rwa [hI] at he

omit [MonoidalClosed C] in
/-- A countable object is countable in every context. -/
theorem IsCountable.family (h : 𝒩.IsCountable B) (Γ : C) :
    𝒩.IsCountableFamily (⊤ : Subobject (B ⊗ Γ)) := by
  have k := IsCountableFamily.substitute h (toUnit Γ)
  have e : pull (B ◁ toUnit Γ) (⊤ : Subobject (B ⊗ 𝟙_ C)) = ⊤ := Subobject.pullback_top _
  rwa [e] at k

omit [MonoidalClosed C] in
/-- An object which `N` enumerates is countable. -/
theorem isCountable_of_cover [Mono (coprod.inr : B ⟶ 𝟙_ C ⨿ B)] (ν : 𝒩.N ⟶ B)
    [IsRegularEpi ν] : 𝒩.IsCountable B :=
  Locally.here ⟨fst _ _ ≫ ν ≫ coprod.inr, fun T b γ => by
    simp only [holds_pull, holds_top, true_iff]
    refine ((isRegularEpi_iff_locally ν).mp inferInstance b).map fun S d ⟨n, hn⟩ => ⟨n, ?_⟩
    rw [lift_fst_assoc, ← Category.assoc, hn]⟩

omit [MonoidalClosed C] in
/-- **A countable object with a point** is enumerated without dummy values, in a context which
covers the terminal object: send the dummy to the point. -/
theorem IsCountable.exists_enumeration (h : 𝒩.IsCountable B) (b₀ : 𝟙_ C ⟶ B) :
    ∃ (A : C) (_ : IsRegularEpi (toUnit A)) (e : 𝒩.N ⊗ A ⟶ B), ∀ ⦃T : C⦄ (b : T ⟶ B) (a : T ⟶ A),
      Locally T (fun S d => ∃ n : S ⟶ 𝒩.N, lift n (d ≫ a) ≫ e = d ≫ b) := by
  obtain ⟨A, q, hq, e, he⟩ := h
  obtain rfl : q = toUnit A := toUnit_unique _ _
  refine ⟨A, hq, e ≫ coprod.desc b₀ (𝟙 B), fun T b a => ?_⟩
  refine ((he b a).mp ?_).map fun S d ⟨n, hn⟩ => ⟨n, ?_⟩
  · rw [holds_pull]
    exact holds_top _
  · rw [← Category.assoc, hn, Category.assoc, coprod.inr_desc, Category.comp_id]

/-- **A countable family in an object with decidable equality is `Σ`-classified**: the predicate
`e(n) = inr(b)` is decidable, and `N` is overt. -/
theorem Enumerates.admissible (hM : ModelPrinciples ρ σ 𝒩)
    (hB : Truth.IsDecidable ρ (graph (𝟙 B))) {e : 𝒩.N ⊗ Γ ⟶ 𝟙_ C ⨿ B} {I : Subobject (B ⊗ Γ)}
    (h : Enumerates e I) : Admissible ρ σ I := by
  have hU := FiniteSums.coprod_isDisjointUnion ρ (𝟙_ C) B
  have := hU.mono_right
  -- the characteristic map of `{b}` on `1 + B`
  let t : 𝟙_ C ⨿ B ⟶ (ihom B).obj (Two.obj ρ).carrier :=
    coprod.desc (lam (toUnit _ ≫ Two.zero ρ)) (lam (Two.ofDecidable hB))
  let E : Subobject (𝒩.N ⊗ (B ⊗ Γ)) :=
    Two.support (app (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ e ≫ t) (snd _ _ ≫ fst _ _))
  have hE : ∀ {T : C} (n : T ⟶ 𝒩.N) (b : T ⟶ B) (γ : T ⟶ Γ),
      E.Factors (lift n (lift b γ)) ↔ lift n γ ≫ e = b ≫ coprod.inr := by
    intro T n b γ
    have hval : (lift n (lift b γ)) ≫
        app (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ e ≫ t) (snd _ _ ≫ fst _ _) =
        app ((lift n γ ≫ e) ≫ t) b := by
      rw [comp_app, ← Category.assoc, comp_lift, lift_fst, lift_snd_assoc, lift_snd,
        lift_snd_assoc, lift_fst, Category.assoc]
    have hinr : ∀ {S : C} (b' b : S ⟶ B), app ((b' ≫ coprod.inr) ≫ t) b = lift b b' ≫
        Two.ofDecidable hB := by
      intro S b' b
      rw [Category.assoc, coprod.inr_desc, app_lam]
    have hone : ∀ {S : C} (b' b : S ⟶ B), lift b b' ≫ Two.ofDecidable hB =
        toUnit S ≫ Two.one ρ ↔ b = b' := by
      intro S b' b
      rw [← Two.holds_support, Two.support_ofDecidable, factors_graph_id]
    rw [Two.holds_support, hval]
    constructor
    · intro k
      refine hU.hom_ext_cases (lift n γ ≫ e) (fun S d x hx => ?_) (fun S d b' hb' => ?_)
      · have k := congrArg (d ≫ ·) k
        simp only [comp_app] at k
        rw [← Category.assoc, hx, Category.assoc, coprod.inl_desc, app_lam, ← Category.assoc,
          ← Category.assoc, comp_toUnit, comp_toUnit] at k
        refine FiniteSums.eq_of_degenerate (Two.degenerate_of_one_le_zero (ρ := ρ) ?_) _ _
        rw [k]
        exact (Two.obj ρ).refl _
      · have k := congrArg (d ≫ ·) k
        simp only [comp_app] at k
        rw [← Category.assoc, hb', hinr, ← Category.assoc, comp_toUnit, hone] at k
        rw [hb', ← Category.assoc, k]
    · intro k
      rw [k, hinr, hone]
  have hI : I = existsOn 𝒩.N E := Matrix.eq_of_pairs fun T b γ => by
    rw [h, holds_existsOn]
    simp only [comp_lift, hE]
  rw [hI]
  exact hM.overt.admissible_existsOn (hM.admissible_of_decidable (Two.isDecidable_support _))

/-- Countable families of an object with decidable equality are `Σ`-classified. -/
theorem IsCountableFamily.admissible (hM : ModelPrinciples ρ σ 𝒩)
    (hB : Truth.IsDecidable ρ (graph (𝟙 B))) {I : Subobject (B ⊗ Γ)}
    (h : 𝒩.IsCountableFamily I) : Admissible ρ σ I := by
  obtain ⟨S, q, hq, e, he⟩ := h
  have : IsRegularEpi (B ◁ q) := Regular.regularEpiIsStableUnderBaseChange.of_isPullback
    (projection_pullback B q).flip hq
  exact admissible_of_cover (B ◁ q) I (he.admissible hM hB)

end NumeralObject

end EffectiveDomainTheory
