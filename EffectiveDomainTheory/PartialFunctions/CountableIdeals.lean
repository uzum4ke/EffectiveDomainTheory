import EffectiveDomainTheory.PartialFunctions.CountableObjects
import EffectiveDomainTheory.PartialFunctions.OmegaCpos

/-!
# Rosolini ideals are the countable ideals (Lemmas 35.7 and 35.8)

* `NumeralObject.countableIdeals 𝒩 P`: the subobject `ω Idl(B)` of `Idl(B)`. An ideal `I` belongs to
  it when internally there is a map `e : N → 1 + B` whose non-dummy values have image exactly `I`.
  This is a property of the ideal (`factors_countableIdeals`).
* **Lemma 35.7** (`ModelPrinciples.locus_eq_countableIdeals`): for an internal poset `B` with a
  regular-epimorphic enumeration `ν : N ↠ B`, decidable equality and decidable order,
  `JΣ B = ω Idl(B)` as subobjects of `Idl(B)`.
* **Lemma 35.8**: let `e : N → 1 + B` enumerate an inhabited directed ideal `I` of a poset with
  decidable order, and let `b₀` be a member. Then `cofinalChain` is the sequence with `b₀` at zero,
  which stays at `bₙ` if `e(n)` is a dummy, and otherwise moves to the first emitted value above
  `bₙ` and `e(n)`. It is increasing, its terms belong to `I` and it is cofinal in `I`. The sequence
  is determined by these clauses (`IsCofinalSearch.unique`), hence natural in the parameters
  (`whiskerLeft_cofinalChain`). The ideal it generates is `I`, whatever `e` and `b₀` are
  (`IsCofinalSearch.chainFamily_eq`), and `I` is the supremum of the principal ideals `↓bₙ`
  (`isChainSup_yoneda`).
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
variable {B S T W X Y Z Γ Δ : C}

/-! ## The optional values `1 + B` -/

namespace Optional

variable [HasFiniteCoproducts C]

variable (ρ B) in
/-- The decidable predicate "`z` is not the dummy" on `1 + B`. -/
def isSome : Subobject (𝟙_ C ⨿ B) :=
  Two.support (coprod.desc (Two.zero ρ) (toUnit B ≫ Two.one ρ))

theorem isDecidable_isSome : Truth.IsDecidable ρ (isSome ρ B) := Two.isDecidable_support _

theorem isSome_inr (b : T ⟶ B) : (isSome ρ B).Factors (b ≫ coprod.inr) := by
  rw [isSome, Two.holds_support, Category.assoc, coprod.inr_desc, comp_toUnit_assoc]

theorem not_isSome_inl (x : T ⟶ 𝟙_ C) :
    (Truth.neg ρ (isSome ρ B)).Factors (x ≫ coprod.inl) := by
  rw [isSome, Two.not_holds_support, Category.assoc, coprod.inl_desc]
  exact congrArg (· ≫ Two.zero ρ) (toUnit_unique _ _)

/-- The value of `z`, or `d` if `z` is the dummy. -/
def getD (z : T ⟶ 𝟙_ C ⨿ B) (d : T ⟶ B) : T ⟶ B :=
  app (z ≫ coprod.desc (lam (fst B (𝟙_ C))) (lam (snd B B))) d

omit [Regular C] in
theorem comp_getD (e : S ⟶ T) (z : T ⟶ 𝟙_ C ⨿ B) (d : T ⟶ B) :
    e ≫ getD z d = getD (e ≫ z) (e ≫ d) := by
  rw [getD, comp_app, ← Category.assoc, getD]

omit [Regular C] in
theorem getD_inr (b d : T ⟶ B) : getD (b ≫ coprod.inr) d = b := by
  rw [getD, Category.assoc, coprod.inr_desc, app_lam, lift_snd]

omit [Regular C] in
theorem getD_inl (x : T ⟶ 𝟙_ C) (d : T ⟶ B) : getD (x ≫ coprod.inl) d = d := by
  rw [getD, Category.assoc, coprod.inl_desc, app_lam, lift_fst]

/-- If `z` is not the dummy it is its value. -/
theorem eq_getD {z : T ⟶ 𝟙_ C ⨿ B} (h : (isSome ρ B).Factors z) (d : T ⟶ B) :
    z = getD z d ≫ coprod.inr := by
  refine (FiniteSums.coprod_isDisjointUnion ρ (𝟙_ C) B).hom_ext_cases z
    (fun S e x hx => ?_) (fun S e b hb => ?_)
  · have k := holds_precomp h e
    rw [hx] at k
    exact FiniteSums.eq_of_degenerate (Truth.degenerate_of_neg (ρ := ρ) (not_isSome_inl x) k) _ _
  · rw [← Category.assoc, comp_getD, hb, getD_inr]

/-- If `z` is the dummy, its value is the default. -/
theorem getD_of_not {z : T ⟶ 𝟙_ C ⨿ B} (h : (Truth.neg ρ (isSome ρ B)).Factors z) (d : T ⟶ B) :
    getD z d = d := by
  refine (FiniteSums.coprod_isDisjointUnion ρ (𝟙_ C) B).hom_ext_cases z
    (fun S e x hx => ?_) (fun S e b hb => ?_)
  · rw [comp_getD, hx, getD_inl]
  · have k := holds_precomp h e
    rw [hb] at k
    exact FiniteSums.eq_of_degenerate (Truth.degenerate_of_neg (ρ := ρ) k (isSome_inr b)) _ _

end Optional

/-! ## The countable ideals -/

namespace NumeralObject

variable (𝒩 : NumeralObject C) [HasFiniteCoproducts C] (P : OmegaCat ρ)

/-- The relation "`e` enumerates `I`" between sequences in `1 + B` and ideals of `B`. -/
private def enumerating :
    Subobject ((ihom 𝒩.N).obj (𝟙_ C ⨿ P.carrier) ⊗ (Ideal.obj P).carrier) :=
  forallOn ρ P.carrier (Truth.equiv ρ
    (pull (lift (fst _ _) (snd _ _ ≫ snd _ _)) (Ideal.family P))
    (existsOn 𝒩.N (pull (lift (app (snd _ _ ≫ snd _ _ ≫ fst _ _) (fst _ _))
      (snd _ _ ≫ fst _ _ ≫ coprod.inr)) (graph (𝟙 (𝟙_ C ⨿ P.carrier))))))

variable {𝒩 P}

private theorem holds_enumerating (φ : T ⟶ (ihom 𝒩.N).obj (𝟙_ C ⨿ P.carrier))
    (I : T ⟶ (Ideal.obj P).carrier) : (enumerating 𝒩 P).Factors (lift φ I) ↔
      Enumerates (app (snd 𝒩.N T ≫ φ) (fst 𝒩.N T)) (Family.changeParam (Ideal.family P) I) := by
  have hl : ∀ {S : C} (b : S ⟶ P.carrier) (t : S ⟶ T),
      (pull (lift (fst _ _) (snd _ _ ≫ snd _ _)) (Ideal.family P)).Factors
        (lift b (t ≫ lift φ I)) ↔
      (Family.changeParam (Ideal.family P) I).Factors (lift b t) := by
    intro S b t
    simp only [holds_pull, comp_lift, lift_fst, lift_snd_assoc, lift_snd, lift_whiskerLeft]
  have hr : ∀ {S : C} (b : S ⟶ P.carrier) (t : S ⟶ T),
      (existsOn 𝒩.N (pull (lift (app (snd _ _ ≫ snd _ _ ≫ fst _ _) (fst _ _))
        (snd _ _ ≫ fst _ _ ≫ coprod.inr)) (graph (𝟙 (𝟙_ C ⨿ P.carrier))))).Factors
        (lift b (t ≫ lift φ I)) ↔
      Locally S (fun V d => ∃ n : V ⟶ 𝒩.N, lift n (d ≫ t) ≫
        app (snd 𝒩.N T ≫ φ) (fst 𝒩.N T) = (d ≫ b) ≫ coprod.inr) := by
    intro S b t
    simp only [holds_existsOn, holds_pull, comp_lift, factors_graph_id, comp_app, lift_fst,
      lift_snd_assoc, lift_fst_assoc, Category.assoc]
  rw [enumerating, holds_forallOn]
  constructor
  · intro h S b t
    have k := (Truth.holds_equiv ..).mp (h t b) (𝟙 S)
    rwa [Category.id_comp, hl, hr] at k
  · intro h S t b
    refine (Truth.holds_equiv ..).mpr fun V d => ?_
    rw [comp_lift, ← Category.assoc, hl, hr]
    exact h _ _

variable (𝒩 P) in
/-- **The countable ideals** `ω Idl(B)`, as a subobject of `Idl(B)`: the ideals which some sequence
in `1 + B` enumerates. -/
def countableIdeals : Subobject (Ideal.obj P).carrier := existsOn _ (enumerating 𝒩 P)

/-- An ideal belongs to `ω Idl(B)` exactly when its family of members is countable. -/
theorem factors_countableIdeals (I : Γ ⟶ (Ideal.obj P).carrier) :
    (𝒩.countableIdeals P).Factors I ↔
      𝒩.IsCountableFamily (Family.changeParam (Ideal.family P) I) := by
  rw [countableIdeals, holds_existsOn]
  constructor
  · refine fun h => h.map fun S q ⟨φ, hφ⟩ => ⟨app (snd _ _ ≫ φ) (fst _ _), ?_⟩
    have k := (holds_enumerating φ (q ≫ I)).mp hφ
    rwa [← Family.changeParam_comp] at k
  · refine fun h => h.map fun S q ⟨e, he⟩ => ⟨lam e, (holds_enumerating _ _).mpr ?_⟩
    rw [app_lam, lift_fst_snd, Category.id_comp, ← Family.changeParam_comp]
    exact he

variable (𝒩 P) in
/-- The Ω-category `ω Idl(B)` of countable ideals, with the inclusion order. -/
abbrev countableCompletion : OmegaCat ρ :=
  (Ideal.obj P).induced (𝒩.countableIdeals P).arrow

end NumeralObject

/-! ## Lemma 35.7 -/

namespace ModelPrinciples

variable {𝒩 : NumeralObject C} (hM : ModelPrinciples ρ σ 𝒩) [HasFiniteCoproducts C]
include hM

/-- A `Σ`-classified family of an enumerated object with decidable equality is countable. A binary
stream `θ(n, -)` with a hit exactly when `ν(n)` is a member is chosen locally, and
`e(⟨n, k⟩) = inr(ν n)` if `θ(n, k) = 1`, and `inl(∗)` otherwise. -/
theorem isCountableFamily_of_admissible (ν : 𝒩.N ⟶ B) [IsRegularEpi ν] {I : Subobject (B ⊗ Γ)}
    (hI : Admissible ρ σ I) : 𝒩.IsCountableFamily I := by
  have hU := FiniteSums.coprod_isDisjointUnion ρ (𝟙_ C) B
  refine (hM.exists_decidable_family (admissible_pullback ρ σ (ν ▷ Γ) hI)).map
    fun S q ⟨D, hD, h⟩ => ?_
  have hID : ∀ {T : C} (n : T ⟶ 𝒩.N) (s : T ⟶ S), I.Factors (lift (n ≫ ν) (s ≫ q)) ↔
      Locally T (fun V d => ∃ k : V ⟶ 𝒩.N, D.Factors (lift k (lift (d ≫ n) (d ≫ s)))) := by
    intro T n s
    have k : (pull (𝒩.N ◁ q) (pull (ν ▷ Γ) I)).Factors (lift n s) ↔
        (existsOn 𝒩.N D).Factors (lift n s) := by rw [← h]
    simpa only [holds_pull, lift_whiskerLeft, lift_whiskerRight, holds_existsOn, comp_lift] using k
  let θ : Subobject (𝒩.N ⊗ S) :=
    pull (lift (fst _ _ ≫ 𝒩.walk ≫ snd _ _) (lift (fst _ _ ≫ 𝒩.walk ≫ fst _ _) (snd _ _))) D
  have hθ : ∀ {T : C} (n : T ⟶ 𝒩.N) (s : T ⟶ S), θ.Factors (lift n s) ↔
      D.Factors (lift (n ≫ 𝒩.walk ≫ snd _ _) (lift (n ≫ 𝒩.walk ≫ fst _ _) s)) := by
    intro T n s
    simp only [θ, holds_pull, comp_lift, lift_fst_assoc, lift_snd]
  have hθd : Truth.IsDecidable ρ θ := hD.pull _
  let e : 𝒩.N ⊗ S ⟶ 𝟙_ C ⨿ B := Truth.cond hθd
    (fst _ _ ≫ 𝒩.walk ≫ fst _ _ ≫ ν ≫ coprod.inr) (toUnit _ ≫ coprod.inl)
  have he₁ : ∀ {T : C} (n : T ⟶ 𝒩.N) (s : T ⟶ S), θ.Factors (lift n s) →
      lift n s ≫ e = (n ≫ 𝒩.walk ≫ fst _ _ ≫ ν) ≫ coprod.inr := by
    intro T n s hn
    rw [Truth.cond_pos _ _ _ hn, lift_fst_assoc]
    simp only [Category.assoc]
  refine ⟨e, fun T b s => ?_⟩
  rw [holds_pull, lift_whiskerLeft]
  constructor
  · intro hb
    refine ((isRegularEpi_iff_locally ν).mp inferInstance b).bind fun V d ⟨n, hn⟩ => ?_
    have k : I.Factors (lift (n ≫ ν) ((d ≫ s) ≫ q)) := by
      rw [hn, Category.assoc, ← comp_lift]
      exact holds_precomp hb d
    refine ((hID _ _).mp k).map fun V' d' ⟨k, hk⟩ => ⟨lift (d' ≫ n) k ≫ 𝒩.pair ρ, ?_⟩
    rw [he₁]
    · simp only [Category.assoc, NumeralObject.pair_walk_assoc, lift_fst_assoc, reassoc_of% hn]
    · rw [hθ]
      simpa only [Category.assoc, NumeralObject.pair_walk_assoc, lift_fst, lift_snd] using hk
  · rintro ⟨V, d, hd, n, hn⟩
    refine holds_of_cover d ?_
    rw [comp_lift, ← Category.assoc]
    refine hθd.by_cases (lift n (d ≫ s)) (fun V' d' hd' => ?_) (fun V' d' hd' => ?_)
    · rw [comp_lift] at hd'
      have k := he₁ _ _ hd'
      rw [← comp_lift, Category.assoc, hn, ← Category.assoc] at k
      have := hU.mono_right
      have k := (cancel_mono _).mp k
      rw [comp_lift, k]
      have k' := (hID ((d' ≫ n) ≫ 𝒩.walk ≫ fst _ _) (d' ≫ d ≫ s)).mpr
        (Locally.here ⟨(d' ≫ n) ≫ 𝒩.walk ≫ snd _ _, by
          rw [Category.id_comp, Category.id_comp]; exact (hθ _ _).mp hd'⟩)
      simpa only [Category.assoc] using k'
    · refine Truth.Degenerate.factors (ρ := ρ) (hU.disjoint (toUnit _) (d' ≫ d ≫ b) ?_) _ _
      rw [Category.assoc, ← hn, ← Category.assoc d', Truth.cond_neg _ _ _ hd', comp_toUnit_assoc]

/-- For an enumerated object with decidable equality, the `Σ`-classified families are the countable
ones. -/
theorem admissible_iff_isCountableFamily (ν : 𝒩.N ⟶ B) [IsRegularEpi ν]
    (hB : Truth.IsDecidable ρ (graph (𝟙 B))) (I : Subobject (B ⊗ Γ)) :
    Admissible ρ σ I ↔ 𝒩.IsCountableFamily I :=
  ⟨hM.isCountableFamily_of_admissible ν, fun h => h.admissible hM hB⟩

variable {P : OmegaCat ρ} (ν : 𝒩.N ⟶ P.carrier) [IsRegularEpi ν]
variable (hle : Truth.IsDecidable ρ P.matrix)
include ν hle

omit [HasFiniteCoproducts C] in
/-- An enumerated poset with decidable order is overt with `Σ`-classified order. -/
theorem isSemidecidableBasis : IsSemidecidableBasis σ P where
  overt := Overt.of_cover ν hM.overt
  classified := hM.admissible_of_decidable hle

/-- **Lemma 35.7**, at a generalized ideal: an ideal in the parameter context `Γ` is admitted
exactly when it is countable. -/
theorem factors_locus_iff_countable (heq : Truth.IsDecidable ρ (graph (𝟙 P.carrier)))
    (I : Γ ⟶ (Ideal.obj P).carrier) :
    (Admitted.locus σ P).Factors I ↔ (𝒩.countableIdeals P).Factors I := by
  rw [Admitted.factors_locus_iff hM.dominance (hM.isSemidecidableBasis ν hle) I,
    NumeralObject.factors_countableIdeals, hM.admissible_iff_isCountableFamily ν heq]

/-- **Lemma 35.7 (Rosolini ideals are the countable ideals).** Let `B` be an internal poset with a
regular-epimorphic enumeration `N ↠ B`, decidable equality and decidable order. Then
`JΣ B = ω Idl(B)` as subobjects of `Idl(B)`. -/
theorem locus_eq_countableIdeals (heq : Truth.IsDecidable ρ (graph (𝟙 P.carrier))) :
    Admitted.locus σ P = 𝒩.countableIdeals P :=
  eq_of_holds fun _ I => hM.factors_locus_iff_countable ν hle heq I

/-- **Lemma 35.7, in a parameter context**: the two subobjects pull back to the same subobject of
every context along every family of ideals. -/
theorem pull_locus_eq (heq : Truth.IsDecidable ρ (graph (𝟙 P.carrier)))
    (I : Γ ⟶ (Ideal.obj P).carrier) :
    pull I (Admitted.locus σ P) = pull I (𝒩.countableIdeals P) := by
  rw [hM.locus_eq_countableIdeals ν hle heq]

/-- `JΣ B` is the Ω-category `ω Idl(B)` of countable ideals, over `Idl(B)`. -/
def countableIso (heq : Truth.IsDecidable ρ (graph (𝟙 P.carrier))) :
    (Admitted.submonad ρ σ).obj P ≅ 𝒩.countableCompletion P :=
  (Ideal.obj P).inducedIso (hM.locus_eq_countableIdeals ν hle heq)

end ModelPrinciples

/-! ## Lemma 35.8 -/

namespace NumeralObject

variable {𝒩 : NumeralObject C} [HasFiniteCoproducts C] {P : OmegaCat ρ}

/-- `k` is the least index at which `e` emits a value above `m` and `c`, and `d` is that value. -/
structure IsFirstBound (P : OmegaCat ρ) (e : 𝒩.N ⊗ Γ ⟶ 𝟙_ C ⨿ P.carrier) (γ : T ⟶ Γ)
    (m c : T ⟶ P.carrier) (k : T ⟶ 𝒩.N) (d : T ⟶ P.carrier) : Prop where
  /-- The value is emitted at `k`. -/
  emitted : lift k γ ≫ e = d ≫ coprod.inr
  /-- It is above `m`. -/
  left : P.relates m d
  /-- It is above `c`. -/
  right : P.relates c d
  /-- No earlier value is above both. -/
  first : ∀ ⦃S : C⦄ (s : S ⟶ T) (k' : S ⟶ 𝒩.N) (d' : S ⟶ P.carrier),
    𝒩.lt.Factors (lift k' (s ≫ k)) → lift k' (s ≫ γ) ≫ e = d' ≫ coprod.inr →
      P.relates (s ≫ m) d' → P.relates (s ≫ c) d' → Truth.Degenerate ρ S

namespace IsFirstBound

variable {e : 𝒩.N ⊗ Γ ⟶ 𝟙_ C ⨿ P.carrier} {γ : T ⟶ Γ} {m c : T ⟶ P.carrier} {k : T ⟶ 𝒩.N}
variable {d : T ⟶ P.carrier}

theorem reindex (h : IsFirstBound P e γ m c k d) (s : S ⟶ T) :
    IsFirstBound P e (s ≫ γ) (s ≫ m) (s ≫ c) (s ≫ k) (s ≫ d) where
  emitted := by rw [← comp_lift, Category.assoc, h.emitted, Category.assoc]
  left := P.reindex s h.left
  right := P.reindex s h.right
  first V t k' d' hk he hm hc := h.first (t ≫ s) k' d' (by rwa [Category.assoc])
    (by rwa [Category.assoc]) (by rwa [Category.assoc]) (by rwa [Category.assoc])

/-- The relation is functional. -/
theorem unique (h : IsFirstBound P e γ m c k d) {k' : T ⟶ 𝒩.N} {d' : T ⟶ P.carrier}
    (h' : IsFirstBound P e γ m c k' d') : k = k' ∧ d = d' := by
  have hk : k = k' := by
    have key : (equalizerSubobject k k').Factors (𝟙 T) := by
      refine trichotomy ρ k k' (fun S s hs => ?_) (fun S s hs => ?_) (fun S s hs => ?_)
      · exact Truth.Degenerate.factors (ρ := ρ) (h'.first s (s ≫ k) (s ≫ d) hs
          (h.reindex s).emitted (h.reindex s).left (h.reindex s).right) _ _
      · rw [Category.comp_id, equalizerSubobject_factors_iff]
        exact hs
      · exact Truth.Degenerate.factors (ρ := ρ) (h.first s (s ≫ k') (s ≫ d') hs
          (h'.reindex s).emitted (h'.reindex s).left (h'.reindex s).right) _ _
    simpa only [equalizerSubobject_factors_iff, Category.id_comp] using key
  refine ⟨hk, ?_⟩
  have := (FiniteSums.coprod_isDisjointUnion ρ (𝟙_ C) P.carrier).mono_right
  refine (cancel_mono (coprod.inr : P.carrier ⟶ 𝟙_ C ⨿ P.carrier)).mp ?_
  rw [← h.emitted, ← h'.emitted, hk]

end IsFirstBound

/-- **The least-index relation is total**: if `m` and `c` are members of the directed family
enumerated by `e`, there is a first emitted value above both. -/
theorem exists_isFirstBound (hle : Truth.IsDecidable ρ P.matrix)
    {e : 𝒩.N ⊗ Γ ⟶ 𝟙_ C ⨿ P.carrier} {I : Subobject (P.carrier ⊗ Γ)} (he : Enumerates e I)
    (hI : Ideal.IsIdeal P I) (γ : T ⟶ Γ) {m c : T ⟶ P.carrier} (hm : I.Factors (lift m γ))
    (hc : I.Factors (lift c γ)) : ∃ (k : T ⟶ 𝒩.N) (d : T ⟶ P.carrier),
      IsFirstBound P e γ m c k d := by
  let z : 𝒩.N ⊗ T ⟶ 𝟙_ C ⨿ P.carrier := 𝒩.N ◁ γ ≫ e
  let d : 𝒩.N ⊗ T ⟶ P.carrier := Optional.getD z (snd _ _ ≫ m)
  let F : Subobject (𝒩.N ⊗ T) := pull z (Optional.isSome ρ P.carrier) ⊓
    (pull (lift (snd _ _ ≫ m) d) P.matrix ⊓ pull (lift (snd _ _ ≫ c) d) P.matrix)
  have hF : Truth.IsDecidable ρ F :=
    (Optional.isDecidable_isSome.pull _).inf ((hle.pull _).inf (hle.pull _))
  have hz : ∀ {S : C} (n : S ⟶ 𝒩.N) (s : S ⟶ T), lift n s ≫ z = lift n (s ≫ γ) ≫ e := by
    intro S n s
    rw [lift_whiskerLeft_assoc]
  have hd : ∀ {S : C} (n : S ⟶ 𝒩.N) (s : S ⟶ T),
      lift n s ≫ d = Optional.getD (lift n (s ≫ γ) ≫ e) (s ≫ m) := by
    intro S n s
    rw [Optional.comp_getD, hz, lift_snd_assoc]
  have hFi : ∀ {S : C} (n : S ⟶ 𝒩.N) (s : S ⟶ T), F.Factors (lift n s) ↔
      (Optional.isSome ρ P.carrier).Factors (lift n (s ≫ γ) ≫ e) ∧
        P.relates (s ≫ m) (lift n s ≫ d) ∧ P.relates (s ≫ c) (lift n s ≫ d) := by
    intro S n s
    simp only [F, holds_inf, holds_pull, comp_lift, lift_snd_assoc, hz]
  have hFm : ∀ {S : C} (n : S ⟶ 𝒩.N) (s : S ⟶ T) (d' : S ⟶ P.carrier),
      lift n (s ≫ γ) ≫ e = d' ≫ coprod.inr → P.relates (s ≫ m) d' → P.relates (s ≫ c) d' →
        F.Factors (lift n s) := by
    intro S n s d' h₁ h₂ h₃
    have k : lift n s ≫ d = d' := by rw [hd, h₁, Optional.getD_inr]
    rw [hFi, h₁, k]
    exact ⟨Optional.isSome_inr d', h₂, h₃⟩
  have hex : existsOn 𝒩.N F = ⊤ := by
    refine eq_of_holds fun S s => ⟨fun _ => holds_top _, fun _ => ?_⟩
    rw [holds_existsOn]
    refine (hI.directed (s ≫ γ) (a := s ≫ m) (b := s ≫ c) ?_ ?_).bind
      fun V v ⟨b, hb, hmb, hcb⟩ => ?_
    · rw [Family.Holds, ← comp_lift]; exact holds_precomp hm s
    · rw [Family.Holds, ← comp_lift]; exact holds_precomp hc s
    · refine ((he _ _).mp hb).map fun V' v' ⟨n, hn⟩ => ⟨n, hFm _ _ (v' ≫ b) ?_ ?_ ?_⟩
      · simpa only [Category.assoc] using hn
      · simpa only [Category.assoc] using P.reindex v' hmb
      · simpa only [Category.assoc] using P.reindex v' hcb
  let k : T ⟶ 𝒩.N := least hF hex
  have hk := least_spec hF hex (𝟙 T)
  rw [Category.id_comp, hFi, Category.id_comp, Category.id_comp, Category.id_comp] at hk
  refine ⟨k, lift k (𝟙 T) ≫ d, ?_, hk.2.1, hk.2.2, fun S s k' d' hk' he' hm' hc' => ?_⟩
  · rw [hd, Category.id_comp, Category.id_comp]
    exact Optional.eq_getD hk.1 _
  · have hl := ((holds_inf ..).mp (least_isLeast hF hex s)).2
    have hl := (factors_noneBelow (ρ := ρ) _ _).mp hl (𝟙 S) k' (by rwa [Category.id_comp])
    rw [Category.id_comp] at hl
    exact Truth.degenerate_of_neg hl (hFm k' s d' he' hm' hc')

/-- **The sequence of Lemma 35.8**: it starts at the selected member, stays if the enumeration
emits the dummy, and otherwise moves to the first emitted value above the present term and the
value emitted. -/
structure IsCofinalSearch (P : OmegaCat ρ) (e : 𝒩.N ⊗ Γ ⟶ 𝟙_ C ⨿ P.carrier) (b₀ : Γ ⟶ P.carrier)
    (a : 𝒩.N ⊗ Γ ⟶ P.carrier) : Prop where
  /-- The selected member is the first term. -/
  zero : ∀ ⦃T : C⦄ (γ : T ⟶ Γ), lift (𝒩.zeroAt T) γ ≫ a = γ ≫ b₀
  /-- A dummy leaves the term unchanged. -/
  dummy : ∀ ⦃T : C⦄ (n : T ⟶ 𝒩.N) (γ : T ⟶ Γ) (x : T ⟶ 𝟙_ C), lift n γ ≫ e = x ≫ coprod.inl →
    lift (n ≫ 𝒩.succ) γ ≫ a = lift n γ ≫ a
  /-- An emitted value is followed by the first emitted bound. -/
  value : ∀ ⦃T : C⦄ (n : T ⟶ 𝒩.N) (γ : T ⟶ Γ) (c : T ⟶ P.carrier),
    lift n γ ≫ e = c ≫ coprod.inr → ∀ (k : T ⟶ 𝒩.N) (d : T ⟶ P.carrier),
      IsFirstBound P e γ (lift n γ ≫ a) c k d → lift (n ≫ 𝒩.succ) γ ≫ a = d

namespace IsCofinalSearch

variable {e : 𝒩.N ⊗ Γ ⟶ 𝟙_ C ⨿ P.carrier} {b₀ : Γ ⟶ P.carrier} {a : 𝒩.N ⊗ Γ ⟶ P.carrier}
variable {I : Subobject (P.carrier ⊗ Γ)}

/-- The construction is stable under substitution in the parameters. -/
theorem substitute (h : IsCofinalSearch P e b₀ a) (f : Δ ⟶ Γ) :
    IsCofinalSearch P (𝒩.N ◁ f ≫ e) (f ≫ b₀) (𝒩.N ◁ f ≫ a) where
  zero T γ := by rw [lift_whiskerLeft_assoc, h.zero, Category.assoc]
  dummy T n γ x hx := by
    rw [lift_whiskerLeft_assoc] at hx ⊢
    rw [lift_whiskerLeft_assoc]
    exact h.dummy n (γ ≫ f) x hx
  value T n γ c hc k d hk := by
    rw [lift_whiskerLeft_assoc] at hc ⊢
    refine h.value n (γ ≫ f) c hc k d ?_
    have hm := hk.left
    rw [lift_whiskerLeft_assoc] at hm
    refine ⟨?_, hm, hk.right, fun S s k' d' hk' he' hm' hc' =>
      hk.first s k' d' hk' ?_ ?_ hc'⟩
    · have k := hk.emitted
      rwa [lift_whiskerLeft_assoc] at k
    · rw [lift_whiskerLeft_assoc]
      simpa only [Category.assoc] using he'
    · rw [lift_whiskerLeft_assoc]
      exact hm'

variable (hle : Truth.IsDecidable ρ P.matrix) (he : Enumerates e I) (hI : Ideal.IsIdeal P I)
variable (hb : I.Factors (lift b₀ (𝟙 Γ)))
include hle he hI hb

/-- The terms are members of the ideal. -/
theorem mem (h : IsCofinalSearch P e b₀ a) (n : T ⟶ 𝒩.N) (γ : T ⟶ Γ) :
    I.Factors (lift (lift n γ ≫ a) γ) := by
  let A : Subobject (𝒩.N ⊗ Γ) := pull (lift a (snd _ _)) I
  have hA : ∀ {S : C} (n : S ⟶ 𝒩.N) (γ : S ⟶ Γ), A.Factors (lift n γ) ↔
      I.Factors (lift (lift n γ ≫ a) γ) := by
    intro S n γ
    rw [holds_pull, comp_lift, lift_snd]
  refine (hA n γ).mp (𝒩.induction A (fun S γ => (hA _ γ).mpr ?_) (fun S n γ ih => ?_) n γ)
  · have k := holds_precomp hb γ
    rwa [h.zero, ← Category.comp_id γ, Category.assoc, Category.id_comp, ← comp_lift]
  · rw [hA] at ih ⊢
    refine (FiniteSums.coprod_isDisjointUnion ρ (𝟙_ C) P.carrier).cases (lift n γ ≫ e)
      (fun V v x hx => ?_) (fun V v c hc => ?_)
    · rw [← Category.assoc, comp_lift] at hx
      have k := h.dummy _ _ _ hx
      rw [← comp_lift, Category.assoc, Category.assoc] at k
      rw [comp_lift, ← Category.assoc, comp_lift, ← Category.assoc, h.dummy _ _ _ hx, ← comp_lift,
        Category.assoc, ← comp_lift]
      exact holds_precomp ih v
    · rw [← Category.assoc, comp_lift] at hc
      have hm : I.Factors (lift (lift (v ≫ n) (v ≫ γ) ≫ a) (v ≫ γ)) := by
        rw [← comp_lift, Category.assoc, ← comp_lift]
        exact holds_precomp ih v
      obtain ⟨k, d, hk⟩ := exists_isFirstBound hle he hI (v ≫ γ) hm (he.mem hc)
      rw [comp_lift, ← Category.assoc, comp_lift, ← Category.assoc, h.value _ _ _ hc k d hk]
      exact he.mem hk.emitted

/-- One step: the next term is above the present one, and above the emitted value. -/
private theorem step (h : IsCofinalSearch P e b₀ a) (n : T ⟶ 𝒩.N) (γ : T ⟶ Γ) :
    P.relates (lift n γ ≫ a) (lift (n ≫ 𝒩.succ) γ ≫ a) ∧
      ∀ c : T ⟶ P.carrier, lift n γ ≫ e = c ≫ coprod.inr →
        P.relates c (lift (n ≫ 𝒩.succ) γ ≫ a) := by
  have hv : ∀ {S : C} (n : S ⟶ 𝒩.N) (γ : S ⟶ Γ) (c : S ⟶ P.carrier),
      lift n γ ≫ e = c ≫ coprod.inr → P.relates (lift n γ ≫ a) (lift (n ≫ 𝒩.succ) γ ≫ a) ∧
        P.relates c (lift (n ≫ 𝒩.succ) γ ≫ a) := by
    intro S n γ c hc
    obtain ⟨k, d, hk⟩ := exists_isFirstBound hle he hI γ (h.mem hle he hI hb n γ) (he.mem hc)
    rw [h.value _ _ _ hc k d hk]
    exact ⟨hk.left, hk.right⟩
  refine ⟨?_, fun c hc => (hv n γ c hc).2⟩
  refine (FiniteSums.coprod_isDisjointUnion ρ (𝟙_ C) P.carrier).cases (lift n γ ≫ e)
    (R := P.matrix) (fun V v x hx => ?_) (fun V v c hc => ?_)
  · rw [← Category.assoc, comp_lift] at hx
    have k := h.dummy _ _ _ hx
    rw [comp_lift, ← Category.assoc, ← Category.assoc, comp_lift, comp_lift, ← Category.assoc, k]
    exact P.refl _
  · rw [← Category.assoc, comp_lift] at hc
    have k := (hv _ _ _ hc).1
    rw [comp_lift, ← Category.assoc, ← Category.assoc, comp_lift, comp_lift, ← Category.assoc]
    exact k

/-- **The sequence is increasing.** -/
theorem isIncreasing (h : IsCofinalSearch P e b₀ a) : 𝒩.IsIncreasing P a :=
  fun _ n γ => (h.step hle he hI hb n γ).1

/-- **The sequence is cofinal**: every emitted value `e(n)` lies below the term `bₙ₊₁`. -/
theorem emitted_le (h : IsCofinalSearch P e b₀ a) {n : T ⟶ 𝒩.N} {γ : T ⟶ Γ}
    {c : T ⟶ P.carrier} (hc : lift n γ ≫ e = c ≫ coprod.inr) :
    P.relates c (lift (n ≫ 𝒩.succ) γ ≫ a) :=
  (h.step hle he hI hb n γ).2 c hc

/-- **`I = ⋃ₙ ↓bₙ`**: the members are the elements below some term. -/
theorem mem_iff (h : IsCofinalSearch P e b₀ a) (b : T ⟶ P.carrier) (γ : T ⟶ Γ) :
    I.Factors (lift b γ) ↔ Locally T (fun S s => ∃ n : S ⟶ 𝒩.N,
      P.relates (s ≫ b) (lift n (s ≫ γ) ≫ a)) := by
  constructor
  · exact fun hbI => ((he b γ).mp hbI).map fun S s ⟨n, hn⟩ =>
      ⟨n ≫ 𝒩.succ, h.emitted_le hle he hI hb hn⟩
  · rintro ⟨S, s, hs, n, hn⟩
    refine holds_of_cover s ?_
    rw [comp_lift]
    exact hI.lower (s ≫ γ) hn (h.mem hle he hI hb n (s ≫ γ))

/-- The ideal generated by the sequence is `I`. So it depends neither on the selected member nor on
the enumeration. -/
theorem chainFamily_eq (h : IsCofinalSearch P e b₀ a) : chainFamily P a = I :=
  Matrix.eq_of_pairs fun _ b γ =>
    (holds_chainFamily b γ).trans (h.mem_iff hle he hI hb b γ).symm

/-- The clauses determine the sequence. -/
theorem unique (h : IsCofinalSearch P e b₀ a) {a' : 𝒩.N ⊗ Γ ⟶ P.carrier}
    (h' : IsCofinalSearch P e b₀ a') : a = a' :=
  hom_ext_lift fun _ n γ => 𝒩.induction_eq (fun _ γ => by rw [h.zero, h'.zero])
    (fun S n γ ih => by
      refine (FiniteSums.coprod_isDisjointUnion ρ (𝟙_ C) P.carrier).hom_ext_cases (lift n γ ≫ e)
        (fun V v x hx => ?_) (fun V v c hc => ?_)
      · rw [← Category.assoc, comp_lift] at hx
        have ih := congrArg (v ≫ ·) ih
        simp only [← Category.assoc, comp_lift] at ih ⊢
        rw [h.dummy _ _ _ hx, h'.dummy _ _ _ hx, ih]
      · rw [← Category.assoc, comp_lift] at hc
        have ih := congrArg (v ≫ ·) ih
        simp only [← Category.assoc, comp_lift] at ih ⊢
        obtain ⟨k, d, hk⟩ := exists_isFirstBound hle he hI (v ≫ γ)
          (h.mem hle he hI hb (v ≫ n) (v ≫ γ)) (he.mem hc)
        rw [h.value _ _ _ hc k d hk, h'.value _ _ _ hc k d (ih ▸ hk)]) n γ

end IsCofinalSearch

/-- **Lemma 35.8, the construction**: unique choice for the least-index relation and recursion on
`N`, with the membership in `I` carried along. -/
theorem exists_isCofinalSearch (hle : Truth.IsDecidable ρ P.matrix)
    {e : 𝒩.N ⊗ Γ ⟶ 𝟙_ C ⨿ P.carrier} {I : Subobject (P.carrier ⊗ Γ)} (he : Enumerates e I)
    (hI : Ideal.IsIdeal P I) {b₀ : Γ ⟶ P.carrier} (hb : I.Factors (lift b₀ (𝟙 Γ))) :
    ∃ a : 𝒩.N ⊗ Γ ⟶ P.carrier, IsCofinalSearch P e b₀ a := by
  let W : C := 𝒩.N ⊗ (I : C)
  let γ : W ⟶ Γ := snd _ _ ≫ I.arrow ≫ snd _ _
  let m : W ⟶ P.carrier := snd _ _ ≫ I.arrow ≫ fst _ _
  let z : W ⟶ 𝟙_ C ⨿ P.carrier := lift (fst _ _) γ ≫ e
  let c : W ⟶ P.carrier := Optional.getD z m
  have hm : I.Factors (lift m γ) := by
    rw [← comp_lift, ← comp_lift, lift_fst_snd, Category.comp_id]
    exact Subobject.factors_of_factors_right _ (Subobject.factors_self I)
  have hc : I.Factors (lift c γ) := by
    refine Optional.isDecidable_isSome.by_cases (ρ := ρ) z (fun S s hs => ?_) (fun S s hs => ?_)
    · have k := Optional.eq_getD hs (s ≫ m)
      rw [← Optional.comp_getD, ← Category.assoc, comp_lift] at k
      rw [comp_lift]
      exact he.mem k
    · have k := Optional.getD_of_not hs (s ≫ m)
      rw [← Optional.comp_getD] at k
      rw [comp_lift, k, ← comp_lift]
      exact holds_precomp hm s
  obtain ⟨k, d, hk⟩ := exists_isFirstBound hle he hI γ hm hc
  have hS : Truth.IsDecidable ρ (pull z (Optional.isSome ρ P.carrier)) :=
    Optional.isDecidable_isSome.pull _
  let next : W ⟶ P.carrier := Truth.cond hS d m
  have hnext : I.Factors (lift next γ) := by
    refine hS.by_cases (𝟙 W) (fun S s hs => ?_) (fun S s hs => ?_)
    · rw [Category.comp_id] at hs
      rw [comp_lift, Truth.cond_pos _ _ _ hs, ← comp_lift]
      exact holds_precomp (he.mem hk.emitted) s
    · rw [Category.comp_id] at hs
      rw [comp_lift, Truth.cond_neg _ _ _ hs, ← comp_lift]
      exact holds_precomp hm s
  let r : 𝒩.N ⊗ Γ ⟶ (I : C) := 𝒩.recP (I.factorThru _ hb)
    (lift (fst _ _ ≫ fst _ _) (snd _ _) ≫ I.factorThru _ hnext)
  have r0 : ∀ {T : C} (g : T ⟶ Γ), lift (𝒩.zeroAt T) g ≫ r ≫ I.arrow = lift (g ≫ b₀) g := by
    intro T g
    rw [← Category.assoc, recP_zero, Category.assoc, Subobject.factorThru_arrow, comp_lift,
      Category.comp_id]
  have rs : ∀ {T : C} (n : T ⟶ 𝒩.N) (g : T ⟶ Γ), lift (n ≫ 𝒩.succ) g ≫ r ≫ I.arrow =
      lift n (lift n g ≫ r) ≫ lift next γ := by
    intro T n g
    rw [← Category.assoc, recP_succ, Category.assoc, Category.assoc, Subobject.factorThru_arrow,
      ← Category.assoc]
    refine congrArg (· ≫ lift next γ) ?_
    rw [comp_lift, lift_fst_assoc, lift_fst, lift_snd]
  have r2 : ∀ {T : C} (n : T ⟶ 𝒩.N) (g : T ⟶ Γ), lift n g ≫ r ≫ I.arrow ≫ snd _ _ = g := by
    intro T n g
    have k := 𝒩.induction_eq (f := r ≫ I.arrow ≫ snd _ _) (g := snd 𝒩.N Γ)
      (fun S g => by
        have k := congrArg (· ≫ snd _ _) (r0 g)
        simpa only [Category.assoc, lift_snd] using k)
      (fun S n g ih => by
        have k := congrArg (· ≫ snd _ _) (rs n g)
        simp only [Category.assoc, lift_snd, γ, lift_snd_assoc] at k ih ⊢
        rw [k, ih]) n g
    rwa [lift_snd] at k
  have hγ : ∀ {T : C} (n : T ⟶ 𝒩.N) (g : T ⟶ Γ), lift n (lift n g ≫ r) ≫ γ = g := by
    intro T n g
    simp only [γ, lift_snd_assoc, Category.assoc]
    exact r2 n g
  have hmr : ∀ {T : C} (n : T ⟶ 𝒩.N) (g : T ⟶ Γ), lift n (lift n g ≫ r) ≫ m =
      lift n g ≫ r ≫ I.arrow ≫ fst _ _ := by
    intro T n g
    simp only [m, lift_snd_assoc, Category.assoc]
  have hz : ∀ {T : C} (n : T ⟶ 𝒩.N) (g : T ⟶ Γ), lift n (lift n g ≫ r) ≫ z = lift n g ≫ e := by
    intro T n g
    rw [← Category.assoc, comp_lift, lift_fst, hγ]
  have has : ∀ {T : C} (n : T ⟶ 𝒩.N) (g : T ⟶ Γ),
      lift (n ≫ 𝒩.succ) g ≫ r ≫ I.arrow ≫ fst _ _ = lift n (lift n g ≫ r) ≫ next := by
    intro T n g
    have k := congrArg (· ≫ fst _ _) (rs n g)
    simpa only [Category.assoc, lift_fst] using k
  refine ⟨r ≫ I.arrow ≫ fst _ _, fun T g => ?_, fun T n g x hx => ?_, fun T n g b hbn l d' hl => ?_⟩
  · have k := congrArg (· ≫ fst _ _) (r0 g)
    simpa only [Category.assoc, lift_fst] using k
  · rw [has, Truth.cond_neg _ _ _ ?_, hmr]
    rw [← Truth.pull_neg, holds_pull, hz, hx]
    exact Optional.not_isSome_inl x
  · rw [has, Truth.cond_pos _ _ _ ?_]
    · have k := hk.reindex (lift n (lift n g ≫ r))
      have hcb : lift n (lift n g ≫ r) ≫ c = b := by
        rw [Optional.comp_getD, hz, hbn, Optional.getD_inr]
      rw [hγ, hmr, hcb] at k
      exact (k.unique hl).2
    · rw [holds_pull, hz, hbn]
      exact Optional.isSome_inr b

/-! ### The cofinal sequence and its ideal -/

section Chain

variable (hle : Truth.IsDecidable ρ P.matrix) {e : 𝒩.N ⊗ Γ ⟶ 𝟙_ C ⨿ P.carrier}
variable {I : Subobject (P.carrier ⊗ Γ)} (he : Enumerates e I) (hI : Ideal.IsIdeal P I)
variable {b₀ : Γ ⟶ P.carrier} (hb : I.Factors (lift b₀ (𝟙 Γ)))

/-- **Lemma 35.8 (Cofinal chains from ideal enumerations).** The increasing cofinal sequence of
members built from the enumeration `e` and the selected member `b₀`. -/
def cofinalChain : 𝒩.N ⊗ Γ ⟶ P.carrier := (exists_isCofinalSearch hle he hI hb).choose

theorem cofinalChain_spec : IsCofinalSearch P e b₀ (cofinalChain hle he hI hb) :=
  (exists_isCofinalSearch hle he hI hb).choose_spec

theorem cofinalChain_increasing : 𝒩.IsIncreasing P (cofinalChain hle he hI hb) :=
  (cofinalChain_spec hle he hI hb).isIncreasing hle he hI hb

/-- **The construction is uniform in the enumeration and the selected member**: it commutes with
every substitution. -/
theorem whiskerLeft_cofinalChain (f : Δ ⟶ Γ) (hI' : Ideal.IsIdeal P (pull (P.carrier ◁ f) I))
    (hb' : (pull (P.carrier ◁ f) I).Factors (lift (f ≫ b₀) (𝟙 Δ))) :
    𝒩.N ◁ f ≫ cofinalChain hle he hI hb = cofinalChain hle (he.substitute f) hI' hb' :=
  ((cofinalChain_spec hle he hI hb).substitute f).unique hle (he.substitute f) hI' hb'
    (cofinalChain_spec hle (he.substitute f) hI' hb')

end Chain

omit [HasFiniteCoproducts C] in
/-- An ideal with an increasing cofinal sequence of members is the supremum of the principal ideals
of its terms. -/
theorem isChainSup_yoneda {a : 𝒩.N ⊗ Γ ⟶ P.carrier} {I : Γ ⟶ (Ideal.obj P).carrier}
    (hI : ∀ ⦃T : C⦄ (b : T ⟶ P.carrier) (γ : T ⟶ Γ), Ideal.Mem P b (γ ≫ I) ↔
      Locally T (fun S s => ∃ n : S ⟶ 𝒩.N, P.relates (s ≫ b) (lift n (s ≫ γ) ≫ a))) :
    𝒩.IsChainSup (Ideal.obj P) (a ≫ (Ideal.yoneda P).arrow) I := fun T γ J => by
  constructor
  · intro h S s n
    rw [← Category.assoc, Ideal.yoneda_relates]
    refine Ideal.mem_mono ((Ideal.obj P).reindex s h) ?_
    rw [← Category.assoc, hI]
    refine Locally.here ⟨n, ?_⟩
    rw [Category.id_comp, Category.id_comp]
    exact P.refl _
  · intro h
    refine (Ideal.relates_iff P _ _).mpr fun S s b hb => ?_
    rw [← Category.assoc, hI] at hb
    obtain ⟨V, v, hv, n, hn⟩ := hb
    refine Ideal.mem_reflect P v (Ideal.lower P hn ?_)
    rw [← Ideal.yoneda_relates]
    simpa only [Category.assoc] using h (v ≫ s) n

/-- **Lemma 35.8, for a countable ideal**: locally it has an increasing cofinal sequence of members,
and it is the supremum of the principal ideals of the terms. -/
theorem exists_cofinalChain (hle : Truth.IsDecidable ρ P.matrix) {I : Γ ⟶ (Ideal.obj P).carrier}
    (hI : (𝒩.countableIdeals P).Factors I) :
    Locally Γ (fun S s => ∃ a : 𝒩.N ⊗ S ⟶ P.carrier, 𝒩.IsIncreasing P a ∧
      (∀ ⦃T : C⦄ (b : T ⟶ P.carrier) (t : T ⟶ S), Ideal.Mem P b (t ≫ s ≫ I) ↔
        Locally T (fun V v => ∃ n : V ⟶ 𝒩.N, P.relates (v ≫ b) (lift n (v ≫ t) ≫ a))) ∧
      𝒩.IsChainSup (Ideal.obj P) (a ≫ (Ideal.yoneda P).arrow) (s ≫ I)) := by
  refine ((factors_countableIdeals I).mp hI).bind fun S s ⟨e, he⟩ => ?_
  refine (Ideal.inhabited P (s ≫ I)).map fun V v ⟨b₀, hb₀⟩ => ?_
  have he' := he.substitute v
  have hF : pull (P.carrier ◁ v) (pull (P.carrier ◁ s) (Family.changeParam (Ideal.family P) I)) =
      Family.changeParam (Ideal.family P) ((v ≫ s) ≫ I) := by
    change Family.changeParam (Family.changeParam (Family.changeParam _ I) s) v = _
    rw [Family.changeParam_comp, Family.changeParam_comp]
  rw [hF] at he'
  have hId := Ideal.isIdeal P ((v ≫ s) ≫ I)
  have hbm : (Family.changeParam (Ideal.family P) ((v ≫ s) ≫ I)).Factors (lift b₀ (𝟙 V)) := by
    rw [holds_pull, lift_whiskerLeft, Category.id_comp, Category.assoc]
    exact hb₀
  have k := cofinalChain_spec hle he' hId hbm
  have hmem : ∀ ⦃T : C⦄ (b : T ⟶ P.carrier) (t : T ⟶ V), Ideal.Mem P b (t ≫ (v ≫ s) ≫ I) ↔
      Locally T (fun W w => ∃ n : W ⟶ 𝒩.N,
        P.relates (w ≫ b) (lift n (w ≫ t) ≫ cofinalChain hle he' hId hbm)) := by
    intro T b t
    rw [← k.mem_iff hle he' hId hbm, holds_pull, lift_whiskerLeft]
  exact ⟨_, cofinalChain_increasing hle he' hId hbm, hmem, isChainSup_yoneda hmem⟩

end NumeralObject

end EffectiveDomainTheory
