import EffectiveDomainTheory.FunctionObject

/-!
# The object of enumerable subsets (§6.1.2)

The completion of §6.1 applies to the overt poset `Fin(N)` of finite decidable subsets of `N`,
ordered by inclusion (`EnumerableSubsets.basis`). It is a positive basis: overt, with a decidable,
hence `Σ`-classified, inclusion order (`EnumerableSubsets.isPositiveBasis`).

* **`W = F_Σ Fin(N)`** (`EnumerableSubsets.observed`) is the observed rounded completion of
  `(Fin(N), y)`. **Observations are the upper positive traces on finite subsets**: the Scott opens
  whose trace `B ↦ U(↓B)` is a positive upper predicate on `Fin(N)`
  (`EnumerableSubsets.factors_obs_iff`).
* **Union identifies the underlying semantic domain with `Ω^N`**: `I ↦ ⋃I`
  (`EnumerableSubsets.union`, `EnumerableSubsets.mem_union`) is an isomorphism of Ω-categories
  onto the subsets of `N` ordered by inclusion (`EnumerableSubsets.unionIso`). **An ideal is
  recovered as the family of finite subsets of its union** (`EnumerableSubsets.mem_iff_le_union`,
  by bounding finitely many witnesses), and `A = ⋃{B | B ⊆ A}`
  (`EnumerableSubsets.finSubsets`, `EnumerableSubsets.mem_union_finSubsets`). Directed unions
  become unions (`EnumerableSubsets.mem_union_sup`).
* **`W ≅ Σ^N`** (Proposition 4.49; `EnumerableSubsets.pointsIso`, with
  `EnumerableSubsets.sigmaPowerIso` reading `Σ^N ⊆ Ω^N` as the exponential). **Membership of a
  finite set is a finite conjunction of its element-membership predicates**
  (`EnumerableSubsets.finSubsets_points`); **conversely singleton tests recover the latter**:
  `x ∈ ⋃I ⇔ {x} ∈ I` (`EnumerableSubsets.mem_union_iff_singleton`,
  `EnumerableSubsets.union_sigma`).

`F` (`FunctionObject`) and `W` are obtained by the same canonical doctrine, with finite partial
graphs and finite subsets as their bases.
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
variable {Γ S T : C}

namespace EnumerableSubsets

open FinitePower

variable (𝒩 : NumeralObject C)

/-! ## The basis `Fin(N)` and the completion `W` -/

variable (ρ) in
/-- `Fin(N)`: the finite decidable subsets of `N`, ordered by inclusion. -/
abbrev basis : OmegaCat ρ := FinitePower.obj ρ 𝒩.N 𝒩

/-- **`Fin(N)` is an overt poset whose order is `Σ`-classified**, given an overt `N`: inclusion of
finite subsets is decidable because equality of numerals is. -/
theorem isPositiveBasis (hD : IsDominance ρ σ) (hbot : σ.Factors (Truth.bot ρ))
    (hN : Overt ρ σ 𝒩.N) : IsPositiveBasis σ (basis ρ 𝒩) where
  overt := FinitePower.overt 𝒩 hN hN
  classified := admissible_matrix 𝒩 hD hbot fun _ a b => 𝒩.decidable_eq a b

variable (ρ) in
/-- The algebraic presentation `(Fin(N), y)`: its completion is `Idl(Fin(N))`. -/
abbrev pres : ApproximationPresentation ρ where
  B := basis ρ 𝒩
  r := Ideal.yoneda _
  le_yoneda := le_rfl
  idempotent := Ideal.yoneda_extend _

theorem pres_eq : pres ρ 𝒩 = ApproximationPresentation.algebraic ρ (basis ρ 𝒩) := rfl

variable (ρ) in
/-- The carrier of `W`: the ideals of finite subsets of `N`. -/
abbrev carrier : C := (pres ρ 𝒩).rounded.carrier

theorem isSearchable (hD : IsDominance ρ σ) (hbot : σ.Factors (Truth.bot ρ))
    (hN : Overt ρ σ 𝒩.N) : (pres ρ 𝒩).IsSearchable σ :=
  (ApproximationPresentation.algebraic_isSearchable_iff (σ := σ) _).mpr
    ⟨(isPositiveBasis 𝒩 hD hbot hN).overt, (isPositiveBasis 𝒩 hD hbot hN).classified⟩

variable (σ) in
/-- **The object of enumerable subsets** `W = F_Σ Fin(N)`: the ideals of finite subsets, observed
by the Scott opens whose traces on the principal ideals `↓B` are `Σ`-valued, uniformly in `B`. -/
abbrev observed (hD : IsDominance ρ σ) : ObservedDcpo ρ σ where
  dcpo := (pres ρ 𝒩).completion
  obs := (pres ρ 𝒩).obs σ
  isObservation := (pres ρ 𝒩).obs_isObservation hD
  scott _ U hU := (((pres ρ 𝒩).factors_obs_iff U).mp hU).1

/-- `W` is the observed rounded completion of `(Fin(N), y)` (Lemma 4.39). -/
theorem observed_eq (hD : IsDominance ρ σ) : observed σ 𝒩 hD = (pres ρ 𝒩).observed hD := rfl

theorem pres_locus : (pres ρ 𝒩).locus = ⊤ :=
  ApproximationPresentation.algebraic_locus (basis ρ 𝒩)

theorem factors_locus (I : T ⟶ (Ideal.obj (basis ρ 𝒩)).carrier) : (pres ρ 𝒩).locus.Factors I := by
  rw [pres_locus]
  exact holds_top I

/-- **Observations are the upper positive traces on finite subsets**: `U` is an observation of `W`
iff it is Scott open and its trace `B ↦ U(↓B)` is a positive upper predicate on `Fin(N)`. -/
theorem factors_obs_iff (U : Γ ⟶ (Upper.obj (pres ρ 𝒩).rounded).carrier) :
    ((pres ρ 𝒩).obs σ).Factors U ↔ Upper.IsScott (pres ρ 𝒩).completion U ∧
      (Positive.uppers σ (basis ρ 𝒩)).Factors (U ≫ (pres ρ 𝒩).traceMap.arrow) :=
  (pres ρ 𝒩).factors_obs_iff U

/-! ## The union of an ideal -/

variable (ρ) in
/-- `x ∈ ⋃I ⇔ ∃B ∈ I. x ∈ B`, in the variables `(x, I)`. -/
def unionFamily : Subobject (𝒩.N ⊗ carrier ρ 𝒩) :=
  existsOn (basis ρ 𝒩).carrier
    (pull (lift (fst _ _) (snd _ _ ≫ snd _ _ ≫ (pres ρ 𝒩).locus.arrow))
        (Ideal.family (pres ρ 𝒩).B) ⊓
      pull (lift (snd _ _ ≫ fst _ _) (fst _ _ ≫ (finite ρ 𝒩.N 𝒩).arrow)) (Family.universal ρ _))

variable (ρ) in
/-- **The union** `⋃I` of an ideal of finite subsets. -/
def union : carrier ρ 𝒩 ⟶ Power (Ω := Ω) 𝒩.N := classify ρ (unionFamily ρ 𝒩)

theorem mem_union (x : T ⟶ 𝒩.N) (I : T ⟶ carrier ρ 𝒩) :
    Mem ρ x (I ≫ union ρ 𝒩) ↔ Locally T (fun S e =>
      ∃ B : S ⟶ (basis ρ 𝒩).carrier, (pres ρ 𝒩).Mem B (e ≫ I) ∧
        Mem ρ (e ≫ x) (B ≫ (finite ρ 𝒩.N 𝒩).arrow)) := by
  rw [union, mem_classify, Family.Holds, unionFamily, holds_existsOn]
  simp only [holds_inf, holds_pull, comp_lift, lift_fst, lift_snd_assoc,
    lift_fst_assoc, ApproximationPresentation.Mem, Ideal.Mem, Mem, Family.Holds, Category.assoc]

/-- Every member of `I` is contained in `⋃I`. -/
theorem mem_union_of_mem {B : T ⟶ (basis ρ 𝒩).carrier} {I : T ⟶ carrier ρ 𝒩}
    (hB : (pres ρ 𝒩).Mem B I) {x : T ⟶ 𝒩.N} (hx : Mem ρ x (B ≫ (finite ρ 𝒩.N 𝒩).arrow)) :
    Mem ρ x (I ≫ union ρ 𝒩) :=
  (mem_union 𝒩 x I).mpr (Locally.here ⟨B, by rwa [Category.id_comp], by rwa [Category.id_comp]⟩)

/-! ## Singletons -/

variable (ρ) in
/-- The singleton `{x}` as a finite subset. -/
def singleton : 𝒩.N ⟶ (basis ρ 𝒩).carrier :=
  lift (toUnit _ ≫ emptyFin (ρ := ρ) (X := 𝒩.N) 𝒩) (𝟙 _) ≫ adjoinFin 𝒩

theorem mem_singleton_iff (y x : T ⟶ 𝒩.N) :
    Mem ρ y ((x ≫ singleton ρ 𝒩) ≫ (finite ρ 𝒩.N 𝒩).arrow) ↔ y = x := by
  have e : (x ≫ singleton ρ 𝒩) ≫ (finite ρ 𝒩.N 𝒩).arrow =
      lift (toUnit T ≫ empty ρ 𝒩.N) x ≫ adjoin ρ 𝒩.N := by
    have h₁ : x ≫ toUnit 𝒩.N ≫ emptyFin 𝒩 ≫ (finite ρ 𝒩.N 𝒩).arrow = toUnit T ≫ empty ρ 𝒩.N := by
      rw [emptyFin_arrow, ← Category.assoc, toUnit_unique (x ≫ toUnit _) (toUnit T)]
    rw [singleton, Category.assoc, Category.assoc, ← Category.assoc x, comp_lift, adjoinFin_arrow,
      Category.comp_id]
    simp only [Category.assoc]
    rw [h₁]
  rw [e]
  constructor
  · intro h
    have k := mem_adjoin_cases h (pull (lift y x) (graph (𝟙 _)))
      (fun S' d hd => ((mem_empty (d ≫ y) (d ≫ toUnit T)).mp (by
        simpa only [Category.assoc] using hd)).factors _ _)
      (fun S' d hd => by rw [holds_pull, comp_lift, factors_graph_id]; exact hd)
    rwa [holds_pull, Category.id_comp, factors_graph_id] at k
  · rintro rfl
    exact mem_adjoin_self _ _

/-- **Singleton tests recover element membership**: `x ∈ ⋃I ⇔ {x} ∈ I`. -/
theorem mem_union_iff_singleton (x : T ⟶ 𝒩.N) (I : T ⟶ carrier ρ 𝒩) :
    Mem ρ x (I ≫ union ρ 𝒩) ↔ (pres ρ 𝒩).Mem (x ≫ singleton ρ 𝒩) I := by
  constructor
  · intro h
    obtain ⟨S, e, he, B, hB, hxB⟩ := (mem_union 𝒩 x I).mp h
    have := he
    apply ApproximationPresentation.Mem.reflect e
    refine Ideal.lower _ ((obj_relates 𝒩 _ _).mpr fun S' d y hy => ?_)
      (by simpa only [ApproximationPresentation.Mem, Category.assoc] using hB)
    have hy' := (mem_singleton_iff 𝒩 y (d ≫ e ≫ x)).mp (by simpa only [Category.assoc] using hy)
    rw [hy']
    simpa only [Category.assoc] using hxB.reindex d
  · intro h
    exact mem_union_of_mem 𝒩 h ((mem_singleton_iff 𝒩 x x).mpr rfl)

/-- **An ideal is the family of finite subsets of its union**: finitely many witnesses in `I` are
bounded by one member, by directedness. -/
theorem mem_iff_le_union (B : T ⟶ (basis ρ 𝒩).carrier) (I : T ⟶ carrier ρ 𝒩) :
    (pres ρ 𝒩).Mem B I ↔ ∀ ⦃S : C⦄ (e : S ⟶ T) (x : S ⟶ 𝒩.N),
      Mem ρ x (e ≫ B ≫ (finite ρ 𝒩.N 𝒩).arrow) → Mem ρ x (e ≫ I ≫ union ρ 𝒩) := by
  constructor
  · intro hB S e x hx
    rw [← Category.assoc]
    exact mem_union_of_mem 𝒩 (ApproximationPresentation.Mem.reindex hB e)
      (by rwa [Category.assoc])
  · intro h
    let K : Subobject (𝒩.N ⊗ (basis ρ 𝒩).carrier) :=
      pull (𝒩.N ◁ (finite ρ 𝒩.N 𝒩).arrow) (Family.universal ρ _)
    have hK : ∀ {T : C} (x : T ⟶ 𝒩.N) (c : T ⟶ (basis ρ 𝒩).carrier),
        K.Factors (lift x c) ↔ Mem ρ x (c ≫ (finite ρ 𝒩.N 𝒩).arrow) := by
      intro T x c
      rw [holds_pull, lift_whiskerLeft]
    have hup : ∀ ⦃T : C⦄ (x : T ⟶ 𝒩.N) {a b : T ⟶ (basis ρ 𝒩).carrier},
        (basis ρ 𝒩).relates a b → K.Factors (lift x a) → K.Factors (lift x b) := by
      intro T x a b hab ha
      have k := (obj_relates 𝒩 a b).mp hab (𝟙 T) x (by
        simpa only [Category.id_comp] using (hK x a).mp ha)
      exact (hK x b).mpr (by simpa only [Category.id_comp] using k)
    have hb := exists_bound 𝒩 K hup (Subobject.factors_comp_arrow B)
      (I ≫ (pres ρ 𝒩).locus.arrow) fun S e x hx => by
        have k := h e x hx
        rw [← Category.assoc, mem_union] at k
        refine k.map fun S' d ⟨c, hc, hxc⟩ => ⟨c, ?_, (hK _ c).mpr hxc⟩
        simpa only [ApproximationPresentation.Mem, Category.assoc] using hc
    obtain ⟨S, d, hd, c, hc, hBc⟩ := hb
    have := hd
    apply ApproximationPresentation.Mem.reflect d
    refine Ideal.lower _ ((obj_relates 𝒩 _ _).mpr fun S' e x hx => ?_)
      (by simpa only [ApproximationPresentation.Mem, Category.assoc] using hc)
    have k := (holds_forallMem K _ c).mp hBc e x (by
      simpa only [Category.assoc] using hx)
    simpa only [Category.assoc] using (hK _ _).mp k

/-! ## The finite subsets of a subset -/

/-- `{B | B ⊆ A}`, in the variables `(B, A)`. -/
private def subFamily (ρ : SubobjectRepresentableBy Ω) (𝒩 : NumeralObject C) :
    Subobject ((basis ρ 𝒩).carrier ⊗ Power (Ω := Ω) 𝒩.N) :=
  pull ((finite ρ 𝒩.N 𝒩).arrow ▷ _) (forallMem ρ (Family.universal ρ 𝒩.N))

private theorem holds_subFamily (B : T ⟶ (basis ρ 𝒩).carrier) (A : T ⟶ Power (Ω := Ω) 𝒩.N) :
    Family.Holds (subFamily ρ 𝒩) B A ↔ ∀ ⦃S : C⦄ (e : S ⟶ T) (x : S ⟶ 𝒩.N),
      Mem ρ x (e ≫ B ≫ (finite ρ 𝒩.N 𝒩).arrow) → Mem ρ x (e ≫ A) := by
  rw [Family.Holds, subFamily, holds_pull, lift_whiskerRight, holds_forallMem]

/-- The finite subsets of a subset form an ideal: the empty subset supplies inhabitedness and
binary union supplies directedness. -/
private theorem subFamily_isIdeal : Ideal.IsIdeal (basis ρ 𝒩) (subFamily ρ 𝒩) where
  lower j a b hab hb := (holds_subFamily 𝒩 a j).mpr fun S e x hx =>
    (holds_subFamily 𝒩 b j).mp hb e x ((obj_relates 𝒩 a b).mp hab e x hx)
  inhabited j := Locally.here ⟨toUnit _ ≫ emptyFin 𝒩, (holds_subFamily 𝒩 _ _).mpr
    fun S e x hx => by
      have hx' : Mem ρ x ((e ≫ toUnit _) ≫ empty ρ 𝒩.N) := by
        simpa only [Category.assoc, emptyFin_arrow] using hx
      exact ((mem_empty x _).mp hx').factors _ _⟩
  directed j a b ha hb := by
    have hu := union_finite 𝒩 (Subobject.factors_comp_arrow a) (Subobject.factors_comp_arrow b)
    let c := (finite ρ 𝒩.N 𝒩).factorThru _ hu
    have hc : c ≫ (finite ρ 𝒩.N 𝒩).arrow =
        lift (a ≫ (finite ρ 𝒩.N 𝒩).arrow) (b ≫ (finite ρ 𝒩.N 𝒩).arrow) ≫ FinitePower.union ρ _ :=
      Subobject.factorThru_arrow _ _ _
    refine Locally.here ⟨c, ?_, ?_, ?_⟩
    · rw [Category.id_comp]
      refine (holds_subFamily 𝒩 c j).mpr fun S e x hx => ?_
      rw [hc, comp_union] at hx
      have k := mem_union_cases hx (pull (lift x (e ≫ j)) (Family.universal ρ _))
        (fun S' d hd => by
          rw [holds_pull, comp_lift]
          have k := (holds_subFamily 𝒩 a j).mp ha (d ≫ e) (d ≫ x) (by
            simpa only [Category.assoc] using hd)
          simpa only [Category.assoc] using k)
        (fun S' d hd => by
          rw [holds_pull, comp_lift]
          have k := (holds_subFamily 𝒩 b j).mp hb (d ≫ e) (d ≫ x) (by
            simpa only [Category.assoc] using hd)
          simpa only [Category.assoc] using k)
      rwa [holds_pull, Category.id_comp] at k
    · rw [Category.id_comp]
      refine (obj_relates 𝒩 a c).mpr fun S e x hx => ?_
      rw [hc, comp_union]
      exact mem_union_left _ hx
    · rw [Category.id_comp]
      refine (obj_relates 𝒩 b c).mpr fun S e x hx => ?_
      rw [hc, comp_union]
      exact mem_union_right _ hx

variable (ρ) in
/-- **The finite subsets of a subset**, as an ideal of `Fin(N)`. -/
def finSubsets : Power (Ω := Ω) 𝒩.N ⟶ carrier ρ 𝒩 :=
  (pres ρ 𝒩).locus.factorThru
    (Ideal.encode (basis ρ 𝒩) (subFamily ρ 𝒩) (subFamily_isIdeal 𝒩)) (factors_locus 𝒩 _)

theorem mem_finSubsets (B : T ⟶ (basis ρ 𝒩).carrier) (A : T ⟶ Power (Ω := Ω) 𝒩.N) :
    (pres ρ 𝒩).Mem B (A ≫ finSubsets ρ 𝒩) ↔ ∀ ⦃S : C⦄ (e : S ⟶ T) (x : S ⟶ 𝒩.N),
      Mem ρ x (e ≫ B ≫ (finite ρ 𝒩.N 𝒩).arrow) → Mem ρ x (e ≫ A) := by
  change Ideal.Mem (basis ρ 𝒩) B ((A ≫ finSubsets ρ 𝒩) ≫ (pres ρ 𝒩).locus.arrow) ↔ _
  rw [finSubsets, Category.assoc, Subobject.factorThru_arrow, Ideal.mem_encode, holds_subFamily]

/-- `⋃{B | B ⊆ A} = A`, by singletons. -/
theorem mem_union_finSubsets (x : T ⟶ 𝒩.N) (A : T ⟶ Power (Ω := Ω) 𝒩.N) :
    Mem ρ x ((A ≫ finSubsets ρ 𝒩) ≫ union ρ 𝒩) ↔ Mem ρ x A := by
  rw [mem_union_iff_singleton, mem_finSubsets]
  constructor
  · intro h
    simpa only [Category.id_comp] using h (𝟙 T) x (by
      rw [Category.id_comp, mem_singleton_iff])
  · intro h S e y hy
    rw [← Category.assoc e (x ≫ singleton ρ 𝒩), ← Category.assoc e x, mem_singleton_iff] at hy
    rw [hy]
    exact h.reindex e

/-! ## Union identifies `W` with `Ω^N` -/

variable (ρ) in
/-- `Ω^N`, ordered by inclusion. -/
abbrev subsets : OmegaCat ρ := Family.inclusionCategory ρ (Family.universal ρ 𝒩.N)

theorem subsets_relates (A A' : T ⟶ (subsets ρ 𝒩).carrier) :
    (subsets ρ 𝒩).relates A A' ↔ ∀ ⦃S : C⦄ (e : S ⟶ T) (x : S ⟶ 𝒩.N),
      Mem ρ x (e ≫ A) → Mem ρ x (e ≫ A') :=
  Family.inclusion_relates _ A A'

variable (ρ) in
/-- **Union identifies the underlying semantic domain of `W` with `Ω^N`**, by `I ↦ ⋃I`. An ideal
is recovered as the family of finite subsets of its union. -/
def unionIso : (pres ρ 𝒩).rounded ≅ subsets ρ 𝒩 where
  hom := OmegaFunctor.ofArrow (union ρ 𝒩) fun T I J hIJ =>
    (subsets_relates 𝒩 _ _).mpr fun S e x hx => by
      rw [← Category.assoc, mem_union] at hx ⊢
      refine hx.map fun S' d ⟨B, hB, hxB⟩ => ⟨B, ?_, hxB⟩
      have k := ((pres ρ 𝒩).rounded_relates I J).mp hIJ (d ≫ e) B (by
        simpa only [Category.assoc] using hB)
      simpa only [Category.assoc] using k
  inv := OmegaFunctor.ofArrow (finSubsets ρ 𝒩) fun T A A' hAA' =>
    ((pres ρ 𝒩).rounded_relates _ _).mpr fun S e B hB => by
      rw [← Category.assoc, mem_finSubsets] at hB ⊢
      intro S' d x hx
      have k := (subsets_relates 𝒩 A A').mp hAA' (d ≫ e) x (by
        simpa only [Category.assoc] using hB d x hx)
      simpa only [Category.assoc] using k
  hom_inv_id := by
    apply OmegaFunctor.ext
    apply (pres ρ 𝒩).rounded_ext
    intro T e B
    simp only [OmegaFunctor.arrow_comp, OmegaFunctor.arrow_id, Category.comp_id]
    rw [← Category.assoc, mem_finSubsets, mem_iff_le_union]
  inv_hom_id := by
    apply OmegaFunctor.ext
    apply FinitePower.ext (ρ := ρ)
    intro T e x
    simp only [OmegaFunctor.arrow_comp, OmegaFunctor.arrow_id, Category.comp_id]
    simpa only [Category.assoc] using mem_union_finSubsets (ρ := ρ) 𝒩 x e

theorem unionIso_hom_arrow : (unionIso ρ 𝒩).hom.arrow = union ρ 𝒩 := rfl

theorem unionIso_inv_arrow : (unionIso ρ 𝒩).inv.arrow = finSubsets ρ 𝒩 := rfl

/-- **Directed unions become unions**: `⋃(⋁K) = ⋃_{I ∈ K} ⋃I`. -/
theorem mem_union_sup (K : T ⟶ (Ideal.obj (pres ρ 𝒩).rounded).carrier) (x : T ⟶ 𝒩.N) :
    Mem ρ x ((K ≫ (pres ρ 𝒩).sup.arrow) ≫ union ρ 𝒩) ↔ Locally T (fun S e =>
      ∃ I : S ⟶ carrier ρ 𝒩, Ideal.Mem (pres ρ 𝒩).rounded I (e ≫ K) ∧
        Mem ρ (e ≫ x) (I ≫ union ρ 𝒩)) := by
  rw [mem_union]
  constructor
  · refine fun h => h.bind fun S e ⟨B, hB, hxB⟩ => ?_
    rw [← Category.assoc, ApproximationPresentation.mem_sup] at hB
    refine hB.map fun S' d ⟨I, hI, hBI⟩ => ⟨I, by simpa only [Category.assoc] using hI,
      mem_union_of_mem 𝒩 hBI (by simpa only [Category.assoc] using hxB.reindex d)⟩
  · refine fun h => h.bind fun S e ⟨I, hI, hxI⟩ => ?_
    rw [mem_union] at hxI
    refine hxI.map fun S' d ⟨B, hB, hxB⟩ => ⟨B, ?_, by simpa only [Category.assoc] using hxB⟩
    have k : (pres ρ 𝒩).Mem B ((d ≫ e ≫ K) ≫ (pres ρ 𝒩).sup.arrow) :=
      ((pres ρ 𝒩).mem_sup _ B).mpr (Locally.here ⟨d ≫ I, by
        simpa only [Category.id_comp] using Ideal.mem_reindex _ hI d,
        by rwa [Category.id_comp]⟩)
    simpa only [Category.assoc] using k

/-! ## Effective points: `W ≅ Σ^N` -/

open ObservedDcpo (pts)

section Points

variable (hD : IsDominance ρ σ) (hbot : σ.Factors (Truth.bot ρ)) (hN : Overt ρ σ 𝒩.N)

include hbot hN in
/-- `PtΣ(W)` is the object of `Σ`-classified ideals (Theorem 4.41). -/
theorem pts_eq : pts (observed σ 𝒩 hD) = (pres ρ 𝒩).sigmaRounded σ :=
  ApproximationPresentation.points_eq hD (isSearchable 𝒩 hD hbot hN)

/-- `x ∈ ⋃I ⇔ {x} ∈ I`, as subobjects. -/
theorem family_union (I : Γ ⟶ carrier ρ 𝒩) :
    family ρ (I ≫ union ρ 𝒩) = pull (singleton ρ 𝒩 ▷ Γ) ((pres ρ 𝒩).memberFamily I) := by
  apply eq_of_holds
  intro T k
  rw [← lift_comp_fst_snd k, holds_pull, lift_whiskerRight]
  change Family.Holds (family ρ (I ≫ union ρ 𝒩)) _ _ ↔
    Family.Holds ((pres ρ 𝒩).memberFamily I) _ _
  rw [holds_family, ApproximationPresentation.holds_memberFamily]
  simpa only [Category.assoc] using
    mem_union_iff_singleton (ρ := ρ) 𝒩 (k ≫ fst _ _) ((k ≫ snd _ _) ≫ I)

include hbot hN in
/-- **The union of an effective point is `Σ`-classified**, by singleton tests. -/
theorem union_sigma (I : Γ ⟶ carrier ρ 𝒩) (hI : (pts (observed σ 𝒩 hD)).Factors I) :
    (sigmaPower σ 𝒩.N).Factors (I ≫ union ρ 𝒩) := by
  rw [pts_eq 𝒩 hD hbot hN, ApproximationPresentation.factors_sigmaRounded_iff] at hI
  rw [factors_sigmaPower_iff, family_union]
  exact admissible_pullback ρ σ _ hI

include hbot hN in
/-- **The finite subsets of a `Σ`-subset form an effective point**: membership of a finite set is
a finite conjunction of its element-membership predicates. -/
theorem finSubsets_points (A : Γ ⟶ Power (Ω := Ω) 𝒩.N) (hA : (sigmaPower σ 𝒩.N).Factors A) :
    (pts (observed σ 𝒩 hD)).Factors (A ≫ finSubsets ρ 𝒩) := by
  rw [pts_eq 𝒩 hD hbot hN, ApproximationPresentation.factors_sigmaRounded_iff]
  rw [factors_sigmaPower_iff] at hA
  have hK : ∀ ⦃T : C⦄ (x : T ⟶ 𝒩.N) (γ : T ⟶ Γ),
      σ.Factors (lift x γ ≫ Truth.name ρ (family ρ A)) := by
    intro T x γ
    refine holds_precomp ?_ _
    rw [Truth.sigma_iff_admissible, Truth.homEquiv_name]
    exact hA
  have hall := FinitePower.forallMem_sigma 𝒩 hD hK
    (Subobject.factors_comp_arrow (fst (basis ρ 𝒩).carrier Γ)) (snd _ Γ)
  have hm : (pres ρ 𝒩).memberFamily (A ≫ finSubsets ρ 𝒩) =
      ρ.homEquiv (lift (fst _ _ ≫ (finite ρ 𝒩.N 𝒩).arrow) (snd _ _) ≫
        Truth.name ρ (FinitePower.forallMem ρ (family ρ A))) := by
    rw [← Truth.name_pull, Truth.homEquiv_name]
    apply eq_of_holds
    intro T k
    rw [← lift_comp_fst_snd k]
    refine (ApproximationPresentation.holds_memberFamily (R := pres ρ 𝒩) _ _ _).trans ?_
    rw [← Category.assoc, mem_finSubsets, holds_pull, comp_lift, lift_fst_assoc, lift_snd,
      holds_forallMem]
    refine forall_congr' fun S => forall_congr' fun e => forall_congr' fun x =>
      imp_congr (by rw [Category.assoc]) ?_
    change _ ↔ Family.Holds (family ρ A) x _
    rw [holds_family]
    simp only [Category.assoc]
  rw [hm, ← Truth.sigma_iff_admissible]
  exact hall

variable (σ) in
/-- `PtΣ(W) → Σ^N`, `I ↦ ⋃I`. -/
def pointsHom : (pts (observed σ 𝒩 hD) : C) ⟶ (sigmaPower σ 𝒩.N : C) :=
  (sigmaPower σ 𝒩.N).factorThru ((pts (observed σ 𝒩 hD)).arrow ≫ union ρ 𝒩)
    (union_sigma 𝒩 hD hbot hN _ (by
      simpa only [Category.id_comp] using
        Subobject.factors_comp_arrow (P := pts (observed σ 𝒩 hD)) (𝟙 _)))

variable (σ) in
/-- `Σ^N → PtΣ(W)`, `A ↦ {B | B ⊆ A}`. -/
def pointsInv : (sigmaPower σ 𝒩.N : C) ⟶ (pts (observed σ 𝒩 hD) : C) :=
  (pts (observed σ 𝒩 hD)).factorThru ((sigmaPower σ 𝒩.N).arrow ≫ finSubsets ρ 𝒩)
    (finSubsets_points 𝒩 hD hbot hN _ (by
      simpa only [Category.id_comp] using
        Subobject.factors_comp_arrow (P := sigmaPower σ 𝒩.N) (𝟙 _)))

theorem pointsHom_arrow : pointsHom σ 𝒩 hD hbot hN ≫ (sigmaPower σ 𝒩.N).arrow =
    (pts (observed σ 𝒩 hD)).arrow ≫ union ρ 𝒩 :=
  Subobject.factorThru_arrow _ _ _

theorem pointsInv_arrow : pointsInv σ 𝒩 hD hbot hN ≫ (pts (observed σ 𝒩 hD)).arrow =
    (sigmaPower σ 𝒩.N).arrow ≫ finSubsets ρ 𝒩 :=
  Subobject.factorThru_arrow _ _ _

variable (σ) in
/-- **`W ≅ Σ^N`** (Proposition 4.49): the effective points of `W` are the `Σ`-subsets of `N`,
by `I ↦ ⋃I` with inverse `A ↦ {B | B ⊆ A}`. -/
def pointsIso : (pts (observed σ 𝒩 hD) : C) ≅ (sigmaPower σ 𝒩.N : C) where
  hom := pointsHom σ 𝒩 hD hbot hN
  inv := pointsInv σ 𝒩 hD hbot hN
  hom_inv_id := by
    apply (cancel_mono (pts (observed σ 𝒩 hD)).arrow).mp
    have h := congrArg OmegaFunctor.arrow (unionIso ρ 𝒩).hom_inv_id
    simp only [OmegaFunctor.arrow_comp, OmegaFunctor.arrow_id, unionIso_hom_arrow,
      unionIso_inv_arrow] at h
    rw [Category.assoc, pointsInv_arrow, ← Category.assoc, pointsHom_arrow, Category.assoc, h,
      Category.comp_id, Category.id_comp]
  inv_hom_id := by
    apply (cancel_mono (sigmaPower σ 𝒩.N).arrow).mp
    have h := congrArg OmegaFunctor.arrow (unionIso ρ 𝒩).inv_hom_id
    simp only [OmegaFunctor.arrow_comp, OmegaFunctor.arrow_id, unionIso_hom_arrow,
      unionIso_inv_arrow] at h
    rw [Category.assoc, pointsHom_arrow, ← Category.assoc, pointsInv_arrow, Category.assoc, h,
      Category.comp_id, Category.id_comp]

/-- `Σ^N`, read as the exponential `(ihom N).obj Σ`. -/
def sigmaPowerIso : (sigmaPower σ 𝒩.N : C) ≅ (ihom 𝒩.N).obj (σ : C) :=
  Subobject.underlyingIso _

end Points

end EnumerableSubsets

end EffectiveDomainTheory
