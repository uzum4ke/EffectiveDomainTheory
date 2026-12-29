import EffectiveDomainTheory.DomainTheory.RoundedComparison

/-!
# Semidecidable trace objects and their two spectra (§21.1)

Let `(B, r)` be an effective basis. The *semidecidable trace object* is

  `Γ_r = {u : B → Σ | u(b) = ∃a [u(a) ∧ ρ(a, b)]}`,

the rounded `Σ`-valued upper predicates on `B` (`traceLocus`). It is closed under
`Σ`-constants, finite meets and joins of overt subfamilies, which is to say it is an
observation structure on `B` (`traceLocus_isObservation`). We put `δ_a(b) = ρ(a, b)`
(`delta`).

For `V = Σ` or `V = Ω`, `Spec_V(Γ_r)` is the object of monotone maps `Γ_r → V` that
preserve finite meets, overt-indexed joins and `Σ`-constants. For `V = Ω` the constants
are interpreted through `i : Σ ↪ Ω`. We build both objects for any observation
structure `O`, since the construction uses only the operations of `O`.

* `Spec_Ω(O)` (`spec`) is a subobject of `Ω^O`. It is cut out by a bounded formula
  (`condition`) whose join clause quantifies internally over `OvertΣ ⊆ P(O)` of
  §13. Its generalized elements are exactly the families satisfying
  `IsSpectral`.
* `Spec_Σ(O)` (`sigmaSpec`) is the subobject of `Σ^O` whose composite with `i` lies in
  `Spec_Ω(O)`. The map `i ∘ − : Spec_Σ(O) → Spec_Ω(O)` is `postcompose`, the restriction
  of `(ihom O).map i`. Defining `Spec_Σ` as this pullback is legitimate because `i`
  preserves and reflects the order, finite meets and overt-indexed joins: an overt
  existential of `Σ`-values is computed in `Σ`. A `Σ`-valued map therefore preserves the
  operations in `Σ` exactly when its composite with `i` preserves them in `Ω`.

*Theorem 21.2* (`specIso`, `sigmaSpecIso`, `sigmaSpecIso_comm`):
`Spec_Ω(Γ_r) ≅ D_r` and `Spec_Σ(Γ_r) ≅ PtΣ D_r`, compatibly with `i ∘ −` and the
effective-point inclusion. The maps are `χ_I(u) = ∃b [I(b) ∧ u(b)]` and
`I_χ(a) = χ(δ_a)`. The identities (21.1)–(21.3) and the trace expansion
`u = ⋁_b u(b) ∧ δ_b` are `deltaJoin_top`, `deltaJoin_approx`, `deltaJoin_pair` and
`deltaJoin_expand`. Each is written as the join of the overt family
`{δ_b | φ(b)}` with `φ` a `Σ`-subfamily of the overt basis.

*Corollary 21.3* (`semidecidableDuality`): effective Scott maps `D_r → D_s` are in bijection
with the maps `Γ_s → Γ_r` that preserve finite meets, overt joins and `Σ`-constants
(`IsHom`). The forward map is inverse image on observations, transported through
Definition 19.7 (`inverseImage`). The backward map takes `h` to the ideal extension of
the matrix `m(b, c) = h(δ_c)(b)` (`matrix`, `mem_matrix`). The correspondence is
contravariantly functorial (`semidecidableDuality_id`, `semidecidableDuality_comp`). Composition
is composition of inverse images. On matrices it is the overt relational convolution of
Theorem 20.1 (`matrix_comp`, with `semidecidableDuality_matrix` and `effectiveEquiv_comp`).
A trace homomorphism recovers the matrix of its map (`semidecidableDuality_matrix`).

The hypothesis that `Γ_r` is an observation structure is carried as a parameter `hO`. It
is always supplied by `traceLocus_isObservation hD`.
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

namespace Family

omit [MonoidalClosed C] in
/-- Images of families commute with substitution of the parameter (Beck–Chevalley). -/
theorem changeParam_image {A B J : C} (f : A ⟶ B) (S : Subobject (A ⊗ J)) (g : Γ ⟶ J) :
    changeParam (image f S) g = image f (changeParam S g) := by
  apply Matrix.eq_of_pairs
  intro T b t
  change Holds _ b t ↔ Holds _ b t
  rw [holds_changeParam, holds_image, holds_image]
  simp only [holds_changeParam, Category.assoc]

end Family

omit [MonoidalClosed C] in
/-- A `Σ`-classified subfamily of an overt object is an overt family. -/
theorem OvertFamily.of_admissible (hD : IsDominance ρ σ) {B T : C} (hB : Overt ρ σ B)
    {S : Subobject (B ⊗ T)} (hS : Admissible ρ σ S) : OvertFamily ρ σ S :=
  (relativelyOvert_mono hD S.arrow (by simpa only [Subobject.mk_arrow] using hS)).comp
    (hB.projection T)

/-! ## The operations of an observation structure -/

namespace ObservationAlgebra

variable {P : OmegaCat ρ} {O : Subobject (Upper.obj P).carrier}
variable (hO : IsObservationStructure σ P O)

/-- The `Σ`-constants `p ↦ (b ↦ p)` of `O`. -/
def const : (σ : C) ⟶ (O : C) :=
  O.factorThru (σ.arrow ≫ Upper.constant P) (by
    have h := hO.constant (toUnit (σ : C)) (𝟙 _)
    rw [holds_globalFamily, Category.id_comp] at h
    exact h)

@[reassoc (attr := simp)] theorem const_arrow :
    const hO ≫ O.arrow = σ.arrow ≫ Upper.constant P :=
  Subobject.factorThru_arrow ..

/-- The top element of `O`. -/
def top : 𝟙_ C ⟶ (O : C) :=
  O.factorThru (Upper.top P) (by
    have h := hO.top (𝟙 (𝟙_ C))
    rw [holds_globalFamily] at h
    simpa only [toUnit_unique (toUnit (𝟙_ C)) (𝟙 _), Category.id_comp] using h)

@[reassoc (attr := simp)] theorem top_arrow : top hO ≫ O.arrow = Upper.top P :=
  Subobject.factorThru_arrow ..

/-- Binary meets in `O`. -/
def meet : (O : C) ⊗ (O : C) ⟶ (O : C) :=
  O.factorThru (lift (fst _ _ ≫ O.arrow) (snd _ _ ≫ O.arrow) ≫ Upper.meet P) (by
    have h := hO.meet (toUnit _)
      ((holds_globalFamily ..).mpr (Subobject.factors_comp_arrow (fst (O : C) (O : C))))
      ((holds_globalFamily ..).mpr (Subobject.factors_comp_arrow (snd (O : C) (O : C))))
    rwa [holds_globalFamily] at h)

@[reassoc (attr := simp)] theorem meet_arrow :
    meet hO ≫ O.arrow = lift (fst _ _ ≫ O.arrow) (snd _ _ ≫ O.arrow) ≫ Upper.meet P :=
  Subobject.factorThru_arrow ..

theorem lift_meet_arrow (u v : Γ ⟶ (O : C)) :
    (lift u v ≫ meet hO) ≫ O.arrow = lift (u ≫ O.arrow) (v ≫ O.arrow) ≫ Upper.meet P := by
  rw [Category.assoc, meet_arrow, ← Category.assoc, comp_lift, lift_fst_assoc, lift_snd_assoc]

theorem image_factors {T : C} (S : Subobject ((O : C) ⊗ T)) ⦃T' : C⦄ (e : T' ⟶ T)
    (U : T' ⟶ (Upper.obj P).carrier) (hU : Family.Holds (Family.image O.arrow S) U e) :
    O.Factors U := by
  obtain ⟨W, d, hd, a, ha, -⟩ := (Family.holds_image ..).mp hU
  exact holds_of_cover d (by rw [← ha]; exact Subobject.factors_comp_arrow a)

/-- The join of an overt subfamily `S` of `O`, computed in `Up(P)`. -/
def union {T : C} (S : Subobject ((O : C) ⊗ T)) (hS : OvertFamily ρ σ S) : T ⟶ (O : C) :=
  O.factorThru (Upper.union P (Family.image O.arrow S)) (by
    have h := hO.union (toUnit T) (Family.image O.arrow S)
      (fun T' e U hU => (holds_globalFamily ..).mpr (image_factors S e U hU))
      (hS.image O.arrow)
    rwa [holds_globalFamily] at h)

@[reassoc (attr := simp)] theorem union_arrow {T : C} (S : Subobject ((O : C) ⊗ T))
    (hS : OvertFamily ρ σ S) :
    union hO S hS ≫ O.arrow = Upper.union P (Family.image O.arrow S) :=
  Subobject.factorThru_arrow ..

theorem mem_union {T : C} (S : Subobject ((O : C) ⊗ T)) (hS : OvertFamily ρ σ S)
    (p : Δ ⟶ P.carrier) (j : Δ ⟶ T) :
    Upper.Mem P p (j ≫ union hO S hS ≫ O.arrow) ↔ Locally Δ (fun _ e =>
      ∃ u : _ ⟶ (O : C), Family.Holds S u (e ≫ j) ∧ Upper.Mem P (e ≫ p) (u ≫ O.arrow)) := by
  rw [union_arrow, Upper.mem_union_image]

theorem union_congr {T : C} {S S' : Subobject ((O : C) ⊗ T)} (h : S = S')
    (hS : OvertFamily ρ σ S) (hS' : OvertFamily ρ σ S') : union hO S hS = union hO S' hS' := by
  subst h
  rfl

theorem union_substitute {T : C} (S : Subobject ((O : C) ⊗ T)) (hS : OvertFamily ρ σ S)
    (g : Δ ⟶ T) : g ≫ union hO S hS = union hO (Family.changeParam S g) (hS.changeParam g) := by
  apply (cancel_mono O.arrow).mp
  rw [Category.assoc, union_arrow, union_arrow, Upper.union_substitute, Family.changeParam_image]

theorem upper_ext {u v : Γ ⟶ (O : C)}
    (h : ∀ ⦃T : C⦄ (e : T ⟶ Γ) (p : T ⟶ P.carrier),
      Upper.Mem P p (e ≫ u ≫ O.arrow) ↔ Upper.Mem P p (e ≫ v ≫ O.arrow)) : u = v :=
  (cancel_mono O.arrow).mp (Upper.ext P fun _ e p => by
    simpa only [Category.assoc] using h e p)

theorem mem_const_arrow {T : C} (p : Δ ⟶ P.carrier) (x : Δ ⟶ T) (s : T ⟶ (σ : C)) :
    Upper.Mem P p (x ≫ (s ≫ const hO) ≫ O.arrow) ↔ Truth.Holds ρ (x ≫ s ≫ σ.arrow) := by
  have h := Upper.mem_constant P p (x ≫ s ≫ σ.arrow)
  simpa only [Category.assoc, const_arrow] using h

theorem mem_top_arrow {T : C} (p : Δ ⟶ P.carrier) (x : Δ ⟶ T) :
    Upper.Mem P p (x ≫ (toUnit T ≫ top hO) ≫ O.arrow) := by
  simp only [Category.assoc, top_arrow, comp_toUnit_assoc, Upper.mem_top]

theorem mem_meet_arrow {T : C} (p : Δ ⟶ P.carrier) (x : Δ ⟶ T) (u v : T ⟶ (O : C)) :
    Upper.Mem P p (x ≫ (lift u v ≫ meet hO) ≫ O.arrow) ↔
      Upper.Mem P p (x ≫ u ≫ O.arrow) ∧ Upper.Mem P p (x ≫ v ≫ O.arrow) := by
  rw [lift_meet_arrow, ← Category.assoc, comp_lift, Upper.mem_meet]

/-! ### Overt joins as an internal operation on `OvertΣ ⊆ P(O)` -/

theorem overt_restrict : OvertFamily ρ σ (Family.restrict ρ (overtLocus ρ σ (O : C))) := by
  rw [Family.restrict, Family.universal_at]
  exact (factors_overtLocus_iff _).mp (Subobject.factors_self _)

/-- The join of overt subfamilies as an arrow `OvertΣ(O) → O`. -/
def join : (overtLocus ρ σ (O : C) : C) ⟶ (O : C) :=
  union hO (Family.restrict ρ (overtLocus ρ σ (O : C))) overt_restrict

theorem join_eq {T : C} (s : T ⟶ (overtLocus ρ σ (O : C) : C)) :
    s ≫ join hO = union hO (family ρ (s ≫ (overtLocus ρ σ (O : C)).arrow))
      ((factors_overtLocus_iff _).mp (Subobject.factors_comp_arrow s)) := by
  rw [join, union_substitute]
  apply union_congr
  rw [Family.restrict, Family.changeParam_comp, Family.universal_at]

/-- The point of `OvertΣ(O)` naming an overt family. -/
def overtCode {T : C} (S : Subobject ((O : C) ⊗ T)) (hS : OvertFamily ρ σ S) :
    T ⟶ (overtLocus ρ σ (O : C) : C) :=
  (overtLocus ρ σ (O : C)).factorThru (classify ρ S)
    ((factors_overtLocus_iff _).mpr (by rwa [family_classify]))

theorem family_overtCode {T : C} (S : Subobject ((O : C) ⊗ T)) (hS : OvertFamily ρ σ S) :
    family ρ (overtCode S hS ≫ (overtLocus ρ σ (O : C)).arrow) = S := by
  rw [overtCode, Subobject.factorThru_arrow, family_classify]

theorem overtCode_join {T : C} (S : Subobject ((O : C) ⊗ T)) (hS : OvertFamily ρ σ S) :
    overtCode S hS ≫ join hO = union hO S hS := by
  rw [join_eq]
  exact union_congr hO (family_overtCode S hS) _ _

/-! ## The spectra `Spec_Ω(O)` and `Spec_Σ(O)` -/

/-- A family of `Ω`-valued maps `χ : O → Ω` in context `Γ` is *spectral* when it is
monotone and preserves `Σ`-constants (through `i`), finite meets and joins of overt
subfamilies. Every clause quantifies over further contexts. -/
structure IsSpectral (F : Subobject ((O : C) ⊗ Γ)) : Prop where
  monotone {T : C} (g : T ⟶ Γ) {u v : T ⟶ (O : C)} :
    (Upper.obj P).relates (u ≫ O.arrow) (v ≫ O.arrow) → Family.Holds F u g →
      Family.Holds F v g
  constant {T : C} (g : T ⟶ Γ) (s : T ⟶ (σ : C)) :
    Family.Holds F (s ≫ const hO) g ↔ Truth.Holds ρ (s ≫ σ.arrow)
  top {T : C} (g : T ⟶ Γ) : Family.Holds F (toUnit T ≫ top hO) g
  meet {T : C} (g : T ⟶ Γ) (u v : T ⟶ (O : C)) :
    Family.Holds F (lift u v ≫ meet hO) g ↔ Family.Holds F u g ∧ Family.Holds F v g
  join {T : C} (g : T ⟶ Γ) (S : Subobject ((O : C) ⊗ T)) (hS : OvertFamily ρ σ S) :
    Family.Holds F (union hO S hS) g ↔ Locally T (fun _ e =>
      ∃ u : _ ⟶ (O : C), Family.Holds S u e ∧ Family.Holds F u (e ≫ g))

variable {hO}

/-- `u ≤ v` in `O` gives `u ∧ v = u`. -/
theorem meet_of_le {u v : Γ ⟶ (O : C)}
    (h : (Upper.obj P).relates (u ≫ O.arrow) (v ≫ O.arrow)) : lift u v ≫ meet hO = u := by
  apply (cancel_mono O.arrow).mp
  rw [lift_meet_arrow]
  apply Upper.ext P
  intro T e p
  rw [← Category.assoc, comp_lift, Upper.mem_meet]
  exact ⟨fun h' => by simpa only [Category.assoc] using h'.1, fun h' =>
    ⟨by simpa only [Category.assoc] using h',
      (Upper.relates_iff _ _ _).mp h e p (by simpa only [Category.assoc] using h')⟩⟩

/-- Monotonicity is implied by preservation of binary meets. -/
theorem monotone_of_meet {F : Subobject ((O : C) ⊗ Γ)}
    (hm : ∀ {T : C} (g : T ⟶ Γ) (u v : T ⟶ (O : C)),
      Family.Holds F (lift u v ≫ meet hO) g ↔ Family.Holds F u g ∧ Family.Holds F v g)
    {T : C} (g : T ⟶ Γ) {u v : T ⟶ (O : C)}
    (h : (Upper.obj P).relates (u ≫ O.arrow) (v ≫ O.arrow)) (hu : Family.Holds F u g) :
    Family.Holds F v g :=
  ((hm g u v).mp (by rw [meet_of_le h]; exact hu)).2

variable (hO)

private abbrev equivalenceOn (X : C) (F G : Subobject (X ⊗ Γ)) :=
  includesOn ρ X F G ⊓ includesOn ρ X G F

private theorem equivalenceOn_holds {X : C} (F G : Subobject (X ⊗ Γ)) (g : Δ ⟶ Γ) :
    (equivalenceOn (ρ := ρ) X F G).Factors g ↔
      ∀ ⦃T : C⦄ (e : T ⟶ Δ) (a : T ⟶ X), Family.Holds F a (e ≫ g) ↔
        Family.Holds G a (e ≫ g) := by
  rw [equivalenceOn, holds_inf, holds_includesOn, holds_includesOn]
  exact ⟨fun ⟨h, k⟩ _ e a => ⟨h e a, k e a⟩, fun h =>
    ⟨fun _ e a => (h e a).mp, fun _ e a => (h e a).mpr⟩⟩

private def atConst (F : Subobject ((O : C) ⊗ Γ)) : Subobject Γ :=
  equivalenceOn (ρ := ρ) (σ : C) (pull (lift (fst (σ : C) Γ ≫ const hO) (snd _ _)) F)
    (pull (fst (σ : C) Γ ≫ σ.arrow) (Truth.value ρ))

private def atTop (F : Subobject ((O : C) ⊗ Γ)) : Subobject Γ :=
  pull (lift (toUnit Γ ≫ top hO) (𝟙 Γ)) F

private def atMeet (F : Subobject ((O : C) ⊗ Γ)) : Subobject Γ :=
  equivalenceOn (ρ := ρ) ((O : C) ⊗ (O : C)) (pull (lift (fst _ Γ ≫ meet hO) (snd _ Γ)) F)
    (pull (lift (fst _ Γ ≫ fst _ _) (snd _ Γ)) F ⊓ pull (lift (fst _ Γ ≫ snd _ _) (snd _ Γ)) F)

private def joinRHS (F : Subobject ((O : C) ⊗ Γ)) :
    Subobject ((overtLocus ρ σ (O : C) : C) ⊗ Γ) :=
  existsOn (O : C)
    (pull (lift (fst _ _) (snd _ _ ≫ fst _ Γ ≫ (overtLocus ρ σ (O : C)).arrow))
        (Family.universal ρ (O : C)) ⊓
      pull (lift (fst _ _) (snd _ _ ≫ snd _ Γ)) F)

private def atJoin (F : Subobject ((O : C) ⊗ Γ)) : Subobject Γ :=
  equivalenceOn (ρ := ρ) (overtLocus ρ σ (O : C) : C)
    (pull (lift (fst _ Γ ≫ join hO) (snd _ Γ)) F) (joinRHS F)

private theorem universal_comp_holds {X T : C} (a : T ⟶ X) (e : T ⟶ Δ)
    (c : Δ ⟶ Power (Ω := Ω) X) :
    Family.Holds (Family.universal ρ X) a (e ≫ c) ↔ Family.Holds (family ρ c) a e := by
  rw [← Family.holds_changeParam, Family.universal_at]

private theorem joinRHS_holds (F : Subobject ((O : C) ⊗ Γ))
    (s : Δ ⟶ (overtLocus ρ σ (O : C) : C)) (j : Δ ⟶ Γ) :
    Family.Holds (joinRHS F) s j ↔ Locally Δ (fun _ e =>
      ∃ u : _ ⟶ (O : C), Family.Holds (family ρ (s ≫ (overtLocus ρ σ (O : C)).arrow)) u e ∧
        Family.Holds F u (e ≫ j)) := by
  change (joinRHS F).Factors (lift s j) ↔ _
  rw [joinRHS, holds_existsOn]
  simp only [holds_inf, holds_pull, comp_lift, lift_fst, lift_snd, lift_snd_assoc, lift_fst_assoc]
  constructor
  · exact fun h => h.map fun _ e ⟨u, h₁, h₂⟩ =>
      ⟨u, (universal_comp_holds u e _).mp (by simpa only [Category.assoc] using h₁), h₂⟩
  · exact fun h => h.map fun _ e ⟨u, h₁, h₂⟩ =>
      ⟨u, by simpa only [Category.assoc] using (universal_comp_holds u e _).mpr h₁, h₂⟩

/-- The bounded formula defining `Spec_Ω(O)`: preservation of `Σ`-constants, the top,
binary meets, and joins over the internal object `OvertΣ(O)` of overt subfamilies. -/
def condition (F : Subobject ((O : C) ⊗ Γ)) : Subobject Γ :=
  atConst hO F ⊓ (atTop hO F ⊓ (atMeet hO F ⊓ atJoin hO F))

theorem condition_holds (F : Subobject ((O : C) ⊗ Γ)) (g : Δ ⟶ Γ) :
    (condition hO F).Factors g ↔ IsSpectral hO (Family.changeParam F g) := by
  rw [condition, holds_inf, holds_inf, holds_inf, atConst, atMeet, atJoin,
    equivalenceOn_holds, equivalenceOn_holds, equivalenceOn_holds]
  have hmeet : (∀ ⦃T : C⦄ (e : T ⟶ Δ) (a : T ⟶ (O : C) ⊗ (O : C)),
      Family.Holds (pull (lift (fst _ Γ ≫ meet hO) (snd _ Γ)) F) a (e ≫ g) ↔
        Family.Holds (pull (lift (fst _ Γ ≫ fst _ _) (snd _ Γ)) F ⊓
          pull (lift (fst _ Γ ≫ snd _ _) (snd _ Γ)) F) a (e ≫ g)) ↔
      ∀ {T : C} (e : T ⟶ Δ) (u v : T ⟶ (O : C)),
        Family.Holds (Family.changeParam F g) (lift u v ≫ meet hO) e ↔
          Family.Holds (Family.changeParam F g) u e ∧
            Family.Holds (Family.changeParam F g) v e := by
    constructor
    · intro h T e u v
      simpa only [Family.holds_changeParam, Family.Holds, holds_inf, holds_pull, comp_lift,
        lift_fst, lift_snd, lift_fst_assoc, lift_whiskerLeft] using h e (lift u v)
    · intro h T e a
      have hh := h e (a ≫ fst _ _) (a ≫ snd _ _)
      simpa only [Family.holds_changeParam, Family.Holds, lift_comp_fst_snd, holds_inf,
        holds_pull, comp_lift, lift_fst, lift_snd, lift_fst_assoc, lift_whiskerLeft] using hh
  rw [hmeet]
  constructor
  · rintro ⟨hc, ht, hm, hj⟩
    refine ⟨monotone_of_meet hm, ?_, ?_, hm, ?_⟩
    · intro T e s
      simpa only [Family.holds_changeParam, Family.Holds, holds_pull, comp_lift, lift_fst_assoc,
        lift_snd, lift_fst, lift_whiskerLeft] using hc e s
    · intro T e
      have hh := holds_precomp ht e
      simpa only [atTop, holds_pull, comp_lift, Category.assoc, Category.comp_id,
        comp_toUnit_assoc, Family.holds_changeParam, lift_whiskerLeft] using hh
    · intro T e S hS
      have hh := hj e (overtCode S hS)
      rw [joinRHS_holds, family_overtCode] at hh
      rw [Family.holds_changeParam, ← overtCode_join hO S hS]
      simpa only [Family.holds_changeParam, Family.Holds, holds_pull, comp_lift, lift_fst_assoc,
        lift_snd, Category.assoc, lift_whiskerLeft] using hh
  · intro h
    refine ⟨?_, ?_, fun e u v => h.meet e u v, ?_⟩
    · intro T e s
      simpa only [Family.holds_changeParam, Family.Holds, holds_pull, comp_lift, lift_fst_assoc,
        lift_snd, lift_fst, lift_whiskerLeft] using h.constant e s
    · have ht := h.top (𝟙 Δ)
      simpa only [atTop, holds_pull, comp_lift, Category.assoc, Category.comp_id,
        Category.id_comp, comp_toUnit_assoc, Family.holds_changeParam, lift_whiskerLeft] using ht
    · intro T e s
      rw [joinRHS_holds]
      have hh := h.join e _ ((factors_overtLocus_iff _).mp (Subobject.factors_comp_arrow s))
      rw [← join_eq] at hh
      simpa only [Family.holds_changeParam, Family.Holds, holds_pull, comp_lift, lift_fst_assoc,
        lift_snd, Category.assoc, lift_whiskerLeft] using hh

/-- The locus of `Spec_Ω(O)` in `Ω^O`. -/
def specLocus : Subobject (Power (Ω := Ω) (O : C)) := condition hO (Family.universal ρ (O : C))

/-- The generic character on `Spec_Ω(O)`. -/
abbrev specFamily := Family.restrict ρ (specLocus hO)

/-- `Spec_Ω(O)`: the object of `Ω`-valued maps on `O` preserving `Σ`-constants (through
`i`), finite meets and overt-indexed joins, ordered pointwise. -/
abbrev spec : OmegaCat ρ := Family.inclusionCategory ρ (specFamily hO)

/-- `χ(u)`. -/
abbrev SpecHolds (u : Γ ⟶ (O : C)) (χ : Γ ⟶ (spec hO).carrier) : Prop :=
  Family.Holds (specFamily hO) u χ

theorem spec_relates (χ ψ : Γ ⟶ (spec hO).carrier) :
    (spec hO).relates χ ψ ↔ ∀ ⦃T : C⦄ (e : T ⟶ Γ) (u : T ⟶ (O : C)),
      SpecHolds hO u (e ≫ χ) → SpecHolds hO u (e ≫ ψ) :=
  Family.inclusion_relates _ χ ψ

theorem changeParam_specFamily (χ : Γ ⟶ (spec hO).carrier) :
    Family.changeParam (specFamily hO) χ = family ρ (χ ≫ (specLocus hO).arrow) := by
  rw [specFamily, Family.restrict, Family.changeParam_comp, Family.universal_at]

theorem isSpectral (χ : Γ ⟶ (spec hO).carrier) :
    IsSpectral hO (Family.changeParam (specFamily hO) χ) := by
  rw [specFamily, Family.restrict, Family.changeParam_comp]
  exact (condition_holds ..).mp (Subobject.factors_comp_arrow χ)

/-- A spectral family as a generalized element of `Spec_Ω(O)`. -/
def specEncode (F : Subobject ((O : C) ⊗ Γ)) (h : IsSpectral hO F) : Γ ⟶ (spec hO).carrier :=
  Family.encode (specLocus hO) F
    ((condition_holds ..).mpr (by rw [Family.universal_classify]; exact h))

@[simp] theorem holds_specEncode (F : Subobject ((O : C) ⊗ Γ)) (h : IsSpectral hO F)
    (u : Δ ⟶ (O : C)) (j : Δ ⟶ Γ) :
    SpecHolds hO u (j ≫ specEncode hO F h) ↔ Family.Holds F u j := by
  change Family.Holds (specFamily hO) u (j ≫ specEncode hO F h) ↔ _
  rw [← Family.holds_changeParam, specEncode, Family.restrict_encode]

theorem spec_ext {χ ψ : Γ ⟶ (spec hO).carrier}
    (h : ∀ ⦃T : C⦄ (e : T ⟶ Γ) (u : T ⟶ (O : C)),
      SpecHolds hO u (e ≫ χ) ↔ SpecHolds hO u (e ≫ ψ)) : χ = ψ :=
  Family.restrict_separated _ ((spec_relates hO χ ψ).mpr fun _ e u => (h e u).mp)
    ((spec_relates hO ψ χ).mpr fun _ e u => (h e u).mpr)

/-- The locus of `Spec_Σ(O)` in `Σ^O`: the `Σ`-valued maps whose composite with `i` is a
character. -/
def sigmaSpecLocus : Subobject ((ihom (O : C)).obj (σ : C)) :=
  pull ((ihom (O : C)).map σ.arrow) (specLocus hO)

/-- `i ∘ − : Spec_Σ(O) → Spec_Ω(O)`, the restriction of `(ihom O).map i`. -/
def postcomposeArrow : (sigmaSpecLocus hO : C) ⟶ (spec hO).carrier :=
  (specLocus hO).factorThru ((sigmaSpecLocus hO).arrow ≫ (ihom (O : C)).map σ.arrow) (by
    rw [← holds_pull]
    exact Subobject.factors_self _)

@[reassoc (attr := simp)] theorem postcomposeArrow_arrow :
    postcomposeArrow hO ≫ (specLocus hO).arrow =
      (sigmaSpecLocus hO).arrow ≫ (ihom (O : C)).map σ.arrow :=
  Subobject.factorThru_arrow ..

instance : Mono (postcomposeArrow hO) := by
  constructor
  intro Z a b h
  apply (cancel_mono (sigmaSpecLocus hO).arrow).mp
  apply (cancel_mono ((ihom (O : C)).map σ.arrow)).mp
  simp only [Category.assoc, ← postcomposeArrow_arrow]
  rw [reassoc_of% h]

/-- `Spec_Σ(O)`, ordered as a subobject of `Spec_Ω(O)` along `i ∘ −`. -/
abbrev sigmaSpec : OmegaCat ρ := (spec hO).induced (postcomposeArrow hO)

/-- `i ∘ − : Spec_Σ(O) → Spec_Ω(O)`. -/
abbrev postcompose : sigmaSpec hO ⟶ spec hO := (spec hO).inductionMap (postcomposeArrow hO)

theorem admissible_postcompose (χ : Γ ⟶ (sigmaSpecLocus hO : C)) :
    Admissible ρ σ (Family.changeParam (specFamily hO) (χ ≫ postcomposeArrow hO)) := by
  rw [changeParam_specFamily, ← factors_sigmaPower_iff, Category.assoc, postcomposeArrow_arrow]
  exact (Subobject.mk_factors_iff _ _).mpr ⟨χ ≫ (sigmaSpecLocus hO).arrow, Category.assoc ..⟩

/-- A `Σ`-valued character, as a generalized element of `Spec_Σ(O)`. -/
def sigmaLift (χ : Γ ⟶ (spec hO).carrier)
    (h : Admissible ρ σ (Family.changeParam (specFamily hO) χ)) :
    Γ ⟶ (sigmaSpecLocus hO : C) :=
  (sigmaSpecLocus hO).factorThru
    ((sigmaPower σ (O : C)).factorThru (χ ≫ (specLocus hO).arrow)
        ((factors_sigmaPower_iff _).mpr (by rwa [← changeParam_specFamily])) ≫
      (Subobject.underlyingIso ((ihom (O : C)).map σ.arrow)).hom) (by
    rw [sigmaSpecLocus, holds_pull, Category.assoc, Subobject.underlyingIso_hom_comp_eq_mk,
      Subobject.factorThru_arrow]
    exact Subobject.factors_comp_arrow χ)

@[reassoc (attr := simp)] theorem sigmaLift_postcompose (χ : Γ ⟶ (spec hO).carrier)
    (h : Admissible ρ σ (Family.changeParam (specFamily hO) χ)) :
    sigmaLift hO χ h ≫ postcomposeArrow hO = χ := by
  apply (cancel_mono (specLocus hO).arrow).mp
  rw [Category.assoc, postcomposeArrow_arrow, sigmaLift, Subobject.factorThru_arrow_assoc,
    Category.assoc, Subobject.underlyingIso_hom_comp_eq_mk, Subobject.factorThru_arrow]

/-! ## Maps preserving the operations -/

section Hom

variable {P' : OmegaCat ρ} {O' : Subobject (Upper.obj P').carrier}

/-- A map `h : O' → O` between observation structures preserving `Σ`-constants, finite
meets and joins of overt subfamilies. All clauses are stated in context. -/
structure IsHom (hO' : IsObservationStructure σ P' O') (hO : IsObservationStructure σ P O)
    (h : (O' : C) ⟶ (O : C)) : Prop where
  map_const {T : C} (s : T ⟶ (σ : C)) : (s ≫ const hO') ≫ h = s ≫ const hO
  map_top (T : C) : (toUnit T ≫ top hO') ≫ h = toUnit T ≫ top hO
  map_meet {T : C} (u v : T ⟶ (O' : C)) :
    (lift u v ≫ meet hO') ≫ h = lift (u ≫ h) (v ≫ h) ≫ meet hO
  map_join {T : C} (S : Subobject ((O' : C) ⊗ T)) (hS : OvertFamily ρ σ S) :
    union hO' S hS ≫ h = union hO (Family.image h S) (hS.image h)

theorem IsHom.id : IsHom hO hO (𝟙 (O : C)) where
  map_const _ := Category.comp_id _
  map_top _ := Category.comp_id _
  map_meet _ _ := by simp only [Category.comp_id]
  map_join S hS := by
    rw [Category.comp_id]
    exact union_congr hO (Family.image_id S).symm _ _

theorem IsHom.comp {P'' : OmegaCat ρ} {O'' : Subobject (Upper.obj P'').carrier}
    {hO'' : IsObservationStructure σ P'' O''} {hO' : IsObservationStructure σ P' O'}
    {h : (O'' : C) ⟶ (O' : C)} {k : (O' : C) ⟶ (O : C)} (hh : IsHom hO'' hO' h)
    (hk : IsHom hO' hO k) : IsHom hO'' hO (h ≫ k) where
  map_const s := by rw [← Category.assoc, hh.map_const, hk.map_const]
  map_top T := by rw [← Category.assoc, hh.map_top, hk.map_top]
  map_meet u v := by
    rw [← Category.assoc, hh.map_meet, hk.map_meet]
    simp only [Category.assoc]
  map_join S hS := by
    rw [← Category.assoc, hh.map_join, hk.map_join]
    exact union_congr hO (Family.image_comp h k S).symm _ _

/-- The evaluation family `{(u, p) | p ∈ k(u)}` of a map `k : X → Up(P)`. -/
def evalFamily {X : C} (k : X ⟶ (Upper.obj P).carrier) : Subobject (X ⊗ P.carrier) :=
  pull (lift (snd _ _) (fst _ _ ≫ k)) (Upper.family P)

theorem holds_evalFamily {X : C} (k : X ⟶ (Upper.obj P).carrier) (u : Δ ⟶ X)
    (p : Δ ⟶ P.carrier) : Family.Holds (evalFamily k) u p ↔ Upper.Mem P p (u ≫ k) := by
  change (pull _ _).Factors (lift u p) ↔ _
  rw [holds_pull, comp_lift, lift_snd, lift_fst_assoc]

variable {hO} in
/-- A map `h : O' → O` preserves the operations when evaluation of `h(u)` at each `p` is a
character of `O'`. -/
theorem isHom_of_spectral {hO' : IsObservationStructure σ P' O'} {h : (O' : C) ⟶ (O : C)}
    (hF : IsSpectral hO' (evalFamily (h ≫ O.arrow))) : IsHom hO' hO h where
  map_const s := upper_ext fun _ e p => by
    rw [mem_const_arrow]
    have h₁ := hF.constant p (e ≫ s)
    rw [holds_evalFamily] at h₁
    simpa only [Category.assoc] using h₁
  map_top T := upper_ext fun _ e p => by
    refine iff_of_true ?_ (mem_top_arrow ..)
    have h₁ := hF.top p
    rw [holds_evalFamily] at h₁
    simpa only [Category.assoc, comp_toUnit_assoc] using h₁
  map_meet u v := upper_ext fun _ e p => by
    rw [mem_meet_arrow]
    have h₁ := hF.meet p (e ≫ u) (e ≫ v)
    rw [holds_evalFamily, holds_evalFamily, holds_evalFamily] at h₁
    simpa only [Category.assoc, comp_lift_assoc] using h₁
  map_join S hS := upper_ext fun _ e p => by
    rw [mem_union]
    simp only [← Category.assoc]
    rw [union_substitute]
    have h₁ := hF.join p (Family.changeParam S e) (hS.changeParam e)
    rw [holds_evalFamily] at h₁
    rw [Category.assoc, h₁]
    constructor
    · exact fun hx => hx.map fun _ d ⟨u, hSu, hu⟩ => ⟨u ≫ h, by
        rw [Family.holds_changeParam] at hSu
        exact Family.image_intro h hSu, by
        rw [holds_evalFamily] at hu
        simpa only [Category.assoc] using hu⟩
    · intro hx
      refine hx.bind fun _ d ⟨w, hw, hpw⟩ => ?_
      exact ((Family.holds_image ..).mp hw).map fun _ d' ⟨u, hu, hSu⟩ => ⟨u,
        (Family.holds_changeParam ..).mpr (by simpa only [Category.assoc] using hSu), by
          rw [holds_evalFamily, ← Category.assoc, hu]
          simpa only [Category.assoc] using Family.reindex d' hpw⟩

omit [MonoidalClosed C] in
theorem holds_comapFamily' {X Y : C} (h : X ⟶ Y) (F : Subobject (Y ⊗ Γ)) (u : Δ ⟶ X)
    (g : Δ ⟶ Γ) : Family.Holds (pull (h ▷ Γ) F) u g ↔ Family.Holds F (u ≫ h) g := by
  simp only [Family.Holds, holds_pull, lift_whiskerRight]

/-- Characters pull back along maps preserving the operations: `χ ↦ χ ∘ h`. -/
theorem isSpectral_comap {hO' : IsObservationStructure σ P' O'} {h : (O' : C) ⟶ (O : C)}
    (hh : IsHom hO' hO h) {F : Subobject ((O : C) ⊗ Γ)} (hF : IsSpectral hO F) :
    IsSpectral hO' (pull (h ▷ Γ) F) := by
  have hm : ∀ {T : C} (g : T ⟶ Γ) (u v : T ⟶ (O' : C)),
      Family.Holds (pull (h ▷ Γ) F) (lift u v ≫ meet hO') g ↔
        Family.Holds (pull (h ▷ Γ) F) u g ∧ Family.Holds (pull (h ▷ Γ) F) v g := by
    intro T g u v
    rw [holds_comapFamily', holds_comapFamily', holds_comapFamily', hh.map_meet]
    exact hF.meet g _ _
  refine ⟨monotone_of_meet hm, ?_, ?_, hm, ?_⟩
  · intro T g s
    rw [holds_comapFamily', hh.map_const]
    exact hF.constant g s
  · intro T g
    rw [holds_comapFamily', hh.map_top]
    exact hF.top g
  · intro T g S hS
    rw [holds_comapFamily', hh.map_join, hF.join]
    constructor
    · intro h'
      refine h'.bind fun _ e ⟨w, hw, hFw⟩ => ?_
      exact ((Family.holds_image ..).mp hw).map fun _ d ⟨u, hu, hSu⟩ => ⟨u, hSu, by
        rw [holds_comapFamily', hu]
        simpa only [Category.assoc] using Family.reindex d hFw⟩
    · intro h'
      exact h'.map fun _ e ⟨u, hSu, hFu⟩ =>
        ⟨u ≫ h, Family.image_intro h hSu, (holds_comapFamily' ..).mp hFu⟩

theorem isSpectral_specFamily : IsSpectral hO (specFamily hO) := by
  have hs := isSpectral hO (𝟙 _)
  rwa [Family.changeParam, whiskerLeft_id, pull, Subobject.pullback_id] at hs

/-- `χ ↦ χ ∘ h` on underlying objects. -/
def specMapArrow {hO' : IsObservationStructure σ P' O'} {h : (O' : C) ⟶ (O : C)}
    (hh : IsHom hO' hO h) : (spec hO).carrier ⟶ (spec hO').carrier :=
  specEncode hO' (pull (h ▷ _) (specFamily hO)) (isSpectral_comap hO hh (isSpectral_specFamily hO))

theorem specHolds_specMapArrow {hO' : IsObservationStructure σ P' O'}
    {h : (O' : C) ⟶ (O : C)} (hh : IsHom hO' hO h) (u : Δ ⟶ (O' : C))
    (χ : Δ ⟶ (spec hO).carrier) :
    SpecHolds hO' u (χ ≫ specMapArrow hO hh) ↔ SpecHolds hO (u ≫ h) χ := by
  rw [specMapArrow, holds_specEncode, holds_comapFamily']

/-- `Spec(h) : Spec_Ω(O) → Spec_Ω(O')`, `χ ↦ χ ∘ h`. -/
def specMap {hO' : IsObservationStructure σ P' O'} {h : (O' : C) ⟶ (O : C)}
    (hh : IsHom hO' hO h) : spec hO ⟶ spec hO' :=
  OmegaFunctor.ofArrow (specMapArrow hO hh) (by
    intro T χ ψ hχψ
    rw [spec_relates] at hχψ ⊢
    intro V e u hu
    rw [← Category.assoc, specHolds_specMapArrow] at hu ⊢
    exact hχψ e _ hu)

@[simp] theorem specMap_arrow {hO' : IsObservationStructure σ P' O'}
    {h : (O' : C) ⟶ (O : C)} (hh : IsHom hO' hO h) :
    (specMap hO hh).arrow = specMapArrow hO hh := rfl

end Hom

end ObservationAlgebra

/-! ## The semidecidable trace object `Γ_r` -/

namespace AbstractBasis

open ObservationAlgebra

variable (R : AbstractBasis ρ)

variable (σ) in
/-- `Γ_r = {u : B → Σ | u(b) = ∃a [u(a) ∧ ρ(a, b)]}`: the rounded `Σ`-valued upper
predicates on the basis. -/
def traceLocus : Subobject (Upper.obj R.B).carrier :=
  R.roundedLocus ⊓ SemidecidableUpper.uppers σ R.B

variable (σ) in
/-- `Γ_r` as an Ω-category, ordered as upper predicates. -/
abbrev traces : OmegaCat ρ := (Upper.obj R.B).induced (R.traceLocus σ).arrow

/-- Roundedness of an upper predicate: `u(b) ⇒ ∃a [u(a) ∧ ρ(a, b)]`. The converse holds
for every upper predicate, since `ρ ⊆ ≤`. -/
theorem factors_roundedLocus_iff_mem (u : Γ ⟶ (Upper.obj R.B).carrier) :
    R.roundedLocus.Factors u ↔ ∀ ⦃T : C⦄ (e : T ⟶ Γ) (b : T ⟶ R.B.carrier),
      Upper.Mem R.B b (e ≫ u) → Locally T (fun _ d =>
        ∃ a : _ ⟶ R.B.carrier, Upper.Mem R.B a (d ≫ e ≫ u) ∧ R.Approx a (d ≫ b)) := by
  rw [roundedLocus, equalizerSubobject_factors_iff, Category.comp_id]
  constructor
  · intro h T e b hb
    rw [← h, ← Category.assoc, mem_roundUpMap] at hb
    simpa only [Category.assoc] using hb
  · intro h
    apply Upper.ext R.B
    intro T e b
    rw [← Category.assoc, mem_roundUpMap]
    constructor
    · rintro ⟨V, d, hd, a, ha, hab⟩
      exact Family.reflect d (Upper.upper R.B hab.le (by simpa only [Category.assoc] using ha))
    · intro hb
      exact (h e b hb).map fun _ d ⟨a, ha, hab⟩ => ⟨a, by simpa only [Category.assoc] using ha, hab⟩

theorem mem_meet_apply {P : OmegaCat ρ} (p : Δ ⟶ P.carrier) (x : Δ ⟶ Γ)
    (U V : Γ ⟶ (Upper.obj P).carrier) :
    Upper.Mem P p (x ≫ lift U V ≫ Upper.meet P) ↔
      Upper.Mem P p (x ≫ U) ∧ Upper.Mem P p (x ≫ V) := by
  rw [← Category.assoc, comp_lift, Upper.mem_meet]

theorem mem_constant_apply {P : OmegaCat ρ} (p : Δ ⟶ P.carrier) (x : Δ ⟶ Γ)
    (t : Γ ⟶ Ω) : Upper.Mem P p (x ≫ t ≫ Upper.constant P) ↔ Truth.Holds ρ (x ≫ t) := by
  rw [← Category.assoc, Upper.mem_constant]

/-- The rounded upper predicates are closed under constants, finite meets and arbitrary
unions; rows of `r` are inhabited and directed. -/
theorem roundedLocus_isObservation : IsObservation σ R.B (globalFamily R.roundedLocus) where
  constant j s := by
    rw [holds_globalFamily, factors_roundedLocus_iff_mem]
    intro T e b hb
    simp only [← Category.assoc, Upper.mem_constant] at hb
    refine (R.row_inhabited b).map fun _ d ⟨a, ha⟩ => ⟨a, ?_, ha⟩
    simp only [← Category.assoc, Upper.mem_constant]
    simpa only [Category.assoc] using holds_precomp hb d
  top j := by
    rw [holds_globalFamily, factors_roundedLocus_iff_mem]
    intro T e b _
    exact (R.row_inhabited b).map fun _ d ⟨a, ha⟩ => ⟨a, by
      simp only [comp_toUnit_assoc, Upper.mem_top], ha⟩
  meet j U V hU hV := by
    rw [holds_globalFamily, factors_roundedLocus_iff_mem] at hU hV ⊢
    intro T e b hb
    rw [mem_meet_apply] at hb
    refine (hU e b hb.1).bind fun T₁ d₁ ⟨a, ha, hab⟩ => ?_
    have hb₂ : Upper.Mem R.B (d₁ ≫ b) ((d₁ ≫ e) ≫ V) := by
      simpa only [Category.assoc] using Family.reindex d₁ hb.2
    refine (hV (d₁ ≫ e) (d₁ ≫ b) hb₂).bind fun T₂ d₂ ⟨a', ha', hab'⟩ => ?_
    refine (R.row_directed (hab.reindex d₂) hab').map fun _ d₃ ⟨c, hc, hac, hac'⟩ => ⟨c, ?_, ?_⟩
    · simp only [← Category.assoc, comp_lift, Upper.mem_meet]
      constructor
      · have h₁ := Upper.upper R.B hac
          (by simpa only [Category.assoc] using Family.reindex (d₃ ≫ d₂) ha)
        simpa only [Category.assoc] using h₁
      · have h₂ := Upper.upper R.B hac' (by simpa only [Category.assoc] using Family.reindex d₃ ha')
        simpa only [Category.assoc] using h₂
    · simpa only [Category.assoc] using hc
  union j S hS _ := by
    rw [holds_globalFamily, factors_roundedLocus_iff_mem]
    intro T e b hb
    rw [Upper.mem_union] at hb
    refine hb.bind fun T₁ d₁ ⟨U, hSU, hbU⟩ => ?_
    have hU := (holds_globalFamily ..).mp (hS _ U hSU)
    rw [factors_roundedLocus_iff_mem] at hU
    have h := hU (𝟙 _) (d₁ ≫ b) (by simpa only [Category.id_comp] using hbU)
    refine h.map fun _ d₂ ⟨a, ha, hab⟩ => ⟨a, ?_, by simpa only [Category.assoc] using hab⟩
    rw [← Category.assoc, Upper.mem_union]
    have h₁ := Family.reindex d₂ hSU
    have h₂ : Upper.Mem R.B a (d₂ ≫ U) := by simpa only [Category.id_comp] using ha
    exact Locally.here ⟨d₂ ≫ U, by simpa only [Category.id_comp, Category.assoc] using h₁,
      by simpa only [Category.id_comp] using h₂⟩

variable {R}

/-- §21.1: `Γ_r` is closed under `Σ`-constants, finite meets and overt-indexed joins, so
it is an observation structure on `B`. Directedness of the rows gives the meets; row
inhabitation and interchange of existentials give the rest. -/
theorem traceLocus_isObservation (hD : IsDominance ρ σ) :
    IsObservationStructure σ R.B (R.traceLocus σ) := by
  have e : globalFamily (R.traceLocus σ) =
      globalFamily R.roundedLocus ⊓ globalFamily (SemidecidableUpper.uppers σ R.B) := by
    apply Matrix.eq_of_pairs
    intro T U j
    simp only [globalFamily, traceLocus, holds_inf, holds_pull, lift_fst]
  rw [IsObservationStructure, e]
  exact R.roundedLocus_isObservation.inf (SemidecidableUpper.uppers_isObservation hD R.B)

theorem traceLocus_rounded (u : Γ ⟶ (R.traceLocus σ : C)) :
    R.roundedLocus.Factors (u ≫ (R.traceLocus σ).arrow) :=
  ((holds_inf ..).mp (Subobject.factors_comp_arrow u)).1

theorem traceLocus_semidecidable (u : Γ ⟶ (R.traceLocus σ : C)) :
    (SemidecidableUpper.uppers σ R.B).Factors (u ≫ (R.traceLocus σ).arrow) :=
  ((holds_inf ..).mp (Subobject.factors_comp_arrow u)).2

/-- A trace is rounded: `u(b) ⇒ ∃a [u(a) ∧ ρ(a, b)]`. -/
theorem trace_rounded (u : Γ ⟶ (R.traceLocus σ : C)) {T : C} (e : T ⟶ Γ)
    {b : T ⟶ R.B.carrier} (hb : Upper.Mem R.B b (e ≫ u ≫ (R.traceLocus σ).arrow)) :
    Locally T (fun _ d => ∃ a : _ ⟶ R.B.carrier,
      Upper.Mem R.B a (d ≫ e ≫ u ≫ (R.traceLocus σ).arrow) ∧ R.Approx a (d ≫ b)) :=
  (R.factors_roundedLocus_iff_mem _).mp (traceLocus_rounded u) e b hb

/-- A trace is rounded: `∃a [u(a) ∧ ρ(a, b)] ⇒ u(b)`. -/
theorem trace_mem_of_approx (u : Γ ⟶ (R.traceLocus σ : C)) {a b : Γ ⟶ R.B.carrier}
    (ha : Upper.Mem R.B a (u ≫ (R.traceLocus σ).arrow)) (hab : R.Approx a b) :
    Upper.Mem R.B b (u ≫ (R.traceLocus σ).arrow) :=
  Upper.upper R.B hab.le ha

/-- A trace is `Σ`-valued. -/
theorem trace_admissible (u : Γ ⟶ (R.traceLocus σ : C)) :
    Admissible ρ σ (R.familyOf (u ≫ (R.traceLocus σ).arrow)) :=
  (SemidecidableUpper.admissible_changeParam_iff _).mpr (traceLocus_semidecidable u)

/-! ### `δ_a(b) = ρ(a, b)` -/

variable (R) in
/-- The family `{(b, a) | ρ(a, b)}`, whose member at `a` is `δ_a`. -/
def deltaFamily : Subobject (R.B.carrier ⊗ R.B.carrier) :=
  pull (lift (snd _ _) (fst _ _)) R.relation

theorem holds_deltaFamily (b a : Γ ⟶ R.B.carrier) :
    Family.Holds R.deltaFamily b a ↔ R.Approx a b := by
  change (pull _ _).Factors (lift b a) ↔ _
  rw [holds_pull, comp_lift, lift_snd, lift_fst, relation_holds]

variable (R) in
/-- `a ↦ δ_a` as a map into `Up(B)`. -/
def deltaUp : R.B.carrier ⟶ (Upper.obj R.B).carrier :=
  Upper.encode R.B R.deltaFamily (by
    intro T j p q hpq hp
    rw [holds_deltaFamily] at hp ⊢
    exact hp.upper hpq)

theorem mem_deltaUp (b a : Γ ⟶ R.B.carrier) :
    Upper.Mem R.B b (a ≫ R.deltaUp) ↔ R.Approx a b := by
  rw [deltaUp, Upper.mem_encode, holds_deltaFamily]

theorem deltaUp_factors (hR : R.IsEffective σ) : (R.traceLocus σ).Factors R.deltaUp := by
  rw [traceLocus, holds_inf]
  constructor
  · rw [factors_roundedLocus_iff_mem]
    intro T e b hb
    rw [mem_deltaUp] at hb
    exact hb.interpolate.map fun _ d ⟨c, hac, hcb⟩ =>
      ⟨c, by rw [← Category.assoc, mem_deltaUp]; exact hac, hcb⟩
  · rw [← SemidecidableUpper.admissible_changeParam_iff]
    have e : Family.changeParam (Upper.family R.B) R.deltaUp = R.deltaFamily := by
      apply Matrix.eq_of_pairs
      intro T b a
      change Family.Holds _ b a ↔ Family.Holds _ b a
      rw [Family.holds_changeParam, holds_deltaFamily]
      exact mem_deltaUp b a
    rw [e]
    exact admissible_pullback ρ σ _ hR.classified

/-- `δ : B → Γ_r`, `δ_a(b) = ρ(a, b)`. -/
def delta (hR : R.IsEffective σ) : R.B.carrier ⟶ (R.traceLocus σ : C) :=
  (R.traceLocus σ).factorThru R.deltaUp (deltaUp_factors hR)

@[reassoc (attr := simp)] theorem delta_arrow (hR : R.IsEffective σ) :
    delta hR ≫ (R.traceLocus σ).arrow = R.deltaUp :=
  Subobject.factorThru_arrow ..

@[simp] theorem mem_delta (hR : R.IsEffective σ) (b a : Γ ⟶ R.B.carrier) :
    Upper.Mem R.B b (a ≫ delta hR ≫ (R.traceLocus σ).arrow) ↔ R.Approx a b := by
  rw [delta_arrow, mem_deltaUp]

@[simp] theorem mem_delta_assoc (hR : R.IsEffective σ) (b : Δ ⟶ R.B.carrier) (x : Δ ⟶ Γ)
    (a : Γ ⟶ R.B.carrier) :
    Upper.Mem R.B b (x ≫ a ≫ delta hR ≫ (R.traceLocus σ).arrow) ↔ R.Approx (x ≫ a) b := by
  rw [← Category.assoc, mem_delta]

/-! ### Joins of `δ` over `Σ`-subfamilies of the basis -/

variable (hD : IsDominance ρ σ) (hR : R.IsEffective σ)
variable (hO : IsObservationStructure σ R.B (R.traceLocus σ))

include hD in
/-- `{δ_a | S(a)}` is overt when `S` is a `Σ`-subfamily of the overt basis. -/
theorem overt_deltaImage {T : C} {S : Subobject (R.B.carrier ⊗ T)} (hS : Admissible ρ σ S) :
    OvertFamily ρ σ (Family.image (delta hR) S) :=
  (OvertFamily.of_admissible hD hR.overt hS).image _

/-- `⋁_a S(a) ∧ δ_a`, the join of the overt family `{δ_a | S(a)}` in `Γ_r`. -/
def deltaJoin {T : C} (S : Subobject (R.B.carrier ⊗ T)) (hS : Admissible ρ σ S) :
    T ⟶ (R.traceLocus σ : C) :=
  union hO (Family.image (delta hR) S) (overt_deltaImage hD hR hS)

theorem mem_deltaJoin {T : C} (S : Subobject (R.B.carrier ⊗ T)) (hS : Admissible ρ σ S)
    (b : Δ ⟶ R.B.carrier) (j : Δ ⟶ T) :
    Upper.Mem R.B b (j ≫ deltaJoin hD hR hO S hS ≫ (R.traceLocus σ).arrow) ↔
      Locally Δ (fun _ e => ∃ a : _ ⟶ R.B.carrier, Family.Holds S a (e ≫ j) ∧
        R.Approx a (e ≫ b)) := by
  rw [deltaJoin, union_arrow, ← Family.image_comp, Upper.mem_union_image]
  simp only [mem_delta]

variable {hO} in
/-- A spectral family evaluated at `⋁_a S(a) ∧ δ_a` is `∃a [S(a) ∧ χ(δ_a)]`. -/
theorem IsSpectral.deltaJoin {F : Subobject ((R.traceLocus σ : C) ⊗ Γ)} (hF : IsSpectral hO F)
    {T : C} (g : T ⟶ Γ) (S : Subobject (R.B.carrier ⊗ T)) (hS : Admissible ρ σ S) :
    Family.Holds F (AbstractBasis.deltaJoin hD hR hO S hS) g ↔
      Locally T (fun _ e => ∃ a : _ ⟶ R.B.carrier, Family.Holds S a e ∧
        Family.Holds F (a ≫ delta hR) (e ≫ g)) := by
  rw [AbstractBasis.deltaJoin, hF.join]
  constructor
  · intro h
    refine h.bind fun _ e ⟨u, hu, hFu⟩ => ?_
    exact ((Family.holds_image ..).mp hu).map fun _ d ⟨a, ha, hSa⟩ =>
      ⟨a, hSa, by rw [ha]; simpa only [Category.assoc] using Family.reindex d hFu⟩
  · intro h
    exact h.map fun _ e ⟨a, hSa, hFa⟩ => ⟨a ≫ delta hR, Family.image_intro _ hSa, hFa⟩

/-- (21.1): `⊤ = ⋁_b δ_b`. -/
theorem deltaJoin_top {T : C} :
    deltaJoin hD hR hO (⊤ : Subobject (R.B.carrier ⊗ T)) (hD.total _) = toUnit T ≫ top hO := by
  apply upper_ext
  intro V e b
  rw [mem_deltaJoin]
  simp only [Category.assoc, top_arrow, comp_toUnit_assoc, Upper.mem_top, iff_true]
  exact (R.row_inhabited b).map fun _ d ⟨a, ha⟩ => ⟨a, holds_top _, ha⟩

/-- The family `{(c, t) | ρ(a_t, c)}`. -/
def approxFamily {T : C} (a : T ⟶ R.B.carrier) : Subobject (R.B.carrier ⊗ T) :=
  pull (lift (snd _ _ ≫ a) (fst _ _)) R.relation

theorem holds_approxFamily {T : C} (a : T ⟶ R.B.carrier) (c : Δ ⟶ R.B.carrier) (t : Δ ⟶ T) :
    Family.Holds (approxFamily a) c t ↔ R.Approx (t ≫ a) c := by
  change (pull _ _).Factors (lift c t) ↔ _
  rw [holds_pull, comp_lift, lift_snd_assoc, lift_fst, relation_holds]

include hR in
theorem admissible_approxFamily {T : C} (a : T ⟶ R.B.carrier) :
    Admissible ρ σ (approxFamily (R := R) a) :=
  admissible_pullback ρ σ _ hR.classified

/-- (21.2): `δ_a = ⋁_c ρ(a, c) ∧ δ_c`. -/
theorem deltaJoin_approx {T : C} (a : T ⟶ R.B.carrier) :
    deltaJoin hD hR hO (approxFamily a) (admissible_approxFamily hR a) = a ≫ delta hR := by
  apply upper_ext
  intro V e b
  rw [mem_deltaJoin]
  simp only [Category.assoc]
  rw [← Category.assoc e a, mem_delta, approx_iff_interpolate]
  simp only [holds_approxFamily, Category.assoc]

/-- The family `{(c, t) | ρ(a_t, c) ∧ ρ(b_t, c)}`. -/
def pairApproxFamily {T : C} (a b : T ⟶ R.B.carrier) : Subobject (R.B.carrier ⊗ T) :=
  approxFamily (R := R) a ⊓ approxFamily b

theorem holds_pairApproxFamily {T : C} (a b : T ⟶ R.B.carrier) (c : Δ ⟶ R.B.carrier)
    (t : Δ ⟶ T) :
    Family.Holds (pairApproxFamily a b) c t ↔ R.Approx (t ≫ a) c ∧ R.Approx (t ≫ b) c := by
  change (approxFamily a ⊓ approxFamily b).Factors (lift c t) ↔ _
  rw [holds_inf]
  exact and_congr (holds_approxFamily a c t) (holds_approxFamily b c t)

include hD hR in
theorem admissible_pairApproxFamily {T : C} (a b : T ⟶ R.B.carrier) :
    Admissible ρ σ (pairApproxFamily (R := R) a b) :=
  admissible_inf hD (admissible_approxFamily hR a) (admissible_approxFamily hR b)

/-- (21.3): `δ_a ∧ δ_b = ⋁_c ρ(a, c) ∧ ρ(b, c) ∧ δ_c`. Interpolate `ρ(a, x)` and `ρ(b, x)`
once and take a common upper member in `r(x)`; the reverse is transitivity. -/
theorem deltaJoin_pair {T : C} (a b : T ⟶ R.B.carrier) :
    deltaJoin hD hR hO (pairApproxFamily a b) (admissible_pairApproxFamily hD hR a b) =
      lift (a ≫ delta hR) (b ≫ delta hR) ≫ meet hO := by
  apply upper_ext
  intro V e x
  rw [mem_deltaJoin, lift_meet_arrow, mem_meet_apply]
  simp only [Category.assoc]
  rw [← Category.assoc e a, ← Category.assoc e b, mem_delta, mem_delta]
  simp only [holds_pairApproxFamily, Category.assoc]
  constructor
  · rintro ⟨V', d, hd, c, ⟨hac, hbc⟩, hcx⟩
    exact ⟨Approx.reflect d (hac.trans hcx), Approx.reflect d (hbc.trans hcx)⟩
  · rintro ⟨hax, hbx⟩
    refine hax.interpolate.bind fun V₁ d₁ ⟨y, hay, hyx⟩ => ?_
    refine (hbx.reindex d₁).interpolate.bind fun V₂ d₂ ⟨z, hbz, hzx⟩ => ?_
    refine (R.row_directed (hyx.reindex d₂) hzx).map fun _ d₃ ⟨c, hcx, hyc, hzc⟩ =>
      ⟨c, ⟨?_, ?_⟩, by simpa only [Category.assoc] using hcx⟩
    · simpa only [Category.assoc] using ((hay.reindex d₂).reindex d₃).upper hyc
    · simpa only [Category.assoc] using (hbz.reindex d₃).upper hzc

/-- The semidecidable expansion of a trace: `u = ⋁_b u(b) ∧ δ_b`. -/
theorem deltaJoin_expand {T : C} (u : T ⟶ (R.traceLocus σ : C)) :
    deltaJoin hD hR hO (R.familyOf (u ≫ (R.traceLocus σ).arrow)) (trace_admissible u) = u := by
  apply upper_ext
  intro V e b
  rw [mem_deltaJoin]
  simp only [familyOf, Family.holds_changeParam]
  constructor
  · rintro ⟨V', d, hd, a, ha, hab⟩
    exact Family.reflect d (by
      simpa only [Category.assoc] using trace_mem_of_approx (d ≫ e ≫ u)
        (by simpa only [Category.assoc] using ha) hab)
  · intro hb
    exact (trace_rounded u e hb).map fun _ d ⟨a, ha, hab⟩ =>
      ⟨a, by simpa only [Category.assoc] using ha, hab⟩

/-! ## Theorem 21.2 -/

theorem rounded_inhabited (I : Γ ⟶ R.rounded.carrier) :
    Locally Γ (fun _ e => ∃ b : _ ⟶ R.B.carrier, R.Mem b (e ≫ I)) := by
  simpa only [Mem, Category.assoc] using Ideal.inhabited R.B (I ≫ R.locus.arrow)

theorem rounded_directed {I : Γ ⟶ R.rounded.carrier} {a b : Γ ⟶ R.B.carrier}
    (ha : R.Mem a I) (hb : R.Mem b I) : Locally Γ (fun _ e => ∃ z : _ ⟶ R.B.carrier,
      R.Mem z (e ≫ I) ∧ R.B.relates (e ≫ a) z ∧ R.B.relates (e ≫ b) z) := by
  simpa only [Mem, Category.assoc] using Ideal.directed R.B ha hb

variable (σ) in
/-- `{(u, t) | ∃b [J_t(b) ∧ u(b)]}`: the characters `χ_{J_t}` of a family of rounded
ideals, as one family on `Γ_r`. -/
def pairFamily {T : C} (J : T ⟶ R.rounded.carrier) : Subobject ((R.traceLocus σ : C) ⊗ T) :=
  existsOn R.B.carrier
    (pull (lift (fst _ _) (snd _ _ ≫ snd _ _)) (R.memberFamily J) ⊓
      pull (lift (fst _ _) (snd _ _ ≫ fst _ _))
        (Family.changeParam (Upper.family R.B) (R.traceLocus σ).arrow))

theorem holds_pairFamily {T : C} (J : T ⟶ R.rounded.carrier) (u : Δ ⟶ (R.traceLocus σ : C))
    (t : Δ ⟶ T) :
    Family.Holds (pairFamily σ J) u t ↔ Locally Δ (fun _ e => ∃ b : _ ⟶ R.B.carrier,
      R.Mem b (e ≫ t ≫ J) ∧ Upper.Mem R.B b (e ≫ u ≫ (R.traceLocus σ).arrow)) := by
  change (pairFamily σ J).Factors (lift u t) ↔ _
  rw [pairFamily, holds_existsOn]
  simp only [holds_inf, holds_pull, comp_lift, lift_fst, lift_snd, lift_snd_assoc,
    lift_whiskerLeft, Mem, Ideal.Mem, Upper.Mem, Family.Holds, Category.assoc]

theorem pairFamily_substitute {T : C} (J : T ⟶ R.rounded.carrier) (g : Δ ⟶ T) :
    Family.changeParam (pairFamily σ J) g = pairFamily σ (g ≫ J) := by
  apply Matrix.eq_of_pairs
  intro V u t
  change Family.Holds _ u t ↔ Family.Holds _ u t
  rw [Family.holds_changeParam, holds_pairFamily, holds_pairFamily]
  simp only [Category.assoc]

include hD hR in
/-- If `J` has `Σ`-valued membership then `χ_J` is `Σ`-valued: overtness of `B`. -/
theorem admissible_pairFamily {T : C} {J : T ⟶ R.rounded.carrier}
    (hJ : Admissible ρ σ (R.memberFamily J)) : Admissible ρ σ (pairFamily σ J) :=
  hR.overt _ _ (admissible_inf hD (admissible_pullback ρ σ _ hJ)
    (admissible_pullback ρ σ _ ((SemidecidableUpper.admissible_changeParam_iff _).mpr
      ((holds_inf ..).mp (Subobject.factors_self (R.traceLocus σ))).2)))

/-- `χ_J(u) = ∃b [J(b) ∧ u(b)]` is a character: ideality gives the top and finite meets,
inhabitedness gives the constants, existential interchange gives the overt joins. -/
theorem isSpectral_pairFamily {T : C} (J : T ⟶ R.rounded.carrier) :
    IsSpectral hO (pairFamily σ J) where
  monotone g u v huv hu := by
    rw [holds_pairFamily] at hu ⊢
    exact hu.map fun _ e ⟨b, hb, hub⟩ => ⟨b, hb, (Upper.relates_iff _ _ _).mp huv e b hub⟩
  constant g s := by
    rw [holds_pairFamily]
    constructor
    · rintro ⟨V, e, he, b, -, hb⟩
      rw [mem_const_arrow] at hb
      exact holds_of_cover e hb
    · intro h
      exact (rounded_inhabited (g ≫ J)).map fun _ e ⟨b, hb⟩ =>
        ⟨b, hb, (mem_const_arrow ..).mpr (holds_precomp h e)⟩
  top g := by
    rw [holds_pairFamily]
    exact (rounded_inhabited (g ≫ J)).map fun _ e ⟨b, hb⟩ => ⟨b, hb, mem_top_arrow ..⟩
  meet g u v := by
    rw [holds_pairFamily]
    constructor
    · intro h
      exact ⟨(holds_pairFamily ..).mpr (h.map fun _ e ⟨b, hb, h'⟩ =>
          ⟨b, hb, ((mem_meet_arrow ..).mp h').1⟩),
        (holds_pairFamily ..).mpr (h.map fun _ e ⟨b, hb, h'⟩ =>
          ⟨b, hb, ((mem_meet_arrow ..).mp h').2⟩)⟩
    · rintro ⟨hu, hv⟩
      have hu' := (holds_pairFamily ..).mp hu
      refine hu'.bind fun T₁ e₁ ⟨b, hb, hub⟩ => ?_
      have hv' := (holds_pairFamily J (e₁ ≫ v) (e₁ ≫ g)).mp (Family.reindex e₁ hv)
      refine hv'.bind fun T₂ e₂ ⟨b', hb', hvb'⟩ => ?_
      have hb₂ : R.Mem (e₂ ≫ b) (e₂ ≫ e₁ ≫ g ≫ J) := hb.reindex e₂
      have hb'₂ : R.Mem b' (e₂ ≫ e₁ ≫ g ≫ J) := by simpa only [Category.assoc] using hb'
      refine (rounded_directed hb₂ hb'₂).map fun _ e₃ ⟨c, hc, hbc, hb'c⟩ =>
        ⟨c, by simpa only [Category.assoc] using hc, (mem_meet_arrow ..).mpr ⟨?_, ?_⟩⟩
      · have h₁ := Family.reindex (e₃ ≫ e₂) hub
        simpa only [Category.assoc] using
          Upper.upper R.B hbc (by simpa only [Category.assoc] using h₁)
      · have h₂ := Family.reindex e₃ hvb'
        simpa only [Category.assoc] using
          Upper.upper R.B hb'c (by simpa only [Category.assoc] using h₂)
  join g S hS := by
    rw [holds_pairFamily]
    constructor
    · intro h
      refine h.bind fun T₁ e₁ ⟨b, hb, hmem⟩ => ?_
      rw [ObservationAlgebra.mem_union hO] at hmem
      exact hmem.map fun _ d ⟨u, hSu, hbu⟩ => ⟨u, by simpa only [Category.assoc] using hSu,
        (holds_pairFamily ..).mpr (Locally.here ⟨d ≫ b,
          by simpa only [Category.id_comp, Category.assoc] using hb.reindex d,
          by simpa only [Category.id_comp] using hbu⟩)⟩
    · intro h
      refine h.bind fun T₁ e₁ ⟨u, hSu, hu⟩ => ?_
      rw [holds_pairFamily] at hu
      refine hu.map fun _ d ⟨b, hb, hbu⟩ => ⟨b, by simpa only [Category.assoc] using hb, ?_⟩
      rw [ObservationAlgebra.mem_union hO]
      have hS' := Family.reindex d hSu
      exact Locally.here ⟨d ≫ u, by simpa only [Category.id_comp, Category.assoc] using hS',
        by simpa only [Category.id_comp, Category.assoc] using hbu⟩

/-- `{(a, χ) | χ(δ_a)}`: the ideals `I_χ`. -/
def charFamily : Subobject (R.B.carrier ⊗ (spec hO).carrier) :=
  pull (delta hR ▷ _) (specFamily hO)

theorem holds_charFamily (a : Δ ⟶ R.B.carrier) (χ : Δ ⟶ (spec hO).carrier) :
    Family.Holds (charFamily hR hO) a χ ↔ SpecHolds hO (a ≫ delta hR) χ := by
  simp only [Family.Holds, charFamily, holds_pull, lift_whiskerRight]

theorem specHolds_iff (u : Δ ⟶ (R.traceLocus σ : C)) (e : Δ ⟶ Γ) (χ : Γ ⟶ (spec hO).carrier) :
    Family.Holds (Family.changeParam (specFamily hO) χ) u e ↔ SpecHolds hO u (e ≫ χ) :=
  Family.holds_changeParam ..

include hD in
/-- `I_χ(a) = χ(δ_a)` is an ideal: lower because rows of `r` are lower, inhabited by (21.1),
directed by (21.3). -/
theorem isIdeal_charFamily : Ideal.IsIdeal R.B (charFamily hR hO) where
  lower j a b hab hb := by
    rw [holds_charFamily] at hb ⊢
    have h := (isSpectral hO j).monotone (𝟙 _) (u := b ≫ delta hR) (v := a ≫ delta hR)
      ((Upper.relates_iff _ _ _).mpr fun _ e c hc => by
        simp only [Category.assoc] at hc ⊢
        rw [← Category.assoc e b, mem_delta] at hc
        rw [← Category.assoc e a, mem_delta]
        exact hc.lower (R.B.reindex e hab))
    rw [specHolds_iff, specHolds_iff, Category.id_comp] at h
    exact h hb
  inhabited j := by
    have h := (isSpectral hO j).top (𝟙 _)
    rw [← deltaJoin_top hD hR hO, IsSpectral.deltaJoin hD hR (isSpectral hO j)] at h
    exact h.map fun _ e ⟨a, _, ha⟩ => ⟨a, by
      rw [holds_charFamily]
      simpa only [specHolds_iff, Category.comp_id] using ha⟩
  directed j a b ha hb := by
    rw [holds_charFamily] at ha hb
    have h := ((isSpectral hO j).meet (𝟙 _) (a ≫ delta hR) (b ≫ delta hR)).mpr
      ⟨by rwa [specHolds_iff, Category.id_comp], by rwa [specHolds_iff, Category.id_comp]⟩
    rw [← deltaJoin_pair hD hR hO, IsSpectral.deltaJoin hD hR (isSpectral hO j)] at h
    exact h.map fun _ e ⟨c, hc, hχ⟩ => by
      rw [holds_pairApproxFamily] at hc
      refine ⟨c, ?_, hc.1.le, hc.2.le⟩
      rw [holds_charFamily]
      simpa only [specHolds_iff, Category.comp_id] using hχ

/-- `I_χ` is rounded, by (21.2). -/
theorem charIdeal_rounded :
    R.locus.Factors (Ideal.encode R.B (charFamily hR hO) (isIdeal_charFamily hD hR hO)) := by
  rw [factors_locus_iff_rounded]
  intro T e b hb
  rw [Ideal.mem_encode, holds_charFamily] at hb
  have h := (specHolds_iff hO (b ≫ delta hR) (𝟙 T) e).mpr
    (by simpa only [Category.id_comp] using hb)
  rw [← deltaJoin_approx hD hR hO b, IsSpectral.deltaJoin hD hR (isSpectral hO e)] at h
  exact h.map fun _ d ⟨c, hc, hχ⟩ => ⟨c, by
    rw [← Category.assoc, Ideal.mem_encode, holds_charFamily]
    simpa only [specHolds_iff, Category.comp_id] using hχ, by
    rwa [holds_approxFamily] at hc⟩

/-- `χ ↦ I_χ`, `I_χ(a) = χ(δ_a)`, on underlying objects. -/
def fromSpecArrow : (spec hO).carrier ⟶ R.rounded.carrier :=
  R.locus.factorThru _ (charIdeal_rounded hD hR hO)

theorem mem_fromSpecArrow (a : Δ ⟶ R.B.carrier) (χ : Δ ⟶ (spec hO).carrier) :
    R.Mem a (χ ≫ fromSpecArrow hD hR hO) ↔ SpecHolds hO (a ≫ delta hR) χ := by
  rw [Mem, Category.assoc, fromSpecArrow, Subobject.factorThru_arrow, Ideal.mem_encode,
    holds_charFamily]

theorem mem_fromSpecArrow_assoc (a : Δ ⟶ R.B.carrier) (x : Δ ⟶ Γ) (χ : Γ ⟶ (spec hO).carrier) :
    R.Mem a (x ≫ χ ≫ fromSpecArrow hD hR hO) ↔ SpecHolds hO (a ≫ delta hR) (x ≫ χ) := by
  rw [← Category.assoc, mem_fromSpecArrow]

/-- `I ↦ χ_I`, `χ_I(u) = ∃b [I(b) ∧ u(b)]`, on underlying objects. -/
def toSpecArrow : R.rounded.carrier ⟶ (spec hO).carrier :=
  specEncode hO (pairFamily σ (𝟙 R.rounded.carrier)) (isSpectral_pairFamily hO _)

theorem specHolds_toSpecArrow (u : Δ ⟶ (R.traceLocus σ : C)) (I : Δ ⟶ R.rounded.carrier) :
    SpecHolds hO u (I ≫ toSpecArrow hO) ↔ Locally Δ (fun _ e => ∃ b : _ ⟶ R.B.carrier,
      R.Mem b (e ≫ I) ∧ Upper.Mem R.B b (e ≫ u ≫ (R.traceLocus σ).arrow)) := by
  rw [toSpecArrow, holds_specEncode, holds_pairFamily]
  simp only [Category.comp_id]

theorem changeParam_toSpecArrow (I : Δ ⟶ R.rounded.carrier) :
    Family.changeParam (specFamily hO) (I ≫ toSpecArrow hO) = pairFamily σ I := by
  apply Matrix.eq_of_pairs
  intro V u t
  change Family.Holds _ u t ↔ Family.Holds _ u t
  rw [specHolds_iff, ← Category.assoc, specHolds_toSpecArrow, holds_pairFamily]

/-- `I_{χ_I} = I`, by roundedness of `I`. -/
theorem toSpecArrow_fromSpecArrow : toSpecArrow hO ≫ fromSpecArrow hD hR hO = 𝟙 _ := by
  apply R.rounded_ext
  intro T e a
  rw [← Category.assoc, mem_fromSpecArrow, specHolds_toSpecArrow, Category.comp_id,
    mem_iff_rounded]
  simp only [Category.assoc, mem_delta_assoc]

/-- `χ_{I_χ} = χ`, by the trace expansion and preservation of overt joins. -/
theorem fromSpecArrow_toSpecArrow : fromSpecArrow hD hR hO ≫ toSpecArrow hO = 𝟙 _ := by
  apply spec_ext
  intro T e u
  rw [← Category.assoc, specHolds_toSpecArrow, Category.comp_id]
  have key := IsSpectral.deltaJoin hD hR (isSpectral hO e) (𝟙 T)
    (R.familyOf (u ≫ (R.traceLocus σ).arrow)) (trace_admissible u)
  rw [deltaJoin_expand hD hR hO u, specHolds_iff, Category.id_comp] at key
  rw [key]
  simp only [familyOf, Family.holds_changeParam, Category.comp_id, mem_fromSpecArrow_assoc]
  constructor
  · exact fun h => h.map fun _ d ⟨b, hb, hu⟩ => ⟨b, hu, hb⟩
  · exact fun h => h.map fun _ d ⟨b, hu, hb⟩ => ⟨b, hb, hu⟩

theorem fromSpecArrow_mono {χ ψ : Γ ⟶ (spec hO).carrier} (h : (spec hO).relates χ ψ) :
    R.rounded.relates (χ ≫ fromSpecArrow hD hR hO) (ψ ≫ fromSpecArrow hD hR hO) := by
  rw [rounded_relates]
  intro T e b hb
  rw [mem_fromSpecArrow_assoc] at hb ⊢
  exact (spec_relates hO χ ψ).mp h e _ hb

theorem toSpecArrow_mono {I J : Γ ⟶ R.rounded.carrier} (h : R.rounded.relates I J) :
    (spec hO).relates (I ≫ toSpecArrow hO) (J ≫ toSpecArrow hO) := by
  rw [spec_relates]
  intro T e u hu
  rw [← Category.assoc, specHolds_toSpecArrow] at hu ⊢
  exact hu.map fun _ d ⟨b, hb, hub⟩ => ⟨b, by
    simpa only [Category.assoc] using (R.rounded_relates I J).mp h (d ≫ e) b
      (by simpa only [Category.assoc] using hb), hub⟩

/-- **Theorem 21.2**, first isomorphism: `Spec_Ω(Γ_r) ≅ D_r`, by `χ ↦ I_χ`,
`I_χ(a) = χ(δ_a)`, with inverse `I ↦ χ_I`, `χ_I(u) = ∃b [I(b) ∧ u(b)]`. -/
def specIso : spec hO ≅ R.rounded :=
  OmegaCat.isoOfArrows (fromSpecArrow hD hR hO) (toSpecArrow hO)
    (fun _ _ _ h => fromSpecArrow_mono hD hR hO h) (fun _ _ _ h => toSpecArrow_mono hO h)
    (fromSpecArrow_toSpecArrow hD hR hO) (toSpecArrow_fromSpecArrow hD hR hO)

@[simp] theorem specIso_hom_arrow : (specIso hD hR hO).hom.arrow = fromSpecArrow hD hR hO := rfl

@[simp] theorem specIso_inv_arrow : (specIso hD hR hO).inv.arrow = toSpecArrow hO := rfl

/-- `PtΣ(D_r)` as a subobject of `D_r`. -/
abbrev ptLocus : Subobject R.rounded.carrier := Points.points σ R.rounded (R.obs σ)

theorem memberFamily_fromSpecArrow (χ : Δ ⟶ (spec hO).carrier) :
    R.memberFamily (χ ≫ fromSpecArrow hD hR hO) =
      pull (delta hR ▷ Δ) (Family.changeParam (specFamily hO) χ) := by
  apply Matrix.eq_of_pairs
  intro T a t
  change Family.Holds _ a t ↔ (pull _ _).Factors (lift a t)
  rw [holds_memberFamily, holds_pull, lift_whiskerRight, ← Category.assoc, mem_fromSpecArrow]
  exact (specHolds_iff hO _ _ _).symm

theorem fromSpec_points (χ : Δ ⟶ (sigmaSpecLocus hO : C)) :
    (ptLocus (R := R) (σ := σ)).Factors (χ ≫ postcomposeArrow hO ≫ fromSpecArrow hD hR hO) := by
  rw [ptLocus, points_eq hD hR, factors_sigmaRounded_iff, ← Category.assoc,
    memberFamily_fromSpecArrow]
  exact admissible_pullback ρ σ _ (admissible_postcompose hO χ)

include hD hR in
theorem toSpec_admissible (I : Δ ⟶ (ptLocus (R := R) (σ := σ) : C)) :
    Admissible ρ σ (Family.changeParam (specFamily hO)
      ((I ≫ (ptLocus (R := R) (σ := σ)).arrow) ≫ toSpecArrow hO)) := by
  rw [changeParam_toSpecArrow]
  apply admissible_pairFamily hD hR
  rw [← factors_sigmaRounded_iff, ← points_eq hD hR]
  exact Subobject.factors_comp_arrow I

/-- `Spec_Σ(Γ_r) → PtΣ(D_r)` on underlying objects. -/
def sigmaFromSpec : (sigmaSpecLocus hO : C) ⟶ (ptLocus (R := R) (σ := σ) : C) :=
  (ptLocus (R := R) (σ := σ)).factorThru (postcomposeArrow hO ≫ fromSpecArrow hD hR hO)
    (by simpa only [Category.id_comp] using fromSpec_points hD hR hO (𝟙 _))

@[reassoc (attr := simp)] theorem sigmaFromSpec_arrow :
    sigmaFromSpec hD hR hO ≫ (ptLocus (R := R) (σ := σ)).arrow =
      postcomposeArrow hO ≫ fromSpecArrow hD hR hO :=
  Subobject.factorThru_arrow ..

/-- `PtΣ(D_r) → Spec_Σ(Γ_r)` on underlying objects. -/
def sigmaToSpec : (ptLocus (R := R) (σ := σ) : C) ⟶ (sigmaSpecLocus hO : C) :=
  sigmaLift hO _ (by simpa only [Category.id_comp] using toSpec_admissible hD hR hO (𝟙 _))

@[reassoc (attr := simp)] theorem sigmaToSpec_postcompose :
    sigmaToSpec hD hR hO ≫ postcomposeArrow hO =
      (ptLocus (R := R) (σ := σ)).arrow ≫ toSpecArrow hO :=
  sigmaLift_postcompose ..

theorem sigmaFromSpec_mono {x y : Γ ⟶ (sigmaSpecLocus hO : C)}
    (h : (spec hO).relates (x ≫ postcomposeArrow hO) (y ≫ postcomposeArrow hO)) :
    R.rounded.relates ((x ≫ sigmaFromSpec hD hR hO) ≫ (ptLocus (R := R) (σ := σ)).arrow)
      ((y ≫ sigmaFromSpec hD hR hO) ≫ (ptLocus (R := R) (σ := σ)).arrow) := by
  simpa only [Category.assoc, sigmaFromSpec_arrow] using fromSpecArrow_mono hD hR hO h

theorem sigmaToSpec_mono {x y : Γ ⟶ (ptLocus (R := R) (σ := σ) : C)}
    (h : R.rounded.relates (x ≫ (ptLocus (R := R) (σ := σ)).arrow)
      (y ≫ (ptLocus (R := R) (σ := σ)).arrow)) :
    (spec hO).relates ((x ≫ sigmaToSpec hD hR hO) ≫ postcomposeArrow hO)
      ((y ≫ sigmaToSpec hD hR hO) ≫ postcomposeArrow hO) := by
  simpa only [Category.assoc, sigmaToSpec_postcompose] using toSpecArrow_mono hO h

/-- **Theorem 21.2**, second isomorphism: `Spec_Σ(Γ_r) ≅ PtΣ(D_r)`. A `Σ`-valued character
gives an ideal with `Σ`-valued membership, and conversely `χ_I` is `Σ`-valued by
overtness of `B`. -/
def sigmaSpecIso : sigmaSpec hO ≅ ObservedPreorder.ptCat (R.effective hD).A :=
  OmegaCat.isoOfArrows (sigmaFromSpec hD hR hO) (sigmaToSpec hD hR hO)
    (fun _ _ _ h => (OmegaCat.induced_relates ..).mpr
      (sigmaFromSpec_mono hD hR hO ((OmegaCat.induced_relates ..).mp h)))
    (fun _ _ _ h => (OmegaCat.induced_relates ..).mpr
      (sigmaToSpec_mono hD hR hO ((OmegaCat.induced_relates ..).mp h)))
    (by
      apply (cancel_mono (postcomposeArrow hO)).mp
      rw [Category.assoc, sigmaToSpec_postcompose, sigmaFromSpec_arrow_assoc,
        fromSpecArrow_toSpecArrow, Category.comp_id, Category.id_comp])
    (by
      apply (cancel_mono (ptLocus (R := R) (σ := σ)).arrow).mp
      rw [Category.assoc, sigmaFromSpec_arrow, sigmaToSpec_postcompose_assoc,
        toSpecArrow_fromSpecArrow, Category.comp_id, Category.id_comp])

/-- **Theorem 21.2**, compatibility: under the two isomorphisms, `i ∘ − : Spec_Σ(Γ_r) →
Spec_Ω(Γ_r)` is the effective-point inclusion `PtΣ(D_r) ↪ D_r`. -/
theorem sigmaSpecIso_comm :
    (sigmaSpecIso hD hR hO).hom ≫ ObservedPreorder.ptIncl (R.effective hD).A =
      postcompose hO ≫ (specIso hD hR hO).hom :=
  OmegaFunctor.ext (sigmaFromSpec_arrow hD hR hO)

/-! ## Corollary 21.3 -/

/-- A trace is the join of the `δ_a` below it: `u(b) ⇔ ∃a [u(a) ∧ ρ(a, b)]`. -/
theorem mem_trace_iff (u : Γ ⟶ (R.traceLocus σ : C)) (b : Γ ⟶ R.B.carrier) :
    Upper.Mem R.B b (u ≫ (R.traceLocus σ).arrow) ↔ Locally Γ (fun _ e => ∃ a : _ ⟶ R.B.carrier,
      R.Approx a (e ≫ b) ∧ Upper.Mem R.B a (e ≫ u ≫ (R.traceLocus σ).arrow)) := by
  constructor
  · intro hb
    have h := trace_rounded u (𝟙 _) (by simpa only [Category.id_comp] using hb)
    exact h.map fun _ d ⟨a, ha, hab⟩ => ⟨a, hab, by simpa only [Category.id_comp] using ha⟩
  · rintro ⟨V, d, hd, a, hab, ha⟩
    exact Family.reflect d (by
      simpa only [Category.assoc] using trace_mem_of_approx (d ≫ u)
        (by simpa only [Category.assoc] using ha) hab)

variable {S : AbstractBasis ρ} (hS : S.IsEffective σ)
variable (hOS : IsObservationStructure σ S.B (S.traceLocus σ))

/-- Definition 19.7: the extension `⟨v⟩` of a semidecidable trace is an observation of `D_s`. -/
theorem extensionMap_obs (v : Γ ⟶ (S.traceLocus σ : C)) :
    (S.obs σ).Factors (v ≫ (S.traceLocus σ).arrow ≫ S.extensionMap.arrow) := by
  have h₀ := S.scottLocus_extensionMap (v ≫ (S.traceLocus σ).arrow)
  rw [Category.assoc] at h₀
  refine (S.factors_obs_iff _).mpr ⟨(Upper.factors_scottLocus _).mp h₀, ?_⟩
  have e : (v ≫ (S.traceLocus σ).arrow ≫ S.extensionMap.arrow) ≫ S.traceMap.arrow =
      v ≫ (S.traceLocus σ).arrow := by
    simpa only [Category.assoc] using S.extensionMap_traceMap_apply (traceLocus_rounded v)
  rw [e]
  exact traceLocus_semidecidable v

/-- Definition 19.7: the trace of an observation of `D_r` is a semidecidable trace. -/
theorem traceMap_traceLocus {U : Γ ⟶ (Upper.obj R.rounded).carrier} (hU : (R.obs σ).Factors U) :
    (R.traceLocus σ).Factors (U ≫ R.traceMap.arrow) := by
  have h := (R.factors_obs_iff U).mp hU
  rw [traceLocus, holds_inf]
  exact ⟨R.roundedLocus_traceMap ((Upper.factors_scottLocus _).mpr h.1), h.2⟩

/-- An effective Scott map acts by inverse image on observations. Through Definition 19.7 this
is `f* : Γ_s → Γ_r`, `v ↦ tr_r(f⁻¹⟨v⟩_s)`. -/
def inverseImage (f : R.effective hD ⟶ S.effective hD) :
    (S.traceLocus σ : C) ⟶ (R.traceLocus σ : C) :=
  (R.traceLocus σ).factorThru
    ((S.traceLocus σ).arrow ≫ S.extensionMap.arrow ≫ Upper.comap f.f.map ≫ R.traceMap.arrow) (by
      have h := scottMap_isEffectiveMap f _ (extensionMap_obs (𝟙 _))
      simpa only [Category.id_comp, Category.assoc, scottMap_f] using traceMap_traceLocus h)

@[reassoc (attr := simp)] theorem inverseImage_arrow (f : R.effective hD ⟶ S.effective hD) :
    inverseImage hD f ≫ (R.traceLocus σ).arrow =
      (S.traceLocus σ).arrow ≫ S.extensionMap.arrow ≫ Upper.comap f.f.map ≫ R.traceMap.arrow :=
  Subobject.factorThru_arrow ..

/-- (20.2) for semidecidable traces: `f*(v)(b) = ∃c [F(r(b))(c) ∧ v(c)]`. -/
theorem mem_inverseImage (f : R.effective hD ⟶ S.effective hD) (b : Δ ⟶ R.B.carrier)
    (v : Δ ⟶ (S.traceLocus σ : C)) :
    Upper.Mem R.B b (v ≫ inverseImage hD f ≫ (R.traceLocus σ).arrow) ↔
      Family.Holds (S.pairFamily σ (R.basic.arrow ≫ f.f.map.arrow)) v b := by
  rw [inverseImage_arrow, holds_pairFamily]
  simp only [← Category.assoc]
  rw [mem_traceMap, Upper.mem_comap, mem_extensionMap]
  simp only [Category.assoc]

/-- The inverse image of an effective Scott map preserves the operations of `Γ`: each
evaluation `v ↦ f*(v)(b)` is the character `χ_{F(r(b))}`. -/
theorem isHom_inverseImage (f : R.effective hD ⟶ S.effective hD) :
    IsHom hOS hO (inverseImage hD f) := by
  apply isHom_of_spectral
  have e : evalFamily (inverseImage hD f ≫ (R.traceLocus σ).arrow) =
      S.pairFamily σ (R.basic.arrow ≫ f.f.map.arrow) := by
    apply Matrix.eq_of_pairs
    intro T v b
    change Family.Holds _ v b ↔ Family.Holds _ v b
    rw [holds_evalFamily]
    exact mem_inverseImage hD f b v
  rw [e]
  exact isSpectral_pairFamily hOS _

variable {hO hOS} in
include hD in
/-- The trace expansion `v = ⋁_c v(c) ∧ δ_c` pushed through `h`:
`h(v)(b) = ∃c [v(c) ∧ h(δ_c)(b)]`. -/
theorem mem_hom_iff {h : (S.traceLocus σ : C) ⟶ (R.traceLocus σ : C)} (hh : IsHom hOS hO h)
    (v : Δ ⟶ (S.traceLocus σ : C)) (b : Δ ⟶ R.B.carrier) :
    Upper.Mem R.B b (v ≫ h ≫ (R.traceLocus σ).arrow) ↔ Locally Δ (fun _ d =>
      ∃ c : _ ⟶ S.B.carrier, Upper.Mem S.B c (d ≫ v ≫ (S.traceLocus σ).arrow) ∧
        Upper.Mem R.B (d ≫ b) (c ≫ delta hS ≫ h ≫ (R.traceLocus σ).arrow)) := by
  have e₁ : v ≫ h = deltaJoin hD hS hOS (S.familyOf (v ≫ (S.traceLocus σ).arrow))
      (trace_admissible v) ≫ h := by
    rw [deltaJoin_expand]
  rw [← Category.assoc, e₁, deltaJoin, hh.map_join, union_arrow, ← Family.image_comp,
    ← Family.image_comp, ← Category.id_comp (Upper.union R.B _), Upper.mem_union_image]
  simp only [familyOf, Family.holds_changeParam, Category.comp_id]

variable {hOS} in
/-- `F_h : D_r → D_s`: `I ↦ I_{χ_I ∘ h}`, through the two instances of Theorem 21.2. -/
def matrixMap {h : (S.traceLocus σ : C) ⟶ (R.traceLocus σ : C)} (hh : IsHom hOS hO h) :
    R.rounded ⟶ S.rounded :=
  (specIso hD hR hO).inv ≫ specMap hO hh ≫ (specIso hD hS hOS).hom

variable {hOS} in
/-- Corollary 21.3: the matrix `m(b, c) = h(δ_c)(b)` of a map `h : Γ_s → Γ_r`. Each row is
the ideal `I_{ev_b ∘ h}` of Theorem 21.2. -/
def matrix {h : (S.traceLocus σ : C) ⟶ (R.traceLocus σ : C)} (hh : IsHom hOS hO h) :
    R.B ⟶ Ideal.obj S.B :=
  R.mapKleisli S (matrixMap hD hR hO hS hh)

variable {hOS} in
/-- `m(b, c) = h(δ_c)(b)`. -/
theorem mem_matrix {h : (S.traceLocus σ : C) ⟶ (R.traceLocus σ : C)} (hh : IsHom hOS hO h)
    (b : Δ ⟶ R.B.carrier) (c : Δ ⟶ S.B.carrier) :
    Ideal.Mem S.B c (b ≫ (matrix hD hR hO hS hh).arrow) ↔
      Upper.Mem R.B b (c ≫ delta hS ≫ h ≫ (R.traceLocus σ).arrow) := by
  rw [matrix, mem_mapKleisli]
  simp only [matrixMap, OmegaFunctor.arrow_comp, specIso_inv_arrow, specIso_hom_arrow,
    specMap_arrow]
  simp only [← Category.assoc]
  rw [mem_fromSpecArrow, specHolds_specMapArrow, specHolds_toSpecArrow, mem_trace_iff]
  simp only [← Category.assoc, mem_basic]

variable {hOS} in
/-- Corollary 21.3: `m = s ⋆ m ⋆ r`. Rounding in the target holds because the rows are in
`D_s`; rounding in the source holds because each `h(δ_c)` lies in `Γ_r`. -/
theorem matrix_isApproximable {h : (S.traceLocus σ : C) ⟶ (R.traceLocus σ : C)}
    (hh : IsHom hOS hO h) : R.IsApproximable S (matrix hD hR hO hS hh) := by
  rw [isApproximable_iff]
  constructor
  · exact OmegaFunctor.ext ((S.factors_locus _).mp (R.mapKleisli_factors S _))
  · apply OmegaFunctor.ext
    apply Ideal.ext S.B
    intro T e c
    rw [OmegaFunctor.arrow_comp, ← Category.assoc, Ideal.mem_extend, mem_matrix]
    have ht := mem_trace_iff (c ≫ delta hS ≫ h) e
    simp only [Category.assoc] at ht
    rw [ht]
    simp only [mem_matrix, Category.assoc]
    constructor
    · exact fun h' => h'.map fun _ d ⟨a, ha, hm⟩ => ⟨a, by simpa only [Approx, Category.assoc]
        using ha, hm⟩
    · exact fun h' => h'.map fun _ d ⟨a, ha, hm⟩ => ⟨a, by simpa only [Approx, Category.assoc]
        using ha, hm⟩

variable {hOS} in
/-- Corollary 21.3: the rows of `m` are semidecidable, since `h(δ_c) ∈ Γ_r` is `Σ`-valued. -/
theorem matrix_admissible {h : (S.traceLocus σ : C) ⟶ (R.traceLocus σ : C)}
    (hh : IsHom hOS hO h) :
    Admissible ρ σ (Ideal.kleisliMatrix (matrix hD hR hO hS hh)).relation := by
  have e : (Ideal.kleisliMatrix (matrix hD hR hO hS hh)).relation =
      pull (lift (snd _ _) (fst _ _)) (R.familyOf ((delta hS ≫ h) ≫ (R.traceLocus σ).arrow)) := by
    apply Matrix.eq_of_pairs
    intro T c b
    refine (Ideal.kleisliMatrix_holds _ c b).trans ?_
    rw [mem_matrix, holds_pull, comp_lift, lift_snd, lift_fst]
    change _ ↔ Family.Holds (R.familyOf _) b c
    rw [familyOf, Family.holds_changeParam]
    simp only [Category.assoc]
  rw [e]
  exact admissible_pullback ρ σ _ (trace_admissible (delta hS ≫ h))

/-- A trace homomorphism recovers the matrix of an effective map: the matrix of `f*` is
`m_f`, `f*(δ_c)(b) = F(r(b))(c)`. -/
theorem matrix_inverseImage (f : R.effective hD ⟶ S.effective hD) :
    matrix hD hR hO hS (isHom_inverseImage hD hO hOS f) = R.mapKleisli S f.f.map := by
  apply OmegaFunctor.ext
  apply Ideal.ext S.B
  intro T b c
  rw [mem_matrix, ← Category.assoc c, mem_inverseImage, holds_pairFamily, mem_mapKleisli,
    S.mem_iff_rounded]
  simp only [Category.assoc, mem_delta_assoc]

variable {hOS} in
/-- The inverse-image operation of the effective map of `m(b, c) = h(δ_c)(b)` is `h`, by the
trace expansions. -/
theorem inverseImage_matrix {h : (S.traceLocus σ : C) ⟶ (R.traceLocus σ : C)}
    (hh : IsHom hOS hO h) :
    inverseImage hD ((R.effectiveEquiv S hD hR hS).symm ⟨matrix hD hR hO hS hh,
      matrix_isApproximable hD hR hO hS hh, matrix_admissible hD hR hO hS hh⟩) = h := by
  apply upper_ext
  intro T e b
  rw [mem_inverseImage, holds_pairFamily, mem_hom_iff hD hS hh]
  have hm := mapKleisli_mapOf (matrix_isApproximable hD hR hO hS hh)
  have key {V : C} (x : V ⟶ R.B.carrier) (c : V ⟶ S.B.carrier) :
      S.Mem c (x ≫ R.basic.arrow ≫ (R.mapOf S (matrix hD hR hO hS hh)).f.arrow) ↔
        Upper.Mem R.B x (c ≫ delta hS ≫ h ≫ (R.traceLocus σ).arrow) := by
    rw [← mem_mapKleisli, hm, mem_matrix]
  simp only [effectiveEquiv_symm_map]
  constructor
  · exact fun h' => h'.map fun _ d ⟨c, hc, hv⟩ => ⟨c, hv, by
      rw [← key]; simpa only [Category.assoc] using hc⟩
  · exact fun h' => h'.map fun _ d ⟨c, hv, hc⟩ => ⟨c, by
      have := (key (d ≫ b) c).mpr hc; simpa only [Category.assoc] using this, hv⟩

/-- **Corollary 21.3 (semidecidable observation duality).** For effective bases,
effective Scott maps `D_r → D_s` are in bijection with the maps `Γ_s → Γ_r` preserving
finite meets, overt joins and `Σ`-constants. The forward map is inverse image on
observations. The backward map sends `h` to the ideal extension of
`m(b, c) = h(δ_c)(b)`. -/
def semidecidableDuality :
    (R.effective hD ⟶ S.effective hD) ≃
      {h : (S.traceLocus σ : C) ⟶ (R.traceLocus σ : C) // IsHom hOS hO h} where
  toFun f := ⟨inverseImage hD f, isHom_inverseImage hD hO hOS f⟩
  invFun h := (R.effectiveEquiv S hD hR hS).symm ⟨matrix hD hR hO hS h.property,
    matrix_isApproximable hD hR hO hS h.property, matrix_admissible hD hR hO hS h.property⟩
  left_inv f := by
    apply (R.effectiveEquiv S hD hR hS).injective
    rw [Equiv.apply_symm_apply]
    exact Subtype.ext (matrix_inverseImage hD hR hO hS hOS f)
  right_inv h := Subtype.ext (inverseImage_matrix hD hR hO hS h.property)

@[simp] theorem semidecidableDuality_apply (f : R.effective hD ⟶ S.effective hD) :
    (semidecidableDuality hD hR hO hS hOS f).val = inverseImage hD f := rfl

/-- The matrix of `semidecidableDuality.symm h` is `m(b, c) = h(δ_c)(b)`. -/
theorem effectiveEquiv_semidecidableDuality_symm
    (h : {h : (S.traceLocus σ : C) ⟶ (R.traceLocus σ : C) // IsHom hOS hO h}) :
    (R.effectiveEquiv S hD hR hS ((semidecidableDuality hD hR hO hS hOS).symm h)).val =
      matrix hD hR hO hS h.property := by
  change (R.effectiveEquiv S hD hR hS ((R.effectiveEquiv S hD hR hS).symm _)).val = _
  rw [Equiv.apply_symm_apply]

/-- A trace homomorphism recovers the matrix: the matrix `m(b, c) = h(δ_c)(b)` of the trace
homomorphism of `f` is the Kleisli matrix of Theorem 20.1. -/
theorem semidecidableDuality_matrix (f : R.effective hD ⟶ S.effective hD) :
    matrix hD hR hO hS (semidecidableDuality hD hR hO hS hOS f).property =
      (R.effectiveEquiv S hD hR hS f).val :=
  matrix_inverseImage hD hR hO hS hOS f

/-- Corollary 21.3, functoriality: identities go to identities. -/
theorem inverseImage_id : inverseImage hD (𝟙 (R.effective hD)) = 𝟙 _ := by
  apply upper_ext
  intro T e b
  rw [mem_inverseImage, holds_pairFamily, Category.id_comp, mem_trace_iff]
  change (Locally T fun _ d => ∃ a : _ ⟶ R.B.carrier, R.Mem a (d ≫ b ≫ R.basic.arrow ≫ 𝟙 _) ∧ _) ↔ _
  simp only [Category.comp_id, ← Category.assoc, mem_basic]

theorem comp_f_map {T : AbstractBasis ρ} (f : R.effective hD ⟶ S.effective hD)
    (g : S.effective hD ⟶ T.effective hD) : (f ≫ g).f.map = f.f.map ≫ g.f.map := rfl

/-- Corollary 21.3, functoriality: `(f ; g)* = g* ; f*`, composition of inverse images. -/
theorem inverseImage_comp {T : AbstractBasis ρ} (f : R.effective hD ⟶ S.effective hD)
    (g : S.effective hD ⟶ T.effective hD) :
    inverseImage hD (f ≫ g) = inverseImage hD g ≫ inverseImage hD f := by
  apply (cancel_mono (R.traceLocus σ).arrow).mp
  have hU : (T.traceLocus σ).arrow ≫ T.extensionMap.arrow ≫ Upper.comap g.f.map ≫
      S.traceMap.arrow ≫ S.extensionMap.arrow =
        (T.traceLocus σ).arrow ≫ T.extensionMap.arrow ≫ Upper.comap g.f.map := by
    have h₁ := scottMap_isEffectiveMap g _ (extensionMap_obs (𝟙 _))
    simp only [Category.id_comp, scottMap_f] at h₁
    have h₂ := S.traceMap_extensionMap ((Upper.factors_scottLocus _).mpr
      ((S.factors_obs_iff _).mp h₁).1)
    simpa only [Category.assoc] using h₂
  rw [Category.assoc, inverseImage_arrow, inverseImage_arrow, inverseImage_arrow_assoc,
    comp_f_map, Upper.comap_comp]
  simp only [← Category.assoc] at hU ⊢
  rw [hU]

/-- Corollary 21.3: the duality sends identities to identities. -/
theorem semidecidableDuality_id :
    (semidecidableDuality hD hR hO hR hO (𝟙 (R.effective hD))).val = 𝟙 _ :=
  inverseImage_id hD

/-- Corollary 21.3: the duality is contravariantly functorial. Composition of effective maps
is composition of inverse images. Under `semidecidableDuality_matrix` it is also the overt
relational convolution of matrices (`effectiveEquiv_comp`). -/
theorem semidecidableDuality_comp {T : AbstractBasis ρ} (hT : T.IsEffective σ)
    (hOT : IsObservationStructure σ T.B (T.traceLocus σ))
    (f : R.effective hD ⟶ S.effective hD) (g : S.effective hD ⟶ T.effective hD) :
    (semidecidableDuality hD hR hO hT hOT (f ≫ g)).val =
      (semidecidableDuality hD hS hOS hT hOT g).val ≫
        (semidecidableDuality hD hR hO hS hOS f).val :=
  inverseImage_comp hD f g

variable {hO hOS} in
theorem matrix_congr {h k : (S.traceLocus σ : C) ⟶ (R.traceLocus σ : C)} (hh : IsHom hOS hO h)
    (hk : IsHom hOS hO k) (e : h = k) : matrix hD hR hO hS hh = matrix hD hR hO hS hk := by
  subst e
  rfl

variable {hO hOS} in
/-- Corollary 21.3: composition of trace homomorphisms is the overt relational convolution
of their matrices, `m_{h₂ ; h₁} = m_{h₁} ⋆ m_{h₂}`. -/
theorem matrix_comp {T : AbstractBasis ρ} (hT : T.IsEffective σ)
    {hOT : IsObservationStructure σ T.B (T.traceLocus σ)}
    {h₁ : (S.traceLocus σ : C) ⟶ (R.traceLocus σ : C)}
    {h₂ : (T.traceLocus σ : C) ⟶ (S.traceLocus σ : C)}
    (hh₁ : IsHom hOS hO h₁) (hh₂ : IsHom hOT hOS h₂) :
    matrix hD hR hO hT (IsHom.comp hO hh₂ hh₁) =
      matrix hD hR hO hS hh₁ ≫ Ideal.extend (matrix hD hS hOS hT hh₂) := by
  obtain ⟨f, rfl⟩ : ∃ f, inverseImage hD f = h₁ := ⟨_, inverseImage_matrix hD hR hO hS hh₁⟩
  obtain ⟨g, rfl⟩ : ∃ g, inverseImage hD g = h₂ := ⟨_, inverseImage_matrix hD hS hOS hT hh₂⟩
  rw [matrix_congr hD hR hT (IsHom.comp hO hh₂ hh₁) (isHom_inverseImage hD hO hOT (f ≫ g))
      (inverseImage_comp hD f g).symm, matrix_inverseImage, matrix_inverseImage,
    matrix_inverseImage]
  exact effectiveEquiv_comp hD hR hS hT f g

end AbstractBasis

end EffectiveDomainTheory
