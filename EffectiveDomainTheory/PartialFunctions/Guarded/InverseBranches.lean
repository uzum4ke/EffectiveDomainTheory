import EffectiveDomainTheory.PartialFunctions.Guarded.InverseExtents

/-!
# Branching inverse diagrams (§34.7)

The step functor `Ψ_f` and the guarded entering process of Theorem 34.24 have the same form. Given
disjoint subobjects `P, Q ↪ X`, a map `ν : Q → X'` and an inverse diagram `E` over `X'`, the diagram

`ΔP +_{ΔX} Σ_{ΔQ} (Δν)* E`

over `X` (`InverseDiagram.branchSum`) has at stage `n` the pairs `(n, p)` with `p ∈ P`
(`branchLeft`) and the pairs of some `q ∈ Q` with an element of `E` at stage `n` over `ν(q)`
(`branchRight`), and no others (`branchSum_cases`).

If `E` has extent `R ⊆ N × X'`, then this diagram has the extent
`{(n, x) | x ∈ P ∨ (x ∈ Q ∧ R(n, ν x))}` (`branchExtent`, `HasExtent.branchSum`).
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open IndexedLogic InternalLogic

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω : C} (ρ : SubobjectRepresentableBy Ω)
variable {S T X X' Γ : C} {𝒩 : NumeralObject C} [HasFiniteCoproducts C]

namespace InverseDiagram

/-- **The branching diagram** `ΔP +_{ΔX} Σ_{ΔQ} (Δν)* E`. -/
def branchSum (P Q : Subobject X) (ν : (Q : C) ⟶ X') (E : InverseDiagram 𝒩 X') :
    InverseDiagram 𝒩 X :=
  InverseDiagram.sum ρ (constant 𝒩 P.arrow) (dependentSum Q.arrow (baseChange ν E))

variable {P Q : Subobject X} {ν : (Q : C) ⟶ X'} {E : InverseDiagram 𝒩 X'}

/-! ## Elements -/

section Elements

variable (E) in
/-- The element `(n, p)` of the constant summand. -/
def branchLeft (n : T ⟶ 𝒩.N) (p : T ⟶ (P : C)) : T ⟶ (branchSum ρ P Q ν E).total :=
  (lift n p : T ⟶ 𝒩.N ⊗ (P : C)) ≫
    (sumInl ρ (constant 𝒩 P.arrow) (dependentSum Q.arrow (baseChange ν E))).arrow

/-- The element `(q, v)` of the second summand, for `q ∈ Q` and an element `v` of `E` over
`ν(q)`. -/
def branchRight (q : T ⟶ (Q : C)) (v : T ⟶ E.total) (h : v ≫ E.base = q ≫ ν) :
    T ⟶ (branchSum ρ P Q ν E).total :=
  (baseLift ν v q h : T ⟶ (baseChange ν E).total) ≫
    (sumInr ρ (constant 𝒩 P.arrow) (dependentSum Q.arrow (baseChange ν E))).arrow

theorem branchLeft_stage (n : T ⟶ 𝒩.N) (p : T ⟶ (P : C)) :
    branchLeft ρ E n p ≫ (branchSum ρ P Q ν E).stage = n :=
  (stage_comp (sumInl ρ (constant 𝒩 P.arrow) (dependentSum Q.arrow (baseChange ν E))) _).trans
    (lift_fst _ _)

theorem branchLeft_base (n : T ⟶ 𝒩.N) (p : T ⟶ (P : C)) :
    branchLeft ρ E n p ≫ (branchSum ρ P Q ν E).base = p ≫ P.arrow :=
  (base_comp (sumInl ρ (constant 𝒩 P.arrow) (dependentSum Q.arrow (baseChange ν E))) _).trans
    (lift_snd_assoc _ _ _)

theorem branchRight_stage (q : T ⟶ (Q : C)) (v : T ⟶ E.total) (h) :
    branchRight ρ q v h ≫ (branchSum ρ P Q ν E).stage = v ≫ E.stage :=
  (stage_comp (sumInr ρ (constant 𝒩 P.arrow) (dependentSum Q.arrow (baseChange ν E))) _).trans
    (baseLift_stage _ _ _ h)

theorem branchRight_base (q : T ⟶ (Q : C)) (v : T ⟶ E.total) (h) :
    branchRight ρ q v h ≫ (branchSum ρ P Q ν E).base = q ≫ Q.arrow :=
  (base_comp (sumInr ρ (constant 𝒩 P.arrow) (dependentSum Q.arrow (baseChange ν E))) _).trans
    (baseLift_base_assoc _ _ _ h _)

theorem comp_branchLeft (e : S ⟶ T) (n : T ⟶ 𝒩.N) (p : T ⟶ (P : C)) :
    e ≫ (branchLeft ρ E n p : T ⟶ (branchSum ρ P Q ν E).total) =
      branchLeft ρ E (e ≫ n) (e ≫ p) := by
  rw [branchLeft, branchLeft, ← Category.assoc, comp_lift]

theorem comp_branchRight (e : S ⟶ T) (q : T ⟶ (Q : C)) (v : T ⟶ E.total) (h) :
    e ≫ (branchRight ρ q v h : T ⟶ (branchSum ρ P Q ν E).total) =
      branchRight ρ (e ≫ q) (e ≫ v) (by rw [Category.assoc, h, Category.assoc]) := by
  rw [branchRight, branchRight, ← Category.assoc]
  refine congrArg (fun t => t ≫ _) (baseChange_hom_ext ν ?_ ?_)
  · rw [Category.assoc, baseLift_proj, baseLift_proj]
  · rw [Category.assoc, baseLift_base, baseLift_base]

theorem branchRight_congr {q q' : T ⟶ (Q : C)} {v v' : T ⟶ E.total} {h : v ≫ E.base = q ≫ ν}
    {h' : v' ≫ E.base = q' ≫ ν} (hq : q = q') (hv : v = v') :
    (branchRight ρ q v h : T ⟶ (branchSum ρ P Q ν E).total) = branchRight ρ q' v' h' := by
  subst hq hv
  rfl

/-- An element of the second summand determines its two components. -/
theorem branchRight_inj {q q' : T ⟶ (Q : C)} {v v' : T ⟶ E.total} {h : v ≫ E.base = q ≫ ν}
    {h' : v' ≫ E.base = q' ≫ ν}
    (e : (branchRight ρ q v h : T ⟶ (branchSum ρ P Q ν E).total) = branchRight ρ q' v' h') :
    q = q' ∧ v = v' := by
  have := (sum_isDisjointUnion ρ (constant 𝒩 P.arrow)
    (dependentSum Q.arrow (baseChange ν E))).mono_right
  have k : baseLift ν v q h = baseLift ν v' q' h' :=
    (cancel_mono (sumInr ρ (constant 𝒩 P.arrow)
      (dependentSum Q.arrow (baseChange ν E))).arrow).mp e
  constructor
  · rw [← baseLift_base ν v q h, k, baseLift_base]
  · rw [← baseLift_proj ν v q h, k, baseLift_proj]

/-- **Case analysis** on an element of a branching diagram. -/
theorem branchSum_cases (w : T ⟶ (branchSum ρ P Q ν E).total) {R : Subobject Γ} {r : T ⟶ Γ}
    (h₁ : ∀ ⦃S : C⦄ (e : S ⟶ T) (n : S ⟶ 𝒩.N) (p : S ⟶ (P : C)),
      e ≫ w = branchLeft ρ E n p → R.Factors (e ≫ r))
    (h₂ : ∀ ⦃S : C⦄ (e : S ⟶ T) (q : S ⟶ (Q : C)) (v : S ⟶ E.total)
      (h : v ≫ E.base = q ≫ ν), e ≫ w = branchRight ρ q v h → R.Factors (e ≫ r)) :
    R.Factors r := by
  refine (sum_isDisjointUnion ρ (constant 𝒩 P.arrow)
    (dependentSum Q.arrow (baseChange ν E))).cases w (fun S e a ha => ?_) (fun S e b hb => ?_)
  · obtain ⟨n, p, rfl⟩ : ∃ (n : S ⟶ 𝒩.N) (p : S ⟶ (P : C)), a = lift n p :=
      ⟨(a : S ⟶ 𝒩.N ⊗ _) ≫ fst _ _, (a : S ⟶ 𝒩.N ⊗ _) ≫ snd _ _, by
        rw [← comp_lift, lift_fst_snd]
        exact (Category.comp_id _).symm⟩
    exact h₁ e n p ha
  · obtain ⟨q, v, h, rfl⟩ : ∃ (q : S ⟶ (Q : C)) (v : S ⟶ E.total) (h : v ≫ E.base = q ≫ ν),
        b = baseLift ν v q h := by
      let b' : S ⟶ (baseChange ν E).total := b
      refine ⟨b' ≫ (baseChange ν E).base, b' ≫ baseProj ν E, ?_, ?_⟩
      · rw [Category.assoc, Category.assoc, baseProj_base]
      · refine baseChange_hom_ext ν ?_ ?_
        · rw [baseLift_proj]
        · rw [baseLift_base]
    exact h₂ e q v h hb

/-- Two elements at the same stage over the same base point agree, if their values in `E` agree
wherever both lie in the second summand. -/
theorem branchSum_ext_of
    (hPQ : ∀ ⦃S : C⦄ (p : S ⟶ (P : C)) (q : S ⟶ (Q : C)), p ≫ P.arrow = q ≫ Q.arrow →
      Truth.Degenerate ρ S) {w w' : T ⟶ (branchSum ρ P Q ν E).total}
    (h₁ : w ≫ (branchSum ρ P Q ν E).stage = w' ≫ (branchSum ρ P Q ν E).stage)
    (h₂ : w ≫ (branchSum ρ P Q ν E).base = w' ≫ (branchSum ρ P Q ν E).base)
    (hE : ∀ ⦃S : C⦄ (e : S ⟶ T) (q : S ⟶ (Q : C)) (v v' : S ⟶ E.total)
      (hv : v ≫ E.base = q ≫ ν) (hv' : v' ≫ E.base = q ≫ ν),
        e ≫ w = branchRight ρ q v hv → e ≫ w' = branchRight ρ q v' hv' → v = v') : w = w' := by
  have key : (equalizerSubobject w w').Factors (𝟙 T) := by
    refine branchSum_cases ρ w (fun S e n₁ p hp => ?_) (fun S e p v hv hp => ?_)
    · refine branchSum_cases ρ (e ≫ w') (fun S' d n₂ p' hp' => ?_) (fun S' d p' v' hv' hp' => ?_)
      · have hw : d ≫ e ≫ w = branchLeft ρ E (d ≫ n₁) (d ≫ p) := by rw [hp, comp_branchLeft]
        have s₁ : d ≫ n₁ = n₂ := by
          rw [← branchLeft_stage ρ (Q := Q) (ν := ν) (E := E) (d ≫ n₁) (d ≫ p), ← hw,
            ← branchLeft_stage ρ (Q := Q) (ν := ν) (E := E) n₂ p', ← hp']
          simp only [Category.assoc, h₁]
        have s₂ : d ≫ p = p' := by
          rw [← cancel_mono P.arrow,
            ← branchLeft_base ρ (Q := Q) (ν := ν) (E := E) (d ≫ n₁) (d ≫ p), ← hw,
            ← branchLeft_base ρ (Q := Q) (ν := ν) (E := E) n₂ p', ← hp']
          simp only [Category.assoc, h₂]
        rw [equalizerSubobject_factors_iff]
        simp only [Category.assoc, Category.comp_id]
        rw [hw, hp', s₁, s₂]
      · refine (hPQ (d ≫ p) p' ?_).factors _ _
        have hw : d ≫ e ≫ w = branchLeft ρ E (d ≫ n₁) (d ≫ p) := by rw [hp, comp_branchLeft]
        rw [← branchLeft_base ρ (Q := Q) (ν := ν) (E := E) (d ≫ n₁) (d ≫ p), ← hw,
          ← branchRight_base ρ (P := P) p' v' hv', ← hp']
        simp only [Category.assoc, h₂]
    · refine branchSum_cases ρ (e ≫ w') (fun S' d n₂ p' hp' => ?_) (fun S' d p' v' hv' hp' => ?_)
      · refine (hPQ p' (d ≫ p) ?_).factors _ _
        rw [← branchLeft_base ρ (Q := Q) (ν := ν) (E := E) n₂ p', ← hp', Category.assoc d p,
          ← branchRight_base ρ (P := P) p v hv, ← hp]
        simp only [Category.assoc, h₂]
      · have s₂ : d ≫ p = p' := by
          rw [← cancel_mono Q.arrow, ← branchRight_base ρ (P := P) p' v' hv', ← hp',
            Category.assoc d p, ← branchRight_base ρ (P := P) p v hv, ← hp]
          simp only [Category.assoc, h₂]
        subst s₂
        have hw : d ≫ e ≫ w = branchRight ρ (d ≫ p) (d ≫ v)
            (by rw [Category.assoc, hv, Category.assoc]) := by rw [hp, comp_branchRight]
        have s₁ : d ≫ v = v' := hE (d ≫ e) (d ≫ p) _ _ _ hv' (by rw [Category.assoc, hw])
          (by rw [Category.assoc, hp'])
        rw [equalizerSubobject_factors_iff]
        simp only [Category.assoc, Category.comp_id]
        rw [hw, hp']
        exact branchRight_congr ρ rfl s₁
  rwa [equalizerSubobject_factors_iff, Category.id_comp, Category.id_comp] at key

/-- Elements at stage `n` over the same base point agree when those of `E` do. -/
theorem branchSum_ext
    (hPQ : ∀ ⦃S : C⦄ (p : S ⟶ (P : C)) (q : S ⟶ (Q : C)), p ≫ P.arrow = q ≫ Q.arrow →
      Truth.Degenerate ρ S) {n : T ⟶ 𝒩.N}
    (hE : ∀ ⦃S : C⦄ (e : S ⟶ T) (a b : S ⟶ E.total), a ≫ E.stage = e ≫ n → b ≫ E.stage = e ≫ n →
      a ≫ E.base = b ≫ E.base → a = b) {w w' : T ⟶ (branchSum ρ P Q ν E).total}
    (h₁ : w ≫ (branchSum ρ P Q ν E).stage = n) (h₂ : w' ≫ (branchSum ρ P Q ν E).stage = n)
    (h₃ : w ≫ (branchSum ρ P Q ν E).base = w' ≫ (branchSum ρ P Q ν E).base) : w = w' :=
  branchSum_ext_of ρ hPQ (h₁.trans h₂.symm) h₃ fun S e p v v' hv hv' hw hw' => by
    refine hE e v v' ?_ ?_ (hv.trans hv'.symm)
    · rw [← branchRight_stage ρ (P := P) p v hv, ← hw, Category.assoc, h₁]
    · rw [← branchRight_stage ρ (P := P) p v' hv', ← hw', Category.assoc, h₂]

end Elements

/-! ## The extent -/

section Extent

omit [HasFiniteCoproducts C] in
omit [MonoidalClosed C] in
theorem mono_enterArrow (ν : (Q : C) ⟶ X') (R : Subobject (𝒩.N ⊗ X')) :
    Mono ((pull (𝒩.N ◁ ν) R).arrow ≫ (𝒩.N ◁ Q.arrow)) := ⟨fun {T} a b h => by
  refine (cancel_mono (pull (𝒩.N ◁ ν) R).arrow).mp (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
  · have k := congrArg (· ≫ fst _ _) h
    simpa only [Category.assoc, whiskerLeft_fst] using k
  · have k := congrArg (· ≫ snd _ _) h
    rw [← cancel_mono Q.arrow]
    simpa only [Category.assoc, whiskerLeft_snd] using k⟩

/-- `{(n, x) | x ∈ Q ∧ R(n, ν x)}`. -/
def enterExtent (ν : (Q : C) ⟶ X') (R : Subobject (𝒩.N ⊗ X')) : Subobject (𝒩.N ⊗ X) :=
  haveI := mono_enterArrow ν R
  Subobject.mk ((pull (𝒩.N ◁ ν) R).arrow ≫ (𝒩.N ◁ Q.arrow))

omit [HasFiniteCoproducts C] in
omit [MonoidalClosed C] in
theorem factors_enterExtent (R : Subobject (𝒩.N ⊗ X')) (n : T ⟶ 𝒩.N) (x : T ⟶ X) :
    (enterExtent ν R).Factors (lift n x) ↔
      ∃ q : T ⟶ (Q : C), q ≫ Q.arrow = x ∧ R.Factors (lift n (q ≫ ν)) := by
  have := mono_enterArrow ν R
  refine (Subobject.mk_factors_iff _ _).trans ⟨fun ⟨w, hw⟩ => ?_, fun ⟨q, hq, hr⟩ => ?_⟩
  · have hw : w ≫ (pull (𝒩.N ◁ ν) R).arrow ≫ (𝒩.N ◁ Q.arrow) = lift n x := hw
    have h₁ := congrArg (· ≫ fst _ _) hw
    have h₂ := congrArg (· ≫ snd _ _) hw
    simp only [Category.assoc, whiskerLeft_fst, whiskerLeft_snd, lift_fst, lift_snd] at h₁ h₂
    refine ⟨w ≫ (pull (𝒩.N ◁ ν) R).arrow ≫ snd _ _, by simpa only [Category.assoc] using h₂, ?_⟩
    have k := factors_extent_arrow w
    rwa [h₁, holds_pull, lift_whiskerLeft] at k
  · have hp : (pull (𝒩.N ◁ ν) R).Factors (lift n q) := by rwa [holds_pull, lift_whiskerLeft]
    refine ⟨(pull (𝒩.N ◁ ν) R).factorThru _ hp, ?_⟩
    change (pull (𝒩.N ◁ ν) R).factorThru _ hp ≫ (pull (𝒩.N ◁ ν) R).arrow ≫ (𝒩.N ◁ Q.arrow) = _
    rw [Subobject.factorThru_arrow_assoc, lift_whiskerLeft, hq]

variable (P) in
/-- **The extent of a branching diagram**: `{(n, x) | x ∈ P ∨ (x ∈ Q ∧ R(n, ν x))}`. -/
def branchExtent (ν : (Q : C) ⟶ X') (R : Subobject (𝒩.N ⊗ X')) : Subobject (𝒩.N ⊗ X) :=
  Truth.disj ρ (pull (snd 𝒩.N X) P) (enterExtent ν R)

variable {R : Subobject (𝒩.N ⊗ X')}

omit [HasFiniteCoproducts C] in
theorem branchExtent_left (n : T ⟶ 𝒩.N) (p : T ⟶ (P : C)) :
    (branchExtent ρ P ν R).Factors (lift n (p ≫ P.arrow)) := by
  refine Truth.disj_inl _ ?_
  rw [holds_pull, lift_snd]
  exact Subobject.factors_comp_arrow p

omit [HasFiniteCoproducts C] in
theorem branchExtent_right {n : T ⟶ 𝒩.N} (q : T ⟶ (Q : C)) (h : R.Factors (lift n (q ≫ ν))) :
    (branchExtent ρ P ν R).Factors (lift n (q ≫ Q.arrow)) :=
  Truth.disj_inr _ ((factors_enterExtent R n _).mpr ⟨q, rfl, h⟩)

omit [HasFiniteCoproducts C] in
theorem branchExtent_cases {n : T ⟶ 𝒩.N} {x : T ⟶ X}
    (h : (branchExtent ρ P ν R).Factors (lift n x)) {G : Subobject Γ} {r : T ⟶ Γ}
    (h₁ : ∀ ⦃S : C⦄ (e : S ⟶ T) (p : S ⟶ (P : C)), p ≫ P.arrow = e ≫ x → G.Factors (e ≫ r))
    (h₂ : ∀ ⦃S : C⦄ (e : S ⟶ T) (q : S ⟶ (Q : C)), q ≫ Q.arrow = e ≫ x →
      R.Factors (lift (e ≫ n) (q ≫ ν)) → G.Factors (e ≫ r)) : G.Factors r := by
  refine FiniteSums.disj_cases h (fun S e he => ?_) (fun S e he => ?_)
  · rw [holds_pull, Category.assoc, lift_snd] at he
    exact h₁ e (P.factorThru _ he) (P.factorThru_arrow _ he)
  · rw [comp_lift] at he
    obtain ⟨q, hq, hr⟩ := (factors_enterExtent R _ _).mp he
    exact h₂ e q hq hr

/-- **The extent of `ΔP +_{ΔX} Σ_{ΔQ} (Δν)* E`**, for an extent `R` of `E`. -/
theorem HasExtent.branchSum
    (hPQ : ∀ ⦃S : C⦄ (p : S ⟶ (P : C)) (q : S ⟶ (Q : C)), p ≫ P.arrow = q ≫ Q.arrow →
      Truth.Degenerate ρ S) (hE : HasExtent E R) :
    HasExtent (InverseDiagram.branchSum ρ P Q ν E) (branchExtent ρ P ν R) := by
  have hext : ∀ ⦃T : C⦄ {a b : T ⟶ (InverseDiagram.branchSum ρ P Q ν E).total},
      a ≫ (InverseDiagram.branchSum ρ P Q ν E).stage =
          b ≫ (InverseDiagram.branchSum ρ P Q ν E).stage →
        a ≫ (InverseDiagram.branchSum ρ P Q ν E).base =
            b ≫ (InverseDiagram.branchSum ρ P Q ν E).base → a = b :=
    fun T a b h₁ h₂ => branchSum_ext ρ hPQ
      (fun S e a b l₁ l₂ => hE.ext (l₁.trans l₂.symm)) h₁ rfl h₂
  obtain ⟨G, hG⟩ := exists_extent hext
  have e : branchExtent ρ P ν R = G := subobject_ext fun T n x => by
    constructor
    · intro h
      refine branchExtent_cases ρ h (fun S e p hp => ?_) (fun S e q hq hr => ?_)
      · rw [comp_lift, ← hp]
        exact (hG.factors_iff _ _).mpr ⟨branchLeft ρ E (e ≫ n) p, branchLeft_stage ρ _ _,
          branchLeft_base ρ _ _⟩
      · obtain ⟨v, hv₁, hv₂⟩ := (hE.factors_iff _ _).mp hr
        rw [comp_lift, ← hq]
        exact (hG.factors_iff _ _).mpr ⟨branchRight ρ q v hv₂,
          (branchRight_stage ρ _ _ _).trans hv₁, branchRight_base ρ _ _ _⟩
    · intro h
      obtain ⟨w, hw₁, hw₂⟩ := (hG.factors_iff _ _).mp h
      refine branchSum_cases ρ w (fun S e n₁ p hp => ?_) (fun S e q v hv hq => ?_)
      · have hx : e ≫ x = p ≫ P.arrow := by
          rw [← branchLeft_base ρ (Q := Q) (ν := ν) (E := E) n₁ p, ← hp, Category.assoc, hw₂]
        rw [comp_lift, hx]
        exact branchExtent_left ρ _ p
      · have hx : e ≫ x = q ≫ Q.arrow := by
          rw [← branchRight_base ρ (P := P) q v hv, ← hq, Category.assoc, hw₂]
        have hn : e ≫ n = v ≫ E.stage := by
          rw [← branchRight_stage ρ (P := P) q v hv, ← hq, Category.assoc, hw₁]
        rw [comp_lift, hx, hn]
        refine branchExtent_right ρ q ?_
        rw [← hv]
        exact hE.factors v
  rw [e]
  exact hG

end Extent

end InverseDiagram

end EffectiveDomainTheory
