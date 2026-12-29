import EffectiveDomainTheory.PartialFunctions.Recursion.FiniteReturns

/-!
# Internal finite lists (§34.5)

The witness comparisons of Lemma 34.15 are finite-list operations. This file constructs the object
`A*` of finite lists of a topos with a natural numbers object, with its recursion principle.

* A sequence is an element `s` of `(A + 1)ᴺ`. It has a first entry and a tail, and
  `a :: s` puts `a` in front (`ListObject.headSeq`, `ListObject.tailSeq`, `ListObject.consSeq`).
  A **finite list** is a pair `(n, s)` such that after the removal of `n` entries in `A` the
  sequence `s` is empty (`ListObject.obj`). This is an exact return in the sense of
  Definition 34.9, so it is defined by recursion on `n`.
* `A*` has the empty list and `a :: l` (`ListObject.nil`, `ListObject.cons`), induction
  (`ListObject.induction`) and **recursion with parameters** (`ListObject.recP`, with the equations
  `recP_nil` and `recP_cons`; unique by `ListObject.induction_eq`).
* The finite-list operations of the lemma are in `ListOperations`.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality IndexedLogic InternalLogic

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω : C} {ρ : SubobjectRepresentableBy Ω}
variable {S T W X Y Z Γ Δ : C}

/-! ## Preliminaries -/

omit [MonoidalClosed C] in
/-- **Unique choice**: an element which is unique and exists locally exists. -/
theorem exists_of_locally_unique (P : Subobject (Z ⊗ Γ)) (x : T ⟶ Γ)
    (hu : ∀ ⦃S : C⦄ (e : S ⟶ T) (z z' : S ⟶ Z), P.Factors (lift z (e ≫ x)) →
      P.Factors (lift z' (e ≫ x)) → z = z')
    (h : Locally T (fun S e => ∃ z : S ⟶ Z, P.Factors (lift z (e ≫ x)))) :
    ∃ z : T ⟶ Z, P.Factors (lift z x) := by
  obtain ⟨S, q, hq, z, hz⟩ := h
  have := hq
  have h₁ := holds_precomp hz (pullback.fst q q)
  have h₂ := holds_precomp hz (pullback.snd q q)
  rw [comp_lift, ← Category.assoc] at h₁ h₂
  rw [← pullback.condition] at h₂
  obtain ⟨z', hz', -⟩ := (descends_iff q z).mpr (hu (pullback.fst q q ≫ q) _ _ h₁ h₂)
  have hz' : q ≫ z' = z := hz'
  refine ⟨z', holds_of_cover q ?_⟩
  rw [comp_lift, hz']
  exact hz

namespace FunctionValue

omit [Regular C]

/-- The value `φ(x)` of an element of the function object. -/
def app (φ : T ⟶ (ihom X).obj Y) (x : T ⟶ X) : T ⟶ Y := lift x φ ≫ (ihom.ev X).app Y

/-- The function `x ↦ h(x, γ)`. -/
def lam (h : X ⊗ Γ ⟶ Y) : Γ ⟶ (ihom X).obj Y := MonoidalClosed.curry h

theorem app_lam (h : X ⊗ Γ ⟶ Y) (γ : T ⟶ Γ) (x : T ⟶ X) :
    app (γ ≫ lam h) x = lift x γ ≫ h := by
  rw [app, ← lift_whiskerLeft, Category.assoc, ← MonoidalClosed.uncurry_eq, lam,
    MonoidalClosed.uncurry_curry]

theorem comp_app (e : S ⟶ T) (φ : T ⟶ (ihom X).obj Y) (x : T ⟶ X) :
    e ≫ app φ x = app (e ≫ φ) (e ≫ x) := by
  rw [app, ← Category.assoc, comp_lift, app]

theorem app_ext {φ ψ : T ⟶ (ihom X).obj Y}
    (h : ∀ ⦃S : C⦄ (e : S ⟶ T) (x : S ⟶ X), app (e ≫ φ) x = app (e ≫ ψ) x) : φ = ψ := by
  apply MonoidalClosed.uncurry_injective
  refine hom_ext_lift fun S x e => ?_
  rw [MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_eq, ← Category.assoc, lift_whiskerLeft,
    ← Category.assoc, lift_whiskerLeft]
  exact h e x

end FunctionValue

open FunctionValue

namespace NumeralObject

variable (𝒩 : NumeralObject C)

omit [Regular C]

/-- The state `((n, γ), x)` of a definition by cases on numerals. -/
def casesState (z : Γ ⟶ X) (g : 𝒩.N ⊗ Γ ⟶ X) : 𝒩.N ⊗ Γ ⟶ (𝒩.N ⊗ Γ) ⊗ X :=
  𝒩.iter (lift (lift (𝒩.zeroAt Γ) (𝟙 Γ)) z)
    (lift (lift (fst _ _ ≫ fst _ _ ≫ 𝒩.succ) (fst _ _ ≫ snd _ _)) (fst _ _ ≫ g))

/-- Definition by cases on numerals: `0 ↦ z(γ)`, `n + 1 ↦ g(n, γ)`. -/
def natCases (z : Γ ⟶ X) (g : 𝒩.N ⊗ Γ ⟶ X) : 𝒩.N ⊗ Γ ⟶ X := 𝒩.casesState z g ≫ snd _ _

theorem natCases_zero (z : Γ ⟶ X) (g : 𝒩.N ⊗ Γ ⟶ X) (γ : T ⟶ Γ) :
    lift (𝒩.zeroAt T) γ ≫ 𝒩.natCases z g = γ ≫ z := by
  rw [natCases, casesState, ← Category.assoc, iter_zero, Category.assoc, lift_snd]

end NumeralObject

namespace NumeralObject

variable (𝒩 : NumeralObject C)

theorem casesState_fst (z : Γ ⟶ X) (g : 𝒩.N ⊗ Γ ⟶ X) (n : T ⟶ 𝒩.N) (γ : T ⟶ Γ) :
    lift n γ ≫ 𝒩.casesState z g ≫ fst _ _ = lift n γ := by
  have h := 𝒩.induction_eq (f := 𝒩.casesState z g ≫ fst _ _) (g := 𝟙 (𝒩.N ⊗ Γ))
    (fun T γ => by
      rw [casesState, ← Category.assoc, iter_zero, Category.assoc, lift_fst, comp_lift,
        comp_zeroAt, Category.comp_id, Category.comp_id])
    (fun T n γ ih => by
      rw [Category.comp_id] at ih ⊢
      rw [casesState] at ih ⊢
      have e₁ := congrArg (fun t => t ≫ fst 𝒩.N Γ ≫ 𝒩.succ) ih
      have e₂ := congrArg (fun t => t ≫ snd 𝒩.N Γ) ih
      simp only [Category.assoc, lift_fst_assoc, lift_snd] at e₁ e₂
      rw [← Category.assoc, iter_succ, Category.assoc, Category.assoc, lift_fst, comp_lift,
        comp_lift, e₁, e₂]) n γ
  rwa [Category.comp_id] at h

theorem natCases_succ (z : Γ ⟶ X) (g : 𝒩.N ⊗ Γ ⟶ X) (n : T ⟶ 𝒩.N) (γ : T ⟶ Γ) :
    lift (n ≫ 𝒩.succ) γ ≫ 𝒩.natCases z g = lift n γ ≫ g := by
  have h := 𝒩.casesState_fst z g n γ
  rw [casesState] at h
  rw [natCases, casesState, ← Category.assoc, iter_succ, Category.assoc, Category.assoc, lift_snd]
  conv_rhs => rw [← h]
  simp only [Category.assoc]

/-- Arrows out of `N × Γ` are determined on `0` and on successors. -/
theorem natCases_ext {f g : 𝒩.N ⊗ Γ ⟶ X}
    (h0 : ∀ ⦃T : C⦄ (γ : T ⟶ Γ), lift (𝒩.zeroAt T) γ ≫ f = lift (𝒩.zeroAt T) γ ≫ g)
    (hs : ∀ ⦃T : C⦄ (n : T ⟶ 𝒩.N) (γ : T ⟶ Γ),
      lift (n ≫ 𝒩.succ) γ ≫ f = lift (n ≫ 𝒩.succ) γ ≫ g) : f = g :=
  hom_ext_lift fun _ n γ => 𝒩.induction_eq h0 (fun _ n γ _ => hs n γ) n γ

end NumeralObject

namespace ListObject

variable [HasFiniteCoproducts C] (𝒩 : NumeralObject C) {A B U V : C}

/-! ## Sequences -/

section Sequences

omit [Regular C]

variable (A) in
/-- Sequences of elements of `A + 1`. -/
abbrev Seq : C := (ihom 𝒩.N).obj (A ⨿ 𝟙_ C)

variable (A) in
/-- The empty sequence. -/
def nilSeq : 𝟙_ C ⟶ Seq 𝒩 A := lam (toUnit (𝒩.N ⊗ 𝟙_ C) ≫ coprod.inr)

/-- `a :: s`. -/
def consSeq : A ⊗ Seq 𝒩 A ⟶ Seq 𝒩 A :=
  lam (𝒩.natCases (fst _ _ ≫ coprod.inl)
    (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ (ihom.ev 𝒩.N).app _))

/-- The sequence without its first entry. -/
def tailSeq : Seq 𝒩 A ⟶ Seq 𝒩 A :=
  lam (lift (fst _ _ ≫ 𝒩.succ) (snd _ _) ≫ (ihom.ev 𝒩.N).app _)

/-- The first entry. -/
def headSeq : Seq 𝒩 A ⟶ A ⨿ 𝟙_ C := app (𝟙 _) (𝒩.zeroAt _)

theorem comp_headSeq (s : T ⟶ Seq 𝒩 A) : s ≫ headSeq 𝒩 = app s (𝒩.zeroAt T) := by
  rw [headSeq, comp_app, Category.comp_id, NumeralObject.comp_zeroAt]

theorem app_nilSeq (k : T ⟶ 𝒩.N) :
    app (toUnit T ≫ nilSeq 𝒩 A) k = toUnit T ≫ coprod.inr := by
  rw [nilSeq, app_lam, ← Category.assoc, comp_toUnit]

theorem app_consSeq_zero (a : T ⟶ A) (s : T ⟶ Seq 𝒩 A) :
    app (lift a s ≫ consSeq 𝒩) (𝒩.zeroAt T) = a ≫ coprod.inl := by
  rw [consSeq, app_lam, NumeralObject.natCases_zero, lift_fst_assoc]

theorem app_tailSeq (s : T ⟶ Seq 𝒩 A) (k : T ⟶ 𝒩.N) :
    app (s ≫ tailSeq 𝒩) k = app s (k ≫ 𝒩.succ) := by
  rw [tailSeq, app_lam, ← Category.assoc, comp_lift, lift_fst_assoc, lift_snd, app]

end Sequences

variable {𝒩}

theorem app_consSeq_succ (a : T ⟶ A) (s : T ⟶ Seq 𝒩 A) (k : T ⟶ 𝒩.N) :
    app (lift a s ≫ consSeq 𝒩) (k ≫ 𝒩.succ) = app s k := by
  rw [consSeq, app_lam, NumeralObject.natCases_succ, ← Category.assoc, comp_lift, lift_fst,
    lift_snd_assoc, lift_snd, app]

omit [Regular C] in
theorem consSeq_head (a : T ⟶ A) (s : T ⟶ Seq 𝒩 A) :
    (lift a s ≫ consSeq 𝒩) ≫ headSeq 𝒩 = a ≫ coprod.inl := by
  rw [comp_headSeq, app_consSeq_zero]

theorem consSeq_tail (a : T ⟶ A) (s : T ⟶ Seq 𝒩 A) :
    (lift a s ≫ consSeq 𝒩) ≫ tailSeq 𝒩 = s := by
  refine app_ext fun S e k => ?_
  rw [← Category.assoc e, app_tailSeq, ← Category.assoc e, comp_lift, app_consSeq_succ]

/-- Sequences are determined by the first entry and the tail. -/
theorem seq_ext {s t : T ⟶ Seq 𝒩 A} (h₀ : app s (𝒩.zeroAt T) = app t (𝒩.zeroAt T))
    (hs : ∀ ⦃S : C⦄ (e : S ⟶ T) (k : S ⟶ 𝒩.N),
      app (e ≫ s) (k ≫ 𝒩.succ) = app (e ≫ t) (k ≫ 𝒩.succ)) : s = t := by
  have key : app (snd 𝒩.N T ≫ s) (fst 𝒩.N T) = app (snd 𝒩.N T ≫ t) (fst 𝒩.N T) := by
    refine 𝒩.natCases_ext (fun S e => ?_) (fun S k e => ?_)
    · rw [comp_app, comp_app, lift_fst, lift_snd_assoc, lift_snd_assoc,
        ← NumeralObject.comp_zeroAt 𝒩 e, ← comp_app, h₀, comp_app]
    · rw [comp_app, comp_app, lift_fst, lift_snd_assoc, lift_snd_assoc, hs]
  refine app_ext fun S e k => ?_
  have k := congrArg (fun f => lift k e ≫ f) key
  simpa only [comp_app, lift_fst, lift_snd_assoc] using k

theorem consSeq_eta {a : T ⟶ A} {s : T ⟶ Seq 𝒩 A} (h : s ≫ headSeq 𝒩 = a ≫ coprod.inl) :
    lift a (s ≫ tailSeq 𝒩) ≫ consSeq 𝒩 = s := by
  refine seq_ext ?_ (fun S e k => ?_)
  · rw [app_consSeq_zero, ← h, comp_headSeq]
  · rw [← Category.assoc, comp_lift, app_consSeq_succ, ← Category.assoc, app_tailSeq]

omit [Regular C] in
theorem nilSeq_head : (toUnit T ≫ nilSeq 𝒩 A) ≫ headSeq 𝒩 = toUnit T ≫ coprod.inr := by
  rw [comp_headSeq, app_nilSeq]

/-! ## Finite lists -/

section Scan

omit [Regular C]

variable (𝒩 A) in
/-- The removal of the first entry: the sequence is returned when it has no first entry, and is
continued with its tail otherwise. -/
def next : Seq 𝒩 A ⟶ Seq 𝒩 A ⨿ Seq 𝒩 A :=
  lift (𝟙 _) (headSeq 𝒩) ≫ FiniteReturns.casesOn (fst _ _ ≫ tailSeq 𝒩 ≫ coprod.inr)
    (fst _ _ ≫ coprod.inl)

theorem next_of_head {s : T ⟶ Seq 𝒩 A} {a : T ⟶ A} (h : s ≫ headSeq 𝒩 = a ≫ coprod.inl) :
    s ≫ next 𝒩 A = (s ≫ tailSeq 𝒩) ≫ coprod.inr := by
  rw [next, ← Category.assoc, comp_lift, Category.comp_id, h, FiniteReturns.lift_inl_casesOn,
    lift_fst_assoc, Category.assoc]

theorem next_of_end {s : T ⟶ Seq 𝒩 A} {t : T ⟶ 𝟙_ C} (h : s ≫ headSeq 𝒩 = t ≫ coprod.inr) :
    s ≫ next 𝒩 A = s ≫ coprod.inl := by
  rw [next, ← Category.assoc, comp_lift, Category.comp_id, h, FiniteReturns.lift_inr_casesOn,
    lift_fst_assoc]

end Scan

variable (ρ 𝒩 A) in
/-- The removal of the first entry, as a partial computation. -/
def scan : Seq 𝒩 A ⟶ (omegaLift ρ (Seq 𝒩 A ⨿ Seq 𝒩 A)).obj :=
  next 𝒩 A ≫ (omegaLift ρ _).defined

theorem returns_scan (s : T ⟶ Seq 𝒩 A) :
    FiniteReturns.Returns (fun X => omegaLift ρ X) (scan ρ 𝒩 A) s (toUnit T ≫ nilSeq 𝒩 A) ↔
      s = toUnit T ≫ nilSeq 𝒩 A := by
  have e : FiniteReturns.Returns (fun X => omegaLift ρ X) (scan ρ 𝒩 A) s
      (toUnit T ≫ nilSeq 𝒩 A) ↔ s ≫ next 𝒩 A = (toUnit T ≫ nilSeq 𝒩 A) ≫ coprod.inl := by
    rw [FiniteReturns.Returns, scan, ← Category.assoc, cancel_mono]
  rw [e]
  constructor
  · intro h
    refine (FiniteSums.coprod_isDisjointUnion ρ A (𝟙_ C)).hom_ext_cases (s ≫ headSeq 𝒩)
      (fun S d a ha => ?_) (fun S d t ht => ?_)
    · rw [← Category.assoc] at ha
      have k := next_of_head ha
      rw [Category.assoc, h, ← Category.assoc] at k
      exact FiniteSums.eq_of_degenerate
        ((FiniteSums.coprod_isDisjointUnion ρ _ _).disjoint _ _ k) _ _
    · rw [← Category.assoc] at ht
      have k := next_of_end ht
      rw [Category.assoc, h, ← Category.assoc] at k
      have := (FiniteSums.coprod_isDisjointUnion ρ (Seq 𝒩 A) (Seq 𝒩 A)).mono_left
      exact ((cancel_mono _).mp k).symm
  · rintro rfl
    exact next_of_end nilSeq_head

theorem continues_scan (s s' : T ⟶ Seq 𝒩 A) :
    FiniteReturns.Continues (fun X => omegaLift ρ X) (scan ρ 𝒩 A) s s' ↔
      ∃ a : T ⟶ A, s = lift a s' ≫ consSeq 𝒩 := by
  have e : FiniteReturns.Continues (fun X => omegaLift ρ X) (scan ρ 𝒩 A) s s' ↔
      s ≫ next 𝒩 A = s' ≫ coprod.inr := by
    rw [FiniteReturns.Continues, scan, ← Category.assoc, cancel_mono]
  have hu := FiniteSums.coprod_isDisjointUnion ρ (Seq 𝒩 A) (Seq 𝒩 A)
  have := hu.mono_right
  have := (FiniteSums.coprod_isDisjointUnion ρ A (𝟙_ C)).mono_left
  rw [e]
  constructor
  · intro h
    have hR : (Subobject.mk (coprod.inl : A ⟶ A ⨿ 𝟙_ C)).Factors (s ≫ headSeq 𝒩) := by
      refine (FiniteSums.coprod_isDisjointUnion ρ A (𝟙_ C)).cases (s ≫ headSeq 𝒩)
        (fun S d a ha => ?_) (fun S d t ht => ?_)
      · rw [ha]
        exact (Subobject.mk_factors_iff _ _).mpr ⟨a, rfl⟩
      · have ht' := ht
        rw [← Category.assoc] at ht
        have k := next_of_end ht
        rw [Category.assoc, h, ← Category.assoc] at k
        have hdeg := hu.disjoint _ _ k.symm
        obtain ⟨a⟩ := FiniteSums.exists_hom_of_degenerate hdeg A
        rw [FiniteSums.eq_of_degenerate hdeg (d ≫ s ≫ headSeq 𝒩) (a ≫ coprod.inl)]
        exact (Subobject.mk_factors_iff _ _).mpr ⟨a, rfl⟩
    obtain ⟨a, ha⟩ := (Subobject.mk_factors_iff _ _).mp hR
    have k := (next_of_head ha.symm).symm.trans h
    refine ⟨a, ?_⟩
    rw [← (cancel_mono _).mp k, consSeq_eta ha.symm]
  · rintro ⟨a, rfl⟩
    rw [next_of_head (consSeq_head a s'), consSeq_tail]

variable (ρ) in
/-- `s` is empty after the removal of `n` entries. -/
abbrev IsList (n : T ⟶ 𝒩.N) (s : T ⟶ Seq 𝒩 A) : Prop :=
  FiniteReturns.ReturnsIn (fun X => omegaLift ρ X) 𝒩 (scan ρ 𝒩 A) n s (toUnit T ≫ nilSeq 𝒩 A)

theorem isList_zero (s : T ⟶ Seq 𝒩 A) :
    IsList ρ (𝒩.zeroAt T) s ↔ s = toUnit T ≫ nilSeq 𝒩 A := by
  rw [IsList, FiniteReturns.returnsIn_zero, returns_scan]

theorem isList_succ (n : T ⟶ 𝒩.N) (s : T ⟶ Seq 𝒩 A) :
    IsList ρ (n ≫ 𝒩.succ) s ↔ ∃ (a : T ⟶ A) (s' : T ⟶ Seq 𝒩 A),
      s = lift a s' ≫ consSeq 𝒩 ∧ IsList ρ n s' := by
  rw [IsList, FiniteReturns.returnsIn_succ]
  constructor
  · rintro ⟨s', h, h'⟩
    obtain ⟨a, ha⟩ := (continues_scan s s').mp h
    exact ⟨a, s', ha, h'⟩
  · rintro ⟨a, s', ha, h'⟩
    exact ⟨s', (continues_scan s s').mpr ⟨a, ha⟩, h'⟩

variable (ρ 𝒩 A) in
/-- The finite lists `{(n, s) | s is a list of length n}`. -/
def locus : Subobject (𝒩.N ⊗ Seq 𝒩 A) :=
  pull (lift (fst _ _) (lift (snd _ _) (toUnit _ ≫ nilSeq 𝒩 A)))
    (FiniteReturns.returns (fun X => omegaLift ρ X) 𝒩 (scan ρ 𝒩 A))

theorem factors_locus (n : T ⟶ 𝒩.N) (s : T ⟶ Seq 𝒩 A) :
    (locus ρ 𝒩 A).Factors (lift n s) ↔ IsList ρ n s := by
  rw [locus, holds_pull, comp_lift, lift_fst, comp_lift, lift_snd, ← Category.assoc, comp_toUnit]

variable (ρ 𝒩 A) in
/-- **The object `A*` of finite lists.** -/
def obj : C := (locus ρ 𝒩 A : C)

/-- The length of a list. -/
def length : obj ρ 𝒩 A ⟶ 𝒩.N := (locus ρ 𝒩 A).arrow ≫ fst _ _

/-- The entries of a list. -/
def seq : obj ρ 𝒩 A ⟶ Seq 𝒩 A := (locus ρ 𝒩 A).arrow ≫ snd _ _

theorem isList_comp (l : T ⟶ obj ρ 𝒩 A) : IsList ρ (l ≫ length) (l ≫ seq) := by
  rw [← factors_locus, length, seq, ← comp_lift, ← comp_lift, lift_fst_snd, Category.comp_id]
  exact Subobject.factors_comp_arrow l

/-- The list with given length and entries. -/
def mk {n : T ⟶ 𝒩.N} {s : T ⟶ Seq 𝒩 A} (h : IsList ρ n s) : T ⟶ obj ρ 𝒩 A :=
  (locus ρ 𝒩 A).factorThru (lift n s) ((factors_locus n s).mpr h)

@[reassoc] theorem mk_length {n : T ⟶ 𝒩.N} {s : T ⟶ Seq 𝒩 A} (h : IsList ρ n s) :
    mk h ≫ length = n := by
  rw [mk, length, ← Category.assoc, Subobject.factorThru_arrow, lift_fst]

@[reassoc] theorem mk_seq {n : T ⟶ 𝒩.N} {s : T ⟶ Seq 𝒩 A} (h : IsList ρ n s) :
    mk h ≫ seq = s := by
  rw [mk, seq, ← Category.assoc, Subobject.factorThru_arrow, lift_snd]

/-- A list is determined by its entries. -/
theorem hom_ext {l l' : T ⟶ obj ρ 𝒩 A} (h : l ≫ seq = l' ≫ seq) : l = l' := by
  have h₁ := isList_comp l
  have h₂ := isList_comp l'
  rw [h] at h₁
  have hn := FiniteReturns.returnsIn_length_unique h₁ h₂
  apply (cancel_mono (locus ρ 𝒩 A).arrow).mp
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [Category.assoc, Category.assoc]
    exact hn
  · rw [Category.assoc, Category.assoc]
    exact h

variable (ρ 𝒩 A) in
/-- **The empty list.** -/
def nil : 𝟙_ C ⟶ obj ρ 𝒩 A :=
  mk (n := 𝒩.zeroAt _) (s := toUnit _ ≫ nilSeq 𝒩 A) ((isList_zero _).mpr rfl)

/-- **The list `a :: l`.** -/
def cons : A ⊗ obj ρ 𝒩 A ⟶ obj ρ 𝒩 A :=
  mk (n := (snd _ _ ≫ length) ≫ 𝒩.succ) (s := lift (fst _ _) (snd _ _ ≫ seq) ≫ consSeq 𝒩)
    ((isList_succ _ _).mpr ⟨_, _, rfl, isList_comp _⟩)

theorem nil_length : (toUnit T ≫ nil ρ 𝒩 A) ≫ length = 𝒩.zeroAt T := by
  rw [Category.assoc, nil, mk_length, NumeralObject.comp_zeroAt]

theorem nil_seq : (toUnit T ≫ nil ρ 𝒩 A) ≫ seq = toUnit T ≫ nilSeq 𝒩 A := by
  rw [Category.assoc, nil, mk_seq, ← Category.assoc, comp_toUnit]

theorem cons_length (a : T ⟶ A) (l : T ⟶ obj ρ 𝒩 A) :
    (lift a l ≫ cons) ≫ length = (l ≫ length) ≫ 𝒩.succ := by
  rw [Category.assoc, cons, mk_length, ← Category.assoc, ← Category.assoc, lift_snd]

theorem cons_seq (a : T ⟶ A) (l : T ⟶ obj ρ 𝒩 A) :
    (lift a l ≫ cons) ≫ seq = lift a (l ≫ seq) ≫ consSeq 𝒩 := by
  rw [Category.assoc, cons, mk_seq, ← Category.assoc, comp_lift, lift_fst, lift_snd_assoc]

/-- The empty list is the list of length `0`. -/
theorem eq_nil_of_length {l : T ⟶ obj ρ 𝒩 A} (h : l ≫ length = 𝒩.zeroAt T) :
    l = toUnit T ≫ nil ρ 𝒩 A := by
  have k := isList_comp l
  rw [h, isList_zero] at k
  exact hom_ext (k.trans nil_seq.symm)

/-- A list of length `n + 1` is `a :: l` with `l` of length `n`. -/
theorem eq_cons_of_length {l : T ⟶ obj ρ 𝒩 A} {n : T ⟶ 𝒩.N} (h : l ≫ length = n ≫ 𝒩.succ) :
    ∃ (a : T ⟶ A) (l' : T ⟶ obj ρ 𝒩 A), l = lift a l' ≫ cons ∧ l' ≫ length = n := by
  have k := isList_comp l
  rw [h, isList_succ] at k
  obtain ⟨a, s', hs, h'⟩ := k
  refine ⟨a, mk h', hom_ext ?_, mk_length h'⟩
  rw [hs, cons_seq, mk_seq]

/-- The empty list is not of the form `a :: l`. -/
theorem degenerate_of_nil_eq_cons {a : T ⟶ A} {l : T ⟶ obj ρ 𝒩 A}
    (h : toUnit T ≫ nil ρ 𝒩 A = lift a l ≫ cons) : Truth.Degenerate ρ T := by
  have k := congrArg (fun t => t ≫ length) h
  simp only [nil_length, cons_length] at k
  exact 𝒩.degenerate_of_zero_eq_succ ρ k

theorem cons_injective {a a' : T ⟶ A} {l l' : T ⟶ obj ρ 𝒩 A}
    (h : lift a l ≫ cons = lift a' l' ≫ cons) : a = a' ∧ l = l' := by
  have k := congrArg (fun t => t ≫ seq) h
  simp only [cons_seq] at k
  have := (FiniteSums.coprod_isDisjointUnion ρ A (𝟙_ C)).mono_left
  constructor
  · have k₁ := congrArg (fun t => t ≫ headSeq 𝒩) k
    simp only [consSeq_head] at k₁
    exact (cancel_mono _).mp k₁
  · have k₂ := congrArg (fun t => t ≫ tailSeq 𝒩) k
    simp only [consSeq_tail] at k₂
    exact hom_ext k₂

/-! ## Induction and recursion -/

/-- **Induction on lists**, with a parameter at which the induction hypothesis is available in
every later context. -/
theorem induction (P : Subobject (obj ρ 𝒩 A ⊗ Γ))
    (h0 : ∀ ⦃T : C⦄ (γ : T ⟶ Γ), P.Factors (lift (toUnit T ≫ nil ρ 𝒩 A) γ))
    (hs : ∀ ⦃T : C⦄ (a : T ⟶ A) (l : T ⟶ obj ρ 𝒩 A),
      (∀ ⦃S : C⦄ (e : S ⟶ T) (γ : S ⟶ Γ), P.Factors (lift (e ≫ l) γ)) →
      ∀ γ : T ⟶ Γ, P.Factors (lift (lift a l ≫ cons) γ))
    (l : T ⟶ obj ρ 𝒩 A) (γ : T ⟶ Γ) : P.Factors (lift l γ) := by
  let P' : Subobject (𝒩.N ⊗ (obj ρ 𝒩 A ⊗ Γ)) :=
    equalizerSubobject (snd _ _ ≫ fst _ _ ≫ length) (fst _ _)
  have hP : ∀ {T : C} (n : T ⟶ 𝒩.N) (l : T ⟶ obj ρ 𝒩 A) (γ : T ⟶ Γ),
      P'.Factors (lift n (lift l γ)) ↔ l ≫ length = n := fun n l γ => by
    rw [equalizerSubobject_factors_iff, lift_snd_assoc, lift_fst_assoc, lift_fst]
  have key := 𝒩.induction_forall ρ P' (pull (snd _ _) P)
    (fun T γ' h => by
      obtain ⟨l, γ, rfl⟩ : ∃ l γ, γ' = lift l γ := ⟨_, _, (comp_lift _ _ _ |>.symm.trans
        (by rw [lift_fst_snd, Category.comp_id])).symm⟩
      rw [holds_pull, lift_snd, eq_nil_of_length ((hP _ _ _).mp h)]
      exact h0 γ)
    (fun T n ih γ' h => by
      obtain ⟨l, γ, rfl⟩ : ∃ l γ, γ' = lift l γ := ⟨_, _, (comp_lift _ _ _ |>.symm.trans
        (by rw [lift_fst_snd, Category.comp_id])).symm⟩
      obtain ⟨a, l', rfl, hl⟩ := eq_cons_of_length ((hP _ _ _).mp h)
      rw [holds_pull, lift_snd]
      refine hs a l' (fun S e δ => ?_) γ
      have k := ih e (lift (e ≫ l') δ) ((hP _ _ _).mpr (by rw [Category.assoc, hl]))
      rwa [holds_pull, lift_snd] at k)
    (l ≫ length) (lift l γ) ((hP _ _ _).mpr rfl)
  rwa [holds_pull, lift_snd] at key

/-- Case analysis on lists. -/
theorem cases (P : Subobject (obj ρ 𝒩 A ⊗ Γ))
    (h0 : ∀ ⦃T : C⦄ (γ : T ⟶ Γ), P.Factors (lift (toUnit T ≫ nil ρ 𝒩 A) γ))
    (hs : ∀ ⦃T : C⦄ (a : T ⟶ A) (l : T ⟶ obj ρ 𝒩 A) (γ : T ⟶ Γ),
      P.Factors (lift (lift a l ≫ cons) γ))
    (l : T ⟶ obj ρ 𝒩 A) (γ : T ⟶ Γ) : P.Factors (lift l γ) :=
  induction P h0 (fun _ a l _ γ => hs a l γ) l γ

/-- Two predicates on lists which satisfy the same recursion clauses are equal. -/
theorem induction_iff (P Q : Subobject (obj ρ 𝒩 A ⊗ Γ))
    (h0 : ∀ ⦃T : C⦄ (γ : T ⟶ Γ), P.Factors (lift (toUnit T ≫ nil ρ 𝒩 A) γ) ↔
      Q.Factors (lift (toUnit T ≫ nil ρ 𝒩 A) γ))
    (hs : ∀ ⦃T : C⦄ (a : T ⟶ A) (l : T ⟶ obj ρ 𝒩 A),
      (∀ ⦃S : C⦄ (e : S ⟶ T) (γ : S ⟶ Γ), P.Factors (lift (e ≫ l) γ) ↔
        Q.Factors (lift (e ≫ l) γ)) →
      ∀ γ : T ⟶ Γ, P.Factors (lift (lift a l ≫ cons) γ) ↔ Q.Factors (lift (lift a l ≫ cons) γ))
    (l : T ⟶ obj ρ 𝒩 A) (γ : T ⟶ Γ) : P.Factors (lift l γ) ↔ Q.Factors (lift l γ) := by
  have key := induction (implies ρ P Q ⊓ implies ρ Q P)
    (fun T γ => (holds_inf ..).mpr ⟨(holds_implies ..).mpr fun S e h => by
        rw [comp_lift, ← Category.assoc, comp_toUnit] at h ⊢
        exact (h0 _).mp h, (holds_implies ..).mpr fun S e h => by
        rw [comp_lift, ← Category.assoc, comp_toUnit] at h ⊢
        exact (h0 _).mpr h⟩)
    (fun T a l ih γ => by
      have ih' : ∀ ⦃S : C⦄ (e : S ⟶ T) (γ : S ⟶ Γ), P.Factors (lift (e ≫ l) γ) ↔
          Q.Factors (lift (e ≫ l) γ) := fun S e γ => by
        obtain ⟨h₁, h₂⟩ := (holds_inf ..).mp (ih e γ)
        have h₁ := (holds_implies ..).mp h₁ (𝟙 S)
        have h₂ := (holds_implies ..).mp h₂ (𝟙 S)
        rw [Category.id_comp] at h₁ h₂
        exact ⟨h₁, h₂⟩
      have step : ∀ ⦃S : C⦄ (e : S ⟶ T), P.Factors (e ≫ lift (lift a l ≫ cons) γ) ↔
          Q.Factors (e ≫ lift (lift a l ≫ cons) γ) := fun S e => by
        rw [comp_lift, ← Category.assoc, comp_lift]
        exact hs (e ≫ a) (e ≫ l) (fun S' e' γ' => by
          rw [← Category.assoc]
          exact ih' (e' ≫ e) γ') (e ≫ γ)
      exact (holds_inf ..).mpr ⟨(holds_implies ..).mpr fun S e => (step e).mp,
        (holds_implies ..).mpr fun S e => (step e).mpr⟩) l γ
  obtain ⟨h₁, h₂⟩ := (holds_inf ..).mp key
  have h₁ := (holds_implies ..).mp h₁ (𝟙 T)
  have h₂ := (holds_implies ..).mp h₂ (𝟙 T)
  rw [Category.id_comp] at h₁ h₂
  exact ⟨h₁, h₂⟩

/-- Arrows out of `A* × Γ` which satisfy the same recursion equations are equal. -/
theorem induction_eq {f g : obj ρ 𝒩 A ⊗ Γ ⟶ X}
    (h0 : ∀ ⦃T : C⦄ (γ : T ⟶ Γ), lift (toUnit T ≫ nil ρ 𝒩 A) γ ≫ f =
      lift (toUnit T ≫ nil ρ 𝒩 A) γ ≫ g)
    (hs : ∀ ⦃T : C⦄ (a : T ⟶ A) (l : T ⟶ obj ρ 𝒩 A),
      (∀ ⦃S : C⦄ (e : S ⟶ T) (γ : S ⟶ Γ), lift (e ≫ l) γ ≫ f = lift (e ≫ l) γ ≫ g) →
      ∀ γ : T ⟶ Γ, lift (lift a l ≫ cons) γ ≫ f = lift (lift a l ≫ cons) γ ≫ g) : f = g := by
  refine hom_ext_lift fun T l γ => ?_
  have key := induction (equalizerSubobject f g)
    (fun T γ => (equalizerSubobject_factors_iff ..).mpr (h0 γ))
    (fun T a l ih γ => (equalizerSubobject_factors_iff ..).mpr
      (hs a l (fun S e γ => (equalizerSubobject_factors_iff ..).mp (ih e γ)) γ)) l γ
  exact (equalizerSubobject_factors_iff ..).mp key

section Recursion

variable (z : 𝟙_ C ⟶ X) (s : A ⊗ X ⟶ X)

omit [Regular C] [HasFiniteCoproducts C] in
/-- `(φ, a) ↦ (x ↦ φ(s(a, x)))`. -/
def stepFun : (ihom X).obj X ⊗ A ⟶ (ihom X).obj X :=
  lam (app (snd _ _ ≫ fst _ _) (lift (snd _ _ ≫ snd _ _) (fst _ _) ≫ s))

omit [Regular C] [HasFiniteCoproducts C] in
theorem app_stepFun (φ : T ⟶ (ihom X).obj X) (a : T ⟶ A) (x : T ⟶ X) :
    app (lift φ a ≫ stepFun s) x = app φ (lift a x ≫ s) := by
  rw [stepFun, app_lam, comp_app, lift_snd_assoc, lift_fst, ← Category.assoc, comp_lift,
    lift_snd_assoc, lift_snd, lift_fst]

variable (X) in
omit [Regular C] [HasFiniteCoproducts C] in
/-- The identity function. -/
def idFun : 𝟙_ C ⟶ (ihom X).obj X := lam (fst _ _)

omit [Regular C] [HasFiniteCoproducts C] in
theorem app_idFun (x : T ⟶ X) : app (toUnit T ≫ idFun X) x = x := by
  rw [idFun, app_lam, lift_fst]

variable (𝒩) in
omit [Regular C] in
/-- One step of the recursion: `(φ, a :: s) ↦ (φ(s(a, −)), s)`. -/
def pass : (ihom X).obj X ⊗ Seq 𝒩 A ⟶ (ihom X).obj X ⊗ Seq 𝒩 A :=
  lift (𝟙 _) (snd _ _ ≫ headSeq 𝒩) ≫ FiniteReturns.casesOn
    (lift (lift (fst _ _ ≫ fst _ _) (snd _ _) ≫ stepFun s) (fst _ _ ≫ snd _ _ ≫ tailSeq 𝒩))
    (fst _ _)

theorem pass_cons (φ : T ⟶ (ihom X).obj X) (a : T ⟶ A) (t : T ⟶ Seq 𝒩 A) :
    lift φ (lift a t ≫ consSeq 𝒩) ≫ pass 𝒩 s = lift (lift φ a ≫ stepFun s) t := by
  rw [pass, ← Category.assoc, comp_lift, Category.comp_id, lift_snd_assoc, consSeq_head,
    FiniteReturns.lift_inl_casesOn, comp_lift, ← Category.assoc, comp_lift, lift_fst_assoc,
    lift_fst, lift_snd, lift_fst_assoc, lift_snd_assoc, consSeq_tail]

variable (𝒩) in
omit [Regular C] in
/-- The iterated steps. -/
def run : 𝒩.N ⊗ ((ihom X).obj X ⊗ Seq 𝒩 A) ⟶ (ihom X).obj X ⊗ Seq 𝒩 A :=
  𝒩.iter (𝟙 _) (pass 𝒩 s)

theorem run_succ (n : T ⟶ 𝒩.N) (w : T ⟶ (ihom X).obj X ⊗ Seq 𝒩 A) :
    lift (n ≫ 𝒩.succ) w ≫ run 𝒩 s = lift n (w ≫ pass 𝒩 s) ≫ run 𝒩 s := by
  have h := 𝒩.induction_eq (f := lift (fst _ _ ≫ 𝒩.succ) (snd _ _) ≫ run 𝒩 s)
    (g := lift (fst _ _) (snd _ _ ≫ pass 𝒩 s) ≫ run 𝒩 s)
    (fun T w => by
      rw [← Category.assoc, ← Category.assoc, comp_lift, comp_lift, lift_fst_assoc, lift_snd,
        lift_fst, lift_snd_assoc, run, NumeralObject.iter_succ, NumeralObject.iter_zero,
        ← Category.assoc, NumeralObject.iter_zero, Category.comp_id, Category.comp_id])
    (fun T n w ih => by
      rw [← Category.assoc, ← Category.assoc, comp_lift, comp_lift, lift_fst_assoc, lift_snd,
        lift_fst, lift_snd_assoc] at ih ⊢
      rw [run] at ih ⊢
      rw [NumeralObject.iter_succ, ← Category.assoc, ih, NumeralObject.iter_succ,
        Category.assoc]) n w
  rwa [← Category.assoc, ← Category.assoc, comp_lift, comp_lift, lift_fst_assoc, lift_snd,
    lift_fst, lift_snd_assoc] at h

/-- `φ(s(a₁, s(a₂, …, s(aₙ, x))))` for the list `[a₁, …, aₙ]`. -/
def fold (φ : T ⟶ (ihom X).obj X) (l : T ⟶ obj ρ 𝒩 A) (x : T ⟶ X) : T ⟶ X :=
  app (lift (l ≫ length) (lift φ (l ≫ seq)) ≫ run 𝒩 s ≫ fst _ _) x

theorem comp_fold (e : S ⟶ T) (φ : T ⟶ (ihom X).obj X) (l : T ⟶ obj ρ 𝒩 A) (x : T ⟶ X) :
    e ≫ fold s φ l x = fold s (e ≫ φ) (e ≫ l) (e ≫ x) := by
  rw [fold, comp_app, ← Category.assoc, comp_lift, comp_lift, fold, Category.assoc e,
    Category.assoc e]

theorem fold_nil (φ : T ⟶ (ihom X).obj X) (x : T ⟶ X) :
    fold s φ (toUnit T ≫ nil ρ 𝒩 A) x = app φ x := by
  rw [fold, nil_length, ← Category.assoc, run, NumeralObject.iter_zero, Category.comp_id, lift_fst]

theorem fold_cons (φ : T ⟶ (ihom X).obj X) (a : T ⟶ A) (l : T ⟶ obj ρ 𝒩 A) (x : T ⟶ X) :
    fold s φ (lift a l ≫ cons) x = fold s (lift φ a ≫ stepFun s) l x := by
  rw [fold, cons_length, cons_seq, ← Category.assoc, run_succ, pass_cons, Category.assoc, fold]

theorem fold_eq_app (φ : T ⟶ (ihom X).obj X) (l : T ⟶ obj ρ 𝒩 A) (x : T ⟶ X) :
    fold s φ l x = app φ (fold s (toUnit T ≫ idFun X) l x) := by
  have key := induction_eq (ρ := ρ) (𝒩 := 𝒩) (A := A) (Γ := (ihom X).obj X ⊗ X)
    (f := fold s (snd _ _ ≫ fst _ _) (fst _ _) (snd _ _ ≫ snd _ _))
    (g := app (snd _ _ ≫ fst _ _) (fold s (toUnit _ ≫ idFun X) (fst _ _) (snd _ _ ≫ snd _ _)))
    (fun T γ => by
      rw [comp_fold, comp_app, comp_fold, lift_fst, ← Category.assoc _ (toUnit _), comp_toUnit,
        fold_nil, fold_nil, app_idFun])
    (fun T a l ih γ => by
      have ih' : ∀ (φ : T ⟶ (ihom X).obj X) (x : T ⟶ X),
          fold s φ l x = app φ (fold s (toUnit T ≫ idFun X) l x) := fun φ x => by
        have k := ih (𝟙 T) (lift φ x)
        rwa [comp_fold, comp_app, comp_fold, lift_fst, ← Category.assoc _ (toUnit _), comp_toUnit,
          lift_snd_assoc, lift_snd_assoc, lift_fst, lift_snd, Category.id_comp] at k
      rw [comp_fold, comp_app, comp_fold, lift_fst, ← Category.assoc _ (toUnit _), comp_toUnit,
        fold_cons, fold_cons, ih', app_stepFun, ih' (lift (toUnit T ≫ idFun X) a ≫ stepFun s),
        app_stepFun, app_idFun])
  have k := congrArg (fun f => lift l (lift φ x) ≫ f) key
  simpa only [comp_fold, comp_app, lift_fst, ← Category.assoc, comp_toUnit, lift_snd] using k

/-- **Recursion on lists**: `[] ↦ z` and `a :: l ↦ s(a, rec(l))`. -/
def rec : obj ρ 𝒩 A ⟶ X := fold s (toUnit _ ≫ idFun X) (𝟙 _) (toUnit _ ≫ z)

theorem comp_rec (l : T ⟶ obj ρ 𝒩 A) :
    l ≫ rec z s = fold s (toUnit T ≫ idFun X) l (toUnit T ≫ z) := by
  rw [rec, comp_fold, ← Category.assoc, ← Category.assoc, comp_toUnit, Category.comp_id]

@[reassoc] theorem rec_nil : nil ρ 𝒩 A ≫ rec z s = z := by
  have h : nil ρ 𝒩 A = toUnit _ ≫ nil ρ 𝒩 A := by
    rw [toUnit_unique (toUnit (𝟙_ C)) (𝟙 _), Category.id_comp]
  rw [h, comp_rec, fold_nil, app_idFun, toUnit_unique (toUnit (𝟙_ C)) (𝟙 _), Category.id_comp]

theorem rec_cons (a : T ⟶ A) (l : T ⟶ obj ρ 𝒩 A) :
    (lift a l ≫ cons) ≫ rec z s = lift a (l ≫ rec z s) ≫ s := by
  rw [comp_rec, fold_cons, fold_eq_app, app_stepFun, app_idFun, comp_rec]

end Recursion

section Parameters

variable (z : Γ ⟶ X) (s : (A ⊗ Γ) ⊗ X ⟶ X)

/-- **Recursion with parameters**: `([], γ) ↦ z(γ)` and `(a :: l, γ) ↦ s((a, γ), rec(l, γ))`. -/
def recP : obj ρ 𝒩 A ⊗ Γ ⟶ X :=
  app (fst _ _ ≫ rec (lam (fst Γ (𝟙_ C) ≫ z))
    (lam (lift (lift (snd _ _ ≫ fst _ _) (fst _ _)) (app (snd _ _ ≫ snd _ _) (fst _ _)) ≫ s)))
    (snd _ _)

theorem recP_nil (γ : T ⟶ Γ) : lift (toUnit T ≫ nil ρ 𝒩 A) γ ≫ recP z s = γ ≫ z := by
  rw [recP, comp_app, lift_snd, lift_fst_assoc, Category.assoc, rec_nil, app_lam, lift_fst_assoc]

theorem recP_cons (a : T ⟶ A) (l : T ⟶ obj ρ 𝒩 A) (γ : T ⟶ Γ) :
    lift (lift a l ≫ cons) γ ≫ recP z s = lift (lift a γ) (lift l γ ≫ recP z s) ≫ s := by
  rw [recP, comp_app, comp_app, lift_snd, lift_snd, lift_fst_assoc, lift_fst_assoc, rec_cons,
    app_lam, ← Category.assoc, comp_lift, comp_lift, lift_snd_assoc, lift_fst, lift_fst, comp_app,
    lift_snd_assoc, lift_snd, lift_fst]

end Parameters

attribute [irreducible] obj nil cons rec recP

end ListObject

end EffectiveDomainTheory
