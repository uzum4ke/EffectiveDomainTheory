import EffectiveDomainTheory.PartialFunctions.Guarded.GuardedRecursion

/-!
# Exponentials of inverse diagrams (§34.6)

The exponential has the finite-prefix presentation

  `(Bᴬ)ₙ = {(uₖ : Aₖ → Bₖ)_{k ≤ n} | uₖ rⱼₖ = rⱼₖ uⱼ (k ≤ j ≤ n)}`

at every point of `X`. An element at stage `n` over `x` is one partial map `u : A ⇀ B` in `E`, with
domain `{a | stage a ≤ n, base a = x}`, which preserves stages and base points and commutes with
restriction. These are the elements of one object of `E`, uniformly in `n`, because partial maps
with truth-valued extent are classified (`InverseDiagram.families`, `InverseDiagram.Family`).

* **The elements** of `Bᴬ` in an arbitrary context are the compatible finite families in this
  context (`InverseDiagram.expo_existsUnique`). Here `InverseDiagram.Val w a b` is `uₖ(a) = b` for
  the family `w`, where `k` is the stage of `a`.
* **Restriction** forgets the components above the new stage (`InverseDiagram.expo_res`).
* **Evaluation** uses `uₙ` (`InverseDiagram.ev`, `InverseDiagram.val_ev`).
* **Currying** sends `z ∈ Zₙ` to the family obtained by restricting `z` to each earlier stage
  (`InverseDiagram.curry`, `InverseDiagram.val_curry`).
* These constructions are inverse (`InverseDiagram.curry_ev`, `InverseDiagram.eq_curry`), which is
  the exponential universal property (`InverseDiagram.monoidalClosed`).
* **Guarded recursion in the higher-order language.** The arrow `fix : A^(▷A) → A` is the guarded
  fixed point of evaluation, every `h♯` is `fix` applied to the name of `h`
  (`InverseDiagram.sharp_eq_fix`), and `fix(x.t) = t[next(fix(x.t))/x]`
  (`InverseDiagram.fix_equation`, `InverseDiagram.fix_rule`).
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality hiding bind_value unit_bind bind_assoc bind_unit
open IndexedLogic InternalLogic

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω : C} (ρ : SubobjectRepresentableBy Ω)
variable {S T X : C} {𝒩 : NumeralObject C}

namespace InverseDiagram

/-- The symmetry of products of inverse diagrams. -/
instance braided : BraidedCategory (InverseDiagram 𝒩 X) := .ofCartesianMonoidalCategory

/-! ## The restriction relation as a predicate -/

section Locus

variable (A : InverseDiagram 𝒩 X)

instance mono_resPair : Mono (lift ((𝒩.below A.stage).arrow ≫ fst _ _) A.restrict) := by
  refine ⟨fun {T} u v h => ?_⟩
  have h₁ : u ≫ (𝒩.below A.stage).arrow ≫ fst _ _ = v ≫ (𝒩.below A.stage).arrow ≫ fst _ _ := by
    have k := congrArg (· ≫ fst _ _) h
    simpa only [Category.assoc, lift_fst] using k
  have h₂ : u ≫ A.restrict = v ≫ A.restrict := by
    have k := congrArg (· ≫ snd _ _) h
    simpa only [Category.assoc, lift_snd] using k
  apply (cancel_mono (𝒩.below A.stage).arrow).mp
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [Category.assoc, Category.assoc, h₁]
  · rw [Category.assoc, Category.assoc, ← A.restrict_stage, ← Category.assoc, h₂, Category.assoc]

/-- `{(a, a') | a' is the restriction of a to the stage of a'}`. -/
def resLocus : Subobject (A.total ⊗ A.total) :=
  Subobject.mk (lift ((𝒩.below A.stage).arrow ≫ fst _ _) A.restrict)

theorem factors_resLocus (a a' : T ⟶ A.total) :
    (resLocus A).Factors (lift a a') ↔ A.Res a (a' ≫ A.stage) a' := by
  rw [resLocus, Subobject.mk_factors_iff]
  constructor
  · rintro ⟨w, hw⟩
    change T ⟶ (𝒩.below A.stage : C) at w
    change w ≫ lift _ _ = _ at hw
    rw [comp_lift] at hw
    have h₁ : w ≫ (𝒩.below A.stage).arrow ≫ fst _ _ = a := by
      simpa only [lift_fst] using congrArg (· ≫ fst _ _) hw
    have h₂ : w ≫ A.restrict = a' := by
      simpa only [lift_snd] using congrArg (· ≫ snd _ _) hw
    refine ⟨w, ?_, h₂⟩
    rw [← h₁, ← h₂, Category.assoc, A.restrict_stage, ← comp_lift, ← comp_lift, lift_fst_snd,
      Category.comp_id]
  · rintro ⟨w, hw, hw'⟩
    refine ⟨w, ?_⟩
    change w ≫ lift _ _ = _
    rw [comp_lift, ← Category.assoc, hw, lift_fst, hw']

end Locus

/-! ## Compatible finite families -/

variable (A B D Z : InverseDiagram 𝒩 X)

/-- The object of partial maps from the total object of `A` to the total object of `B`. -/
abbrev PartialMaps : C := (ihom A.total).obj (omegaLift ρ B.total).obj

/-- The context `((n, x), u)`. -/
abbrev FamilyContext : C := (𝒩.N ⊗ X) ⊗ PartialMaps ρ A B

/-- `{((a, b), ((n, x), u)) | u(a) = b}`. -/
def valueLocus : Subobject ((A.total ⊗ B.total) ⊗ FamilyContext ρ A B) :=
  equalizerSubobject
    (FunctionValue.app (snd _ _ ≫ snd _ _) (fst _ _ ≫ fst _ _))
    ((fst _ _ ≫ snd _ _) ≫ (omegaLift ρ B.total).defined)

/-- `{(a, ((n, x), u)) | stage a ≤ n, base a = x}`. -/
def prefixLocus : Subobject (A.total ⊗ FamilyContext ρ A B) :=
  pull (lift (fst _ _ ≫ A.stage) (snd _ _ ≫ fst _ _ ≫ fst _ _)) 𝒩.le ⊓
    equalizerSubobject (fst _ _ ≫ A.base) (snd _ _ ≫ fst _ _ ≫ snd _ _)

/-- `{(a, ((n, x), u)) | u(a) is defined}`. -/
def definedLocus : Subobject (A.total ⊗ FamilyContext ρ A B) :=
  pull (FunctionValue.app (snd _ _ ≫ snd _ _) (fst _ _))
    (Subobject.mk (omegaLift ρ B.total).defined)

/-- `{((a, b), _) | stage b = stage a, base b = base a}`. -/
def overLocus : Subobject ((A.total ⊗ B.total) ⊗ FamilyContext ρ A B) :=
  equalizerSubobject ((fst _ _ ≫ snd _ _) ≫ B.stage) ((fst _ _ ≫ fst _ _) ≫ A.stage) ⊓
    equalizerSubobject ((fst _ _ ≫ snd _ _) ≫ B.base) ((fst _ _ ≫ fst _ _) ≫ A.base)

/-- **The compatible finite families** `(uₖ : Aₖ → Bₖ)_{k ≤ n}` at the points of `X`, as a
predicate on `((n, x), u)`. -/
def families : Subobject (FamilyContext ρ A B) :=
  (includesOn ρ A.total (definedLocus ρ A B) (prefixLocus ρ A B) ⊓
    includesOn ρ A.total (prefixLocus ρ A B) (definedLocus ρ A B)) ⊓
  (includesOn ρ (A.total ⊗ B.total) (valueLocus ρ A B) (overLocus ρ A B) ⊓
    includesOn ρ ((A.total ⊗ B.total) ⊗ (A.total ⊗ B.total))
      (pull (lift (fst _ _ ≫ fst _ _) (snd _ _)) (valueLocus ρ A B) ⊓
        (pull (lift (fst _ _ ≫ snd _ _) (snd _ _)) (valueLocus ρ A B) ⊓
          pull (fst _ _ ≫ lift (fst _ _ ≫ fst _ _) (snd _ _ ≫ fst _ _)) (resLocus A)))
      (pull (fst _ _ ≫ lift (fst _ _ ≫ snd _ _) (snd _ _ ≫ snd _ _)) (resLocus B)))

variable {A B D Z}

/-- `u(a) = b` for a partial map `u`. -/
def Applies (u : T ⟶ PartialMaps ρ A B) (a : T ⟶ A.total) (b : T ⟶ B.total) : Prop :=
  FunctionValue.app u a = b ≫ (omegaLift ρ B.total).defined

/-- The conditions on a compatible family `(uₖ)_{k ≤ n}` at `x`, at generalized elements. -/
structure Family (n : T ⟶ 𝒩.N) (x : T ⟶ X) (u : T ⟶ PartialMaps ρ A B) : Prop where
  /-- The family is defined exactly on the elements at the stages `k ≤ n` over `x`. -/
  defined_iff : ∀ ⦃S : C⦄ (e : S ⟶ T) (a : S ⟶ A.total),
    (∃ b, Applies ρ (e ≫ u) a b) ↔ 𝒩.le.Factors (lift (a ≫ A.stage) (e ≫ n)) ∧ a ≫ A.base = e ≫ x
  /-- It is a family of maps `Aₖ → Bₖ` over `X`. -/
  over : ∀ ⦃S : C⦄ (e : S ⟶ T) (a : S ⟶ A.total) (b : S ⟶ B.total), Applies ρ (e ≫ u) a b →
    b ≫ B.stage = a ≫ A.stage ∧ b ≫ B.base = a ≫ A.base
  /-- The components commute with the restriction maps. -/
  natural : ∀ ⦃S : C⦄ (e : S ⟶ T) (a a' : S ⟶ A.total) (b b' : S ⟶ B.total),
    Applies ρ (e ≫ u) a b → Applies ρ (e ≫ u) a' b' → A.Res a (a' ≫ A.stage) a' →
      B.Res b (b' ≫ B.stage) b'

theorem factors_valueLocus (a : T ⟶ A.total) (b : T ⟶ B.total) (c : T ⟶ 𝒩.N ⊗ X)
    (u : T ⟶ PartialMaps ρ A B) :
    (valueLocus ρ A B).Factors (lift (lift a b) (lift c u)) ↔ Applies ρ u a b := by
  rw [valueLocus, equalizerSubobject_factors_iff, FunctionValue.comp_app, lift_snd_assoc, lift_snd,
    lift_fst_assoc, lift_fst, ← Category.assoc, lift_fst_assoc, lift_snd]
  rfl

theorem factors_prefixLocus (a : T ⟶ A.total) (n : T ⟶ 𝒩.N) (x : T ⟶ X)
    (u : T ⟶ PartialMaps ρ A B) :
    (prefixLocus ρ A B).Factors (lift a (lift (lift n x) u)) ↔
      𝒩.le.Factors (lift (a ≫ A.stage) n) ∧ a ≫ A.base = x := by
  rw [prefixLocus, holds_inf, holds_pull, equalizerSubobject_factors_iff, comp_lift]
  simp only [lift_fst_assoc, lift_snd_assoc, lift_fst, lift_snd]

theorem factors_definedLocus (a : T ⟶ A.total) (c : T ⟶ 𝒩.N ⊗ X) (u : T ⟶ PartialMaps ρ A B) :
    (definedLocus ρ A B).Factors (lift a (lift c u)) ↔ ∃ b, Applies ρ u a b := by
  rw [definedLocus, holds_pull, FunctionValue.comp_app, lift_snd_assoc, lift_snd, lift_fst,
    Subobject.mk_factors_iff]
  exact ⟨fun ⟨b, hb⟩ => ⟨b, hb.symm⟩, fun ⟨b, hb⟩ => ⟨b, hb.symm⟩⟩

theorem factors_overLocus (a : T ⟶ A.total) (b : T ⟶ B.total) (c : T ⟶ FamilyContext ρ A B) :
    (overLocus ρ A B).Factors (lift (lift a b) c) ↔
      b ≫ B.stage = a ≫ A.stage ∧ b ≫ B.base = a ≫ A.base := by
  rw [overLocus, holds_inf, equalizerSubobject_factors_iff, equalizerSubobject_factors_iff]
  simp only [Category.assoc, lift_fst_assoc, lift_snd_assoc]

theorem factors_families (n : T ⟶ 𝒩.N) (x : T ⟶ X) (u : T ⟶ PartialMaps ρ A B) :
    (families ρ A B).Factors (lift (lift n x) u) ↔ Family ρ n x u := by
  simp only [families, holds_inf, holds_includesOn, comp_lift]
  constructor
  · rintro ⟨⟨h₁, h₂⟩, h₃, h₄⟩
    refine ⟨fun S e a => ⟨fun h => ?_, fun h => ?_⟩, fun S e a b h => ?_,
      fun S e a a' b b' h h' hr => ?_⟩
    · exact (factors_prefixLocus ρ a _ _ _).mp (h₁ e a ((factors_definedLocus ρ a _ _).mpr h))
    · exact (factors_definedLocus ρ a _ _).mp (h₂ e a ((factors_prefixLocus ρ a _ _ _).mpr h))
    · exact (factors_overLocus ρ a b _).mp (h₃ e (lift a b) ((factors_valueLocus ρ a b _ _).mpr h))
    · have k := h₄ e (lift (lift a b) (lift a' b'))
      simp only [holds_pull, comp_lift, lift_fst_assoc, lift_snd_assoc, lift_fst, lift_snd,
        factors_resLocus, factors_valueLocus] at k
      exact k ⟨h, h', hr⟩
  · intro h
    refine ⟨⟨fun S e a ha => ?_, fun S e a ha => ?_⟩, fun S e p hp => ?_, fun S e q hq => ?_⟩
    · exact (factors_prefixLocus ρ a _ _ _).mpr
        ((h.defined_iff e a).mp ((factors_definedLocus ρ a _ _).mp ha))
    · exact (factors_definedLocus ρ a _ _).mpr
        ((h.defined_iff e a).mpr ((factors_prefixLocus ρ a _ _ _).mp ha))
    · obtain ⟨a, b, rfl⟩ := exists_eq_lift p
      exact (factors_overLocus ρ a b _).mpr (h.over e a b ((factors_valueLocus ρ a b _ _).mp hp))
    · obtain ⟨p, p', rfl⟩ := exists_eq_lift q
      obtain ⟨a, b, rfl⟩ := exists_eq_lift p
      obtain ⟨a', b', rfl⟩ := exists_eq_lift p'
      simp only [holds_pull, comp_lift, lift_fst_assoc, lift_snd_assoc, lift_fst, lift_snd,
        factors_resLocus, factors_valueLocus] at hq ⊢
      exact h.natural e a a' b b' hq.1 hq.2.1 hq.2.2

theorem Applies.unique {u : T ⟶ PartialMaps ρ A B} {a : T ⟶ A.total} {b b' : T ⟶ B.total}
    (h : Applies ρ u a b) (h' : Applies ρ u a b') : b = b' :=
  (cancel_mono (omegaLift ρ B.total).defined).mp (h.symm.trans h')

theorem Applies.comp {u : T ⟶ PartialMaps ρ A B} {a : T ⟶ A.total} {b : T ⟶ B.total}
    (h : Applies ρ u a b) (e : S ⟶ T) : Applies ρ (e ≫ u) (e ≫ a) (e ≫ b) := by
  rw [Applies, ← FunctionValue.comp_app, h, Category.assoc]

theorem applies_ext {u u' : T ⟶ PartialMaps ρ A B}
    (h : ∀ ⦃S : C⦄ (e : S ⟶ T) (a : S ⟶ A.total) (b : S ⟶ B.total),
      Applies ρ (e ≫ u) a b ↔ Applies ρ (e ≫ u') a b) : u = u' := by
  refine FunctionValue.app_ext fun S e a => ?_
  refine (omegaLift ρ B.total).hom_ext fun {T'} d b => ?_
  rw [FunctionValue.comp_app, FunctionValue.comp_app, ← Category.assoc, ← Category.assoc]
  exact h (d ≫ e) (d ≫ a) b

/-- **Comprehension**: a natural functional relation between the elements of `A` at the stages
`k ≤ n` over `x` and those of `B` is the graph of a partial map. -/
theorem exists_applies (n : T ⟶ 𝒩.N) (x : T ⟶ X)
    (F : ∀ ⦃S : C⦄, (S ⟶ T) → (S ⟶ A.total) → (S ⟶ B.total) → Prop)
    (hcomp : ∀ ⦃S S' : C⦄ (d : S' ⟶ S) {e : S ⟶ T} {a : S ⟶ A.total} {b : S ⟶ B.total},
      F e a b → F (d ≫ e) (d ≫ a) (d ≫ b))
    (hex : ∀ ⦃S : C⦄ (e : S ⟶ T) (a : S ⟶ A.total),
      𝒩.le.Factors (lift (a ≫ A.stage) (e ≫ n)) → a ≫ A.base = e ≫ x → ∃ b, F e a b)
    (hunique : ∀ ⦃S : C⦄ {e : S ⟶ T} {a : S ⟶ A.total} {b b' : S ⟶ B.total},
      F e a b → F e a b' → b = b')
    (hdom : ∀ ⦃S : C⦄ {e : S ⟶ T} {a : S ⟶ A.total} {b : S ⟶ B.total},
      F e a b → 𝒩.le.Factors (lift (a ≫ A.stage) (e ≫ n)) ∧ a ≫ A.base = e ≫ x) :
    ∃ u : T ⟶ PartialMaps ρ A B, ∀ ⦃S : C⦄ (e : S ⟶ T) (a : S ⟶ A.total) (b : S ⟶ B.total),
      Applies ρ (e ≫ u) a b ↔ F e a b := by
  let P : Subobject (A.total ⊗ T) := pull (lift (fst _ _ ≫ A.stage) (snd _ _ ≫ n)) 𝒩.le ⊓
    equalizerSubobject (fst _ _ ≫ A.base) (snd _ _ ≫ x)
  have hP : ∀ {S : C} (a : S ⟶ A.total) (e : S ⟶ T), P.Factors (lift a e) ↔
      𝒩.le.Factors (lift (a ≫ A.stage) (e ≫ n)) ∧ a ≫ A.base = e ≫ x := by
    intro S a e
    simp only [P, holds_inf, holds_pull, equalizerSubobject_factors_iff, comp_lift,
      lift_fst_assoc, lift_snd_assoc]
  have hg := (hP (P.arrow ≫ fst _ _) (P.arrow ≫ snd _ _)).mp (by
    rw [← comp_lift, lift_fst_snd, Category.comp_id]
    exact Subobject.factors_self P)
  obtain ⟨g, hg⟩ := hex _ _ hg.1 hg.2
  refine ⟨FunctionValue.lam ((omegaLift ρ B.total).name P.arrow g (admissible_all _ _)),
    fun S e a b => ?_⟩
  rw [Applies, FunctionValue.app_lam,
    (omegaLift ρ B.total).value_iff ((omegaLift ρ B.total).name_pullback P.arrow g _)]
  constructor
  · rintro ⟨w, hw, rfl⟩
    have k := hcomp w hg
    rwa [← Category.assoc, ← Category.assoc, hw, lift_fst, lift_snd] at k
  · intro h
    have hw := Subobject.factorThru_arrow P (lift a e) ((hP a e).mpr (hdom h))
    refine ⟨_, hw, hunique ?_ h⟩
    have k := hcomp (P.factorThru (lift a e) ((hP a e).mpr (hdom h))) hg
    rwa [← Category.assoc, ← Category.assoc, hw, lift_fst, lift_snd] at k

/-! ## The exponential -/

section Expo

variable (A B)

/-- The total object of the exponential. -/
abbrev expoTotal : C := (families ρ A B : C)

/-- The stage `n` of a family `(uₖ)_{k ≤ n}`. -/
def expoStage : expoTotal ρ A B ⟶ 𝒩.N := (families ρ A B).arrow ≫ fst _ _ ≫ fst _ _

/-- The base point of a family. -/
def expoBase : expoTotal ρ A B ⟶ X := (families ρ A B).arrow ≫ fst _ _ ≫ snd _ _

/-- The partial map of a family. -/
def expoMap : expoTotal ρ A B ⟶ PartialMaps ρ A B := (families ρ A B).arrow ≫ snd _ _

variable {A B}

theorem expo_family (w : T ⟶ expoTotal ρ A B) :
    Family ρ (w ≫ expoStage ρ A B) (w ≫ expoBase ρ A B) (w ≫ expoMap ρ A B) := by
  rw [← factors_families]
  have e : lift (lift (w ≫ expoStage ρ A B) (w ≫ expoBase ρ A B)) (w ≫ expoMap ρ A B) =
      w ≫ (families ρ A B).arrow := by
    simp only [expoStage, expoBase, expoMap, ← comp_lift, lift_fst_snd, Category.comp_id]
  rw [e]
  exact Subobject.factors_comp_arrow w

theorem expo_ext {w w' : T ⟶ expoTotal ρ A B} (h₁ : w ≫ expoStage ρ A B = w' ≫ expoStage ρ A B)
    (h₂ : w ≫ expoBase ρ A B = w' ≫ expoBase ρ A B)
    (h₃ : ∀ ⦃S : C⦄ (e : S ⟶ T) (a : S ⟶ A.total) (b : S ⟶ B.total),
      Applies ρ (e ≫ w ≫ expoMap ρ A B) a b ↔ Applies ρ (e ≫ w' ≫ expoMap ρ A B) a b) :
    w = w' := by
  have h₄ := applies_ext ρ h₃
  apply (cancel_mono (families ρ A B).arrow).mp
  have e : ∀ w : T ⟶ expoTotal ρ A B, w ≫ (families ρ A B).arrow =
      lift (lift (w ≫ expoStage ρ A B) (w ≫ expoBase ρ A B)) (w ≫ expoMap ρ A B) := by
    intro w
    simp only [expoStage, expoBase, expoMap, ← comp_lift, lift_fst_snd, Category.comp_id]
  rw [e, e, h₁, h₂, h₄]

theorem exists_expo {n : T ⟶ 𝒩.N} {x : T ⟶ X} {u : T ⟶ PartialMaps ρ A B} (h : Family ρ n x u) :
    ∃ w : T ⟶ expoTotal ρ A B, w ≫ expoStage ρ A B = n ∧ w ≫ expoBase ρ A B = x ∧
      w ≫ expoMap ρ A B = u := by
  have hw := Subobject.factorThru_arrow (families ρ A B) _ ((factors_families ρ n x u).mpr h)
  refine ⟨(families ρ A B).factorThru _ ((factors_families ρ n x u).mpr h), ?_, ?_, ?_⟩
  · rw [expoStage, ← Category.assoc, hw, lift_fst_assoc, lift_fst]
  · rw [expoBase, ← Category.assoc, hw, lift_fst_assoc, lift_snd]
  · rw [expoMap, ← Category.assoc, hw, lift_snd]

variable (A B) in
/-- Restriction forgets the components above the new stage. -/
def ExpoRes ⦃T : C⦄ (w : T ⟶ expoTotal ρ A B) (m : T ⟶ 𝒩.N) (w' : T ⟶ expoTotal ρ A B) : Prop :=
  𝒩.le.Factors (lift m (w ≫ expoStage ρ A B)) ∧ w' ≫ expoStage ρ A B = m ∧
    w' ≫ expoBase ρ A B = w ≫ expoBase ρ A B ∧
      ∀ ⦃S : C⦄ (e : S ⟶ T) (a : S ⟶ A.total) (b : S ⟶ B.total),
        Applies ρ (e ≫ w' ≫ expoMap ρ A B) a b ↔
          𝒩.le.Factors (lift (a ≫ A.stage) (e ≫ m)) ∧ Applies ρ (e ≫ w ≫ expoMap ρ A B) a b

variable (A B) in
theorem isRestriction_expo :
    IsRestriction (expoTotal ρ A B) (expoStage ρ A B) (expoBase ρ A B) (ExpoRes ρ A B) where
  comp S T e w w' m h := by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := h
    refine ⟨?_, ?_, ?_, fun S' d a b => ?_⟩
    · rw [Category.assoc]
      exact 𝒩.le_precomp h₁ e
    · rw [Category.assoc, h₂]
    · rw [Category.assoc, Category.assoc, h₃]
    · have k := h₄ (d ≫ e) a b
      simpa only [Category.assoc] using k
  ex T w m h := by
    have hw := expo_family ρ w
    obtain ⟨u, hu⟩ := exists_applies ρ (A := A) (B := B) m (w ≫ expoBase ρ A B)
      (fun S e a b => 𝒩.le.Factors (lift (a ≫ A.stage) (e ≫ m)) ∧
        Applies ρ (e ≫ w ≫ expoMap ρ A B) a b)
      (fun S S' d e a b hF => ⟨by
        rw [Category.assoc, Category.assoc]
        exact 𝒩.le_precomp hF.1 d, by
        rw [Category.assoc]
        exact hF.2.comp ρ d⟩)
      (fun S e a ha hb => by
        have hle : 𝒩.le.Factors (lift (a ≫ A.stage) (e ≫ w ≫ expoStage ρ A B)) :=
          𝒩.le_trans ha (𝒩.le_precomp h e)
        obtain ⟨b, hb'⟩ := (hw.defined_iff e a).mpr ⟨hle, hb⟩
        exact ⟨b, ha, hb'⟩)
      (fun S e a b b' hF hF' => hF.2.unique ρ hF'.2)
      (fun S e a b hF => ⟨hF.1, ((hw.defined_iff e a).mp ⟨b, hF.2⟩).2⟩)
    obtain ⟨w', h₁, h₂, h₃⟩ := exists_expo ρ (A := A) (B := B) (n := m)
      (x := w ≫ expoBase ρ A B) (u := u)
      ⟨fun S e a => ⟨fun ⟨b, hb⟩ =>
          ⟨((hu e a b).mp hb).1, ((hw.defined_iff e a).mp ⟨b, ((hu e a b).mp hb).2⟩).2⟩,
        fun ⟨ha, hb⟩ => by
          have hle : 𝒩.le.Factors (lift (a ≫ A.stage) (e ≫ w ≫ expoStage ρ A B)) :=
            𝒩.le_trans ha (𝒩.le_precomp h e)
          obtain ⟨b, hb'⟩ := (hw.defined_iff e a).mpr ⟨hle, hb⟩
          exact ⟨b, (hu e a b).mpr ⟨ha, hb'⟩⟩⟩,
        fun S e a b hb => hw.over e a b ((hu e a b).mp hb).2,
        fun S e a a' b b' hb hb' hr =>
          hw.natural e a a' b b' ((hu e a b).mp hb).2 ((hu e a' b').mp hb').2 hr⟩
    exact ⟨w', h, h₁, h₂, fun S e a b => by rw [h₃]; exact hu e a b⟩
  unique T w b c m h h' := expo_ext ρ (h.2.1.trans h'.2.1.symm) (h.2.2.1.trans h'.2.2.1.symm)
    fun S e a b => (h.2.2.2 e a b).trans (h'.2.2.2 e a b).symm
  le T w w' m h := h.1
  stage T w w' m h := h.2.1
  base T w w' m h := h.2.2.1
  refl T w := ⟨𝒩.le_refl _, rfl, rfl, fun S e a b =>
    ⟨fun h => ⟨(((expo_family ρ w).defined_iff e a).mp ⟨b, h⟩).1, h⟩, fun h => h.2⟩⟩
  trans T w w' w'' m k h h' := by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := h
    obtain ⟨h₁', h₂', h₃', h₄'⟩ := h'
    rw [h₂] at h₁'
    refine ⟨𝒩.le_trans h₁' h₁, h₂', h₃'.trans h₃, fun S e a b => ?_⟩
    rw [h₄' e a b, h₄ e a b]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, 𝒩.le_trans h.1 (𝒩.le_precomp h₁' e), h.2⟩⟩

variable (A B) in
/-- **The exponential `Bᴬ` of inverse diagrams over `X`.** -/
def expo : InverseDiagram 𝒩 X := ofRelation (isRestriction_expo ρ A B)

/-- `Val w a b` says that the family `w = (uₖ)_{k ≤ n}` has `uₖ(a) = b`, for `a` at stage `k`. -/
def Val (w : T ⟶ (expo ρ A B).total) (a : T ⟶ A.total) (b : T ⟶ B.total) : Prop :=
  Applies ρ (w ≫ expoMap ρ A B) a b

variable {w w' : T ⟶ (expo ρ A B).total} {a a' : T ⟶ A.total} {b b' : T ⟶ B.total}
variable {m : T ⟶ 𝒩.N}

theorem Val.comp (h : Val ρ w a b) (e : S ⟶ T) : Val ρ (e ≫ w) (e ≫ a) (e ≫ b) := by
  rw [Val, Category.assoc]
  exact Applies.comp ρ h e

theorem Val.unique (h : Val ρ w a b) (h' : Val ρ w a b') : b = b' := Applies.unique ρ h h'

theorem val_family (w : T ⟶ (expo ρ A B).total) : Family ρ (A := A) (B := B)
    (w ≫ (expo ρ A B).stage) (w ≫ (expo ρ A B).base) (w ≫ expoMap ρ A B) := expo_family ρ w

/-- A family at stage `n` over `x` has a component at every element at a stage `k ≤ n` over `x`. -/
theorem exists_val (h₁ : 𝒩.le.Factors (lift (a ≫ A.stage) (w ≫ (expo ρ A B).stage)))
    (h₂ : a ≫ A.base = w ≫ (expo ρ A B).base) : ∃ b, Val ρ w a b := by
  have k := ((val_family ρ w).defined_iff (𝟙 T) a).mpr
    (by rw [Category.id_comp, Category.id_comp]; exact ⟨h₁, h₂⟩)
  rwa [Category.id_comp] at k

theorem Val.dom (h : Val ρ w a b) : 𝒩.le.Factors (lift (a ≫ A.stage) (w ≫ (expo ρ A B).stage)) ∧
    a ≫ A.base = w ≫ (expo ρ A B).base := by
  have k := ((val_family ρ w).defined_iff (𝟙 T) a).mp ⟨b, by rw [Category.id_comp]; exact h⟩
  rwa [Category.id_comp, Category.id_comp] at k

theorem Val.over (h : Val ρ w a b) : b ≫ B.stage = a ≫ A.stage ∧ b ≫ B.base = a ≫ A.base :=
  (val_family ρ w).over (𝟙 T) a b (by rw [Category.id_comp]; exact h)

/-- The components commute with restriction: `uₖ(a|ₖ) = uⱼ(a)|ₖ`. -/
theorem Val.res (h : Val ρ w a b) (ha : A.Res a m a') :
    ∃ b', Val ρ w a' b' ∧ B.Res b m b' := by
  obtain ⟨b', hb'⟩ := exists_val ρ (w := w) (a := a')
    (by rw [ha.stage]; exact 𝒩.le_trans ha.le (Val.dom ρ h).1)
    (by rw [ha.base]; exact (Val.dom ρ h).2)
  refine ⟨b', hb', ?_⟩
  have k := (val_family ρ w).natural (𝟙 T) a a' b b' (by rw [Category.id_comp]; exact h)
    (by rw [Category.id_comp]; exact hb') (by rw [ha.stage]; exact ha)
  rwa [(Val.over ρ hb').1, ha.stage] at k

theorem val_ext (h₁ : w ≫ (expo ρ A B).stage = w' ≫ (expo ρ A B).stage)
    (h₂ : w ≫ (expo ρ A B).base = w' ≫ (expo ρ A B).base)
    (h₃ : ∀ ⦃S : C⦄ (e : S ⟶ T) (a : S ⟶ A.total) (b : S ⟶ B.total),
      Val ρ (e ≫ w) a b → Val ρ (e ≫ w') a b) : w = w' := by
  refine expo_ext ρ h₁ h₂ fun S e a b => ?_
  rw [← Category.assoc, ← Category.assoc]
  refine ⟨h₃ e a b, fun h => ?_⟩
  obtain ⟨hd₁, hd₂⟩ := Val.dom ρ (w := e ≫ w') h
  obtain ⟨b', hb'⟩ := exists_val ρ (w := e ≫ w) (a := a)
    (by rw [Category.assoc, h₁, ← Category.assoc]; exact hd₁)
    (by rw [Category.assoc, h₂, ← Category.assoc]; exact hd₂)
  rw [Val.unique ρ (w := e ≫ w') h (h₃ e a b' hb')]
  exact hb'

/-- **The elements of `Bᴬ` at stage `n` over `x` are the compatible finite families**
`(uₖ : Aₖ → Bₖ)_{k ≤ n}` over `x`, in every context. -/
theorem expo_existsUnique (n : T ⟶ 𝒩.N) (x : T ⟶ X)
    (F : ∀ ⦃S : C⦄, (S ⟶ T) → (S ⟶ A.total) → (S ⟶ B.total) → Prop)
    (hcomp : ∀ ⦃S S' : C⦄ (d : S' ⟶ S) {e : S ⟶ T} {a : S ⟶ A.total} {b : S ⟶ B.total},
      F e a b → F (d ≫ e) (d ≫ a) (d ≫ b))
    (hex : ∀ ⦃S : C⦄ (e : S ⟶ T) (a : S ⟶ A.total),
      𝒩.le.Factors (lift (a ≫ A.stage) (e ≫ n)) → a ≫ A.base = e ≫ x → ∃ b, F e a b)
    (hunique : ∀ ⦃S : C⦄ {e : S ⟶ T} {a : S ⟶ A.total} {b b' : S ⟶ B.total},
      F e a b → F e a b' → b = b')
    (hdom : ∀ ⦃S : C⦄ {e : S ⟶ T} {a : S ⟶ A.total} {b : S ⟶ B.total},
      F e a b → 𝒩.le.Factors (lift (a ≫ A.stage) (e ≫ n)) ∧ a ≫ A.base = e ≫ x)
    (hover : ∀ ⦃S : C⦄ {e : S ⟶ T} {a : S ⟶ A.total} {b : S ⟶ B.total},
      F e a b → b ≫ B.stage = a ≫ A.stage ∧ b ≫ B.base = a ≫ A.base)
    (hnatural : ∀ ⦃S : C⦄ {e : S ⟶ T} {a a' : S ⟶ A.total} {b b' : S ⟶ B.total} {m : S ⟶ 𝒩.N},
      F e a b → A.Res a m a' → F e a' b' → B.Res b m b') :
    ∃! w : T ⟶ (expo ρ A B).total, w ≫ (expo ρ A B).stage = n ∧ w ≫ (expo ρ A B).base = x ∧
      ∀ ⦃S : C⦄ (e : S ⟶ T) (a : S ⟶ A.total) (b : S ⟶ B.total),
        Val ρ (e ≫ w) a b ↔ F e a b := by
  obtain ⟨u, hu⟩ := exists_applies ρ n x F hcomp hex hunique hdom
  obtain ⟨w, h₁, h₂, h₃⟩ := exists_expo ρ (A := A) (B := B) (n := n) (x := x) (u := u)
    ⟨fun S e a => ⟨fun ⟨b, hb⟩ => hdom ((hu e a b).mp hb), fun ⟨ha, hb⟩ => by
        obtain ⟨b, hb'⟩ := hex e a ha hb
        exact ⟨b, (hu e a b).mpr hb'⟩⟩,
      fun S e a b hb => hover ((hu e a b).mp hb),
      fun S e a a' b b' hb hb' hr => by
        rw [(hover ((hu e a' b').mp hb')).1]
        exact hnatural ((hu e a b).mp hb) hr ((hu e a' b').mp hb')⟩
  have hw : ∀ ⦃S : C⦄ (e : S ⟶ T) (a : S ⟶ A.total) (b : S ⟶ B.total),
      Val ρ (e ≫ w) a b ↔ F e a b := by
    intro S e a b
    rw [Val, Category.assoc, h₃]
    exact hu e a b
  refine ⟨w, ⟨h₁, h₂, hw⟩, fun w' ⟨h₁', h₂', hw'⟩ => ?_⟩
  exact val_ext ρ (h₁'.trans h₁.symm) (h₂'.trans h₂.symm) fun S e a b h =>
    (hw e a b).mpr ((hw' e a b).mp h)

/-- **Restriction forgets the components above the new stage.** -/
theorem expo_res : (expo ρ A B).Res w m w' ↔
    𝒩.le.Factors (lift m (w ≫ (expo ρ A B).stage)) ∧ w' ≫ (expo ρ A B).stage = m ∧
      w' ≫ (expo ρ A B).base = w ≫ (expo ρ A B).base ∧
        ∀ ⦃S : C⦄ (e : S ⟶ T) (a : S ⟶ A.total) (b : S ⟶ B.total), Val ρ (e ≫ w') a b ↔
          𝒩.le.Factors (lift (a ≫ A.stage) (e ≫ m)) ∧ Val ρ (e ≫ w) a b := by
  refine (ofRelation_res (isRestriction_expo ρ A B) w m w').trans ?_
  simp only [Val, Category.assoc]
  exact Iff.rfl

theorem val_of_res (h : (expo ρ A B).Res w m w') (hv : Val ρ w' a b) : Val ρ w a b := by
  have k := ((expo_res ρ).mp h).2.2.2 (𝟙 T) a b
  simp only [Category.id_comp] at k
  exact (k.mp hv).2

/-! ### Evaluation -/

variable (A B) in
theorem exists_ev : ∃ b : (A ⊗ expo ρ A B).total ⟶ B.total,
    Val ρ (snd A (expo ρ A B)).arrow (fst A (expo ρ A B)).arrow b := by
  refine exists_val ρ ?_ ?_
  · rw [(fst A (expo ρ A B)).stage, (snd A (expo ρ A B)).stage]
    exact 𝒩.le_refl _
  · rw [(fst A (expo ρ A B)).base, (snd A (expo ρ A B)).base]

variable (A B) in
/-- The arrow of evaluation, `(a, (uₖ)_{k ≤ n}) ↦ uₙ(a)`. -/
def evArrow : (A ⊗ expo ρ A B).total ⟶ B.total := (exists_ev ρ A B).choose

theorem val_evArrow (p : T ⟶ (A ⊗ expo ρ A B).total) :
    Val ρ (p ≫ (snd A (expo ρ A B)).arrow) (p ≫ (fst A (expo ρ A B)).arrow)
      (p ≫ evArrow ρ A B) := Val.comp ρ (exists_ev ρ A B).choose_spec p

variable (A B) in
/-- **Evaluation** `A × Bᴬ → B`, which uses the component `uₙ` at stage `n`. -/
def ev : A ⊗ expo ρ A B ⟶ B where
  arrow := evArrow ρ A B
  stage := by
    have h := (Val.over ρ (exists_ev ρ A B).choose_spec).1
    rwa [(fst A (expo ρ A B)).stage] at h
  base := by
    have h := (Val.over ρ (exists_ev ρ A B).choose_spec).2
    rwa [(fst A (expo ρ A B)).base] at h
  natural T p p' m h := by
    obtain ⟨h₁, h₂⟩ := (prod_res _ _ _).mp h
    obtain ⟨b', hb', hr⟩ := Val.res ρ (val_evArrow ρ p) h₁
    rwa [hb'.unique ρ (val_of_res ρ h₂ (val_evArrow ρ p'))] at hr

/-- Evaluation at `(a, (uₖ)_{k ≤ n})` is `uₙ(a)`. -/
theorem val_ev (a : T ⟶ A.total) (w : T ⟶ (expo ρ A B).total) (hs hb) :
    Val ρ w a (pair a w hs hb ≫ (ev ρ A B).arrow) := by
  have h := val_evArrow ρ (pair a w hs hb)
  rwa [pair_fst, pair_snd] at h

end Expo

/-! ### Currying -/

section Curry

variable (f : A ⊗ Z ⟶ B)

/-- `uₖ(a) = f(a, z|ₖ)`, for `a` at stage `k` over the base point of `z`. -/
def CurryRel (z : T ⟶ Z.total) ⦃S : C⦄ (e : S ⟶ T) (a : S ⟶ A.total) (b : S ⟶ B.total) : Prop :=
  ∃ (z' : S ⟶ Z.total) (hs : a ≫ A.stage = z' ≫ Z.stage) (hb : a ≫ A.base = z' ≫ Z.base),
    Z.Res (e ≫ z) (a ≫ A.stage) z' ∧ b = pair a z' hs hb ≫ f.arrow

theorem exists_curry : ∃! w : Z.total ⟶ (expo ρ A B).total, w ≫ (expo ρ A B).stage = Z.stage ∧
    w ≫ (expo ρ A B).base = Z.base ∧
      ∀ ⦃S : C⦄ (e : S ⟶ Z.total) (a : S ⟶ A.total) (b : S ⟶ B.total),
        Val ρ (e ≫ w) a b ↔ CurryRel f (𝟙 Z.total) e a b := by
  refine expo_existsUnique ρ Z.stage Z.base (CurryRel f (𝟙 Z.total)) ?_ ?_ ?_ ?_ ?_ ?_
  · rintro S S' d e a b ⟨z', hs, hb, hr, rfl⟩
    refine ⟨d ≫ z', by rw [Category.assoc, hs, Category.assoc],
      by rw [Category.assoc, hb, Category.assoc], ?_, ?_⟩
    · rw [Category.assoc, Category.assoc]
      exact hr.comp d
    · rw [← Category.assoc, comp_pair]
  · intro S e a hle hb
    obtain ⟨z', hz'⟩ := exists_res (A := Z) (a := e ≫ 𝟙 Z.total) (m := a ≫ A.stage)
      (by rwa [Category.comp_id])
    refine ⟨_, z', hz'.stage.symm, ?_, hz', rfl⟩
    rw [hz'.base, Category.comp_id, hb]
  · rintro S e a b b' ⟨z₁, hs₁, hb₁, hr₁, rfl⟩ ⟨z₂, hs₂, hb₂, hr₂, rfl⟩
    obtain rfl := hr₁.unique hr₂
    rfl
  · rintro S e a b ⟨z', hs, hb, hr, rfl⟩
    have k := hr.le
    rw [Category.comp_id] at k
    refine ⟨k, ?_⟩
    rw [hb, hr.base, Category.comp_id]
  · rintro S e a b ⟨z', hs, hb, hr, rfl⟩
    exact ⟨by rw [stage_comp, pair_stage], by rw [base_comp, pair_base]⟩
  · rintro S e a a' b b' m ⟨z₁, hs₁, hb₁, hr₁, rfl⟩ ha ⟨z₂, hs₂, hb₂, hr₂, rfl⟩
    refine f.natural (res_pair ha ?_ _ _ _ _)
    rw [ha.stage] at hr₂
    exact hr₁.through ha.le hr₂

/-- The arrow of currying. -/
def curryArrow : Z.total ⟶ (expo ρ A B).total := (exists_curry ρ f).choose

theorem val_curryArrow (z : T ⟶ Z.total) (a : T ⟶ A.total) (b : T ⟶ B.total) :
    Val ρ (z ≫ curryArrow ρ f) a b ↔ CurryRel f z (𝟙 T) a b := by
  refine ((exists_curry ρ f).choose_spec.1.2.2 z a b).trans ?_
  simp only [CurryRel, Category.comp_id, Category.id_comp]

/-- **Currying** sends `z ∈ Zₙ` to the family `a ↦ f(a, z|ₖ)`, for `a ∈ Aₖ` and `k ≤ n`. -/
def curry : Z ⟶ expo ρ A B where
  arrow := curryArrow ρ f
  stage := (exists_curry ρ f).choose_spec.1.1
  base := (exists_curry ρ f).choose_spec.1.2.1
  natural T z z' m h := by
    have hs : curryArrow ρ f ≫ (expo ρ A B).stage = Z.stage := (exists_curry ρ f).choose_spec.1.1
    have hb : curryArrow ρ f ≫ (expo ρ A B).base = Z.base :=
      (exists_curry ρ f).choose_spec.1.2.1
    rw [expo_res]
    refine ⟨by rw [Category.assoc, hs]; exact h.le, by rw [Category.assoc, hs, h.stage],
      by rw [Category.assoc, hb, h.base, Category.assoc, hb], fun S e a b => ?_⟩
    rw [← Category.assoc, ← Category.assoc, val_curryArrow, val_curryArrow]
    constructor
    · rintro ⟨z₁, hs₁, hb₁, hr, rfl⟩
      rw [Category.id_comp] at hr
      have hle := hr.le
      rw [Category.assoc, h.stage] at hle
      refine ⟨hle, z₁, hs₁, hb₁, ?_, rfl⟩
      rw [Category.id_comp]
      exact (h.comp e).trans hr
    · rintro ⟨hle, z₁, hs₁, hb₁, hr, rfl⟩
      rw [Category.id_comp] at hr
      refine ⟨z₁, hs₁, hb₁, ?_, rfl⟩
      rw [Category.id_comp]
      exact (h.comp e).through hle hr

/-- The components of the curried family: `uₖ(a) = f(a, z|ₖ)`. -/
theorem val_curry {z z' : T ⟶ Z.total} {a : T ⟶ A.total} (hr : Z.Res z (a ≫ A.stage) z')
    (hb : a ≫ A.base = z ≫ Z.base) : Val ρ (z ≫ (curry ρ f).arrow) a
      (pair a z' hr.stage.symm (hb.trans hr.base.symm) ≫ f.arrow) :=
  (val_curryArrow ρ f z a _).mpr ⟨z', _, _, by rwa [Category.id_comp], rfl⟩

/-- **The `β`-equation.** -/
theorem curry_ev : (A ◁ curry ρ f) ≫ ev ρ A B = f := by
  apply hom_ext
  have h := val_evArrow ρ (A ◁ curry ρ f).arrow
  rw [← comp_arrow, ← comp_arrow, whiskerLeft_snd, whiskerLeft_fst, comp_arrow] at h
  have hr : Z.Res (snd A Z).arrow ((fst A Z).arrow ≫ A.stage) (snd A Z).arrow := by
    rw [(fst A Z).stage, ← (snd A Z).stage]
    exact Res.refl _
  refine (h.unique ρ (val_curry ρ f hr ?_)).trans ?_
  · rw [(fst A Z).base, (snd A Z).base]
  · refine (congrArg (· ≫ f.arrow) (prod_hom_ext (w' := 𝟙 _) ?_ ?_)).trans (Category.id_comp _)
    · rw [pair_fst, Category.id_comp]
    · rw [pair_snd, Category.id_comp]

variable {f} in
/-- **The `η`-equation**: currying is the only solution of the `β`-equation. -/
theorem eq_curry {g : Z ⟶ expo ρ A B} (hg : (A ◁ g) ≫ ev ρ A B = f) : g = curry ρ f := by
  apply hom_ext
  refine val_ext ρ (g.stage.trans (curry ρ f).stage.symm) (g.base.trans (curry ρ f).base.symm)
    fun S z a b hv => ?_
  obtain ⟨hd₁, hd₂⟩ := Val.dom ρ hv
  rw [stage_comp] at hd₁
  rw [base_comp] at hd₂
  obtain ⟨z', hz'⟩ := exists_res hd₁
  have h₁ := val_of_res ρ (g.natural hz') (val_ev ρ a (z' ≫ g.arrow)
    (by rw [stage_comp, hz'.stage]) (by rw [base_comp, hz'.base, hd₂]))
  rw [hv.unique ρ h₁]
  have e : pair a (z' ≫ g.arrow) (by rw [stage_comp, hz'.stage])
      (by rw [base_comp, hz'.base, hd₂]) ≫ (ev ρ A B).arrow =
      pair a z' hz'.stage.symm (hd₂.trans hz'.base.symm) ≫ f.arrow := by
    rw [← hg, comp_arrow, ← Category.assoc, pair_whiskerLeft]
  rw [e]
  exact val_curry ρ f hz' hd₂

/-- Currying is natural in `Z`. -/
theorem comp_curry {Z' : InverseDiagram 𝒩 X} (k : Z' ⟶ Z) (f : A ⊗ Z ⟶ B) :
    k ≫ curry ρ f = curry ρ ((A ◁ k) ≫ f) :=
  eq_curry ρ (by rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, curry_ev])

end Curry

/-! ### The universal property -/

/-- Maps `A × Z → B` are maps `Z → Bᴬ`. -/
def curryEquiv (A Z B : InverseDiagram 𝒩 X) : (A ⊗ Z ⟶ B) ≃ (Z ⟶ expo ρ A B) where
  toFun f := curry ρ f
  invFun g := (A ◁ g) ≫ ev ρ A B
  left_inv f := curry_ev ρ f
  right_inv _ := (eq_curry ρ rfl).symm

variable (X 𝒩) in
/-- **Inverse diagrams over `X` are cartesian closed**, with the finite-prefix exponentials. So the
temporal category has a higher-order language, in each slice. -/
@[instance_reducible] def monoidalClosed : MonoidalClosed (InverseDiagram 𝒩 X) where
  closed A :=
    { rightAdj := Adjunction.rightAdjointOfEquiv (F := tensorLeft A) (G_obj := expo ρ A)
        (fun Z B => curryEquiv ρ A Z B) (fun _ _ _ k g => (comp_curry ρ k g).symm)
      adj := Adjunction.adjunctionOfEquivRight _ _ }

/-! ## Guarded recursion in the higher-order language -/

section Fix

variable [HasFiniteCoproducts C]

variable (A) in
/-- **The guarded fixed-point operator** `fix : A^(▷A) → A`, the guarded fixed point of
evaluation. -/
def fix : expo ρ (later ρ A) A ⟶ A :=
  sharp ρ ((β_ (expo ρ (later ρ A) A) (later ρ A)).hom ≫ ev ρ (later ρ A) A)

/-- The term `x. t` of type `A^(▷A)`, for a term `z : Z, x : ▷A ⊢ t : A`. -/
def abstraction (t : Z ⊗ later ρ A ⟶ A) : Z ⟶ expo ρ (later ρ A) A :=
  curry ρ ((β_ (later ρ A) Z).hom ≫ t)

/-- The interpretation of `fix(x. t)`. -/
def fixTerm (t : Z ⊗ later ρ A ⟶ A) : Z ⟶ A := abstraction ρ t ≫ fix ρ A

/-- **`fix` computes the guarded fixed points**: `fix(x. t) = t♯`. -/
theorem sharp_eq_fix (t : Z ⊗ later ρ A ⟶ A) : fixTerm ρ t = sharp ρ t := by
  rw [fixTerm, fix, ← comp_sharp]
  congr 1
  rw [← Category.assoc, BraidedCategory.braiding_naturality_left, Category.assoc, abstraction,
    curry_ev, ← Category.assoc, SymmetricCategory.symmetry, Category.id_comp]

/-- **The typing rule and its equation**: `fix(x. t) = t[next(fix(x. t))/x]`. -/
theorem fix_rule (t : Z ⊗ later ρ A ⟶ A) :
    fixTerm ρ t = lift (𝟙 Z) (fixTerm ρ t ≫ next ρ A) ≫ t := by
  rw [sharp_eq_fix]
  exact (sharp_equation ρ t).symm

/-- The equation of the operator: `fix u = u(next(fix u))`. -/
theorem fix_equation : lift (fix ρ A ≫ next ρ A) (𝟙 _) ≫ ev ρ (later ρ A) A = fix ρ A := by
  have h := sharp_equation ρ ((β_ (expo ρ (later ρ A) A) (later ρ A)).hom ≫ ev ρ (later ρ A) A)
  rw [← Category.assoc, lift_braiding_hom] at h
  exact h

/-- Substitution in the context commutes with `fix`. -/
theorem comp_fixTerm {Z' : InverseDiagram 𝒩 X} (k : Z' ⟶ Z) (t : Z ⊗ later ρ A ⟶ A) :
    k ≫ fixTerm ρ t = fixTerm ρ ((k ▷ later ρ A) ≫ t) := by
  rw [sharp_eq_fix, sharp_eq_fix, comp_sharp]

end Fix

end InverseDiagram

end EffectiveDomainTheory
