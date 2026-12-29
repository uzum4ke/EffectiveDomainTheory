import EffectiveDomainTheory.Programs.PartialInterpretation
import EffectiveDomainTheory.PartialFunctions.Recursion.FiniteReturns

/-!
# Substitution and the strict `let` (§40)

> The environment in (40.3) consists of partial values; it does not execute every replacement in
> advance. Substituting a divergent term for an unused variable in the literal `0` still returns
> `0`. The strict term `let x = u in 0` instead has the domain of `u`. Its sequential law is Kleisli
> associativity.

Let `x` be a variable of sort `s₀`, let `t` be a term with variables in `W + x`, and let `u` be a
term of sort `s₀` with variables in `W`.

* **Substitution.** `StrictLet.subst u : t ↦ t[u/x]`. `StrictLet.peval_subst`: by (40.3), its value
  is the value of `t` where `x` has the partial value of `u`.
* **The strict `let`.** `StrictLet.sequence e b` evaluates `e` and passes the value to `b`.
  `StrictLet.letIn` is the value of `let x = u in t`: evaluate `u`, and then `t` where `x` has this
  value.
* `StrictLet.letIn_eq_subst`: on the extent of `u` the two values agree.
  `StrictLet.domainOf_letIn`: the extent of `let x = u in t` is the conjunction of the extents of
  `u` and of `t[u/x]`.
* **The literal `0`.** `StrictLet.lit_subst`, `StrictLet.domainOf_lit_subst`: `0[u/x] = 0` is
  total, for every `u`. `StrictLet.domainOf_lit_letIn`: `let x = u in 0` has the domain of `u`.
  `StrictLet.letIn_ne_subst`: so the two differ unless `u` is total.
* **A divergent term.** `StrictLet.lit_subst_divergent`: substituting it for `x` in `0` still
  returns `0`. `StrictLet.letIn_divergent`: `let x = u in t` diverges, for every `t`.
* **The sequential law**, `StrictLet.sequence_assoc`:
  `let y = (let x = u in t) in r = let x = u in (let y = t in r)`, with the unit laws
  `StrictLet.sequence_value` and `StrictLet.sequence_unit`. These are the Kleisli laws of `L` in a
  context.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v w₃

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open PartialMapClassifier (liftingFunctor bind bind_value)
open EffectiveTopos.Partiality hiding bind_value unit_bind bind_assoc bind_unit pairWith
  pairWith_value
open FiniteReturns (casesOn lift_inl_casesOn lift_inr_casesOn casesOn_ext)

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable {Ω : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}

namespace StrictLet

/-! ## Sequencing -/

section Sequencing

variable (D : IsDominance ρ σ) {L : ∀ A : C, PartialMapClassifier ρ σ A} {Γ X Y Z T : C}

/-- `let x = e in b`: evaluate `e` in the context `Γ`, and pass the value to `b`. -/
def sequence (e : Γ ⟶ (L X).obj) (b : Γ ⊗ X ⟶ (L Y).obj) : Γ ⟶ (L Y).obj :=
  PartialMapClassifier.pairWith L (𝟙 Γ) e ≫ bind D L b

/-- `let x = e in b` returns `y` exactly when `e` returns some `a` and `b(a)` returns `y`. -/
theorem sequence_iff (e : Γ ⟶ (L X).obj) (b : Γ ⊗ X ⟶ (L Y).obj) (γ : T ⟶ Γ) (y : T ⟶ Y) :
    γ ≫ sequence D e b = y ≫ (L Y).defined ↔
      ∃ a : T ⟶ X, γ ≫ e = a ≫ (L X).defined ∧ lift γ a ≫ b = y ≫ (L Y).defined := by
  rw [sequence, ← Category.assoc, bind_value]
  constructor
  · rintro ⟨z, hz, h⟩
    obtain ⟨h₁, h₂⟩ := (PartialMapClassifier.pairWith_value L _ _ _ _).mp hz
    rw [Category.comp_id] at h₁
    exact ⟨z ≫ snd _ _, h₂, by rw [h₁, ← comp_lift, lift_fst_snd, Category.comp_id, h]⟩
  · rintro ⟨a, ha, h⟩
    exact ⟨lift γ a, (PartialMapClassifier.pairWith_value L _ _ _ _).mpr
      ⟨by rw [Category.comp_id, lift_fst], by rw [lift_snd, ha]⟩, h⟩

/-- **The sequential law is Kleisli associativity**:
`let y = (let x = e in b) in r = let x = e in (let y = b in r)`, where `r` does not depend on
`x`. -/
theorem sequence_assoc (e : Γ ⟶ (L X).obj) (b : Γ ⊗ X ⟶ (L Y).obj) (r : Γ ⊗ Y ⟶ (L Z).obj) :
    sequence D (sequence D e b) r = sequence D e (sequence D b (fst Γ X ▷ Y ≫ r)) := by
  refine PartialMapClassifier.hom_ext _ fun γ z => ?_
  simp only [sequence_iff]
  constructor
  · rintro ⟨y, ⟨a, ha, hy⟩, hz⟩
    exact ⟨a, ha, y, hy, by rw [← Category.assoc, lift_whiskerRight, lift_fst, hz]⟩
  · rintro ⟨a, ha, y, hy, hz⟩
    exact ⟨y, ⟨a, ha, hy⟩, by rwa [← Category.assoc, lift_whiskerRight, lift_fst] at hz⟩

/-- `let x = a in b = b(a)`, for a value `a`. -/
theorem sequence_value (a : Γ ⟶ X) (b : Γ ⊗ X ⟶ (L Y).obj) :
    sequence D (a ≫ (L X).defined) b = lift (𝟙 Γ) a ≫ b := by
  refine PartialMapClassifier.hom_ext _ fun γ y => ?_
  rw [sequence_iff, ← Category.assoc γ (lift _ _), comp_lift, Category.comp_id]
  constructor
  · rintro ⟨a', ha, h⟩
    rw [← Category.assoc] at ha
    rwa [(cancel_mono _).mp ha]
  · exact fun h => ⟨γ ≫ a, by rw [Category.assoc], h⟩

/-- `let x = e in x = e`. -/
theorem sequence_unit (e : Γ ⟶ (L X).obj) : sequence D e (snd Γ X ≫ (L X).defined) = e := by
  refine PartialMapClassifier.hom_ext _ fun γ y => ?_
  rw [sequence_iff]
  constructor
  · rintro ⟨a, ha, h⟩
    rw [lift_snd_assoc] at h
    rw [ha, h]
  · exact fun h => ⟨y, h, by rw [lift_snd_assoc]⟩

/-- `let x = e in b` has the domain of `e`, when `b` is total. -/
theorem domainOf_sequence_total (e : Γ ⟶ (L X).obj) (b : Γ ⊗ X ⟶ Y) :
    domainOf L (sequence D e (b ≫ (L Y).defined)) = domainOf L e := by
  refine IndexedLogic.eq_of_holds fun T γ => ?_
  rw [factors_domainOf, factors_domainOf]
  constructor
  · rintro ⟨y, h⟩
    obtain ⟨a, ha, -⟩ := (sequence_iff D _ _ _ _).mp h
    exact ⟨a, ha⟩
  · rintro ⟨a, ha⟩
    exact ⟨lift γ a ≫ b, (sequence_iff D _ _ _ _).mpr ⟨a, ha, by rw [Category.assoc]⟩⟩

end Sequencing

/-! ## One more variable -/

section Terms

variable {I : Type} {R : Type w₃} {G : TreeSignature I R} {Lit : I → C}
variable [HasFiniteCoproducts C] {W Z : G.Srt → C} {s₀ : G.Srt} {Γ Δ T : C}

variable (C) in
open Classical in
/-- The family with one variable `x`, of sort `s₀`. -/
def single (s₀ s : G.Srt) : C := if s = s₀ then 𝟙_ C else ⊥_ C

omit [Regular C] in
theorem single_self : single C s₀ s₀ = 𝟙_ C := ite_eq_left rfl

/-- The variable `x`. -/
def single.mk : 𝟙_ C ⟶ single C s₀ s₀ := eqToHom single_self.symm

instance : IsIso (single.mk (C := C) (s₀ := s₀)) := inferInstanceAs (IsIso (eqToHom _))

omit [Regular C] in
theorem exists_isInitial {s : G.Srt} (h : s ≠ s₀) : Nonempty (IsInitial (single C s₀ s)) := by
  rw [single, ite_eq_right h]
  exact ⟨initialIsInitial⟩

variable (W s₀) in
/-- The variables `W + x`. -/
abbrev adjoin (s : G.Srt) : C := W s ⨿ single C s₀ s

variable (W s₀) in
/-- The new variable. -/
def newVar : 𝟙_ C ⟶ adjoin W s₀ s₀ := single.mk ≫ coprod.inr

variable [MonoidalClosed C]

omit [Regular C] in
theorem exists_extend (w : ∀ s, Γ ⊗ W s ⟶ Z s) (a : Γ ⟶ Z s₀) :
    ∃! f : ∀ s, Γ ⊗ adjoin W s₀ s ⟶ Z s,
      (∀ (s : G.Srt) ⦃T : C⦄ (γ : T ⟶ Γ) (y : T ⟶ W s),
        lift γ (y ≫ coprod.inl) ≫ f s = lift γ y ≫ w s) ∧
      ∀ ⦃T : C⦄ (γ : T ⟶ Γ), lift γ (toUnit T ≫ newVar W s₀) ≫ f s₀ = γ ≫ a := by
  classical
  have key : ∀ s, ∃ g : Γ ⊗ single C s₀ s ⟶ Z s, ∀ h : s = s₀,
      ∀ ⦃T : C⦄ (γ : T ⟶ Γ) (x : T ⟶ single C s₀ s),
        lift γ x ≫ g = γ ≫ a ≫ eqToHom (congrArg Z h).symm := by
    intro s
    by_cases h : s = s₀
    · exact ⟨fst _ _ ≫ a ≫ eqToHom (congrArg Z h).symm, fun _ T γ x => by rw [lift_fst_assoc]⟩
    · obtain ⟨i⟩ := exists_isInitial (C := C) h
      exact ⟨MonoidalClosed.uncurry (i.to _), fun h' => absurd h' h⟩
  choose g hg using key
  refine ⟨fun s => casesOn (w s) (g s), ⟨fun s T γ y => lift_inl_casesOn _ _ _ _, fun T γ => ?_⟩,
    fun f hf => funext fun s => ?_⟩
  · rw [newVar, ← Category.assoc, lift_inr_casesOn, hg s₀ rfl, eqToHom_refl, Category.comp_id]
  · refine casesOn_ext (fun T γ y => ?_) (fun T γ x => ?_)
    · rw [hf.1, lift_inl_casesOn]
    · rw [lift_inr_casesOn]
      by_cases h : s = s₀
      · subst h
        have hx : x = toUnit T ≫ single.mk := by
          rw [← cancel_mono (inv (single.mk (C := C) (s₀ := s))), Category.assoc,
            IsIso.hom_inv_id]
          exact toUnit_unique _ _
        rw [hg s rfl, eqToHom_refl, Category.comp_id, hx, Category.assoc]
        exact hf.2 γ
      · obtain ⟨i⟩ := exists_isInitial (C := C) h
        have e : Γ ◁ coprod.inr ≫ f s = g s := MonoidalClosed.curry_injective (i.hom_ext _ _)
        rw [← e, ← Category.assoc, lift_whiskerLeft]

/-- An assignment to the variables `W + x`, from an assignment `w` to `W` and a value `a` for
`x`. -/
def extend (w : ∀ s, Γ ⊗ W s ⟶ Z s) (a : Γ ⟶ Z s₀) : ∀ s, Γ ⊗ adjoin W s₀ s ⟶ Z s :=
  (exists_extend w a).choose

variable (w : ∀ s, Γ ⊗ W s ⟶ Z s) (a : Γ ⟶ Z s₀)

omit [Regular C] in
theorem lift_inl_extend (s : G.Srt) (γ : T ⟶ Γ) (y : T ⟶ W s) :
    lift γ (y ≫ coprod.inl) ≫ extend w a s = lift γ y ≫ w s :=
  (exists_extend w a).choose_spec.1.1 s γ y

omit [Regular C] in
theorem lift_newVar_extend (γ : T ⟶ Γ) :
    lift γ (toUnit T ≫ newVar W s₀) ≫ extend w a s₀ = γ ≫ a :=
  (exists_extend w a).choose_spec.1.2 γ

omit [Regular C] in
theorem eq_extend {f : ∀ s, Γ ⊗ adjoin W s₀ s ⟶ Z s}
    (h₁ : ∀ (s : G.Srt) ⦃T : C⦄ (γ : T ⟶ Γ) (y : T ⟶ W s),
      lift γ (y ≫ coprod.inl) ≫ f s = lift γ y ≫ w s)
    (h₂ : ∀ ⦃T : C⦄ (γ : T ⟶ Γ), lift γ (toUnit T ≫ newVar W s₀) ≫ f s₀ = γ ≫ a) :
    f = extend w a :=
  (exists_extend w a).choose_spec.2 f ⟨h₁, h₂⟩

omit [Regular C] in
/-- Change of the context. -/
theorem extend_reindex (h : Δ ⟶ Γ) : (fun s => h ▷ adjoin W s₀ s ≫ extend w a s) =
    extend (fun s => h ▷ W s ≫ w s) (h ≫ a) :=
  eq_extend _ _
    (fun s T γ y => by
      rw [← Category.assoc, lift_whiskerRight, lift_inl_extend, ← Category.assoc,
        lift_whiskerRight])
    fun T γ => by rw [← Category.assoc, lift_whiskerRight, lift_newVar_extend, Category.assoc]

/-! ## Substitution and the strict `let` -/

variable (D : IsDominance ρ σ) {L : ∀ A : C, PartialMapClassifier ρ σ A}
variable (𝒳 : PartialSemantics L G Lit) (𝒯 : TermAlgebra G Lit)

/-- **Substitution** `t ↦ t[u/x]`, for a term `u` with variables in `W`. -/
def subst (u : Γ ⟶ 𝒯.obj W s₀) (s : G.Srt) : Γ ⊗ 𝒯.obj (adjoin W s₀) s ⟶ 𝒯.obj W s :=
  𝒯.pbind (extend (fun s => snd Γ (W s) ≫ 𝒯.var W s) u) s

omit [Regular C] in
/-- `0[u/x] = 0`, for a literal `0` and every `u`. -/
theorem lit_subst (u : Γ ⟶ 𝒯.obj W s₀) (i : I) :
    (Γ ◁ 𝒯.lit (adjoin W s₀) i) ≫ subst 𝒯 u _ = snd _ _ ≫ 𝒯.lit W i :=
  𝒯.lit_pbind _ i

/-- The value of a term `u` with variables in `W`. -/
abbrev valueOf (e : ∀ s, Γ ⊗ W s ⟶ (L (𝒳.X s)).obj) (u : Γ ⟶ 𝒯.obj W s₀) :
    Γ ⟶ (L (𝒳.X s₀)).obj :=
  lift (𝟙 Γ) u ≫ 𝒳.peval D 𝒯 e s₀

/-- **The value of `t[u/x]`**, by (40.3): the value of `t`, where `x` has the partial value of `u`.
The term `u` is not executed in advance. -/
theorem peval_subst (e : ∀ s, Γ ⊗ W s ⟶ (L (𝒳.X s)).obj) (u : Γ ⟶ 𝒯.obj W s₀) (s : G.Srt) :
    lift (fst _ _) (subst 𝒯 u s) ≫ 𝒳.peval D 𝒯 e s =
      𝒳.peval D 𝒯 (extend e (valueOf D 𝒳 𝒯 e u)) s := by
  refine (𝒳.peval_pbind 𝒯 _ e s).trans (congrArg (fun f => 𝒳.peval D 𝒯 f s) ?_)
  refine eq_extend _ _ (fun s T γ y => ?_) (fun T γ => ?_)
  · rw [← Category.assoc, comp_lift, lift_fst, lift_inl_extend, lift_snd_assoc,
      ← lift_whiskerLeft, Category.assoc, 𝒳.var_peval]
  · rw [← Category.assoc, comp_lift, lift_fst, lift_newVar_extend, ← Category.assoc, comp_lift,
      Category.comp_id]

/-- The assignment in the body of `let x = u in t`: the variable `x` has a value `a`. -/
def bodyEnv (e : ∀ s, Γ ⊗ W s ⟶ (L (𝒳.X s)).obj) :
    ∀ s, (Γ ⊗ 𝒳.X s₀) ⊗ adjoin W s₀ s ⟶ (L (𝒳.X s)).obj :=
  extend (fun s => fst Γ (𝒳.X s₀) ▷ W s ≫ e s) (snd _ _ ≫ (L (𝒳.X s₀)).defined)

/-- **The value of `let x = u in t`**, where `u` has the partial value `a`: evaluate `u`, and then
`t` where `x` has the value of `u`. -/
def letIn (e : ∀ s, Γ ⊗ W s ⟶ (L (𝒳.X s)).obj) (a : Γ ⟶ (L (𝒳.X s₀)).obj) (s : G.Srt) :
    Γ ⊗ 𝒯.obj (adjoin W s₀) s ⟶ (L (𝒳.X s)).obj :=
  sequence D (fst _ _ ≫ a) (lift (lift (fst _ _ ≫ fst _ _) (snd _ _)) (fst _ _ ≫ snd _ _) ≫
    𝒳.peval D 𝒯 (bodyEnv 𝒳 e) s)

variable (e : ∀ s, Γ ⊗ W s ⟶ (L (𝒳.X s)).obj) (d : Γ ⟶ (L (𝒳.X s₀)).obj)

/-- Where `u` has the value `a`, the body of the `let` has the value of the substitution. -/
theorem body_eq {γ : T ⟶ Γ} {a : T ⟶ 𝒳.X s₀} (ha : γ ≫ d = a ≫ (L (𝒳.X s₀)).defined)
    (s : G.Srt) (t : T ⟶ 𝒯.obj (adjoin W s₀) s) :
    lift (lift γ a) t ≫ 𝒳.peval D 𝒯 (bodyEnv 𝒳 e) s =
      lift γ t ≫ 𝒳.peval D 𝒯 (extend e d) s := by
  have h₁ : lift (lift γ a) t = lift (𝟙 T) t ≫ (lift γ a ▷ _) := by
    rw [lift_whiskerRight, Category.id_comp]
  have h₂ : lift γ t = lift (𝟙 T) t ≫ (γ ▷ _) := by
    rw [lift_whiskerRight, Category.id_comp]
  rw [h₁, h₂, Category.assoc, Category.assoc, 𝒳.peval_reindex, 𝒳.peval_reindex]
  refine congrArg (fun f => lift (𝟙 T) t ≫ 𝒳.peval D 𝒯 f s) ?_
  rw [bodyEnv, extend_reindex, extend_reindex, lift_snd_assoc, ← ha]
  congr 1
  funext s
  rw [← Category.assoc, ← comp_whiskerRight, lift_fst]

theorem letIn_iff (s : G.Srt) (γ : T ⟶ Γ) (t : T ⟶ 𝒯.obj (adjoin W s₀) s) (y : T ⟶ 𝒳.X s) :
    lift γ t ≫ letIn D 𝒳 𝒯 e d s = y ≫ (L (𝒳.X s)).defined ↔
      (∃ a : T ⟶ 𝒳.X s₀, γ ≫ d = a ≫ (L (𝒳.X s₀)).defined) ∧
        lift γ t ≫ 𝒳.peval D 𝒯 (extend e d) s = y ≫ (L (𝒳.X s)).defined := by
  have h : ∀ a : T ⟶ 𝒳.X s₀, lift (lift γ t) a ≫
      lift (lift (fst _ _ ≫ fst _ _) (snd _ _)) (fst _ _ ≫ snd _ _) = lift (lift γ a) t := by
    intro a
    rw [comp_lift, comp_lift, lift_snd, lift_fst_assoc, lift_fst_assoc, lift_fst, lift_snd]
  rw [letIn, sequence_iff, ← Category.assoc, lift_fst]
  constructor
  · rintro ⟨a, ha, k⟩
    rw [← Category.assoc, h, body_eq D 𝒳 𝒯 e d ha] at k
    exact ⟨⟨a, ha⟩, k⟩
  · rintro ⟨⟨a, ha⟩, k⟩
    exact ⟨a, ha, by rw [← Category.assoc, h, body_eq D 𝒳 𝒯 e d ha, k]⟩

/-- **On the extent of `u` the strict `let` is the substitution.** -/
theorem letIn_eq_subst (s : G.Srt) {γ : T ⟶ Γ} (hγ : (domainOf L d).Factors γ)
    (t : T ⟶ 𝒯.obj (adjoin W s₀) s) :
    lift γ t ≫ letIn D 𝒳 𝒯 e d s = lift γ t ≫ 𝒳.peval D 𝒯 (extend e d) s := by
  refine PartialMapClassifier.hom_ext _ fun f y => ?_
  rw [← Category.assoc, ← Category.assoc, comp_lift, letIn_iff, and_iff_right]
  exact (factors_domainOf L d _).mp (IndexedLogic.holds_precomp hγ f)

/-- **The extent of `let x = u in t`** is the conjunction of the extents of `u` and of `t[u/x]`. -/
theorem domainOf_letIn (s : G.Srt) : domainOf L (letIn D 𝒳 𝒯 e d s) =
    IndexedLogic.pull (fst Γ _) (domainOf L d) ⊓
      domainOf L (𝒳.peval D 𝒯 (extend e d) s) := by
  refine IndexedLogic.eq_of_holds fun T z => ?_
  rw [IndexedLogic.holds_inf, IndexedLogic.holds_pull, factors_domainOf, factors_domainOf,
    factors_domainOf]
  have hz : z = lift (z ≫ fst _ _) (z ≫ snd _ _) := by rw [← comp_lift, lift_fst_snd,
    Category.comp_id]
  constructor
  · rintro ⟨y, h⟩
    rw [hz, letIn_iff] at h
    exact ⟨h.1, y, by rw [hz]; exact h.2⟩
  · rintro ⟨h, y, k⟩
    rw [hz] at k
    exact ⟨y, by rw [hz]; exact (letIn_iff D 𝒳 𝒯 e d s _ _ y).mpr ⟨h, k⟩⟩

/-! ### The literal `0` -/

variable {i : I} {z : Lit i ⟶ 𝒳.X (G.litSort i)}

/-- **`0[u/x]` returns `0`**, for every partial value of `u`. -/
theorem lit_peval_subst : (Γ ◁ 𝒯.lit (adjoin W s₀) i) ≫ 𝒳.peval D 𝒯 (extend e d) _ =
    snd _ _ ≫ 𝒳.lit i :=
  𝒳.lit_peval 𝒯 _ i

/-- So `0[u/x]` is total. -/
theorem domainOf_lit_subst (hz : 𝒳.lit i = z ≫ (L _).defined) :
    domainOf L ((Γ ◁ 𝒯.lit (adjoin W s₀) i) ≫ 𝒳.peval D 𝒯 (extend e d) _) = ⊤ := by
  refine IndexedLogic.eq_of_holds fun T n => ?_
  rw [lit_peval_subst, hz, factors_domainOf]
  exact iff_of_true ⟨n ≫ snd _ _ ≫ z, by simp only [Category.assoc]⟩ (IndexedLogic.holds_top _)

/-- **`let x = u in 0` has the domain of `u`.** -/
theorem domainOf_lit_letIn (hz : 𝒳.lit i = z ≫ (L _).defined) :
    domainOf L ((Γ ◁ 𝒯.lit (adjoin W s₀) i) ≫ letIn D 𝒳 𝒯 e d _) =
      IndexedLogic.pull (fst Γ _) (domainOf L d) := by
  refine IndexedLogic.eq_of_holds fun T n => ?_
  rw [IndexedLogic.holds_pull, factors_domainOf, factors_domainOf]
  have hn : n ≫ (Γ ◁ 𝒯.lit (adjoin W s₀) i) =
      lift (n ≫ fst _ _) (n ≫ snd _ _ ≫ 𝒯.lit (adjoin W s₀) i) :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
  have hv : lift (n ≫ fst _ _) (n ≫ snd _ _ ≫ 𝒯.lit (adjoin W s₀) i) ≫
      𝒳.peval D 𝒯 (extend e d) _ = (n ≫ snd _ _ ≫ z) ≫ (L _).defined := by
    rw [← hn, Category.assoc, lit_peval_subst, hz]
    simp only [Category.assoc]
  rw [← Category.assoc, hn]
  exact ⟨fun ⟨y, h⟩ => ((letIn_iff D 𝒳 𝒯 e d _ _ _ y).mp h).1,
    fun h => ⟨_, (letIn_iff D 𝒳 𝒯 e d _ _ _ _).mpr ⟨h, hv⟩⟩⟩

/-- **Substitution and the strict `let` differ at the literal `0`**, unless `u` is total. -/
theorem letIn_ne_subst (hz : 𝒳.lit i = z ≫ (L _).defined)
    (hd : IndexedLogic.pull (fst Γ (Lit i)) (domainOf L d) ≠ ⊤) :
    letIn D 𝒳 𝒯 e d (G.litSort i) ≠ 𝒳.peval D 𝒯 (extend e d) (G.litSort i) := fun h =>
  hd (by rw [← domainOf_lit_letIn D 𝒳 𝒯 e d hz, h, domainOf_lit_subst D 𝒳 𝒯 e d hz])

/-! ### A divergent term -/

open FiniteReturns (undefined undefined_value)

variable (hb : σ.Factors (Truth.bot ρ))

omit [HasFiniteCoproducts C] in
/-- The value of a variable `y` of `W`, as a term, is its assigned partial value. -/
theorem valueOf_var (y : Γ ⟶ W s₀) :
    valueOf D 𝒳 𝒯 e (y ≫ 𝒯.var W s₀) = lift (𝟙 Γ) y ≫ e s₀ := by
  rw [valueOf, ← lift_whiskerLeft, Category.assoc, 𝒳.var_peval]

/-- **Substituting a divergent term for `x` in the literal `0` still returns `0`.** -/
theorem lit_subst_divergent (hz : 𝒳.lit i = z ≫ (L _).defined) (γ : T ⟶ Γ) (n : T ⟶ Lit i) :
    lift γ (n ≫ 𝒯.lit (adjoin W s₀) i) ≫
      𝒳.peval D 𝒯 (extend e (toUnit Γ ≫ undefined L D hb (𝒳.X s₀))) _ =
        (n ≫ z) ≫ (L _).defined := by
  rw [← lift_whiskerLeft, Category.assoc, lit_peval_subst, lift_snd_assoc, hz, Category.assoc]

/-- **`let x = u in t` diverges when `u` does**, for every `t`. -/
theorem letIn_divergent (s : G.Srt) (γ : T ⟶ Γ) (t : T ⟶ 𝒯.obj (adjoin W s₀) s) :
    lift γ t ≫ letIn D 𝒳 𝒯 e (toUnit Γ ≫ undefined L D hb (𝒳.X s₀)) s =
      toUnit T ≫ undefined L D hb (𝒳.X s) := by
  refine PartialMapClassifier.hom_ext _ fun f y => ?_
  rw [← Category.assoc, ← Category.assoc, comp_lift, letIn_iff, undefined_value D hb]
  constructor
  · rintro ⟨⟨a, ha⟩, -⟩
    rw [← Category.assoc] at ha
    exact (undefined_value D hb _ a).mp ha
  · intro h
    obtain ⟨a⟩ := FiniteSums.exists_hom_of_degenerate h (𝒳.X s₀)
    refine ⟨⟨a, by rw [← Category.assoc]; exact (undefined_value D hb _ a).mpr h⟩, ?_⟩
    exact FiniteSums.eq_of_degenerate h _ _

/-- So the two differ, over a nondegenerate context. -/
theorem lit_values_ne (hz : 𝒳.lit i = z ≫ (L _).defined) (hT : ¬ Truth.Degenerate ρ T)
    (γ : T ⟶ Γ) (n : T ⟶ Lit i) :
    lift γ (n ≫ 𝒯.lit (adjoin W s₀) i) ≫
        𝒳.peval D 𝒯 (extend e (toUnit Γ ≫ undefined L D hb (𝒳.X s₀))) _ ≠
      lift γ (n ≫ 𝒯.lit (adjoin W s₀) i) ≫
        letIn D 𝒳 𝒯 e (toUnit Γ ≫ undefined L D hb (𝒳.X s₀)) _ := by
  rw [lit_subst_divergent D 𝒳 𝒯 e hb hz, letIn_divergent]
  exact fun h => hT ((undefined_value D hb _ _).mp h.symm)

end Terms

end StrictLet

end EffectiveDomainTheory
