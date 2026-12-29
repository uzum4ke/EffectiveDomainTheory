import EffectiveDomainTheory.DomainTheory.ObservationInformation
import EffectiveDomainTheory.PartialFunctions.HomObjects
import EffectiveDomainTheory.Semidecidability.Overtness

/-!
# The two-element chain and the semantic Sierpiński domain (§18, after Proposition 18.3)

The manuscript derives `O_D ≅ Alg(JΣ)(PtΣ D, Σ)` from three facts about the ordered
two-element chain `2`:

* the dominance `Σ` is a `JΣ`-algebra, with `aΣ(I) = χ_I(id_Σ)` (`Admitted.sigmaAlgebra`);
* it is also `JΣ 2`;
* the semantic Sierpiński domain `FΣ 2` has carrier `Ω`, and its effective points are `Σ`.

This file proves the last two. The ambient category has no coproducts in general, so `2` is
constructed inside `Ω`, as the decidable truth values `{p | p ∨ ¬p}` with the order of `Ω`.
Falsity and disjunction are impredicative, `⊥ = ∀r. r` and
`p ∨ ¬p = ∀r. (p ⇒ r) ⇒ (¬p ⇒ r) ⇒ r`. A generalized element of `2` is then `0` or `1` by
case analysis (`Two.cases`), with `0 = ⊥ ≤ 1 = ⊤` and `1 ≰ 0`.

* `Idl 2 ≅ Ω`, `I ↦ (1 ∈ I)`, with inverse `p ↦ {x | x ⇒ p}`. Every ideal contains `0`, and
  an ideal of `2` is determined by whether it contains `1`.
* `JΣ 2 ≅ Σ` as `JΣ`-algebras. The isomorphism is the algebra map extending the inclusion
  `2 ↪ Σ`, so it uses `⊥ ∈ Σ`. Its inverse sends `s` to `{x | x ⇒ s}`, which is admitted when
  `2` is `Σ`-overt, since `χ_I(u) = ∃x : 2 [I(x) ∧ u(x)]`. The finite-hit dominance contains
  `⊥` and is closed under binary joins (§3), which makes `2` overt.
* `PtΣ(FΣ 2) ≅ JΣ 2 ≅ Σ` (Theorem 18.1), over the inclusions into `Idl 2 ≅ Ω`.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality IndexedLogic InternalLogic Points ObservedPreorder

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω Γ S T : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}

/-! ## Falsity and decidable truth values -/

namespace Truth

variable (ρ)

/-- A context is degenerate when every truth value holds in it. -/
def Degenerate (T : C) : Prop := ∀ ⦃S : C⦄ (_ : S ⟶ T) (r : S ⟶ Ω), Holds ρ r

variable {ρ}

theorem Degenerate.factors (h : Degenerate ρ T) (P : Subobject Γ) (e : T ⟶ Γ) : P.Factors e :=
  (holds_name ρ P e).mp (h (𝟙 T) _)

omit [CartesianMonoidalCategory C] [MonoidalClosed C] in
theorem Degenerate.comp (h : Degenerate ρ T) (e : S ⟶ T) : Degenerate ρ S :=
  fun _ d r => h (d ≫ e) r

variable (ρ)

/-- Falsity `∀r : Ω. r`, as a predicate in context `Γ`. -/
def falsum (Γ : C) : Subobject Γ := forallOn ρ Ω (pull (fst Ω Γ) (value ρ))

theorem holds_falsum (x : T ⟶ Γ) : (falsum ρ Γ).Factors x ↔ Degenerate ρ T := by
  rw [falsum, holds_forallOn]
  simp only [holds_pull, lift_fst]
  rfl

/-- The truth value `⊥`. -/
def bot : 𝟙_ C ⟶ Ω := name ρ (falsum ρ (𝟙_ C))

variable {ρ}

theorem holds_bot (e : T ⟶ 𝟙_ C) : Holds ρ (e ≫ bot ρ) ↔ Degenerate ρ T := by
  rw [bot, holds_name, holds_falsum]

/-- A truth value that holds is `⊤`. -/
theorem eq_top_of_holds {a : T ⟶ Ω} (h : Holds ρ a) : a = toUnit T ≫ top ρ :=
  ext (ρ := ρ) fun _ e => ⟨fun _ => by rw [← Category.assoc]; exact holds_top _,
    fun _ => holds_precomp h e⟩

/-- A refuted truth value is `⊥`. -/
theorem eq_bot_of_not {a : T ⟶ Ω}
    (h : ∀ ⦃S : C⦄ (e : S ⟶ T), Holds ρ (e ≫ a) → Degenerate ρ S) : a = toUnit T ≫ bot ρ :=
  ext (ρ := ρ) fun _ e => ⟨fun ha => by rw [← Category.assoc, holds_bot]; exact h e ha,
    fun hb => by
      rw [← Category.assoc, holds_bot] at hb
      exact hb.factors (value ρ) _⟩

variable (ρ)

/-- The body `(p ⇒ r) ⇒ ((p ⇒ ⊥) ⇒ r) ⇒ r` of `p ∨ ¬p`, in the variables `(r, p)`. -/
private def decidableBody : Subobject (Ω ⊗ Ω) :=
  implies ρ (implies ρ (pull (snd Ω Ω) (value ρ)) (pull (fst Ω Ω) (value ρ)))
    (implies ρ (implies ρ (implies ρ (pull (snd Ω Ω) (value ρ)) (falsum ρ _))
      (pull (fst Ω Ω) (value ρ))) (pull (fst Ω Ω) (value ρ)))

/-- The decidable truth values `{p : Ω | p ∨ ¬p}`. -/
def decidable : Subobject Ω := forallOn ρ Ω (decidableBody ρ)

variable {ρ}

private theorem holds_decidableBody (r p : T ⟶ Ω) :
    (decidableBody ρ).Factors (lift r p) ↔ ∀ ⦃S : C⦄ (e : S ⟶ T),
      (∀ ⦃S' : C⦄ (d : S' ⟶ S), Holds ρ (d ≫ e ≫ p) → Holds ρ (d ≫ e ≫ r)) →
        ∀ ⦃S' : C⦄ (d : S' ⟶ S),
          (∀ ⦃S'' : C⦄ (d' : S'' ⟶ S'), (∀ ⦃V : C⦄ (d'' : V ⟶ S''),
            Holds ρ (d'' ≫ d' ≫ d ≫ e ≫ p) → Degenerate ρ V) → Holds ρ (d' ≫ d ≫ e ≫ r)) →
          Holds ρ (d ≫ e ≫ r) := by
  simp only [decidableBody, holds_implies, holds_pull, holds_falsum, comp_lift, lift_fst,
    lift_snd]

/-- Elimination of `p ∨ ¬p` into a truth value `r`. -/
theorem decidable_elim {p : T ⟶ Ω} (hp : (decidable ρ).Factors p) (r : T ⟶ Ω)
    (h1 : ∀ ⦃S : C⦄ (e : S ⟶ T), Holds ρ (e ≫ p) → Holds ρ (e ≫ r))
    (h0 : ∀ ⦃S : C⦄ (e : S ⟶ T),
      (∀ ⦃S' : C⦄ (d : S' ⟶ S), Holds ρ (d ≫ e ≫ p) → Degenerate ρ S') → Holds ρ (e ≫ r)) :
    Holds ρ r := by
  have h := (holds_forallOn ρ _ _).mp hp (𝟙 T) r
  rw [holds_decidableBody] at h
  have k := h (𝟙 T) (fun _ d hd => ?_) (𝟙 T) (fun _ d' hd' => ?_)
  · simpa only [Category.id_comp] using k
  · simp only [Category.id_comp] at hd ⊢
    exact h1 d hd
  · simp only [Category.id_comp] at hd' ⊢
    exact h0 d' hd'

/-- `p ∨ ¬p`, as elimination into an arbitrary truth value. -/
theorem holds_decidable (p : T ⟶ Ω) :
    (decidable ρ).Factors p ↔ ∀ ⦃S : C⦄ (e : S ⟶ T) (r : S ⟶ Ω),
      (∀ ⦃S' : C⦄ (d : S' ⟶ S), Holds ρ (d ≫ e ≫ p) → Holds ρ (d ≫ r)) →
      (∀ ⦃S' : C⦄ (d : S' ⟶ S),
        (∀ ⦃V : C⦄ (d' : V ⟶ S'), Holds ρ (d' ≫ d ≫ e ≫ p) → Degenerate ρ V) →
          Holds ρ (d ≫ r)) →
      Holds ρ r := by
  constructor
  · intro hp S e r h1 h0
    exact decidable_elim (holds_precomp hp e) r h1 h0
  · intro h
    apply (holds_forallOn ρ _ _).mpr
    intro S e r
    rw [holds_decidableBody]
    intro S₁ e₁ h1 S₂ d h0
    have k := h (d ≫ e₁ ≫ e) (d ≫ e₁ ≫ r)
      (fun S' d' hd' => by
        have := h1 (d' ≫ d) (by simpa only [Category.assoc] using hd')
        simpa only [Category.assoc] using this)
      (fun S' d' hd' => by
        have := h0 d' (fun V d'' hd'' => hd' d'' (by simpa only [Category.assoc] using hd''))
        simpa only [Category.assoc] using this)
    simpa only [Category.assoc] using k

theorem decidable_top : (decidable ρ).Factors (top ρ) := by
  apply (holds_forallOn ρ _ _).mpr
  intro S e r
  rw [holds_decidableBody]
  intro S₁ e₁ h1 S₂ d _
  exact h1 d (by rw [← Category.assoc, ← Category.assoc]; exact holds_top _)

theorem decidable_bot : (decidable ρ).Factors (bot ρ) := by
  apply (holds_forallOn ρ _ _).mpr
  intro S e r
  rw [holds_decidableBody]
  intro S₁ e₁ _ S₂ d h0
  have k := h0 (𝟙 S₂) (fun V d'' hd'' => by
    rwa [← Category.assoc, ← Category.assoc, ← Category.assoc, ← Category.assoc,
      holds_bot] at hd'')
  simpa only [Category.id_comp] using k

end Truth

/-! ## The ordered two-element chain -/

namespace Two

variable (ρ)

/-- The ordered two-element chain `2`: the decidable truth values, ordered as in `Ω`. -/
abbrev obj : OmegaCat ρ := (Truth.obj ρ).induced (Truth.decidable ρ).arrow

/-- The bottom `0 = ⊥` of `2`. -/
def zero : 𝟙_ C ⟶ (obj ρ).carrier := (Truth.decidable ρ).factorThru _ Truth.decidable_bot

/-- The top `1 = ⊤` of `2`. -/
def one : 𝟙_ C ⟶ (obj ρ).carrier := (Truth.decidable ρ).factorThru _ Truth.decidable_top

variable {ρ}

@[reassoc (attr := simp)] theorem zero_arrow :
    zero ρ ≫ (Truth.decidable ρ).arrow = Truth.bot ρ :=
  Subobject.factorThru_arrow _ _ _

@[reassoc (attr := simp)] theorem one_arrow : one ρ ≫ (Truth.decidable ρ).arrow = Truth.top ρ :=
  Subobject.factorThru_arrow _ _ _

theorem holds_zero (e : T ⟶ 𝟙_ C) :
    Truth.Holds ρ (e ≫ zero ρ ≫ (Truth.decidable ρ).arrow) ↔ Truth.Degenerate ρ T := by
  rw [zero_arrow, Truth.holds_bot]

theorem holds_one (e : T ⟶ 𝟙_ C) : Truth.Holds ρ (e ≫ one ρ ≫ (Truth.decidable ρ).arrow) := by
  rw [one_arrow]
  exact Truth.holds_top e

theorem relates_iff (x y : T ⟶ (obj ρ).carrier) :
    (obj ρ).relates x y ↔ ∀ ⦃S : C⦄ (e : S ⟶ T),
      Truth.Holds ρ (e ≫ x ≫ (Truth.decidable ρ).arrow) →
        Truth.Holds ρ (e ≫ y ≫ (Truth.decidable ρ).arrow) := by
  rw [OmegaCat.induced_relates, Truth.relates_iff]

theorem zero_le (x : T ⟶ (obj ρ).carrier) : (obj ρ).relates (toUnit T ≫ zero ρ) x :=
  (relates_iff _ _).mpr fun _ e h => by
    simp only [Category.assoc] at h
    rw [comp_toUnit_assoc, holds_zero] at h
    exact h.factors (Truth.value ρ) _

theorem le_one (x : T ⟶ (obj ρ).carrier) : (obj ρ).relates x (toUnit T ≫ one ρ) :=
  (relates_iff _ _).mpr fun _ e _ => by
    simp only [Category.assoc]
    rw [comp_toUnit_assoc]
    exact holds_one _

/-- `1 ≰ 0`: `1 ≤ 0` holds only in a degenerate context. -/
theorem degenerate_of_one_le_zero (h : (obj ρ).relates (toUnit T ≫ one ρ) (toUnit T ≫ zero ρ)) :
    Truth.Degenerate ρ T := by
  have k := (relates_iff _ _).mp h (𝟙 T) (by
    simpa only [Category.id_comp, Category.assoc] using holds_one (ρ := ρ) (toUnit T))
  simp only [Category.id_comp, Category.assoc] at k
  rwa [holds_zero] at k

theorem eq_one_of_holds {x : T ⟶ (obj ρ).carrier}
    (h : Truth.Holds ρ (x ≫ (Truth.decidable ρ).arrow)) : x = toUnit T ≫ one ρ := by
  apply (cancel_mono (Truth.decidable ρ).arrow).mp
  rw [Category.assoc, one_arrow]
  exact Truth.eq_top_of_holds h

theorem eq_zero_of_not {x : T ⟶ (obj ρ).carrier}
    (h : ∀ ⦃S : C⦄ (e : S ⟶ T), Truth.Holds ρ (e ≫ x ≫ (Truth.decidable ρ).arrow) →
      Truth.Degenerate ρ S) : x = toUnit T ≫ zero ρ := by
  apply (cancel_mono (Truth.decidable ρ).arrow).mp
  rw [Category.assoc, zero_arrow]
  exact Truth.eq_bot_of_not h

/-- **Case analysis on `2`:** a predicate that holds where `x = 1` and where `x = 0` holds. -/
theorem cases (x : T ⟶ (obj ρ).carrier) (Q : Subobject T)
    (h1 : ∀ ⦃S : C⦄ (e : S ⟶ T), e ≫ x = toUnit S ≫ one ρ → Q.Factors e)
    (h0 : ∀ ⦃S : C⦄ (e : S ⟶ T), e ≫ x = toUnit S ≫ zero ρ → Q.Factors e) :
    Q.Factors (𝟙 T) := by
  have hx : (Truth.decidable ρ).Factors (x ≫ (Truth.decidable ρ).arrow) :=
    Subobject.factors_comp_arrow x
  have k := Truth.decidable_elim hx (Truth.name ρ Q)
    (fun S e he => (Truth.holds_name ρ Q e).mpr (h1 e (eq_one_of_holds (by
      simpa only [Category.assoc] using he))))
    (fun S e he => (Truth.holds_name ρ Q e).mpr (h0 e (eq_zero_of_not fun _ d hd =>
      he d (by simpa only [Category.assoc] using hd))))
  exact (Truth.holds_name ρ Q (𝟙 T)).mp (by simpa only [Category.id_comp] using k)

/-- Case analysis on `2` for an existential conclusion. -/
theorem cases_exists {X : C} (x : T ⟶ (obj ρ).carrier) (F : Subobject (X ⊗ T))
    (h1 : ∀ ⦃S : C⦄ (e : S ⟶ T), e ≫ x = toUnit S ≫ one ρ →
      Locally S (fun _ d => ∃ a, F.Factors (lift a (d ≫ e))))
    (h0 : ∀ ⦃S : C⦄ (e : S ⟶ T), e ≫ x = toUnit S ≫ zero ρ →
      Locally S (fun _ d => ∃ a, F.Factors (lift a (d ≫ e)))) :
    Locally T (fun _ d => ∃ a, F.Factors (lift a d)) := by
  have k := cases x (existsOn X F) (fun _ e he => (holds_existsOn F e).mpr (h1 e he))
    (fun _ e he => (holds_existsOn F e).mpr (h0 e he))
  simpa only [Category.comp_id] using (holds_existsOn F (𝟙 T)).mp k

/-! ## Ideals of `2` -/

/-- Every ideal of `2` contains `0`. -/
theorem zero_mem (I : T ⟶ (Ideal.obj (obj ρ)).carrier) :
    Ideal.Mem (obj ρ) (toUnit T ≫ zero ρ) I := by
  obtain ⟨S, e, he, a, ha⟩ := Ideal.inhabited _ I
  have := he
  apply Ideal.mem_reflect _ e
  rw [comp_toUnit_assoc]
  exact Ideal.lower _ (zero_le a) ha

private theorem factors_memPull (a : T ⟶ (obj ρ).carrier) (J : T ⟶ (Ideal.obj (obj ρ)).carrier)
    (d : S ⟶ T) :
    (pull (lift a J) (Ideal.family (obj ρ))).Factors d ↔ Ideal.Mem (obj ρ) (d ≫ a) (d ≫ J) := by
  rw [holds_pull, comp_lift]

/-- An ideal of `2` is determined by whether it contains `1`. -/
theorem ideal_relates {I K : T ⟶ (Ideal.obj (obj ρ)).carrier}
    (h : ∀ ⦃S : C⦄ (e : S ⟶ T), Ideal.Mem (obj ρ) (toUnit S ≫ one ρ) (e ≫ I) →
      Ideal.Mem (obj ρ) (toUnit S ≫ one ρ) (e ≫ K)) :
    (Ideal.obj (obj ρ)).relates I K := by
  apply (Ideal.relates_iff _ I K).mpr
  intro S e a ha
  have k := cases a (pull (lift a (e ≫ K)) (Ideal.family (obj ρ)))
    (fun S' d hd => by
      rw [factors_memPull, hd, ← Category.assoc]
      apply h
      have hr := Ideal.mem_reindex _ ha d
      rwa [hd, ← Category.assoc] at hr)
    (fun S' d hd => by
      rw [factors_memPull, hd]
      exact zero_mem _)
  rw [factors_memPull] at k
  simpa only [Category.id_comp] using k

/-! ## The carrier of `FΣ 2`: `Idl 2 ≅ Ω` -/

variable (ρ) in
/-- `{I | 1 ∈ I}`. -/
def oneMem : Subobject (Ideal.obj (obj ρ)).carrier :=
  pull (lift (toUnit _ ≫ one ρ) (𝟙 _)) (Ideal.family (obj ρ))

theorem factors_oneMem (I : T ⟶ (Ideal.obj (obj ρ)).carrier) :
    (oneMem ρ).Factors I ↔ Ideal.Mem (obj ρ) (toUnit T ≫ one ρ) I := by
  rw [oneMem, holds_pull, comp_lift, comp_toUnit_assoc, Category.comp_id]

variable (ρ) in
/-- `Idl 2 → Ω`, `I ↦ (1 ∈ I)`. -/
def idealToTruth : Ideal.obj (obj ρ) ⟶ Truth.obj ρ :=
  OmegaFunctor.ofArrow (Truth.name ρ (oneMem ρ)) (by
    intro T I K h
    apply (Truth.relates_iff ρ _ _).mpr
    intro S e hI
    rw [← Category.assoc, Truth.holds_name, factors_oneMem] at hI ⊢
    exact Ideal.mem_mono ((Ideal.obj (obj ρ)).reindex e h) hI)

theorem holds_idealToTruth (I : T ⟶ (Ideal.obj (obj ρ)).carrier) :
    Truth.Holds ρ (I ≫ (idealToTruth ρ).arrow) ↔ Ideal.Mem (obj ρ) (toUnit T ≫ one ρ) I := by
  rw [← factors_oneMem]
  exact Truth.holds_name ρ _ I

variable (ρ) in
/-- `{(x, p) | x ⇒ p}`. -/
private def belowFamily : Subobject ((obj ρ).carrier ⊗ Ω) :=
  implies ρ (pull (fst _ _ ≫ (Truth.decidable ρ).arrow) (Truth.value ρ))
    (pull (snd _ _) (Truth.value ρ))

private theorem holds_belowFamily (a : T ⟶ (obj ρ).carrier) (p : T ⟶ Ω) :
    Family.Holds (belowFamily ρ) a p ↔ ∀ ⦃S : C⦄ (e : S ⟶ T),
      Truth.Holds ρ (e ≫ a ≫ (Truth.decidable ρ).arrow) → Truth.Holds ρ (e ≫ p) := by
  change (belowFamily ρ).Factors (lift a p) ↔ _
  simp only [belowFamily, holds_implies, holds_pull, Category.assoc, lift_fst_assoc, lift_snd]

/-- `{z | z ∈ F(j), a ≤ z, b ≤ z}`, a common upper bound in `F(j)`. -/
private def boundFamily (j : T ⟶ Ω) (a b : T ⟶ (obj ρ).carrier) :
    Subobject ((obj ρ).carrier ⊗ T) :=
  pull (lift (fst _ _) (snd _ _ ≫ j)) (belowFamily ρ) ⊓
    (pull (lift (snd _ _ ≫ a) (fst _ _)) (obj ρ).matrix ⊓
      pull (lift (snd _ _ ≫ b) (fst _ _)) (obj ρ).matrix)

private theorem factors_bound (j : T ⟶ Ω) (a b : T ⟶ (obj ρ).carrier) (z : S ⟶ (obj ρ).carrier)
    (d : S ⟶ T) :
    (boundFamily j a b).Factors (lift z d) ↔
      Family.Holds (belowFamily ρ) z (d ≫ j) ∧ (obj ρ).relates (d ≫ a) z ∧
        (obj ρ).relates (d ≫ b) z := by
  simp only [boundFamily, holds_inf, holds_pull, comp_lift, lift_fst, lift_snd_assoc]

private theorem isIdeal_belowFamily : Ideal.IsIdeal (obj ρ) (belowFamily ρ) where
  lower := by
    intro T j a b h hb
    exact (holds_belowFamily _ _).mpr fun S e ha =>
      (holds_belowFamily _ _).mp hb e ((relates_iff _ _).mp h e ha)
  inhabited := by
    intro T j
    refine Locally.here ⟨toUnit T ≫ zero ρ, (holds_belowFamily _ _).mpr fun S e h => ?_⟩
    simp only [Category.assoc] at h
    rw [comp_toUnit_assoc, holds_zero] at h
    exact h.factors (Truth.value ρ) _
  directed := by
    intro T j a b ha hb
    have k := cases_exists a (boundFamily j a b) (fun S e he => Locally.here ⟨e ≫ a, ?_⟩)
      (fun S e he => Locally.here ⟨e ≫ b, ?_⟩)
    · exact k.map fun V d ⟨z, hz⟩ => ⟨z, (factors_bound j a b z d).mp hz⟩
    · rw [Category.id_comp, factors_bound]
      exact ⟨Family.reindex e ha, (obj ρ).refl _, by rw [he]; exact le_one _⟩
    · rw [Category.id_comp, factors_bound]
      exact ⟨Family.reindex e hb, by rw [he]; exact zero_le _, (obj ρ).refl _⟩

variable (ρ) in
/-- `Ω → Idl 2`, `p ↦ {x | x ⇒ p}`. -/
def truthToIdeal : Ω ⟶ (Ideal.obj (obj ρ)).carrier :=
  Ideal.encode (obj ρ) (belowFamily ρ) isIdeal_belowFamily

theorem mem_truthToIdeal (a : T ⟶ (obj ρ).carrier) (p : T ⟶ Ω) :
    Ideal.Mem (obj ρ) a (p ≫ truthToIdeal ρ) ↔ ∀ ⦃S : C⦄ (e : S ⟶ T),
      Truth.Holds ρ (e ≫ a ≫ (Truth.decidable ρ).arrow) → Truth.Holds ρ (e ≫ p) := by
  rw [truthToIdeal, Ideal.mem_encode, holds_belowFamily]

theorem one_mem_truthToIdeal (p : T ⟶ Ω) :
    Ideal.Mem (obj ρ) (toUnit T ≫ one ρ) (p ≫ truthToIdeal ρ) ↔ Truth.Holds ρ p := by
  rw [mem_truthToIdeal]
  constructor
  · intro h
    simpa only [Category.id_comp] using h (𝟙 T) (by
      simpa only [Category.id_comp, Category.assoc] using holds_one (ρ := ρ) (toUnit T))
  · intro h S d _
    exact holds_precomp h d

variable (ρ) in
/-- **The carrier of `FΣ 2` is `Ω`:** `Idl 2 ≅ Ω`, `I ↦ (1 ∈ I)`. -/
def idealIso : Ideal.obj (obj ρ) ≅ Truth.obj ρ :=
  OmegaCat.isoOfSection (idealToTruth ρ) (Ideal.separated _) (truthToIdeal ρ)
    (Truth.ext (ρ := ρ) fun S e => by
      rw [Category.comp_id, ← Category.assoc, holds_idealToTruth, one_mem_truthToIdeal])
    (fun T I K h => ideal_relates fun S e hI => by
      rw [← holds_idealToTruth] at hI ⊢
      have k := (Truth.relates_iff ρ _ _).mp h e
      simpa only [Category.assoc] using k (by simpa only [Category.assoc] using hI))

@[simp] theorem idealIso_hom : (idealIso ρ).hom = idealToTruth ρ := rfl

/-! ## `Σ ≅ JΣ 2` -/

omit [MonoidalClosed C] in
theorem sigma_factors_top (hD : IsDominance ρ σ) : σ.Factors (Truth.top ρ) := by
  obtain ⟨f, hf⟩ := (admissible_iff_factor ..).mp (hD.total (𝟙_ C))
  exact (Subobject.factors_iff _ _).mpr ⟨f, hf⟩

/-- `2 ⊆ Σ` when `⊥ ∈ Σ`. -/
theorem sigma_factors_decidable (hD : IsDominance ρ σ) (hbot : σ.Factors (Truth.bot ρ)) :
    σ.Factors (Truth.decidable ρ).arrow := by
  have k := cases (𝟙 (obj ρ).carrier) (pull (Truth.decidable ρ).arrow σ)
    (fun S e he => by
      rw [Category.comp_id] at he
      rw [holds_pull, he, Category.assoc, one_arrow]
      exact holds_precomp (sigma_factors_top hD) _)
    (fun S e he => by
      rw [Category.comp_id] at he
      rw [holds_pull, he, Category.assoc, zero_arrow]
      exact holds_precomp hbot _)
  rw [holds_pull, Category.id_comp] at k
  exact k

/-- The inclusion `2 ↪ Σ`. -/
def toSigma (hD : IsDominance ρ σ) (hbot : σ.Factors (Truth.bot ρ)) :
    obj ρ ⟶ SemidecidableUpper.sigma ρ σ :=
  OmegaFunctor.ofArrow (σ.factorThru _ (sigma_factors_decidable hD hbot)) (by
    intro T x y h
    rw [OmegaCat.induced_relates, Category.assoc, Category.assoc, Subobject.factorThru_arrow]
    exact (OmegaCat.induced_relates _ _ _ _).mp h)

@[reassoc (attr := simp)] theorem toSigma_arrow (hD : IsDominance ρ σ)
    (hbot : σ.Factors (Truth.bot ρ)) :
    (toSigma hD hbot).arrow ≫ σ.arrow = (Truth.decidable ρ).arrow :=
  Subobject.factorThru_arrow _ _ (sigma_factors_decidable hD hbot)

/-- The `JΣ`-algebra map `JΣ 2 → Σ` extending the inclusion, `I ↦ ⋁ I`. -/
def fromFree (hD : IsDominance ρ σ) (hbot : σ.Factors (Truth.bot ρ)) :
    (Admitted.monad ρ σ).free.obj (obj ρ) ⟶ Admitted.sigmaAlgebra σ ρ :=
  ((Admitted.monad ρ σ).adj.homEquiv _ _).symm (toSigma hD hbot)

theorem fromFree_f (hD : IsDominance ρ σ) (hbot : σ.Factors (Truth.bot ρ)) :
    (fromFree hD hbot).f =
      (Admitted.submonad ρ σ).map (toSigma hD hbot) ≫ Admitted.sigmaSup σ ρ := by
  rw [fromFree, Adjunction.homEquiv_counit, Monad.Algebra.comp_f, Monad.adj_counit]
  rfl

/-- `⋁ I` holds exactly when `1 ∈ I`. -/
theorem holds_fromFree (hD : IsDominance ρ σ) (hbot : σ.Factors (Truth.bot ρ))
    (I : T ⟶ ((Admitted.submonad ρ σ).obj (obj ρ)).carrier) :
    Truth.Holds ρ (I ≫ (fromFree hD hbot).f.arrow ≫ σ.arrow) ↔
      Ideal.Mem (obj ρ) (toUnit T ≫ one ρ) (I ≫ ((Admitted.submonad ρ σ).locus (obj ρ)).arrow) := by
  rw [fromFree_f, OmegaFunctor.arrow_comp, Category.assoc, holds_map_sigmaSup]
  constructor
  · rintro ⟨S, e, he, x, hx, hxt⟩
    have := he
    have hx1 := eq_one_of_holds (by simpa only [toSigma_arrow] using hxt)
    have hx' : Ideal.Mem (obj ρ) x ((e ≫ I) ≫ ((Admitted.submonad ρ σ).locus (obj ρ)).arrow) := hx
    apply Ideal.mem_reflect _ e
    rw [comp_toUnit_assoc, ← hx1]
    simpa only [Category.assoc] using hx'
  · intro h
    exact Locally.here ⟨toUnit T ≫ one ρ, by simpa only [Category.id_comp] using h, by
      simpa only [Category.assoc, toSigma_arrow] using holds_one (ρ := ρ) (toUnit T)⟩

/-- The algebra map lies over `Idl 2 → Ω`. -/
theorem fromFree_over (hD : IsDominance ρ σ) (hbot : σ.Factors (Truth.bot ρ)) :
    (fromFree hD hbot).f.arrow ≫ σ.arrow =
    ((Admitted.submonad ρ σ).locus (obj ρ)).arrow ≫ (idealToTruth ρ).arrow :=
  Truth.ext (ρ := ρ) fun S I => by
    rw [holds_fromFree, ← Category.assoc, holds_idealToTruth]

/-- The membership family of `{x | x ⇒ s}` is `Σ`-valued when `⊥ ∈ Σ`. -/
private theorem admissible_belowMem (hD : IsDominance ρ σ) (s : T ⟶ (σ : C)) :
    Admissible ρ σ (Family.changeParam (Ideal.family (obj ρ)) (s ≫ σ.arrow ≫ truthToIdeal ρ)) := by
  let W := Family.changeParam (Ideal.family (obj ρ)) (s ≫ σ.arrow ≫ truthToIdeal ρ)
  have hW {V : C} (y : V ⟶ (obj ρ).carrier ⊗ T) : W.Factors y ↔ ∀ ⦃S : C⦄ (d : S ⟶ V),
      Truth.Holds ρ (d ≫ y ≫ fst _ _ ≫ (Truth.decidable ρ).arrow) →
        Truth.Holds ρ (d ≫ y ≫ snd _ _ ≫ s ≫ σ.arrow) := by
    have hy : y ≫ ((obj ρ).carrier ◁ (s ≫ σ.arrow ≫ truthToIdeal ρ)) =
        lift (y ≫ fst _ _) ((y ≫ snd _ _ ≫ s ≫ σ.arrow) ≫ truthToIdeal ρ) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    change (pull _ _).Factors y ↔ _
    rw [holds_pull, hy]
    change Ideal.Mem _ _ _ ↔ _
    rw [mem_truthToIdeal]
    simp only [Category.assoc]
  apply (admissible_iff_factor ..).mpr
  suffices h : σ.Factors (Truth.name ρ W) by
    obtain ⟨f, hf⟩ := (Subobject.factors_iff _ _).mp h
    exact ⟨f, hf⟩
  have k := cases (fst (obj ρ).carrier T) (pull (Truth.name ρ W) σ)
    (fun S e he => by
      have he' : e ≫ fst _ _ ≫ (Truth.decidable ρ).arrow = toUnit S ≫ Truth.top ρ := by
        rw [← Category.assoc, he, Category.assoc, one_arrow]
      rw [holds_pull]
      have he'' : e ≫ Truth.name ρ W = (e ≫ snd _ _ ≫ s) ≫ σ.arrow := Truth.ext (ρ := ρ)
        fun S' d => by
          rw [← Category.assoc, Truth.holds_name, hW]
          simp only [Category.assoc, he', comp_toUnit_assoc]
          constructor
          · intro h
            simpa only [Category.id_comp] using h (𝟙 S') (Truth.holds_top _)
          · intro h S'' d' _
            exact holds_precomp h d'
      rw [he'']
      exact Subobject.factors_comp_arrow _)
    (fun S e he => by
      have he' : e ≫ fst _ _ ≫ (Truth.decidable ρ).arrow = toUnit S ≫ Truth.bot ρ := by
        rw [← Category.assoc, he, Category.assoc, zero_arrow]
      rw [holds_pull, Truth.eq_top_of_holds ((Truth.holds_name ρ W e).mpr ((hW e).mpr
        fun S' d hd => ?_))]
      · exact holds_precomp (sigma_factors_top hD) _
      · simp only [he', comp_toUnit_assoc] at hd
        rw [Truth.holds_bot] at hd
        exact hd.factors (Truth.value ρ) _)
  rw [holds_pull, Category.id_comp] at k
  exact k

/-- The pairing `χ(u, {x | x ⇒ s}) = ∃x : 2 [x ⇒ s ∧ u(x)]` is `Σ`-valued when `2` is
`Σ`-overt. -/
theorem admitted_truthToIdeal (hD : IsDominance ρ σ) (hover : Overt ρ σ (obj ρ).carrier) :
    (Admitted.locus σ (obj ρ)).Factors (σ.arrow ≫ truthToIdeal ρ) := by
  apply (Admitted.factors_iff σ (obj ρ) _).mpr
  intro T e u
  let W₁ := Family.changeParam (Ideal.family (obj ρ)) (e ≫ σ.arrow ≫ truthToIdeal ρ)
  let W₂ := Family.changeParam (SemidecidableUpper.observation σ (obj ρ)) u
  have h₂ : Admissible ρ σ W₂ := admissible_pullback ρ σ _ ⟨_, rfl⟩
  have hex := hover T _ (admissible_inf hD (admissible_belowMem hD e) h₂)
  have heq : ρ.homEquiv
    (lift u (e ≫ σ.arrow ≫ truthToIdeal ρ) ≫ SemidecidableUpper.pairing σ (obj ρ)) =
      existsOn (obj ρ).carrier (W₁ ⊓ W₂) := by
    apply eq_of_holds
    intro S x
    rw [← Truth.holds_comp, holds_existsOn, SemidecidableUpper.comp_lift_pairing,
      SemidecidableUpper.holds_pairing]
    constructor
    · intro h
      refine h.map fun V d ⟨p, hp, hu⟩ => ⟨p, ?_⟩
      rw [holds_inf]
      refine ⟨?_, ?_⟩
      · change Family.Holds W₁ p (d ≫ x)
        rw [Family.holds_changeParam]
        simpa only [Category.assoc] using hp
      · change Family.Holds W₂ p (d ≫ x)
        rw [Family.holds_changeParam, SemidecidableUpper.observation_holds]
        simpa only [Category.assoc] using hu
    · intro h
      refine h.map fun V d ⟨p, hp⟩ => ⟨p, ?_⟩
      rw [holds_inf] at hp
      obtain ⟨hp₁, hp₂⟩ := hp
      change Family.Holds W₁ p (d ≫ x) at hp₁
      change Family.Holds W₂ p (d ≫ x) at hp₂
      rw [Family.holds_changeParam] at hp₁
      rw [Family.holds_changeParam, SemidecidableUpper.observation_holds] at hp₂
      exact ⟨by simpa only [Category.assoc] using hp₁, by simpa only [Category.assoc] using hp₂⟩
  have hex' : Admissible ρ σ
      (ρ.homEquiv (lift u (e ≫ σ.arrow ≫ truthToIdeal ρ) ≫
        SemidecidableUpper.pairing σ (obj ρ))) := by
    rw [heq]
    exact hex
  obtain ⟨f, hf⟩ := (admissible_iff_factor ..).mp hex'
  rw [Equiv.symm_apply_apply] at hf
  exact (Subobject.factors_iff _ _).mpr ⟨f, hf⟩

/-- `Σ → JΣ 2`, `s ↦ {x | x ⇒ s}`. -/
def ofSigma (hD : IsDominance ρ σ) (hover : Overt ρ σ (obj ρ).carrier) :
    (σ : C) ⟶ ((Admitted.submonad ρ σ).obj (obj ρ)).carrier :=
  (Admitted.submonad ρ σ).restrict (σ.arrow ≫ truthToIdeal ρ) (admitted_truthToIdeal hD hover)

/-- `JΣ 2 ≅ Σ` as Ω-categories, `I ↦ (1 ∈ I)`. -/
def freeSigmaIso (hD : IsDominance ρ σ) (hbot : σ.Factors (Truth.bot ρ))
    (hover : Overt ρ σ (obj ρ).carrier) :
    (Admitted.submonad ρ σ).obj (obj ρ) ≅ SemidecidableUpper.sigma ρ σ :=
  OmegaCat.isoOfSection (fromFree hD hbot).f ((Admitted.submonad ρ σ).separated _)
    (ofSigma hD hover)
    (by
      apply (cancel_mono σ.arrow).mp
      apply Truth.ext (ρ := ρ)
      intro S e
      rw [Category.id_comp, Category.assoc, ← Category.assoc e, holds_fromFree, Category.assoc,
        ofSigma, IdealSubmonad.restrict_arrow, ← Category.assoc, one_mem_truthToIdeal])
    (fun T I K h => (OmegaCat.induced_relates _ _ _ _).mpr (ideal_relates fun S e hI => by
      have k := (Truth.relates_iff ρ _ _).mp ((OmegaCat.induced_relates _ _ _ _).mp h) e
      rw [← Category.assoc] at hI ⊢
      rw [← holds_fromFree] at hI ⊢
      simpa only [Category.assoc] using k (by simpa only [Category.assoc] using hI)))

@[simp] theorem freeSigmaIso_hom (hD : IsDominance ρ σ) (hbot : σ.Factors (Truth.bot ρ))
    (hover : Overt ρ σ (obj ρ).carrier) :
    (freeSigmaIso hD hbot hover).hom = (fromFree hD hbot).f := rfl

/-- **`Σ` is `JΣ 2`**, as a `JΣ`-algebra. -/
def freeSigmaAlgebraIso (hD : IsDominance ρ σ) (hbot : σ.Factors (Truth.bot ρ))
    (hover : Overt ρ σ (obj ρ).carrier) :
    (Admitted.monad ρ σ).free.obj (obj ρ) ≅ Admitted.sigmaAlgebra σ ρ :=
  Monad.Algebra.isoMk (freeSigmaIso hD hbot hover) (fromFree hD hbot).h

/-! ## The semantic Sierpiński domain `FΣ 2` -/

variable (ρ σ) in
/-- The semantic Sierpiński domain `FΣ 2`. -/
abbrev sierpinski : EffectiveDcpo ρ σ := (semanticFree ρ σ).obj (obj ρ)

variable (ρ σ) in
/-- **The carrier of `FΣ 2` is `Ω`.** -/
def sierpinskiCarrierIso : (sierpinski ρ σ).A.carrier ≅ Truth.obj ρ := idealIso ρ

/-- **The effective points of `FΣ 2` are `Σ`:** `PtΣ(FΣ 2) ≅ JΣ 2 ≅ Σ` (Theorem 18.1). -/
def sierpinskiPointsIso (hD : IsDominance ρ σ) (hbot : σ.Factors (Truth.bot ρ))
    (hover : Overt ρ σ (obj ρ).carrier) :
    (effectivePoints ρ σ).obj (sierpinski ρ σ) ≅ SemidecidableUpper.sigma ρ σ :=
  pointFreeIso hD (obj ρ) ≪≫ freeSigmaIso hD hbot hover

/-- The identification lies over `Ω`: `PtΣ(FΣ 2) ↪ FΣ 2 ≅ Ω` is `Σ ↪ Ω`. -/
theorem sierpinskiPointsIso_hom_incl (hD : IsDominance ρ σ) (hbot : σ.Factors (Truth.bot ρ))
    (hover : Overt ρ σ (obj ρ).carrier) :
    (sierpinskiPointsIso hD hbot hover).hom ≫ (Truth.obj ρ).inductionMap σ.arrow =
      ptIncl (sierpinski ρ σ).A ≫ (sierpinskiCarrierIso ρ σ).hom := by
  apply OmegaFunctor.ext
  rw [← pointFreeIso_hom_incl hD (obj ρ)]
  simp only [sierpinskiPointsIso, Iso.trans_hom, OmegaFunctor.arrow_comp, freeSigmaIso_hom,
    Category.assoc]
  change _ ≫ (fromFree hD hbot).f.arrow ≫ σ.arrow = _ ≫ _ ≫ (idealToTruth ρ).arrow
  rw [fromFree_over]
  rfl

/-- `K(FΣ 2) ≅ Σ` as `JΣ`-algebras. -/
def sierpinskiComparisonIso (hD : IsDominance ρ σ) (hbot : σ.Factors (Truth.bot ρ))
    (hover : Overt ρ σ (obj ρ).carrier) :
    (pointComparison hD).obj (sierpinski ρ σ) ≅ Admitted.sigmaAlgebra σ ρ :=
  pointComparisonFreeIso hD (obj ρ) ≪≫ freeSigmaAlgebraIso hD hbot hover

/-! ## The Rosolini setting

The finite-hit dominance contains `⊥` and is closed under binary joins (§3, `finiteHit_bot`,
`finiteHit_sup`). These give the two hypotheses used above.
-/

theorem falsum_eq_bot [HasInitial C] [InitialMonoClass C] (Γ : C) : Truth.falsum ρ Γ = ⊥ :=
  le_antisymm (le_iff_holds.mpr fun _ x hx => ((Truth.holds_falsum ρ x).mp hx).factors ⊥ x)
    bot_le

/-- `⊥ ∈ Σ` when `Σ` classifies the empty subobject. -/
theorem sigma_factors_bot [HasInitial C] [InitialMonoClass C]
    (hbot : Admissible ρ σ (⊥ : Subobject (𝟙_ C))) : σ.Factors (Truth.bot ρ) := by
  obtain ⟨f, hf⟩ := (admissible_iff_factor ..).mp hbot
  exact (Subobject.factors_iff _ _).mpr ⟨f, hf.trans (by rw [Truth.bot, falsum_eq_bot])⟩

/-- `[1, 0] : 1 ⊔ 1 → 2` is a cover. -/
instance isRegularEpi_desc [HasBinaryCoproducts C] :
    IsRegularEpi (coprod.desc (one ρ) (zero ρ)) := by
  have : ExtremalEpi (coprod.desc (one ρ) (zero ρ)) := by
    apply ExtremalEpi.mk_of_hasEqualizers
    intro Z p i fac _
    have k := cases (𝟙 (obj ρ).carrier) (Subobject.mk i)
      (fun S e he => by
        rw [Category.comp_id] at he
        rw [he, Subobject.mk_factors_iff]
        exact ⟨toUnit S ≫ coprod.inl ≫ p, show (toUnit S ≫ coprod.inl ≫ p) ≫ i = _ by
          rw [Category.assoc, Category.assoc, fac, coprod.inl_desc]⟩)
      (fun S e he => by
        rw [Category.comp_id] at he
        rw [he, Subobject.mk_factors_iff]
        exact ⟨toUnit S ≫ coprod.inr ≫ p, show (toUnit S ≫ coprod.inr ≫ p) ≫ i = _ by
          rw [Category.assoc, Category.assoc, fac, coprod.inr_desc]⟩)
    obtain ⟨h, hh⟩ := (Subobject.mk_factors_iff _ _).mp k
    have : IsSplitEpi i := IsSplitEpi.mk' ⟨h, hh⟩
    exact isIso_of_mono_of_isSplitEpi i
  exact Regular.isRegularEpi_of_extremalEpi _

/-- `2` is `Σ`-overt when `Σ` is closed under binary joins: it is covered by `1 ⊔ 1`. -/
theorem overt_two [HasBinaryCoproducts C] [BraidedCategory C]
    (semidecidableSup : ∀ {T : C} {P Q : Subobject T},
      Admissible ρ σ P → Admissible ρ σ Q → Admissible ρ σ (P ⊔ Q)) :
    Overt ρ σ (obj ρ).carrier :=
  Overt.of_cover (coprod.desc (one ρ) (zero ρ)) (Overt.sum semidecidableSup overt_unit overt_unit)

end Two

end EffectiveDomainTheory
