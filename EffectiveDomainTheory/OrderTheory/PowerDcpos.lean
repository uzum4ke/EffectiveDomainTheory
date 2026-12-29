import EffectiveDomainTheory.OrderTheory.ScottExponentials

/-!
# Powers of dcpos and families of maps

A family of maps `P → Q` over a parameter `Γ` is a single map `P → Q^Γ` into the power
`Q^Γ = (ihom Γ).obj Q`, ordered pointwise. The two are exchanged by transposing the two
arguments of a code. This module builds the power of an Ω-category and of a dcpo, with
pointwise directed suprema, and shows that the transposition exchanges

* families of monotone maps over `Γ` with monotone maps into `Q^Γ`, and
* families of Scott maps over `Γ`, that is maps into the internal Scott function object,
  with Scott maps into the power dcpo `D^Γ`,

preserving and reflecting the pointwise order. Theorems about single maps into an
arbitrary dcpo then apply to families over any parameter, by taking the power as target.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open IndexedLogic

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω Γ Δ : C} {ρ : SubobjectRepresentableBy Ω}

/-! ## Codes -/

namespace Code

variable {A A' Y Z Z' T : C}

omit [Regular C] in
/-- Evaluation of a transpose: `(curry k)(y)(a) = k(a, y)`. -/
theorem curry_ev (k : A ⊗ Y ⟶ Z) (a : T ⟶ A) (y : T ⟶ Y) :
    lift a (y ≫ MonoidalClosed.curry k) ≫ (ihom.ev A).app Z = lift a y ≫ k := by
  rw [← lift_whiskerLeft, Category.assoc, ← MonoidalClosed.uncurry_eq,
    MonoidalClosed.uncurry_curry]

omit [Regular C] in
theorem uncurry_ev (f : Y ⟶ (ihom A).obj Z) (a : T ⟶ A) (y : T ⟶ Y) :
    lift a y ≫ MonoidalClosed.uncurry f = lift a (y ≫ f) ≫ (ihom.ev A).app Z := by
  rw [MonoidalClosed.uncurry_eq, ← Category.assoc, lift_whiskerLeft]

omit [Regular C] in
/-- Codes are determined by their values in every context. -/
theorem ext {f g : Y ⟶ (ihom A).obj Z}
    (h : ∀ ⦃T : C⦄ (e : T ⟶ Y) (a : T ⟶ A),
      lift a (e ≫ f) ≫ (ihom.ev A).app Z = lift a (e ≫ g) ≫ (ihom.ev A).app Z) :
    f = g := by
  apply MonoidalClosed.uncurry_injective
  have hf := uncurry_ev f (fst A Y) (snd A Y)
  have hg := uncurry_ev g (fst A Y) (snd A Y)
  rw [lift_fst_snd, Category.id_comp] at hf hg
  rw [hf, hg]
  exact h (snd A Y) (fst A Y)

/-- Exchange of the two arguments of a code: `Y → Z^A` to `A → Z^Y`. -/
def swap (f : Y ⟶ (ihom A).obj Z) : A ⟶ (ihom Y).obj Z :=
  MonoidalClosed.curry (lift (snd Y A) (fst Y A) ≫ MonoidalClosed.uncurry f)

omit [Regular C] in
theorem swap_ev (f : Y ⟶ (ihom A).obj Z) (y : T ⟶ Y) (a : T ⟶ A) :
    lift y (a ≫ swap f) ≫ (ihom.ev Y).app Z = lift a (y ≫ f) ≫ (ihom.ev A).app Z := by
  rw [swap, curry_ev, ← Category.assoc, comp_lift, lift_snd, lift_fst, uncurry_ev]

omit [Regular C] in
theorem swap_swap (f : Y ⟶ (ihom A).obj Z) : swap (swap f) = f :=
  ext fun _ e a => by rw [swap_ev, swap_ev]

/-- Precomposition of codes with a map, `g ↦ g ∘ a`. -/
def pre (a : A' ⟶ A) : (ihom A).obj Z ⟶ (ihom A').obj Z :=
  MonoidalClosed.curry (lift (fst A' _ ≫ a) (snd A' _) ≫ (ihom.ev A).app Z)

omit [Regular C] in
theorem pre_ev (a : A' ⟶ A) (x : T ⟶ A') (g : T ⟶ (ihom A).obj Z) :
    lift x (g ≫ pre a) ≫ (ihom.ev A').app Z = lift (x ≫ a) g ≫ (ihom.ev A).app Z := by
  rw [pre, curry_ev, ← Category.assoc, comp_lift, lift_fst_assoc, lift_snd]

/-- Postcomposition of codes with a map, `g ↦ k ∘ g`. -/
def post (k : Z ⟶ Z') : (ihom A).obj Z ⟶ (ihom A).obj Z' :=
  MonoidalClosed.curry ((ihom.ev A).app Z ≫ k)

omit [Regular C] in
theorem post_ev (k : Z ⟶ Z') (x : T ⟶ A) (g : T ⟶ (ihom A).obj Z) :
    lift x (g ≫ post k) ≫ (ihom.ev A).app Z' = (lift x g ≫ (ihom.ev A).app Z) ≫ k := by
  rw [post, curry_ev, Category.assoc]

end Code

/-! ## The power of an Ω-category -/

namespace OmegaCat

variable {P Q : OmegaCat ρ}

theorem evalAt_pre {P' : OmegaCat ρ} (a : P'.carrier ⟶ P.carrier) (x : Γ ⟶ P'.carrier)
    (g : Γ ⟶ FunctionSpace P Q) :
    evalAt (P := P') (Q := Q) x (g ≫ Code.pre a) = evalAt (x ≫ a) g :=
  Code.pre_ev a x g

theorem evalAt_post {Q' : OmegaCat ρ} (k : Q.carrier ⟶ Q'.carrier) (x : Γ ⟶ P.carrier)
    (g : Γ ⟶ FunctionSpace P Q) :
    evalAt (P := P) (Q := Q') x (g ≫ Code.post k) = evalAt x g ≫ k :=
  Code.post_ev k x g

theorem code_ext {f g : Γ ⟶ FunctionSpace P Q}
    (h : ∀ ⦃T : C⦄ (e : T ⟶ Γ) (x : T ⟶ P.carrier), evalAt x (e ≫ f) = evalAt x (e ≫ g)) :
    f = g :=
  Code.ext h

theorem pointwise_ext {A : C} {j : A ⟶ FunctionSpace P Q} [Mono j] {f g : Γ ⟶ A}
    (h : ∀ ⦃T : C⦄ (e : T ⟶ Γ) (x : T ⟶ P.carrier),
      evalAt x (e ≫ f ≫ j) = evalAt x (e ≫ g ≫ j)) : f = g :=
  (cancel_mono j).mp (code_ext fun _ e x => by simpa only [Category.assoc] using h e x)

variable (Γ Q) in
/-- The power `Q^Γ`: functions `Γ → Q`, ordered pointwise. -/
abbrev power : OmegaCat ρ :=
  pointwise (P := discrete ρ Γ) (Q := Q) (𝟙 ((ihom Γ).obj Q.carrier))

/-- The value `f(γ)` of a member of the power. -/
abbrev powerAt (γ : Δ ⟶ Γ) (f : Δ ⟶ (power Γ Q).carrier) : Δ ⟶ Q.carrier :=
  lift γ f ≫ (ihom.ev Γ).app Q.carrier

@[reassoc] theorem comp_powerAt {T : C} (d : T ⟶ Δ) (γ : Δ ⟶ Γ)
    (f : Δ ⟶ (power Γ Q).carrier) : d ≫ powerAt γ f = powerAt (d ≫ γ) (d ≫ f) := by
  simp only [powerAt, ← Category.assoc, comp_lift]

theorem powerAt_post {Q' : OmegaCat ρ} (k : Q.carrier ⟶ Q'.carrier) (γ : Δ ⟶ Γ)
    (f : Δ ⟶ (power Γ Q).carrier) :
    powerAt (Q := Q') γ (f ≫ Code.post k) = powerAt γ f ≫ k :=
  Code.post_ev k γ f

theorem power_relates (f g : Δ ⟶ (power Γ Q).carrier) :
    (power Γ Q).relates f g ↔ ∀ ⦃T : C⦄ (e : T ⟶ Δ) (γ : T ⟶ Γ),
      Q.relates (powerAt γ (e ≫ f)) (powerAt γ (e ≫ g)) := by
  rw [pointwise_relates]
  simp only [Category.comp_id]

theorem power_separated (sep : Q.IsSeparated) : (power Γ Q).IsSeparated :=
  pointwise_separated sep _

theorem power_ext {f g : Δ ⟶ (power Γ Q).carrier}
    (h : ∀ ⦃T : C⦄ (e : T ⟶ Δ) (γ : T ⟶ Γ), powerAt γ (e ≫ f) = powerAt γ (e ≫ g)) :
    f = g :=
  Code.ext h

/-! ## Transposing families -/

/-- The transpose `P → Q^Γ` of a family `Γ → Q^P` of codes. -/
abbrev transpose (f : Γ ⟶ FunctionSpace P Q) : P.carrier ⟶ (power Γ Q).carrier :=
  Code.swap f

/-- The family `Γ → Q^P` of codes of a map `P → Q^Γ`. -/
abbrev untranspose (h : P.carrier ⟶ (power Γ Q).carrier) : Γ ⟶ FunctionSpace P Q :=
  Code.swap h

theorem powerAt_transpose (f : Γ ⟶ FunctionSpace P Q) (γ : Δ ⟶ Γ) (x : Δ ⟶ P.carrier) :
    powerAt γ (x ≫ transpose f) = evalAt x (γ ≫ f) :=
  Code.swap_ev f γ x

theorem evalAt_untranspose (h : P.carrier ⟶ (power Γ Q).carrier) (γ : Δ ⟶ Γ)
    (x : Δ ⟶ P.carrier) : evalAt x (γ ≫ untranspose h) = powerAt γ (x ≫ h) :=
  Code.swap_ev h x γ

@[simp] theorem transpose_untranspose (h : P.carrier ⟶ (power Γ Q).carrier) :
    transpose (Q := Q) (untranspose h) = h :=
  Code.swap_swap h

@[simp] theorem untranspose_transpose (f : Γ ⟶ FunctionSpace P Q) :
    untranspose (transpose f) = f :=
  Code.swap_swap f

/-- Members of the power below a transpose, tested at every argument. -/
theorem transpose_relates (f : Γ ⟶ FunctionSpace P Q) (x : Δ ⟶ P.carrier)
    (z : Δ ⟶ (power Γ Q).carrier) :
    (power Γ Q).relates (x ≫ transpose f) z ↔ ∀ ⦃T : C⦄ (e : T ⟶ Δ) (γ : T ⟶ Γ),
      Q.relates (evalAt (e ≫ x) (γ ≫ f)) (powerAt γ (e ≫ z)) := by
  rw [power_relates]
  simp only [← Category.assoc, powerAt_transpose]

/-- A family of monotone maps is a monotone map into the power. -/
def transposeMap (f : Γ ⟶ FunctionSpace P Q) (hf : (functorLocus P Q).Factors f) :
    P ⟶ power Γ Q :=
  OmegaFunctor.ofArrow (transpose f) (by
    intro T x y hxy
    apply (power_relates ..).mpr
    intro T' e γ
    rw [← Category.assoc, ← Category.assoc, powerAt_transpose, powerAt_transpose]
    exact (functorLocus_holds f).mp hf γ (e ≫ x) (e ≫ y) (P.reindex e hxy))

@[simp] theorem transposeMap_arrow (f : Γ ⟶ FunctionSpace P Q)
    (hf : (functorLocus P Q).Factors f) : (transposeMap f hf).arrow = transpose f := rfl

/-- The codes of a monotone map into the power are monotone. -/
theorem untranspose_monotone (h : P ⟶ power Γ Q) :
    (functorLocus P Q).Factors (untranspose h.arrow) := by
  apply (functorLocus_holds _).mpr
  intro T e x y hxy
  rw [evalAt_untranspose, evalAt_untranspose]
  simpa only [Category.id_comp] using (power_relates ..).mp (h.map_rel hxy) (𝟙 T) e

/-- The transposition preserves and reflects the pointwise order. -/
theorem transposeMap_le_iff {f g : Γ ⟶ FunctionSpace P Q} (hf : (functorLocus P Q).Factors f)
    (hg : (functorLocus P Q).Factors g) :
    transposeMap f hf ≤ transposeMap g hg ↔ ∀ ⦃T : C⦄ (e : T ⟶ Γ) (x : T ⟶ P.carrier),
      Q.relates (evalAt x (e ≫ f)) (evalAt x (e ≫ g)) := by
  constructor
  · intro h T e x
    have hx := (power_relates ..).mp (h x) (𝟙 T) e
    simpa only [Category.id_comp, transposeMap_arrow, powerAt_transpose] using hx
  · intro h T x
    apply (power_relates ..).mpr
    intro T' d γ
    simpa only [transposeMap_arrow, ← Category.assoc, powerAt_transpose] using h γ (d ≫ x)

theorem le_of_transpose_le (f g : P ⟶ power Γ Q)
    (h : ∀ ⦃T : C⦄ (e : T ⟶ Γ) (x : T ⟶ P.carrier),
      Q.relates (powerAt e (x ≫ f.arrow)) (powerAt e (x ≫ g.arrow))) : f ≤ g := by
  intro T x
  apply (power_relates ..).mpr
  intro T' d γ
  simpa only [Category.assoc] using h γ (d ≫ x)

end OmegaCat

open OmegaCat

/-! ## The power of a dcpo -/

namespace Ideal

variable (Γ) (D : Algebra ρ)

/-- Evaluation `(f, γ) ↦ f(γ)`, with the argument held fixed as a discrete parameter. -/
def powerEvaluation : (power Γ D.A).product (discrete ρ Γ) ⟶ D.A :=
  OmegaFunctor.ofArrow (powerAt (snd _ _) (fst _ _)) (by
    intro T p q h
    have h' := (product_relates ..).mp h
    have he := (discrete_relates ..).mp h'.2
    have hv := (power_relates ..).mp h'.1 (𝟙 T) (p ≫ snd _ _)
    rw [comp_powerAt, comp_powerAt, ← he]
    simpa only [Category.id_comp] using hv)

@[simp] theorem powerEvaluation_arrow :
    (powerEvaluation Γ D).arrow = powerAt (snd _ _) (fst _ _) := rfl

/-- `(I, γ) ↦ sup {f(γ) | f ∈ I}`. -/
def powerSupValue : (obj (power Γ D.A)).carrier ⊗ Γ ⟶ D.A.carrier :=
  Scott.sliceIdeal (power Γ D.A) Γ ≫ (extend (powerEvaluation Γ D ≫ yoneda D.A)).arrow ≫
    D.a.arrow

variable {Γ D}

theorem powerSupValue_le (I : Δ ⟶ (obj (power Γ D.A)).carrier) (γ : Δ ⟶ Γ)
    (z : Δ ⟶ D.A.carrier) :
    D.A.relates (lift I γ ≫ powerSupValue Γ D) z ↔
      ∀ ⦃T : C⦄ (e : T ⟶ Δ) (f : T ⟶ (power Γ D.A).carrier),
        Mem (power Γ D.A) f (e ≫ I) → D.A.relates (powerAt (e ≫ γ) f) (e ≫ z) := by
  rw [powerSupValue, ← Category.assoc (lift I γ), push_sup_le]
  constructor
  · intro h T e f hf
    have hmem : Mem _ (lift f (e ≫ γ)) (e ≫ (lift I γ ≫ Scott.sliceIdeal _ _)) := by
      rw [← Category.assoc e, Scott.mem_sliceIdeal]
      simpa only [comp_lift, lift_fst, lift_snd, and_true] using hf
    simpa only [powerEvaluation_arrow, comp_powerAt, lift_fst, lift_snd] using
      h e (lift f (e ≫ γ)) hmem
  · intro h T e p hp
    rw [← Category.assoc e, Scott.mem_sliceIdeal] at hp
    simp only [comp_lift, lift_fst, lift_snd] at hp
    simpa only [powerEvaluation_arrow, comp_powerAt, Category.comp_id, hp.2] using
      h e (p ≫ fst _ _) hp.1

variable (Γ D)

/-- The pointwise supremum of an ideal of the power. -/
def powerSupArrow : (obj (power Γ D.A)).carrier ⟶ (power Γ D.A).carrier :=
  MonoidalClosed.curry (lift (snd Γ _) (fst Γ _) ≫ powerSupValue Γ D)

variable {Γ D}

theorem powerAt_supArrow (I : Δ ⟶ (obj (power Γ D.A)).carrier) (γ : Δ ⟶ Γ) :
    powerAt γ (I ≫ powerSupArrow Γ D) = lift I γ ≫ powerSupValue Γ D := by
  rw [powerAt, powerSupArrow, Code.curry_ev, ← Category.assoc, comp_lift, lift_snd, lift_fst]

theorem power_sup_le (I : Δ ⟶ (obj (power Γ D.A)).carrier) (f : Δ ⟶ (power Γ D.A).carrier) :
    (power Γ D.A).relates (I ≫ powerSupArrow Γ D) f ↔
      ∀ ⦃T : C⦄ (e : T ⟶ Δ) (g : T ⟶ (power Γ D.A).carrier),
        Mem (power Γ D.A) g (e ≫ I) → (power Γ D.A).relates g (e ≫ f) := by
  constructor
  · intro h T e g hg
    apply (power_relates ..).mpr
    intro U d γ
    have hh := (power_relates ..).mp h (d ≫ e) γ
    rw [← Category.assoc (d ≫ e), powerAt_supArrow] at hh
    have hl := (powerSupValue_le ..).mp hh (𝟙 U) (d ≫ g)
      (by simpa only [Category.id_comp, Category.assoc] using mem_reindex _ hg d)
    simpa only [Category.id_comp, Category.assoc] using hl
  · intro h
    apply (power_relates ..).mpr
    intro T e γ
    rw [← Category.assoc e, powerAt_supArrow]
    apply (powerSupValue_le ..).mpr
    intro U d g hg
    have hh := h (d ≫ e) g (by simpa only [Category.assoc] using hg)
    have hv := (power_relates ..).mp hh (𝟙 U) (d ≫ γ)
    rw [comp_powerAt]
    simpa only [Category.id_comp, Category.assoc] using hv

variable (Γ D)

/-- The pointwise supremum, as a monotone map. -/
def powerSupFunctor : obj (power Γ D.A) ⟶ power Γ D.A :=
  OmegaFunctor.ofArrow (powerSupArrow Γ D) (by
    intro T I J h
    apply (power_sup_le ..).mpr
    intro U e g hg
    exact (power_sup_le J (J ≫ powerSupArrow Γ D)).mp ((power Γ D.A).refl _) e g
      ((relates_iff ..).mp h e g hg))

theorem powerSupFunctor_adj :
    OmegaFunctor.IsAdjoint (powerSupFunctor Γ D) (yoneda (power Γ D.A)) := by
  apply (OmegaFunctor.isAdjoint_iff ..).mpr
  intro T I f
  change (power Γ D.A).relates (I ≫ powerSupArrow Γ D) f ↔ _
  rw [power_sup_le, relates_iff]
  simp only [← Category.assoc, mem_yoneda]

/-- The power dcpo `D^Γ`, with pointwise order and pointwise directed suprema. It is
reducible, so that its carrier is the power `D.A^Γ` up to reducible unfolding. -/
abbrev powerDcpo : Algebra ρ where
  A := power Γ D.A
  a := powerSupFunctor Γ D
  unit := (algebraOfSup (powerSupFunctor Γ D) (power_separated (algebra_separated D))
    (powerSupFunctor_adj Γ D)).unit
  assoc := (algebraOfSup (powerSupFunctor Γ D) (power_separated (algebra_separated D))
    (powerSupFunctor_adj Γ D)).assoc

@[simp] theorem powerDcpo_A : (powerDcpo Γ D).A = power Γ D.A := rfl

variable {Γ D}

theorem powerAt_sup (I : Δ ⟶ (obj (power Γ D.A)).carrier) (γ : Δ ⟶ Γ) :
    powerAt γ (I ≫ (powerDcpo Γ D).a.arrow) = lift I γ ≫ powerSupValue Γ D :=
  powerAt_supArrow I γ

/-- Suprema in the power are computed at each argument. -/
theorem powerAt_sup_le (I : Δ ⟶ (obj (power Γ D.A)).carrier) (γ : Δ ⟶ Γ)
    (z : Δ ⟶ D.A.carrier) :
    D.A.relates (powerAt γ (I ≫ (powerDcpo Γ D).a.arrow)) z ↔
      ∀ ⦃T : C⦄ (e : T ⟶ Δ) (f : T ⟶ (power Γ D.A).carrier),
        Mem (power Γ D.A) f (e ≫ I) → D.A.relates (powerAt (e ≫ γ) f) (e ≫ z) := by
  rw [powerAt_sup, powerSupValue_le]

/-- The supremum of the image of an ideal under a monotone map into the power, at an
argument `γ`, has the upper bounds of the values at `γ`. -/
theorem powerAt_pushSup_le {P : OmegaCat ρ} (g : P ⟶ power Γ D.A)
    (I : Δ ⟶ (obj P).carrier) (γ : Δ ⟶ Γ) (z : Δ ⟶ D.A.carrier) :
    D.A.relates (powerAt γ (I ≫ (completionFunctor.map g ≫ (powerDcpo Γ D).a).arrow)) z ↔
      ∀ ⦃T : C⦄ (e : T ⟶ Δ) (p : T ⟶ P.carrier),
        Mem P p (e ≫ I) → D.A.relates (powerAt (e ≫ γ) (p ≫ g.arrow)) (e ≫ z) := by
  rw [OmegaFunctor.arrow_comp, ← Category.assoc, powerAt_sup_le]
  constructor
  · intro h T e p hp
    exact h e (p ≫ g.arrow) (by
      rw [← Category.assoc]
      exact mem_lowerImage_of_mem g hp)
  · intro h T e f hf
    rw [← Category.assoc, mem_lowerImage] at hf
    obtain ⟨U, d, hd, p, hp, hfp⟩ := hf
    apply D.A.reflect d
    have hv := (power_relates ..).mp hfp (𝟙 U) (d ≫ e ≫ γ)
    have hz := h (d ≫ e) p (by simpa only [Category.assoc] using hp)
    rw [comp_powerAt]
    simp only [Category.id_comp, Category.assoc] at hv hz ⊢
    exact D.A.trans hv hz

/-- A Scott map preserves the pointwise suprema of the power, at each argument. -/
theorem powerAt_sup_comp_le {E : Algebra ρ} (k : D ⟶ E) (I : Δ ⟶ (obj (power Γ D.A)).carrier)
    (γ : Δ ⟶ Γ) (z : Δ ⟶ E.A.carrier) :
    E.A.relates (powerAt γ (I ≫ (powerDcpo Γ D).a.arrow) ≫ k.f.arrow) z ↔
      ∀ ⦃T : C⦄ (e : T ⟶ Δ) (f : T ⟶ (power Γ D.A).carrier),
        Mem (power Γ D.A) f (e ≫ I) → E.A.relates (powerAt (e ≫ γ) f ≫ k.f.arrow) (e ≫ z) := by
  have key := (scott_iff_le k.f).mp k.h
    (lift I γ ≫ Scott.sliceIdeal (power Γ D.A) Γ ≫
      (extend (powerEvaluation Γ D ≫ yoneda D.A)).arrow) z
  simp only [Category.assoc] at key
  rw [powerAt_sup, powerSupValue, Category.assoc, Category.assoc, Category.assoc, key]
  constructor
  · intro h T e f hf
    apply h e (powerAt (e ≫ γ) f)
    simp only [← Category.assoc]
    apply extend_intro (p := lift f (e ≫ γ))
    · rw [Scott.mem_sliceIdeal]
      simpa only [comp_lift, lift_fst, lift_snd, and_true, Category.assoc] using hf
    · rw [OmegaFunctor.arrow_comp, ← Category.assoc, mem_yoneda, powerEvaluation_arrow,
        comp_powerAt, lift_fst, lift_snd]
      exact D.A.refl _
  · intro h U e y hy
    simp only [← Category.assoc] at hy
    rw [mem_extend] at hy
    obtain ⟨V, d, hd, p, hp, hyp⟩ := hy
    apply E.A.reflect d
    rw [← Category.assoc, Scott.mem_sliceIdeal] at hp
    simp only [comp_lift, lift_fst] at hp
    have h2 : p ≫ snd _ _ = d ≫ e ≫ γ := hp.2.trans (lift_snd _ _)
    rw [OmegaFunctor.arrow_comp, ← Category.assoc, mem_yoneda, powerEvaluation_arrow,
      comp_powerAt, h2] at hyp
    have hz := h (d ≫ e) (p ≫ fst _ _) (by simpa only [Category.assoc] using hp.1)
    have hk := k.f.map_rel hyp
    rw [← Category.assoc]
    simp only [Category.assoc] at hz hk ⊢
    exact E.A.trans hk hz

variable (Γ) in
/-- Postcomposition `D^Γ → E^Γ` with a Scott map, `f ↦ k ∘ f`. -/
def powerMap {E : Algebra ρ} (k : D ⟶ E) : powerDcpo Γ D ⟶ powerDcpo Γ E where
  f := OmegaFunctor.ofArrow (Code.post k.f.arrow) (by
    intro T f g h
    apply (power_relates ..).mpr
    intro U e γ
    rw [← Category.assoc, ← Category.assoc, powerAt_post, powerAt_post]
    exact k.f.map_rel ((power_relates ..).mp h e γ))
  h := by
    apply (scott_iff_le _).mpr
    intro T I z
    change (power Γ E.A).relates (I ≫ (powerDcpo Γ D).a.arrow ≫ Code.post k.f.arrow) z ↔
      ∀ ⦃U : C⦄ (e : U ⟶ T) (p : U ⟶ (power Γ D.A).carrier), Mem (power Γ D.A) p (e ≫ I) →
        (power Γ E.A).relates (p ≫ Code.post k.f.arrow) (e ≫ z)
    rw [power_relates]
    constructor
    · intro h U e p hp
      apply (power_relates ..).mpr
      intro V d γ
      have hh := h (d ≫ e) γ
      rw [← Category.assoc, ← Category.assoc, powerAt_post] at hh
      have hl := (powerAt_sup_comp_le k _ γ _).mp hh (𝟙 V) (d ≫ p) (by
        simpa only [Category.id_comp, Category.assoc] using mem_reindex _ hp d)
      rw [← Category.assoc, powerAt_post]
      simpa only [Category.id_comp, Category.assoc] using hl
    · intro h U e γ
      rw [← Category.assoc, ← Category.assoc, powerAt_post]
      apply (powerAt_sup_comp_le k _ γ _).mpr
      intro V d f hf
      have hh := (power_relates ..).mp (h (d ≫ e) f (by simpa only [Category.assoc] using hf))
        (𝟙 V) (d ≫ γ)
      rw [Category.id_comp, Category.id_comp, powerAt_post] at hh
      rw [comp_powerAt]
      simpa only [Category.assoc] using hh

@[simp] theorem powerMap_arrow {E : Algebra ρ} (k : D ⟶ E) :
    (powerMap Γ k).f.arrow = Code.post k.f.arrow := rfl

end Ideal

open Ideal

/-! ## Families of Scott maps -/

namespace Scott

variable {B D : Algebra ρ}

/-- The codes of a family of Scott maps are monotone. -/
theorem functionCode_monotone (F : Γ ⟶ (functionObject B D).carrier) :
    (functorLocus B.A D.A).Factors (F ≫ functionCode B D) := by
  rw [functionCode, ← Category.assoc]
  exact Subobject.factors_comp_arrow _

/-- A family of Scott maps `B → D` over `Γ` is a Scott map `B → D^Γ`. -/
def toPower (F : Γ ⟶ (functionObject B D).carrier) : B ⟶ powerDcpo Γ D where
  f := transposeMap (F ≫ functionCode B D) (functionCode_monotone F)
  h := by
    apply (scott_iff_le _).mpr
    intro T I z
    change (power Γ D.A).relates (I ≫ B.a.arrow ≫ transpose (F ≫ functionCode B D)) z ↔
      ∀ ⦃U : C⦄ (e : U ⟶ T) (p : U ⟶ B.A.carrier), Mem B.A p (e ≫ I) →
        (power Γ D.A).relates (p ≫ transpose (F ≫ functionCode B D)) (e ≫ z)
    rw [← Category.assoc I, transpose_relates]
    constructor
    · intro h U e p hp
      apply (transpose_relates ..).mpr
      intro V d γ
      have hh : D.A.relates (valueAt B D (γ ≫ F) (((d ≫ e) ≫ I) ≫ B.a.arrow))
          (powerAt γ ((d ≫ e) ≫ z)) := by
        simpa only [valueAt, Category.assoc] using h (d ≫ e) γ
      have hl := (evaluate_sup_le ..).mp hh (𝟙 V) (d ≫ p) (by
        simpa only [Category.id_comp, Category.assoc] using mem_reindex _ hp d)
      simpa only [valueAt, Category.id_comp, Category.assoc] using hl
    · intro h U e γ
      suffices hh : D.A.relates (valueAt B D (γ ≫ F) ((e ≫ I) ≫ B.a.arrow))
          (powerAt γ (e ≫ z)) by
        simpa only [valueAt, Category.assoc] using hh
      apply (evaluate_sup_le ..).mpr
      intro V d p hp
      have hh := (transpose_relates ..).mp (h (d ≫ e) p (by simpa only [Category.assoc] using hp))
        (𝟙 V) (d ≫ γ)
      rw [comp_powerAt]
      simpa only [valueAt, Category.id_comp, Category.assoc] using hh

@[simp] theorem toPower_arrow (F : Γ ⟶ (functionObject B D).carrier) :
    (toPower F).f.arrow = transpose (F ≫ functionCode B D) := rfl

theorem powerAt_toPower (F : Γ ⟶ (functionObject B D).carrier) (γ : Δ ⟶ Γ)
    (x : Δ ⟶ B.A.carrier) : powerAt γ (x ≫ (toPower F).f.arrow) = valueAt B D (γ ≫ F) x := by
  rw [toPower_arrow, powerAt_transpose, valueAt, Category.assoc]

/-- The codes of a Scott map into the power are Scott-continuous. -/
theorem untranspose_scott (h : B ⟶ powerDcpo Γ D) :
    (locus B D).Factors ((functorLocus B.A D.A).factorThru _ (untranspose_monotone h.f)) := by
  apply (locus_holds ..).mpr
  intro T e I
  let s := e ≫ (functorLocus B.A D.A).factorThru _ (untranspose_monotone h.f)
  have hs : s ≫ (functorLocus B.A D.A).arrow = e ≫ untranspose h.f.arrow := by
    simp only [s, Category.assoc, Subobject.factorThru_arrow]
  have hl : lift I s ≫ evaluateSup B D = powerAt e ((I ≫ B.a.arrow) ≫ h.f.arrow) := by
    rw [evaluateSup, ← evalAt_untranspose, ← hs, ← Category.assoc (lift I s), comp_lift,
      lift_fst_assoc, lift_snd_assoc]
  have hsup : I ≫ B.a.arrow ≫ h.f.arrow =
      I ≫ (completionFunctor.map h.f ≫ (powerDcpo Γ D).a).arrow := by
    rw [← OmegaFunctor.arrow_comp, ← h.h]
  have hb (z : T ⟶ D.A.carrier) :
      D.A.relates (lift I s ≫ evaluateSup B D) z ↔ D.A.relates (lift I s ≫ supEvaluate B D) z := by
    rw [hl, Category.assoc, hsup, powerAt_pushSup_le, supEvaluate_le]
    have hv {U : C} (d : U ⟶ T) (p : U ⟶ B.A.carrier) :
        powerAt (d ≫ e) (p ≫ h.f.arrow) =
          evalAt p (d ≫ s ≫ (functorLocus B.A D.A).arrow) := by
      rw [hs, ← Category.assoc, evalAt_untranspose]
    simp only [hv]
  exact algebra_separated D ((hb _).mpr (D.A.refl _)) ((hb _).mp (D.A.refl _))

/-- A Scott map `B → D^Γ` is a family of Scott maps `B → D` over `Γ`. -/
def ofPower (h : B ⟶ powerDcpo Γ D) : Γ ⟶ (functionObject B D).carrier :=
  (locus B D).factorThru _ (untranspose_scott h)

theorem ofPower_code (h : B ⟶ powerDcpo Γ D) :
    ofPower h ≫ functionCode B D = untranspose h.f.arrow := by
  rw [ofPower, functionCode, ← Category.assoc, Subobject.factorThru_arrow,
    Subobject.factorThru_arrow]

theorem valueAt_ofPower (h : B ⟶ powerDcpo Γ D) (γ : Δ ⟶ Γ) (x : Δ ⟶ B.A.carrier) :
    valueAt B D (γ ≫ ofPower h) x = powerAt γ (x ≫ h.f.arrow) := by
  rw [valueAt, Category.assoc, ofPower_code, evalAt_untranspose]

@[simp] theorem toPower_ofPower (h : B ⟶ powerDcpo Γ D) : toPower (ofPower h) = h := by
  apply Monad.Algebra.Hom.ext
  apply OmegaFunctor.ext
  rw [toPower_arrow, ofPower_code, transpose_untranspose]

@[simp] theorem ofPower_toPower (F : Γ ⟶ (functionObject B D).carrier) :
    ofPower (toPower F) = F := by
  apply (cancel_mono (functionCode B D)).mp
  rw [ofPower_code, toPower_arrow, untranspose_transpose]

/-- Families of Scott maps over `Γ` are Scott maps into the power `D^Γ`. -/
def powerEquiv (Γ : C) (B D : Algebra ρ) :
    (Γ ⟶ (functionObject B D).carrier) ≃ (B ⟶ powerDcpo Γ D) where
  toFun := toPower
  invFun := ofPower
  left_inv := ofPower_toPower
  right_inv := toPower_ofPower

/-- The correspondence preserves and reflects the pointwise order. -/
theorem toPower_le_iff (F G : Γ ⟶ (functionObject B D).carrier) :
    toPower F ≤ toPower G ↔ (functionObject B D).relates F G := by
  change transposeMap (F ≫ functionCode B D) (functionCode_monotone F) ≤
    transposeMap (G ≫ functionCode B D) (functionCode_monotone G) ↔ _
  rw [transposeMap_le_iff, pointwise_iff]
  simp only [valueAt, Category.assoc]

end Scott

end EffectiveDomainTheory
