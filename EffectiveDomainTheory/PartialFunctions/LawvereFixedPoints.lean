import EffectiveDomainTheory.PartialFunctions.ModelPrinciples

/-!
# Lawvere fixed points (§35.1), decisions (Lemma 36.1) and relational transport (§37)

Let `D` be an object of a topos.

* **The solution object.** `FixedPoints.solutions D` is the subobject `Fix(D) ↪ Dᴰ × D`, the
  equalizer of evaluation and the second projection, and `FixedPoints.proj D : Fix(D) → Dᴰ` is the
  map `p_D`. The *internal fixed-point property* says that `p_D` is epic
  (`FixedPoints.HasFixedPoints`); equivalently, every endomap of `D` in a parameter context has a
  fixed point, locally (`FixedPoints.hasFixedPoints_iff`).
* **Fixed-point operators.** A chosen operator is a section of `p_D`
  (`FixedPoints.operatorEquiv`). Leastness is a further property of such a section, which then is
  unique (`FixedPoints.IsLeastOperator.unique`).
* **Theorem 35.1 (Lawvere, internal form).** If `e : Q ↠ D^Q` is epic then so is `p_D`
  (`FixedPoints.lawvere`). The displayed diagonal composite is `FixedPoints.diagonal`. No section
  of `e` is chosen: a local representative `a` of the diagonal has `e(a)(a) = f(e(a)(a))`.
  `FixedPoints.lawvere_of_locally` is the same statement for an enumeration which exists only
  locally.
* **Lemma 36.1.** An inhabited object with the fixed-point property has only constant maps to `2`,
  in every context (`FixedPoints.decision_eq`, `FixedPoints.decision_constant`).
* **§37.** A relation `R ⊆ D × D` with parameters is total when its first projection is epic
  (`Relational.IsTotal`, `Relational.isTotal_iff_epi`); its fixed-point object `Fix(R)` is the
  pullback of `R` along the diagonal (`Relational.fixedPoints`, `Relational.isPullback`).
* **Proposition 37.1.** If total relations on `D` have fixed points and `q : C ↠ D`, then for
  `h : C → D` there is internally `c` with `q(c) = h(c)` (`Relational.transport`), in particular
  `q(c) = q(t(c))` for `t : C → C` (`Relational.transport_endo`). The relation used is the regular
  image of `(q, h)` (`Relational.graphImage`).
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
variable {Q S T X Y Z Γ Δ : C}

/-! ## Epimorphisms of a topos -/

section Epi

omit [CartesianMonoidalCategory C] [MonoidalClosed C]

theorem holds_image (f : X ⟶ Y) (y : T ⟶ Y) : ((Subobject.«exists» f).obj ⊤).Factors y ↔
    Locally T (fun S e => ∃ x : S ⟶ X, x ≫ f = e ≫ y) := by
  rw [holds_exists]
  simp only [holds_top, and_true]

theorem isRegularEpi_of_image_eq_top (f : X ⟶ Y) (h : (Subobject.«exists» f).obj ⊤ = ⊤) :
    IsRegularEpi f := by
  rw [Subobject.top_eq_id X, Subobject.exists_mk_eq_imageSubobject, Category.id_comp] at h
  have hi : IsIso (imageSubobject f).arrow := (Subobject.isIso_arrow_iff_eq_top _).mpr h
  rw [← imageSubobject_arrow_comp f]
  have : IsRegularEpi (factorThruImageSubobject f) := by
    unfold factorThruImageSubobject
    infer_instance
  infer_instance

/-- An arrow is a regular epimorphism exactly when its values exist locally. -/
theorem isRegularEpi_iff_locally (f : X ⟶ Y) : IsRegularEpi f ↔
    ∀ ⦃T : C⦄ (y : T ⟶ Y), Locally T (fun S e => ∃ x : S ⟶ X, x ≫ f = e ≫ y) := by
  constructor
  · intro hf T y
    let r := localRepresentative f y
    exact ⟨r.context, r.cover, r.isRegularEpi, r.representative, r.comm⟩
  · intro h
    refine isRegularEpi_of_image_eq_top f (top_le_iff.mp (Subobject.le_of_factors ?_))
    exact (holds_image f _).mpr (h _)

/-- **Every epimorphism of a topos is regular**: the image of `f` and the whole object have the
same characteristic map after composition with `f`. -/
theorem isRegularEpi_of_epi (ρ : SubobjectRepresentableBy Ω) (f : X ⟶ Y) [Epi f] :
    IsRegularEpi f := by
  refine isRegularEpi_of_image_eq_top f (ρ.homEquiv.symm.injective ((cancel_epi f).mp ?_))
  apply ρ.homEquiv.injective
  rw [classified_comp, classified_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  refine eq_of_holds fun T x => ?_
  simp only [pullback_factors_iff, holds_top, iff_true]
  exact (holds_image f _).mpr (Locally.here ⟨x, (Category.id_comp _).symm⟩)

theorem epi_iff_isRegularEpi (ρ : SubobjectRepresentableBy Ω) (f : X ⟶ Y) :
    Epi f ↔ IsRegularEpi f :=
  ⟨fun _ => isRegularEpi_of_epi ρ f, fun _ => inferInstance⟩

end Epi

omit [MonoidalClosed C] in
/-- The projection along an inhabited object is a regular epimorphism. -/
theorem isRegularEpi_snd (X Γ : C) [IsRegularEpi (toUnit X)] : IsRegularEpi (snd X Γ) :=
  (isRegularEpi_iff_locally _).mpr fun T γ =>
    ((isRegularEpi_iff_locally (toUnit X)).mp inferInstance (toUnit T)).map
      fun _ e ⟨x, _⟩ => ⟨lift x (e ≫ γ), lift_snd _ _⟩

omit [MonoidalClosed C] in
theorem isRegularEpi_fst (Γ X : C) [IsRegularEpi (toUnit X)] : IsRegularEpi (fst Γ X) :=
  (isRegularEpi_iff_locally _).mpr fun T γ =>
    ((isRegularEpi_iff_locally (toUnit X)).mp inferInstance (toUnit T)).map
      fun _ e ⟨x, _⟩ => ⟨lift (e ≫ γ) x, lift_fst _ _⟩

/-! ## The solution object -/

namespace FixedPoints

variable (D : C)

/-- Evaluation `Dᴰ × D → D`. -/
abbrev evaluation : (ihom D).obj D ⊗ D ⟶ D := lift (snd _ _) (fst _ _) ≫ (ihom.ev D).app D

/-- `Fix(D) ↪ Dᴰ × D`, the equalizer of evaluation and the second projection. -/
def solutions : Subobject ((ihom D).obj D ⊗ D) := equalizerSubobject (evaluation D) (snd _ _)

/-- `p_D : Fix(D) → Dᴰ`. -/
def proj : (solutions D : C) ⟶ (ihom D).obj D := (solutions D).arrow ≫ fst _ _

/-- The **internal fixed-point property**: `p_D` is epic. -/
def HasFixedPoints : Prop := Epi (proj D)

variable {D}

theorem factors_solutions (φ : T ⟶ (ihom D).obj D) (x : T ⟶ D) :
    (solutions D).Factors (lift φ x) ↔ app φ x = x := by
  rw [solutions, equalizerSubobject_factors_iff, lift_snd, evaluation, ← Category.assoc,
    comp_lift, lift_fst, lift_snd, app]

/-- The fixed-point property at generalized elements: an endomap of `D` with a parameter has a
fixed point, after a regular-epimorphic change of context. -/
theorem hasFixedPoints_iff (ρ : SubobjectRepresentableBy Ω) : HasFixedPoints D ↔
    ∀ ⦃Γ : C⦄ (f : D ⊗ Γ ⟶ D), Locally Γ (fun S e => ∃ x : S ⟶ D, lift x e ≫ f = x) := by
  rw [HasFixedPoints, epi_iff_isRegularEpi ρ, isRegularEpi_iff_locally]
  constructor
  · intro h Γ f
    refine (h (lam f)).map fun S e ⟨s, hs⟩ => ⟨s ≫ (solutions D).arrow ≫ snd _ _, ?_⟩
    have k := (factors_solutions ((s ≫ (solutions D).arrow) ≫ fst _ _)
      ((s ≫ (solutions D).arrow) ≫ snd _ _)).mp (by
        rw [← comp_lift, lift_fst_snd, Category.comp_id]
        exact Subobject.factors_comp_arrow s)
    rw [Category.assoc, ← proj, hs, app_lam, Category.assoc] at k
    exact k
  · intro h T φ
    refine (h (lift (snd _ _ ≫ φ) (fst _ _) ≫ evaluation D)).map fun S e ⟨x, hx⟩ => ?_
    have hx' : app (e ≫ φ) x = x := by
      simpa only [evaluation, comp_lift_assoc, lift_fst, lift_snd, lift_snd_assoc, app] using hx
    refine ⟨(solutions D).factorThru _ ((factors_solutions _ _).mpr hx'), ?_⟩
    rw [proj, Subobject.factorThru_arrow_assoc, lift_fst]

/-! ### Fixed-point operators -/

variable (D) in
/-- A chosen **fixed-point operator** `fix : Dᴰ → D`, with `φ(fix φ) = fix φ`. -/
structure Operator where
  /-- The chosen solution. -/
  fix : (ihom D).obj D ⟶ D
  /-- It is a solution, for every endomap in a parameter context. -/
  fixed : app (𝟙 _) fix = fix

omit [Regular C] in
theorem Operator.app_fix (s : Operator D) (φ : T ⟶ (ihom D).obj D) :
    app φ (φ ≫ s.fix) = φ ≫ s.fix := by
  have h := congrArg (φ ≫ ·) s.fixed
  simpa only [comp_app, Category.comp_id] using h

variable (D) in
/-- **A fixed-point operator is a section of `p_D`.** -/
def operatorEquiv :
    Operator D ≃ {s : (ihom D).obj D ⟶ (solutions D : C) // s ≫ proj D = 𝟙 _} where
  toFun s := ⟨(solutions D).factorThru (lift (𝟙 _) s.fix) ((factors_solutions _ _).mpr s.fixed),
    by rw [proj, Subobject.factorThru_arrow_assoc, lift_fst]⟩
  invFun s := ⟨s.val ≫ (solutions D).arrow ≫ snd _ _, by
    have h := (factors_solutions ((s.val ≫ (solutions D).arrow) ≫ fst _ _)
      ((s.val ≫ (solutions D).arrow) ≫ snd _ _)).mp (by
        rw [← comp_lift, lift_fst_snd, Category.comp_id]
        exact Subobject.factors_comp_arrow _)
    have k : s.val ≫ (solutions D).arrow ≫ fst _ _ = 𝟙 _ := s.property
    rw [Category.assoc, k, Category.assoc] at h
    exact h⟩
  left_inv s := by
    cases s
    simp only [Subobject.factorThru_arrow_assoc, lift_snd]
  right_inv s := by
    apply Subtype.ext
    apply (cancel_mono (solutions D).arrow).mp
    have k : s.val ≫ (solutions D).arrow ≫ fst _ _ = 𝟙 _ := s.property
    rw [Subobject.factorThru_arrow]
    apply CartesianMonoidalCategory.hom_ext
    · rw [lift_fst, Category.assoc, k]
    · rw [lift_snd, Category.assoc]

/-- A fixed-point operator gives the fixed-point property. -/
theorem Operator.hasFixedPoints (s : Operator D) : HasFixedPoints D := by
  have h := (operatorEquiv D s).property
  exact ⟨fun f g e => by
    have e := congrArg ((operatorEquiv D s).val ≫ ·) e
    simpa only [← Category.assoc, h, Category.id_comp] using e⟩

/-- **Leastness is further structure on a section** `s` of `p_D`, for an order on `D`: the chosen
solution of `φ` is below every solution of `φ`. -/
def IsLeastOperator (P : OmegaCat ρ) (s : Operator P.carrier) : Prop :=
  ∀ ⦃T : C⦄ (φ : T ⟶ (ihom P.carrier).obj P.carrier) (x : T ⟶ P.carrier), app φ x = x →
    P.relates (φ ≫ s.fix) x

theorem IsLeastOperator.unique {P : OmegaCat ρ} (sep : P.IsSeparated) {s t : Operator P.carrier}
    (hs : IsLeastOperator P s) (ht : IsLeastOperator P t) : s.fix = t.fix := by
  apply sep
  · simpa only [Category.id_comp] using hs (𝟙 _) t.fix t.fixed
  · simpa only [Category.id_comp] using ht (𝟙 _) s.fix s.fixed

/-! ### Lawvere's theorem -/

/-- The diagonal composite `Q → Q × Q → D^Q × Q → D → D` of the proof, for an endomap `f` in the
context `Γ`: internally it is `x ↦ f(e(x)(x))`. -/
def diagonal (e : Q ⟶ (ihom Q).obj D) (f : D ⊗ Γ ⟶ D) : Q ⊗ Γ ⟶ D :=
  ((lift (𝟙 Q) (𝟙 Q) ≫ (e ▷ Q)) ≫ lift (snd _ _) (fst _ _) ≫ (ihom.ev Q).app D) ▷ Γ ≫ f

omit [Regular C] in
theorem lift_diagonal (e : Q ⟶ (ihom Q).obj D) (f : D ⊗ Γ ⟶ D) (x : T ⟶ Q) (γ : T ⟶ Γ) :
    lift x γ ≫ diagonal e f = lift (app (x ≫ e) x) γ ≫ f := by
  rw [diagonal, ← Category.assoc, lift_whiskerRight, app]
  congr 2
  simp only [← Category.assoc, comp_lift, Category.comp_id, lift_whiskerRight, lift_snd, lift_fst]

/-- **Theorem 35.1 (Lawvere, internal form).** If `e : Q ↠ D^Q` is an epimorphism, then `p_D` is
epic. -/
theorem lawvere (ρ : SubobjectRepresentableBy Ω) (e : Q ⟶ (ihom Q).obj D) [Epi e] :
    HasFixedPoints D := by
  have he := isRegularEpi_of_epi ρ e
  refine (hasFixedPoints_iff ρ).mpr fun Γ f => ?_
  refine ((isRegularEpi_iff_locally e).mp he (lam (diagonal e f))).map
    fun S q ⟨a, ha⟩ => ⟨app (a ≫ e) a, ?_⟩
  rw [← lift_diagonal, ← app_lam (diagonal e f) q a, ha]

/-- Lawvere's theorem for a surjection `Q ↠ D^Q` in a context `A` which covers the terminal
object, that is, for a surjection which exists internally. -/
theorem lawvere_of_locally (ρ : SubobjectRepresentableBy Ω) {A : C} [IsRegularEpi (toUnit A)]
    (e : Q ⊗ A ⟶ (ihom Q).obj D)
    (he : ∀ ⦃T : C⦄ (a : T ⟶ A) (φ : T ⟶ (ihom Q).obj D),
      Locally T (fun S d => ∃ x : S ⟶ Q, lift x (d ≫ a) ≫ e = d ≫ φ)) : HasFixedPoints D := by
  refine (hasFixedPoints_iff ρ).mpr fun Γ f => ?_
  have hs : IsRegularEpi (fst Γ A) := isRegularEpi_fst Γ A
  let g : Q ⊗ (Γ ⊗ A) ⟶ D :=
    lift (app (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ e) (fst _ _)) (snd _ _ ≫ fst _ _) ≫ f
  have hg : ∀ {T : C} (x : T ⟶ Q) (z : T ⟶ Γ ⊗ A),
      lift x z ≫ g = lift (app (lift x (z ≫ snd _ _) ≫ e) x) (z ≫ fst _ _) ≫ f := by
    intro T x z
    rw [← Category.assoc, comp_lift, comp_app, lift_fst, lift_snd_assoc, ← Category.assoc,
      comp_lift, lift_fst, lift_snd_assoc]
  obtain ⟨S, q, hq, a, ha⟩ := he (snd Γ A) (lam g)
  refine ⟨S, q ≫ fst Γ A, inferInstance, app (lift a (q ≫ snd Γ A) ≫ e) a, ?_⟩
  rw [← hg, ← app_lam g q a, ha]

end FixedPoints

/-! ## Lemma 36.1: decisions -/

namespace Two

/-- Equality of `2` is decidable. -/
theorem isDecidable_eq : Truth.IsDecidable ρ (graph (𝟙 (Two.obj ρ).carrier)) := by
  have h : graph (𝟙 (Two.obj ρ).carrier) =
      Truth.equiv ρ (Two.support (fst _ _)) (Two.support (snd _ _)) := by
    refine Matrix.eq_of_pairs fun T x y => ?_
    have h₁ : ∀ {S : C} (e : S ⟶ T), (Two.support (fst _ _)).Factors (e ≫ lift x y) ↔
        Truth.Holds ρ (e ≫ x ≫ (Truth.decidable ρ).arrow) := fun e => by
      rw [Two.support, ← Truth.holds_comp, comp_lift, lift_fst_assoc, Category.assoc]
    have h₂ : ∀ {S : C} (e : S ⟶ T), (Two.support (snd _ _)).Factors (e ≫ lift x y) ↔
        Truth.Holds ρ (e ≫ y ≫ (Truth.decidable ρ).arrow) := fun e => by
      rw [Two.support, ← Truth.holds_comp, comp_lift, lift_snd_assoc, Category.assoc]
    rw [factors_graph_id, Truth.holds_equiv]
    refine ⟨fun h S e => by rw [h₁, h₂, h], fun h => ?_⟩
    refine (cancel_mono (Truth.decidable ρ).arrow).mp (Truth.ext (ρ := ρ) fun S e => ?_)
    rw [← h₁, ← h₂]
    exact h e
  rw [h]
  exact ((Two.isDecidable_support _).implies (Two.isDecidable_support _)).inf
    ((Two.isDecidable_support _).implies (Two.isDecidable_support _))

end Two

namespace FixedPoints

variable {D : C}

/-- **Lemma 36.1, in a context**: if `D` has the fixed-point property, a decision `d : D → 2`
with a parameter takes the same value at any two elements. The endomap takes `z` to `y` when
`d(z) = d(x)` and to `x` otherwise. -/
theorem decision_eq (hD : HasFixedPoints D) (d : D ⊗ Γ ⟶ (Two.obj ρ).carrier)
    (x y : T ⟶ D) (γ : T ⟶ Γ) : lift x γ ≫ d = lift y γ ≫ d := by
  let P : Subobject (D ⊗ T) :=
    pull (lift (D ◁ γ ≫ d) (snd _ _ ≫ lift x γ ≫ d)) (graph (𝟙 (Two.obj ρ).carrier))
  have hP : Truth.IsDecidable ρ P := Two.isDecidable_eq.pull _
  have hP' : ∀ {S : C} (z : S ⟶ D) (e : S ⟶ T), P.Factors (lift z e) ↔
      lift z (e ≫ γ) ≫ d = lift (e ≫ x) (e ≫ γ) ≫ d := by
    intro S z e
    simp only [P, holds_pull, comp_lift, factors_graph_id, ← Category.assoc, lift_whiskerLeft,
      lift_snd]
  let t : D ⊗ T ⟶ D := Truth.cond hP (snd _ _ ≫ y) (snd _ _ ≫ x)
  refine eq_of_locally (((hasFixedPoints_iff ρ).mp hD t).map fun S e ⟨z, hz⟩ => ?_)
  rw [← Category.assoc, ← Category.assoc, comp_lift, comp_lift]
  refine hP.hom_ext (lift z e) (fun V c hc => ?_) (fun V c hc => ?_)
  · have k := Truth.cond_pos hP (snd _ _ ≫ y) (snd _ _ ≫ x) hc
    have hz' := congrArg (c ≫ ·) hz
    simp only [t, ← Category.assoc] at hz'
    rw [k, Category.assoc, lift_snd_assoc] at hz'
    rw [comp_lift, hP'] at hc
    simp only [← Category.assoc, comp_lift] at hc hz' ⊢
    rw [← hc, hz']
  · have k := Truth.cond_neg hP (snd _ _ ≫ y) (snd _ _ ≫ x) hc
    have hz' := congrArg (c ≫ ·) hz
    simp only [t, ← Category.assoc] at hz'
    rw [k, Category.assoc, lift_snd_assoc] at hz'
    refine FiniteSums.eq_of_degenerate (Truth.degenerate_of_neg hc ?_) _ _
    rw [comp_lift, hP', ← hz']
    simp only [Category.assoc]

/-- **Lemma 36.1.** Internally, an inhabited object with the fixed-point property has only
constant maps to `2`: a decision `D × Γ → 2` factors through the projection to `Γ`. -/
theorem decision_constant (hD : HasFixedPoints D) [IsRegularEpi (toUnit D)]
    (d : D ⊗ Γ ⟶ (Two.obj ρ).carrier) : ∃! c : Γ ⟶ (Two.obj ρ).carrier, d = snd D Γ ≫ c := by
  have hs : IsRegularEpi (snd D Γ) := isRegularEpi_snd D Γ
  obtain ⟨c, hc, hu⟩ := (descends_iff (snd D Γ) d).mpr (by
    have k := decision_eq hD d (pullback.fst (snd D Γ) (snd D Γ) ≫ fst _ _)
      (pullback.snd (snd D Γ) (snd D Γ) ≫ fst _ _) (pullback.fst (snd D Γ) (snd D Γ) ≫ snd _ _)
    rw [← comp_lift, lift_fst_snd, Category.comp_id, pullback.condition, ← comp_lift,
      lift_fst_snd, Category.comp_id] at k
    exact k)
  exact ⟨c, hc.symm, fun c' hc' => hu c' hc'.symm⟩

end FixedPoints

/-! ## §37: relational fixed points -/

namespace Relational

variable {D : C}

omit [MonoidalClosed C]

/-- A relation `R ⊆ D × D` with a parameter in `Γ` is **total** when every `x` is related to some
`y`, locally. -/
def IsTotal (R : Subobject ((D ⊗ D) ⊗ Γ)) : Prop :=
  ∀ ⦃T : C⦄ (x : T ⟶ D) (γ : T ⟶ Γ),
    Locally T (fun S e => ∃ y : S ⟶ D, R.Factors (lift (lift (e ≫ x) y) (e ≫ γ)))

/-- The first projection `R → D × Γ`. -/
abbrev source (R : Subobject ((D ⊗ D) ⊗ Γ)) : (R : C) ⟶ D ⊗ Γ := R.arrow ≫ (fst D D ▷ Γ)

/-- A relation is total exactly when its first projection is a regular epimorphism. -/
theorem isTotal_iff (R : Subobject ((D ⊗ D) ⊗ Γ)) : IsTotal R ↔ IsRegularEpi (source R) := by
  rw [isRegularEpi_iff_locally]
  constructor
  · intro h T z
    refine (h (z ≫ fst _ _) (z ≫ snd _ _)).map fun S e ⟨y, hy⟩ => ⟨R.factorThru _ hy, ?_⟩
    rw [Subobject.factorThru_arrow_assoc, lift_whiskerRight, lift_fst, ← comp_lift,
      lift_comp_fst_snd]
  · intro h T x γ
    refine (h (lift x γ)).map fun S e ⟨r, hr⟩ =>
      ⟨r ≫ R.arrow ≫ fst _ _ ≫ snd _ _, (factors_iff_arrow ..).mpr ⟨r, ?_⟩⟩
    have h₁ := congrArg (· ≫ fst D Γ) hr
    have h₂ := congrArg (· ≫ snd D Γ) hr
    simp only [Category.assoc, whiskerRight_fst, whiskerRight_snd, lift_fst, lift_snd] at h₁ h₂
    apply CartesianMonoidalCategory.hom_ext
    · apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, lift_fst, h₁]
      · simp only [Category.assoc, lift_fst, lift_snd]
    · simp only [Category.assoc, lift_snd, h₂]

/-- A relation is total exactly when its first projection is epic. -/
theorem isTotal_iff_epi (ρ : SubobjectRepresentableBy Ω) (R : Subobject ((D ⊗ D) ⊗ Γ)) :
    IsTotal R ↔ Epi (source R) := by
  rw [isTotal_iff, epi_iff_isRegularEpi ρ]

/-- The diagonal of `D` over a parameter object. -/
abbrev diag (D Γ : C) : D ⊗ Γ ⟶ (D ⊗ D) ⊗ Γ := lift (𝟙 D) (𝟙 D) ▷ Γ

/-- `Fix(R)`, the pullback of `R` along the diagonal. -/
def fixedPoints (R : Subobject ((D ⊗ D) ⊗ Γ)) : Subobject (D ⊗ Γ) := pull (diag D Γ) R

theorem isPullback (R : Subobject ((D ⊗ D) ⊗ Γ)) :
    IsPullback (Subobject.pullbackπ (diag D Γ) R) (fixedPoints R).arrow R.arrow (diag D Γ) :=
  Subobject.isPullback (diag D Γ) R

theorem factors_fixedPoints (R : Subobject ((D ⊗ D) ⊗ Γ)) (x : T ⟶ D) (γ : T ⟶ Γ) :
    (fixedPoints R).Factors (lift x γ) ↔ R.Factors (lift (lift x x) γ) := by
  rw [fixedPoints, holds_pull, lift_whiskerRight, comp_lift, Category.comp_id]

/-- **Total relations on `D` have fixed points**: the object `Fix(R)` of every total relation with
a parameter is inhabited over the parameter. -/
def HasFixedPoints (D : C) : Prop :=
  ∀ ⦃Γ : C⦄ (R : Subobject ((D ⊗ D) ⊗ Γ)), IsTotal R →
    Locally Γ (fun S e => ∃ x : S ⟶ D, R.Factors (lift (lift x x) e))

/-- The relational fixed-point property, in terms of `Fix(R) → Γ`. -/
theorem hasFixedPoints_iff : HasFixedPoints D ↔ ∀ ⦃Γ : C⦄ (R : Subobject ((D ⊗ D) ⊗ Γ)),
    IsTotal R → IsRegularEpi ((fixedPoints R).arrow ≫ snd D Γ) := by
  refine forall_congr' fun Γ => forall_congr' fun R => ?_
  constructor
  · intro h hR
    refine (isRegularEpi_iff_locally _).mpr fun T γ => ?_
    obtain ⟨S, e, he, x, hx⟩ := h hR
    refine ⟨pullback e γ, pullback.snd e γ, inferInstance,
      (fixedPoints R).factorThru (lift (pullback.fst e γ ≫ x) (pullback.fst e γ ≫ e)) ?_, ?_⟩
    · rw [factors_fixedPoints, ← comp_lift, ← comp_lift]
      exact holds_precomp hx _
    · rw [Subobject.factorThru_arrow_assoc, lift_snd, pullback.condition]
  · intro h hR
    refine ((isRegularEpi_iff_locally _).mp (h hR) (𝟙 Γ)).map fun S e ⟨s, hs⟩ =>
      ⟨s ≫ (fixedPoints R).arrow ≫ fst _ _, ?_⟩
    rw [Category.comp_id] at hs
    rw [← factors_fixedPoints]
    refine (factors_iff_arrow ..).mpr ⟨s, ?_⟩
    apply CartesianMonoidalCategory.hom_ext
    · rw [lift_fst, Category.assoc]
    · rw [lift_snd, Category.assoc, hs]

/-- The graph of an endomap is a total relation, whose fixed points are those of the map. -/
theorem HasFixedPoints.functional (hD : HasFixedPoints D) (f : D ⊗ Γ ⟶ D) :
    Locally Γ (fun S e => ∃ x : S ⟶ D, lift x e ≫ f = x) := by
  refine (hD (pull (lift (lift (fst _ _ ≫ fst _ _) (snd _ _) ≫ f) (fst _ _ ≫ snd _ _))
    (graph (𝟙 D))) fun T x γ => Locally.here ⟨lift x γ ≫ f, ?_⟩).map fun S e ⟨x, hx⟩ => ⟨x, ?_⟩
  · simp only [holds_pull, comp_lift, comp_lift_assoc, lift_fst_assoc, lift_fst, lift_snd,
      factors_graph_id, Category.id_comp]
  · simpa only [holds_pull, comp_lift, comp_lift_assoc, lift_fst_assoc, lift_fst, lift_snd,
      factors_graph_id] using hx

/-! ### Proposition 37.1 -/

variable {B : C}

/-- The regular image of `(q, h) : B → D × D`, for an arrow `h` with a parameter. -/
def graphImage (q : B ⟶ D) (h : B ⊗ Γ ⟶ D) : Subobject ((D ⊗ D) ⊗ Γ) :=
  (Subobject.«exists» (lift (lift (fst B Γ ≫ q) h) (snd B Γ))).obj ⊤

/-- `R(p, p') ⇔ ∃b. q(b) = p ∧ h(b) = p'`. -/
theorem holds_graphImage (q : B ⟶ D) (h : B ⊗ Γ ⟶ D) (p p' : T ⟶ D) (γ : T ⟶ Γ) :
    (graphImage q h).Factors (lift (lift p p') γ) ↔ Locally T (fun S e => ∃ b : S ⟶ B,
      b ≫ q = e ≫ p ∧ lift b (e ≫ γ) ≫ h = e ≫ p') := by
  rw [graphImage, holds_image]
  constructor
  · refine fun k => k.map fun S e ⟨z, hz⟩ => ⟨z ≫ fst _ _, ?_, ?_⟩
    · have k := congrArg (· ≫ fst _ _ ≫ fst _ _) hz
      simpa only [Category.assoc, lift_fst_assoc, lift_fst] using k
    · have k₁ := congrArg (· ≫ fst _ _ ≫ snd _ _) hz
      have k₂ := congrArg (· ≫ snd _ _) hz
      simp only [Category.assoc, lift_fst_assoc, lift_snd] at k₁ k₂
      rw [← k₂, ← comp_lift, lift_fst_snd, Category.comp_id, k₁]
  · refine fun k => k.map fun S e ⟨b, h₁, h₂⟩ => ⟨lift b (e ≫ γ), ?_⟩
    simp only [comp_lift, lift_fst_assoc, lift_snd, h₁, h₂]

/-- The first projection of the image is epic when `q` is. -/
theorem isTotal_graphImage (q : B ⟶ D) [IsRegularEpi q] (h : B ⊗ Γ ⟶ D) :
    IsTotal (graphImage q h) := fun T x γ => by
  let r := localRepresentative q x
  have := r.isRegularEpi
  refine ⟨r.context, r.cover, r.isRegularEpi, lift r.representative (r.cover ≫ γ) ≫ h, ?_⟩
  rw [holds_graphImage]
  exact Locally.here ⟨r.representative, by rw [r.comm, Category.id_comp], by
    rw [Category.id_comp, Category.id_comp]⟩

/-- **Proposition 37.1 (Relational transport).** Let `q : B ↠ D` be epic and `h : B → D`, with a
parameter. If total relations on `D` have fixed points, there is internally `b : B` with
`q(b) = h(b)`. -/
theorem transport (ρ : SubobjectRepresentableBy Ω) (hD : HasFixedPoints D) (q : B ⟶ D) [Epi q]
    (h : B ⊗ Γ ⟶ D) : Locally Γ (fun S e => ∃ b : S ⟶ B, b ≫ q = lift b e ≫ h) := by
  have := isRegularEpi_of_epi ρ q
  refine (hD (graphImage q h) (isTotal_graphImage q h)).bind fun S e ⟨x, hx⟩ => ?_
  refine ((holds_graphImage ..).mp hx).map fun V d ⟨b, h₁, h₂⟩ => ⟨b, h₁.trans h₂.symm⟩

/-- In particular, for `t : B → B` there is internally `b` with `q(b) = q(t(b))`. -/
theorem transport_endo (ρ : SubobjectRepresentableBy Ω) (hD : HasFixedPoints D) (q : B ⟶ D)
    [Epi q] (t : B ⊗ Γ ⟶ B) :
    Locally Γ (fun S e => ∃ b : S ⟶ B, b ≫ q = (lift b e ≫ t) ≫ q) := by
  simpa only [Category.assoc] using transport ρ hD q (t ≫ q)

end Relational

end EffectiveDomainTheory
