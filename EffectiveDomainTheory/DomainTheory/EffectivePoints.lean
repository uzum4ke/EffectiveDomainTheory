import EffectiveDomainTheory.DomainTheory.EffectiveDcpos
import EffectiveDomainTheory.Semidecidability.Rosolini

/-!
# Effective points (§14: Definition 14.1, Proposition 14.2, Lemma 14.3)

For an observed object `(D, O_D)` let `ε_D : D → Ω^{O_D}` be the transpose of evaluation
`O_D × D → Ω`. The object of effective points is the pullback (Definition 14.1)

  `PtΣ(D) → Σ^{O_D}`
  `   ↓          ↓`
  `   D  ──ε_D──→ Ω^{O_D}`.

Here it is built literally with the internal exponential `ihom O_D` and the mono
`Σ^{O_D} ↪ Ω^{O_D}`. By transposition, a generalized element `x : S → D` factors through
`PtΣ(D)` exactly when the evaluation `(U, s) ↦ ⟦U(x s)⟧` on `O_D × S` factors through
`Σ`. Equivalently, `⟦U(x)⟧ ∈ Σ` holds for every observation `U` in every context. The
induced evaluation `Obs_D : O_D × PtΣ(D) → Σ` is the uncurried top edge.

Proposition 14.2: effective points form a functor, with `Obs_E(PtΣ(f) x, V) = Obs_D(x, f* V)`.

Lemma 14.3 (testing generators in context): when `O_D = clΣ(G)`, it suffices that the
evaluation is `Σ`-valued on `S × G`. In context `s : S` the upper predicates `U` with
`⟦U(x s)⟧ ∈ Σ` form an observation structure, since `Σ` is a dominance and overt unions
are restricted existentials. It contains `G`, hence `clΣ(G)` by minimality, and the
closure commutes with substitution of the parameter.
-/

noncomputable section

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality IndexedLogic InternalLogic

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω Γ Δ Θ : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}

namespace Points

omit [CartesianMonoidalCategory C] [MonoidalClosed C] in
theorem pull_pull (f : Γ ⟶ Δ) (g : Δ ⟶ Θ) (Q : Subobject Θ) :
    pull f (pull g Q) = pull (f ≫ g) Q :=
  eq_of_holds fun _ k => by simp only [holds_pull, Category.assoc]

omit [CartesianMonoidalCategory C] [MonoidalClosed C] in
theorem homEquiv_symm_pull (k : Γ ⟶ Δ) (φ : Subobject Δ) :
    ρ.homEquiv.symm (pull k φ) = k ≫ ρ.homEquiv.symm φ := by
  apply ρ.homEquiv.symm_apply_eq.mpr
  exact ((ρ.homEquiv_comp k (ρ.homEquiv.symm φ)).trans
    (congrArg (Subobject.pullback k).obj (ρ.homEquiv.apply_symm_apply φ))).symm

variable (P : OmegaCat ρ)

/-- The truth value `⟦U(x)⟧` of an upper predicate at a point, as a subobject of the
context. -/
abbrev value (x : Γ ⟶ P.carrier) (U : Γ ⟶ (Upper.obj P).carrier) : Subobject Γ :=
  pull (lift x U) (Upper.family P)

variable {P}

theorem factors_value (x : Γ ⟶ P.carrier) (U : Γ ⟶ (Upper.obj P).carrier) (k : Δ ⟶ Γ) :
    (value P x U).Factors k ↔ Upper.Mem P (k ≫ x) (k ≫ U) := by
  rw [holds_pull, comp_lift]

theorem pull_value (k : Δ ⟶ Γ) (x : Γ ⟶ P.carrier) (U : Γ ⟶ (Upper.obj P).carrier) :
    pull k (value P x U) = value P (k ≫ x) (k ≫ U) := by
  rw [pull_pull, comp_lift]

theorem value_comap {Q : OmegaCat ρ} (f : P ⟶ Q) (y : Γ ⟶ P.carrier)
    (V : Γ ⟶ (Upper.obj Q).carrier) :
    value Q (y ≫ f.arrow) V = value P y (V ≫ Upper.comap f) :=
  eq_of_holds fun _ k => by
    rw [factors_value, factors_value, ← Category.assoc k V, Upper.mem_comap, Category.assoc]

theorem value_constant (y : Γ ⟶ P.carrier) (t : Γ ⟶ Ω) :
    value P y (t ≫ Upper.constant P) = ρ.homEquiv t :=
  eq_of_holds fun _ k => by
    rw [factors_value, ← Category.assoc, Upper.mem_constant, ← Truth.pull_value, holds_pull]

theorem value_top (y : Γ ⟶ P.carrier) : value P y (toUnit Γ ≫ Upper.top P) = ⊤ :=
  eq_of_holds fun _ k => by
    rw [factors_value, ← Category.assoc]
    exact iff_of_true (Upper.mem_top _ _ _) (holds_top _)

theorem value_meet (y : Γ ⟶ P.carrier) (U V : Γ ⟶ (Upper.obj P).carrier) :
    value P y (lift U V ≫ Upper.meet P) = value P y U ⊓ value P y V :=
  eq_of_holds fun _ k => by
    rw [holds_inf, factors_value, factors_value, factors_value, comp_lift_assoc,
      Upper.mem_meet]

/-- The evaluation at a union over an overt subfamily is the restricted existential. -/
theorem value_union (y : Γ ⟶ P.carrier) (S : Subobject ((Upper.obj P).carrier ⊗ Γ)) :
    value P y (Upper.union P S) = (Subobject.«exists» (S.arrow ≫ snd _ _)).obj
      (value P ((S.arrow ≫ snd _ _) ≫ y) (S.arrow ≫ fst _ _)) :=
  eq_of_holds fun _ k => by
    rw [factors_value, Upper.mem_union, holds_exists]
    constructor
    · intro h
      refine h.map fun _ e ⟨U, hU, hyU⟩ => ?_
      refine ⟨S.factorThru (lift U (e ≫ k)) hU, ?_, ?_⟩
      · rw [← Category.assoc, Subobject.factorThru_arrow, lift_snd]
      · have h1 : S.factorThru (lift U (e ≫ k)) hU ≫ S.arrow = lift U (e ≫ k) :=
          Subobject.factorThru_arrow _ _ _
        rw [factors_value]
        simpa only [Category.assoc, reassoc_of% h1, lift_fst, lift_snd_assoc] using hyU
    · intro h
      refine h.map fun _ e ⟨a, ha, hW⟩ => ?_
      refine ⟨a ≫ S.arrow ≫ fst _ _, ?_, ?_⟩
      · change S.Factors (lift (a ≫ S.arrow ≫ fst _ _) (e ≫ k))
        rw [← ha, ← comp_lift, ← comp_lift, lift_fst_snd, Category.comp_id]
        exact Subobject.factors_comp_arrow _
      · rw [factors_value, ← Category.assoc a, ha] at hW
        simpa only [Category.assoc] using hW

variable (P) (O : Subobject (Upper.obj P).carrier)

/-- The evaluation relation `{(U, x) | U(x)}` on `O_D × D`. -/
def evaluation : Subobject ((O : C) ⊗ P.carrier) :=
  value P (snd _ _) (fst _ _ ≫ O.arrow)

/-- `ε_D : D → Ω^{O_D}`, the transpose of evaluation. -/
def profile : P.carrier ⟶ (ihom (O : C)).obj Ω :=
  MonoidalClosed.curry (ρ.homEquiv.symm (evaluation P O))

variable (σ)

/-- Definition 14.1: the object of effective points, the pullback of
`Σ^{O_D} ↪ Ω^{O_D}` along `ε_D`. -/
def points : Subobject P.carrier :=
  pull (profile P O) (Subobject.mk ((ihom (O : C)).map σ.arrow))

/-- The top edge `j_D : PtΣ(D) → Σ^{O_D}` of the defining square. -/
def pointsTop : (points σ P O : C) ⟶ (ihom (O : C)).obj σ :=
  Subobject.pullbackπ (profile P O) (Subobject.mk ((ihom (O : C)).map σ.arrow)) ≫
    (Subobject.underlyingIso ((ihom (O : C)).map σ.arrow)).hom

/-- Definition 14.1: the defining pullback square. -/
theorem points_isPullback :
    IsPullback (pointsTop σ P O) (points σ P O).arrow ((ihom (O : C)).map σ.arrow)
      (profile P O) :=
  IsPullback.of_iso (Subobject.isPullback (profile P O)
      (Subobject.mk ((ihom (O : C)).map σ.arrow)))
    (Iso.refl _) (Subobject.underlyingIso _) (Iso.refl _) (Iso.refl _)
    (Category.id_comp _).symm ((Category.comp_id _).trans (Category.id_comp _).symm)
    (by simp) (by simp)

/-- The induced evaluation `Obs_D : O_D × PtΣ(D) → Σ`. -/
def observe : (O : C) ⊗ (points σ P O : C) ⟶ (σ : C) :=
  MonoidalClosed.uncurry (pointsTop σ P O)

variable {σ P O}

theorem pull_evaluation (x : Γ ⟶ P.carrier) :
    pull ((O : C) ◁ x) (evaluation P O) = value P (snd _ _ ≫ x) (fst _ _ ≫ O.arrow) := by
  rw [evaluation, pull_value, whiskerLeft_snd, whiskerLeft_fst_assoc]

/-- By transposition: `x` factors through `PtΣ(D)` iff its evaluation on `O_D × S` is
`Σ`-valued. -/
theorem factors_points_iff_admissible (x : Γ ⟶ P.carrier) :
    (points σ P O).Factors x ↔ Admissible ρ σ (pull ((O : C) ◁ x) (evaluation P O)) := by
  rw [points, holds_pull, Subobject.mk_factors_iff, admissible_iff_factor, homEquiv_symm_pull]
  have hx : x ≫ profile P O =
      MonoidalClosed.curry ((O : C) ◁ x ≫ ρ.homEquiv.symm (evaluation P O)) :=
    (MonoidalClosed.curry_natural_left _ _).symm
  rw [hx]
  constructor
  · rintro ⟨y, hy⟩
    let y' : Γ ⟶ (ihom (O : C)).obj σ := y
    have hy' : y' ≫ (ihom (O : C)).map σ.arrow = _ := hy
    refine ⟨MonoidalClosed.uncurry y', ?_⟩
    rw [← MonoidalClosed.uncurry_natural_right, hy', MonoidalClosed.uncurry_curry]
  · rintro ⟨f, hf⟩
    refine ⟨(MonoidalClosed.curry f : Γ ⟶ (ihom (O : C)).obj σ), ?_⟩
    change MonoidalClosed.curry f ≫ (ihom (O : C)).map σ.arrow = _
    rw [← MonoidalClosed.curry_natural_right, hf]

/-- Effective points in context: `⟦U(x)⟧ ∈ Σ` for every observation `U`. -/
theorem factors_points_iff (x : Γ ⟶ P.carrier) :
    (points σ P O).Factors x ↔ ∀ ⦃T : C⦄ (e : T ⟶ Γ) (U : T ⟶ (Upper.obj P).carrier),
      O.Factors U → Admissible ρ σ (value P (e ≫ x) U) := by
  rw [factors_points_iff_admissible, pull_evaluation]
  constructor
  · intro h T e U hU
    have h' : Admissible ρ σ (pull (lift (O.factorThru U hU) e)
        (value P (snd _ _ ≫ x) (fst _ _ ≫ O.arrow))) := admissible_pullback ρ σ _ h
    rwa [pull_value, lift_snd_assoc, lift_fst_assoc, Subobject.factorThru_arrow] at h'
  · intro h
    exact h (snd _ _) (fst _ _ ≫ O.arrow) (Subobject.factors_comp_arrow _)

theorem observe_arrow :
    observe σ P O ≫ σ.arrow =
      (O : C) ◁ (points σ P O).arrow ≫ ρ.homEquiv.symm (evaluation P O) := by
  rw [observe, ← MonoidalClosed.uncurry_natural_right, (points_isPullback σ P O).w,
    MonoidalClosed.uncurry_natural_left, profile, MonoidalClosed.uncurry_curry]

/-- `Obs_D(x, U)` is the truth value `⟦U(x)⟧`, now landing in `Σ`. -/
theorem observe_value (U : Γ ⟶ (O : C)) (x : Γ ⟶ (points σ P O : C)) :
    lift U x ≫ observe σ P O ≫ σ.arrow =
      ρ.homEquiv.symm (value P (x ≫ (points σ P O).arrow) (U ≫ O.arrow)) := by
  have h : value P (x ≫ (points σ P O).arrow) (U ≫ O.arrow) =
      pull (lift U x) (pull ((O : C) ◁ (points σ P O).arrow) (evaluation P O)) := by
    rw [pull_evaluation, pull_value, lift_snd_assoc, lift_fst_assoc]
  rw [h, homEquiv_symm_pull, homEquiv_symm_pull, observe_arrow]

/-- The locus `{(U, s) | ⟦U(x s)⟧ ∈ Σ}` of observations that are `Σ`-valued at `x`. -/
def sigmaLocus (x : Γ ⟶ P.carrier) : Subobject ((Upper.obj P).carrier ⊗ Γ) :=
  inSigma ρ σ (value P (snd _ _ ≫ x) (fst _ _))

theorem holds_sigmaLocus (x : Γ ⟶ P.carrier) (U : Δ ⟶ (Upper.obj P).carrier) (j : Δ ⟶ Γ) :
    Family.Holds (sigmaLocus (σ := σ) x) U j ↔ Admissible ρ σ (value P (j ≫ x) U) := by
  change (inSigma ρ σ _).Factors (lift U j) ↔ _
  rw [inSigma_factors, pull_value, lift_snd_assoc, lift_fst]

/-- Lemma 14.3, the internal step: if `Σ` is a dominance, the observations that are
`Σ`-valued at `x` form an observation structure in context. -/
theorem sigmaLocus_isObservation (D : IsDominance ρ σ) (x : Γ ⟶ P.carrier) :
    IsObservation σ P (sigmaLocus (σ := σ) x) where
  constant j s := by
    rw [holds_sigmaLocus, ← Category.assoc, value_constant]
    exact ⟨s, rfl⟩
  top j := by
    rw [holds_sigmaLocus, value_top]
    exact D.total _
  meet j U V hU hV := by
    rw [holds_sigmaLocus] at hU hV ⊢
    rw [value_meet]
    exact admissible_inf D hU hV
  union j S hS ho := by
    rw [holds_sigmaLocus, value_union]
    apply ho.preservesSemidecidable
    have hmem : Family.Holds S (S.arrow ≫ fst _ _) (S.arrow ≫ snd _ _) := by
      change S.Factors (lift (S.arrow ≫ fst _ _) (S.arrow ≫ snd _ _))
      rw [← comp_lift, lift_fst_snd, Category.comp_id]
      exact Subobject.factors_self S
    have h := (holds_sigmaLocus ..).mp (hS _ _ hmem)
    simpa only [Category.assoc] using h

end Points

open Points

/-- Lemma 14.3 (testing generators in context): for `O_D = clΣ(G)`, a parameterized family
`x : S → D` factors through `PtΣ(D)` iff its evaluation is `Σ`-valued on `S × G`. The
factorization is unique because `PtΣ(D) ↪ D` is monic. -/
theorem factors_points_generated_iff (D : IsDominance ρ σ) {P : OmegaCat ρ}
    {G : Subobject (Upper.obj P).carrier} (x : Γ ⟶ P.carrier) :
    (points σ P (generated σ P G)).Factors x ↔
      ∀ ⦃T : C⦄ (e : T ⟶ Γ) (U : T ⟶ (Upper.obj P).carrier),
        G.Factors U → Admissible ρ σ (value P (e ≫ x) U) := by
  rw [factors_points_iff]
  constructor
  · intro h T e U hU
    exact h e U (Subobject.factors_of_le U (le_generated G) hU)
  · intro h T e U hU
    have hU' : Family.Holds (closure σ P (Family.changeParam (globalFamily G) (toUnit Γ))) U e := by
      rw [← closure_substitute, Family.holds_changeParam, ← globalFamily_generated,
        holds_globalFamily]
      exact hU
    have hc := closure_le (sigmaLocus_isObservation D x) (fun _ V j hV => by
      rw [Family.holds_changeParam, holds_globalFamily] at hV
      exact (holds_sigmaLocus ..).mpr (h j V hV)) hU'
    exact (holds_sigmaLocus ..).mp hc

namespace ObservedPreorder

/-- The effective points of an observed preorder. -/
abbrev points (X : ObservedPreorder ρ σ) : Subobject X.carrier.carrier :=
  Points.points σ X.carrier X.obs

theorem points_map_factors {X Y : ObservedPreorder ρ σ} (f : X ⟶ Y) :
    Y.points.Factors (X.points.arrow ≫ f.map.arrow) := by
  rw [factors_points_iff]
  intro T e U hU
  rw [← Category.assoc, value_comap]
  exact (factors_points_iff _).mp (Subobject.factors_self _) e _ (f.preserves U hU)

/-- Proposition 14.2: effective points define a functor `PtΣ`. -/
abbrev pointsFunctor : ObservedPreorder ρ σ ⥤ C where
  obj X := (X.points : C)
  map {X Y} f := Y.points.factorThru (X.points.arrow ≫ f.map.arrow) (points_map_factors f)
  map_id X := (cancel_mono X.points.arrow).mp (by
    rw [Subobject.factorThru_arrow, id_map, OmegaFunctor.arrow_id, Category.id_comp,
      Category.comp_id])
  map_comp f g := (cancel_mono _).mp (by
    rw [Subobject.factorThru_arrow, Category.assoc, Subobject.factorThru_arrow,
      ← Category.assoc, Subobject.factorThru_arrow, Category.assoc, comp_map,
      OmegaFunctor.arrow_comp])

@[reassoc (attr := simp)] theorem pointsFunctor_map_arrow {X Y : ObservedPreorder ρ σ}
    (f : X ⟶ Y) : pointsFunctor.map f ≫ Y.points.arrow = X.points.arrow ≫ f.map.arrow :=
  Subobject.factorThru_arrow _ _ (points_map_factors f)

/-- Inverse image restricted to the specified observations, `f* : O_E → O_D`. -/
def obsComap {X Y : ObservedPreorder ρ σ} (f : X ⟶ Y) : (Y.obs : C) ⟶ (X.obs : C) :=
  X.obs.factorThru (Y.obs.arrow ≫ Upper.comap f.map)
    (f.preserves _ (Subobject.factors_self _))

@[reassoc (attr := simp)] theorem obsComap_arrow {X Y : ObservedPreorder ρ σ} (f : X ⟶ Y) :
    obsComap f ≫ X.obs.arrow = Y.obs.arrow ≫ Upper.comap f.map :=
  Subobject.factorThru_arrow _ _ _

/-- Proposition 14.2: `Obs_E(PtΣ(f)(x), V) = Obs_D(x, f* V)`. -/
theorem observe_map {X Y : ObservedPreorder ρ σ} (f : X ⟶ Y) (V : Γ ⟶ (Y.obs : C))
    (x : Γ ⟶ (X.points : C)) :
    lift V (x ≫ pointsFunctor.map f) ≫ observe σ Y.carrier Y.obs =
      lift (V ≫ obsComap f) x ≫ observe σ X.carrier X.obs := by
  apply (cancel_mono σ.arrow).mp
  rw [Category.assoc, Category.assoc, observe_value, observe_value, Category.assoc,
    pointsFunctor_map_arrow, ← Category.assoc, value_comap]
  have h : (V ≫ obsComap f) ≫ X.obs.arrow = (V ≫ Y.obs.arrow) ≫ Upper.comap f.map := by
    rw [Category.assoc, obsComap_arrow, Category.assoc]
  exact congrArg (fun W => ρ.homEquiv.symm (value X.carrier (x ≫ X.points.arrow) W)) h.symm

end ObservedPreorder

/-- Proposition 14.2: effective points of effective dcpos. -/
abbrev EffectiveDcpo.pointsFunctor : EffectiveDcpo ρ σ ⥤ C :=
  Monad.forget _ ⋙ ObservedPreorder.pointsFunctor

end EffectiveDomainTheory
