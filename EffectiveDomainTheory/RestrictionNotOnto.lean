import EffectiveDomainTheory.ChuRepresentation
import EffectiveDomainTheory.SetDcpos

/-!
# Why the restriction map need not be onto (Remark 6.6)

This file works in the model in sets, which the standalone manuscript, *Synthetic Computability via
Effective Domain Theory*, does not use. It is an extension (see the Extensions section of
`docs/standalone-index.md`), and its numbers refer to the earlier manuscript *Synthetic Algorithmic
Information and Randomness*. The standalone's Remark 31.4 uses a different example, in `Eff`.

In Set, `Σ = Ω = 2` (`SetModel.sigma_eq_top`). Take the two-element chain `D = 1⊥` with its
Scott observations (`SetModel.oneLift`).

* Every point is effective (`SetModel.oneLift_points`).
* The predicate selecting the bottom element is not upper, so it is not the restriction of any
  observation (`SetModel.not_exists_restrictObs_eq_botName`): `R_D : O_D → Σ^{P_D}` is not onto
  (`SetModel.not_epi_restrictObs`).
* The extension criterion (Theorem 6.5) is proved for every model, so it is valid here. For the
  exchange of the two points both of its sides fail: the exchange does not extend
  (`SetModel.not_extends_swap`), and no `g` makes (6.6) commute, since `g({⊤})` would select `⊥`
  without containing `⊤` (`SetModel.not_exists_square_swap`, using the Scott open
  `SetModel.topObs`). A claim that every map of effective-point objects extends fails
  (`SetModel.not_forall_extends`).

The first step is model-independent: a value of the pairing `Obs_D(x, U)` holds exactly when
`x ∈ U` (`Points.holds_observe`), so if `R_D(u)` is the name of `χ : P_D → Σ` then
`x ∈ u ⇔ χ(x)` (`ObservedPreorder.mem_iff_of_restrictObs_eq`), and `χ` inherits upward closure.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open IndexedLogic

section General

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω Γ T : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}

namespace Points

variable {P : OmegaCat ρ} {O : Subobject (Upper.obj P).carrier}

/-- A value of the pairing holds exactly when the point lies in the observation. -/
theorem holds_observe (U : Γ ⟶ (O : C)) (x : Γ ⟶ (points σ P O : C)) :
    Truth.Holds ρ (lift U x ≫ observe σ P O ≫ σ.arrow) ↔
      Upper.Mem P (x ≫ (points σ P O).arrow) (U ≫ O.arrow) := by
  have h := Truth.holds_name (ρ := ρ) (value P (x ≫ (points σ P O).arrow) (U ≫ O.arrow)) (𝟙 Γ)
  rw [Category.id_comp, factors_value, Category.id_comp, Category.id_comp] at h
  rw [observe_value]
  exact h

end Points

namespace ObservedPreorder

/-- If `R_X(u)` is the name of `χ : P_X → Σ`, then `x ∈ u ⇔ χ(x)` for every effective point. -/
theorem mem_iff_of_restrictObs_eq {X : ObservedPreorder ρ σ} {u : 𝟙_ C ⟶ (X.obs : C)}
    {χ : (X.points : C) ⟶ (σ : C)}
    (hu : u ≫ restrictObs X = MonoidalClosed.curry (fst _ _ ≫ χ)) (x : T ⟶ (X.points : C)) :
    Upper.Mem X.carrier (x ≫ X.points.arrow) ((toUnit T ≫ u) ≫ X.obs.arrow) ↔
      Truth.Holds ρ (x ≫ χ ≫ σ.arrow) := by
  have e := restrictObs_ev X (toUnit T ≫ u) x
  rw [Category.assoc, hu, Code.curry_ev, lift_fst_assoc] at e
  rw [← Points.holds_observe, ← Category.assoc x χ, e, Category.assoc]

end ObservedPreorder

end General

namespace SetModel

open ObservedPreorder (underlying restrictObs)

/-! ## The two-element chain `1⊥` -/

/-- The two-element chain `1⊥ = {⊥ < ⊤}`. -/
inductive OneLift : Type u
  | bot
  | top

namespace OneLift

/-- `⊥` is below everything; `⊤` is below only itself. -/
def le : OneLift.{u} → OneLift.{u} → Prop
  | bot, _ => True
  | top, top => True
  | top, bot => False

instance : PartialOrder OneLift.{u} where
  le := le
  le_refl := by rintro (_ | _) <;> trivial
  le_trans := by
    rintro (_ | _) (_ | _) (_ | _) hab hbc <;> trivial
  le_antisymm := by
    rintro (_ | _) (_ | _) hab hba
    all_goals first
      | rfl
      | exact (hab : False).elim
      | exact (hba : False).elim

theorem bot_le (a : OneLift.{u}) : bot ≤ a := trivial

theorem le_top (a : OneLift.{u}) : a ≤ top := by
  cases a <;> trivial

theorem not_top_le_bot : ¬ (top.{u} ≤ bot) := id

/-- The supremum of a nonempty subset: `⊤` if it is a member, otherwise `⊥`. -/
def sup (S : Set OneLift.{u}) : OneLift.{u} :=
  open Classical in if top ∈ S then top else bot

theorem isLUB_sup {S : Set OneLift.{u}} : IsLUB S (sup S) := by
  classical
  unfold sup
  split_ifs with h
  · exact ⟨fun a _ => le_top a, fun b hb => hb h⟩
  · refine ⟨fun a ha => ?_, fun b _ => bot_le b⟩
    cases a
    · exact le_refl _
    · exact absurd ha h

theorem eq_top_of_top_le {a : OneLift.{u}} (h : top ≤ a) : a = top := by
  cases a
  · exact (not_top_le_bot h).elim
  · rfl

theorem mem_of_sup_eq_top {S : Set OneLift.{u}} (h : sup S = top) : top ∈ S := by
  classical
  by_contra hS
  simp [sup, hS] at h

/-- Directed suprema in `1⊥`. -/
def directedSup : DirectedSup OneLift.{u} := ⟨sup, fun _ _ _ => isLUB_sup⟩

/-- The exchange `⊥ ↔ ⊤`; it is not monotone. -/
def swap : OneLift.{u} → OneLift.{u}
  | bot => top
  | top => bot

end OneLift

open OneLift

/-- `1⊥` as an internal dcpo of the Set model. -/
abbrev oneLiftDcpo : Ideal.Algebra truthRepresentation.{u} := toDcpo OneLift.directedSup.{u}

/-- **Remark 6.6**: `D = 1⊥` with its Scott observations. -/
abbrev oneLift : ObservedDcpo truthRepresentation.{u} sigma.{u} :=
  ObservedDcpo.allScott oneLiftDcpo

/-- **Remark 6.6**: every point of `1⊥` is effective. -/
theorem oneLift_points : (underlying oneLift.{u}).points = ⊤ :=
  points_eq_top sigma_eq_top _

/-- The effective point at `a`. -/
def pt (a : OneLift.{u}) : 𝟙_ (Type u) ⟶ ((underlying oneLift.{u}).points : Type u) :=
  (underlying oneLift).points.factorThru (point a) (by
    rw [oneLift_points]
    exact Subobject.top_factors _)

@[simp] theorem pt_arrow (a : OneLift.{u}) :
    pt a ≫ (underlying oneLift.{u}).points.arrow = point a :=
  Subobject.factorThru_arrow _ _ _

theorem pt_relates : (underlying oneLift.{u}).carrier.relates
    (pt bot ≫ (underlying oneLift).points.arrow) (pt top ≫ (underlying oneLift).points.arrow) := by
  rw [pt_arrow, pt_arrow]
  exact (ofOrder_relates _ _).mpr fun _ => bot_le _

/-! ## `R_D` is not onto -/

/-- The predicate selecting the bottom element, `χ(x) ⇔ x = ⊥`. -/
def botPredicate : ((underlying oneLift.{u}).points : Type u) ⟶ (sigma.{u} : Type u) :=
  sigma.factorThru (TypeCat.ofHom fun p =>
      ULift.up ((underlying oneLift.{u}).points.arrow p = (bot : OneLift.{u})))
    (Subobject.factors_of_le _ sigma_eq_top.symm.le (Subobject.top_factors _))

theorem holds_botPredicate (x : 𝟙_ (Type u) ⟶ ((underlying oneLift.{u}).points : Type u)) :
    Truth.Holds truthRepresentation (x ≫ botPredicate ≫ sigma.arrow) ↔
      x ≫ (underlying oneLift.{u}).points.arrow = point bot := by
  rw [holds_iff, botPredicate, Subobject.factorThru_arrow]
  constructor
  · intro h
    ext γ
    exact h γ
  · intro h γ
    exact ConcreteCategory.congr_hom h γ

/-- The name `1 → Σ^{P_D}` of the bottom predicate. -/
def botName :
    𝟙_ (Type u) ⟶ (ihom ((underlying oneLift.{u}).points : Type u)).obj (sigma.{u} : Type u) :=
  MonoidalClosed.curry (fst _ _ ≫ botPredicate)

/-- **Remark 6.6**: the bottom predicate is not upper, so it is not the restriction of any
observation. -/
theorem not_exists_restrictObs_eq_botName :
    ¬ ∃ u : 𝟙_ (Type u) ⟶ ((underlying oneLift.{u}).obs : Type u),
      u ≫ restrictObs (underlying oneLift.{u}) = botName := by
  rintro ⟨u, hu⟩
  have hb := (ObservedPreorder.mem_iff_of_restrictObs_eq hu (pt bot)).mpr
    ((holds_botPredicate _).mpr (pt_arrow _))
  have ht := (ObservedPreorder.mem_iff_of_restrictObs_eq hu (pt top)).mp
    (Upper.upper _ pt_relates hb)
  rw [holds_botPredicate, pt_arrow] at ht
  exact OneLift.noConfusion (ConcreteCategory.congr_hom ht PUnit.unit)

/-- **Remark 6.6**: `R_D : O_D → Σ^{P_D}` is not onto. -/
theorem not_epi_restrictObs : ¬ Epi (restrictObs (underlying oneLift.{u})) := by
  intro h
  obtain ⟨U, hU⟩ := (epi_iff_surjective _).mp h (botName PUnit.unit)
  refine not_exists_restrictObs_eq_botName ⟨point U, ?_⟩
  ext t
  exact hU

/-! ## Not every map of effective points extends -/

/-- The exchange of the two effective points of `1⊥`. -/
def swapPoints :
    ((underlying oneLift.{u}).points : Type u) ⟶ ((underlying oneLift.{u}).points : Type u) :=
  (underlying oneLift).points.factorThru
    ((underlying oneLift).points.arrow ≫ TypeCat.ofHom OneLift.swap) (by
      rw [oneLift_points]
      exact Subobject.top_factors _)

theorem swapPoints_arrow : swapPoints ≫ (underlying oneLift.{u}).points.arrow =
    (underlying oneLift.{u}).points.arrow ≫ TypeCat.ofHom OneLift.swap :=
  Subobject.factorThru_arrow _ _ _

/-- **Remark 6.6**: the exchange of the two effective points does not extend to an effective map
`1⊥ → 1⊥`: effective maps are monotone. -/
theorem not_extends_swap : ¬ ∃ F : oneLift.{u} ⟶ oneLift, ObservedDcpo.ptMap' F = swapPoints := by
  rintro ⟨F, hF⟩
  have e : ∀ a : OneLift.{u}, point a ≫ F.map.f.arrow = point (OneLift.swap a) := by
    intro a
    have k := ObservedDcpo.ptMap'_arrow F
    rw [hF, swapPoints_arrow] at k
    have k' := congrArg (pt a ≫ ·) k
    simp only [← Category.assoc] at k'
    have h1 : point a ≫ F.map.f.arrow =
        (pt a ≫ (underlying oneLift).points.arrow) ≫ F.map.f.arrow := by
      rw [pt_arrow]
    have h2 : (pt a ≫ (underlying oneLift).points.arrow) ≫ TypeCat.ofHom OneLift.swap =
        point (OneLift.swap a) := by
      rw [pt_arrow]
      rfl
    exact h1.trans (k'.symm.trans h2)
  have hm := F.map.f.map_rel pt_relates
  rw [pt_arrow, pt_arrow, e, e] at hm
  exact not_top_le_bot ((ofOrder_relates _ _).mp hm PUnit.unit)

/-! ## The extension criterion for the exchange -/

/-- The upper predicate `{⊤}` on `1⊥`. -/
def topUpper : 𝟙_ (Type u) ⟶ (Upper.obj (ofOrder OneLift.{u})).carrier :=
  Upper.encode (ofOrder OneLift)
    (classified (X := OneLift.{u} ⊗ 𝟙_ (Type u)) fun p : OneLift × PUnit => p.1 = top)
    fun _ j a b hab ha => (factors_classified _ _).mpr fun t => by
      have h1 : a t = top := (factors_classified _ _).mp ha t
      have h2 : a t ≤ b t := (ofOrder_relates _ _).mp hab t
      rw [h1] at h2
      exact eq_top_of_top_le h2

theorem mem_topUpper {T : Type u} (x : T ⟶ OneLift.{u}) (e : T ⟶ 𝟙_ (Type u)) :
    Upper.Mem (ofOrder OneLift.{u}) x (e ≫ topUpper) ↔ ∀ t, x t = top := by
  rw [topUpper, Upper.mem_encode]
  exact factors_classified _ _

/-- `{⊤}` is Scott open: a directed supremum is `⊤` only if `⊤` is a member. -/
theorem topUpper_isScott : Upper.IsScott oneLiftDcpo.{u} topUpper := by
  refine Upper.ext (Ideal.obj oneLiftDcpo.{u}.A) fun T e I => ?_
  rw [← Category.assoc, Upper.mem_comap, ← Category.assoc, Upper.mem_dagger]
  refine (mem_topUpper (I ≫ oneLiftDcpo.a.arrow) e).trans ?_
  constructor
  · intro h
    have hm : ∀ t, top ∈ members OneLift.{u} (I t) := fun t => mem_of_sup_eq_top (h t)
    exact Locally.here ⟨TypeCat.ofHom fun _ => top,
      (mem_iff (X := OneLift.{u}) _ _).mpr fun t => hm t, (mem_topUpper _ _).mpr fun _ => rfl⟩
  · rintro ⟨T', d, hd, p, hp, hpU⟩ t
    obtain ⟨s, rfl⟩ := (epi_iff_surjective d).mp inferInstance t
    have h1 : p s ∈ members OneLift.{u} (I (d s)) := (mem_iff (X := OneLift.{u}) p (d ≫ I)).mp hp s
    have h2 : p s = top := (mem_topUpper p (d ≫ e)).mp (by rwa [Category.assoc]) s
    rw [h2] at h1
    exact eq_top_of_top_le (isLUB_sup.1 h1)

/-- The Scott open `{⊤}` as an observation of `1⊥`. -/
def topObs : 𝟙_ (Type u) ⟶ (oneLift.{u}.obs : Type u) :=
  (Upper.scottLocus oneLiftDcpo).factorThru topUpper
    ((Upper.factors_scottLocus _).mpr topUpper_isScott)

theorem topObs_arrow : topObs.{u} ≫ oneLift.obs.arrow = topUpper :=
  Subobject.factorThru_arrow _ _ _

/-- **Remark 6.6**: the extension criterion holds for the exchange in this model: there is no
`g` making (6.6) commute either, since `g({⊤})` would select `⊥` without containing `⊤`. -/
theorem not_exists_square_swap : ¬ ∃ g : (oneLift.{u}.obs : Type u) ⟶ (oneLift.obs : Type u),
    g ≫ restrictObs (underlying oneLift) =
      restrictObs (underlying oneLift) ≫ Code.pre swapPoints := by
  rintro ⟨g, hsq⟩
  have key : ∀ a : OneLift.{u},
      Upper.Mem (ofOrder OneLift) (point a) (𝟙 _ ≫ (topObs ≫ g) ≫ oneLift.obs.arrow) ↔
        ∀ t, point (OneLift.swap a) t = top := by
    intro a
    have hc := (ObservedDcpo.square_iff swapPoints g).mp hsq (pt a) topObs
    have hc' := (ObservedDcpo.toChu_pair_apply oneLift _ _).symm.trans
      (hc.trans (ObservedDcpo.toChu_pair_apply oneLift _ _))
    have k := (Points.observe_eq_iff _ _ _ _).mp hc' (𝟙 _)
    have e1 : (𝟙 _ ≫ (pt a ≫ swapPoints) ≫ (underlying oneLift.{u}).points.arrow) =
        point (OneLift.swap a) := by
      rw [Category.id_comp, Category.assoc, swapPoints_arrow, ← Category.assoc, pt_arrow]
      rfl
    have e2 : 𝟙 _ ≫ pt a ≫ (underlying oneLift.{u}).points.arrow = point a := by
      rw [Category.id_comp, pt_arrow]
    rw [e1, topObs_arrow] at k
    rw [← mem_topUpper]
    refine Iff.trans ?_ k.symm
    rw [← e2]
    exact Iff.rfl
  have hb := (key bot).mpr fun _ => rfl
  have ht := (key top).mp (Upper.upper _ ((ofOrder_relates _ _).mpr fun _ => bot_le _) hb)
  exact OneLift.noConfusion (ht PUnit.unit)

/-- **Remark 6.6**: a claim that all maps of effective-point objects extend fails in Set. -/
theorem not_forall_extends :
    ¬ ∀ f : ((underlying oneLift.{u}).points : Type u) ⟶ (underlying oneLift.{u}).points,
      ∃ F : oneLift.{u} ⟶ oneLift, ObservedDcpo.ptMap' F = f :=
  fun h => not_extends_swap (h swapPoints)

end SetModel

end EffectiveDomainTheory
