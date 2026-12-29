import EffectiveDomainTheory.PartialFunctions.Guarded.InverseClassifier
import EffectiveDomainTheory.PartialFunctions.Guarded.SliceConway
import EffectiveDomainTheory.PartialFunctions.Guarded.InverseSlices
import EffectiveDomainTheory.PartialFunctions.Guarded.LaterProducts
import EffectiveDomainTheory.PartialFunctions.Guarded.PriorLater
import EffectiveDomainTheory.DomainTheory.LiftOrder

/-!
# Guarded recursion in every slice of the topos of trees (Theorem 34.19)

* **The shift of a predicate** (`InverseDiagram.shiftPredicate`). For `P ↪ S` it is `S₀` at zero and
  `(rₙ)⁻¹Pₙ` at `n + 1` (`InverseDiagram.at_shiftPredicate_zero`,
  `InverseDiagram.at_shiftPredicate_succ`). It is the
  delayed fibre `R_S F_S(P)` (`InverseDiagram.shiftPredicate_eq_delayed`).
* **Löb induction** (`InverseDiagram.loeb`): `R_S F_S(P) ⊆ P` implies `P = S`, also after pullback
  (`InverseDiagram.shiftPredicate_pull`, `InverseDiagram.loeb_pull`).
* **The delayed fibres** (`InverseDiagram.delayed_zero`, `InverseDiagram.delayed_succ`). For
  `q : A → S` the fibre of `▷_S(q)` over `s ∈ Sₙ₊₁` is `Aₙ(rₙ s)`, and at zero it is terminal
  over `S₀`.
* **Guarded fixed points in the slice over `S`** (`InverseDiagram.sliceFixedPoints`), with the
  recurrence of the constant case (`InverseDiagram.slice_recurrence`), the Conway identities and the
  guarded trace (`InverseDiagram.sliceTrace`), preserved by pullback
  (`InverseDiagram.slice_pullback`).
* For `S = ΔX` this shift is `▷_X`, which keeps `x : X` fixed (`InverseDiagram.laterSliceIso`).
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open IndexedLogic InternalLogic EffectiveTopos.Partiality

attribute [local instance] Over.cartesianMonoidalCategory Over.braidedCategory

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω : C} (ρ : SubobjectRepresentableBy Ω) [HasFiniteCoproducts C]
variable {T X : C} {𝒩 : NumeralObject C}

namespace InverseDiagram

/-! ## The later functor preserves limits -/

instance preservesLimits_later : PreservesLimitsOfSize.{0, 0} (laterFunctor ρ X 𝒩) :=
  (priorLaterAdj ρ X 𝒩).rightAdjoint_preservesLimits

instance preservesMonomorphisms_later : (laterFunctor ρ X 𝒩).PreservesMonomorphisms :=
  Functor.preservesMonomorphisms_of_adjunction (priorLaterAdj ρ X 𝒩)

instance mono_laterMap {A B : InverseDiagram 𝒩 X} (f : A ⟶ B) [Mono f] : Mono (laterMap ρ f) :=
  inferInstanceAs (Mono ((laterFunctor ρ X 𝒩).map f))

/-! ## Löb induction -/

variable {S Y A : InverseDiagram 𝒩 X}

/-- **The shift of a predicate** `P ↪ S`: the elements `s` with `next s ∈ ▷P`. -/
def shiftPredicate (P : Subobject S) : Subobject S :=
  (Subobject.pullback (next ρ S)).obj (Subobject.mk (laterMap ρ P.arrow))

theorem at_shiftPredicate (P : Subobject S) (s : T ⟶ S.total) : At (shiftPredicate ρ P) s ↔
    ∃ w : T ⟶ (later ρ (P : InverseDiagram 𝒩 X)).total,
      w ≫ (laterMap ρ P.arrow).arrow = s ≫ (next ρ S).arrow := by
  rw [shiftPredicate, at_pull, at_mk]

/-- At stage zero the shift of `P` is `S₀`. -/
theorem at_shiftPredicate_zero (P : Subobject S) {s : T ⟶ S.total} (hs : s ≫ S.stage = 𝒩.zeroAt T) :
    At (shiftPredicate ρ P) s :=
  (at_shiftPredicate ρ P s).mpr ⟨(s ≫ S.base) ≫ laterZero ρ _, by
    rw [Category.assoc, laterZero_map, next_zero ρ hs]⟩

/-- At stage `n + 1` the shift of `P` is `(rₙ)⁻¹Pₙ`. -/
theorem at_shiftPredicate_succ (P : Subobject S) {s s' : T ⟶ S.total} {n : T ⟶ 𝒩.N}
    (hs : s ≫ S.stage = n ≫ 𝒩.succ) (hr : S.Res s n s') : At (shiftPredicate ρ P) s ↔ At P s' := by
  rw [at_shiftPredicate, next_succ ρ hs hr, at_iff]
  constructor
  · rintro ⟨w, hw⟩
    have hst : w ≫ (later ρ (P : InverseDiagram 𝒩 X)).stage = n ≫ 𝒩.succ := by
      rw [← stage_comp (laterMap ρ P.arrow) w, hw, laterSucc_stage, hr.stage]
    obtain ⟨b, rfl, -⟩ := later_succ ρ hst
    refine ⟨b, (cancel_mono (laterSucc ρ S)).mp ?_⟩
    rw [← hw, Category.assoc, Category.assoc, laterSucc_map]
  · rintro ⟨b, rfl⟩
    exact ⟨b ≫ laterSucc ρ _, by rw [Category.assoc, laterSucc_map, Category.assoc]⟩

/-- The shift commutes with pullback. -/
theorem shiftPredicate_pull (f : Y ⟶ S) (P : Subobject S) :
    shiftPredicate ρ ((Subobject.pullback f).obj P) =
      (Subobject.pullback f).obj (shiftPredicate ρ P) := by
  refine ext_at fun T y => ?_
  rw [at_pull]
  constructor
  · intro h
    refine 𝒩.cases_on ρ (y ≫ Y.stage) (fun U e he => ?_) (fun U e k he => ?_)
    · refine at_shiftPredicate_zero ρ P ?_
      rw [Category.assoc, stage_comp, he]
    · have hs : (e ≫ y) ≫ Y.stage = k ≫ 𝒩.succ := by rw [Category.assoc, he]
      obtain ⟨y', hy'⟩ := exists_res (A := Y) (a := e ≫ y) (m := k)
        (by rw [hs]; exact 𝒩.le_succ (𝒩.le_refl k))
      have k₁ := (at_shiftPredicate_succ ρ _ hs hy').mp (holds_precomp h e)
      rw [← Category.assoc]
      refine (at_shiftPredicate_succ ρ P (by rw [stage_comp, hs]) (f.natural hy')).mpr ?_
      rwa [at_pull] at k₁
  · intro h
    refine 𝒩.cases_on ρ (y ≫ Y.stage) (fun U e he => ?_) (fun U e k he => ?_)
    · exact at_shiftPredicate_zero ρ _ (by rw [Category.assoc, he])
    · have hs : (e ≫ y) ≫ Y.stage = k ≫ 𝒩.succ := by rw [Category.assoc, he]
      obtain ⟨y', hy'⟩ := exists_res (A := Y) (a := e ≫ y) (m := k)
        (by rw [hs]; exact 𝒩.le_succ (𝒩.le_refl k))
      refine (at_shiftPredicate_succ ρ _ hs hy').mpr ?_
      rw [at_pull]
      refine (at_shiftPredicate_succ ρ P (by rw [stage_comp, hs]) (f.natural hy')).mp ?_
      have k₁ := holds_precomp h e
      rwa [← Category.assoc] at k₁

/-- **Löb induction**: a predicate which contains its shift is everything. -/
theorem loeb {P : Subobject S} (h : shiftPredicate ρ P ≤ P) : P = ⊤ := by
  let A : Subobject (𝒩.N ⊗ S.total) := equalizerSubobject (snd _ _ ≫ S.stage) (fst _ _)
  have hA : ∀ {T : C} (n : T ⟶ 𝒩.N) (s : T ⟶ S.total),
      A.Factors (lift n s) ↔ s ≫ S.stage = n := by
    intro T n s
    rw [equalizerSubobject_factors_iff, lift_snd_assoc, lift_fst]
  have hQ : ∀ {T : C} (n : T ⟶ 𝒩.N) (s : T ⟶ S.total),
      (pull (snd 𝒩.N S.total) (stages P)).Factors (lift n s) ↔ At P s := by
    intro T n s
    rw [holds_pull, lift_snd]
  refine ext_at fun T s => ⟨fun _ => at_top s, fun _ => ?_⟩
  refine (hQ (s ≫ S.stage) s).mp (𝒩.induction_forall ρ A _ (fun T s hs => ?_)
    (fun T n ih s hs => ?_) _ _ ((hA _ s).mpr rfl))
  · exact (hQ _ s).mpr (le_iff_at.mp h s (at_shiftPredicate_zero ρ P ((hA _ s).mp hs)))
  · have hs := (hA _ s).mp hs
    obtain ⟨s', hs'⟩ := exists_res (A := S) (a := s) (m := n)
      (by rw [hs]; exact 𝒩.le_succ (𝒩.le_refl n))
    have k := ih (𝟙 T) s'
    rw [Category.id_comp] at k
    exact (hQ _ s).mpr (le_iff_at.mp h s
      ((at_shiftPredicate_succ ρ P hs hs').mpr ((hQ _ s').mp (k ((hA _ s').mpr hs'.stage)))))

/-- **Löb induction after pullback**: `f*(R_S F_S(P)) ⊆ f*P` implies that `f` lies in `P`. -/
theorem loeb_pull (f : Y ⟶ S) {P : Subobject S}
    (h : (Subobject.pullback f).obj (shiftPredicate ρ P) ≤ (Subobject.pullback f).obj P) :
    P.Factors f := by
  have k := loeb ρ (P := (Subobject.pullback f).obj P) (by rwa [shiftPredicate_pull])
  have k' : ((Subobject.pullback f).obj P).Factors (𝟙 Y) := by
    rw [k]
    exact Subobject.top_factors _
  rwa [pullback_factors_iff, Category.id_comp] at k'

variable (X 𝒩) in
/-- The Löb rule for the later functor. -/
theorem loebRule : LoebRule (nextNat ρ X 𝒩) := by
  intro Z P h
  refine loeb ρ ?_
  let Q : Subobject Z := shiftPredicate ρ P
  obtain ⟨w, hw⟩ :=
    (at_shiftPredicate ρ P Q.arrow.arrow).mp ((at_iff _ _).mpr ⟨𝟙 _, Category.id_comp _⟩)
  have hf : (Subobject.mk (laterMap ρ P.arrow)).Factors (Q.arrow ≫ next ρ Z) :=
    (pullback_factors_iff _ _ _).mp (Subobject.factors_self Q)
  obtain ⟨g, hg⟩ := (Subobject.mk_factors_iff _ _).mp hf
  exact Subobject.le_of_factors (h Q.arrow g hg)

/-! ## The delayed fibres -/

variable (𝒩 X) in
/-- **The shift in the slice over `S`**, `▷_S(q) = S ×_{▷S} ▷A`. -/
abbrev sliceLater (S : InverseDiagram 𝒩 X) : Over S ⥤ Over S := delayed (nextNat ρ X 𝒩) S

/-- **`R_S F_S(q) ≅ S ×_{▷S} ▷A`.** Here `F_S = p_S*`, and `R_S(H) = S ×_{▷ Prior S} ▷H` is the
right adjoint of `Prior_S`. -/
def sliceLaterIso (S : InverseDiagram 𝒩 X) : priorPullback (priorPNat X 𝒩) S ⋙
    priorRight (priorLaterAdj ρ X 𝒩) S ≅ sliceLater ρ X 𝒩 S :=
  delayedIso (nextNat ρ X 𝒩) (priorLaterAdj ρ X 𝒩) (priorPNat X 𝒩) (fun S => by
    have h := priorLaterAdj_homEquiv_priorP ρ S
    rw [Adjunction.homEquiv_unit] at h
    exact h.symm) S

/-- The shift of a predicate is its delayed fibre. -/
theorem shiftPredicate_eq_delayed (P : Subobject S) :
    ∃ _ : Mono ((sliceLater ρ X 𝒩 S).obj (Over.mk P.arrow)).hom,
      shiftPredicate ρ P = Subobject.mk ((sliceLater ρ X 𝒩 S).obj (Over.mk P.arrow)).hom := by
  have sq := delayed_isPullback (nextNat ρ X 𝒩) (Over.mk P.arrow)
  have hm : Mono ((laterFunctor ρ X 𝒩).map (Over.mk P.arrow).hom) :=
    inferInstanceAs (Mono (laterMap ρ P.arrow))
  have h : Mono ((sliceLater ρ X 𝒩 S).obj (Over.mk P.arrow)).hom := by
    refine ⟨fun a b e => sq.hom_ext ?_ e⟩
    rw [← cancel_mono ((laterFunctor ρ X 𝒩).map (Over.mk P.arrow).hom), Category.assoc,
      Category.assoc, sq.w, ← Category.assoc, e, Category.assoc]
  refine ⟨h, le_antisymm ?_ ?_⟩
  · refine Subobject.le_of_factors ((Subobject.mk_factors_iff _ _).mpr ?_)
    obtain ⟨g, hg⟩ := (Subobject.mk_factors_iff _ _).mp
      ((pullback_factors_iff _ _ _).mp (Subobject.factors_self (shiftPredicate ρ P)))
    exact ⟨sq.lift g (shiftPredicate ρ P).arrow hg, sq.lift_snd _ _ _⟩
  · refine Subobject.mk_le_of_comm ((shiftPredicate ρ P).factorThru _ ?_)
      (Subobject.factorThru_arrow _ _ _)
    exact (pullback_factors_iff _ _ _).mpr ((Subobject.mk_factors_iff _ _).mpr ⟨_, sq.w⟩)

section Fibres

variable (q : Over S)

/-- The elements of the delayed fibre over `s` are the elements of `▷A` over `next s`. -/
theorem delayed_elements (s : T ⟶ S.total) (w : T ⟶ (later ρ q.left).total)
    (h : w ≫ (laterMap ρ q.hom).arrow = s ≫ (next ρ S).arrow) :
    ∃! d : T ⟶ ((sliceLater ρ X 𝒩 S).obj q).left.total,
      d ≫ ((sliceLater ρ X 𝒩 S).obj q).hom.arrow = s ∧
        d ≫ (delayedFst (nextNat ρ X 𝒩) q).arrow = w := by
  have sq := isPullback_arrow (delayed_isPullback (nextNat ρ X 𝒩) q)
  exact ⟨sq.lift w s h, ⟨sq.lift_snd _ _ _, sq.lift_fst _ _ _⟩, fun d hd =>
    sq.hom_ext (hd.2.trans (sq.lift_fst _ _ _).symm) (hd.1.trans (sq.lift_snd _ _ _).symm)⟩

theorem delayed_condition (d : T ⟶ ((sliceLater ρ X 𝒩 S).obj q).left.total) :
    (d ≫ (delayedFst (nextNat ρ X 𝒩) q).arrow) ≫ (laterMap ρ q.hom).arrow =
      (d ≫ ((sliceLater ρ X 𝒩 S).obj q).hom.arrow) ≫ (next ρ S).arrow := by
  have k := congrArg Hom.arrow (delayed_isPullback (nextNat ρ X 𝒩) q).w
  rw [Category.assoc, Category.assoc]
  exact congrArg (d ≫ ·) k

/-- **At zero the delayed fibre is terminal over `S₀`.** -/
theorem delayed_zero {s : T ⟶ S.total} (hs : s ≫ S.stage = 𝒩.zeroAt T) :
    ∃! d : T ⟶ ((sliceLater ρ X 𝒩 S).obj q).left.total,
      d ≫ ((sliceLater ρ X 𝒩 S).obj q).hom.arrow = s := by
  obtain ⟨d, hd, hu⟩ := delayed_elements ρ q s ((s ≫ S.base) ≫ laterZero ρ q.left) (by
    rw [Category.assoc, laterZero_map, next_zero ρ hs])
  refine ⟨d, hd.1, fun d' hd' => hu d' ⟨hd', ?_⟩⟩
  have hst : (d' ≫ (delayedFst (nextNat ρ X 𝒩) q).arrow) ≫ (later ρ q.left).stage =
      𝒩.zeroAt T := by
    rw [← stage_comp (laterMap ρ q.hom), delayed_condition, hd', stage_comp, hs]
  have hb : (d' ≫ (delayedFst (nextNat ρ X 𝒩) q).arrow) ≫ (later ρ q.left).base =
      s ≫ S.base := by
    rw [← base_comp (laterMap ρ q.hom), delayed_condition, hd', base_comp]
  rw [later_zero ρ hst, hb]

/-- **At `s ∈ Sₙ₊₁` the delayed fibre is `Aₙ(rₙ s)`.** -/
theorem delayed_succ {s s' : T ⟶ S.total} {n : T ⟶ 𝒩.N} (hs : s ≫ S.stage = n ≫ 𝒩.succ)
    (hr : S.Res s n s') :
    (∀ a : T ⟶ q.left.total, a ≫ q.hom.arrow = s' →
      ∃! d : T ⟶ ((sliceLater ρ X 𝒩 S).obj q).left.total,
        d ≫ ((sliceLater ρ X 𝒩 S).obj q).hom.arrow = s ∧
          d ≫ (delayedFst (nextNat ρ X 𝒩) q).arrow = a ≫ laterSucc ρ q.left) ∧
    ∀ d : T ⟶ ((sliceLater ρ X 𝒩 S).obj q).left.total,
      d ≫ ((sliceLater ρ X 𝒩 S).obj q).hom.arrow = s →
        ∃! a : T ⟶ q.left.total, a ≫ q.hom.arrow = s' ∧
          d ≫ (delayedFst (nextNat ρ X 𝒩) q).arrow = a ≫ laterSucc ρ q.left := by
  constructor
  · intro a ha
    exact delayed_elements ρ q s _ (by
      rw [Category.assoc, laterSucc_map, ← Category.assoc, ha, next_succ ρ hs hr])
  · intro d hd
    have hst : (d ≫ (delayedFst (nextNat ρ X 𝒩) q).arrow) ≫ (later ρ q.left).stage =
        n ≫ 𝒩.succ := by
      rw [← stage_comp (laterMap ρ q.hom), delayed_condition, hd, stage_comp, hs]
    obtain ⟨a, ha, -⟩ := later_succ ρ hst
    refine ⟨a, ⟨(cancel_mono (laterSucc ρ S)).mp ?_, ha⟩, fun a' ha' =>
      (cancel_mono (laterSucc ρ q.left)).mp (ha'.2.symm.trans ha)⟩
    have k := delayed_condition ρ q d
    rw [ha, hd, Category.assoc, laterSucc_map, next_succ ρ hs hr, ← Category.assoc] at k
    exact k

end Fibres

/-! ## Guarded fixed points in slices -/

/-- The partial map classifiers of the topos of trees. -/
def partialMaps (A : InverseDiagram 𝒩 X) :
    PartialMapClassifier (truthRepresentation X 𝒩 ρ) ⊤ A :=
  letI := monoidalClosed ρ (X := X) (𝒩 := 𝒩)
  omegaLift (truthRepresentation X 𝒩 ρ) A

/-- **Unique guarded fixed points in every slice of `𝒯`.** For `h : Z ×_S ▷_S A → A` there is a
unique solution `Z → A` over `S`. The guarded Conway identities hold for it by the theorems of
`GuardedFixedPoints`. -/
def sliceFixedPoints (S : InverseDiagram 𝒩 X) :
    GuardedFixedPoints (sliceLater ρ X 𝒩 S) (delayedNext (nextNat ρ X 𝒩) S) :=
  (guardedFixedPoints ρ X 𝒩).over (partialMaps ρ) (loebRule ρ X 𝒩) S

/-- **The guarded cartesian trace in every slice of `𝒯`.** -/
def sliceTrace (S : InverseDiagram 𝒩 X) :
    GuardedTrace (sliceLater ρ X 𝒩 S) (delayedNext (nextNat ρ X 𝒩) S) :=
  (sliceFixedPoints ρ S).trace

/-- **Solutions are preserved by pullback** along `f : Y → S`, under the comparison
`f* ▷_S A ≅ ▷_Y(f* A)`. -/
theorem slice_pullback (f : Y ⟶ S) {Z A : Over S} (h : Z ⊗ (sliceLater ρ X 𝒩 S).obj A ⟶ A) :
    (Over.pullback f).map ((sliceFixedPoints ρ S).dagger h) =
      (sliceFixedPoints ρ Y).dagger (GuardedFixedPoints.pullbackEquation f h) :=
  GuardedFixedPoints.pullback_dagger _ _ _ f h

section Recurrence

variable {Z A : Over S} (h : Z ⊗ (sliceLater ρ X 𝒩 S).obj A ⟶ A)

/-- The value of the solution at `z` is `h(z, d)`, where `d` is the element of the delayed fibre
given by the solution. -/
theorem slice_value (z : T ⟶ Z.left.total)
    (w : T ⟶ (Z ⊗ (sliceLater ρ X 𝒩 S).obj A).left.total)
    (h₁ : w ≫ (fst Z ((sliceLater ρ X 𝒩 S).obj A)).left.arrow = z)
    (h₂ : (w ≫ (snd Z ((sliceLater ρ X 𝒩 S).obj A)).left.arrow) ≫
      (delayedFst (nextNat ρ X 𝒩) A).arrow =
        (z ≫ ((sliceFixedPoints ρ S).dagger h).left.arrow) ≫ (next ρ A.left).arrow) :
    z ≫ ((sliceFixedPoints ρ S).dagger h).left.arrow = w ≫ h.left.arrow := by
  have hf := (sliceFixedPoints ρ S).fixed h
  generalize (sliceFixedPoints ρ S).dagger h = g at hf h₂ ⊢
  let l : Z ⟶ Z ⊗ (sliceLater ρ X 𝒩 S).obj A :=
    lift (𝟙 Z) (g ≫ pointing (delayedNext (nextNat ρ X 𝒩) S) A)
  have hl₁ : l.left.arrow ≫ (fst Z ((sliceLater ρ X 𝒩 S).obj A)).left.arrow = 𝟙 _ :=
    congrArg (fun k => Hom.arrow (CommaMorphism.left k)) (lift_fst (𝟙 Z) _)
  have hl₂ : l.left.arrow ≫ (snd Z ((sliceLater ρ X 𝒩 S).obj A)).left.arrow =
      g.left.arrow ≫ (delayedNextApp (nextNat ρ X 𝒩) A).left.arrow :=
    congrArg (fun k : Z ⟶ (sliceLater ρ X 𝒩 S).obj A => Hom.arrow (CommaMorphism.left k))
      (lift_snd (𝟙 Z) (g ≫ pointing (delayedNext (nextNat ρ X 𝒩) S) A))
  have hn : (delayedNextApp (nextNat ρ X 𝒩) A).left.arrow ≫
      (delayedFst (nextNat ρ X 𝒩) A).arrow = (next ρ A.left).arrow :=
    congrArg Hom.arrow (delayedNextApp_fst (nextNat ρ X 𝒩) A)
  have e : w = z ≫ l.left.arrow := by
    have sq : IsPullback (fst Z ((sliceLater ρ X 𝒩 S).obj A)).left
        (snd Z ((sliceLater ρ X 𝒩 S).obj A)).left Z.hom ((sliceLater ρ X 𝒩 S).obj A).hom :=
      IsPullback.of_hasPullback _ _
    have sq' := isPullback_arrow sq
    have sd := isPullback_arrow (delayed_isPullback (nextNat ρ X 𝒩) A)
    have e₁ : w ≫ (fst Z ((sliceLater ρ X 𝒩 S).obj A)).left.arrow =
        (z ≫ l.left.arrow) ≫ (fst Z ((sliceLater ρ X 𝒩 S).obj A)).left.arrow := by
      rw [Category.assoc, hl₁, h₁, Category.comp_id]
    refine sq'.hom_ext e₁ (sd.hom_ext ?_ ?_)
    · have e₂ : (z ≫ l.left.arrow) ≫ (snd Z ((sliceLater ρ X 𝒩 S).obj A)).left.arrow =
          z ≫ g.left.arrow ≫ (delayedNextApp (nextNat ρ X 𝒩) A).left.arrow :=
        (Category.assoc _ _ _).trans (congrArg (z ≫ ·) hl₂)
      refine h₂.trans (Eq.symm ((congrArg (· ≫ (delayedFst (nextNat ρ X 𝒩) A).arrow) e₂).trans ?_))
      exact (Category.assoc _ _ _).trans ((congrArg (z ≫ ·) ((Category.assoc _ _ _).trans
        (congrArg (g.left.arrow ≫ ·) hn))).trans (Category.assoc _ _ _).symm)
    · rw [Category.assoc, Category.assoc, ← sq'.w, ← Category.assoc, e₁, Category.assoc]
  rw [e, Category.assoc]
  exact (congrArg (fun k : Z ⟶ A => z ≫ k.left.arrow) hf).symm

/-- **The recurrence in the slice**: at zero the value is `h₀(z, !)`, and at `n + 1` it is
`hₙ₊₁(z, h♯ₙ(rₙ z))`, where `h♯ₙ(rₙ z)` lies in `Aₙ(rₙ s)`, which is the delayed fibre. -/
theorem slice_recurrence (z : T ⟶ Z.left.total)
    (w : T ⟶ (Z ⊗ (sliceLater ρ X 𝒩 S).obj A).left.total)
    (hw : w ≫ (fst Z ((sliceLater ρ X 𝒩 S).obj A)).left.arrow = z) :
    (z ≫ Z.left.stage = 𝒩.zeroAt T →
      z ≫ ((sliceFixedPoints ρ S).dagger h).left.arrow = w ≫ h.left.arrow) ∧
    ∀ (n : T ⟶ 𝒩.N) (z' : T ⟶ Z.left.total), z ≫ Z.left.stage = n ≫ 𝒩.succ →
      Z.left.Res z n z' →
      (w ≫ (snd Z ((sliceLater ρ X 𝒩 S).obj A)).left.arrow) ≫
          (delayedFst (nextNat ρ X 𝒩) A).arrow =
        (z' ≫ ((sliceFixedPoints ρ S).dagger h).left.arrow) ≫ laterSucc ρ A.left →
      z ≫ ((sliceFixedPoints ρ S).dagger h).left.arrow = w ≫ h.left.arrow := by
  constructor
  · intro hz
    refine slice_value ρ h z w hw ?_
    let a := z ≫ ((sliceFixedPoints ρ S).dagger h).left.arrow
    have ha : a ≫ A.left.stage = 𝒩.zeroAt T := (stage_comp _ z).trans hz
    have hab : a ≫ A.left.base = z ≫ Z.left.base := base_comp _ z
    let d := w ≫ (snd Z ((sliceLater ρ X 𝒩 S).obj A)).left.arrow
    have hs : (d ≫ (delayedFst (nextNat ρ X 𝒩) A).arrow) ≫ (later ρ A.left).stage =
        𝒩.zeroAt T := by
      refine (stage_comp (delayedFst (nextNat ρ X 𝒩) A) d).trans ?_
      refine (stage_comp (snd Z ((sliceLater ρ X 𝒩 S).obj A)).left w).trans ?_
      exact (stage_comp (fst Z ((sliceLater ρ X 𝒩 S).obj A)).left w).symm.trans
        ((congrArg (· ≫ Z.left.stage) hw).trans hz)
    have hb : (d ≫ (delayedFst (nextNat ρ X 𝒩) A).arrow) ≫ (later ρ A.left).base =
        z ≫ Z.left.base := by
      refine (base_comp (delayedFst (nextNat ρ X 𝒩) A) d).trans ?_
      refine (base_comp (snd Z ((sliceLater ρ X 𝒩 S).obj A)).left w).trans ?_
      exact (base_comp (fst Z ((sliceLater ρ X 𝒩 S).obj A)).left w).symm.trans
        (congrArg (· ≫ Z.left.base) hw)
    change d ≫ (delayedFst (nextNat ρ X 𝒩) A).arrow = a ≫ (next ρ A.left).arrow
    rw [next_zero ρ ha, later_zero ρ hs, hb, hab]
  · intro n z' hz hr hd
    refine slice_value ρ h z w hw ?_
    rw [hd]
    exact (next_succ ρ ((stage_comp _ z).trans hz)
      (((sliceFixedPoints ρ S).dagger h).left.natural hr)).symm

end Recurrence

/-! ## The slice over a constant diagram -/

section Constant

variable (P : InverseDiagram 𝒩 X)

omit [HasFiniteCoproducts C] in
theorem structureMap_arrow : ((structureMap P).arrow : P.total ⟶ 𝒩.N ⊗ X) =
    lift P.stage P.base := rfl

/-- The projection of `▷_X P` to the shift of `P` in `𝒯`, on total objects: the base point is
forgotten at stage zero. -/
def laterForgetArrow : (later ρ P).total ⟶ (later ρ (forgetBase P)).total :=
  (coprod.map (toUnit X) (𝟙 P.total) : X ⨿ P.total ⟶ 𝟙_ C ⨿ P.total)

@[reassoc] theorem laterZero_forget :
    laterZero ρ P ≫ laterForgetArrow ρ P = toUnit X ≫ laterZero ρ (forgetBase P) :=
  coprod.inl_map _ _

@[reassoc] theorem laterSucc_forget :
    laterSucc ρ P ≫ laterForgetArrow ρ P = laterSucc ρ (forgetBase P) :=
  (coprod.inr_map _ _).trans (Category.id_comp _)

@[reassoc] theorem laterForget_stage :
    laterForgetArrow ρ P ≫ (later ρ (forgetBase P)).stage = (later ρ P).stage := by
  refine (later_isDisjointUnion ρ P).hom_ext ?_ ?_
  · rw [laterZero_forget_assoc, zero_stage, zero_stage, 𝒩.comp_zeroAt]
  · rw [laterSucc_forget_assoc, succ_stage, succ_stage]
    rfl

theorem laterForget_res {w w' : T ⟶ (later ρ P).total} {m : T ⟶ 𝒩.N}
    (h : (later ρ P).Res w m w') :
    (later ρ (forgetBase P)).Res (w ≫ laterForgetArrow ρ P) m (w' ≫ laterForgetArrow ρ P) := by
  have hs : (w' ≫ laterForgetArrow ρ P) ≫ (later ρ (forgetBase P)).stage = m := by
    rw [Category.assoc, laterForget_stage, h.stage]
  rw [← hs, ← factors_resLocus]
  refine 𝒩.cases_on ρ m (fun S e he => ?_) (fun S e k hk => ?_)
  · rw [comp_lift, factors_resLocus, Category.assoc e, hs, he]
    have hz := h.comp e
    rw [he] at hz
    have k := later_res_zero ρ (e ≫ w ≫ laterForgetArrow ρ P)
    have e₁ : e ≫ w' ≫ laterForgetArrow ρ P = ((e ≫ w ≫ laterForgetArrow ρ P) ≫
        (later ρ (forgetBase P)).base) ≫ laterZero ρ (forgetBase P) := by
      rw [← Category.assoc, hz.unique (later_res_zero ρ (e ≫ w)), Category.assoc,
        laterZero_forget, ← Category.assoc]
      congr 1
      exact toUnit_unique _ _
    rwa [e₁]
  · rw [comp_lift, factors_resLocus, Category.assoc e, hs, hk]
    have hz := h.comp e
    rw [hk] at hz
    obtain ⟨j, hj, -⟩ := 𝒩.exists_pred_of_succ_le hz.le
    obtain ⟨a, ha, -⟩ := later_succ ρ hj
    rw [ha] at hz
    obtain ⟨b, hb, hb'⟩ := later_res_succ ρ hz
    rw [← Category.assoc, ← Category.assoc, ha, hb', Category.assoc, laterSucc_forget,
      Category.assoc, laterSucc_forget]
    exact later_res_inr ρ (A := forgetBase P) hb

/-- The projection of `▷_X P` to the shift of `P` in `𝒯`. -/
def laterForget : forgetBase (later ρ P) ⟶ later ρ (forgetBase P) where
  arrow := laterForgetArrow ρ P
  stage := laterForget_stage ρ P
  base := toUnit_unique _ _
  natural _ _ _ _ h := laterForget_res ρ P h

/-- `▷_X P` lies over `next : ΔX → ▷ΔX`. -/
theorem laterForget_condition : laterForget ρ P ≫ laterMap ρ (structureMap P) =
    structureMap (later ρ P) ≫ next ρ (delta X 𝒩) := by
  apply hom_ext
  refine (later_isDisjointUnion ρ P).hom_ext ?_ ?_
  · have hz : (laterZero ρ P ≫ (structureMap (later ρ P)).arrow) ≫ (delta X 𝒩).stage =
        𝒩.zeroAt X := by
      rw [Category.assoc]
      exact (congrArg (laterZero ρ P ≫ ·) (structureMap (later ρ P)).stage).trans (zero_stage ρ P)
    refine Eq.trans ?_ ((Category.assoc (laterZero ρ P) (structureMap (later ρ P)).arrow
      (next ρ (delta X 𝒩)).arrow).symm.trans (next_zero ρ hz)).symm
    refine (laterZero_forget_assoc ρ P (laterMap ρ (structureMap P)).arrow).trans ?_
    rw [laterZero_map]
    congr 1
    exact toUnit_unique _ _
  · have hs : (laterSucc ρ P ≫ (structureMap (later ρ P)).arrow) ≫ (delta X 𝒩).stage =
        P.stage ≫ 𝒩.succ := by
      rw [Category.assoc]
      exact (congrArg (laterSucc ρ P ≫ ·) (structureMap (later ρ P)).stage).trans (succ_stage ρ P)
    have hr : (delta X 𝒩).Res (laterSucc ρ P ≫ (structureMap (later ρ P)).arrow) P.stage
        (structureMap P).arrow := by
      refine (constant_res (toUnit X) _ _ _).mpr ⟨?_, ?_⟩
      · refine (congrArg (fun k => 𝒩.le.Factors (lift P.stage k)) hs).mpr ?_
        exact 𝒩.le_succ (𝒩.le_refl _)
      · change lift P.stage P.base = lift P.stage
          ((laterSucc ρ P ≫ lift (later ρ P).stage (later ρ P).base) ≫ snd _ _)
        rw [Category.assoc, lift_snd, succ_base]
    refine Eq.trans ?_ ((Category.assoc (laterSucc ρ P) (structureMap (later ρ P)).arrow
      (next ρ (delta X 𝒩)).arrow).symm.trans (next_succ ρ hs hr)).symm
    refine (laterSucc_forget_assoc ρ P (laterMap ρ (structureMap P)).arrow).trans ?_
    rw [laterSucc_map]

/-- The comparison `▷_X P → ▷_{ΔX}(P)` over `ΔX`. -/
def laterSliceHom : (toSlice X 𝒩).obj (later ρ P) ⟶
    (sliceLater ρ (𝟙_ C) 𝒩 (delta X 𝒩)).obj ((toSlice X 𝒩).obj P) :=
  delayedLift (nextNat ρ (𝟙_ C) 𝒩) ((toSlice X 𝒩).obj P) (laterForget ρ P)
    (laterForget_condition ρ P)

theorem laterSliceHom_fst : (laterSliceHom ρ P).left.arrow ≫
    (delayedFst (nextNat ρ (𝟙_ C) 𝒩) ((toSlice X 𝒩).obj P)).arrow = laterForgetArrow ρ P :=
  congrArg Hom.arrow (delayedLift_fst (nextNat ρ (𝟙_ C) 𝒩) ((toSlice X 𝒩).obj P)
    (Y := (toSlice X 𝒩).obj (later ρ P)) (laterForget ρ P) (laterForget_condition ρ P))

theorem laterSliceHom_hom : (laterSliceHom ρ P).left.arrow ≫
    ((sliceLater ρ (𝟙_ C) 𝒩 (delta X 𝒩)).obj ((toSlice X 𝒩).obj P)).hom.arrow =
      (structureMap (later ρ P)).arrow :=
  congrArg Hom.arrow (Over.w (laterSliceHom ρ P))

/-- The elements of `▷_X P` are those of the delayed fibre. -/
theorem laterSliceHom_bijective
    (d : T ⟶ ((sliceLater ρ (𝟙_ C) 𝒩 (delta X 𝒩)).obj ((toSlice X 𝒩).obj P)).left.total) :
    ∃! w : T ⟶ (later ρ P).total, w ≫ (laterSliceHom ρ P).left.arrow = d := by
  let φ := (laterSliceHom ρ P).left.arrow
  let D := (sliceLater ρ (𝟙_ C) 𝒩 (delta X 𝒩)).obj ((toSlice X 𝒩).obj P)
  have hs : ∀ {U : C} (w : U ⟶ (later ρ P).total),
      (w ≫ φ) ≫ D.hom.arrow = lift (w ≫ (later ρ P).stage) (w ≫ (later ρ P).base) := by
    intro U w
    rw [Category.assoc]
    refine (congrArg (w ≫ ·) (laterSliceHom_hom ρ P)).trans ?_
    exact comp_lift _ _ _
  have hf : ∀ {U : C} (w : U ⟶ (later ρ P).total),
      (w ≫ φ) ≫ (delayedFst (nextNat ρ (𝟙_ C) 𝒩) ((toSlice X 𝒩).obj P)).arrow =
        w ≫ laterForgetArrow ρ P := by
    intro U w
    rw [Category.assoc]
    exact congrArg (w ≫ ·) (laterSliceHom_fst ρ P)
  -- the elements are determined by their stage, base point and projection
  have hu : ∀ {U : C} (w w' : U ⟶ (later ρ P).total), w ≫ φ = w' ≫ φ → w = w' := by
    intro U w w' h
    have h₁ : lift (w ≫ (later ρ P).stage) (w ≫ (later ρ P).base) =
        lift (w' ≫ (later ρ P).stage) (w' ≫ (later ρ P).base) := by rw [← hs, ← hs, h]
    have h₂ : w ≫ laterForgetArrow ρ P = w' ≫ laterForgetArrow ρ P := by rw [← hf, ← hf, h]
    have hst : w ≫ (later ρ P).stage = w' ≫ (later ρ P).stage := by
      simpa only [lift_fst] using congrArg (· ≫ fst _ _) h₁
    have hba : w ≫ (later ρ P).base = w' ≫ (later ρ P).base := by
      simpa only [lift_snd] using congrArg (· ≫ snd _ _) h₁
    refine 𝒩.hom_ext_on ρ (w ≫ (later ρ P).stage) (fun S e he => ?_) (fun S e k hk => ?_)
    · have h₃ : (e ≫ w) ≫ (later ρ P).stage = 𝒩.zeroAt S := by rw [Category.assoc, he]
      have h₄ : (e ≫ w') ≫ (later ρ P).stage = 𝒩.zeroAt S := by rw [Category.assoc, ← hst, he]
      rw [later_zero ρ h₃, later_zero ρ h₄, Category.assoc e w, Category.assoc e w', hba]
    · have h₃ : (e ≫ w) ≫ (later ρ P).stage = k ≫ 𝒩.succ := by rw [Category.assoc, hk]
      have h₄ : (e ≫ w') ≫ (later ρ P).stage = k ≫ 𝒩.succ := by rw [Category.assoc, ← hst, hk]
      obtain ⟨a, ha, -⟩ := later_succ ρ h₃
      obtain ⟨a', ha', -⟩ := later_succ ρ h₄
      have h₅ := congrArg (e ≫ ·) h₂
      rw [← Category.assoc, ← Category.assoc, ha, ha', Category.assoc, Category.assoc,
        laterSucc_forget] at h₅
      rw [ha, ha', (cancel_mono (laterSucc ρ (forgetBase P))).mp h₅]
  let s : T ⟶ (delta X 𝒩).total := d ≫ D.hom.arrow
  let x : T ⟶ X := (s : T ⟶ 𝒩.N ⊗ X) ≫ snd _ _
  have hsx : ∀ {U : C} (e : U ⟶ T), (e ≫ s : U ⟶ 𝒩.N ⊗ X) =
      lift ((e ≫ s) ≫ (delta X 𝒩).stage) (e ≫ x) := by
    intro U e
    change _ = lift ((e ≫ s) ≫ fst _ _) (e ≫ s ≫ snd _ _)
    rw [← Category.assoc e s (snd _ _), ← comp_lift, lift_fst_snd]
    exact (Category.comp_id _).symm
  obtain ⟨b, h₁, h₂⟩ := (𝒩.isDisjointUnion ρ).exists_cases (D := (later ρ P).total)
    (s ≫ (delta X 𝒩).stage)
    (P₁ := fun S e b => b ≫ φ = e ≫ d) (P₂ := fun S e b => b ≫ φ = e ≫ d)
    (fun S S' e c b h => by rw [Category.assoc, h, Category.assoc])
    (fun S S' e c b h => by rw [Category.assoc, h, Category.assoc])
    (fun S e y hy => by
      have hz : (e ≫ s) ≫ (delta X 𝒩).stage = 𝒩.zeroAt S := by
        rw [Category.assoc, hy, toUnit_unique y (toUnit S)]
      refine ⟨(e ≫ x) ≫ laterZero ρ P, (delayed_zero ρ ((toSlice X 𝒩).obj P) hz).unique ?_
        (Category.assoc _ _ _)⟩
      refine (hs _).trans ?_
      rw [laterZero_stage, laterZero_base, ← hz]
      exact (hsx e).symm)
    (fun S e k hk => by
      have hz : (e ≫ s) ≫ (delta X 𝒩).stage = k ≫ 𝒩.succ := by rw [Category.assoc, hk]
      let s' : S ⟶ (delta X 𝒩).total := (lift k (e ≫ x) : S ⟶ 𝒩.N ⊗ X)
      have hr : (delta X 𝒩).Res (e ≫ s) k s' := by
        refine (constant_res (toUnit X) _ _ _).mpr ⟨?_, ?_⟩
        · refine (congrArg (fun j => 𝒩.le.Factors (lift k j)) hz).mpr ?_
          exact 𝒩.le_succ (𝒩.le_refl _)
        · exact congrArg (lift k ·) (Category.assoc _ _ _).symm
      obtain ⟨(a : S ⟶ P.total), ⟨ha, hd⟩, -⟩ :=
        (delayed_succ ρ ((toSlice X 𝒩).obj P) hz hr).2 (e ≫ d)
        (Category.assoc _ _ _)
      have ha' : lift (a ≫ P.stage) (a ≫ P.base) = lift k (e ≫ x) :=
        (comp_lift _ _ _).symm.trans ha
      have ha₁ : a ≫ P.stage = k := by
        simpa only [lift_fst] using congrArg (· ≫ fst _ _) ha'
      have ha₂ : a ≫ P.base = e ≫ x := by
        simpa only [lift_snd] using congrArg (· ≫ snd _ _) ha'
      refine ⟨a ≫ laterSucc ρ P,
        ((delayed_succ ρ ((toSlice X 𝒩).obj P) hz hr).1 a ha).unique
        ⟨?_, ?_⟩ ⟨Category.assoc _ _ _, hd⟩⟩
      · refine (hs _).trans ?_
        rw [laterSucc_stage, laterSucc_base, ha₁, ha₂, ← hz]
        exact (hsx e).symm
      · rw [hf, Category.assoc, laterSucc_forget]
        rfl)
  refine ⟨b, ?_, fun w hw => hu w b ?_⟩
  · exact (𝒩.isDisjointUnion ρ).hom_ext_cases (s ≫ (delta X 𝒩).stage)
      (fun S e y hy => by rw [← Category.assoc]; exact h₁ e y hy)
      (fun S e k hk => by rw [← Category.assoc]; exact h₂ e k hk)
  · refine hw.trans (Eq.symm ?_)
    exact (𝒩.isDisjointUnion ρ).hom_ext_cases (s ≫ (delta X 𝒩).stage)
      (fun S e y hy => by rw [← Category.assoc]; exact h₁ e y hy)
      (fun S e k hk => by rw [← Category.assoc]; exact h₂ e k hk)

/-- **For `S = ΔX` the shift is `▷_X`**, on one diagram over `X`. -/
def laterSliceObjIso : (toSlice X 𝒩).obj (later ρ P) ≅
    (sliceLater ρ (𝟙_ C) 𝒩 (delta X 𝒩)).obj ((toSlice X 𝒩).obj P) :=
  have h := laterSliceHom_bijective ρ P (𝟙 _)
  Over.isoMk (isoOfArrow (laterSliceHom ρ P).left h.choose
    ((laterSliceHom_bijective ρ P (laterSliceHom ρ P).left.arrow).unique
      (by rw [Category.assoc, h.choose_spec.1, Category.comp_id]) (Category.id_comp _))
    h.choose_spec.1) (Over.w (laterSliceHom ρ P))

variable (X 𝒩) in
/-- **For `S = ΔX` the shift is `▷_X`**, which keeps `x : X` fixed: diagrams over `X` are the slice
over `ΔX`, and `▷_X` corresponds to `▷_{ΔX}`, naturally. -/
def laterSliceIso : laterFunctor ρ X 𝒩 ⋙ toSlice X 𝒩 ≅
    toSlice X 𝒩 ⋙ sliceLater ρ (𝟙_ C) 𝒩 (delta X 𝒩) :=
  NatIso.ofComponents (laterSliceObjIso ρ) fun {P Q} f => by
    refine delayed_hom_ext (hom_ext ?_)
    change ((laterMap ρ f).arrow ≫ (laterSliceHom ρ Q).left.arrow) ≫
        (delayedFst (nextNat ρ (𝟙_ C) 𝒩) ((toSlice X 𝒩).obj Q)).arrow =
      ((laterSliceHom ρ P).left.arrow ≫
        ((sliceLater ρ (𝟙_ C) 𝒩 (delta X 𝒩)).map ((toSlice X 𝒩).map f)).left.arrow) ≫
          (delayedFst (nextNat ρ (𝟙_ C) 𝒩) ((toSlice X 𝒩).obj Q)).arrow
    have k := congrArg Hom.arrow
      (delayed_map_fst (nextNat ρ (𝟙_ C) 𝒩) ((toSlice X 𝒩).map f))
    rw [comp_arrow, comp_arrow] at k
    rw [Category.assoc, laterSliceHom_fst, Category.assoc, k, ← Category.assoc,
      laterSliceHom_fst]
    change _ = laterForgetArrow ρ P ≫ (laterMap ρ ((toSlice X 𝒩).map f).left).arrow
    refine (later_isDisjointUnion ρ P).hom_ext ?_ ?_
    · rw [laterZero_map_assoc, laterZero_forget, laterZero_forget_assoc, laterZero_map]
      rfl
    · rw [laterSucc_map_assoc, laterSucc_forget, laterSucc_forget_assoc, laterSucc_map]
      rfl

/-- The comparison is compatible with `next`. -/
theorem laterSliceIso_next : (toSlice X 𝒩).map (next ρ P) ≫ (laterSliceIso ρ X 𝒩).hom.app P =
    delayedNextApp (nextNat ρ (𝟙_ C) 𝒩) ((toSlice X 𝒩).obj P) := by
  refine delayed_hom_ext (hom_ext ?_)
  have k := congrArg Hom.arrow
    (delayedNextApp_fst (nextNat ρ (𝟙_ C) 𝒩) ((toSlice X 𝒩).obj P))
  refine Eq.trans ?_ k.symm
  change ((next ρ P).arrow ≫ (laterSliceHom ρ P).left.arrow) ≫ _ = (next ρ (forgetBase P)).arrow
  rw [Category.assoc, laterSliceHom_fst]
  refine 𝒩.hom_ext_on ρ P.stage (fun S e he => ?_) (fun S e k hk => ?_)
  · have he' : e ≫ (forgetBase P).stage = 𝒩.zeroAt S := he
    refine Eq.trans ?_ (next_zero ρ (A := forgetBase P) he').symm
    rw [← Category.assoc, next_zero ρ he, Category.assoc, laterZero_forget, ← Category.assoc]
    congr 1
    exact toUnit_unique _ _
  · obtain ⟨b, hb⟩ := exists_res (A := P) (a := e) (m := k)
      (by rw [hk]; exact 𝒩.le_succ (𝒩.le_refl k))
    have hk' : e ≫ (forgetBase P).stage = k ≫ 𝒩.succ := hk
    rw [← Category.assoc, next_succ ρ hk hb, Category.assoc, laterSucc_forget]
    exact (next_succ ρ (A := forgetBase P) hk' hb).symm

end Constant

end InverseDiagram

end EffectiveDomainTheory
