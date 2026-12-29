import EffectiveDomainTheory.DomainTheory.LiftOrder
import EffectiveDomainTheory.DomainTheory.EffectiveDcpos

/-!
# The domain lift `D⊥` (§22, Lemma 22.1)

For a dcpo `D`, the lift `D⊥ = Σ_{p : Ω} D^p` is the object of partial elements with
Ω-extents, `(omegaLift ρ D).obj`, ordered by extension (`Partial.obj`). It is built from the
partial map classifier of §5 for the dominance `⊤`, so its elements are dependent
extents. No option type is used.

* `Partial.supArrow`: the supremum of an ideal `J` of partial elements. Its extent is
  `p_J ⇔ ∃ z ∈ J. dom z`, written as `∃ x. η x ∈ J` (`Partial.factors_supExtent`). Over the
  extent, the values of the defined members of `J` form an inhabited directed family
  (`Partial.values_isIdeal`); the value is its supremum in `D` (`Partial.supArrow_eq_iff`).
  Testing upper bounds proves that it is `sup J` (`Partial.supArrow_relates_iff`).
* `Partial.dcpo D`: `D⊥` is a dcpo. `⊥` is least (`Partial.bot_isBottom`) and the unit
  `η_D` is Scott-continuous (`Partial.etaHom`).
* `Partial.extArrow`: for a monotone `f : D → E` into an Ω-category with least element `b`,
  `f⊥(p, x) = sup ({b} ∪ {f(x(a)) | a : p})`. The union is the impredicative disjunction
  `Truth.disj`, since the ambient category has no coproducts in general. The family is
  inhabited and directed (`Partial.ext_isIdeal`). `f⊥` is strict and extends `f`
  (`Partial.bot_extArrow`, `Partial.eta_extArrow`); it preserves directed suprema when `f`
  does (`Partial.ext_preservesSup`), by interchange of the two suprema.
* Every partial element is the directed supremum of `⊥` and the `η(x(a))` for `a : p`
  (`Partial.approx_eq_id`). So a strict Scott-continuous map out of `D⊥` is determined by its
  restriction along `η` (`Partial.extArrow_unique`).
* `Partial.freePointed`, `Partial.freePointedAdjunction`: `D⊥` is the free pointed dcpo on
  `D` for strict Scott-continuous maps out of it (Lemma 22.1).
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality IndexedLogic InternalLogic

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω Γ Δ S T Y : C} {ρ : SubobjectRepresentableBy Ω}

/-! ## Impredicative disjunction -/

namespace Truth

variable (ρ) in
/-- `P ∨ Q = ∀r. (P ⇒ r) ⇒ (Q ⇒ r) ⇒ r`. -/
def disj (P Q : Subobject Γ) : Subobject Γ :=
  forallOn ρ Ω (implies ρ (implies ρ (pull (snd Ω Γ) P) (pull (fst Ω Γ) (value ρ)))
    (implies ρ (implies ρ (pull (snd Ω Γ) Q) (pull (fst Ω Γ) (value ρ)))
      (pull (fst Ω Γ) (value ρ))))

theorem disj_inl {P : Subobject Γ} (Q : Subobject Γ) {x : T ⟶ Γ} (h : P.Factors x) :
    (disj ρ P Q).Factors x := by
  apply (holds_forallOn ρ _ _).mpr
  intro S e r
  simp only [holds_implies, holds_pull, comp_lift, lift_fst, lift_snd]
  intro S₁ e₁ hP S₂ e₂ _
  have h' := hP e₂ (by
    rw [← Category.assoc, ← Category.assoc]
    exact holds_precomp h _)
  simpa only [Category.assoc] using h'

theorem disj_inr (P : Subobject Γ) {Q : Subobject Γ} {x : T ⟶ Γ} (h : Q.Factors x) :
    (disj ρ P Q).Factors x := by
  apply (holds_forallOn ρ _ _).mpr
  intro S e r
  simp only [holds_implies, holds_pull, comp_lift, lift_fst, lift_snd]
  intro S₁ e₁ _ S₂ e₂ hQ
  have h' := hQ (𝟙 S₂) (by
    rw [Category.id_comp, ← Category.assoc, ← Category.assoc]
    exact holds_precomp h _)
  simpa only [Category.id_comp] using h'

/-- Elimination of `P ∨ Q` into a predicate `R` of the context. -/
theorem disj_elim {P Q : Subobject Γ} {x : T ⟶ Γ} (h : (disj ρ P Q).Factors x)
    (R : Subobject T) (hP : ∀ ⦃S : C⦄ (e : S ⟶ T), P.Factors (e ≫ x) → R.Factors e)
    (hQ : ∀ ⦃S : C⦄ (e : S ⟶ T), Q.Factors (e ≫ x) → R.Factors e) : R.Factors (𝟙 T) := by
  have h1 := (holds_forallOn ρ _ _).mp h (𝟙 T) (name ρ R)
  simp only [holds_implies, holds_pull, comp_lift, lift_fst, lift_snd] at h1
  have k := h1 (𝟙 T) (fun S₂ e₂ hp => by
      rw [Category.id_comp]
      exact (holds_name (ρ := ρ) R e₂).mpr
        (hP _ (by simpa only [Category.id_comp, Category.comp_id] using hp)))
    (𝟙 T) (fun S₃ e₃ hq => by
      rw [Category.id_comp, Category.id_comp]
      exact (holds_name (ρ := ρ) R e₃).mpr
        (hQ _ (by simpa only [Category.id_comp, Category.comp_id] using hq)))
  have k' := (holds_name (ρ := ρ) R (𝟙 T)).mp
  rw [Category.id_comp] at k'
  exact k' (by simpa only [Category.id_comp] using k)

end Truth

/-! ## Least elements -/

/-- `b` is a least global element of the Ω-category `E`. -/
def IsBottom (E : OmegaCat ρ) (b : 𝟙_ C ⟶ E.carrier) : Prop :=
  ∀ ⦃Γ : C⦄ (x : Γ ⟶ E.carrier), E.relates (toUnit Γ ≫ b) x

/-- A Scott-continuous map is determined by an equality of upper bounds in one direction:
the other inequality holds for every monotone map. -/
theorem Ideal.preservesSup_of_le {D E : Ideal.Algebra ρ} (f : D.A ⟶ E.A)
    (h : ∀ ⦃T : C⦄ (I : T ⟶ (Ideal.obj D.A).carrier),
      E.A.relates ((I ≫ D.a.arrow) ≫ f.arrow)
        (I ≫ (Ideal.completionFunctor.map f).arrow ≫ E.a.arrow)) :
    Ideal.PreservesSup f := by
  apply OmegaFunctor.ext
  simp only [OmegaFunctor.arrow_comp]
  apply Ideal.algebra_separated E
  · apply (Ideal.algebra_sup_le E _ _).mpr
    intro T e p hp
    rw [Ideal.mem_lowerImage] at hp
    obtain ⟨S, d, hd, q, hq, hpq⟩ := hp
    have := hd
    apply E.A.reflect d
    have hq' := f.map_rel (Ideal.le_sup D hq)
    simpa only [Category.assoc] using E.A.trans hpq hq'
  · simpa only [Category.id_comp] using h (𝟙 _)

namespace Partial

/-! ## Suprema of ideals of partial elements -/

section Sup

variable (D : Ideal.Algebra ρ)

/-- `p_J ⇔ ∃ z ∈ J. dom z`, written as `∃ x. η x ∈ J`. -/
def supExtent : Subobject (Ideal.obj (obj (omegaLift ρ) D.A)).carrier :=
  existsOn D.A.carrier
    (pull (lift (fst _ _ ≫ (omegaLift ρ D.A.carrier).defined) (snd _ _))
      (Ideal.family (obj (omegaLift ρ) D.A)))

/-- The defined values `{x | η x ∈ J}` of a family of ideals of partial elements. -/
def values (J : Γ ⟶ (Ideal.obj (obj (omegaLift ρ) D.A)).carrier) :
    Subobject (D.A.carrier ⊗ Γ) :=
  pull (lift (fst _ _ ≫ (omegaLift ρ D.A.carrier).defined) (snd _ _ ≫ J))
    (Ideal.family (obj (omegaLift ρ) D.A))

variable {D}

theorem factors_supExtent (J : Γ ⟶ (Ideal.obj (obj (omegaLift ρ) D.A)).carrier) :
    (supExtent D).Factors J ↔ Locally Γ (fun T e => ∃ x : T ⟶ D.A.carrier,
      Ideal.Mem (obj (omegaLift ρ) D.A) (x ≫ (omegaLift ρ D.A.carrier).defined) (e ≫ J)) := by
  rw [supExtent, holds_existsOn]
  simp only [holds_pull, comp_lift, lift_fst_assoc, lift_snd]

theorem holds_values (J : Γ ⟶ (Ideal.obj (obj (omegaLift ρ) D.A)).carrier)
    (x : T ⟶ D.A.carrier) (j : T ⟶ Γ) :
    Family.Holds (values D J) x j ↔
      Ideal.Mem (obj (omegaLift ρ) D.A) (x ≫ (omegaLift ρ D.A.carrier).defined) (j ≫ J) := by
  simp only [values, Family.Holds, holds_pull, comp_lift, lift_fst_assoc, lift_snd_assoc]

/-- Under the extent, the values of the defined members of `J` form an ideal of `D`: a common
upper member of `J` supplies a common upper value. -/
theorem values_isIdeal (J : Γ ⟶ (Ideal.obj (obj (omegaLift ρ) D.A)).carrier)
    (hJ : (supExtent D).Factors J) : Ideal.IsIdeal D.A (values D J) where
  lower j a b hab hb := by
    rw [holds_values] at hb ⊢
    exact Ideal.lower _ ((eta (omegaLift ρ) D.A).map_rel hab) hb
  inhabited j := by
    have h := (factors_supExtent (j ≫ J)).mp (holds_precomp hJ j)
    refine h.map fun S e ⟨x, hx⟩ => ⟨x, ?_⟩
    rw [holds_values, Category.assoc]
    exact hx
  directed j a b ha hb := by
    rw [holds_values] at ha hb
    refine (Ideal.directed _ ha hb).map fun S e ⟨z, hz, haz, hbz⟩ => ?_
    rw [← Category.assoc, eta_relates_iff] at haz hbz
    obtain ⟨y, rfl, hay⟩ := haz
    obtain ⟨y', hy', hby⟩ := hbz
    rw [value_unique hy' rfl] at hby
    refine ⟨y, ?_, hay, hby⟩
    rw [holds_values, Category.assoc]
    exact hz

variable (D)

/-- The value of the supremum over its extent: the supremum in `D` of the defined values. -/
def supValue : (supExtent D : C) ⟶ D.A.carrier :=
  Ideal.encode D.A (values D (supExtent D).arrow)
    (values_isIdeal _ (by simpa only [Category.id_comp] using
      Subobject.factors_comp_arrow (P := supExtent D) (𝟙 _))) ≫ D.a.arrow

/-- The supremum of an ideal of partial elements. -/
def supArrow : (Ideal.obj (obj (omegaLift ρ) D.A)).carrier ⟶ (omegaLift ρ D.A.carrier).obj :=
  (omegaLift ρ D.A.carrier).name (supExtent D).arrow (supValue D) (admissible_all _ _)

variable {D}

/-- `sup J` is defined with value `x` exactly when the defined values of `J` form an ideal `I`
of `D` with supremum `x`. -/
theorem supArrow_eq_iff (J : Γ ⟶ (Ideal.obj (obj (omegaLift ρ) D.A)).carrier)
    (x : Γ ⟶ D.A.carrier) :
    J ≫ supArrow D = x ≫ (omegaLift ρ D.A.carrier).defined ↔
      ∃ I : Γ ⟶ (Ideal.obj D.A).carrier, (∀ ⦃T : C⦄ (e : T ⟶ Γ) (y : T ⟶ D.A.carrier),
        Ideal.Mem D.A y (e ≫ I) ↔
          Ideal.Mem (obj (omegaLift ρ) D.A) (y ≫ (omegaLift ρ D.A.carrier).defined) (e ≫ J)) ∧
        x = I ≫ D.a.arrow := by
  rw [supArrow, (omegaLift ρ D.A.carrier).value_iff ((omegaLift ρ D.A.carrier).name_pullback ..)]
  constructor
  · rintro ⟨w, hw, rfl⟩
    refine ⟨w ≫ Ideal.encode D.A _ _, fun T e y => ?_, by rw [supValue, Category.assoc]⟩
    rw [← Category.assoc, Ideal.mem_encode, holds_values, Category.assoc, hw]
  · rintro ⟨I, hI, rfl⟩
    have hJ : (supExtent D).Factors J := (factors_supExtent J).mpr
      ((Ideal.inhabited D.A I).map fun T e ⟨y, hy⟩ => ⟨y, (hI e y).mp hy⟩)
    refine ⟨(supExtent D).factorThru J hJ, Subobject.factorThru_arrow .., ?_⟩
    rw [supValue, ← Category.assoc]
    congr 1
    apply Ideal.ext
    intro T e y
    rw [← Category.assoc, Ideal.mem_encode, holds_values, Category.assoc,
      Subobject.factorThru_arrow, hI]

/-- `sup J` is defined exactly where `J` has a defined member. -/
theorem supArrow_defined_iff (J : Γ ⟶ (Ideal.obj (obj (omegaLift ρ) D.A)).carrier) :
    (∃ x : Γ ⟶ D.A.carrier, J ≫ supArrow D = x ≫ (omegaLift ρ D.A.carrier).defined) ↔
      (supExtent D).Factors J := by
  constructor
  · rintro ⟨x, hx⟩
    rw [supArrow, (omegaLift ρ D.A.carrier).value_iff
      ((omegaLift ρ D.A.carrier).name_pullback ..)] at hx
    obtain ⟨w, hw, -⟩ := hx
    rw [← hw]
    exact Subobject.factors_comp_arrow w
  · intro hJ
    refine ⟨(supExtent D).factorThru J hJ ≫ supValue D, ?_⟩
    rw [supArrow, (omegaLift ρ D.A.carrier).value_iff
      ((omegaLift ρ D.A.carrier).name_pullback ..)]
    exact ⟨_, Subobject.factorThru_arrow .., rfl⟩

theorem supArrow_defined_of_mem {J : Γ ⟶ (Ideal.obj (obj (omegaLift ρ) D.A)).carrier}
    (h : Locally Γ (fun T e => ∃ x : T ⟶ D.A.carrier,
      Ideal.Mem (obj (omegaLift ρ) D.A) (x ≫ (omegaLift ρ D.A.carrier).defined) (e ≫ J))) :
    ∃ x : Γ ⟶ D.A.carrier, J ≫ supArrow D = x ≫ (omegaLift ρ D.A.carrier).defined :=
  (supArrow_defined_iff J).mpr ((factors_supExtent J).mpr h)

/-- The value of `sup J` bounds the defined values of `J`. -/
theorem le_supArrow_value {J : Γ ⟶ (Ideal.obj (obj (omegaLift ρ) D.A)).carrier}
    {x : Γ ⟶ D.A.carrier} (h : J ≫ supArrow D = x ≫ (omegaLift ρ D.A.carrier).defined)
    (e : T ⟶ Γ) (y : T ⟶ D.A.carrier)
    (hy : Ideal.Mem (obj (omegaLift ρ) D.A) (y ≫ (omegaLift ρ D.A.carrier).defined) (e ≫ J)) :
    D.A.relates y (e ≫ x) := by
  obtain ⟨I, hI, rfl⟩ := (supArrow_eq_iff J x).mp h
  rw [← Category.assoc]
  exact Ideal.le_sup D ((hI e y).mpr hy)

/-- The value of `sup J` is below every upper bound of the defined values of `J`. -/
theorem supArrow_value_le {J : Γ ⟶ (Ideal.obj (obj (omegaLift ρ) D.A)).carrier}
    {x : Γ ⟶ D.A.carrier} (h : J ≫ supArrow D = x ≫ (omegaLift ρ D.A.carrier).defined)
    (u : Γ ⟶ D.A.carrier) (hu : ∀ ⦃T : C⦄ (e : T ⟶ Γ) (y : T ⟶ D.A.carrier),
      Ideal.Mem (obj (omegaLift ρ) D.A) (y ≫ (omegaLift ρ D.A.carrier).defined) (e ≫ J) →
        D.A.relates y (e ≫ u)) :
    D.A.relates x u := by
  obtain ⟨I, hI, rfl⟩ := (supArrow_eq_iff J x).mp h
  exact (Ideal.algebra_sup_le D I u).mpr fun T e y hy => hu e y ((hI e y).mp hy)

/-- Testing upper bounds: `sup J ≤ t ⇔ ∀ z ∈ J. z ≤ t`. -/
theorem supArrow_relates_iff (J : Γ ⟶ (Ideal.obj (obj (omegaLift ρ) D.A)).carrier)
    (t : Γ ⟶ (omegaLift ρ D.A.carrier).obj) :
    (obj (omegaLift ρ) D.A).relates (J ≫ supArrow D) t ↔
      ∀ ⦃T : C⦄ (e : T ⟶ Γ) (z : T ⟶ (omegaLift ρ D.A.carrier).obj),
        Ideal.Mem (obj (omegaLift ρ) D.A) z (e ≫ J) →
          (obj (omegaLift ρ) D.A).relates z (e ≫ t) := by
  constructor
  · intro h T e z hz
    refine (relates_iff z (e ≫ t)).mpr fun T' e' x hx => ?_
    have hx' : Ideal.Mem (obj (omegaLift ρ) D.A) (x ≫ (omegaLift ρ D.A.carrier).defined)
        ((e' ≫ e) ≫ J) := by
      rw [← hx, Category.assoc]
      exact Ideal.mem_reindex _ hz e'
    obtain ⟨x', hx''⟩ := supArrow_defined_of_mem (J := (e' ≫ e) ≫ J)
      (Locally.here ⟨x, by simpa only [Category.id_comp] using hx'⟩)
    have h' := (obj (omegaLift ρ) D.A).reindex (e' ≫ e) h
    rw [← Category.assoc, hx'', eta_relates_iff] at h'
    obtain ⟨y, hy, hxy⟩ := h'
    refine ⟨y, by simpa only [Category.assoc] using hy, D.A.trans ?_ hxy⟩
    simpa only [Category.id_comp] using le_supArrow_value hx'' (𝟙 _) x
      (by simpa only [Category.id_comp] using hx')
  · intro h
    refine (relates_iff _ t).mpr fun T e x hx => ?_
    rw [← Category.assoc] at hx
    obtain ⟨I, hI, rfl⟩ := (supArrow_eq_iff (e ≫ J) x).mp hx
    obtain ⟨y, hy⟩ := exists_value_of_locally ((Ideal.inhabited D.A I).map
      fun S d ⟨y₀, hy₀⟩ => by
        have k := h (d ≫ e) _ (by simpa only [Category.assoc] using (hI d y₀).mp hy₀)
        rw [eta_relates_iff] at k
        obtain ⟨y₁, hy₁, -⟩ := k
        exact ⟨y₁, by simpa only [Category.assoc] using hy₁⟩)
    refine ⟨y, hy, (Ideal.algebra_sup_le D I y).mpr fun T' e' p hp => ?_⟩
    have k := h (e' ≫ e) _ (by simpa only [Category.assoc] using (hI e' p).mp hp)
    rwa [Category.assoc, hy, ← Category.assoc, eta_relates_eta] at k

variable (D)

/-- The supremum of ideals of partial elements, as an Ω-functor. -/
def sup : Ideal.obj (obj (omegaLift ρ) D.A) ⟶ obj (omegaLift ρ) D.A :=
  OmegaFunctor.ofArrow (supArrow D) (by
    intro T J J' h
    refine (supArrow_relates_iff J (J' ≫ supArrow D)).mpr fun S e z hz => ?_
    exact (supArrow_relates_iff J' (J' ≫ supArrow D)).mp
      ((obj (omegaLift ρ) D.A).refl _) e z ((Ideal.relates_iff _ _ _).mp h e z hz))

@[simp] theorem sup_arrow : (sup D).arrow = supArrow D := rfl

theorem sup_adjoint : OmegaFunctor.IsAdjoint (sup D) (Ideal.yoneda (obj (omegaLift ρ) D.A)) := by
  refine (OmegaFunctor.isAdjoint_iff _ _).mpr fun T J t => ?_
  refine (supArrow_relates_iff J t).trans (Iff.trans ?_ (Ideal.relates_iff _ J _).symm)
  refine forall_congr' fun S => forall_congr' fun e => forall_congr' fun z =>
    imp_congr_right fun _ => ?_
  rw [← Category.assoc, Ideal.mem_yoneda]

/-- Lemma 22.1: `D⊥` is a dcpo. -/
def dcpo : Ideal.Algebra ρ :=
  Ideal.algebraOfSup (P := obj (omegaLift ρ) D.A) (sup D)
    (separated (L := omegaLift ρ) (P := D.A) (Ideal.algebra_separated D)) (sup_adjoint D)

@[simp] theorem dcpo_A : (dcpo D).A = obj (omegaLift ρ) D.A := rfl

@[simp] theorem dcpo_a_arrow : (dcpo D).a.arrow = supArrow D := rfl

/-- The partial element with false extent is least. -/
theorem bot_isBottom (P : OmegaCat ρ) : IsBottom (obj (omegaLift ρ) P) (bot ρ P.carrier) :=
  fun _ s => bot_relates P s

/-- The unit `η_D : D → D⊥` is Scott-continuous. -/
def etaHom : D ⟶ dcpo D where
  f := eta (omegaLift ρ) D.A
  h := Ideal.preservesSup_of_le (D := D) (E := dcpo D) _ fun T I => by
    change (obj (omegaLift ρ) D.A).relates ((I ≫ D.a.arrow) ≫ (omegaLift ρ D.A.carrier).defined)
      (I ≫ (Ideal.completionFunctor.map (eta (omegaLift ρ) D.A)).arrow ≫ supArrow D)
    rw [eta_relates_iff]
    obtain ⟨y, hy⟩ := supArrow_defined_of_mem (D := D)
      (J := I ≫ (Ideal.completionFunctor.map (eta (omegaLift ρ) D.A)).arrow)
      ((Ideal.inhabited D.A I).map fun S e ⟨x, hx⟩ => ⟨x, by
        simpa only [eta_arrow, Category.assoc] using
          Ideal.mem_lowerImage_of_mem (eta (omegaLift ρ) D.A) hx⟩)
    refine ⟨y, by rw [← hy, Category.assoc], (Ideal.algebra_sup_le D I y).mpr fun S e p hp => ?_⟩
    exact le_supArrow_value hy e p (by
      simpa only [eta_arrow, Category.assoc] using
        Ideal.mem_lowerImage_of_mem (eta (omegaLift ρ) D.A) hp)

@[simp] theorem etaHom_f : (etaHom D).f = eta (omegaLift ρ) D.A := rfl

end Sup

/-! ## The strict extension `f⊥` -/

section Extension

variable {P E : OmegaCat ρ} (f : P ⟶ E) (b : 𝟙_ C ⟶ E.carrier)

/-- `u ≤ b`, in the variables `(u, s)`. -/
private def belowBot : Subobject (E.carrier ⊗ (omegaLift ρ P.carrier).obj) :=
  pull (lift (fst _ _) (toUnit _ ≫ b)) E.matrix

/-- `∃ y. s = η y ∧ u ≤ f y`, in the variables `(u, s)`. -/
private def belowValue : Subobject (E.carrier ⊗ (omegaLift ρ P.carrier).obj) :=
  existsOn P.carrier
    (pull (lift (fst _ _) (snd _ _ ≫ snd _ _)) (graph (omegaLift ρ) P.carrier) ⊓
      pull (lift (snd _ _ ≫ fst _ _) (fst _ _ ≫ f.arrow)) E.matrix)

/-- The lower set generated by `{b} ∪ {f(x(a)) | a : p}`, as a family over partial elements
`s = (p, x)`. The union is the impredicative disjunction. -/
def extIdeal : Subobject (E.carrier ⊗ (omegaLift ρ P.carrier).obj) :=
  Truth.disj ρ (belowBot (P := P) b) (belowValue f)

private theorem factors_belowBot (u : T ⟶ E.carrier) (s : T ⟶ (omegaLift ρ P.carrier).obj) :
    (belowBot (P := P) b).Factors (lift u s) ↔ E.relates u (toUnit T ≫ b) := by
  simp only [belowBot, holds_pull, comp_lift, lift_fst, comp_toUnit_assoc]

private theorem factors_belowValue (u : T ⟶ E.carrier) (s : T ⟶ (omegaLift ρ P.carrier).obj) :
    (belowValue f).Factors (lift u s) ↔ Locally T (fun S e => ∃ y : S ⟶ P.carrier,
      e ≫ s = y ≫ (omegaLift ρ P.carrier).defined ∧ E.relates (e ≫ u) (y ≫ f.arrow)) := by
  rw [belowValue, holds_existsOn]
  simp only [holds_inf, holds_pull, comp_lift, lift_fst, lift_snd, lift_snd_assoc,
    lift_fst_assoc, factors_graph]

theorem ext_inl {u : T ⟶ E.carrier} (s : T ⟶ (omegaLift ρ P.carrier).obj)
    (h : E.relates u (toUnit T ≫ b)) : Family.Holds (extIdeal f b) u s :=
  Truth.disj_inl _ ((factors_belowBot b u s).mpr h)

theorem ext_inr {u : T ⟶ E.carrier} {s : T ⟶ (omegaLift ρ P.carrier).obj} (y : T ⟶ P.carrier)
    (hs : s = y ≫ (omegaLift ρ P.carrier).defined) (h : E.relates u (y ≫ f.arrow)) :
    Family.Holds (extIdeal f b) u s :=
  Truth.disj_inr _ ((factors_belowValue f u s).mpr (Locally.here ⟨y,
    by rw [Category.id_comp, hs], by rwa [Category.id_comp]⟩))

/-- Case analysis on `u ∈ {b} ∪ {f(x(a)) | a : p}`, into a predicate of the context. -/
theorem ext_elim {u : T ⟶ E.carrier} {s : T ⟶ (omegaLift ρ P.carrier).obj}
    (h : Family.Holds (extIdeal f b) u s) (R : Subobject T)
    (h₁ : ∀ ⦃S : C⦄ (e : S ⟶ T), E.relates (e ≫ u) (toUnit S ≫ b) → R.Factors e)
    (h₂ : ∀ ⦃S : C⦄ (e : S ⟶ T) (y : S ⟶ P.carrier),
      e ≫ s = y ≫ (omegaLift ρ P.carrier).defined → E.relates (e ≫ u) (y ≫ f.arrow) →
        R.Factors e) :
    R.Factors (𝟙 T) := by
  refine Truth.disj_elim h R (fun S e he => h₁ e ?_) (fun S e he => ?_)
  · rw [comp_lift] at he
    exact (factors_belowBot b _ _).mp he
  · rw [comp_lift, factors_belowValue] at he
    obtain ⟨S', d, hd, y, hy, hu⟩ := he
    have := hd
    exact holds_of_cover d (h₂ (d ≫ e) y (by simpa only [Category.assoc] using hy)
      (by simpa only [Category.assoc] using hu))

/-- Case analysis on `u ∈ {b} ∪ {f(x(a)) | a : p}`, into an inequality. -/
theorem ext_elim_relates {u : T ⟶ E.carrier} {s : T ⟶ (omegaLift ρ P.carrier).obj}
    (h : Family.Holds (extIdeal f b) u s) {Q : OmegaCat ρ} (a c : T ⟶ Q.carrier)
    (h₁ : ∀ ⦃S : C⦄ (e : S ⟶ T), E.relates (e ≫ u) (toUnit S ≫ b) →
      Q.relates (e ≫ a) (e ≫ c))
    (h₂ : ∀ ⦃S : C⦄ (e : S ⟶ T) (y : S ⟶ P.carrier),
      e ≫ s = y ≫ (omegaLift ρ P.carrier).defined → E.relates (e ≫ u) (y ≫ f.arrow) →
        Q.relates (e ≫ a) (e ≫ c)) :
    Q.relates a c := by
  have k := ext_elim f b h (pull (lift a c) Q.matrix)
    (fun S e he => by rw [holds_pull, comp_lift]; exact h₁ e he)
    (fun S e y hy he => by rw [holds_pull, comp_lift]; exact h₂ e y hy he)
  simpa only [holds_pull, Category.id_comp] using k

variable {b}

/-- Lemma 22.1: the family `{b} ∪ {f(x(a)) | a : p}` is inhabited and directed. -/
theorem ext_isIdeal (hb : IsBottom E b) : Ideal.IsIdeal E (extIdeal f b) where
  lower j a a' haa' ha' := by
    have k := ext_elim f b ha' (pull (lift a j) (extIdeal f b))
      (fun S e he => by
        rw [holds_pull, comp_lift]
        exact ext_inl f b _ (E.trans (E.reindex e haa') he))
      (fun S e y hy he => by
        rw [holds_pull, comp_lift]
        exact ext_inr f b y hy (E.trans (E.reindex e haa') he))
    simpa only [holds_pull, Category.id_comp] using k
  inhabited j := Locally.here ⟨toUnit _ ≫ b, ext_inl f b _ (E.refl _)⟩
  directed {T} j a a' ha ha' := by
    let Φ : Subobject (E.carrier ⊗ T) :=
      pull (lift (fst _ _) (snd _ _ ≫ j)) (extIdeal f b) ⊓
        (pull (lift (snd _ _ ≫ a) (fst _ _)) E.matrix ⊓
          pull (lift (snd _ _ ≫ a') (fst _ _)) E.matrix)
    have hΦ : ∀ {S : C} (e : S ⟶ T) (z : S ⟶ E.carrier), Φ.Factors (lift z e) ↔
        Family.Holds (extIdeal f b) z (e ≫ j) ∧ E.relates (e ≫ a) z ∧ E.relates (e ≫ a') z := by
      intro S e z
      simp only [Φ, holds_inf, holds_pull, comp_lift, lift_fst, lift_snd_assoc]
    have k := ext_elim f b ha (existsOn E.carrier Φ)
      (fun S e he => by
        rw [holds_existsOn]
        refine Locally.here ⟨e ≫ a', ?_⟩
        rw [Category.id_comp, hΦ]
        exact ⟨Family.reindex e ha', E.trans he (hb _), E.refl _⟩)
      (fun S e y hy he => by
        have k' := ext_elim f b (Family.reindex e ha') (pull e (existsOn E.carrier Φ))
          (fun S' e' he' => by
            rw [holds_pull, holds_existsOn]
            refine Locally.here ⟨e' ≫ e ≫ a, ?_⟩
            rw [Category.id_comp, hΦ]
            refine ⟨?_, by rw [Category.assoc]; exact E.refl _,
              E.trans (by simpa only [Category.assoc] using he') (hb _)⟩
            simpa only [Category.assoc] using Family.reindex (e' ≫ e) ha)
          (fun S' e' y' hy' he' => by
            have hyy : y' = e' ≫ y := value_unique hy' (by rw [hy, Category.assoc])
            subst hyy
            rw [holds_pull, holds_existsOn]
            refine Locally.here ⟨(e' ≫ y) ≫ f.arrow, ?_⟩
            rw [Category.id_comp, hΦ]
            refine ⟨ext_inr f b (e' ≫ y) (by simpa only [Category.assoc] using hy') (E.refl _),
              ?_, by simpa only [Category.assoc] using he'⟩
            simpa only [Category.assoc] using E.reindex e' he)
        simpa only [holds_pull, Category.id_comp] using k')
    rw [holds_existsOn] at k
    refine k.map fun S e ⟨z, hz⟩ => ⟨z, ?_⟩
    rwa [Category.comp_id, hΦ] at hz

/-- The family grows with the partial element. -/
theorem ext_mono {s s' : Γ ⟶ (omegaLift ρ P.carrier).obj}
    (h : (obj (omegaLift ρ) P).relates s s') {u : Γ ⟶ E.carrier}
    (hu : Family.Holds (extIdeal f b) u s) : Family.Holds (extIdeal f b) u s' := by
  have k := ext_elim f b hu (pull (lift u s') (extIdeal f b))
    (fun S e he => by
      rw [holds_pull, comp_lift]
      exact ext_inl f b _ he)
    (fun S e y hy he => by
      rw [holds_pull, comp_lift]
      have h' := (obj (omegaLift ρ) P).reindex e h
      rw [hy, eta_relates_iff] at h'
      obtain ⟨y', hy', hyy'⟩ := h'
      exact ext_inr f b y' hy' (E.trans he (f.map_rel hyy')))
  simpa only [holds_pull, Category.id_comp] using k

end Extension

section ExtensionMap

variable {P : OmegaCat ρ} {E : Ideal.Algebra ρ} (f : P ⟶ E.A) {b : 𝟙_ C ⟶ E.A.carrier}
  (hb : IsBottom E.A b)

/-- `f⊥(p, x) = sup ({b} ∪ {f(x(a)) | a : p})`. -/
def extArrow : (omegaLift ρ P.carrier).obj ⟶ E.A.carrier :=
  Ideal.encode E.A (extIdeal f b) (ext_isIdeal f hb) ≫ E.a.arrow

theorem le_extArrow {u : Γ ⟶ E.A.carrier} {s : Γ ⟶ (omegaLift ρ P.carrier).obj}
    (h : Family.Holds (extIdeal f b) u s) : E.A.relates u (s ≫ extArrow f hb) := by
  rw [extArrow, ← Category.assoc]
  exact Ideal.le_sup E ((Ideal.mem_encode _ _ _ u s).mpr h)

theorem extArrow_le (s : Γ ⟶ (omegaLift ρ P.carrier).obj) (u : Γ ⟶ E.A.carrier) :
    E.A.relates (s ≫ extArrow f hb) u ↔ ∀ ⦃T : C⦄ (e : T ⟶ Γ) (v : T ⟶ E.A.carrier),
      Family.Holds (extIdeal f b) v (e ≫ s) → E.A.relates v (e ≫ u) := by
  rw [extArrow, ← Category.assoc, Ideal.algebra_sup_le]
  simp only [← Category.assoc, Ideal.mem_encode]

/-- `f⊥` extends `f`: `f⊥(η y) = f(y)`. -/
theorem eta_extArrow (y : Γ ⟶ P.carrier) :
    (y ≫ (omegaLift ρ P.carrier).defined) ≫ extArrow f hb = y ≫ f.arrow := by
  apply Ideal.algebra_separated E
  · refine (extArrow_le f hb _ _).mpr fun T e v hv => ?_
    refine ext_elim_relates f b hv v (e ≫ y ≫ f.arrow) (fun S e' he' => E.A.trans he' (hb _))
      (fun S e' y' hy' he' => ?_)
    have hyy : y' = e' ≫ e ≫ y := value_unique hy' (by simp only [Category.assoc])
    subst hyy
    simpa only [Category.assoc] using he'
  · exact le_extArrow f hb (ext_inr f b y rfl (E.A.refl _))

/-- `f⊥` is strict. -/
theorem bot_extArrow : bot ρ P.carrier ≫ extArrow f hb = b := by
  apply Ideal.algebra_separated E
  · refine (extArrow_le f hb _ _).mpr fun T e v hv => ?_
    refine ext_elim_relates f b hv v (e ≫ b) (fun S e' he' => ?_) (fun S e' y hy _ => ?_)
    · rw [← Category.assoc, toUnit_unique (e' ≫ e) (toUnit S)]
      exact he'
    · have hS : Truth.Degenerate ρ S :=
        (bot_value (e' ≫ e) y).mp (by simpa only [Category.assoc] using hy)
      exact hS.factors _ _
  · simpa only [toUnit_unit, Category.id_comp] using hb (bot ρ P.carrier ≫ extArrow f hb)

/-- `f⊥`, as an Ω-functor. -/
def extHom : obj (omegaLift ρ) P ⟶ E.A :=
  OmegaFunctor.ofArrow (extArrow f hb) (by
    intro T s s' h
    refine (extArrow_le f hb s _).mpr fun S e v hv => ?_
    rw [← Category.assoc]
    exact le_extArrow f hb (ext_mono f ((obj (omegaLift ρ) P).reindex e h) hv))

@[simp] theorem extHom_arrow : (extHom f hb).arrow = extArrow f hb := rfl

end ExtensionMap

section Continuity

variable {D E : Ideal.Algebra ρ}

/-- A Scott-continuous map, read on arrows. -/
theorem sup_comp_of_preservesSup {f : D.A ⟶ E.A} (hf : Ideal.PreservesSup f)
    (I : Γ ⟶ (Ideal.obj D.A).carrier) :
    (I ≫ D.a.arrow) ≫ f.arrow = (I ≫ (Ideal.completionFunctor.map f).arrow) ≫ E.a.arrow := by
  have h := congrArg (fun g => I ≫ g.arrow) hf
  simpa only [OmegaFunctor.arrow_comp, Category.assoc] using h.symm

/-- `f⊥` preserves directed suprema when `f` does, by interchange of the two suprema. -/
theorem ext_preservesSup {f : D.A ⟶ E.A} (hf : Ideal.PreservesSup f) {b : 𝟙_ C ⟶ E.A.carrier}
    (hb : IsBottom E.A b) : Ideal.PreservesSup (D := dcpo D) (E := E) (extHom f hb) := by
  refine Ideal.preservesSup_of_le (D := dcpo D) (E := E) _ fun T I => ?_
  change E.A.relates ((I ≫ supArrow D) ≫ extArrow f hb) _
  refine (extArrow_le f hb _ _).mpr fun S e v hv => ?_
  refine ext_elim_relates f b hv v _ (fun S' e' he' => E.A.trans he' (hb _))
    (fun S' e' y hy he' => ?_)
  refine E.A.trans he' ?_
  rw [← Category.assoc, ← Category.assoc] at hy
  obtain ⟨I', hI', rfl⟩ := (supArrow_eq_iff _ y).mp hy
  rw [sup_comp_of_preservesSup hf, Ideal.algebra_sup_le]
  intro S'' e₀ w hw
  rw [← Category.assoc, Ideal.mem_lowerImage] at hw
  obtain ⟨V, d, hd, x, hx, hwx⟩ := hw
  have := hd
  apply E.A.reflect d
  refine E.A.trans hwx ?_
  have hx' := (hI' (d ≫ e₀) x).mp (by rwa [Category.assoc])
  have k := Ideal.le_sup E (Ideal.mem_lowerImage_of_mem (extHom f hb) hx')
  rw [extHom_arrow, eta_extArrow] at k
  simpa only [Category.assoc] using k

/-- `f⊥`, as a Scott-continuous map. -/
def extAlgHom (f : D ⟶ E) {b : 𝟙_ C ⟶ E.A.carrier} (hb : IsBottom E.A b) : dcpo D ⟶ E where
  f := extHom f.f hb
  h := ext_preservesSup f.h hb

@[simp] theorem extAlgHom_f_arrow (f : D ⟶ E) {b : 𝟙_ C ⟶ E.A.carrier} (hb : IsBottom E.A b) :
    (extAlgHom f hb).f.arrow = extArrow f.f hb := rfl

variable (D) in
/-- Every partial element `(p, x)` is the directed supremum of `⊥` and the `η(x(a))` for
`a : p`: the extension of `η` is the identity. -/
theorem approx_eq_id :
    extArrow (E := dcpo D) (eta (omegaLift ρ) D.A) (bot_isBottom D.A) = 𝟙 _ := by
  suffices h : ∀ s : (omegaLift ρ D.A.carrier).obj ⟶ (omegaLift ρ D.A.carrier).obj,
      s ≫ extArrow (E := dcpo D) (eta (omegaLift ρ) D.A) (bot_isBottom D.A) = s by
    simpa only [Category.id_comp] using h (𝟙 _)
  intro s
  apply Ideal.algebra_separated (dcpo D)
  · refine (extArrow_le (E := dcpo D) _ _ s s).mpr fun T e v hv => ?_
    exact ext_elim_relates _ _ hv v (e ≫ s)
      (fun S e' he' => (dcpo D).A.trans he' (bot_isBottom D.A _)) (fun S e' y hy he' => by
        rw [hy]
        exact he')
  · refine (relates_iff (L := omegaLift ρ) (P := D.A) _ _).mpr fun T e x hx => ⟨x, ?_, D.A.refl x⟩
    rw [← Category.assoc, hx, eta_extArrow, eta_arrow]

/-- A strict Scott-continuous map out of `D⊥` is determined by its restriction along `η`. -/
theorem extArrow_unique {f : D.A ⟶ E.A} {b : 𝟙_ C ⟶ E.A.carrier} (hb : IsBottom E.A b)
    (g : dcpo D ⟶ E) (hbot : bot ρ D.A.carrier ≫ g.f.arrow = b)
    (hη : (omegaLift ρ D.A.carrier).defined ≫ g.f.arrow = f.arrow) :
    g.f.arrow = extArrow f hb := by
  suffices h : ∀ s : (omegaLift ρ D.A.carrier).obj ⟶ (omegaLift ρ D.A.carrier).obj,
      s ≫ g.f.arrow = s ≫ extArrow f hb by
    simpa only [Category.id_comp] using h (𝟙 _)
  intro s
  apply Ideal.algebra_separated E
  · have key := sup_comp_of_preservesSup g.h (s ≫ Ideal.encode _ _
      (ext_isIdeal (E := (dcpo D).A) (eta (omegaLift ρ) D.A) (bot_isBottom D.A)))
    have happ : (s ≫ Ideal.encode _ _ (ext_isIdeal (E := (dcpo D).A) (eta (omegaLift ρ) D.A)
        (bot_isBottom D.A))) ≫ (dcpo D).a.arrow = s := by
      rw [Category.assoc]
      exact (congrArg (s ≫ ·) (approx_eq_id D)).trans (Category.comp_id s)
    rw [happ] at key
    rw [key, Ideal.algebra_sup_le]
    intro T e u hu
    rw [← Category.assoc, Ideal.mem_lowerImage] at hu
    obtain ⟨V, d, hd, t, ht, hut⟩ := hu
    have := hd
    apply E.A.reflect d
    simp only [← Category.assoc] at ht
    rw [Ideal.mem_encode] at ht
    have k : E.A.relates (t ≫ g.f.arrow) (((d ≫ e) ≫ s) ≫ extArrow f hb) :=
      ext_elim_relates _ _ ht (t ≫ g.f.arrow) (((d ≫ e) ≫ s) ≫ extArrow f hb)
        (fun S e' he' => by
          have k := g.f.map_rel he'
          simp only [Category.assoc] at k
          rw [hbot] at k
          simpa only [Category.assoc] using E.A.trans k (hb _))
        (fun S e' y hy he' => by
          have k := g.f.map_rel he'
          simp only [eta_arrow, Category.assoc] at k
          rw [hη, ← eta_extArrow f hb y, ← hy] at k
          simpa only [Category.assoc] using k)
    simpa only [Category.assoc] using E.A.trans hut k
  · refine (extArrow_le f hb s _).mpr fun T e v hv => ?_
    refine ext_elim_relates f b hv v (e ≫ s ≫ g.f.arrow) (fun S e' he' => ?_)
      (fun S e' y hy he' => ?_)
    · refine E.A.trans he' ?_
      have k := g.f.map_rel (bot_relates D.A (e' ≫ e ≫ s))
      simp only [Category.assoc] at k
      rw [hbot] at k
      simpa only [Category.assoc] using k
    · refine E.A.trans he' ?_
      have hy' : y ≫ f.arrow = e' ≫ e ≫ s ≫ g.f.arrow := by
        rw [← hη, ← Category.assoc y, ← hy]
        simp only [Category.assoc]
      rw [hy']
      exact E.A.refl _

end Continuity

end Partial

/-! ## Pointed dcpos and strict maps -/

/-- A dcpo with a least element. -/
structure PointedDcpo (ρ : SubobjectRepresentableBy Ω) where
  dcpo : Ideal.Algebra ρ
  bot : 𝟙_ C ⟶ dcpo.A.carrier
  isBottom : IsBottom dcpo.A bot

namespace PointedDcpo

/-- Strict Scott-continuous maps. -/
@[ext] structure Hom (X Y : PointedDcpo ρ) where
  map : X.dcpo ⟶ Y.dcpo
  strict : X.bot ≫ map.f.arrow = Y.bot

instance : Category (PointedDcpo ρ) where
  Hom := Hom
  id X := ⟨𝟙 X.dcpo, Category.comp_id X.bot⟩
  comp f g := ⟨f.map ≫ g.map, by
    change _ ≫ f.map.f.arrow ≫ g.map.f.arrow = _
    rw [← Category.assoc, f.strict, g.strict]⟩
  id_comp f := Hom.ext (Category.id_comp f.map)
  comp_id f := Hom.ext (Category.comp_id f.map)
  assoc f g h := Hom.ext (Category.assoc f.map g.map h.map)

@[simp] theorem id_map (X : PointedDcpo ρ) : (𝟙 X : X ⟶ X).map = 𝟙 X.dcpo := rfl

@[simp] theorem comp_map {X Y Z : PointedDcpo ρ} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).map = f.map ≫ g.map := rfl

@[ext] theorem hom_ext {X Y : PointedDcpo ρ} {f g : X ⟶ Y} (h : f.map = g.map) : f = g :=
  Hom.ext h

theorem map_strict {X Y : PointedDcpo ρ} (f : X ⟶ Y) : X.bot ≫ f.map.f.arrow = Y.bot :=
  Hom.strict f

variable (ρ) in
/-- The forgetful functor to dcpos and Scott-continuous maps. -/
def forget : PointedDcpo ρ ⥤ Ideal.Algebra ρ where
  obj X := X.dcpo
  map f := f.map

end PointedDcpo

namespace Partial

variable (ρ) in
/-- `D⊥`, pointed by the partial element with false extent. -/
def freePointedObj (D : Ideal.Algebra ρ) : PointedDcpo ρ :=
  ⟨dcpo D, bot ρ D.A.carrier, bot_isBottom D.A⟩

/-- Lemma 22.1: strict Scott-continuous maps `D⊥ → X` are Scott-continuous maps `D → X`, by
restriction along `η` and strict extension `f ↦ f⊥`. -/
def freePointedEquiv (D : Ideal.Algebra ρ) (X : PointedDcpo ρ) :
    (freePointedObj ρ D ⟶ X) ≃ (D ⟶ (PointedDcpo.forget ρ).obj X) where
  toFun g := etaHom D ≫ g.map
  invFun f := ⟨extAlgHom f X.isBottom, bot_extArrow f.f X.isBottom⟩
  left_inv g := by
    apply PointedDcpo.hom_ext
    apply Monad.Algebra.Hom.ext
    apply OmegaFunctor.ext
    exact (extArrow_unique X.isBottom g.map (PointedDcpo.map_strict g) rfl).symm
  right_inv f := by
    apply Monad.Algebra.Hom.ext
    apply OmegaFunctor.ext
    change (omegaLift ρ D.A.carrier).defined ≫ extArrow f.f X.isBottom = f.f.arrow
    simpa only [Category.id_comp] using eta_extArrow f.f X.isBottom (𝟙 _)

@[simp] theorem freePointedEquiv_apply_f_arrow (D : Ideal.Algebra ρ) (X : PointedDcpo ρ)
    (g : freePointedObj ρ D ⟶ X) :
    (freePointedEquiv D X g).f.arrow = (omegaLift ρ D.A.carrier).defined ≫ g.map.f.arrow :=
  rfl

@[simp] theorem freePointedEquiv_symm_apply_map_f_arrow (D : Ideal.Algebra ρ)
    (X : PointedDcpo ρ) (f : D ⟶ X.dcpo) :
    ((freePointedEquiv D X).symm f).map.f.arrow = extArrow f.f X.isBottom :=
  rfl

variable (ρ) in
/-- Domain lifting, as a functor into pointed dcpos and strict maps. -/
def freePointed : Ideal.Algebra ρ ⥤ PointedDcpo ρ :=
  Adjunction.leftAdjointOfEquiv freePointedEquiv
    fun X _ _ g h => (Category.assoc (etaHom X) h.map g.map).symm

variable (ρ) in
/-- Lemma 22.1: `D⊥` is the free pointed dcpo on `D` for strict Scott-continuous maps out of
it. -/
def freePointedAdjunction : freePointed ρ ⊣ PointedDcpo.forget ρ :=
  Adjunction.adjunctionOfEquivLeft _ _

@[simp] theorem freePointed_obj (D : Ideal.Algebra ρ) :
    (freePointed ρ).obj D = freePointedObj ρ D := rfl

theorem freePointedAdjunction_homEquiv (D : Ideal.Algebra ρ) (X : PointedDcpo ρ) :
    (freePointedAdjunction ρ).homEquiv D X = freePointedEquiv D X := by
  rw [freePointedAdjunction, Adjunction.adjunctionOfEquivLeft, Adjunction.mkOfHomEquiv_homEquiv]

end Partial

end EffectiveDomainTheory
