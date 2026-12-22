import EffectiveDomainTheory.ContinuousRetracts
import EffectiveDomainTheory.Interpolation
import EffectiveDomainTheory.KleisliCompletion
import EffectiveDomainTheory.IdealDoctrine
import EffectiveDomainTheory.CompactAlgebras
import EffectiveDomainTheory.Overtness
import EffectiveDomainTheory.UpperPredicates

/-!
# Approximation presentations and the rounded completion (§19: Definition 19.1, Theorem 19.2)

A Kleisli arrow `m : B → Idl(C)` is a monotone family of ideals, and its extension and
Kleisli composite are (8.2)

  `m♯(I)(c) ⇔ ∃b [I(b) ∧ m(b, c)]`,     `(n ⋆ m)(b, d) ⇔ ∃c [m(b, c) ∧ n(c, d)]`.

These are `Ideal.extend` and `Ideal.kleisliMatrix_comp` of §§7–9, and every Scott-continuous map
`Idl B → Idl C` is the extension of its restriction to principal ideals
(`Ideal.kleisliToFree_fullyFaithful`).

*Definition 19.1.* An approximation presentation is an internal preorder `B` with a Kleisli
endomorphism `r : B → Idl(B)` such that `r ≤ y_B` and `r ⋆ r = r`. Write `ρ(a, b) ⇔ a ∈ r(b)`.
The defining equations are refinement and interpolation (19.1):

  `ρ(a, b) ⇒ a ≤ b`,     `ρ(a, b) ⇔ ∃c [ρ(a, c) ∧ ρ(c, b)]`.

The presentation is searchable when `B` is `Σ`-overt and `ρ` factors through `Σ`. Neither the
order of `B` nor inclusion of completed ideals is required to be `Σ`-classified.

*Theorem 19.2.* The fixed object `D_r = {I ∈ Idl B | r♯ I = I}` is a continuous dcpo whose
directed suprema are unions. It is the splitting `j_r q_r = r♯`, `q_r j_r = id` of the Scott
idempotent `r♯`. The basic family `κ(b) = r(b)` reconstructs every rounded ideal (19.2),

  `I = ⋁_{b ∈ I} r(b)`,     `I(b) ⇒ r(b) ≪ I`,

and every continuous dcpo has such a presentation, with `B = D` and `r(x) = ⇓x`.

Here `D_r` is constructed directly as the equalizer of `r♯` and the identity, with the inherited
inclusion order, and its supremum is the union of `Idl B`, corestricted. Everything is stated
for generalized elements, so it holds uniformly in a parameter context.

Finally the upward rounding operator `(ρ↑ S)(b) ⇔ ∃a [S(a) ∧ ρ(a, b)]` acts on predicates in
context. A fixed point is automatically upper, and when the presentation is searchable the
operator preserves `Σ`-valued predicates by overtness.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality IndexedLogic InternalLogic

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω Γ Δ : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}

/-- **Definition 19.1.** An approximation presentation: an internal preorder `B` and a Kleisli
endomorphism `r : B → Idl(B)` with `r ≤ y_B` and `r ⋆ r = r`. -/
structure ApproximationPresentation (ρ : SubobjectRepresentableBy Ω) where
  /-- The basis preorder. -/
  B : OmegaCat ρ
  /-- The approximation idempotent `r`. -/
  r : B ⟶ Ideal.obj B
  /-- `r ≤ y_B`. -/
  le_yoneda : r ≤ Ideal.yoneda B
  /-- `r ⋆ r = r`, the Kleisli composite being `r♯ ∘ r`. -/
  idempotent : r ≫ Ideal.extend r = r

namespace ApproximationPresentation

variable (R : ApproximationPresentation ρ)

/-! ## The approximation relation and (19.1) -/

/-- `ρ(a, b) ⇔ a ∈ r(b)`. -/
abbrev Approx (a b : Γ ⟶ R.B.carrier) : Prop := Ideal.Mem R.B a (b ≫ R.r.arrow)

/-- The approximation relation `ρ` as a subobject of `B × B`, the approximant first. -/
abbrev relation : Subobject (R.B.carrier ⊗ R.B.carrier) := (Ideal.kleisliMatrix R.r).relation

theorem relation_holds (a b : Γ ⟶ R.B.carrier) :
    R.relation.Factors (lift a b) ↔ R.Approx a b :=
  Ideal.kleisliMatrix_holds R.r a b

variable {R}

theorem Approx.reindex {a b : Γ ⟶ R.B.carrier} (h : R.Approx a b) (e : Δ ⟶ Γ) :
    R.Approx (e ≫ a) (e ≫ b) := by
  simpa only [Approx, Category.assoc] using Ideal.mem_reindex R.B h e

theorem Approx.reflect {a b : Γ ⟶ R.B.carrier} (e : Δ ⟶ Γ) [IsRegularEpi e]
    (h : R.Approx (e ≫ a) (e ≫ b)) : R.Approx a b :=
  Ideal.mem_reflect R.B e (by simpa only [Approx, Category.assoc] using h)

/-- (19.1), refinement: `ρ(a, b) ⇒ a ≤ b`. -/
theorem Approx.le {a b : Γ ⟶ R.B.carrier} (h : R.Approx a b) : R.B.relates a b :=
  (Ideal.mem_yoneda R.B a b).mp (Ideal.mem_mono (R.le_yoneda b) h)

/-- Rows are lower sets: `a' ≤ a`, `ρ(a, b)` give `ρ(a', b)`. -/
theorem Approx.lower {a' a b : Γ ⟶ R.B.carrier} (h : R.B.relates a' a) (h' : R.Approx a b) :
    R.Approx a' b :=
  Ideal.lower R.B h h'

/-- `r` is monotone: `ρ(a, b)`, `b ≤ b'` give `ρ(a, b')`. -/
theorem Approx.upper {a b b' : Γ ⟶ R.B.carrier} (h : R.Approx a b) (h' : R.B.relates b b') :
    R.Approx a b' :=
  Ideal.mem_mono (R.r.map_rel h') h

theorem mem_extend_iff (I : Γ ⟶ (Ideal.obj R.B).carrier) (a : Γ ⟶ R.B.carrier) :
    Ideal.Mem R.B a (I ≫ (Ideal.extend R.r).arrow) ↔ Locally Γ (fun T e =>
      ∃ b : T ⟶ R.B.carrier, Ideal.Mem R.B b (e ≫ I) ∧ R.Approx (e ≫ a) b) :=
  Ideal.mem_extend R.r I a

theorem idempotent_arrow : R.r.arrow ≫ (Ideal.extend R.r).arrow = R.r.arrow :=
  congrArg OmegaFunctor.arrow R.idempotent

/-- (19.1), interpolation, the composite direction: `ρ(a, c) ∧ ρ(c, b) ⇒ ρ(a, b)`. -/
theorem Approx.trans {a b c : Γ ⟶ R.B.carrier} (h : R.Approx a c) (h' : R.Approx c b) :
    R.Approx a b := by
  have hm : Ideal.Mem R.B a ((b ≫ R.r.arrow) ≫ (Ideal.extend R.r).arrow) :=
    Ideal.extend_intro h' h
  rwa [Category.assoc, idempotent_arrow] at hm

/-- (19.1), interpolation: `ρ(a, b) ⇒ ∃c [ρ(a, c) ∧ ρ(c, b)]`, with a local witness. -/
theorem Approx.interpolate {a b : Γ ⟶ R.B.carrier} (h : R.Approx a b) :
    Locally Γ (fun T e => ∃ c : T ⟶ R.B.carrier, R.Approx (e ≫ a) c ∧ R.Approx c (e ≫ b)) := by
  have hm : Ideal.Mem R.B a ((b ≫ R.r.arrow) ≫ (Ideal.extend R.r).arrow) := by
    rwa [Category.assoc, idempotent_arrow]
  refine ((mem_extend_iff _ a).mp hm).map fun T e ⟨c, hc, hac⟩ => ⟨c, hac, ?_⟩
  simpa only [Approx, Category.assoc] using hc

/-- Both directions of the interpolation clause of (19.1). -/
theorem approx_iff_interpolate (a b : Γ ⟶ R.B.carrier) :
    R.Approx a b ↔ Locally Γ (fun T e =>
      ∃ c : T ⟶ R.B.carrier, R.Approx (e ≫ a) c ∧ R.Approx c (e ≫ b)) :=
  ⟨Approx.interpolate, fun ⟨_, e, _, _c, hac, hcb⟩ =>
    Approx.reflect e (Approx.trans hac hcb)⟩

/-- Every row `r(b)` is inhabited. -/
theorem row_inhabited (b : Γ ⟶ R.B.carrier) :
    Locally Γ (fun T e => ∃ a : T ⟶ R.B.carrier, R.Approx a (e ≫ b)) := by
  simpa only [Approx, Category.assoc] using Ideal.inhabited R.B (b ≫ R.r.arrow)

/-- Every row `r(b)` is directed. -/
theorem row_directed {a a' b : Γ ⟶ R.B.carrier} (h : R.Approx a b) (h' : R.Approx a' b) :
    Locally Γ (fun T e => ∃ c : T ⟶ R.B.carrier, R.Approx c (e ≫ b) ∧
      R.B.relates (e ≫ a) c ∧ R.B.relates (e ≫ a') c) := by
  simpa only [Approx, Category.assoc] using Ideal.directed R.B h h'

variable (R)

/-- Definition 19.1: the presentation is searchable when `B` is `Σ`-overt and `ρ` factors
through `Σ`. -/
structure IsSearchable (σ : Subobject Ω) : Prop where
  overt : Overt ρ σ R.B.carrier
  classified : Admissible ρ σ R.relation

variable {R}

/-- In a searchable presentation `ρ(a, b)` is a `Σ`-valued truth value in every context. -/
theorem IsSearchable.admissible (h : R.IsSearchable σ) (a b : Γ ⟶ R.B.carrier) :
    Admissible ρ σ (pull (lift a b) R.relation) :=
  admissible_pullback ρ σ _ h.classified

variable (R)

/-! ## The rounded completion (Theorem 19.2) -/

/-- The Kleisli extension `r♯ : Idl B → Idl B`. -/
abbrev ext : Ideal.obj R.B ⟶ Ideal.obj R.B := Ideal.extend R.r

theorem ext_idempotent : R.ext ≫ R.ext = R.ext := by
  rw [Ideal.extend_assoc, R.idempotent]

/-- `r♯` lies below the identity, because `r ≤ y_B` and `y_B♯ = id`. -/
theorem ext_le_id : R.ext ≤ 𝟙 (Ideal.obj R.B) := by
  have h := Ideal.extend_mono R.le_yoneda
  rwa [Ideal.extend_yoneda] at h

/-- `r♯` is Scott continuous: it commutes with unions. -/
theorem flatten_ext :
    Ideal.flatten R.B ≫ R.ext = Ideal.completionFunctor.map R.ext ≫ Ideal.flatten R.B := by
  have h := (Ideal.extendScott R.r).h
  rw [Ideal.extendScott_f] at h
  exact h.symm

/-- The rounded ideals `D_r = {I ∈ Idl B | r♯ I = I}`, the equalizer of `r♯` and the
identity. -/
def locus : Subobject (Ideal.obj R.B).carrier := equalizerSubobject R.ext.arrow (𝟙 _)

theorem factors_locus (I : Γ ⟶ (Ideal.obj R.B).carrier) :
    R.locus.Factors I ↔ I ≫ R.ext.arrow = I := by
  rw [locus, equalizerSubobject_factors_iff, Category.comp_id]

/-- The rounded ideals with the inclusion order inherited from `Idl B`. -/
abbrev rounded : OmegaCat ρ := (Ideal.obj R.B).induced R.locus.arrow

/-- The inclusion `j_r : D_r ↪ Idl B` as a map of Ω-categories. -/
abbrev incl : R.rounded ⟶ Ideal.obj R.B := (Ideal.obj R.B).inductionMap R.locus.arrow

/-- Membership in a rounded ideal. -/
abbrev Mem (b : Γ ⟶ R.B.carrier) (I : Γ ⟶ R.rounded.carrier) : Prop :=
  Ideal.Mem R.B b (I ≫ R.locus.arrow)

theorem rounded_relates (I J : Γ ⟶ R.rounded.carrier) :
    R.rounded.relates I J ↔ ∀ ⦃T : C⦄ (e : T ⟶ Γ) (b : T ⟶ R.B.carrier),
      R.Mem b (e ≫ I) → R.Mem b (e ≫ J) := by
  rw [OmegaCat.induced_relates, Ideal.relates_iff]
  simp only [Mem, Category.assoc]

theorem rounded_separated : R.rounded.IsSeparated :=
  OmegaCat.induced_separated (Ideal.separated R.B) R.locus.arrow

variable {R}

theorem Mem.reindex {b : Γ ⟶ R.B.carrier} {I : Γ ⟶ R.rounded.carrier} (h : R.Mem b I)
    (e : Δ ⟶ Γ) : R.Mem (e ≫ b) (e ≫ I) := by
  simpa only [Mem, Category.assoc] using Ideal.mem_reindex R.B h e

theorem Mem.reflect {b : Γ ⟶ R.B.carrier} {I : Γ ⟶ R.rounded.carrier} (e : Δ ⟶ Γ)
    [IsRegularEpi e] (h : R.Mem (e ≫ b) (e ≫ I)) : R.Mem b I :=
  Ideal.mem_reflect R.B e (by simpa only [Mem, Category.assoc] using h)

theorem rounded_ext {I J : Γ ⟶ R.rounded.carrier}
    (h : ∀ ⦃T : C⦄ (e : T ⟶ Γ) (b : T ⟶ R.B.carrier), R.Mem b (e ≫ I) ↔ R.Mem b (e ≫ J)) :
    I = J :=
  R.rounded_separated ((R.rounded_relates I J).mpr fun _ e b => (h e b).mp)
    ((R.rounded_relates J I).mpr fun _ e b => (h e b).mpr)

/-- A rounded ideal is rounded in the sense of (19.2): `I(b) ⇔ ∃a [I(a) ∧ ρ(b, a)]`. -/
theorem mem_iff_rounded (I : Γ ⟶ R.rounded.carrier) (b : Γ ⟶ R.B.carrier) :
    R.Mem b I ↔ Locally Γ (fun T e => ∃ a : T ⟶ R.B.carrier, R.Mem a (e ≫ I) ∧
      R.Approx (e ≫ b) a) := by
  have hI : (I ≫ R.locus.arrow) ≫ R.ext.arrow = I ≫ R.locus.arrow :=
    (R.factors_locus _).mp (Subobject.factors_comp_arrow I)
  change Ideal.Mem R.B b (I ≫ R.locus.arrow) ↔ _
  rw [← hI, mem_extend_iff]
  simp only [Mem, Category.assoc]

theorem factors_locus_iff_rounded (I : Γ ⟶ (Ideal.obj R.B).carrier) :
    R.locus.Factors I ↔ ∀ ⦃T : C⦄ (e : T ⟶ Γ) (b : T ⟶ R.B.carrier),
      Ideal.Mem R.B b (e ≫ I) → Locally T (fun V d =>
        ∃ a : V ⟶ R.B.carrier, Ideal.Mem R.B a (d ≫ e ≫ I) ∧ R.Approx (d ≫ b) a) := by
  rw [factors_locus]
  constructor
  · intro hI T e b hb
    rw [← hI, ← Category.assoc, mem_extend_iff] at hb
    exact hb
  · intro h
    apply Ideal.ext R.B
    intro T e b
    rw [← Category.assoc, mem_extend_iff]
    constructor
    · rintro ⟨V, d, hd, a, ha, hba⟩
      apply Ideal.mem_reflect R.B d
      exact Ideal.lower R.B hba.le (by simpa only [Category.assoc] using ha)
    · intro hb
      exact h e b hb

variable (R)

theorem incl_ext : R.incl ≫ R.ext = R.incl :=
  OmegaFunctor.ext ((R.factors_locus _).mp (Subobject.factors_self R.locus))

/-- The union of a directed family of rounded ideals, computed in `Idl B`. -/
abbrev unionArrow : Ideal.obj R.rounded ⟶ Ideal.obj R.B :=
  Ideal.completionFunctor.map R.incl ≫ Ideal.flatten R.B

theorem unionArrow_ext : R.unionArrow ≫ R.ext = R.unionArrow := by
  rw [Category.assoc, flatten_ext, ← Category.assoc, ← Functor.map_comp, incl_ext]

/-- The supremum of `D_r`: the union, which is again rounded. -/
def sup : Ideal.obj R.rounded ⟶ R.rounded :=
  OmegaCat.inducedLift _ R.locus R.unionArrow
    ((R.factors_locus _).mpr (congrArg OmegaFunctor.arrow R.unionArrow_ext))

@[reassoc (attr := simp)] theorem sup_incl : R.sup ≫ R.incl = R.unionArrow :=
  OmegaCat.inducedLift_inductionMap ..

theorem yoneda_sup : Ideal.yoneda R.rounded ≫ R.sup = 𝟙 R.rounded := by
  apply OmegaCat.inductionMap_cancel
  rw [Category.assoc, sup_incl, ← Category.assoc, ← Ideal.yoneda_naturality, Category.assoc,
    Ideal.yoneda_flatten, Category.comp_id, Category.id_comp]

/-- The algebra laws for the union supremum. -/
def completionLaws : Ideal.Algebra ρ :=
  Ideal.algebraOfSup R.sup (Ideal.retract_yoneda_recognition R.sup R.yoneda_sup).1
    (Ideal.retract_yoneda_recognition R.sup R.yoneda_sup).2

/-- **Theorem 19.2.** The rounded completion `D_r` as an internal dcpo. Its carrier and
supremum are definitionally `rounded` and `sup`. -/
abbrev completion : Ideal.Algebra ρ where
  A := R.rounded
  a := R.sup
  unit := R.completionLaws.unit
  assoc := R.completionLaws.assoc

@[simp] theorem completion_A : R.completion.A = R.rounded := rfl

@[simp] theorem completion_a : R.completion.a = R.sup := rfl

/-- Theorem 19.2: directed suprema in `D_r` are unions. -/
theorem mem_sup (K : Γ ⟶ (Ideal.obj R.rounded).carrier) (b : Γ ⟶ R.B.carrier) :
    R.Mem b (K ≫ R.sup.arrow) ↔ Locally Γ (fun T e => ∃ I : T ⟶ R.rounded.carrier,
      Ideal.Mem R.rounded I (e ≫ K) ∧ R.Mem (e ≫ b) I) := by
  have h : K ≫ R.sup.arrow ≫ R.locus.arrow =
      K ≫ (Ideal.completionFunctor.map R.incl).arrow ≫ (Ideal.flatten R.B).arrow :=
    congrArg (K ≫ ·) (congrArg OmegaFunctor.arrow R.sup_incl)
  change Ideal.Mem R.B b ((K ≫ R.sup.arrow) ≫ R.locus.arrow) ↔ _
  rw [Category.assoc, h, Ideal.mem_flatten_induced]

/-- The inclusion `j_r : D_r → Idl B` is Scott continuous. -/
def inclScott : R.completion ⟶ Ideal.completionMonad.free.obj R.B where
  f := R.incl
  h := R.sup_incl.symm

/-- The corestriction of `r♯` to the rounded ideals. -/
def proj : Ideal.obj R.B ⟶ R.rounded :=
  OmegaCat.inducedLift _ R.locus R.ext
    ((R.factors_locus _).mpr (congrArg OmegaFunctor.arrow R.ext_idempotent))

@[reassoc (attr := simp)] theorem proj_incl : R.proj ≫ R.incl = R.ext :=
  OmegaCat.inducedLift_inductionMap ..

/-- The projection `q_r : Idl B → D_r` is Scott continuous. -/
def projScott : Ideal.completionMonad.free.obj R.B ⟶ R.completion where
  f := R.proj
  h := by
    apply OmegaCat.inductionMap_cancel
    change (Ideal.completionFunctor.map R.proj ≫ R.sup) ≫ R.incl =
      (Ideal.flatten R.B ≫ R.proj) ≫ R.incl
    rw [Category.assoc, sup_incl, ← Category.assoc, ← Functor.map_comp, proj_incl,
      Category.assoc, proj_incl, flatten_ext]

/-- Theorem 19.2: `q_r j_r = id`. -/
theorem inclScott_projScott : R.inclScott ≫ R.projScott = 𝟙 R.completion := by
  apply Monad.Algebra.Hom.ext
  apply OmegaCat.inductionMap_cancel
  change (R.incl ≫ R.proj) ≫ R.incl = 𝟙 R.rounded ≫ R.incl
  rw [Category.assoc, proj_incl, incl_ext, Category.id_comp]

/-- Theorem 19.2: `j_r q_r = r♯`. -/
theorem projScott_inclScott : R.projScott ≫ R.inclScott = Ideal.extendScott R.r := by
  apply Monad.Algebra.Hom.ext
  rw [Ideal.extendScott_f]
  exact R.proj_incl

/-- Theorem 19.2: `D_r` is a continuous dcpo. -/
theorem continuous : Ideal.IsContinuous R.completion :=
  Ideal.continuous_of_free_retract R.inclScott_projScott

/-! ## The basic family and (19.2) -/

/-- The basic family `κ(b) = r(b)`: each row is rounded because `r ⋆ r = r`. -/
def basic : R.B ⟶ R.rounded :=
  OmegaCat.inducedLift _ R.locus R.r ((R.factors_locus _).mpr R.idempotent_arrow)

@[reassoc (attr := simp)] theorem basic_incl : R.basic ≫ R.incl = R.r :=
  OmegaCat.inducedLift_inductionMap ..

@[simp] theorem mem_basic (a b : Γ ⟶ R.B.carrier) :
    R.Mem a (b ≫ R.basic.arrow) ↔ R.Approx a b := by
  have h : R.basic.arrow ≫ R.locus.arrow = R.r.arrow := congrArg OmegaFunctor.arrow R.basic_incl
  change Ideal.Mem R.B a ((b ≫ R.basic.arrow) ≫ R.locus.arrow) ↔ _
  rw [Category.assoc, h]

theorem yoneda_proj : Ideal.yoneda R.B ≫ R.proj = R.basic := by
  apply OmegaCat.inductionMap_cancel
  rw [Category.assoc, proj_incl, basic_incl, Ideal.yoneda_extend]

/-- (19.2): `I = ⋁_{b ∈ I} r(b)`, the supremum of the lower image of `I` under `κ`. -/
theorem reconstruct : R.incl ≫ Ideal.completionFunctor.map R.basic ≫ R.sup = 𝟙 R.rounded := by
  apply OmegaCat.inductionMap_cancel
  rw [Category.assoc, Category.assoc, sup_incl, ← Category.assoc
    (Ideal.completionFunctor.map R.basic), ← Functor.map_comp, basic_incl, Category.id_comp]
  change R.incl ≫ (Ideal.completionMonad (ρ := ρ)).map R.r ≫
    (Ideal.completionMonad (ρ := ρ)).μ.app R.B = R.incl
  rw [Ideal.map_mul_eq_extend, incl_ext]

/-- (19.2) at a generalized element. -/
theorem reconstruct_apply (I : Γ ⟶ R.rounded.carrier) :
    I ≫ (R.incl ≫ Ideal.completionFunctor.map R.basic ≫ R.sup).arrow = I := by
  rw [reconstruct, OmegaFunctor.arrow_id, Category.comp_id]

/-- (19.2): `I(b) ⇒ r(b) ≪ I` in `D_r`. -/
theorem basic_wayBelow {b : Γ ⟶ R.B.carrier} {I : Γ ⟶ R.rounded.carrier} (h : R.Mem b I) :
    (Ideal.wayBelow R.completion).Holds (b ≫ R.basic.arrow) I := by
  have hw := Ideal.retract_basic_wayBelow R.inclScott_projScott (x := I) (p := b) h
  have he : (b ≫ (Ideal.yoneda R.B).arrow) ≫ R.proj.arrow = b ≫ R.basic.arrow := by
    rw [Category.assoc, ← OmegaFunctor.arrow_comp, yoneda_proj]
  exact he ▸ hw

/-- Each rounded ideal is the union of the basic points of its members. -/
theorem mem_iff_basic (I : Γ ⟶ R.rounded.carrier) (a : Γ ⟶ R.B.carrier) :
    R.Mem a I ↔ Locally Γ (fun T e => ∃ b : T ⟶ R.B.carrier, R.Mem b (e ≫ I) ∧
      R.Mem (e ≫ a) (b ≫ R.basic.arrow)) := by
  simp only [mem_basic]
  exact mem_iff_rounded I a

/-! ## Every continuous dcpo is a rounded completion (Theorem 19.2, last clause) -/

section Continuous

variable (D : Ideal.Algebra ρ) (h : Ideal.IsContinuous D)

theorem approximation_le_yoneda : Ideal.approximation D h.ideal ≤ Ideal.yoneda D.A := by
  intro T x
  apply (Ideal.relates_iff ..).mpr
  intro V e a ha
  rw [← Category.assoc, Ideal.mem_approximation] at ha
  rw [← Category.assoc, Ideal.mem_yoneda]
  exact Ideal.wayBelow_le D ha

theorem approximation_idempotent :
    Ideal.approximation D h.ideal ≫ Ideal.extend (Ideal.approximation D h.ideal) =
      Ideal.approximation D h.ideal := by
  apply OmegaFunctor.ext
  apply Ideal.ext D.A
  intro T e a
  change Ideal.Mem D.A a (e ≫ (Ideal.approximation D h.ideal).arrow ≫
      (Ideal.extend (Ideal.approximation D h.ideal)).arrow) ↔ _
  rw [← Category.assoc, Ideal.mem_extend, Ideal.mem_approximation]
  constructor
  · rintro ⟨V, d, hd, p, hp, hap⟩
    rw [← Category.assoc, Ideal.mem_approximation] at hp
    rw [Ideal.mem_approximation] at hap
    exact (Ideal.wayBelow D).reflect d
      (by simpa only [Category.comp_id] using
        (Ideal.wayBelow D).lower (Ideal.wayBelow_le D hap) hp)
  · intro hae
    refine (Ideal.interpolate D h hae).map fun V d ⟨p, hap, hpe⟩ => ⟨p, ?_, ?_⟩
    · rw [← Category.assoc, Ideal.mem_approximation]
      simpa only [Category.comp_id] using hpe
    · rw [Ideal.mem_approximation]
      exact hap

/-- Theorem 19.2: every continuous dcpo has an approximation presentation, with `B = D` and
`r(x) = ⇓x`. -/
def ofContinuous : ApproximationPresentation ρ where
  B := D.A
  r := Ideal.approximation D h.ideal
  le_yoneda := approximation_le_yoneda D h
  idempotent := approximation_idempotent D h

theorem ofContinuous_approx (a x : Γ ⟶ D.A.carrier) :
    (ofContinuous D h).Approx a x ↔ (Ideal.wayBelow D).Holds a x :=
  Ideal.mem_approximation D h.ideal a x

/-- `x ↦ ⇓x`, corestricted to the rounded ideals. -/
def toRounded : D.A ⟶ (ofContinuous D h).rounded :=
  (ofContinuous D h).basic

/-- The supremum of a rounded ideal. -/
def ofRounded : (ofContinuous D h).rounded ⟶ D.A := (ofContinuous D h).incl ≫ D.a

theorem toRounded_ofRounded : toRounded D h ≫ ofRounded D h = 𝟙 D.A := by
  rw [toRounded, ofRounded, ← Category.assoc, basic_incl]
  exact h.reconstruct

theorem ofRounded_toRounded : ofRounded D h ≫ toRounded D h = 𝟙 _ := by
  apply OmegaCat.inductionMap_cancel
  rw [ofRounded, toRounded, Category.assoc, Category.assoc, basic_incl, Category.id_comp]
  calc (ofContinuous D h).incl ≫ D.a ≫ (ofContinuous D h).r
      = (ofContinuous D h).incl ≫ ((Ideal.completionMonad (ρ := ρ)).map (ofContinuous D h).r ≫
          (Ideal.completionMonad (ρ := ρ)).μ.app D.A) :=
        congrArg ((ofContinuous D h).incl ≫ ·) (Ideal.approximationScott D h).h.symm
    _ = (ofContinuous D h).incl ≫ (ofContinuous D h).ext :=
        congrArg ((ofContinuous D h).incl ≫ ·) (Ideal.map_mul_eq_extend _)
    _ = _ := (ofContinuous D h).incl_ext

/-- Theorem 19.2: a continuous dcpo is isomorphic to the rounded completion of its
presentation `r(x) = ⇓x`. Supremum and `x ↦ ⇓x` are the two Scott-continuous inverses. -/
def continuousIso : D ≅ (ofContinuous D h).completion where
  hom :=
    { f := toRounded D h
      h := by
        apply OmegaCat.inductionMap_cancel
        change (Ideal.completionFunctor.map (toRounded D h) ≫ (ofContinuous D h).sup) ≫
          (ofContinuous D h).incl = (D.a ≫ toRounded D h) ≫ (ofContinuous D h).incl
        rw [Category.assoc, sup_incl, ← Category.assoc, ← Functor.map_comp, toRounded,
          basic_incl, Category.assoc, basic_incl]
        exact (Ideal.approximationScott D h).h }
  inv :=
    { f := ofRounded D h
      h := by
        have hD : Ideal.completionFunctor.map D.a ≫ D.a = Ideal.flatten D.A ≫ D.a :=
          D.assoc.symm
        calc Ideal.completionFunctor.map ((ofContinuous D h).incl ≫ D.a) ≫ D.a
            = Ideal.completionFunctor.map (ofContinuous D h).incl ≫
                (Ideal.completionFunctor.map D.a ≫ D.a) := by
              rw [Functor.map_comp, Category.assoc]
          _ = Ideal.completionFunctor.map (ofContinuous D h).incl ≫ (Ideal.flatten D.A ≫ D.a) :=
              congrArg (Ideal.completionFunctor.map (ofContinuous D h).incl ≫ ·) hD
          _ = ((ofContinuous D h).sup ≫ (ofContinuous D h).incl) ≫ D.a := by
              rw [sup_incl, Category.assoc]
              rfl
          _ = (ofContinuous D h).sup ≫ (ofContinuous D h).incl ≫ D.a := Category.assoc _ _ _ }
  hom_inv_id := Monad.Algebra.Hom.ext (toRounded_ofRounded D h)
  inv_hom_id := Monad.Algebra.Hom.ext (ofRounded_toRounded D h)

end Continuous

/-! ## The upward rounding operator -/

/-- `ρ` with its arguments exchanged: `(b, a) ↦ ρ(a, b)`. -/
abbrev roundMatrix : Subobject (R.B.carrier ⊗ R.B.carrier) :=
  pull (lift (snd _ _) (fst _ _)) R.relation

/-- The upward rounding operator `(ρ↑ S)(b) ⇔ ∃a [S(a) ∧ ρ(a, b)]` on predicates on `B` in
context `Γ`. -/
def roundUp (S : Subobject (R.B.carrier ⊗ Γ)) : Subobject (R.B.carrier ⊗ Γ) :=
  Matrix.convolve S R.roundMatrix

theorem holds_roundUp (S : Subobject (R.B.carrier ⊗ Γ)) (b : Δ ⟶ R.B.carrier) (j : Δ ⟶ Γ) :
    Family.Holds (R.roundUp S) b j ↔ Locally Δ (fun T e =>
      ∃ a : T ⟶ R.B.carrier, Family.Holds S a (e ≫ j) ∧ R.Approx a (e ≫ b)) := by
  change (Matrix.convolve S R.roundMatrix).Factors (lift b j) ↔ _
  rw [Matrix.holds_convolve]
  simp only [holds_pull, comp_lift, lift_snd, lift_fst, relation_holds]

theorem roundUp_intro {S : Subobject (R.B.carrier ⊗ Γ)} {a b : Δ ⟶ R.B.carrier} {j : Δ ⟶ Γ}
    (hS : Family.Holds S a j) (h : R.Approx a b) : Family.Holds (R.roundUp S) b j :=
  (R.holds_roundUp S b j).mpr (Locally.here ⟨a, by simpa only [Category.id_comp] using hS,
    by simpa only [Category.id_comp] using h⟩)

/-- Upward rounding commutes with substitution of the parameter. -/
theorem roundUp_substitute (S : Subobject (R.B.carrier ⊗ Γ)) (g : Δ ⟶ Γ) :
    Family.changeParam (R.roundUp S) g = R.roundUp (Family.changeParam S g) := by
  apply Matrix.eq_of_pairs
  intro T b j
  change Family.Holds (Family.changeParam (R.roundUp S) g) b j ↔
    Family.Holds (R.roundUp (Family.changeParam S g)) b j
  rw [Family.holds_changeParam, holds_roundUp, holds_roundUp]
  simp only [Family.holds_changeParam, Category.assoc]

/-- The upward rounding of any predicate is upper, because `r` is monotone. -/
theorem roundUp_upper (S : Subobject (R.B.carrier ⊗ Γ)) : Upper.IsUpper R.B (R.roundUp S) := by
  intro T j p q hpq hp
  rw [holds_roundUp] at hp ⊢
  exact hp.map fun _ e ⟨a, ha, hap⟩ => ⟨a, ha, hap.upper (R.B.reindex e hpq)⟩

theorem roundUp_mono {S S' : Subobject (R.B.carrier ⊗ Γ)} (h : S ≤ S') :
    R.roundUp S ≤ R.roundUp S' := by
  apply Matrix.le_iff_pairs.mpr
  intro T b j hb
  change Family.Holds _ b j at hb
  change Family.Holds _ b j
  rw [holds_roundUp] at hb ⊢
  exact hb.map fun _ e ⟨a, ha, hab⟩ => ⟨a, Matrix.le_iff_pairs.mp h _ _ ha, hab⟩

/-- An upper predicate contains its upward rounding: `ρ ⊆ ≤`. -/
theorem roundUp_le {S : Subobject (R.B.carrier ⊗ Γ)} (h : Upper.IsUpper R.B S) :
    R.roundUp S ≤ S := by
  apply Matrix.le_iff_pairs.mpr
  intro T b j hb
  change Family.Holds _ b j at hb
  change Family.Holds S b j
  rw [holds_roundUp] at hb
  obtain ⟨V, e, he, a, ha, hab⟩ := hb
  exact Family.reflect e (h _ a _ hab.le ha)

/-- Upward rounding is idempotent, by interpolation. -/
theorem roundUp_roundUp (S : Subobject (R.B.carrier ⊗ Γ)) :
    R.roundUp (R.roundUp S) = R.roundUp S := by
  apply Matrix.eq_of_pairs
  intro T b j
  change Family.Holds _ b j ↔ Family.Holds _ b j
  rw [holds_roundUp, holds_roundUp]
  constructor
  · intro h
    refine h.bind fun V e ⟨a, ha, hab⟩ => ?_
    rw [holds_roundUp] at ha
    exact ha.map fun W d ⟨c, hc, hca⟩ => ⟨c, by simpa only [Category.assoc] using hc,
      hca.trans (by simpa only [Category.assoc] using hab.reindex d)⟩
  · intro h
    refine h.bind fun V e ⟨a, ha, hab⟩ => ?_
    exact hab.interpolate.map fun W d ⟨c, hac, hcb⟩ =>
      ⟨c, R.roundUp_intro (by simpa only [Category.assoc] using Family.reindex d ha) hac,
        by simpa only [Category.assoc] using hcb⟩

/-- A predicate is rounded when it is a fixed point of `ρ↑`. -/
def IsRounded (S : Subobject (R.B.carrier ⊗ Γ)) : Prop := R.roundUp S = S

theorem isRounded_iff (S : Subobject (R.B.carrier ⊗ Γ)) :
    R.IsRounded S ↔ ∀ ⦃T : C⦄ (b : T ⟶ R.B.carrier) (j : T ⟶ Γ),
      Family.Holds S b j ↔ Locally T (fun V e =>
        ∃ a : V ⟶ R.B.carrier, Family.Holds S a (e ≫ j) ∧ R.Approx a (e ≫ b)) := by
  constructor
  · intro h T b j
    rw [← R.holds_roundUp, h]
  · intro h
    apply Matrix.eq_of_pairs
    intro T b j
    change Family.Holds _ b j ↔ Family.Holds _ b j
    rw [holds_roundUp, h]

/-- A fixed point of `ρ↑` is automatically upper, even if upperness was not assumed. -/
theorem IsRounded.upper {S : Subobject (R.B.carrier ⊗ Γ)} (h : R.IsRounded S) :
    Upper.IsUpper R.B S := by
  rw [← show R.roundUp S = S from h]
  exact R.roundUp_upper S

theorem IsRounded.substitute {S : Subobject (R.B.carrier ⊗ Γ)} (h : R.IsRounded S)
    (g : Δ ⟶ Γ) : R.IsRounded (Family.changeParam S g) := by
  rw [IsRounded, ← roundUp_substitute]
  exact congrArg (Family.changeParam · g) h

theorem isRounded_roundUp (S : Subobject (R.B.carrier ⊗ Γ)) : R.IsRounded (R.roundUp S) :=
  R.roundUp_roundUp S

variable {R}

/-- If the presentation is searchable, upward rounding restricts to `Σ`-valued predicates:
`ρ↑ S(b) = ∃a [S(a) ∧ ρ(a, b)]` is a restricted existential over the overt object `B`. -/
theorem IsSearchable.admissible_roundUp (hD : IsDominance ρ σ) (hR : R.IsSearchable σ)
    {S : Subobject (R.B.carrier ⊗ Γ)} (hS : Admissible ρ σ S) :
    Admissible ρ σ (R.roundUp S) := by
  unfold roundUp Matrix.convolve
  apply hR.overt
  exact admissible_inf hD (admissible_pullback ρ σ _ hS)
    (admissible_pullback ρ σ _ (admissible_pullback ρ σ _ hR.classified))

end ApproximationPresentation

end EffectiveDomainTheory
