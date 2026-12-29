import EffectiveDomainTheory.OrderTheory.Dcpo
import EffectiveDomainTheory.OrderTheory.OmegaObjects

/-!
# Directed-cover completion (§16: Definition 16.1, Lemma 16.2)

A directed-cover presentation is an internal preorder `P` with a cover-index object `C`,
endpoints `ℓ : C → P` and covers `I : C → Idl P`, imposing `ℓ(c) ◁ I_c`.

*Lemma 16.2.* `Λ_C(P)` is the object of cover-closed lower subsets, `I_c ⊆ K ⇒ ℓ(c) ∈ K`.
Arbitrary intersections preserve this, so there is a closure `cl_C`. We put
`η_C(p) = cl_C(↓p)`, and a directed family in `Λ_C(P)` has join `cl_C(⋃)`. `D_C(P)` is the
intersection of all subsets of `Λ_C(P)` that contain every `η_C(p)` and are closed under these
directed joins. This is an internal intersection over the power object. A subset `S` is
closed under directed joins when `cl_C(⋃ 𝒥) ∈ S` for every ideal `𝒥` of lower subsets whose
members lie cofinally in `S`: the lower image of a directed family in `S` is such an ideal,
with the same join.

Everything is tested at generalized elements, so each construction is uniform in parameters.
-/

noncomputable section

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open IndexedLogic InternalLogic

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω Γ Δ : C} {ρ : SubobjectRepresentableBy Ω}

/-! ## Lower subsets -/

namespace Lower

variable (P : OmegaCat ρ)

/-- The Ω-category of lower subsets of `P`, ordered by inclusion. -/
abbrev obj : OmegaCat ρ := Presheaf.lowerObject P

abbrev Mem (p : Γ ⟶ P.carrier) (K : Γ ⟶ (obj P).carrier) : Prop :=
  Family.Holds (Presheaf.lowerFamily P) p K

variable {P}

theorem lower {p q : Γ ⟶ P.carrier} {K : Γ ⟶ (obj P).carrier} (h : P.relates p q)
    (hq : Mem P q K) : Mem P p K :=
  Presheaf.lower_closed P h hq

variable (P)

theorem relates_iff (K L : Γ ⟶ (obj P).carrier) :
    (obj P).relates K L ↔ ∀ ⦃T : C⦄ (e : T ⟶ Γ) (x : T ⟶ P.carrier),
      Mem P x (e ≫ K) → Mem P x (e ≫ L) :=
  Family.inclusion_relates _ K L

theorem separated : (obj P).IsSeparated := Family.restrict_separated (Presheaf.lowerLocus P)

abbrev IsLower (F : Subobject (P.carrier ⊗ Γ)) : Prop :=
  ∀ ⦃T : C⦄ (j : T ⟶ Γ) (a b : T ⟶ P.carrier),
    P.relates a b → Family.Holds F b j → Family.Holds F a j

def encode (F : Subobject (P.carrier ⊗ Γ)) (h : IsLower P F) : Γ ⟶ (obj P).carrier :=
  Family.encode (Presheaf.lowerLocus P) F ((Presheaf.lower_classify_iff P F).mpr h)

@[simp] theorem mem_encode (F : Subobject (P.carrier ⊗ Γ)) (h : IsLower P F)
    (p : Δ ⟶ P.carrier) (e : Δ ⟶ Γ) : Mem P p (e ≫ encode P F h) ↔ Family.Holds F p e := by
  change Family.Holds (Presheaf.lowerFamily P) p (e ≫ encode P F h) ↔ _
  rw [← Family.holds_changeParam, encode, Family.restrict_encode]

theorem ext {K L : Γ ⟶ (obj P).carrier}
    (h : ∀ ⦃T : C⦄ (e : T ⟶ Γ) (p : T ⟶ P.carrier), Mem P p (e ≫ K) ↔ Mem P p (e ≫ L)) :
    K = L :=
  separated P ((relates_iff ..).mpr fun _ e p => (h e p).mp)
    ((relates_iff ..).mpr fun _ e p => (h e p).mpr)

variable {P}

theorem mem_reindex {p : Γ ⟶ P.carrier} {K : Γ ⟶ (obj P).carrier} (h : Mem P p K)
    (e : Δ ⟶ Γ) : Mem P (e ≫ p) (e ≫ K) :=
  Family.reindex e h

theorem mem_of_locally {p : Γ ⟶ P.carrier} {K : Γ ⟶ (obj P).carrier}
    (h : Locally Γ (fun _ e => Mem P (e ≫ p) (e ≫ K))) : Mem P p K := by
  obtain ⟨_, e, _, h⟩ := h
  exact Family.reflect e h

theorem mem_of_relates {K M : Γ ⟶ (obj P).carrier} (h : (obj P).relates K M)
    {p : Γ ⟶ P.carrier} (hp : Mem P p K) : Mem P p M := by
  simpa only [Category.id_comp] using
    (relates_iff P K M).mp h (𝟙 Γ) p (by simpa only [Category.id_comp] using hp)

variable (P)


/-- `↓x`. -/
def principal : P.carrier ⟶ (obj P).carrier :=
  encode P P.matrix fun _ _ _ _ hab hb => P.trans hab hb

@[simp] theorem mem_principal (p x : Γ ⟶ P.carrier) :
    Mem P p (x ≫ principal P) ↔ P.relates p x := by
  rw [principal, mem_encode]

theorem principal_relates_iff (p q : Γ ⟶ P.carrier) :
    (obj P).relates (p ≫ principal P) (q ≫ principal P) ↔ P.relates p q := by
  constructor
  · intro h
    exact (mem_principal P p q).mp
      (mem_of_relates h ((mem_principal P p p).mpr (P.refl p)))
  · intro h
    apply (relates_iff ..).mpr
    intro T e x hx
    rw [← Category.assoc, mem_principal] at hx ⊢
    exact P.trans hx (P.reindex e h)

/-- `↓` is monotone. -/
def principalMap : P ⟶ obj P :=
  OmegaFunctor.ofArrow (principal P) (by
    intro T x y h
    exact (principal_relates_iff P x y).mpr h)

/-- `↓` is injective on a separated Ω-category. -/
theorem principal_mono (sep : P.IsSeparated) : Mono (principal P) :=
  ⟨fun a b h => sep ((principal_relates_iff P a b).mp (by rw [h]; exact (obj P).refl _))
    ((principal_relates_iff P b a).mp (by rw [h]; exact (obj P).refl _))⟩

/-- The union of a family of lower subsets. -/
def union (F : Subobject ((obj P).carrier ⊗ Γ)) : Γ ⟶ (obj P).carrier :=
  encode P (Matrix.convolve F (Presheaf.lowerFamily P)) (by
    intro T j a b hab hb
    exact (Matrix.holds_convolve ..).mpr (((Matrix.holds_convolve ..).mp hb).map
      fun _ e ⟨K, hK, hbK⟩ => ⟨K, hK, lower (P.reindex e hab) hbK⟩))

theorem mem_union (F : Subobject ((obj P).carrier ⊗ Γ)) (p : Δ ⟶ P.carrier) (j : Δ ⟶ Γ) :
    Mem P p (j ≫ union P F) ↔ Locally Δ (fun T e =>
      ∃ K : T ⟶ (obj P).carrier, Family.Holds F K (e ≫ j) ∧ Mem P (e ≫ p) K) := by
  rw [union, mem_encode]
  exact Matrix.holds_convolve F _ p j

/-- The members of a family of lower subsets that contain a point, as a family. -/
abbrev interFamily (F : Subobject ((obj P).carrier ⊗ Γ)) : Subobject (P.carrier ⊗ Γ) :=
  includesOn ρ (obj P).carrier (Family.changeParam F (snd P.carrier Γ))
    (pull (lift (snd _ _ ≫ fst P.carrier Γ) (fst _ _)) (Presheaf.lowerFamily P))

theorem holds_interFamily (F : Subobject ((obj P).carrier ⊗ Γ)) (p : Δ ⟶ P.carrier)
    (j : Δ ⟶ Γ) :
    Family.Holds (interFamily P F) p j ↔ ∀ ⦃T : C⦄ (e : T ⟶ Δ) (K : T ⟶ (obj P).carrier),
      Family.Holds F K (e ≫ j) → Mem P (e ≫ p) K := by
  unfold Family.Holds
  rw [holds_includesOn]
  simp only [holds_pull, comp_lift, lift_snd_assoc, lift_fst, lift_whiskerLeft, lift_snd]

/-- The intersection of a family of lower subsets. -/
def inter (F : Subobject ((obj P).carrier ⊗ Γ)) : Γ ⟶ (obj P).carrier :=
  encode P (interFamily P F) (by
    intro T j a b hab hb
    apply (holds_interFamily ..).mpr
    intro S e K hK
    exact lower (P.reindex e hab) ((holds_interFamily ..).mp hb e K hK))

theorem mem_inter (F : Subobject ((obj P).carrier ⊗ Γ)) (p : Δ ⟶ P.carrier) (j : Δ ⟶ Γ) :
    Mem P p (j ≫ inter P F) ↔ ∀ ⦃T : C⦄ (e : T ⟶ Δ) (K : T ⟶ (obj P).carrier),
      Family.Holds F K (e ≫ j) → Mem P (e ≫ p) K := by
  rw [inter, mem_encode, holds_interFamily]

end Lower

/-! ## Presentations -/

/-- Definition 16.1: a directed-cover presentation `ℓ(c) ◁ I_c`. -/
structure CoverPresentation (ρ : SubobjectRepresentableBy Ω) where
  base : OmegaCat ρ
  index : C
  endpoint : index ⟶ base.carrier
  cover : index ⟶ (Ideal.obj base).carrier

namespace CoverPresentation

variable (X : CoverPresentation ρ)

/-- A monotone `f : P → D` respects the covers: `f(ℓ c) ≤ sup_{p ∈ I_c} f(p)`. -/
def Respects {D : Ideal.Algebra ρ} (f : X.base ⟶ D.A) : Prop :=
  ∀ ⦃T : C⦄ (c : T ⟶ X.index), D.A.relates (c ≫ X.endpoint ≫ f.arrow)
    (c ≫ X.cover ≫ (Ideal.completionFunctor.map f ≫ D.a).arrow)

/-- `Λ_C(P)`: the cover-closed lower subsets, `I_c ⊆ K ⇒ ℓ(c) ∈ K`. -/
def coverClosed : Subobject (Lower.obj X.base).carrier :=
  includesOn ρ X.index
    (includesOn ρ X.base.carrier
      (Family.changeParam (Ideal.family X.base) (fst X.index _ ≫ X.cover))
      (Family.changeParam (Presheaf.lowerFamily X.base) (snd X.index _)))
    (pull (lift (fst _ _ ≫ X.endpoint) (snd _ _)) (Presheaf.lowerFamily X.base))

theorem factors_coverClosed (K : Γ ⟶ (Lower.obj X.base).carrier) :
    X.coverClosed.Factors K ↔ ∀ ⦃T : C⦄ (e : T ⟶ Γ) (c : T ⟶ X.index),
      (∀ ⦃S : C⦄ (d : S ⟶ T) (p : S ⟶ X.base.carrier),
        Ideal.Mem X.base p (d ≫ c ≫ X.cover) → Lower.Mem X.base p (d ≫ e ≫ K)) →
      Lower.Mem X.base (c ≫ X.endpoint) (e ≫ K) := by
  rw [coverClosed, holds_includesOn]
  simp only [holds_includesOn, holds_pull, comp_lift, lift_fst_assoc, lift_snd, Category.assoc,
    lift_whiskerLeft]

/-! ## The closure `cl_C` -/

/-- The cover-closed lower subsets above a lower subset, as a family indexed by it. -/
def above : Subobject ((Lower.obj X.base).carrier ⊗ (Lower.obj X.base).carrier) :=
  pull (fst _ _) X.coverClosed ⊓ pull (lift (snd _ _) (fst _ _)) (Lower.obj X.base).matrix

theorem holds_above (M K : Γ ⟶ (Lower.obj X.base).carrier) :
    Family.Holds X.above M K ↔
      X.coverClosed.Factors M ∧ (Lower.obj X.base).relates K M := by
  change X.above.Factors (lift M K) ↔ _
  simp only [above, holds_inf, holds_pull, lift_fst, comp_lift, lift_snd]

/-- `cl_C`: the intersection of all cover-closed lower subsets above a lower subset. -/
def closure : (Lower.obj X.base).carrier ⟶ (Lower.obj X.base).carrier :=
  Lower.inter X.base X.above

theorem mem_closure (K : Γ ⟶ (Lower.obj X.base).carrier) (p : Γ ⟶ X.base.carrier) :
    Lower.Mem X.base p (K ≫ X.closure) ↔ ∀ ⦃T : C⦄ (e : T ⟶ Γ)
      (M : T ⟶ (Lower.obj X.base).carrier), X.coverClosed.Factors M →
        (Lower.obj X.base).relates (e ≫ K) M → Lower.Mem X.base (e ≫ p) M := by
  rw [closure, Lower.mem_inter]
  simp only [holds_above, and_imp]

theorem le_closure (K : Γ ⟶ (Lower.obj X.base).carrier) :
    (Lower.obj X.base).relates K (K ≫ X.closure) := by
  apply (Lower.relates_iff ..).mpr
  intro T e p hp
  rw [← Category.assoc, mem_closure]
  intro S d M _ hKM
  exact Lower.mem_of_relates hKM (Lower.mem_reindex hp d)

theorem closure_coverClosed (K : Γ ⟶ (Lower.obj X.base).carrier) :
    X.coverClosed.Factors (K ≫ X.closure) := by
  apply (X.factors_coverClosed _).mpr
  intro T e c hc
  rw [← Category.assoc, mem_closure]
  intro S d M hM hKM
  have hM' := (X.factors_coverClosed M).mp hM (𝟙 S) (d ≫ c) (by
    intro V b p hp
    have hb := (X.mem_closure (b ≫ d ≫ e ≫ K) p).mp (by
      simpa only [Category.assoc] using hc (b ≫ d) p (by simpa only [Category.assoc] using hp))
    simpa only [Category.id_comp] using hb (𝟙 V) (b ≫ M) (holds_precomp hM b)
      (by simpa only [Category.id_comp] using (Lower.obj X.base).reindex b hKM))
  simpa only [Category.id_comp, Category.assoc] using hM'

theorem closure_le {K M : Γ ⟶ (Lower.obj X.base).carrier} (hM : X.coverClosed.Factors M)
    (h : (Lower.obj X.base).relates K M) : (Lower.obj X.base).relates (K ≫ X.closure) M := by
  apply (Lower.relates_iff ..).mpr
  intro T e p hp
  rw [← Category.assoc, mem_closure] at hp
  simpa only [Category.id_comp] using hp (𝟙 T) (e ≫ M) (holds_precomp hM e)
    (by simpa only [Category.id_comp] using (Lower.obj X.base).reindex e h)

theorem closure_mono {K M : Γ ⟶ (Lower.obj X.base).carrier}
    (h : (Lower.obj X.base).relates K M) :
    (Lower.obj X.base).relates (K ≫ X.closure) (M ≫ X.closure) :=
  X.closure_le (X.closure_coverClosed M) ((Lower.obj X.base).trans h (X.le_closure M))

theorem closure_eq {K : Γ ⟶ (Lower.obj X.base).carrier} (hK : X.coverClosed.Factors K) :
    K ≫ X.closure = K :=
  Lower.separated X.base (X.closure_le hK ((Lower.obj X.base).refl K)) (X.le_closure K)

/-- `cl_C` is monotone. -/
def closureMap : Lower.obj X.base ⟶ Lower.obj X.base :=
  OmegaFunctor.ofArrow X.closure fun _ _ _ h => X.closure_mono h

/-! ## Generators and directed joins in `Λ_C(P)` -/

/-- `η_C(p) = cl_C(↓p)`. -/
def unitMap : X.base.carrier ⟶ (Lower.obj X.base).carrier :=
  Lower.principal X.base ≫ X.closure

/-- The union of an ideal of lower subsets. -/
def unionMap : (Ideal.obj (Lower.obj X.base)).carrier ⟶ (Lower.obj X.base).carrier :=
  Lower.union X.base (Ideal.family (Lower.obj X.base))

/-- Directed joins in `Λ_C(P)`: `cl_C(⋃ 𝒥)`. -/
def joinMap : (Ideal.obj (Lower.obj X.base)).carrier ⟶ (Lower.obj X.base).carrier :=
  X.unionMap ≫ X.closure

theorem mem_unionMap (𝒥 : Γ ⟶ (Ideal.obj (Lower.obj X.base)).carrier)
    (p : Γ ⟶ X.base.carrier) :
    Lower.Mem X.base p (𝒥 ≫ X.unionMap) ↔ Locally Γ (fun T e =>
      ∃ K : T ⟶ (Lower.obj X.base).carrier, Ideal.Mem (Lower.obj X.base) K (e ≫ 𝒥) ∧
        Lower.Mem X.base (e ≫ p) K) :=
  Lower.mem_union X.base _ p 𝒥

theorem le_unionMap {𝒥 : Γ ⟶ (Ideal.obj (Lower.obj X.base)).carrier}
    {K : Γ ⟶ (Lower.obj X.base).carrier} (hK : Ideal.Mem (Lower.obj X.base) K 𝒥) :
    (Lower.obj X.base).relates K (𝒥 ≫ X.unionMap) := by
  apply (Lower.relates_iff ..).mpr
  intro T e p hp
  rw [← Category.assoc, mem_unionMap]
  have hK' := Ideal.mem_reindex _ hK e
  exact Locally.here ⟨e ≫ K, by simpa only [Category.id_comp] using And.intro hK' hp⟩

theorem unionMap_le {𝒥 : Γ ⟶ (Ideal.obj (Lower.obj X.base)).carrier}
    {M : Γ ⟶ (Lower.obj X.base).carrier}
    (h : ∀ ⦃T : C⦄ (e : T ⟶ Γ) (K : T ⟶ (Lower.obj X.base).carrier),
      Ideal.Mem (Lower.obj X.base) K (e ≫ 𝒥) → (Lower.obj X.base).relates K (e ≫ M)) :
    (Lower.obj X.base).relates (𝒥 ≫ X.unionMap) M := by
  apply (Lower.relates_iff ..).mpr
  intro T e p hp
  rw [← Category.assoc, mem_unionMap] at hp
  apply Lower.mem_of_locally
  refine hp.map fun S d ⟨K, hK, hpK⟩ => Lower.mem_of_relates ?_ hpK
  have hK' : Ideal.Mem (Lower.obj X.base) K ((d ≫ e) ≫ 𝒥) := by
    simpa only [Category.assoc] using hK
  simpa only [Category.assoc] using h (d ≫ e) K hK'

theorem le_joinMap {𝒥 : Γ ⟶ (Ideal.obj (Lower.obj X.base)).carrier}
    {K : Γ ⟶ (Lower.obj X.base).carrier} (hK : Ideal.Mem (Lower.obj X.base) K 𝒥) :
    (Lower.obj X.base).relates K (𝒥 ≫ X.joinMap) := by
  rw [joinMap, ← Category.assoc]
  exact (Lower.obj X.base).trans (X.le_unionMap hK) (X.le_closure _)

theorem joinMap_le {𝒥 : Γ ⟶ (Ideal.obj (Lower.obj X.base)).carrier}
    {M : Γ ⟶ (Lower.obj X.base).carrier} (hM : X.coverClosed.Factors M)
    (h : ∀ ⦃T : C⦄ (e : T ⟶ Γ) (K : T ⟶ (Lower.obj X.base).carrier),
      Ideal.Mem (Lower.obj X.base) K (e ≫ 𝒥) → (Lower.obj X.base).relates K (e ≫ M)) :
    (Lower.obj X.base).relates (𝒥 ≫ X.joinMap) M := by
  rw [joinMap, ← Category.assoc]
  exact X.closure_le hM (X.unionMap_le h)

theorem joinMap_coverClosed (𝒥 : Γ ⟶ (Ideal.obj (Lower.obj X.base)).carrier) :
    X.coverClosed.Factors (𝒥 ≫ X.joinMap) := by
  rw [joinMap, ← Category.assoc]
  exact X.closure_coverClosed _

theorem unitMap_coverClosed (p : Γ ⟶ X.base.carrier) :
    X.coverClosed.Factors (p ≫ X.unitMap) := by
  rw [unitMap, ← Category.assoc]
  exact X.closure_coverClosed _

theorem mem_unitMap (p : Γ ⟶ X.base.carrier) : Lower.Mem X.base p (p ≫ X.unitMap) := by
  rw [unitMap, ← Category.assoc]
  exact Lower.mem_of_relates (X.le_closure _)
    ((Lower.mem_principal X.base p p).mpr (X.base.refl p))

/-- `η_C(p) ⊆ M` for a cover-closed `M` exactly when `p ∈ M`. -/
theorem unitMap_le_iff (p : Γ ⟶ X.base.carrier) {M : Γ ⟶ (Lower.obj X.base).carrier}
    (hM : X.coverClosed.Factors M) :
    (Lower.obj X.base).relates (p ≫ X.unitMap) M ↔ Lower.Mem X.base p M := by
  constructor
  · intro h
    exact Lower.mem_of_relates h (X.mem_unitMap p)
  · intro h
    rw [unitMap, ← Category.assoc]
    apply X.closure_le hM
    apply (Lower.relates_iff ..).mpr
    intro T e q hq
    rw [← Category.assoc, Lower.mem_principal] at hq
    exact Lower.lower hq (Lower.mem_reindex h e)

/-! ## The internal intersection `D_C(P)` -/

/-- Membership in a subset of `Λ`-candidates, i.e. in an element of the power object. -/
abbrev Elem (K : Γ ⟶ (Lower.obj X.base).carrier)
    (s : Γ ⟶ Power (Ω := Ω) (Lower.obj X.base).carrier) : Prop :=
  Family.Holds (Family.universal ρ (Lower.obj X.base).carrier) K s

/-- A subset contains every generator `η_C(p)`. -/
def unitClosed : Subobject (Power (Ω := Ω) (Lower.obj X.base).carrier) :=
  forallOn ρ X.base.carrier
    (pull (lift (fst _ _ ≫ X.unitMap) (snd _ _)) (Family.universal ρ (Lower.obj X.base).carrier))

/-- An ideal of lower subsets whose members lie cofinally in a subset. -/
def cofinal : Subobject ((Ideal.obj (Lower.obj X.base)).carrier ⊗
    Power (Ω := Ω) (Lower.obj X.base).carrier) :=
  includesOn ρ (Lower.obj X.base).carrier
    (pull (lift (fst _ _) (snd _ _ ≫ fst _ _)) (Ideal.family (Lower.obj X.base)))
    (existsOn (Lower.obj X.base).carrier
      (pull (lift (fst _ _) (snd _ _ ≫ snd _ _ ≫ fst _ _)) (Ideal.family (Lower.obj X.base)) ⊓
        pull (lift (fst _ _) (snd _ _ ≫ snd _ _ ≫ snd _ _))
          (Family.universal ρ (Lower.obj X.base).carrier) ⊓
        pull (lift (snd _ _ ≫ fst _ _) (fst _ _)) (Lower.obj X.base).matrix))

/-- Cofinality, tested at generalized elements. -/
abbrev IsCofinal (𝒥 : Γ ⟶ (Ideal.obj (Lower.obj X.base)).carrier)
    (S : ∀ ⦃T : C⦄, (T ⟶ Γ) → (T ⟶ (Lower.obj X.base).carrier) → Prop) : Prop :=
  ∀ ⦃T : C⦄ (e : T ⟶ Γ) (K : T ⟶ (Lower.obj X.base).carrier),
    Ideal.Mem (Lower.obj X.base) K (e ≫ 𝒥) → Locally T (fun _ d =>
      ∃ K' : _ ⟶ (Lower.obj X.base).carrier, Ideal.Mem (Lower.obj X.base) K' (d ≫ e ≫ 𝒥) ∧
        S (d ≫ e) K' ∧ (Lower.obj X.base).relates (d ≫ K) K')

theorem holds_cofinal (𝒥 : Γ ⟶ (Ideal.obj (Lower.obj X.base)).carrier)
    (s : Γ ⟶ Power (Ω := Ω) (Lower.obj X.base).carrier) :
    X.cofinal.Factors (lift 𝒥 s) ↔ X.IsCofinal 𝒥 (fun _ e K => X.Elem K (e ≫ s)) := by
  rw [cofinal, holds_includesOn]
  simp only [holds_pull, holds_existsOn, holds_inf, comp_lift, lift_fst, lift_snd_assoc,
    lift_snd, IsCofinal, Category.assoc, and_assoc]

/-- A subset is closed under directed joins of ideals cofinal in it. -/
def joinClosed : Subobject (Power (Ω := Ω) (Lower.obj X.base).carrier) :=
  includesOn ρ (Ideal.obj (Lower.obj X.base)).carrier X.cofinal
    (pull (lift (fst _ _ ≫ X.joinMap) (snd _ _)) (Family.universal ρ (Lower.obj X.base).carrier))

/-- The subsets that contain the generators and are closed under directed joins. -/
def closedLocus : Subobject (Power (Ω := Ω) (Lower.obj X.base).carrier) :=
  X.unitClosed ⊓ X.joinClosed

theorem factors_closedLocus (s : Γ ⟶ Power (Ω := Ω) (Lower.obj X.base).carrier) :
    X.closedLocus.Factors s ↔
      (∀ ⦃T : C⦄ (e : T ⟶ Γ) (p : T ⟶ X.base.carrier), X.Elem (p ≫ X.unitMap) (e ≫ s)) ∧
      (∀ ⦃T : C⦄ (e : T ⟶ Γ) (𝒥 : T ⟶ (Ideal.obj (Lower.obj X.base)).carrier),
        X.IsCofinal 𝒥 (fun _ d K => X.Elem K ((d ≫ e) ≫ s)) →
          X.Elem (𝒥 ≫ X.joinMap) (e ≫ s)) := by
  rw [closedLocus, holds_inf, unitClosed, joinClosed, holds_forallOn, holds_includesOn]
  simp only [holds_pull, comp_lift, lift_fst_assoc, lift_snd, holds_cofinal, Category.assoc]

/-- `D_C(P)`: the intersection of all subsets containing the generators and closed under
directed joins. -/
def dc : Subobject (Lower.obj X.base).carrier :=
  includesOn ρ (Power (Ω := Ω) (Lower.obj X.base).carrier) (pull (fst _ _) X.closedLocus)
    (pull (lift (snd _ _) (fst _ _)) (Family.universal ρ (Lower.obj X.base).carrier))

theorem factors_dc (K : Γ ⟶ (Lower.obj X.base).carrier) :
    X.dc.Factors K ↔ ∀ ⦃T : C⦄ (e : T ⟶ Γ) (s : T ⟶ Power (Ω := Ω) (Lower.obj X.base).carrier),
      X.closedLocus.Factors s → X.Elem (e ≫ K) s := by
  rw [dc, holds_includesOn]
  simp only [holds_pull, lift_fst, comp_lift, lift_snd]

theorem elem_classify (S : Subobject ((Lower.obj X.base).carrier ⊗ Γ))
    (K : Δ ⟶ (Lower.obj X.base).carrier) (j : Δ ⟶ Γ) :
    X.Elem K (j ≫ classify ρ S) ↔ Family.Holds S K j := by
  unfold Elem
  rw [← Family.holds_changeParam, Family.universal_classify]

/-- The generators lie in `D_C(P)`. -/
theorem unit_mem_dc (p : Γ ⟶ X.base.carrier) : X.dc.Factors (p ≫ X.unitMap) := by
  apply (X.factors_dc _).mpr
  intro T e s hs
  simpa only [Category.id_comp, Category.assoc] using
    ((X.factors_closedLocus s).mp hs).1 (𝟙 T) (e ≫ p)

/-- `D_C(P)` is closed under directed joins of ideals cofinal in it. -/
theorem join_mem_dc {𝒥 : Γ ⟶ (Ideal.obj (Lower.obj X.base)).carrier}
    (h : X.IsCofinal 𝒥 (fun _ _ K => X.dc.Factors K)) : X.dc.Factors (𝒥 ≫ X.joinMap) := by
  apply (X.factors_dc _).mpr
  intro T e s hs
  have hj := ((X.factors_closedLocus s).mp hs).2 (𝟙 T) (e ≫ 𝒥) (by
    intro S d K hK
    refine (h (d ≫ e) K (by simpa only [Category.assoc] using hK)).map
      fun V b ⟨K', hK', hdc, hle⟩ => ⟨K', by simpa only [Category.assoc] using hK', ?_, hle⟩
    simpa only [Category.id_comp, Category.comp_id, Category.assoc] using
      (X.factors_dc K').mp hdc (𝟙 V) ((b ≫ d) ≫ s) (holds_precomp hs _))
  simpa only [Category.id_comp, Category.assoc] using hj

/-- Induction over `D_C(P)`, uniformly in a parameter: a family that contains the
generators and is closed under directed joins of ideals cofinal in it (within `D_C(P)`)
contains `D_C(P)`. -/
theorem induction (S : Subobject ((Lower.obj X.base).carrier ⊗ Γ))
    (unit : ∀ ⦃T : C⦄ (j : T ⟶ Γ) (p : T ⟶ X.base.carrier), Family.Holds S (p ≫ X.unitMap) j)
    (join : ∀ ⦃T : C⦄ (j : T ⟶ Γ) (𝒥 : T ⟶ (Ideal.obj (Lower.obj X.base)).carrier),
      X.IsCofinal 𝒥 (fun _ d K => X.dc.Factors K ∧ Family.Holds S K (d ≫ j)) →
        Family.Holds S (𝒥 ≫ X.joinMap) j)
    {K : Δ ⟶ (Lower.obj X.base).carrier} (hK : X.dc.Factors K) (j : Δ ⟶ Γ) :
    Family.Holds S K j := by
  let S' := S ⊓ pull (fst _ _) X.dc
  have hS' {T : C} (K : T ⟶ (Lower.obj X.base).carrier) (j : T ⟶ Γ) :
      Family.Holds S' K j ↔ Family.Holds S K j ∧ X.dc.Factors K := by
    change (S ⊓ pull (fst _ _) X.dc).Factors (lift K j) ↔ _
    simp only [holds_inf, holds_pull, lift_fst]
  have hc : X.closedLocus.Factors (classify ρ S') := by
    apply (X.factors_closedLocus _).mpr
    constructor
    · intro T e p
      rw [X.elem_classify, hS']
      exact ⟨unit e p, X.unit_mem_dc p⟩
    · intro T e 𝒥 h𝒥
      rw [X.elem_classify, hS']
      have h' : X.IsCofinal 𝒥 (fun _ d K => X.dc.Factors K ∧ Family.Holds S K (d ≫ e)) :=
        fun T' d K hK => (h𝒥 d K hK).map fun V b ⟨K', hK', hS, hle⟩ => by
          have hS : X.Elem K' (((b ≫ d) ≫ e) ≫ classify ρ S') := hS
          rw [X.elem_classify, hS'] at hS
          exact ⟨K', hK', ⟨hS.2, hS.1⟩, hle⟩
      exact ⟨join e 𝒥 h', X.join_mem_dc fun T' d K hK =>
        (h' d K hK).map fun V b ⟨K', hK', hS, hle⟩ => ⟨K', hK', hS.1, hle⟩⟩
  have h := (X.factors_dc K).mp hK (𝟙 Δ) (j ≫ classify ρ S') (holds_precomp hc j)
  rw [Category.id_comp, X.elem_classify, hS'] at h
  exact h.1

/-- Parameter-free induction over `D_C(P)`. -/
theorem induction' (S : Subobject (Lower.obj X.base).carrier)
    (unit : ∀ ⦃T : C⦄ (p : T ⟶ X.base.carrier), S.Factors (p ≫ X.unitMap))
    (join : ∀ ⦃T : C⦄ (𝒥 : T ⟶ (Ideal.obj (Lower.obj X.base)).carrier),
      X.IsCofinal 𝒥 (fun _ _ K => X.dc.Factors K ∧ S.Factors K) → S.Factors (𝒥 ≫ X.joinMap))
    {K : Δ ⟶ (Lower.obj X.base).carrier} (hK : X.dc.Factors K) : S.Factors K := by
  have h := X.induction (Γ := 𝟙_ C) (pull (fst _ _) S)
    (fun T j p => by
      change (pull (fst _ _) S).Factors (lift _ j)
      simpa only [holds_pull, lift_fst] using unit p)
    (fun T j 𝒥 h𝒥 => by
      change (pull (fst _ _) S).Factors (lift _ j)
      simp only [holds_pull, lift_fst]
      exact join 𝒥 fun T' d K hK => (h𝒥 d K hK).map fun V b ⟨K', hK', hS, hle⟩ =>
        ⟨K', hK', ⟨hS.1, by simpa only [Family.Holds, holds_pull, lift_fst] using hS.2⟩, hle⟩)
    hK (toUnit Δ)
  simpa only [Family.Holds, holds_pull, lift_fst] using h

/-- `D_C(P) ⊆ Λ_C(P)`. -/
theorem dc_coverClosed {K : Γ ⟶ (Lower.obj X.base).carrier} (hK : X.dc.Factors K) :
    X.coverClosed.Factors K :=
  X.induction' X.coverClosed (fun _ p => X.unitMap_coverClosed p)
    (fun _ 𝒥 _ => X.joinMap_coverClosed 𝒥) hK

/-! ## The dcpo `D_C(P)` -/

theorem mem_joinMap_of {𝒥 : Γ ⟶ (Ideal.obj (Lower.obj X.base)).carrier}
    {K : Γ ⟶ (Lower.obj X.base).carrier} {p : Γ ⟶ X.base.carrier}
    (hK : Ideal.Mem (Lower.obj X.base) K 𝒥) (hp : Lower.Mem X.base p K) :
    Lower.Mem X.base p (𝒥 ≫ X.joinMap) :=
  Lower.mem_of_relates (X.le_joinMap hK) hp

theorem unionMap_mono {𝒥 𝒥' : Γ ⟶ (Ideal.obj (Lower.obj X.base)).carrier}
    (h : (Ideal.obj (Lower.obj X.base)).relates 𝒥 𝒥') :
    (Lower.obj X.base).relates (𝒥 ≫ X.unionMap) (𝒥' ≫ X.unionMap) := by
  apply X.unionMap_le
  intro T e K hK
  have hK' := X.le_unionMap ((Ideal.relates_iff ..).mp h e K hK)
  simpa only [Category.assoc] using hK'

/-- Directed joins in `Λ_C(P)` are monotone. -/
def joinFunctor : Ideal.obj (Lower.obj X.base) ⟶ Lower.obj X.base :=
  OmegaFunctor.ofArrow X.joinMap (by
    intro T 𝒥 𝒥' h
    simpa only [joinMap, Category.assoc] using X.closure_mono (X.unionMap_mono h))

theorem unionMap_yoneda (K : Γ ⟶ (Lower.obj X.base).carrier) :
    K ≫ (Ideal.yoneda (Lower.obj X.base)).arrow ≫ X.unionMap = K := by
  apply Lower.separated X.base
  · rw [← Category.assoc]
    apply X.unionMap_le
    intro T e K' hK'
    rw [← Category.assoc, Ideal.mem_yoneda] at hK'
    exact hK'
  · rw [← Category.assoc]
    apply X.le_unionMap
    exact (Ideal.mem_yoneda _ K K).mpr ((Lower.obj X.base).refl K)

theorem joinMap_yoneda {K : Γ ⟶ (Lower.obj X.base).carrier} (hK : X.coverClosed.Factors K) :
    K ≫ (Ideal.yoneda (Lower.obj X.base)).arrow ≫ X.joinMap = K := by
  rw [joinMap, ← Category.assoc, ← Category.assoc, Category.assoc K, X.unionMap_yoneda,
    X.closure_eq hK]

/-- `D_C(P)` as an Ω-category, ordered by inclusion. -/
abbrev dcCat : OmegaCat ρ := (Lower.obj X.base).induced X.dc.arrow

/-- The inclusion `D_C(P) ⊆ Λ_C(P)`. -/
abbrev dcIncl : X.dcCat ⟶ Lower.obj X.base := (Lower.obj X.base).inductionMap X.dc.arrow

theorem dcIncl_arrow : X.dcIncl.arrow = X.dc.arrow := rfl

/-- The lower image of an ideal of `D_C(P)` is cofinal in `D_C(P)`. -/
theorem lowerImage_cofinal (𝒦 : Γ ⟶ (Ideal.obj X.dcCat).carrier) :
    X.IsCofinal (𝒦 ≫ (Ideal.completionFunctor.map X.dcIncl).arrow)
      (fun _ _ K => X.dc.Factors K) := by
  intro T e K hK
  rw [← Category.assoc, Ideal.mem_lowerImage] at hK
  refine hK.map fun S d ⟨k, hk, hle⟩ => ⟨k ≫ X.dc.arrow, ?_, Subobject.factors_comp_arrow k, hle⟩
  have hk' := Ideal.mem_lowerImage_of_mem X.dcIncl hk
  simpa only [Category.assoc, dcIncl_arrow] using hk'

theorem dcSup_factors :
    X.dc.Factors ((Ideal.completionFunctor.map X.dcIncl).arrow ≫ X.joinMap) := by
  have h := X.join_mem_dc (X.lowerImage_cofinal (𝟙 _))
  simpa only [Category.id_comp] using h

/-- Directed suprema in `D_C(P)`: `cl_C(⋃)` of the lower image. -/
def dcSup : Ideal.obj X.dcCat ⟶ X.dcCat :=
  OmegaFunctor.ofArrow (X.dc.factorThru _ X.dcSup_factors) (by
    intro T x y h
    apply (OmegaCat.induced_relates ..).mpr
    simp only [Category.assoc, Subobject.factorThru_arrow]
    exact (Ideal.completionFunctor.map X.dcIncl ≫ X.joinFunctor).map_rel h)

@[reassoc (attr := simp)] theorem dcSup_arrow :
    X.dcSup.arrow ≫ X.dc.arrow = (Ideal.completionFunctor.map X.dcIncl).arrow ≫ X.joinMap :=
  Subobject.factorThru_arrow _ _ X.dcSup_factors

theorem yoneda_dcSup : Ideal.yoneda X.dcCat ≫ X.dcSup = 𝟙 X.dcCat := by
  apply OmegaFunctor.ext
  apply (cancel_mono X.dc.arrow).mp
  have nat := (Ideal.completionMonad (ρ := ρ)).η.naturality X.dcIncl
  change X.dcIncl ≫ Ideal.yoneda _ = Ideal.yoneda _ ≫ Ideal.completionFunctor.map X.dcIncl
    at nat
  have nat' := congrArg OmegaFunctor.arrow nat
  simp only [OmegaFunctor.arrow_comp] at nat'
  simp only [OmegaFunctor.arrow_comp, OmegaFunctor.arrow_id, Category.assoc, dcSup_arrow,
    Category.id_comp]
  rw [← Category.assoc, ← nat', Category.assoc]
  exact X.joinMap_yoneda (X.dc_coverClosed (Subobject.factors_self _))

/-- Lemma 16.2: the dcpo `D_C(P)`. Associativity is uniqueness of left adjoints
(`Ideal.algebraOfSup`). The definition is reducible, so its carrier is `dcCat`. -/
abbrev dcpo : Ideal.Algebra ρ where
  A := X.dcCat
  a := X.dcSup
  unit := X.yoneda_dcSup
  assoc := (Ideal.algebraOfSup X.dcSup (Ideal.retract_yoneda_recognition _ X.yoneda_dcSup).1
    (Ideal.retract_yoneda_recognition _ X.yoneda_dcSup).2).assoc

theorem dcpo_A : X.dcpo.A = X.dcCat := rfl

theorem dcpo_a : X.dcpo.a = X.dcSup := rfl

theorem unitMap_factors : X.dc.Factors X.unitMap := by
  simpa only [Category.id_comp] using X.unit_mem_dc (𝟙 _)

/-- `η_C : P → D_C(P)`. -/
def unitHom : X.base ⟶ X.dcCat :=
  OmegaFunctor.ofArrow (X.dc.factorThru _ X.unitMap_factors) (by
    intro T x y h
    apply (OmegaCat.induced_relates ..).mpr
    simp only [Category.assoc, Subobject.factorThru_arrow]
    exact (Lower.principalMap X.base ≫ X.closureMap).map_rel h)

@[reassoc (attr := simp)] theorem unitHom_arrow : X.unitHom.arrow ≫ X.dc.arrow = X.unitMap :=
  Subobject.factorThru_arrow _ _ X.unitMap_factors

/-- `η_C` respects the covers: `η_C(ℓ c) ≤ ⋁_{p ∈ I_c} η_C(p)`. -/
theorem respects_unitHom : X.Respects (D := X.dcpo) X.unitHom := by
  intro T c
  change X.dcCat.relates (c ≫ X.endpoint ≫ X.unitHom.arrow)
    (c ≫ X.cover ≫ (Ideal.completionFunctor.map X.unitHom).arrow ≫ X.dcSup.arrow)
  apply (OmegaCat.induced_relates ..).mpr
  simp only [Category.assoc, unitHom_arrow, dcSup_arrow]
  let 𝒥 := c ≫ X.cover ≫ (Ideal.completionFunctor.map X.unitHom).arrow ≫
    (Ideal.completionFunctor.map X.dcIncl).arrow
  have hR : c ≫ X.cover ≫ (Ideal.completionFunctor.map X.unitHom).arrow ≫
      (Ideal.completionFunctor.map X.dcIncl).arrow ≫ X.joinMap = 𝒥 ≫ X.joinMap := by
    simp only [𝒥, Category.assoc]
  rw [← Category.assoc c X.endpoint X.unitMap, hR, X.unitMap_le_iff _ (X.joinMap_coverClosed 𝒥)]
  have hc := (X.factors_coverClosed _).mp (X.joinMap_coverClosed 𝒥) (𝟙 T) c
  simp only [Category.id_comp] at hc
  apply hc
  intro S d p hp
  have h1 := Ideal.mem_lowerImage_of_mem X.unitHom hp
  have h2 := Ideal.mem_lowerImage_of_mem X.dcIncl h1
  have hK : (p ≫ X.unitHom.arrow) ≫ X.dcIncl.arrow = p ≫ X.unitMap := by
    rw [dcIncl_arrow, Category.assoc, unitHom_arrow]
  rw [hK] at h2
  have h3 := X.mem_joinMap_of h2 (X.mem_unitMap p)
  simpa only [𝒥, Category.assoc] using h3

/-! ## Ideals cofinal in `D_C(P)` -/

/-- The members of an ideal of lower subsets that lie in `D_C(P)`. -/
def dcFamily (𝒥 : Γ ⟶ (Ideal.obj (Lower.obj X.base)).carrier) :
    Subobject (X.dcCat.carrier ⊗ Γ) :=
  pull (lift (fst _ _ ≫ X.dc.arrow) (snd _ _ ≫ 𝒥)) (Ideal.family (Lower.obj X.base))

theorem holds_dcFamily (𝒥 : Γ ⟶ (Ideal.obj (Lower.obj X.base)).carrier)
    (k : Δ ⟶ X.dcCat.carrier) (j : Δ ⟶ Γ) :
    Family.Holds (X.dcFamily 𝒥) k j ↔
      Ideal.Mem (Lower.obj X.base) (k ≫ X.dc.arrow) (j ≫ 𝒥) := by
  change (X.dcFamily 𝒥).Factors (lift k j) ↔ _
  simp only [dcFamily, holds_pull, comp_lift, lift_fst_assoc, lift_snd_assoc]

theorem dcFamily_isIdeal {𝒥 : Γ ⟶ (Ideal.obj (Lower.obj X.base)).carrier}
    (h : X.IsCofinal 𝒥 (fun _ _ K => X.dc.Factors K)) :
    Ideal.IsIdeal X.dcCat (X.dcFamily 𝒥) where
  lower := by
    intro T j a b hab hb
    rw [holds_dcFamily] at hb ⊢
    exact Ideal.lower _ ((OmegaCat.induced_relates ..).mp hab) hb
  inhabited := by
    intro T j
    refine (Ideal.inhabited _ (j ≫ 𝒥)).bind fun S e ⟨K, hK⟩ => ?_
    refine (h (e ≫ j) K (by simpa only [Category.assoc] using hK)).map
      fun V d ⟨K', hK', hdc, _⟩ => ⟨X.dc.factorThru K' hdc, ?_⟩
    rw [holds_dcFamily, Subobject.factorThru_arrow]
    simpa only [Category.assoc] using hK'
  directed := by
    intro T j a b ha hb
    rw [holds_dcFamily] at ha hb
    refine (Ideal.directed _ ha hb).bind fun S e ⟨K, hK, haK, hbK⟩ => ?_
    refine (h (e ≫ j) K (by simpa only [Category.assoc] using hK)).map
      fun V d ⟨K', hK', hdc, hle⟩ => ⟨X.dc.factorThru K' hdc, ?_, ?_, ?_⟩
    · rw [holds_dcFamily, Subobject.factorThru_arrow]
      simpa only [Category.assoc] using hK'
    · apply (OmegaCat.induced_relates ..).mpr
      rw [Subobject.factorThru_arrow]
      have h' := (Lower.obj X.base).trans ((Lower.obj X.base).reindex d haK) hle
      simpa only [Category.assoc] using h'
    · apply (OmegaCat.induced_relates ..).mpr
      rw [Subobject.factorThru_arrow]
      have h' := (Lower.obj X.base).trans ((Lower.obj X.base).reindex d hbK) hle
      simpa only [Category.assoc] using h'

/-- An ideal of lower subsets, cofinal in `D_C(P)`, as an ideal of `D_C(P)`. -/
def dcIdeal {𝒥 : Γ ⟶ (Ideal.obj (Lower.obj X.base)).carrier}
    (h : X.IsCofinal 𝒥 (fun _ _ K => X.dc.Factors K)) : Γ ⟶ (Ideal.obj X.dcCat).carrier :=
  Ideal.encode X.dcCat (X.dcFamily 𝒥) (X.dcFamily_isIdeal h)

theorem mem_dcIdeal {𝒥 : Γ ⟶ (Ideal.obj (Lower.obj X.base)).carrier}
    (h : X.IsCofinal 𝒥 (fun _ _ K => X.dc.Factors K)) (k : Δ ⟶ X.dcCat.carrier) (e : Δ ⟶ Γ) :
    Ideal.Mem X.dcCat k (e ≫ X.dcIdeal h) ↔
      Ideal.Mem (Lower.obj X.base) (k ≫ X.dc.arrow) (e ≫ 𝒥) := by
  rw [dcIdeal, Ideal.mem_encode, holds_dcFamily]

/-- Its lower image recovers the original ideal. -/
theorem dcIdeal_lowerImage {𝒥 : Γ ⟶ (Ideal.obj (Lower.obj X.base)).carrier}
    (h : X.IsCofinal 𝒥 (fun _ _ K => X.dc.Factors K)) :
    X.dcIdeal h ≫ (Ideal.completionFunctor.map X.dcIncl).arrow = 𝒥 := by
  apply Ideal.ext
  intro T e K
  rw [← Category.assoc, Ideal.mem_lowerImage]
  constructor
  · rintro ⟨S, d, hd, k, hk, hle⟩
    have hk' : Ideal.Mem X.dcCat k ((d ≫ e) ≫ X.dcIdeal h) := by
      simpa only [Category.assoc] using hk
    rw [mem_dcIdeal] at hk'
    have hdK := Ideal.lower _ hle hk'
    apply Ideal.mem_reflect _ d
    simpa only [Category.assoc] using hdK
  · intro hK
    refine (h e K hK).map fun S d ⟨K', hK', hdc, hle⟩ => ⟨X.dc.factorThru K' hdc, ?_, ?_⟩
    · rw [← Category.assoc, mem_dcIdeal, Subobject.factorThru_arrow]
      simpa only [Category.assoc] using hK'
    · rw [dcIncl_arrow, Subobject.factorThru_arrow]
      exact hle

/-- The join in `Λ_C(P)` of an ideal cofinal in `D_C(P)` is its supremum in `D_C(P)`. -/
theorem joinMap_dcIdeal {𝒥 : Γ ⟶ (Ideal.obj (Lower.obj X.base)).carrier}
    (h : X.IsCofinal 𝒥 (fun _ _ K => X.dc.Factors K)) :
    𝒥 ≫ X.joinMap = X.dcIdeal h ≫ X.dcSup.arrow ≫ X.dc.arrow := by
  rw [dcSup_arrow, ← Category.assoc, dcIdeal_lowerImage]

end CoverPresentation

end EffectiveDomainTheory
