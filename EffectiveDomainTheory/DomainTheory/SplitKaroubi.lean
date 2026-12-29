import EffectiveDomainTheory.DomainTheory.SplitAlgebras
import Mathlib.CategoryTheory.Monad.Kleisli
import Mathlib.CategoryTheory.Idempotents.Karoubi
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Split algebras as the idempotent completion of Kleisli arrows (Proposition 11.2)

A Kleisli arrow `P → D Q` extends to the algebra map `μ_Q ∘ D f` between free algebras,
and restriction to principal ideals inverts the extension: the Kleisli category embeds
fully faithfully, and locally ordered, in the algebras. An idempotent algebra
endomorphism splits by its fixed subobject, which is closed under the selected suprema
because the endomorphism preserves them. Splitting the idempotents of the Kleisli
category gives exactly the split algebras: `Spl(AΣ) ≃ Kar Kl(JΣ)`.

The arguments are those of Definition 9.5 and Theorem 9.6, for the restricted monad.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v

namespace EffectiveDomainTheory.IdealSubmonad

open CategoryTheory CategoryTheory.Limits CategoryTheory.Idempotents
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω : C} {ρ : SubobjectRepresentableBy Ω}
variable (D : IdealSubmonad ρ) {P Q R : OmegaCat ρ}

/-! ## Kleisli extension -/

/-- The Kleisli extension `f^♯ = μ_Q ∘ D f`. -/
abbrev extend (f : P ⟶ D.obj Q) : D.obj P ⟶ D.obj Q := D.map f ≫ D.mult Q

theorem unit_extend (f : P ⟶ D.obj Q) : D.unit P ≫ D.extend f = f := by
  have hn : D.unit P ≫ D.map f = f ≫ D.unit (D.obj Q) := (D.monad.η.naturality f).symm
  have hl : D.unit (D.obj Q) ≫ D.mult Q = 𝟙 _ := D.monad.left_unit Q
  rw [extend, ← Category.assoc, hn, Category.assoc, hl, Category.comp_id]

theorem extend_unit (P : OmegaCat ρ) : D.extend (D.unit P) = 𝟙 (D.obj P) :=
  D.monad.right_unit P

theorem extend_assoc (f : P ⟶ D.obj Q) (g : Q ⟶ D.obj R) :
    D.extend (f ≫ D.extend g) = D.extend f ≫ D.extend g := by
  have ha : D.map (D.mult R) ≫ D.mult R = D.mult (D.obj R) ≫ D.mult R := D.monad.assoc R
  have hn : D.map (D.map g) ≫ D.mult (D.obj R) = D.mult Q ≫ D.map g :=
    D.monad.μ.naturality g
  simp only [extend, D.map_comp, Category.assoc]
  rw [ha, ← Category.assoc (D.map (D.map g)), hn, Category.assoc]

theorem extend_mono {f g : P ⟶ D.obj Q} (h : f ≤ g) : D.extend f ≤ D.extend g :=
  OmegaFunctor.comp_mono (D.map_monotone h) (le_rfl (a := D.mult Q))

/-- The extension of a Kleisli arrow, as an algebra map between free algebras. -/
def extendFree (f : P ⟶ D.obj Q) : D.monad.free.obj P ⟶ D.monad.free.obj Q where
  f := D.extend f
  h := by
    change D.map (D.map f ≫ D.mult Q) ≫ D.mult Q = D.mult P ≫ D.map f ≫ D.mult Q
    have ha : D.map (D.mult Q) ≫ D.mult Q = D.mult (D.obj Q) ≫ D.mult Q := D.monad.assoc Q
    have hn : D.map (D.map f) ≫ D.mult (D.obj Q) = D.mult P ≫ D.map f :=
      D.monad.μ.naturality f
    rw [D.map_comp, Category.assoc, ha, ← Category.assoc (D.map (D.map f)), hn,
      Category.assoc]

@[simp] theorem extendFree_f (f : P ⟶ D.obj Q) : (D.extendFree f).f = D.extend f := rfl

/-! ## The Kleisli category embeds in the free algebras -/

/-- `Kl(D)`. -/
abbrev KleisliCategory := Kleisli D.monad

theorem kleisli_comp {A B E : D.KleisliCategory} (f : A ⟶ B) (g : B ⟶ E) :
    (f ≫ g).of = f.of ≫ D.extend g.of := rfl

def kleisliToFree : D.KleisliCategory ⥤ D.Algebra where
  obj A := D.monad.free.obj A.of
  map f := D.extendFree f.of
  map_id A := by
    apply Monad.Algebra.Hom.ext
    exact D.extend_unit A.of
  map_comp f g := by
    apply Monad.Algebra.Hom.ext
    exact D.extend_assoc f.of g.of

theorem extend_restrict (g : D.monad.free.obj P ⟶ D.monad.free.obj Q) :
    D.extend (D.unit P ≫ g.f) = g.f := by
  have hg : D.map g.f ≫ D.mult Q = D.mult P ≫ g.f := g.h
  have hr : D.map (D.unit P) ≫ D.mult P = 𝟙 _ := D.monad.right_unit P
  rw [extend, D.map_comp, Category.assoc, hg, ← Category.assoc, hr, Category.id_comp]

/-- Restriction to principal ideals inverts extension. -/
def kleisliToFree_fullyFaithful : D.kleisliToFree.FullyFaithful where
  preimage g := ⟨D.unit _ ≫ g.f⟩
  map_preimage g := Monad.Algebra.Hom.ext (D.extend_restrict g)
  preimage_map f := Kleisli.hom_ext (D.unit_extend f.of)

instance {A B : D.KleisliCategory} : Preorder (A ⟶ B) where
  le f g := f.of ≤ g.of
  le_refl f := le_rfl (a := f.of)
  le_trans _ _ _ h k := le_trans h k

/-- The embedding is locally an order isomorphism. -/
theorem kleisliToFree_order {A B : D.KleisliCategory} (f g : A ⟶ B) :
    D.kleisliToFree.map f ≤ D.kleisliToFree.map g ↔ f ≤ g := by
  change D.extend f.of ≤ D.extend g.of ↔ f.of ≤ g.of
  refine ⟨fun h => ?_, D.extend_mono⟩
  have h' := OmegaFunctor.comp_mono (le_rfl (a := D.unit A.of)) h
  change D.unit A.of ≫ D.extend f.of ≤ D.unit A.of ≫ D.extend g.of at h'
  rwa [D.unit_extend, D.unit_extend] at h'

/-! ## Splitting idempotent algebra maps by their fixed subobject -/

structure AlgebraSplitting {X : D.Algebra} (e : X ⟶ X) where
  obj : D.Algebra
  inclusion : obj ⟶ X
  project : X ⟶ obj
  split : inclusion ≫ project = 𝟙 obj
  idempotent : project ≫ inclusion = e

attribute [reassoc] AlgebraSplitting.split AlgebraSplitting.idempotent

/-- The fixed subobject inherits its Ω-hom matrix; its supremum is the included supremum
followed by the projection of the idempotent. -/
def splitFixed {X : D.Algebra} (e : X ⟶ X) (he : e ≫ e = e) : D.AlgebraSplitting e := by
  let F := equalizerSubobject e.f.arrow (𝟙 X.A.carrier)
  let E := X.A.induced F.arrow
  let j : E ⟶ X.A := X.A.inductionMap F.arrow
  have he' : e.f.arrow ≫ e.f.arrow = e.f.arrow := by
    simpa only [Monad.Algebra.comp_f, OmegaFunctor.arrow_comp] using
      congrArg (fun a : X ⟶ X => a.f.arrow) he
  have hf : F.Factors e.f.arrow := by
    change (equalizerSubobject e.f.arrow (𝟙 X.A.carrier)).Factors e.f.arrow
    rw [equalizerSubobject_factors_iff, Category.comp_id]
    exact he'
  let q0 := F.factorThru e.f.arrow hf
  have hq : q0 ≫ F.arrow = e.f.arrow := Subobject.factorThru_arrow _ _ _
  let q : X.A ⟶ E := OmegaFunctor.ofArrow q0 (by
    intro T x y h
    apply (OmegaCat.induced_relates ..).mpr
    simpa only [Category.assoc, hq] using e.f.map_rel h)
  have hqe : q ≫ j = e.f := OmegaFunctor.ext hq
  have hfixed : F.arrow ≫ e.f.arrow = F.arrow := by
    have hs : F.Factors F.arrow := Subobject.factors_self F
    change (equalizerSubobject e.f.arrow (𝟙 X.A.carrier)).Factors F.arrow at hs
    rwa [equalizerSubobject_factors_iff, Category.comp_id] at hs
  have hje : j ≫ e.f = j := OmegaFunctor.ext hfixed
  have hjq : j ≫ q = 𝟙 E := by
    apply OmegaFunctor.ext
    apply (cancel_mono F.arrow).mp
    change (F.arrow ≫ q0) ≫ F.arrow = (𝟙 _) ≫ F.arrow
    rw [Category.assoc, hq, hfixed, Category.id_comp]
  let a : D.obj E ⟶ E := D.map j ≫ X.a ≫ q
  have hXu : D.unit X.A ≫ X.a = 𝟙 X.A := X.unit
  have ha : D.unit E ≫ a = 𝟙 E := by
    have nat : j ≫ D.unit X.A = D.unit E ≫ D.map j := D.monad.η.naturality j
    change D.unit E ≫ D.map j ≫ X.a ≫ q = 𝟙 E
    rw [← Category.assoc, ← nat, Category.assoc, ← Category.assoc (D.unit X.A), hXu,
      Category.id_comp, hjq]
  let S := D.algebraOfSup a (D.retract_unit_recognition a ha).1
    (D.retract_unit_recognition a ha).2
  have heh : D.map e.f ≫ X.a = X.a ≫ e.f := e.h
  have hj : D.map j ≫ X.a = a ≫ j := by
    have hm : D.map j ≫ D.map e.f = D.map j := by
      rw [← D.map_comp, hje]
    change D.map j ≫ X.a = (D.map j ≫ X.a ≫ q) ≫ j
    rw [Category.assoc, Category.assoc, hqe, ← heh, ← Category.assoc, hm]
  have hq' : D.map q ≫ a = X.a ≫ q := by
    have hm : D.map q ≫ D.map j = D.map e.f := by
      rw [← D.map_comp, hqe]
    have heq : e.f ≫ q = q := by rw [← hqe, Category.assoc, hjq, Category.comp_id]
    change D.map q ≫ D.map j ≫ X.a ≫ q = X.a ≫ q
    rw [← Category.assoc (D.map q), hm, ← Category.assoc (D.map e.f), heh, Category.assoc, heq]
  exact ⟨S, ⟨j, hj⟩, ⟨q, hq'⟩, Monad.Algebra.Hom.ext hjq, Monad.Algebra.Hom.ext hqe⟩

instance : IsIdempotentComplete D.Algebra where
  idempotents_split _ e he :=
    let s := D.splitFixed e he
    ⟨s.obj, s.inclusion, s.project, s.split, s.idempotent⟩

/-! ## `Spl ≃ Kar Kl` -/

/-- `Spl(AΣ)`: the split algebras, a full subcategory of the algebras. -/
abbrev SplitCategory := ObjectProperty.FullSubcategory (fun X : D.Algebra => D.IsSplit X)

/-- `Kar Kl(D)`. -/
abbrev KaroubiKleisli := Karoubi D.KleisliCategory

private def splitKar (A : D.KaroubiKleisli) : D.AlgebraSplitting (D.kleisliToFree.map A.p) :=
  D.splitFixed (D.kleisliToFree.map A.p) (by rw [← CategoryTheory.Functor.map_comp, A.idem])

private theorem absorb_left {A B : D.KaroubiKleisli} (f : A ⟶ B) :
    (D.splitKar A).project ≫ (D.splitKar A).inclusion ≫ D.kleisliToFree.map f.f =
      D.kleisliToFree.map f.f := by
  rw [← Category.assoc, (D.splitKar A).idempotent, ← CategoryTheory.Functor.map_comp,
    Karoubi.p_comp]

private theorem absorb_right {A B : D.KaroubiKleisli} (f : A ⟶ B) :
    D.kleisliToFree.map f.f ≫ ((D.splitKar B).project ≫ (D.splitKar B).inclusion) =
      D.kleisliToFree.map f.f := by
  rw [(D.splitKar B).idempotent, ← CategoryTheory.Functor.map_comp, Karoubi.comp_p]

private theorem absorb_left_assoc {A B : D.KaroubiKleisli} (f : A ⟶ B) {Z : D.Algebra}
    (h : D.kleisliToFree.obj B.X ⟶ Z) :
    (D.splitKar A).project ≫ (D.splitKar A).inclusion ≫ D.kleisliToFree.map f.f ≫ h =
      D.kleisliToFree.map f.f ≫ h := by
  rw [← Category.assoc (D.splitKar A).inclusion, ← Category.assoc, absorb_left]

private theorem transport_forward {A B : D.KaroubiKleisli} (f : A ⟶ B) :
    (D.splitKar A).project ≫
      ((D.splitKar A).inclusion ≫ D.kleisliToFree.map f.f ≫ (D.splitKar B).project) ≫
      (D.splitKar B).inclusion = D.kleisliToFree.map f.f := by
  calc
    _ = (D.splitKar A).project ≫ (D.splitKar A).inclusion ≫
        (D.kleisliToFree.map f.f ≫ ((D.splitKar B).project ≫ (D.splitKar B).inclusion)) := by
      simp only [Category.assoc]
    _ = _ := by rw [absorb_right, absorb_left]

private theorem split_id {X : D.Algebra} {r : X ⟶ X} (s : D.AlgebraSplitting r) :
    s.inclusion ≫ r ≫ s.project = 𝟙 s.obj := by
  calc
    _ = s.inclusion ≫ (s.project ≫ s.inclusion) ≫ s.project :=
      congrArg (fun u => s.inclusion ≫ u ≫ s.project) s.idempotent.symm
    _ = _ := by simp only [Category.assoc, s.split_assoc, s.split]

private theorem compatible {X Y : D.Algebra} {r : X ⟶ X} {q : Y ⟶ Y}
    (s : D.AlgebraSplitting r) (t : D.AlgebraSplitting q) (g : s.obj ⟶ t.obj) :
    r ≫ (s.project ≫ g ≫ t.inclusion) ≫ q = s.project ≫ g ≫ t.inclusion := by
  calc
    _ = (s.project ≫ s.inclusion) ≫ (s.project ≫ g ≫ t.inclusion) ≫
        (t.project ≫ t.inclusion) :=
      congrArg₂ (fun a b => a ≫ (s.project ≫ g ≫ t.inclusion) ≫ b) s.idempotent.symm
        t.idempotent.symm
    _ = _ := by simp only [Category.assoc, s.split_assoc, t.split_assoc]

private theorem transport_back {X Y : D.Algebra} {r : X ⟶ X} {q : Y ⟶ Y}
    (s : D.AlgebraSplitting r) (t : D.AlgebraSplitting q) (g : s.obj ⟶ t.obj) :
    s.inclusion ≫ (s.project ≫ g ≫ t.inclusion) ≫ t.project = g := by
  calc
    _ = (s.inclusion ≫ s.project) ≫ g ≫ (t.inclusion ≫ t.project) := by
      simp only [Category.assoc]
    _ = _ := by simp only [s.split, t.split, Category.id_comp, Category.comp_id]

/-- Splitting the idempotents of the Kleisli category produces split algebras. -/
abbrev karoubiToSplit : D.KaroubiKleisli ⥤ D.SplitCategory where
  obj A := ⟨(D.splitKar A).obj,
    D.isSplit_of_free_retract _ (D.splitKar A).inclusion (D.splitKar A).project
      (D.splitKar A).split⟩
  map f := ObjectProperty.homMk
    ((D.splitKar _).inclusion ≫ D.kleisliToFree.map f.f ≫ (D.splitKar _).project)
  map_id A := by
    apply ObjectProperty.hom_ext
    change (D.splitKar A).inclusion ≫ D.kleisliToFree.map A.p ≫ (D.splitKar A).project = 𝟙 _
    exact D.split_id (D.splitKar A)
  map_comp f g := by
    apply ObjectProperty.hom_ext
    change (D.splitKar _).inclusion ≫ D.kleisliToFree.map (f.f ≫ g.f) ≫
        (D.splitKar _).project =
      ((D.splitKar _).inclusion ≫ D.kleisliToFree.map f.f ≫ (D.splitKar _).project) ≫
        (D.splitKar _).inclusion ≫ D.kleisliToFree.map g.f ≫ (D.splitKar _).project
    simp only [CategoryTheory.Functor.map_comp, Category.assoc, D.absorb_left_assoc g]

private def unsplitMap {A B : D.KaroubiKleisli}
    (g : D.karoubiToSplit.obj A ⟶ D.karoubiToSplit.obj B) : A ⟶ B where
  f := D.kleisliToFree_fullyFaithful.preimage
    ((D.splitKar A).project ≫ g.hom ≫ (D.splitKar B).inclusion)
  comm := by
    apply D.kleisliToFree_fullyFaithful.map_injective
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
      D.kleisliToFree_fullyFaithful.map_preimage]
    exact D.compatible (D.splitKar A) (D.splitKar B) g.hom

def karoubiToSplit_fullyFaithful : D.karoubiToSplit.FullyFaithful where
  preimage := D.unsplitMap
  map_preimage g := by
    apply ObjectProperty.hom_ext
    change (D.splitKar _).inclusion ≫ D.kleisliToFree.map (D.unsplitMap g).f ≫
      (D.splitKar _).project = g.hom
    rw [unsplitMap, D.kleisliToFree_fullyFaithful.map_preimage]
    exact D.transport_back _ _ g.hom
  preimage_map f := by
    apply Karoubi.Hom.ext
    apply D.kleisliToFree_fullyFaithful.map_injective
    rw [unsplitMap, D.kleisliToFree_fullyFaithful.map_preimage]
    change (D.splitKar _).project ≫
      ((D.splitKar _).inclusion ≫ D.kleisliToFree.map f.f ≫ (D.splitKar _).project) ≫
      (D.splitKar _).inclusion = D.kleisliToFree.map f.f
    exact D.transport_forward f

instance : D.karoubiToSplit.EssSurj where
  mem_essImage X := by
    obtain ⟨t, ht⟩ := X.property
    let P := Kleisli.mk D.monad X.obj.A
    let j := t
    let q := D.supremum X.obj
    have h : j ≫ q = 𝟙 X.obj := Monad.Algebra.Hom.ext ht
    let e : D.kleisliToFree.obj P ⟶ D.kleisliToFree.obj P := q ≫ j
    let r := D.kleisliToFree_fullyFaithful.preimage e
    have hr : D.kleisliToFree.map r = q ≫ j := D.kleisliToFree_fullyFaithful.map_preimage e
    have ir : r ≫ r = r := by
      apply D.kleisliToFree_fullyFaithful.map_injective
      rw [CategoryTheory.Functor.map_comp, hr, Category.assoc, ← Category.assoc j, h,
        Category.id_comp]
    let A : D.KaroubiKleisli := ⟨P, r, ir⟩
    let S := D.splitKar A
    have hqj : q ≫ j = D.kleisliToFree.map A.p := hr.symm
    have hsj : S.project ≫ S.inclusion = q ≫ j := S.idempotent.trans hqj.symm
    let i : S.obj ≅ X.obj :=
      { hom := S.inclusion ≫ q
        inv := j ≫ S.project
        hom_inv_id := by
          calc
            _ = S.inclusion ≫ (q ≫ j) ≫ S.project := by simp only [Category.assoc]
            _ = S.inclusion ≫ D.kleisliToFree.map A.p ≫ S.project :=
              congrArg (fun u => S.inclusion ≫ u ≫ S.project) hqj
            _ = _ := D.split_id S
        inv_hom_id := by
          calc
            _ = j ≫ (S.project ≫ S.inclusion) ≫ q := by simp only [Category.assoc]
            _ = j ≫ (q ≫ j) ≫ q := congrArg (fun u => j ≫ u ≫ q) hsj
            _ = (j ≫ q) ≫ (j ≫ q) := by simp only [Category.assoc]
            _ = _ := by simp only [h, Category.id_comp] }
    exact ⟨A, ⟨ObjectProperty.isoMk _ (X := D.karoubiToSplit.obj A) (Y := X) i⟩⟩

/-- Proposition 11.2: `Spl(AΣ) ≃ Kar Kl(JΣ)`, with the actual arrows transported between
splittings. -/
def splitCompletionEquiv : D.KaroubiKleisli ≌ D.SplitCategory := by
  letI : D.karoubiToSplit.IsEquivalence :=
    ⟨D.karoubiToSplit_fullyFaithful.faithful, D.karoubiToSplit_fullyFaithful.full,
      inferInstance⟩
  exact D.karoubiToSplit.asEquivalence

instance {A B : D.KaroubiKleisli} : Preorder (A ⟶ B) where
  le f g := f.f ≤ g.f
  le_refl f := le_rfl (a := f.f)
  le_trans _ _ _ h k := le_trans h k

instance {A B : D.SplitCategory} : Preorder (A ⟶ B) where
  le f g := f.hom ≤ g.hom
  le_refl f := le_rfl (a := f.hom)
  le_trans _ _ _ h k := le_trans h k

private theorem algebraCompMono {X Y Z : D.Algebra} {f f' : X ⟶ Y} {g g' : Y ⟶ Z}
    (hf : f ≤ f') (hg : g ≤ g') : f ≫ g ≤ f' ≫ g' :=
  OmegaFunctor.comp_mono hf hg

/-- The equivalence is locally ordered. -/
theorem karoubiToSplit_order {A B : D.KaroubiKleisli} (f g : A ⟶ B) :
    D.karoubiToSplit.map f ≤ D.karoubiToSplit.map g ↔ f ≤ g := by
  constructor
  · intro h
    apply (D.kleisliToFree_order f.f g.f).mp
    change (D.splitKar A).inclusion ≫ D.kleisliToFree.map f.f ≫ (D.splitKar B).project ≤
      (D.splitKar A).inclusion ≫ D.kleisliToFree.map g.f ≫ (D.splitKar B).project at h
    have hh := D.algebraCompMono (le_rfl (a := (D.splitKar A).project))
      (D.algebraCompMono h (le_rfl (a := (D.splitKar B).inclusion)))
    change (D.splitKar A).project ≫
        ((D.splitKar A).inclusion ≫ D.kleisliToFree.map f.f ≫ (D.splitKar B).project) ≫
        (D.splitKar B).inclusion ≤
      (D.splitKar A).project ≫
        ((D.splitKar A).inclusion ≫ D.kleisliToFree.map g.f ≫ (D.splitKar B).project) ≫
        (D.splitKar B).inclusion at hh
    rwa [D.transport_forward, D.transport_forward] at hh
  · intro h
    have hm := (D.kleisliToFree_order f.f g.f).mpr h
    exact D.algebraCompMono (le_rfl (a := (D.splitKar A).inclusion))
      (D.algebraCompMono hm (le_rfl (a := (D.splitKar B).project)))

end EffectiveDomainTheory.IdealSubmonad
