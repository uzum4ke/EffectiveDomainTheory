import EffectiveDomainTheory.PartialFunctions.Guarded.StagedMonad
import EffectiveDomainTheory.PartialFunctions.Guarded.StagedShift
import EffectiveDomainTheory.PartialFunctions.Guarded.StagedProducts
import EffectiveDomainTheory.PartialFunctions.Guarded.GuardedRecursion

/-!
# The algebras of `J^st` (Lemma 34.20)

* **The algebras of `J^st` are the diagrams of `J`-algebras with algebra morphisms as
  restrictions** (`StagedAlgebraCat.equivalence`), over the diagram that carries them.
* **Guarded solutions of stagewise algebra morphisms are stagewise algebra morphisms**
  (`StagedAlgebra.isAlgebraHom_sharp`). For the order, one solves the recurrence in the order of the
  target. For the suprema, `a_Z ≫ h♯` and `J^st(h♯) ≫ a_A` satisfy the same recurrence.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open IndexedLogic InternalLogic Slice InverseDiagram

namespace MonadLift

universe w₁ w₂ w₃ w₄

variable {𝒜 : Type w₁} [Category.{w₂} 𝒜] {ℬ : Type w₃} [Category.{w₄} ℬ]
variable {Φ : 𝒜 ⥤ ℬ} {T : Monad ℬ} (L : MonadLift Φ T) [Φ.Faithful]

/-- The algebra underlying `algebraOf` is the given one. -/
def algebraObjOf {P : 𝒜} {X : T.Algebra} (θ : Φ.obj P ≅ X.A) (a : L.obj P ⟶ P)
    (ha : Φ.map a = (L.iso P).hom ≫ T.map θ.hom ≫ X.a ≫ θ.inv) :
    L.algebraObj (L.algebraOf θ a ha) ≅ X :=
  Monad.Algebra.isoMk θ (by
    change T.map θ.hom ≫ X.a = ((L.iso P).inv ≫ Φ.map a) ≫ θ.hom
    rw [ha]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id])

/-- An algebra of the lifted monad is determined by its underlying `T`-algebra. -/
def isoOfAlgebraObj {X Y : L.monad.Algebra} (θ : X.A ≅ Y.A) (k : L.algebraObj X ⟶ L.algebraObj Y)
    (hk : Φ.map θ.hom = k.f) : X ≅ Y :=
  Monad.Algebra.isoMk θ (L.algebraHomOf θ.hom k hk).h

end MonadLift

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] [∀ S : C, MonoidalClosed (Over S)]
variable {Ω : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}
variable {S T X : C} {𝒩 : NumeralObject C}

namespace StagedAlgebra

variable {A B : InverseDiagram 𝒩 X} (𝔸 : StagedAlgebra ρ σ A) (𝔹 : StagedAlgebra ρ σ B)

/-! ## The algebra of `J^st` of a staged algebra -/

theorem monotoneRes : MonotoneRes (Q := 𝔸.algebra.A) 𝔸.iso :=
  fun _ _ _ _ _ _ _ h h' hx => 𝔸.mono h h' hx

/-- The diagram of posets of a staged algebra. -/
def poset : OmegaCat (truthRepresentation X 𝒩 ρ) := ofFibres 𝔸.monotoneRes

@[simp] theorem poset_carrier : 𝔸.poset.carrier = A := rfl

/-- Its stages are those of the algebra. -/
def posetIso : fibres 𝔸.poset ≅ 𝔸.algebra.A := fibresOfFibres 𝔸.monotoneRes

theorem below_poset {W : Over (𝒩.N ⊗ X)} (a b : W ⟶ family A) :
    Below 𝔸.poset a.left b.left ↔ 𝔸.algebra.A.relates (a ≫ 𝔸.iso.inv) (b ≫ 𝔸.iso.inv) :=
  below_ofFibres 𝔸.monotoneRes a b

/-- The order on elements over a diagram, in the order of the stages. -/
theorem poset_relates_iff {D : InverseDiagram 𝒩 X} (x y : D ⟶ A) :
    𝔸.poset.relates x y ↔
      𝔸.algebra.A.relates (familyMap x ≫ 𝔸.iso.inv) (familyMap y ≫ 𝔸.iso.inv) :=
  (below_iff (P := 𝔸.poset) x y).trans (𝔸.below_poset (familyMap x) (familyMap y))

/-- The suprema of the selected ideals, on the family of posets. -/
def supMap : (JSigma ρ σ (𝒩.N ⊗ X)).obj (fibres 𝔸.poset) ⟶ fibres 𝔸.poset :=
  (JSigma ρ σ (𝒩.N ⊗ X)).map 𝔸.posetIso.hom ≫ 𝔸.algebra.a ≫ 𝔸.posetIso.inv

/-- The supremum of `I` lies below `z` exactly when all members of `I` do. -/
theorem supMap_le {W : Over (𝒩.N ⊗ X)} (I : W ⟶ idealFamily σ 𝔸.poset) (z : W ⟶ family A) :
    𝔸.algebra.A.relates ((I ≫ ((JSigma ρ σ (𝒩.N ⊗ X)).map 𝔸.posetIso.hom).arrow) ≫
        𝔸.algebra.a.arrow) (z ≫ 𝔸.iso.inv) ↔
      ∀ ⦃V : Over (𝒩.N ⊗ X)⦄ (e : V ⟶ W) (p : V ⟶ family A),
        (JSigma ρ σ (𝒩.N ⊗ X)).Mem (fibres 𝔸.poset) p (e ≫ I) →
          𝔸.algebra.A.relates (p ≫ 𝔸.iso.inv) (e ≫ z ≫ 𝔸.iso.inv) := by
  rw [(JSigma ρ σ _).algebra_sup_le]
  constructor
  · intro h V e p hp
    refine h e (p ≫ 𝔸.iso.inv) ?_
    rw [← Category.assoc]
    exact (JSigma ρ σ _).mem_map_of_mem 𝔸.posetIso.hom hp
  · intro h V e p hp
    rw [← Category.assoc, (JSigma ρ σ _).mem_map] at hp
    obtain ⟨U, d, hd, q, hq, hle⟩ := hp
    refine 𝔸.algebra.A.reflect d (𝔸.algebra.A.trans hle ?_)
    have k := h (d ≫ e) q (by rw [Category.assoc]; exact hq)
    rwa [Category.assoc] at k

/-- **The suprema commute with restriction**: they are a morphism of diagrams. -/
theorem supMap_res {I I' : T ⟶ (idealFamily σ 𝔸.poset).left} {m : T ⟶ 𝒩.N}
    (h : IdealRes I m I') : A.Res (I ≫ 𝔸.supMap.arrow.left) m (I' ≫ 𝔸.supMap.arrow.left) := by
  let W₁ : Over (𝒩.N ⊗ X) := Over.mk (I ≫ (idealFamily σ 𝔸.poset).hom)
  let W₂ : Over (𝒩.N ⊗ X) := Over.mk (I' ≫ (idealFamily σ 𝔸.poset).hom)
  let J₁ : W₁ ⟶ idealFamily σ 𝔸.poset := Slice.over I
  let J₂ : W₂ ⟶ idealFamily σ 𝔸.poset := Slice.over I'
  let x : W₁ ⟶ 𝔸.algebra.A.carrier :=
    (J₁ ≫ ((JSigma ρ σ (𝒩.N ⊗ X)).map 𝔸.posetIso.hom).arrow) ≫ 𝔸.algebra.a.arrow
  let x' : W₂ ⟶ 𝔸.algebra.A.carrier :=
    (J₂ ≫ ((JSigma ρ σ (𝒩.N ⊗ X)).map 𝔸.posetIso.hom).arrow) ≫ 𝔸.algebra.a.arrow
  have hm : W₂.hom ≫ fst _ _ = m := (Category.assoc _ _ _).trans h.stage
  have hs : W₁.hom ≫ fst _ _ = I ≫ idealStage σ 𝔸.poset := Category.assoc _ _ _
  have hs' : 𝟙 T ≫ W₁.hom ≫ fst _ _ = I ≫ idealStage σ 𝔸.poset := (Category.id_comp _).trans hs
  obtain ⟨y, hy⟩ := exists_restr (A := A) (i := 𝔸.iso) (W₂ := W₂) x (𝟙 T)
    ((congrArg₂ (fun j k => 𝒩.le.Factors (lift j k)) hm hs').mpr h.le)
    ((Category.id_comp _).trans ((Category.assoc _ _ _).trans
      (h.base.symm.trans (Category.assoc _ _ _).symm)))
  have key : y = x' := by
    refine (JSigma ρ σ _).algebra_separated 𝔸.algebra ?_ ?_
    · refine 𝔸.sup_image 𝔸.posetIso.hom hy fun V e V' d c' p q hc hp hpq => ?_
      have hc' : c' ≫ d.left = e.left := hc.trans (Category.comp_id _)
      have hp' : InIdeal (P := 𝔸.poset) (c' ≫ p.left) (e.left ≫ I) := by
        have k := ((inIdeal_iff (P := 𝔸.poset) p (d ≫ J₁)).mpr hp).comp c'
        have e₁ : c' ≫ (d ≫ J₁).left = e.left ≫ I := by
          rw [← hc', Category.assoc]
          rfl
        rwa [e₁] at k
      have hq' : A.Res (c' ≫ p.left) (e.left ≫ m) (q ≫ 𝔸.iso.hom).left := by
        have k := hpq
        unfold Restr at k
        rw [Category.assoc p] at k
        have e₁ : p ≫ 𝔸.posetIso.hom.arrow ≫ 𝔸.iso.hom = p := by
          change p ≫ 𝔸.iso.inv ≫ 𝔸.iso.hom = p
          rw [Iso.inv_hom_id, Category.comp_id]
        have e₂ : V.hom ≫ fst _ _ = e.left ≫ m := by
          rw [← hm, ← Category.assoc, Over.w e]
        rwa [e₁, e₂] at k
      have k := (inIdeal_iff (P := 𝔸.poset) (q ≫ 𝔸.iso.hom) (e ≫ J₂)).mp (h.sub e.left _ _ hp' hq')
      have k' := (JSigma ρ σ _).le_sup 𝔸.algebra
        ((JSigma ρ σ _).mem_map_of_mem 𝔸.posetIso.hom k)
      have e₁ : (q ≫ 𝔸.iso.hom) ≫ 𝔸.posetIso.hom.arrow = q := by
        change (q ≫ 𝔸.iso.hom) ≫ 𝔸.iso.inv = q
        rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
      rw [e₁, Category.assoc e, Category.assoc e] at k'
      exact k'
    · have ey : y = (y ≫ 𝔸.iso.hom) ≫ 𝔸.iso.inv := by
        rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
      rw [ey]
      refine (𝔸.supMap_le J₂ (y ≫ 𝔸.iso.hom)).mpr fun V e p hp => ?_
      rw [← ey]
      have hp' := (inIdeal_iff (P := 𝔸.poset) p (e ≫ J₂)).mpr hp
      obtain ⟨U, d, hd, a, a', ha, hr, hle⟩ := h.dense e.left p.left hp'
      let U₁ : Over (𝒩.N ⊗ X) := Over.mk ((d ≫ e.left) ≫ W₁.hom)
      let U₂ : Over (𝒩.N ⊗ X) := Over.mk ((d ≫ e.left) ≫ W₂.hom)
      let d₁ : U₁ ⟶ W₁ := Over.homMk (d ≫ e.left)
      let d₂ : U₂ ⟶ V := Over.homMk d (by
        change d ≫ V.hom = (d ≫ e.left) ≫ W₂.hom
        rw [Category.assoc, Over.w e])
      have : IsRegularEpi d₂ := (isRegularEpi_iff_left d₂).mpr hd
      have wa : a ≫ lift A.stage A.base = U₁.hom := by
        refine (ha.1 : a ≫ lift A.stage A.base = _).trans ?_
        exact (Category.assoc d (e.left ≫ I) _).trans ((congrArg (d ≫ ·)
          (Category.assoc e.left I _)).trans (Category.assoc d e.left _).symm)
      let α : U₁ ⟶ family A := Over.homMk a wa
      have hle' : a' ≫ lift A.stage A.base = U₂.hom := by
        have k := family_eq (A := A) (B := A) hle.stage hle.base
        refine k.trans ?_
        rw [Category.assoc]
        have := Over.w (d₂ ≫ p)
        rw [Over.comp_left, Category.assoc] at this
        exact this
      let α' : U₂ ⟶ family A := Over.homMk a' hle'
      have hα : (JSigma ρ σ (𝒩.N ⊗ X)).Mem (fibres 𝔸.poset) α (d₁ ≫ J₁) := by
        refine (inIdeal_iff (P := 𝔸.poset) α (d₁ ≫ J₁)).mp ?_
        have e₁ : (d₁ ≫ J₁).left = d ≫ e.left ≫ I := Category.assoc _ _ _
        rw [e₁]
        exact ha
      have hx : 𝔸.algebra.A.relates (α ≫ 𝔸.iso.inv) (d₁ ≫ x) := by
        have k := (JSigma ρ σ _).le_sup 𝔸.algebra
          ((JSigma ρ σ _).mem_map_of_mem 𝔸.posetIso.hom hα)
        rw [Category.assoc d₁, Category.assoc d₁] at k
        exact k
      have hr₁ : Restr A 𝔸.iso (α ≫ 𝔸.iso.inv) (𝟙 U) (α' ≫ 𝔸.iso.inv) := by
        unfold Restr
        rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc, Iso.inv_hom_id,
          Category.comp_id]
        refine (congrArg (fun t => A.Res t _ _) (Category.id_comp α.left)).mpr ?_
        have e₁ : U₂.hom ≫ fst _ _ = d ≫ e.left ≫ m := by
          change ((d ≫ e.left) ≫ W₂.hom) ≫ fst _ _ = _
          rw [Category.assoc, hm, Category.assoc]
        rw [e₁]
        exact hr
      have hr₂ : Restr A 𝔸.iso (d₁ ≫ x) (𝟙 U) (d₂ ≫ e ≫ y) := by
        rw [← Category.assoc d₂ e y]
        refine hy.comp (d₂ ≫ e) d₁ ?_
        change 𝟙 U ≫ d ≫ e.left = (d ≫ e.left) ≫ 𝟙 T
        exact (Category.id_comp _).trans (Category.comp_id _).symm
      refine 𝔸.algebra.A.reflect d₂ (𝔸.algebra.A.trans ?_ (𝔸.mono hr₁ hr₂ hx))
      have k := (𝔸.below_poset (d₂ ≫ p) α').mp hle
      rwa [Category.assoc] at k
  rw [key] at hy
  unfold Restr at hy
  rw [hm] at hy
  have e₁ : x ≫ 𝔸.iso.hom = J₁ ≫ 𝔸.supMap.arrow :=
    (Category.assoc _ _ _).trans (Category.assoc _ _ _)
  have e₂ : x' ≫ 𝔸.iso.hom = J₂ ≫ 𝔸.supMap.arrow :=
    (Category.assoc _ _ _).trans (Category.assoc _ _ _)
  rw [e₁, e₂] at hy
  exact (congrArg (fun t => A.Res t m _) (Category.id_comp _)).mp hy

theorem exists_structure : ∃ a : stagedIdeals σ 𝔸.poset ⟶ 𝔸.poset,
    fibresMap a = (stagedIdealsIso σ 𝔸.poset).hom ≫
      (JSigma ρ σ (𝒩.N ⊗ X)).map 𝔸.posetIso.hom ≫ 𝔸.algebra.a ≫ 𝔸.posetIso.inv := by
  refine exists_fibresMap _ fun S I I' m h => ?_
  have e : ((stagedIdealsIso σ 𝔸.poset).hom ≫ (JSigma ρ σ (𝒩.N ⊗ X)).map 𝔸.posetIso.hom ≫
      𝔸.algebra.a ≫ 𝔸.posetIso.inv).arrow.left = 𝔸.supMap.arrow.left := Category.id_comp _
  rw [e]
  exact 𝔸.supMap_res ((idealDiagram_res _ _ _).mp h)

/-- **A staged algebra is an algebra of `J^st`.** -/
def monadAlgebra : (stagedMonad ρ X 𝒩 σ).Algebra :=
  (stagedLift ρ X 𝒩 σ).algebraOf (X := 𝔸.algebra) 𝔸.posetIso 𝔸.exists_structure.choose
    𝔸.exists_structure.choose_spec

@[simp] theorem monadAlgebra_A : 𝔸.monadAlgebra.A = 𝔸.poset := rfl

/-- Its stages are the given algebras. -/
def monadAlgebraIso : (stagedLift ρ X 𝒩 σ).algebraObj 𝔸.monadAlgebra ≅ 𝔸.algebra :=
  (stagedLift ρ X 𝒩 σ).algebraObjOf (X := 𝔸.algebra) 𝔸.posetIso 𝔸.exists_structure.choose
    𝔸.exists_structure.choose_spec

theorem monadAlgebraIso_hom_arrow : 𝔸.monadAlgebraIso.hom.f.arrow = 𝔸.iso.inv := rfl

theorem monadAlgebraIso_inv_arrow : 𝔸.monadAlgebraIso.inv.f.arrow = 𝔸.iso.hom := rfl

variable {𝔸 𝔹}

/-- **Stagewise algebra morphisms are the morphisms of algebras of `J^st`.** -/
theorem isAlgebraHom_iff (f : A ⟶ B) : 𝔸.IsAlgebraHom 𝔹 f ↔
    ∃ g : 𝔸.monadAlgebra ⟶ 𝔹.monadAlgebra, g.f.arrow = f := by
  constructor
  · rintro ⟨h, hh⟩
    let k := 𝔸.monadAlgebraIso.hom ≫ h ≫ 𝔹.monadAlgebraIso.inv
    have hk : k.f.arrow = familyMap f := by
      change 𝔸.iso.inv ≫ h.f.arrow ≫ 𝔹.iso.hom = _
      rw [hh]
      simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
    obtain ⟨g, hg⟩ := exists_fibresMap (P := 𝔸.poset) (Q := 𝔹.poset) k.f fun T a b m hab => by
      rw [hk]
      exact f.natural hab
    refine ⟨(stagedLift ρ X 𝒩 σ).algebraHomOf g k hg, ?_⟩
    have e := congrArg (fun t : fibres 𝔸.poset ⟶ fibres 𝔹.poset => t.arrow.left) hg
    exact InverseDiagram.hom_ext (e.trans (congrArg CommaMorphism.left hk))
  · rintro ⟨g, rfl⟩
    refine ⟨𝔸.monadAlgebraIso.inv ≫ (stagedLift ρ X 𝒩 σ).algebraMap g ≫
      𝔹.monadAlgebraIso.hom, ?_⟩
    rfl

/-! ## Guarded solutions -/

/-- The monotone map of a stagewise morphism of algebras. -/
theorem IsAlgebraHom.relates {f : A ⟶ B} (hf : 𝔸.IsAlgebraHom 𝔹 f) {D : InverseDiagram 𝒩 X}
    {x y : D ⟶ A} (h : 𝔸.poset.relates x y) : 𝔹.poset.relates (x ≫ f) (y ≫ f) := by
  obtain ⟨g, rfl⟩ := (isAlgebraHom_iff f).mp hf
  exact g.f.map_rel h

theorem relates_of_eq {D : InverseDiagram 𝒩 X} {x x' y y' : D ⟶ A} (hx : x = x') (hy : y = y')
    (h : 𝔸.poset.relates x' y') : 𝔸.poset.relates x y := by
  subst hx hy
  exact h

variable (𝔸 𝔹) in
theorem prod_algebra_relates {W : Over (𝒩.N ⊗ X)} (x y : W ⟶ family (A ⊗ B)) :
    (𝔸.prod 𝔹).algebra.A.relates (x ≫ (𝔸.prod 𝔹).iso.inv) (y ≫ (𝔸.prod 𝔹).iso.inv) ↔
      𝔸.algebra.A.relates ((x ≫ familyMap (fst A B)) ≫ 𝔸.iso.inv)
          ((y ≫ familyMap (fst A B)) ≫ 𝔸.iso.inv) ∧
        𝔹.algebra.A.relates ((x ≫ familyMap (snd A B)) ≫ 𝔹.iso.inv)
          ((y ≫ familyMap (snd A B)) ≫ 𝔹.iso.inv) := by
  have i₁ : (𝔸.prodCarrier 𝔹).inv ≫ fst 𝔸.algebra.A.carrier 𝔹.algebra.A.carrier =
      familyMap (fst A B) ≫ 𝔸.iso.inv := lift_fst _ _
  have i₂ : (𝔸.prodCarrier 𝔹).inv ≫ snd 𝔸.algebra.A.carrier 𝔹.algebra.A.carrier =
      familyMap (snd A B) ≫ 𝔹.iso.inv := lift_snd _ _
  refine (OmegaCat.product_relates (P := 𝔸.algebra.A) (Q := 𝔹.algebra.A)
    (x ≫ (𝔸.prodCarrier 𝔹).inv) (y ≫ (𝔸.prodCarrier 𝔹).inv)).trans ?_
  rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, i₁, i₂, Category.assoc,
    Category.assoc, Category.assoc, Category.assoc]

theorem prod_relates {D : InverseDiagram 𝒩 X} (x y : D ⟶ A ⊗ B) :
    (𝔸.prod 𝔹).poset.relates x y ↔ 𝔸.poset.relates (x ≫ fst A B) (y ≫ fst A B) ∧
      𝔹.poset.relates (x ≫ snd A B) (y ≫ snd A B) := by
  have e₁ : ∀ z : D ⟶ A ⊗ B, familyMap z ≫ familyMap (fst A B) = familyMap (z ≫ fst A B) :=
    fun z => Over.OverMorphism.ext rfl
  have e₂ : ∀ z : D ⟶ A ⊗ B, familyMap z ≫ familyMap (snd A B) = familyMap (z ≫ snd A B) :=
    fun z => Over.OverMorphism.ext rfl
  have k := prod_algebra_relates 𝔸 𝔹 (familyMap x) (familyMap y)
  rw [e₁, e₁, e₂, e₂] at k
  exact ((𝔸.prod 𝔹).poset_relates_iff x y).trans (k.trans
    (and_congr (𝔸.poset_relates_iff _ _) (𝔹.poset_relates_iff _ _)).symm)

variable [HasFiniteCoproducts C]

theorem value_laterMap {E : InverseDiagram 𝒩 X} (z : E ⟶ A) {V : Over (𝒩.N ⊗ X)}
    (g : (push (shiftMap X 𝒩)).obj V ⟶ family (InverseDiagram.later ρ E)) :
    value 𝔸.evalAt (g ≫ familyMap (laterMap ρ z)) =
      (ofS g ≫ component ρ E) ≫ familyMap z ≫ 𝔸.iso.inv := by
  have h := component_natural (ρ := ρ) z
  rw [value_map, evalAt, ← Category.assoc ((reindex _).map _), h, Category.assoc, Category.assoc]

/-- The order of `▷A` is formed from that of the preceding stages. -/
theorem later_relates_laterMap {E : InverseDiagram 𝒩 X} {x y : E ⟶ A}
    (h : 𝔸.poset.relates x y) :
    𝔸.later.poset.relates (laterMap ρ x) (laterMap ρ y) := by
  have k := (𝔸.poset_relates_iff x y).mp h
  have e : ∀ z : E ⟶ A, familyMap (laterMap ρ z) ≫ 𝔸.later.iso.inv = familyMap (laterMap ρ z) :=
    fun z => Category.comp_id _
  refine (𝔸.later.poset_relates_iff _ _).mpr ?_
  rw [e, e]
  refine (later_relates (𝔸 := 𝔸) _ _).mpr fun V g => ?_
  rw [value_laterMap, value_laterMap]
  exact 𝔸.algebra.A.reindex _ k

variable {Z : InverseDiagram 𝒩 X} {𝕎 : StagedAlgebra ρ σ Z}

/-- **Guarded solutions of monotone maps are monotone**: the recurrence has a solution in the
order of the target. -/
theorem sharp_relates {h : Z ⊗ InverseDiagram.later ρ A ⟶ A}
    (hh : (𝕎.prod 𝔸.later).IsAlgebraHom 𝔸 h) {D : InverseDiagram 𝒩 X} {x y : D ⟶ Z}
    (hxy : 𝕎.poset.relates x y) :
    𝔸.poset.relates (x ≫ sharp ρ h) (y ≫ sharp ρ h) := by
  let E : InverseDiagram 𝒩 X := (𝔸.poset.matrix : InverseDiagram 𝒩 X)
  let e₁ : E ⟶ A := 𝔸.poset.matrix.arrow ≫ fst A A
  let e₂ : E ⟶ A := 𝔸.poset.matrix.arrow ≫ snd A A
  have he : 𝔸.poset.relates e₁ e₂ := by
    have e : lift e₁ e₂ = 𝔸.poset.matrix.arrow :=
      CartesianMonoidalCategory.hom_ext _ _ (lift_fst _ _) (lift_snd _ _)
    exact (congrArg 𝔸.poset.matrix.Factors e).mpr (Subobject.factors_self _)
  let k₁ : D ⊗ InverseDiagram.later ρ E ⟶ A := (x ⊗ₘ laterMap ρ e₁) ≫ h
  let k₂ : D ⊗ InverseDiagram.later ρ E ⟶ A := (y ⊗ₘ laterMap ρ e₂) ≫ h
  have hk : 𝔸.poset.relates k₁ k₂ := by
    refine hh.relates ((prod_relates _ _).mpr ⟨?_, ?_⟩)
    · exact relates_of_eq (tensorHom_fst _ _) (tensorHom_fst _ _) (𝕎.poset.reindex _ hxy)
    · exact relates_of_eq (tensorHom_snd _ _) (tensorHom_snd _ _)
        (𝔸.later.poset.reindex _ (later_relates_laterMap he))
  let k : D ⊗ InverseDiagram.later ρ E ⟶ E := 𝔸.poset.matrix.factorThru (lift k₁ k₂) hk
  have ke : k ≫ 𝔸.poset.matrix.arrow = lift k₁ k₂ := Subobject.factorThru_arrow _ _ _
  have solve : ∀ (z : D ⟶ Z) (e : E ⟶ A), k ≫ e = (z ⊗ₘ laterMap ρ e) ≫ h →
      sharp ρ k ≫ e = z ≫ sharp ρ h := by
    intro z e hz
    rw [← comp_sharp]
    refine eq_sharp ?_
    have s := congrArg (· ≫ e) (sharp_equation ρ k)
    rw [Category.assoc, hz, ← Category.assoc, lift_map, Category.id_comp, Category.assoc,
      ← next_natural] at s
    rw [← Category.assoc, lift_whiskerRight, Category.id_comp, Category.assoc]
    exact s
  have s₁ := solve x e₁ (by
    change k ≫ 𝔸.poset.matrix.arrow ≫ fst A A = _
    rw [← Category.assoc, ke, lift_fst])
  have s₂ := solve y e₂ (by
    change k ≫ 𝔸.poset.matrix.arrow ≫ snd A A = _
    rw [← Category.assoc, ke, lift_snd])
  rw [← s₁, ← s₂]
  exact 𝔸.poset.reindex _ he

/-- **Guarded solutions of stagewise algebra morphisms are stagewise algebra morphisms**
(Lemma 34.20). -/
theorem isAlgebraHom_sharp {h : Z ⊗ InverseDiagram.later ρ A ⟶ A}
    (hh : (𝕎.prod 𝔸.later).IsAlgebraHom 𝔸 h) : 𝕎.IsAlgebraHom 𝔸 (sharp ρ h) := by
  let 𝒥 := stagedMonad ρ X 𝒩 σ
  let L := InverseDiagram.later ρ A
  obtain ⟨g, hg⟩ := (isAlgebraHom_iff h).mp hh
  obtain ⟨nx, hnx⟩ := (isAlgebraHom_iff (next ρ A)).mp 𝔸.isAlgebraHom_next
  obtain ⟨p₁, hp₁⟩ := (isAlgebraHom_iff (fst Z L)).mp (isAlgebraHom_fst 𝕎 𝔸.later)
  obtain ⟨p₂, hp₂⟩ := (isAlgebraHom_iff (snd Z L)).mp (isAlgebraHom_snd 𝕎 𝔸.later)
  let s : 𝕎.poset ⟶ 𝔸.poset :=
    OmegaFunctor.ofArrow (P := 𝕎.poset) (Q := 𝔸.poset) (sharp ρ h)
      fun D x y hxy => sharp_relates hh hxy
  let q : 𝕎.poset ⟶ (𝕎.prod 𝔸.later).poset :=
    OmegaFunctor.ofArrow (P := 𝕎.poset) (Q := (𝕎.prod 𝔸.later).poset)
      (lift (𝟙 Z) (sharp ρ h ≫ next ρ A)) fun D x y hxy => (prod_relates _ _).mpr ⟨relates_of_eq
          ((Category.assoc _ _ _).trans ((congrArg (x ≫ ·) (lift_fst _ _)).trans
            (Category.comp_id _)))
          ((Category.assoc _ _ _).trans ((congrArg (y ≫ ·) (lift_fst _ _)).trans
            (Category.comp_id _))) hxy,
        relates_of_eq
          ((Category.assoc _ _ _).trans ((congrArg (x ≫ ·) (lift_snd _ _)).trans
            (Category.assoc _ _ _).symm))
          ((Category.assoc _ _ _).trans ((congrArg (y ≫ ·) (lift_snd _ _)).trans
            (Category.assoc _ _ _).symm))
          (𝔸.isAlgebraHom_next.relates (sharp_relates hh hxy))⟩
  have hs : q ≫ g.f = s := OmegaFunctor.ext (by
    change lift (𝟙 Z) (sharp ρ h ≫ next ρ A) ≫ g.f.arrow = sharp ρ h
    rw [hg]
    exact sharp_equation ρ h)
  have hq₁ : q ≫ p₁.f = 𝟙 𝕎.poset := OmegaFunctor.ext (by
    change lift (𝟙 Z) (sharp ρ h ≫ next ρ A) ≫ p₁.f.arrow = 𝟙 Z
    rw [hp₁]
    exact lift_fst _ _)
  have hq₂ : q ≫ p₂.f = s ≫ nx.f := OmegaFunctor.ext (by
    change lift (𝟙 Z) (sharp ρ h ≫ next ρ A) ≫ p₂.f.arrow = sharp ρ h ≫ nx.f.arrow
    rw [hp₂, hnx]
    exact lift_snd _ _)
  -- both composites solve the recurrence of `h` along `a_Z`
  let aZ := 𝕎.monadAlgebra.a
  let aP := (𝕎.prod 𝔸.later).monadAlgebra.a
  let v : 𝒥.obj 𝕎.poset ⟶ 𝔸.poset := 𝒥.map s ≫ 𝔸.monadAlgebra.a
  have e₁ : (𝒥.map q ≫ aP) ≫ p₁.f = aZ := by
    rw [Category.assoc, ← p₁.h, ← Category.assoc, ← 𝒥.map_comp, hq₁, 𝒥.map_id, Category.id_comp]
  have e₂ : (𝒥.map q ≫ aP) ≫ p₂.f = v ≫ nx.f := by
    rw [Category.assoc, ← p₂.h, ← Category.assoc, ← 𝒥.map_comp, hq₂, 𝒥.map_comp, Category.assoc,
      nx.h, ← Category.assoc]
  have e₃ : (𝒥.map q ≫ aP) ≫ g.f = v := by
    rw [Category.assoc, ← g.h, ← Category.assoc, ← 𝒥.map_comp, hs]
  have hv : v.arrow = aZ.arrow ≫ sharp ρ h := by
    rw [← comp_sharp]
    refine eq_sharp ?_
    have e : lift (𝟙 (𝒥.obj 𝕎.poset).carrier) (v.arrow ≫ next ρ A) ≫
        aZ.arrow ▷ InverseDiagram.later ρ A = lift aZ.arrow (v.arrow ≫ next ρ A) :=
      (lift_whiskerRight _ _ _).trans (congrArg (lift · _) (Category.id_comp _))
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ h) e)).trans ?_
    have k₁ : (𝒥.map q ≫ aP).arrow ≫ fst Z L = aZ.arrow := by
      rw [← hp₁]
      exact congrArg OmegaFunctor.arrow e₁
    have k₂ : (𝒥.map q ≫ aP).arrow ≫ snd Z L = v.arrow ≫ next ρ A := by
      rw [← hp₂, ← hnx]
      exact congrArg OmegaFunctor.arrow e₂
    have k : lift aZ.arrow (v.arrow ≫ next ρ A) = (𝒥.map q ≫ aP).arrow := by
      apply CartesianMonoidalCategory.hom_ext
      · exact (lift_fst _ _).trans k₁.symm
      · exact (lift_snd _ _).trans k₂.symm
    rw [k, ← hg]
    exact congrArg OmegaFunctor.arrow e₃
  exact (isAlgebraHom_iff _).mpr ⟨⟨s, OmegaFunctor.ext hv⟩, rfl⟩

end StagedAlgebra

/-! ## The equivalence of categories -/

namespace InverseDiagram

variable (𝒳 : (stagedMonad ρ X 𝒩 σ).Algebra)

/-- The structure map of an algebra of `J^st`, at total objects. -/
theorem structure_left {W : Over (𝒩.N ⊗ X)} (I : W ⟶ idealFamily σ 𝒳.A) :
    (I ≫ ((stagedLift ρ X 𝒩 σ).algebraObj 𝒳).a.arrow).left = I.left ≫ 𝒳.a.arrow.arrow := by
  change I.left ≫ 𝟙 _ ≫ 𝒳.a.arrow.arrow = _
  exact congrArg (I.left ≫ ·) (Category.id_comp _)

/-- **An algebra of `J^st` is a diagram of `J`-algebras**: naturality of the structure map says
that the restrictions are morphisms of algebras. -/
def stagedOfAlgebra : StagedAlgebra ρ σ 𝒳.A.carrier :=
  StagedAlgebra.ofElements ((stagedLift ρ X 𝒩 σ).algebraObj 𝒳) (Iso.refl _)
    (fun W₁ W₂ c x x' y y' h h' hx => by
      unfold Restr at h h'
      rw [Iso.refl_hom, Category.comp_id, Category.comp_id] at h h'
      exact (fibres_relates 𝒳.A _ _).mpr
        ((((fibres_relates 𝒳.A _ _).mp hx).comp c).res h h'))
    (fun W₁ W₂ c I y z h hz => by
      unfold Restr at h
      rw [Iso.refl_hom, Category.comp_id, Category.comp_id, structure_left] at h
      have hst : (c ≫ I.left ≫ 𝒳.a.arrow.arrow) ≫ 𝒳.A.carrier.stage =
          (c ≫ I.left) ≫ idealStage σ 𝒳.A :=
        (congrArg (· ≫ 𝒳.A.carrier.stage) (Category.assoc _ _ _).symm).trans
          (stage_comp (A := idealDiagram σ 𝒳.A) 𝒳.a.arrow (c ≫ I.left))
      have hbs : (c ≫ I.left ≫ 𝒳.a.arrow.arrow) ≫ 𝒳.A.carrier.base =
          (c ≫ I.left) ≫ idealBase σ 𝒳.A :=
        (congrArg (· ≫ 𝒳.A.carrier.base) (Category.assoc _ _ _).symm).trans
          (base_comp (A := idealDiagram σ 𝒳.A) 𝒳.a.arrow (c ≫ I.left))
      obtain ⟨I', hI'⟩ := exists_idealRes (c ≫ I.left) (W₂.hom ≫ fst _ _) (by
        have k := h.le
        rwa [hst] at k)
      have k := 𝒳.a.arrow.natural ((idealDiagram_res (σ := σ) (P := 𝒳.A) _ _ _).mpr hI')
      rw [Category.assoc] at k
      have ey : y.left = I' ≫ 𝒳.a.arrow.arrow := h.unique k
      have hw : I' ≫ (idealFamily σ 𝒳.A).hom = W₂.hom := by
        apply CartesianMonoidalCategory.hom_ext
        · exact (Category.assoc _ _ _).trans hI'.stage
        · refine (Category.assoc _ _ _).trans (hI'.base.trans ?_)
          rw [← hbs, ← h.base, family_base]
      let J : W₂ ⟶ idealFamily σ 𝒳.A := Over.homMk I' hw
      have ey' : y = J ≫ ((stagedLift ρ X 𝒩 σ).algebraObj 𝒳).a.arrow :=
        Over.OverMorphism.ext (ey.trans (structure_left 𝒳 J).symm)
      rw [ey', (JSigma ρ σ _).algebra_sup_le ((stagedLift ρ X 𝒩 σ).algebraObj 𝒳)]
      intro V e b hb
      have hb' : InIdeal (P := 𝒳.A) b.left (e.left ≫ I') := (inIdeal_iff b (e ≫ J)).mpr hb
      obtain ⟨U, d, hd, a, a', ha, hr, hle⟩ := hI'.dense e.left b.left hb'
      let U₁ : Over (𝒩.N ⊗ X) := Over.mk ((d ≫ e.left ≫ c) ≫ W₁.hom)
      let U₂ : Over (𝒩.N ⊗ X) := Over.mk (d ≫ V.hom)
      let d₁ : U₁ ⟶ W₁ := Over.homMk (d ≫ e.left ≫ c)
      let d₂ : U₂ ⟶ V := Over.homMk d
      have : IsRegularEpi d₂ := (isRegularEpi_iff_left d₂).mpr hd
      have wa : a ≫ lift 𝒳.A.carrier.stage 𝒳.A.carrier.base = U₁.hom := by
        rw [show a ≫ lift 𝒳.A.carrier.stage 𝒳.A.carrier.base = _ from ha.1]
        simp only [U₁, Over.mk_hom, Category.assoc]
        exact congrArg (fun t => d ≫ e.left ≫ c ≫ t) (Over.w I)
      let α : U₁ ⟶ family 𝒳.A.carrier := Over.homMk a wa
      have wa' : a' ≫ lift 𝒳.A.carrier.stage 𝒳.A.carrier.base = U₂.hom := by
        refine (family_eq hle.stage hle.base).trans ?_
        rw [Category.assoc]
        exact congrArg (d ≫ ·) (Over.w b)
      let α' : U₂ ⟶ family 𝒳.A.carrier := Over.homMk a' wa'
      have hα : (JSigma ρ σ (𝒩.N ⊗ X)).Mem (fibres 𝒳.A) α (d₁ ≫ I) := by
        refine (inIdeal_iff (P := 𝒳.A) α (d₁ ≫ I)).mp ?_
        have e₁ : (d₁ ≫ I).left = d ≫ e.left ≫ c ≫ I.left := by
          change (d ≫ e.left ≫ c) ≫ I.left = _
          simp only [Category.assoc]
        rw [e₁]
        exact ha
      have hrα : Restr 𝒳.A.carrier (Iso.refl _) α (𝟙 U) α' := by
        unfold Restr
        rw [Iso.refl_hom, Category.comp_id, Category.comp_id]
        refine (congrArg (fun t => 𝒳.A.carrier.Res t _ _) (Category.id_comp α.left)).mpr ?_
        have e₁ : U₂.hom ≫ fst _ _ = d ≫ e.left ≫ W₂.hom ≫ fst _ _ := by
          change (d ≫ V.hom) ≫ fst _ _ = _
          rw [← Over.w e, Category.assoc, Category.assoc]
        rw [e₁]
        exact hr
      have k₁ := hz (d₂ ≫ e) d₁ (𝟙 U) α α' (by
        change 𝟙 U ≫ d ≫ e.left ≫ c = (d ≫ e.left) ≫ c
        rw [Category.id_comp, Category.assoc]) hα hrα
      rw [Category.assoc] at k₁
      refine (fibres 𝒳.A).reflect d₂ ((fibres 𝒳.A).trans ?_ k₁)
      exact (fibres_relates 𝒳.A _ _).mpr hle)

/-- The order of an algebra is recovered from its stages. -/
def posetOfAlgebra : (stagedOfAlgebra 𝒳).poset ≅ 𝒳.A where
  hom := ofMonotone (P := (stagedOfAlgebra 𝒳).poset) (𝟙 𝒳.A.carrier) fun T a b h => by
    let w : T ⟶ 𝒩.N ⊗ X := a ≫ lift 𝒳.A.carrier.stage 𝒳.A.carrier.base
    let a' := asFamily (A := 𝒳.A.carrier) a w rfl
    let b' := asFamily (A := 𝒳.A.carrier) b w (family_eq h.stage h.base)
    have k := (fibres_relates 𝒳.A _ _).mp (((stagedOfAlgebra 𝒳).below_poset a' b').mp h)
    have e : ∀ t : Over.mk w ⟶ family 𝒳.A.carrier,
        t ≫ (stagedOfAlgebra 𝒳).iso.inv = t := fun t => Category.comp_id t
    rw [e, e] at k
    exact (congrArg₂ (Below 𝒳.A) (Category.comp_id a) (Category.comp_id b)).mpr k
  inv := ofMonotone (Q := (stagedOfAlgebra 𝒳).poset) (𝟙 𝒳.A.carrier) fun T a b h => by
    let w : T ⟶ 𝒩.N ⊗ X := a ≫ lift 𝒳.A.carrier.stage 𝒳.A.carrier.base
    let a' := asFamily (A := 𝒳.A.carrier) a w rfl
    let b' := asFamily (A := 𝒳.A.carrier) b w (family_eq h.stage h.base)
    refine (congrArg₂ (Below (stagedOfAlgebra 𝒳).poset) (Category.comp_id a)
      (Category.comp_id b)).mpr (((stagedOfAlgebra 𝒳).below_poset a' b').mpr ?_)
    have e : ∀ t : Over.mk w ⟶ family 𝒳.A.carrier,
        t ≫ (stagedOfAlgebra 𝒳).iso.inv = t := fun t => Category.comp_id t
    rw [e, e]
    exact (fibres_relates 𝒳.A _ _).mpr h
  hom_inv_id := OmegaFunctor.ext (Category.comp_id _)
  inv_hom_id := OmegaFunctor.ext (Category.comp_id _)

theorem stagedOfAlgebra_algebra :
    (stagedOfAlgebra 𝒳).algebra = (stagedLift ρ X 𝒩 σ).algebraObj 𝒳 := rfl

theorem posetOfAlgebra_fibres : (InverseDiagram.fibresFunctor ρ X 𝒩).map (posetOfAlgebra 𝒳).hom =
    (stagedOfAlgebra 𝒳).posetIso.hom := OmegaFunctor.ext (Over.OverMorphism.ext rfl)

theorem stagedOfAlgebra_iso_hom : (InverseDiagram.fibresFunctor ρ X 𝒩).map (posetOfAlgebra 𝒳).hom =
    (stagedOfAlgebra 𝒳).monadAlgebraIso.hom.f := posetOfAlgebra_fibres 𝒳

/-- **The algebra of the diagram of algebras of `𝒳` is `𝒳`.** -/
def algebraOfStaged : (stagedOfAlgebra 𝒳).monadAlgebra ≅ 𝒳 :=
  (stagedLift ρ X 𝒩 σ).isoOfAlgebraObj (posetOfAlgebra 𝒳) (stagedOfAlgebra 𝒳).monadAlgebraIso.hom
    (stagedOfAlgebra_iso_hom 𝒳)

end InverseDiagram

namespace StagedAlgebraCat

variable (ρ σ 𝒩 X) in
/-- Diagrams of `J`-algebras as algebras of `J^st`. -/
def toMonadAlgebra : StagedAlgebraCat ρ σ 𝒩 X ⥤ (stagedMonad ρ X 𝒩 σ).Algebra where
  obj P := P.staged.monadAlgebra
  map f := ((StagedAlgebra.isAlgebraHom_iff f.1).mp f.2).choose
  map_id P := Monad.Algebra.Hom.ext (OmegaFunctor.ext
    ((StagedAlgebra.isAlgebraHom_iff (𝟙 P : P ⟶ P).1).mp (𝟙 P : P ⟶ P).2).choose_spec)
  map_comp {P Q R} f g := Monad.Algebra.Hom.ext (OmegaFunctor.ext (by
    have h₁ := ((StagedAlgebra.isAlgebraHom_iff f.1).mp f.2).choose_spec
    have h₂ := ((StagedAlgebra.isAlgebraHom_iff g.1).mp g.2).choose_spec
    refine ((StagedAlgebra.isAlgebraHom_iff (f ≫ g).1).mp (f ≫ g).2).choose_spec.trans ?_
    exact (congrArg₂ (· ≫ ·) h₁ h₂).symm))

theorem toMonadAlgebra_map {P Q : StagedAlgebraCat ρ σ 𝒩 X} (f : P ⟶ Q) :
    ((toMonadAlgebra ρ σ X 𝒩).map f).f.arrow = f.1 :=
  ((StagedAlgebra.isAlgebraHom_iff f.1).mp f.2).choose_spec

instance : (toMonadAlgebra ρ σ X 𝒩).Faithful where
  map_injective {P Q f g} h := Subtype.ext (by
    rw [← toMonadAlgebra_map f, h, toMonadAlgebra_map g])

instance : (toMonadAlgebra ρ σ X 𝒩).Full where
  map_surjective {_ _} g :=
    ⟨⟨g.f.arrow, (StagedAlgebra.isAlgebraHom_iff _).mpr ⟨g, rfl⟩⟩,
      Monad.Algebra.Hom.ext (OmegaFunctor.ext (toMonadAlgebra_map _))⟩

instance : (toMonadAlgebra ρ σ X 𝒩).EssSurj where
  mem_essImage 𝒳 := ⟨⟨𝒳.A.carrier, stagedOfAlgebra 𝒳⟩, ⟨algebraOfStaged 𝒳⟩⟩

instance : (toMonadAlgebra ρ σ X 𝒩).IsEquivalence where

variable (ρ σ 𝒩 X) in
/-- **The algebras of `J^st` are the diagrams of `J`-algebras with algebra morphisms as
restrictions** (Lemma 34.20). -/
def equivalence : StagedAlgebraCat ρ σ 𝒩 X ≌ (stagedMonad ρ X 𝒩 σ).Algebra :=
  (toMonadAlgebra ρ σ X 𝒩).asEquivalence

end StagedAlgebraCat

end EffectiveDomainTheory
