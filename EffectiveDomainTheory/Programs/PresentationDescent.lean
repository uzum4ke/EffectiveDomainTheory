import EffectiveDomainTheory.PartialFunctions.Guarded.IndexedTheories
import EffectiveDomainTheory.Programs.PresentationFibration
import EffectiveDomainTheory.Foundations.InternalLogic
import EffectiveTopos.ExactCompletion.ExactCategory
import Mathlib.CategoryTheory.Sites.Descent.IsStack
import Mathlib.CategoryTheory.Sites.Descent.DescentDataPrime

/-!
# Descent of names and implemented diagrams (Proposition 38.9)

For an epimorphism `e : U ↠ X` of a topos, pullback identifies `Pres(𝒯)_X` with the presentations
`C_U ↠ U` equipped with an isomorphism between their two pullbacks to `U ×_X U` satisfying the
cocycle equation. The proof needs only that `𝒯` is Barr exact and `e` is a regular epimorphism; in
a topos every epimorphism is regular (`isRegularEpi_of_epi`).

Descent data are those of Mathlib (`Pseudofunctor.DescentData`) for the self-indexing
`X ↦ 𝒯/X` (`Indexed.selfIndexing`) and the single arrow `e`. On generalized elements the descent
isomorphism is a transport `θ_{u,v}` from the fibre over `u` to the fibre over `v`, for `eu = ev`
(`Descent.transport`), with the identity and cocycle equations (`Descent.transport_self`,
`Descent.transport_trans`), natural in the stage (`Descent.comp_transport`).
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe v u

namespace EffectiveDomainTheory.Indexed

open CategoryTheory CategoryTheory.Limits Opposite Bicategory
open Pseudofunctor.LocallyDiscreteOpToCat

variable {𝒯 : Type u} [Category.{v} 𝒯]

namespace Descent

section Regular

variable [Regular 𝒯] {U X : 𝒯} {e : U ⟶ X}

variable (e) in
/-- **Descent data along `e`** for the self-indexing `X ↦ 𝒯/X`: an object over `U` with
compatible isomorphisms between its pullbacks along pairs of maps with equal composites with
`e`. -/
abbrev Data := (selfIndexing 𝒯).DescentData (fun _ : Unit => e)

variable (D : Data e)

theorem hom_congr {T : 𝒯} {q q' : T ⟶ X} (hq : q = q') (u v : T ⟶ U) (hu : u ≫ e = q)
    (hv : v ≫ e = q) :
    D.hom q (i₁ := ()) (i₂ := ()) u v hu hv = D.hom q' (i₁ := ()) (i₂ := ()) u v
      (hu.trans hq) (hv.trans hq) := by
  subst hq
  rfl

/-- **The descent isomorphism `θ_{u,v} : u*A → v*A`** on the underlying pullbacks, for
`eu = ev`. -/
def theta {T : 𝒯} (u v : T ⟶ U) (h : u ≫ e = v ≫ e) :
    pullback (D.obj ()).hom u ⟶ pullback (D.obj ()).hom v :=
  (D.hom (u ≫ e) (i₁ := ()) (i₂ := ()) u v rfl h.symm).left

@[reassoc (attr := simp)]
theorem theta_snd {T : 𝒯} (u v : T ⟶ U) (h : u ≫ e = v ≫ e) :
    theta D u v h ≫ pullback.snd _ v = pullback.snd _ u :=
  Over.w (D.hom (u ≫ e) (i₁ := ()) (i₂ := ()) u v rfl h.symm)

/-- The identity equation `θ_{u,u} = id`. -/
theorem theta_self {T : 𝒯} (u : T ⟶ U) (h : u ≫ e = u ≫ e) : theta D u u h = 𝟙 _ :=
  congrArg CommaMorphism.left (D.hom_self (u ≫ e) (i := ()) u rfl)

/-- **The cocycle equation** `θ_{v,w} θ_{u,v} = θ_{u,w}`. -/
@[reassoc (attr := simp)]
theorem theta_trans {T : 𝒯} (u v w : T ⟶ U) (h₁ : u ≫ e = v ≫ e) (h₂ : v ≫ e = w ≫ e) :
    theta D u v h₁ ≫ theta D v w h₂ = theta D u w (h₁.trans h₂) := by
  have k := D.hom_comp (u ≫ e) (i₁ := ()) (i₂ := ()) (i₃ := ()) u v w rfl h₁.symm
    (h₁.trans h₂).symm
  rw [← hom_congr D h₁.symm v w rfl h₂.symm] at k
  exact congrArg CommaMorphism.left k

/-- Naturality of `θ` in the stage. -/
theorem theta_comp {T T' : 𝒯} (g : T' ⟶ T) (u v : T ⟶ U) (h : u ≫ e = v ≫ e) :
    theta D (g ≫ u) (g ≫ v) (by rw [Category.assoc, h, Category.assoc]) ≫
        pullback.fst _ _ =
      pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ g)
          (by rw [pullback.condition, Category.assoc]) ≫
        theta D u v h ≫ pullback.fst _ _ := by
  have k := D.pullHom_hom g (u ≫ e) ((g ≫ u) ≫ e) (by rw [Category.assoc])
    (i₁ := ()) (i₂ := ()) u v rfl h.symm (g ≫ u) (g ≫ v) rfl rfl
  have k' := selfIndexingAlong_pullHom_left_fst (𝟭 𝒯)
    (D.hom (u ≫ e) (i₁ := ()) (i₂ := ()) u v rfl h.symm) g (g ≫ u) (g ≫ v) rfl rfl
  rw [k] at k'
  exact k'

/-- **The transport `θ_{u,v}`** of an element `c` of the fibre over `u` to the fibre over `v`,
for `eu = ev`. -/
def transport {T : 𝒯} (u v : T ⟶ U) (h : u ≫ e = v ≫ e) (c : T ⟶ (D.obj ()).left)
    (hc : c ≫ (D.obj ()).hom = u) : T ⟶ (D.obj ()).left :=
  pullback.lift c (𝟙 T) (by rw [hc, Category.id_comp]) ≫ theta D u v h ≫ pullback.fst _ _

/-- `θ_{u,v}` lands in the fibre over `v`. -/
@[reassoc (attr := simp)]
theorem transport_over {T : 𝒯} (u v : T ⟶ U) (h : u ≫ e = v ≫ e) (c : T ⟶ (D.obj ()).left)
    (hc : c ≫ (D.obj ()).hom = u) : transport D u v h c hc ≫ (D.obj ()).hom = v := by
  rw [transport, Category.assoc, Category.assoc, pullback.condition, theta_snd_assoc,
    pullback.lift_snd_assoc, Category.id_comp]

/-- **The identity equation** on elements: `θ_{u,u} c = c`. -/
@[simp]
theorem transport_self {T : 𝒯} (u : T ⟶ U) (h : u ≫ e = u ≫ e) (c : T ⟶ (D.obj ()).left)
    (hc : c ≫ (D.obj ()).hom = u) : transport D u u h c hc = c := by
  rw [transport, theta_self, Category.id_comp, pullback.lift_fst]

theorem lift_transport {T : 𝒯} (u v : T ⟶ U) (h : u ≫ e = v ≫ e) (c : T ⟶ (D.obj ()).left)
    (hc : c ≫ (D.obj ()).hom = u) :
    pullback.lift (transport D u v h c hc) (𝟙 T) (by rw [transport_over, Category.id_comp]) =
      pullback.lift c (𝟙 T) (by rw [hc, Category.id_comp]) ≫ theta D u v h := by
  apply pullback.hom_ext
  · rw [pullback.lift_fst, transport, Category.assoc]
  · rw [pullback.lift_snd, Category.assoc, theta_snd, pullback.lift_snd]

/-- **The cocycle equation** on elements: `θ_{v,w} θ_{u,v} c = θ_{u,w} c`. -/
@[simp]
theorem transport_trans {T : 𝒯} (u v w : T ⟶ U) (h₁ : u ≫ e = v ≫ e) (h₂ : v ≫ e = w ≫ e)
    (c : T ⟶ (D.obj ()).left) (hc : c ≫ (D.obj ()).hom = u) :
    transport D v w h₂ (transport D u v h₁ c hc) (transport_over D u v h₁ c hc) =
      transport D u w (h₁.trans h₂) c hc := by
  rw [transport, lift_transport, Category.assoc, theta_trans_assoc]
  rfl

/-- **Naturality of the transport** in the stage. -/
theorem comp_transport {T T' : 𝒯} (g : T' ⟶ T) (u v : T ⟶ U) (h : u ≫ e = v ≫ e)
    (c : T ⟶ (D.obj ()).left) (hc : c ≫ (D.obj ()).hom = u) :
    g ≫ transport D u v h c hc = transport D (g ≫ u) (g ≫ v)
      (by rw [Category.assoc, h, Category.assoc]) (g ≫ c) (by rw [Category.assoc, hc]) := by
  have k : g ≫ pullback.lift c (𝟙 T) (by rw [hc, Category.id_comp]) =
      pullback.lift (g ≫ c) (𝟙 T') (by rw [Category.assoc, hc, Category.id_comp]) ≫
        pullback.lift (f := (D.obj ()).hom) (g := u) (pullback.fst _ (g ≫ u))
          (pullback.snd _ (g ≫ u) ≫ g) (by rw [pullback.condition, Category.assoc]) := by
    apply pullback.hom_ext <;> simp
  rw [transport, transport, theta_comp, reassoc_of% k]

/-- **Morphisms of descent data commute with the transport.** -/
theorem theta_naturality {D₁ D₂ : Data e} (Φ : D₁ ⟶ D₂) {T : 𝒯} (u v : T ⟶ U)
    (h : u ≫ e = v ≫ e) :
    pullback.lift (pullback.fst _ u ≫ (Φ.hom ()).left) (pullback.snd _ u)
        (by rw [Category.assoc, Over.w (Φ.hom ()), pullback.condition]) ≫ theta D₂ u v h =
      theta D₁ u v h ≫ pullback.lift (pullback.fst _ v ≫ (Φ.hom ()).left) (pullback.snd _ v)
        (by rw [Category.assoc, Over.w (Φ.hom ()), pullback.condition]) :=
  congrArg CommaMorphism.left (Φ.comm (u ≫ e) (i₁ := ()) (i₂ := ()) u v rfl h.symm)

theorem transport_hom {D₁ D₂ : Data e} (Φ : D₁ ⟶ D₂) {T : 𝒯} (u v : T ⟶ U)
    (h : u ≫ e = v ≫ e) (c : T ⟶ (D₁.obj ()).left) (hc : c ≫ (D₁.obj ()).hom = u) :
    transport D₂ u v h (c ≫ (Φ.hom ()).left) (by rw [Category.assoc, Over.w (Φ.hom ()), hc]) =
      transport D₁ u v h c hc ≫ (Φ.hom ()).left := by
  have k : pullback.lift (c ≫ (Φ.hom ()).left) (𝟙 T)
      (by rw [Category.assoc, Over.w (Φ.hom ()), hc, Category.id_comp]) =
        pullback.lift c (𝟙 T) (by rw [hc, Category.id_comp]) ≫
          pullback.lift (pullback.fst _ u ≫ (Φ.hom ()).left) (pullback.snd _ u)
            (by rw [Category.assoc, Over.w (Φ.hom ()), pullback.condition]) := by
    apply pullback.hom_ext <;> simp
  rw [transport, transport, k, Category.assoc, reassoc_of% theta_naturality Φ u v h]
  simp

/-! ## The canonical descent data of a pulled-back object -/

section OfObj

variable (M : Over X)

variable (e) in
/-- The canonical descent data `e*M` of `M`. -/
abbrev ofObj : Data e := Pseudofunctor.DescentData.ofObj M

/-- The canonical descent data of `e*M` keep the element of `M`. -/
theorem ofObj_theta_fst {T : 𝒯} (u v : T ⟶ U) (h : u ≫ e = v ≫ e) :
    theta (ofObj e M) u v h ≫ pullback.fst _ v ≫ pullback.fst M.hom e =
      pullback.fst _ u ≫ pullback.fst M.hom e := by
  have e₁ := selfIndexingAlong_mapComp'_inv_left (𝟭 𝒯) e.op.toLoc u.op.toLoc (u ≫ e).op.toLoc
    rfl M
  have e₂ := selfIndexingAlong_mapComp'_hom_left (𝟭 𝒯) e.op.toLoc v.op.toLoc (u ≫ e).op.toLoc
    (by rw [h]; rfl) M
  rw [theta]
  erw [Pseudofunctor.DescentData.ofObj_hom, Over.comp_left, Category.assoc]
  erw [e₁, e₂, pullback.lift_fst_assoc, pullback.lift_fst, pullback.lift_fst]
  rfl

@[simp]
theorem ofObj_transport_fst {T : 𝒯} (u v : T ⟶ U) (h : u ≫ e = v ≫ e)
    (c : T ⟶ ((ofObj e M).obj ()).left)
    (hc : c ≫ ((ofObj e M).obj ()).hom = u) :
    transport (ofObj e M) u v h c hc ≫ pullback.fst M.hom e =
      c ≫ pullback.fst M.hom e := by
  rw [transport, Category.assoc, Category.assoc]
  erw [ofObj_theta_fst M u v h]
  rw [pullback.lift_fst_assoc]

end OfObj

/-! ## Morphisms of descent data are the maps respecting the transport -/

section Transport

/-- The transport depends only on its endpoints and its element. -/
theorem transport_congr {T : 𝒯} {u u' v v' : T ⟶ U} {c c' : T ⟶ (D.obj ()).left}
    (hu : u = u') (hv : v = v') (hcc : c = c') (h : u ≫ e = v ≫ e)
    (hc : c ≫ (D.obj ()).hom = u) (h' : u' ≫ e = v' ≫ e) (hc' : c' ≫ (D.obj ()).hom = u') :
    transport D u v h c hc = transport D u' v' h' c' hc' := by
  subst hu hv hcc
  rfl

/-- The descent morphism over `q` is `θ`. -/
theorem hom_left {T : 𝒯} (q : T ⟶ X) (u v : T ⟶ U) (hu : u ≫ e = q) (hv : v ≫ e = q) :
    (D.hom q (i₁ := ()) (i₂ := ()) u v hu hv).left = theta D u v (hu.trans hv.symm) := by
  subst hu
  rfl

/-- `θ_{u,v}`, read at the first projection, is the transport of the generic element. -/
@[reassoc]
theorem theta_fst {T : 𝒯} (u v : T ⟶ U) (h : u ≫ e = v ≫ e) :
    theta D u v h ≫ pullback.fst _ v =
      transport D (pullback.snd (D.obj ()).hom u ≫ u) (pullback.snd (D.obj ()).hom u ≫ v)
        (by rw [Category.assoc, h, Category.assoc]) (pullback.fst _ u) pullback.condition := by
  have k : pullback.lift (pullback.fst (D.obj ()).hom u) (𝟙 _)
        (by rw [Category.id_comp, pullback.condition]) ≫
      pullback.lift (f := (D.obj ()).hom) (g := u)
        (pullback.fst (D.obj ()).hom (pullback.snd (D.obj ()).hom u ≫ u))
        (pullback.snd (D.obj ()).hom (pullback.snd (D.obj ()).hom u ≫ u) ≫
          pullback.snd (D.obj ()).hom u)
        (by rw [pullback.condition, Category.assoc]) = 𝟙 _ := by
    apply pullback.hom_ext <;> simp
  rw [transport, theta_comp D (pullback.snd (D.obj ()).hom u) u v h, reassoc_of% k]

/-- **Maps respecting the transport respect the descent isomorphisms**: a map of the underlying
objects commuting with every `θ_{u,v}` satisfies the compatibility of a morphism of descent
data. -/
theorem comm_of_transport {D₁ D₂ : Data e} (ψ : D₁.obj () ⟶ D₂.obj ())
    (hψ : ∀ {T : 𝒯} (u v : T ⟶ U) (h : u ≫ e = v ≫ e) (c : T ⟶ (D₁.obj ()).left)
      (hc : c ≫ (D₁.obj ()).hom = u),
      transport D₂ u v h (c ≫ ψ.left) (by rw [Category.assoc, Over.w ψ, hc]) =
        transport D₁ u v h c hc ≫ ψ.left)
    ⦃Y : 𝒯⦄ (q : Y ⟶ X) (f₁ f₂ : Y ⟶ U) (hf₁ : f₁ ≫ e = q) (hf₂ : f₂ ≫ e = q) :
    ((selfIndexing 𝒯).map f₁.op.toLoc).toFunctor.map ψ ≫
        D₂.hom q (i₁ := ()) (i₂ := ()) f₁ f₂ hf₁ hf₂ =
      D₁.hom q (i₁ := ()) (i₂ := ()) f₁ f₂ hf₁ hf₂ ≫
        ((selfIndexing 𝒯).map f₂.op.toLoc).toFunctor.map ψ := by
  subst hf₁
  have h : f₁ ≫ e = f₂ ≫ e := hf₂.symm
  have w₁ : (pullback.fst (D₁.obj ()).hom f₁ ≫ ψ.left) ≫ (D₂.obj ()).hom =
      pullback.snd (D₁.obj ()).hom f₁ ≫ f₁ := by
    rw [Category.assoc, Over.w ψ, pullback.condition]
  have w₂ : (pullback.fst (D₁.obj ()).hom f₂ ≫ ψ.left) ≫ (D₂.obj ()).hom =
      pullback.snd (D₁.obj ()).hom f₂ ≫ f₂ := by
    rw [Category.assoc, Over.w ψ, pullback.condition]
  have k : (pullback.lift _ _ w₁ ≫ theta D₂ f₁ f₂ h) ≫ pullback.fst _ f₂ =
      (theta D₁ f₁ f₂ h ≫ pullback.lift _ _ w₂) ≫ pullback.fst _ f₂ := by
    rw [Category.assoc, Category.assoc, pullback.lift_fst, theta_fst, comp_transport,
      theta_fst_assoc, ← hψ]
    exact transport_congr D₂ (pullback.lift_snd_assoc _ _ _ _)
      (pullback.lift_snd_assoc _ _ _ _) (pullback.lift_fst _ _ _) _ _ _ _
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · exact k
  · exact (Over.w (((selfIndexing 𝒯).map f₁.op.toLoc).toFunctor.map ψ ≫
      D₂.hom (f₁ ≫ e) (i₁ := ()) (i₂ := ()) f₁ f₂ rfl hf₂)).trans
      (Over.w (D₁.hom (f₁ ≫ e) (i₁ := ()) (i₂ := ()) f₁ f₂ rfl hf₂ ≫
        ((selfIndexing 𝒯).map f₂.op.toLoc).toFunctor.map ψ)).symm

/-- **A morphism of descent data** from a map of the underlying objects respecting the
transport. Together with `transport_hom`, the morphisms of descent data are exactly the maps
respecting the descent isomorphisms. -/
def homMk {D₁ D₂ : Data e} (ψ : D₁.obj () ⟶ D₂.obj ())
    (hψ : ∀ {T : 𝒯} (u v : T ⟶ U) (h : u ≫ e = v ≫ e) (c : T ⟶ (D₁.obj ()).left)
      (hc : c ≫ (D₁.obj ()).hom = u),
      transport D₂ u v h (c ≫ ψ.left) (by rw [Category.assoc, Over.w ψ, hc]) =
        transport D₁ u v h c hc ≫ ψ.left) : D₁ ⟶ D₂ where
  hom _ := ψ
  comm := by
    rintro Y q ⟨⟩ ⟨⟩ f₁ f₂ hf₁ hf₂
    exact comm_of_transport ψ hψ q f₁ f₂ hf₁ hf₂

end Transport

/-! ## Full faithfulness -/

section FullyFaithful

theorem toDescentData_map_left_fst {M N : Over X} (φ : M ⟶ N) :
    ((((selfIndexing 𝒯).toDescentData (fun _ : Unit => e)).map φ).hom ()).left ≫
        pullback.fst N.hom e = pullback.fst M.hom e ≫ φ.left :=
  pullback.lift_fst _ _ _

theorem ofObj_hom_snd {M N : Over X} (Φ : ofObj e M ⟶ ofObj e N) :
    (Φ.hom ()).left ≫ pullback.snd N.hom e = pullback.snd M.hom e :=
  Over.w (Φ.hom ())

/-- **A compatible local map respects the kernel pair**: two elements of `e*M` with the same
image in `M` have the same image in `N` under a morphism of descent data `e*M → e*N`. -/
theorem ofObj_hom_descends {M N : Over X} (Φ : ofObj e M ⟶ ofObj e N) {T : 𝒯}
    (k₁ k₂ : T ⟶ pullback M.hom e)
    (hk : k₁ ≫ pullback.fst M.hom e = k₂ ≫ pullback.fst M.hom e) :
    k₁ ≫ (Φ.hom ()).left ≫ pullback.fst N.hom e = k₂ ≫ (Φ.hom ()).left ≫ pullback.fst N.hom e := by
  have huv : (k₁ ≫ pullback.snd M.hom e) ≫ e = (k₂ ≫ pullback.snd M.hom e) ≫ e := by
    simp only [Category.assoc, ← pullback.condition, reassoc_of% hk]
  have hk₂ : k₂ = transport (ofObj e M) _ _ huv k₁ rfl := by
    apply pullback.hom_ext
    · exact hk.symm.trans (ofObj_transport_fst M _ _ huv k₁ rfl).symm
    · exact (transport_over (ofObj e M) _ _ huv k₁ rfl).symm
  have k₃ := transport_hom Φ _ _ huv k₁ rfl
  have k₄ := ofObj_transport_fst N _ _ huv (k₁ ≫ (Φ.hom ()).left)
    (by rw [Category.assoc, Over.w (Φ.hom ())]; rfl)
  calc k₁ ≫ (Φ.hom ()).left ≫ pullback.fst N.hom e
      = (k₁ ≫ (Φ.hom ()).left) ≫ pullback.fst N.hom e := (Category.assoc _ _ _).symm
    _ = transport (ofObj e N) _ _ huv (k₁ ≫ (Φ.hom ()).left) _ ≫ pullback.fst N.hom e := k₄.symm
    _ = (transport (ofObj e M) _ _ huv k₁ rfl ≫ (Φ.hom ()).left) ≫ pullback.fst N.hom e :=
        congrArg (· ≫ pullback.fst N.hom e) k₃
    _ = k₂ ≫ (Φ.hom ()).left ≫ pullback.fst N.hom e :=
        (Category.assoc _ _ _).trans
          (congrArg (· ≫ (Φ.hom ()).left ≫ pullback.fst N.hom e) hk₂.symm)

variable [IsRegularEpi e]

/-- **Faithfulness** of pullback to descent data along a regular epimorphism. -/
instance faithful : ((selfIndexing 𝒯).toDescentData (fun _ : Unit => e)).Faithful where
  map_injective {M N} φ ψ hφψ := by
    apply Over.OverMorphism.ext
    rw [← cancel_epi (pullback.fst M.hom e), ← toDescentData_map_left_fst,
      ← toDescentData_map_left_fst, hφψ]

/-- **Fullness**: a morphism of descent data descends uniquely through the quotient
`e*M ↠ M`. -/
instance full : ((selfIndexing 𝒯).toDescentData (fun _ : Unit => e)).Full where
  map_surjective {M N} Φ := by
    obtain ⟨h, hh, -⟩ := (InternalLogic.descends_iff (pullback.fst M.hom e)
      ((Φ.hom ()).left ≫ pullback.fst N.hom e : pullback M.hom e ⟶ N.left)).2
        (ofObj_hom_descends Φ _ _ pullback.condition)
    have hw : h ≫ N.hom = M.hom := by
      rw [← cancel_epi (pullback.fst M.hom e), reassoc_of% hh,
        pullback.condition (f := N.hom) (g := e), ← Category.assoc, ofObj_hom_snd Φ,
        pullback.condition]
    refine ⟨Over.homMk h hw, ?_⟩
    apply Pseudofunctor.DescentData.hom_ext
    rintro ⟨⟩
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · exact (toDescentData_map_left_fst (Over.homMk h hw)).trans hh
    · exact (Over.w _).trans (Over.w (Φ.hom ())).symm

/-- **Isomorphisms are checked after pullback** along a regular epimorphism: a map of `𝒯/X`
whose pullback along `e` is invertible is invertible. -/
theorem isIso_of_isIso_pullback {M N : Over X} (φ : M ⟶ N) [IsIso ((Over.pullback e).map φ)] :
    IsIso φ := by
  let I := Pseudofunctor.DescentData.isoMk
    (D₁ := ((selfIndexing 𝒯).toDescentData (fun _ : Unit => e)).obj M)
    (D₂ := ((selfIndexing 𝒯).toDescentData (fun _ : Unit => e)).obj N)
    (fun _ => asIso ((Over.pullback e).map φ))
    (fun _ q _ _ f₁ f₂ hf₁ hf₂ =>
      (((selfIndexing 𝒯).toDescentData (fun _ : Unit => e)).map φ).comm q f₁ f₂ hf₁ hf₂)
  have hI : I.hom = ((selfIndexing 𝒯).toDescentData (fun _ : Unit => e)).map φ :=
    Pseudofunctor.DescentData.hom_ext (fun _ => rfl)
  have : IsIso (((selfIndexing 𝒯).toDescentData (fun _ : Unit => e)).map φ) := by
    rw [← hI]
    infer_instance
  exact isIso_of_fully_faithful ((selfIndexing 𝒯).toDescentData (fun _ : Unit => e)) φ

/-- Pullback along a regular epimorphism is faithful. -/
instance faithful_pullback : (Over.pullback e).Faithful where
  map_injective {_ _} _ _ h :=
    ((selfIndexing 𝒯).toDescentData (fun _ : Unit => e)).map_injective
      (Pseudofunctor.DescentData.hom_ext (fun _ => h))

instance reflectsIsomorphisms_pullback : (Over.pullback e).ReflectsIsomorphisms where
  reflects φ _ := isIso_of_isIso_pullback (e := e) φ

/-- **Monomorphisms are checked after pullback** along a regular epimorphism. -/
theorem mono_iff_mono_pullback {M N : Over X} (φ : M ⟶ N) :
    Mono φ ↔ Mono ((Over.pullback e).map φ) :=
  ⟨fun _ => inferInstance, fun h => (Over.pullback e).mono_of_mono_map h⟩

/-- **Finite limits are checked after pullback** along a regular epimorphism. -/
instance reflectsFiniteLimits_pullback : ReflectsFiniteLimits (Over.pullback e) where
  reflects _ _ _ := reflectsLimitsOfShape_of_reflectsIsomorphisms

end FullyFaithful

/-- The object over `U` of descent data, as a functor. -/
@[simps]
def evalObj : Data e ⥤ Over U where
  obj D := D.obj ()
  map φ := φ.hom ()

end Regular

/-! ## Effectiveness: the quotient of the displayed equivalence relation -/

section Exact

variable [EffectiveTopos.ExactCategory 𝒯] {U X : 𝒯} {e : U ⟶ X} (D : Data e)

/-- The second leg `(c, v) ↦ θ_{q_U c, v}(c)` of the relation `∼`, on the object
`C_U ×_X U` of pairs `(c, v)` with `e(q_U c) = e v`. -/
def act : pullback ((D.obj ()).hom ≫ e) e ⟶ (D.obj ()).left :=
  transport D (pullback.fst ((D.obj ()).hom ≫ e) e ≫ (D.obj ()).hom)
    (pullback.snd ((D.obj ()).hom ≫ e) e) (by rw [Category.assoc, pullback.condition])
    (pullback.fst ((D.obj ()).hom ≫ e) e) rfl

@[reassoc (attr := simp)]
theorem act_over : act D ≫ (D.obj ()).hom = pullback.snd ((D.obj ()).hom ≫ e) e :=
  transport_over D _ _ _ _ _

/-- The relation leg at a generalized pair. -/
theorem comp_act {T : 𝒯} (k : T ⟶ pullback ((D.obj ()).hom ≫ e) e) (u v : T ⟶ U)
    (c : T ⟶ (D.obj ()).left) (hu : k ≫ pullback.fst _ _ ≫ (D.obj ()).hom = u)
    (hv : k ≫ pullback.snd _ _ = v) (hcc : k ≫ pullback.fst _ _ = c) (h : u ≫ e = v ≫ e)
    (hc : c ≫ (D.obj ()).hom = u) : k ≫ act D = transport D u v h c hc := by
  rw [act, comp_transport]
  subst hu hv hcc
  rfl

/-- The transitivity of `∼` on generalized pairs, from the cocycle equation. -/
theorem act_trans {T : 𝒯} (k₁ k₂ k : T ⟶ pullback ((D.obj ()).hom ≫ e) e)
    (h₁₂ : k₁ ≫ act D = k₂ ≫ pullback.fst _ _)
    (hk₁ : k ≫ pullback.fst _ _ = k₁ ≫ pullback.fst _ _)
    (hk₂ : k ≫ pullback.snd _ _ = k₂ ≫ pullback.snd _ _) :
    k ≫ act D = k₂ ≫ act D := by
  have hu₂ : k₂ ≫ pullback.fst _ _ ≫ (D.obj ()).hom = k₁ ≫ pullback.snd _ _ := by
    rw [← reassoc_of% h₁₂, act_over]
  have e₂ : (k₂ ≫ pullback.fst ((D.obj ()).hom ≫ e) e ≫ (D.obj ()).hom) ≫ e =
      (k₂ ≫ pullback.snd ((D.obj ()).hom ≫ e) e) ≫ e := by
    simp only [Category.assoc, pullback.condition]
  have e₁ : (k₁ ≫ pullback.fst ((D.obj ()).hom ≫ e) e ≫ (D.obj ()).hom) ≫ e =
      (k₁ ≫ pullback.snd ((D.obj ()).hom ≫ e) e) ≫ e := by
    simp only [Category.assoc, pullback.condition]
  have e₁₂ : (k₁ ≫ pullback.snd ((D.obj ()).hom ≫ e) e) ≫ e =
      (k₂ ≫ pullback.snd ((D.obj ()).hom ≫ e) e) ≫ e := by
    rw [← hu₂, e₂]
  have a₁ := comp_act D k₁ _ _ _ rfl rfl rfl e₁ (Category.assoc _ _ _)
  rw [comp_act D k₂ _ _ _ hu₂ rfl (h₁₂.symm.trans a₁) e₁₂
      (transport_over D _ _ e₁ _ (Category.assoc _ _ _)), transport_trans,
    comp_act D k _ _ _ (by rw [reassoc_of% hk₁]) hk₂ hk₁ (e₁.trans e₁₂) (Category.assoc _ _ _)]

/-- A composite pair `(θ_{q_U c, v}(c), w)` lies over `X`. -/
theorem pairs_condition {T : 𝒯} (k₁ k₂ : T ⟶ pullback ((D.obj ()).hom ≫ e) e)
    (h : k₁ ≫ act D = k₂ ≫ pullback.fst _ _) :
    (k₁ ≫ pullback.fst _ _) ≫ (D.obj ()).hom ≫ e = (k₂ ≫ pullback.snd _ _) ≫ e := by
  have e₁ : k₁ ≫ pullback.fst ((D.obj ()).hom ≫ e) e ≫ (D.obj ()).hom ≫ e =
      k₁ ≫ act D ≫ (D.obj ()).hom ≫ e := by
    rw [act_over_assoc, pullback.condition]
  simp only [Category.assoc]
  rw [e₁, reassoc_of% h, pullback.condition]

/-- The diagonal pair `c ↦ (c, q_U c)`. -/
def diagPair : (D.obj ()).left ⟶ pullback ((D.obj ()).hom ≫ e) e :=
  pullback.lift (𝟙 _) (D.obj ()).hom (by rw [Category.id_comp])

/-- The swapped pair `(c, v) ↦ (θ_{q_U c, v}(c), q_U c)`. -/
def swapPair : pullback ((D.obj ()).hom ≫ e) e ⟶ pullback ((D.obj ()).hom ≫ e) e :=
  pullback.lift (act D) (pullback.fst _ _ ≫ (D.obj ()).hom)
    (by rw [act_over_assoc, ← pullback.condition, Category.assoc])

/-- **The equivalence relation `c ∼ d`** of the proof (i):
`e(q_U c) = e(q_U d)` and `θ_{q_U c, q_U d}(c) = d`. The identity, inverse and cocycle
equations give reflexivity, symmetry and transitivity. -/
def relation : EquivalenceRelation (pullback.fst ((D.obj ()).hom ≫ e) e) (act D) where
  right_cancellation _ f g h₁ h₂ := by
    apply pullback.hom_ext h₁
    have := h₂ =≫ (D.obj ()).hom
    simpa only [Category.assoc, act_over] using this
  r := diagPair D
  reflexivity₁ := pullback.lift_fst _ _ _
  reflexivity₂ := by
    rw [comp_act D (diagPair D) (D.obj ()).hom (D.obj ()).hom (𝟙 _)
      (by rw [diagPair, pullback.lift_fst_assoc, Category.id_comp]) (pullback.lift_snd _ _ _)
      (pullback.lift_fst _ _ _) rfl (Category.id_comp _), transport_self]
  s := swapPair D
  symmetry₁ := pullback.lift_fst _ _ _
  symmetry₂ := by
    rw [comp_act D (swapPair D) (pullback.snd _ _) (pullback.fst _ _ ≫ (D.obj ()).hom) (act D)
      (by rw [swapPair, pullback.lift_fst_assoc, act_over]) (pullback.lift_snd _ _ _)
      (pullback.lift_fst _ _ _) (by rw [← pullback.condition, Category.assoc]) (act_over D)]
    exact (transport_trans D _ _ _ _ _ _ _).trans (transport_self D _ _ _ _)
  c := PullbackCone.mk _ _ (pullback.condition (f := act D)
    (g := pullback.fst ((D.obj ()).hom ≫ e) e))
  isLimit := pullbackIsPullback _ _
  t := pullback.lift (pullback.fst (act D) (pullback.fst _ _) ≫ pullback.fst _ _)
    (pullback.snd (act D) (pullback.fst _ _) ≫ pullback.snd _ _)
    (pairs_condition D _ _ pullback.condition)
  transitivity₁ := pullback.lift_fst _ _ _
  transitivity₂ := act_trans D _ _ _ pullback.condition (pullback.lift_fst _ _ _)
    (pullback.lift_snd _ _ _)

/-- **The quotient `C = C_U/∼`**, supplied by exactness. -/
def quot : EffectiveEquivalenceRelation (pullback.fst ((D.obj ()).hom ≫ e) e) (act D) :=
  EffectiveTopos.ExactCategory.quotient (relation D)

theorem fst_π : pullback.fst ((D.obj ()).hom ≫ e) e ≫ (quot D).π = act D ≫ (quot D).π :=
  (quot D).isPushout.w

/-- **The descended map `q : C → X`** of `e q_U`. -/
def descMap : (quot D).B ⟶ X :=
  (Cofork.IsColimit.desc' (EffectiveEquivalenceRelation.isCoequalizer _ _ (quot D))
    ((D.obj ()).hom ≫ e) (by rw [act_over_assoc, pullback.condition])).1

@[reassoc (attr := simp)]
theorem π_descMap : (quot D).π ≫ descMap D = (D.obj ()).hom ≫ e :=
  (Cofork.IsColimit.desc' (EffectiveEquivalenceRelation.isCoequalizer _ _ (quot D))
    ((D.obj ()).hom ≫ e) (by rw [act_over_assoc, pullback.condition])).2

/-- **The descended object** `q : C → X`. -/
abbrev descended : Over X := Over.mk (descMap D)

/-- The comparison `C_U → C ×_X U`. -/
def kappa : (D.obj ()).left ⟶ pullback (descMap D) e :=
  pullback.lift (quot D).π (D.obj ()).hom (π_descMap D)

@[reassoc (attr := simp)]
theorem kappa_fst : kappa D ≫ pullback.fst (descMap D) e = (quot D).π := pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem kappa_snd : kappa D ≫ pullback.snd (descMap D) e = (D.obj ()).hom :=
  pullback.lift_snd _ _ _

/-- `γ : C_U ×_X U → C ×_X U`, `(c, v) ↦ ([c], v)`. -/
def gamma : pullback ((D.obj ()).hom ≫ e) e ⟶ pullback (descMap D) e :=
  pullback.lift (pullback.fst _ _ ≫ (quot D).π) (pullback.snd _ _)
    (by rw [Category.assoc, π_descMap, pullback.condition])

@[reassoc (attr := simp)]
theorem gamma_fst : gamma D ≫ pullback.fst (descMap D) e =
    pullback.fst ((D.obj ()).hom ≫ e) e ≫ (quot D).π := pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem gamma_snd : gamma D ≫ pullback.snd (descMap D) e =
    pullback.snd ((D.obj ()).hom ≫ e) e := pullback.lift_snd _ _ _

/-- `γ` is the base change of the quotient map along `C ×_X U → C`. -/
theorem gamma_isPullback : IsPullback (gamma D) (pullback.fst ((D.obj ()).hom ≫ e) e)
    (pullback.fst (descMap D) e) (quot D).π := by
  have outer : IsPullback (gamma D ≫ pullback.snd (descMap D) e)
      (pullback.fst ((D.obj ()).hom ≫ e) e) e ((quot D).π ≫ descMap D) := by
    rw [gamma_snd, π_descMap]
    exact (IsPullback.of_hasPullback _ _).flip
  exact IsPullback.of_right outer (gamma_fst D) (IsPullback.of_hasPullback _ _).flip

instance isRegularEpi_gamma : IsRegularEpi (gamma D) := by
  apply Regular.regularEpiIsStableUnderBaseChange.of_isPullback (gamma_isPullback D).flip
  dsimp [MorphismProperty.regularEpi]
  infer_instance

/-- The relation leg is constant on the fibres of `γ`. -/
theorem act_descends : pullback.fst (gamma D) (gamma D) ≫ act D =
    pullback.snd (gamma D) (gamma D) ≫ act D := by
  have h₁ : (pullback.fst (gamma D) (gamma D) ≫ pullback.fst ((D.obj ()).hom ≫ e) e) ≫
      (quot D).π = (pullback.snd (gamma D) (gamma D) ≫ pullback.fst _ _) ≫ (quot D).π := by
    simpa only [Category.assoc, gamma_fst] using
      pullback.condition (f := gamma D) (g := gamma D) =≫ pullback.fst (descMap D) e
  have h₂ : pullback.fst (gamma D) (gamma D) ≫ pullback.snd ((D.obj ()).hom ≫ e) e =
      pullback.snd (gamma D) (gamma D) ≫ pullback.snd _ _ := by
    simpa only [Category.assoc, gamma_snd] using
      pullback.condition (f := gamma D) (g := gamma D) =≫ pullback.snd (descMap D) e
  exact act_trans D ((quot D).isKernelPair.lift _ _ h₁) _ _
    ((quot D).isKernelPair.lift_snd _ _ h₁) ((quot D).isKernelPair.lift_fst _ _ h₁).symm h₂

/-- **The inverse comparison** `C ×_X U → C_U`, descended from `(c, v) ↦ θ_{q_U c, v}(c)`
along `γ`: locally represent a class by `c` over `q_U c` and transport it to `v`. -/
def iota : pullback (descMap D) e ⟶ (D.obj ()).left :=
  ((InternalLogic.descends_iff (gamma D) (act D)).2 (act_descends D)).exists.choose

@[reassoc (attr := simp)]
theorem gamma_iota : gamma D ≫ iota D = act D :=
  ((InternalLogic.descends_iff (gamma D) (act D)).2 (act_descends D)).exists.choose_spec

theorem diagPair_gamma : diagPair D ≫ gamma D = kappa D := by
  apply pullback.hom_ext <;> simp [diagPair]

theorem kappa_iota : kappa D ≫ iota D = 𝟙 _ := by
  rw [← diagPair_gamma, Category.assoc, gamma_iota]
  exact (relation D).reflexivity₂

theorem iota_kappa : iota D ≫ kappa D = 𝟙 _ := by
  rw [← cancel_epi (gamma D), reassoc_of% gamma_iota D, Category.comp_id]
  apply pullback.hom_ext <;> simp [fst_π]

instance : IsIso (kappa D) := ⟨iota D, kappa_iota D, iota_kappa D⟩

/-- **The descent isomorphism preserves classes**: `[θ_{u,v} c] = [c]`. -/
theorem transport_π {T : 𝒯} (u v : T ⟶ U) (h : u ≫ e = v ≫ e) (c : T ⟶ (D.obj ()).left)
    (hc : c ≫ (D.obj ()).hom = u) :
    transport D u v h c hc ≫ (quot D).π = c ≫ (quot D).π := by
  have hk : c ≫ (D.obj ()).hom ≫ e = v ≫ e := by rw [reassoc_of% hc, h]
  rw [← comp_act D (pullback.lift c v hk) u v c (by rw [pullback.lift_fst_assoc, hc])
    (pullback.lift_snd _ _ _) (pullback.lift_fst _ _ _) h hc, Category.assoc, ← fst_π,
    pullback.lift_fst_assoc]

/-- **The comparison `C_U ≅ C ×_X U`** of the cartesian square of the proof, over `U`. -/
def objIso : D.obj () ≅
    (((selfIndexing 𝒯).toDescentData (fun _ : Unit => e)).obj (descended D)).obj () :=
  Over.isoMk ⟨kappa D, iota D, kappa_iota D, iota_kappa D⟩ (kappa_snd D)

/-- **The reconstructed descent isomorphism is the specified one**, through `κ`. -/
theorem transport_kappa {T : 𝒯} (u v : T ⟶ U) (h : u ≫ e = v ≫ e) (c : T ⟶ (D.obj ()).left)
    (hc : c ≫ (D.obj ()).hom = u)
    (hc' : (c ≫ kappa D) ≫ ((ofObj e (descended D)).obj ()).hom = u) :
    transport D u v h c hc ≫ kappa D =
      transport (ofObj e (descended D)) u v h (c ≫ kappa D) hc' := by
  apply pullback.hom_ext
  · have h₁ := ofObj_transport_fst (descended D) u v h (c ≫ kappa D) hc'
    rw [Category.assoc, kappa_fst, transport_π]
    exact ((Category.assoc _ _ _).trans (c ≫= kappa_fst D)).symm.trans h₁.symm
  · rw [Category.assoc, kappa_snd, transport_over]
    exact (transport_over (ofObj e (descended D)) u v h (c ≫ kappa D) hc').symm

theorem transport_iota {T : 𝒯} (u v : T ⟶ U) (h : u ≫ e = v ≫ e)
    (c : T ⟶ ((ofObj e (descended D)).obj ()).left)
    (hc : c ≫ ((ofObj e (descended D)).obj ()).hom = u)
    (hc₁ : (c ≫ iota D) ≫ (D.obj ()).hom = u) :
    transport D u v h (c ≫ iota D) hc₁ = transport (ofObj e (descended D)) u v h c hc ≫ iota D := by
  have hck : (c ≫ iota D) ≫ kappa D = c :=
    ((Category.assoc _ _ _).trans (c ≫= iota_kappa D)).trans (Category.comp_id _)
  have hc' : ((c ≫ iota D) ≫ kappa D) ≫ ((ofObj e (descended D)).obj ()).hom = u :=
    (congrArg (· ≫ ((ofObj e (descended D)).obj ()).hom) hck).trans hc
  have k := transport_kappa D u v h (c ≫ iota D) hc₁ hc'
  have k' := transport_congr (ofObj e (descended D)) rfl rfl hck h hc' h hc
  apply (cancel_mono (kappa D)).1
  exact k.trans (k'.trans (((Category.assoc _ _ _).trans
    ((transport (ofObj e (descended D)) u v h c hc) ≫= iota_kappa D)).trans
      (Category.comp_id _)).symm)

/-- **Effectiveness**: descent data are isomorphic to the pullback of their quotient. -/
def descendedIso :
    ((selfIndexing 𝒯).toDescentData (fun _ : Unit => e)).obj (descended D) ≅ D :=
  Pseudofunctor.DescentData.isoMk (fun _ => (objIso D).symm) (by
    rintro Y q ⟨⟩ ⟨⟩ f₁ f₂ hf₁ hf₂
    exact comm_of_transport (objIso D).symm.hom
      (fun u v h c hc => transport_iota D u v h c hc _) q f₁ f₂ hf₁ hf₂)

/-- **Essential surjectivity** of pullback to descent data. -/
instance essSurj : ((selfIndexing 𝒯).toDescentData (fun _ : Unit => e)).EssSurj where
  mem_essImage D := ⟨descended D, ⟨descendedIso D⟩⟩

/-- The quotient of a presentation with descent data is a presentation. -/
theorem isRegularEpi_descMap [IsRegularEpi e] [IsRegularEpi (D.obj ()).hom] :
    IsRegularEpi (descMap D) := by
  have : StrongEpi ((quot D).π ≫ descMap D) := by
    rw [π_descMap]
    infer_instance
  have := strongEpi_of_strongEpi (quot D).π (descMap D)
  infer_instance

end Exact

/-! ## Proposition 38.9 -/

section Statement

variable [EffectiveTopos.ExactCategory 𝒯] {U X : 𝒯} (e : U ⟶ X) [IsRegularEpi e]

instance isEquivalence : ((selfIndexing 𝒯).toDescentData (fun _ : Unit => e)).IsEquivalence where

/-- **Proposition 38.9**: pullback identifies `𝒯/X` with the descent data along a regular
epimorphism `e : U ↠ X` of a Barr-exact category. -/
noncomputable def equivalence : Over X ≌ Data e :=
  ((selfIndexing 𝒯).toDescentData (fun _ : Unit => e)).asEquivalence

/-- **Effective descent along `e`**, in the form of `Pseudofunctor.IsStackFor`. -/
theorem isStackFor : (selfIndexing 𝒯).IsStackFor (Presieve.singleton e) := by
  rw [← Presieve.ofArrows_pUnit.{0}, Pseudofunctor.isStackFor_ofArrows_iff]
  infer_instance

/-- The kernel pair `U ×_X U` of `e`, as a chosen pullback. -/
@[simps]
noncomputable def kernelPair : ChosenPullback e e where
  pullback := pullback e e
  p₁ := pullback.fst e e
  p₂ := pullback.snd e e
  condition := pullback.condition
  isLimit := pullbackIsPullback e e

/-- The triple fibre product `U ×_X U ×_X U` of `e`. -/
noncomputable def kernelTriple : ChosenPullback₃ (kernelPair e) (kernelPair e) (kernelPair e) where
  chosenPullback :=
    { pullback := pullback (pullback.snd e e) (pullback.fst e e)
      p₁ := pullback.fst _ _
      p₂ := pullback.snd _ _
      condition := pullback.condition
      isLimit := pullbackIsPullback _ _ }
  l :=
    { f := pullback.lift (pullback.fst (pullback.snd e e) (pullback.fst e e) ≫ pullback.fst e e)
        (pullback.snd (pullback.snd e e) (pullback.fst e e) ≫ pullback.snd e e) (by
          simp only [Category.assoc]
          rw [pullback.condition (f := e) (g := e), pullback.condition_assoc,
            pullback.condition (f := e) (g := e)])
      f_p₁ := pullback.lift_fst _ _ _
      f_p₂ := pullback.lift_snd _ _ _
      f_p := by
        change _ ≫ pullback.fst e e ≫ e =
          pullback.fst (pullback.snd e e) (pullback.fst e e) ≫ pullback.fst e e ≫ e
        rw [pullback.lift_fst_assoc, Category.assoc] }

/-- **Descent data in the literal form** of Proposition 38.9: an object `C_U` over `U` with a
morphism between its two pullbacks to `U ×_X U`, satisfying the identity equation on the
diagonal and the cocycle equation on `U ×_X U ×_X U` (so that it is an isomorphism). Morphisms
are the maps respecting it. -/
abbrev Data' :=
  (selfIndexing 𝒯).DescentData' (f := fun _ : Unit => e) (fun _ _ => kernelPair e)
    (fun _ _ _ => kernelTriple e)

/-- **Proposition 38.9, in the literal form**: pullback identifies `𝒯/X` with the objects over
`U` equipped with an isomorphism between their two pullbacks to `U ×_X U` satisfying the cocycle
equation. -/
noncomputable def equivalence' : Over X ≌ Data' e :=
  (equivalence e).trans (Pseudofunctor.DescentData'.descentDataEquivalence _ _ _).symm

/-! ### Presentations -/

/-- **Presentations with descent data**: descent data along `e` whose object is a presentation
`C_U ↠ U`. -/
abbrev PresData := ObjectProperty.FullSubcategory fun D : Data e => IsRegularEpi (D.obj ()).hom

instance : ObjectProperty.IsClosedUnderIsomorphisms
    (fun D : Data e => IsRegularEpi (D.obj ()).hom) where
  of_iso {D₁ D₂} i (h : IsRegularEpi (D₁.obj ()).hom) := by
    show IsRegularEpi (D₂.obj ()).hom
    have : IsIso (i.inv.hom ()) := inferInstanceAs (IsIso ((evalObj (e := e)).map i.inv))
    have : IsIso (i.inv.hom ()).left :=
      inferInstanceAs (IsIso ((Over.forget U).map (i.inv.hom ())))
    rw [← Over.w (i.inv.hom ())]
    infer_instance

/-- **Being a presentation is local**: `M → X` is a regular epimorphism iff its pullback along
`e` is. -/
theorem isRegularEpi_iff_pullback (M : Over X) :
    IsRegularEpi M.hom ↔ IsRegularEpi (pullback.snd M.hom e) := by
  constructor
  · intro
    infer_instance
  · intro
    have : StrongEpi (pullback.fst M.hom e ≫ M.hom) := by
      rw [pullback.condition]
      infer_instance
    have := strongEpi_of_strongEpi (pullback.fst M.hom e) M.hom
    infer_instance

/-- **Proposition 38.9, presentations**: pullback identifies `Pres(𝒯)_X` with the presentations
`C_U ↠ U` with descent data along `e`. -/
noncomputable def presEquivalence : PresAt X ≌ PresData e :=
  (equivalence e).congrFullSubcategory (Q := fun D : Data e => IsRegularEpi (D.obj ()).hom)
    (funext fun M => propext (isRegularEpi_iff_pullback e M).symm)

/-- Presentations with descent data in the literal form. -/
abbrev PresData' :=
  ObjectProperty.FullSubcategory fun D : Data' e => IsRegularEpi (D.obj ()).hom

/-- **Proposition 38.9, presentations, in the literal form**: `Pres(𝒯)_X` is equivalent to the
presentations `C_U ↠ U` equipped with an isomorphism between their two pullbacks to `U ×_X U`
satisfying the cocycle equation; morphisms are the maps respecting it. -/
noncomputable def presEquivalence' : PresAt X ≌ PresData' e :=
  (presEquivalence e).trans
    (Equivalence.congrFullSubcategory (Pseudofunctor.DescentData'.descentDataEquivalence _
      (fun (_ : Unit) (_ : Unit) => kernelPair e) (fun _ _ _ => kernelTriple e))
      (Q := fun D : Data e => IsRegularEpi (D.obj ()).hom) rfl).symm

/-! ### Diagrams and partial maps -/

/-- **Diagrams descend with their equations**: diagrams of shape `J` in `𝒯/X` (names,
interpretation maps and the equations between them) are the diagrams of descent data along
`e`. -/
noncomputable def diagramEquivalence (J : Type*) [Category* J] :
    (J ⥤ Over X) ≌ (J ⥤ Data e) :=
  (equivalence e).congrRight

/-- **Diagrams of presentations descend with their equations.** -/
noncomputable def presDiagramEquivalence (J : Type*) [Category* J] :
    (J ⥤ PresAt X) ≌ (J ⥤ PresData e) :=
  (presEquivalence e).congrRight

/-- **A partial map retains its actual domain mono**: a domain–value span `A ↩ D → B` of
descent data whose domain leg is monic over `U` descends to a span in `𝒯/X` whose domain leg is
monic. -/
theorem mono_descended_span (S : WalkingSpan ⥤ Data e)
    [Mono ((S.map WalkingSpan.Hom.fst).hom ())] :
    Mono (((diagramEquivalence e WalkingSpan).inverse.obj S).map WalkingSpan.Hom.fst) := by
  rw [mono_iff_mono_pullback (e := e)]
  let c := (diagramEquivalence e WalkingSpan).counitIso.app S
  have h₀ : Mono ((evalObj (e := e)).map (S.map WalkingSpan.Hom.fst)) :=
    inferInstanceAs (Mono ((S.map WalkingSpan.Hom.fst).hom ()))
  have h₁ : Mono ((evalObj (e := e)).map (c.hom.app WalkingSpan.zero) ≫
      (evalObj (e := e)).map (S.map WalkingSpan.Hom.fst)) := mono_comp _ _
  have nat := congrArg (evalObj (e := e)).map (c.hom.naturality WalkingSpan.Hom.fst)
  simp only [Functor.map_comp, Functor.id_obj] at nat
  rw [← nat] at h₁
  exact @mono_of_mono _ _ _ _ _ _ _ h₁

end Statement

end Descent
