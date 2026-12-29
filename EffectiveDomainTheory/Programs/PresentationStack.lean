import EffectiveDomainTheory.Programs.PresentationDescent
import Mathlib.CategoryTheory.Core
import Mathlib.CategoryTheory.Sites.Coverage

/-!
# The stack of presentations (Proposition 38.9, last clause)

The groupoids `Core (Pres(𝒯)_X)` of presentations `C ↠ X` and invertible translations, with
pullback of presentations, form a pseudofunctor `presGroupoids 𝒯` on `𝒯`. In a Barr-exact
category it has effective descent along every regular epimorphism (`isStackFor_presGroupoids`),
hence is a stack for the epimorphism coverage `epiCoverage`, whose covering families are the single
regular epimorphisms (`presGroupoids_isStackFor`). In a topos every epimorphism is regular.

The proof restricts the equivalence of `PresentationDescent` to invertible arrows, as in the
manuscript: a descent datum of presentation groupoids is a descent datum of the self-indexing
whose object is a presentation (`Descent.forgetData`).
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe v u

namespace EffectiveDomainTheory.Indexed

open CategoryTheory CategoryTheory.Limits Opposite Bicategory
open Pseudofunctor.LocallyDiscreteOpToCat

variable {𝒯 : Type u} [Category.{v} 𝒯]

namespace PresStack

section Regular

variable [Regular 𝒯]

/-- **Pullback of presentations** `f* : Pres(𝒯)_X → Pres(𝒯)_Y`. -/
abbrev presPullback {X Y : 𝒯} (f : Y ⟶ X) : PresAt X ⥤ PresAt Y :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ Over.pullback f)
    (fun P => show IsRegularEpi (pullback.snd P.obj.hom f) from inferInstance)

/-- The comparison `𝟙* ≅ 𝟭` on presentations. -/
def presId (X : 𝒯) : presPullback (𝟙 X) ≅ 𝟭 (PresAt X) :=
  NatIso.ofComponents (fun P => ObjectProperty.isoMk _ ((alongId (𝟭 𝒯) X).app P.obj))
    (fun φ => ObjectProperty.hom_ext _ ((alongId (𝟭 𝒯) X).hom.naturality φ.hom))

/-- The comparison `(ba)* ≅ b* a*` on presentations. -/
def presComp {A B C : 𝒯} (a : B ⟶ A) (b : C ⟶ B) :
    presPullback (b ≫ a) ≅ presPullback a ⋙ presPullback b :=
  NatIso.ofComponents (fun P => ObjectProperty.isoMk _ ((alongComp (𝟭 𝒯) a b).app P.obj))
    (fun φ => ObjectProperty.hom_ext _ ((alongComp (𝟭 𝒯) a b).hom.naturality φ.hom))

theorem core_eqToHom_iso_hom {C : Type*} [Category* C] {X Y : Core C} (p : X = Y) :
    (eqToHom p).iso.hom = eqToHom (congrArg Core.of p) := by
  subst p
  rfl

variable (𝒯) in
/-- **The groupoids of presentations and invertible translations**: `X ↦ Core (Pres(𝒯)_X)`,
with pullback of presentations. -/
def presGroupoids : Pseudofunctor (LocallyDiscrete 𝒯ᵒᵖ) Cat.{v, max u v} :=
  LocallyDiscrete.mkPseudofunctor
    (fun X => Cat.of (Core (PresAt X.unop)))
    (fun f => (presPullback f.unop).core.toCatHom)
    (fun X => Cat.Hom.isoMk (NatIso.ofComponents (fun P => Core.isoMk ((presId X.unop).app P.of))
      (fun φ => Core.hom_ext (ObjectProperty.hom_ext _
        ((alongId (𝟭 𝒯) X.unop).hom.naturality φ.iso.hom.hom)))))
    (fun f g => Cat.Hom.isoMk (NatIso.ofComponents
      (fun P => Core.isoMk ((presComp f.unop g.unop).app P.of))
      (fun φ => Core.hom_ext (ObjectProperty.hom_ext _
        ((alongComp (𝟭 𝒯) f.unop g.unop).hom.naturality φ.iso.hom.hom)))))
    (fun f g h => by
      ext P
      apply Core.hom_ext
      apply ObjectProperty.hom_ext
      have := congrArg (fun α => α.app P.of.obj) (alongComp_assoc (𝟭 𝒯) f.unop g.unop h.unop)
      simp [pullbackCongr_eq_eqToIso, core_eqToHom_iso_hom, presComp] at this ⊢
      exact this)
    (fun f => by
      ext P
      apply Core.hom_ext
      apply ObjectProperty.hom_ext
      have := congrArg (fun α => α.app P.of.obj) (alongComp_id_left (𝟭 𝒯) f.unop)
      simp [pullbackCongr_eq_eqToIso, core_eqToHom_iso_hom, presComp, presId] at this ⊢
      exact this)
    (fun f => by
      ext P
      apply Core.hom_ext
      apply ObjectProperty.hom_ext
      have := congrArg (fun α => α.app P.of.obj) (alongComp_id_right (𝟭 𝒯) f.unop)
      simp [pullbackCongr_eq_eqToIso, core_eqToHom_iso_hom, presComp, presId] at this ⊢
      exact this)

/-! ## Forgetting to the self-indexing -/

/-- The underlying arrow over the base of an invertible translation. -/
abbrev forget {X : LocallyDiscrete 𝒯ᵒᵖ} {P Q : (presGroupoids 𝒯).obj X} (φ : P ⟶ Q) :
    P.of.obj ⟶ Q.of.obj :=
  φ.iso.hom.hom

theorem forget_comp {X : LocallyDiscrete 𝒯ᵒᵖ} {P Q R : (presGroupoids 𝒯).obj X} (φ : P ⟶ Q)
    (ψ : Q ⟶ R) : forget (φ ≫ ψ) = forget φ ≫ forget ψ :=
  rfl

theorem forget_id {X : LocallyDiscrete 𝒯ᵒᵖ} (P : (presGroupoids 𝒯).obj X) :
    forget (𝟙 P) = 𝟙 P.of.obj :=
  rfl

theorem forget_injective {X : LocallyDiscrete 𝒯ᵒᵖ} {P Q : (presGroupoids 𝒯).obj X}
    {φ ψ : P ⟶ Q} (h : forget φ = forget ψ) : φ = ψ :=
  Core.hom_ext (ObjectProperty.hom_ext _ h)

theorem forget_map {X Y : LocallyDiscrete 𝒯ᵒᵖ} (f : X ⟶ Y) {P Q : (presGroupoids 𝒯).obj X}
    (φ : P ⟶ Q) :
    forget (((presGroupoids 𝒯).map f).toFunctor.map φ) =
      ((selfIndexing 𝒯).map f).toFunctor.map (forget φ) :=
  rfl

theorem forget_mapComp'_hom {a b c : LocallyDiscrete 𝒯ᵒᵖ} (f : a ⟶ b) (g : b ⟶ c) (fg : a ⟶ c)
    (h : f ≫ g = fg) (P : (presGroupoids 𝒯).obj a) :
    forget (((presGroupoids 𝒯).mapComp' f g fg h).hom.toNatTrans.app P) =
      ((selfIndexing 𝒯).mapComp' f g fg h).hom.toNatTrans.app P.of.obj := by
  subst h
  rw [Pseudofunctor.mapComp'_eq_mapComp, Pseudofunctor.mapComp'_eq_mapComp]
  rfl

theorem forget_mapComp'_inv {a b c : LocallyDiscrete 𝒯ᵒᵖ} (f : a ⟶ b) (g : b ⟶ c) (fg : a ⟶ c)
    (h : f ≫ g = fg) (P : (presGroupoids 𝒯).obj a) :
    forget (((presGroupoids 𝒯).mapComp' f g fg h).inv.toNatTrans.app P) =
      ((selfIndexing 𝒯).mapComp' f g fg h).inv.toNatTrans.app P.of.obj := by
  subst h
  rw [Pseudofunctor.mapComp'_eq_mapComp, Pseudofunctor.mapComp'_eq_mapComp]
  rfl

theorem forget_pullHom {X₁ X₂ : 𝒯} {M₁ : (presGroupoids 𝒯).obj ⟨op X₁⟩}
    {M₂ : (presGroupoids 𝒯).obj ⟨op X₂⟩} {Y : 𝒯} {f₁ : Y ⟶ X₁} {f₂ : Y ⟶ X₂}
    (φ : ((presGroupoids 𝒯).map f₁.op.toLoc).toFunctor.obj M₁ ⟶
      ((presGroupoids 𝒯).map f₂.op.toLoc).toFunctor.obj M₂)
    {Y' : 𝒯} (g : Y' ⟶ Y) (gf₁ : Y' ⟶ X₁) (gf₂ : Y' ⟶ X₂) (h₁ : g ≫ f₁ = gf₁)
    (h₂ : g ≫ f₂ = gf₂) :
    forget (pullHom φ g gf₁ gf₂ h₁ h₂) =
      pullHom (F := selfIndexing 𝒯) (M₁ := M₁.of.obj) (M₂ := M₂.of.obj) (forget φ) g gf₁ gf₂
        h₁ h₂ :=
  (forget_comp _ _).trans (congrArg₂ (· ≫ ·) (forget_mapComp'_hom _ _ _ _ M₁)
    ((forget_comp _ _).trans (congrArg₂ (· ≫ ·) (forget_map _ _)
      (forget_mapComp'_inv _ _ _ _ M₂))))

end Regular

/-! ## Effective descent of presentation groupoids -/

section Exact

variable [EffectiveTopos.ExactCategory 𝒯] {U X : 𝒯} (e : U ⟶ X) [IsRegularEpi e]

omit [IsRegularEpi e] in
theorem forget_toDescentData_hom (P : (presGroupoids 𝒯).obj ⟨op X⟩) {Y : 𝒯} (q : Y ⟶ X)
    (f₁ f₂ : Y ⟶ U) (hf₁ : f₁ ≫ e = q) (hf₂ : f₂ ≫ e = q) :
    forget ((((presGroupoids 𝒯).toDescentData (fun _ : Unit => e)).obj P).hom q
        (i₁ := ()) (i₂ := ()) f₁ f₂ hf₁ hf₂) =
      (((selfIndexing 𝒯).toDescentData (fun _ : Unit => e)).obj P.of.obj).hom q
        (i₁ := ()) (i₂ := ()) f₁ f₂ hf₁ hf₂ :=
  (forget_comp _ _).trans (congrArg₂ (· ≫ ·) (forget_mapComp'_inv _ _ _ _ P)
    (forget_mapComp'_hom _ _ _ _ P))

instance faithful_presGroupoids :
    ((presGroupoids 𝒯).toDescentData (fun _ : Unit => e)).Faithful where
  map_injective {_ _} φ ψ h := by
    apply forget_injective
    apply (Over.pullback e).map_injective
    exact congrArg (fun Φ => forget (Pseudofunctor.DescentData.Hom.hom Φ ())) h

instance full_presGroupoids :
    ((presGroupoids 𝒯).toDescentData (fun _ : Unit => e)).Full where
  map_surjective {P Q} Φ := by
    let Φ₀ : ((selfIndexing 𝒯).toDescentData (fun _ : Unit => e)).obj P.of.obj ⟶
        ((selfIndexing 𝒯).toDescentData (fun _ : Unit => e)).obj Q.of.obj :=
      { hom := fun _ => forget (Φ.hom ())
        comm := by
          rintro Y q ⟨⟩ ⟨⟩ f₁ f₂ hf₁ hf₂
          have k := congrArg forget (Φ.comm q (i₁ := ()) (i₂ := ()) f₁ f₂ hf₁ hf₂)
          rw [forget_comp, forget_comp, forget_toDescentData_hom,
            forget_toDescentData_hom] at k
          exact k }
    obtain ⟨φ₀, hφ₀⟩ := ((selfIndexing 𝒯).toDescentData (fun _ : Unit => e)).map_surjective Φ₀
    have h₀ : (Over.pullback e).map φ₀ = forget (Φ.hom ()) :=
      congrArg (fun Ψ => Pseudofunctor.DescentData.Hom.hom Ψ ()) hφ₀
    have : IsIso (forget (Φ.hom ())) :=
      inferInstanceAs (IsIso ((ObjectProperty.ι _).map (Φ.hom ()).iso.hom))
    have : IsIso ((Over.pullback e).map φ₀) := by
      rw [h₀]
      infer_instance
    have := Descent.isIso_of_isIso_pullback (e := e) φ₀
    refine ⟨(Core.isoMk (x := P) (y := Q) (ObjectProperty.isoMk _ (asIso φ₀))).hom, ?_⟩
    apply Pseudofunctor.DescentData.hom_ext
    rintro ⟨⟩
    exact forget_injective h₀

/-- **The descent datum of the self-indexing underlying a descent datum of presentation
groupoids**: forget that the descent morphisms are invertible translations of presentations. -/
def forgetData (D : (presGroupoids 𝒯).DescentData (fun _ : Unit => e)) : Descent.Data e where
  obj i := (D.obj i).of.obj
  hom _ q i₁ i₂ f₁ f₂ hf₁ hf₂ := forget (D.hom q (i₁ := i₁) (i₂ := i₂) f₁ f₂ hf₁ hf₂)
  pullHom_hom _ _ g q q' hq i₁ i₂ f₁ f₂ hf₁ hf₂ gf₁ gf₂ hgf₁ hgf₂ :=
    (forget_pullHom _ g gf₁ gf₂ hgf₁ hgf₂).symm.trans
      (congrArg forget (D.pullHom_hom g q q' hq (i₁ := i₁) (i₂ := i₂) f₁ f₂ hf₁ hf₂ gf₁ gf₂
        hgf₁ hgf₂))
  hom_self _ q i g hg := congrArg forget (D.hom_self q (i := i) g hg)
  hom_comp _ q i₁ i₂ i₃ f₁ f₂ f₃ hf₁ hf₂ hf₃ :=
    (forget_comp _ _).symm.trans (congrArg forget
      (D.hom_comp q (i₁ := i₁) (i₂ := i₂) (i₃ := i₃) f₁ f₂ f₃ hf₁ hf₂ hf₃))

/-- **Effectiveness for presentation groupoids**: a descent datum of presentations and invertible
translations is the pullback of the descended presentation. -/
def descendedIso (D : (presGroupoids 𝒯).DescentData (fun _ : Unit => e)) :
    have : IsRegularEpi ((forgetData e D).obj ()).hom := (D.obj ()).of.property
    ((presGroupoids 𝒯).toDescentData (fun _ : Unit => e)).obj
      (⟨⟨Descent.descended (forgetData e D), Descent.isRegularEpi_descMap _⟩⟩ :
        Core (PresAt X)) ≅ D :=
  have : IsRegularEpi ((forgetData e D).obj ()).hom := (D.obj ()).of.property
  Pseudofunctor.DescentData.isoMk
    (fun _ => Core.isoMk (ObjectProperty.isoMk _
      ((Descent.evalObj (e := e)).mapIso (Descent.descendedIso (forgetData e D)))))
    (by
      rintro Y q ⟨⟩ ⟨⟩ f₁ f₂ hf₁ hf₂
      apply forget_injective
      rw [forget_comp, forget_comp, forget_toDescentData_hom]
      exact (Descent.descendedIso (forgetData e D)).hom.comm q (i₁ := ()) (i₂ := ()) f₁ f₂ hf₁
        hf₂)

instance essSurj_presGroupoids :
    ((presGroupoids 𝒯).toDescentData (fun _ : Unit => e)).EssSurj where
  mem_essImage D := ⟨_, ⟨descendedIso e D⟩⟩

instance isEquivalence_presGroupoids :
    ((presGroupoids 𝒯).toDescentData (fun _ : Unit => e)).IsEquivalence where

/-- **Effective descent of presentation groupoids** along a regular epimorphism. -/
theorem isStackFor_presGroupoids : (presGroupoids 𝒯).IsStackFor (Presieve.singleton e) := by
  rw [← Presieve.ofArrows_pUnit.{0}, Pseudofunctor.isStackFor_ofArrows_iff]
  infer_instance

end Exact

/-! ## The epimorphism coverage -/

variable (𝒯) in
/-- **The epimorphism coverage**: the covering families of `X` are the single regular
epimorphisms `U ↠ X` (in a topos, the single epimorphisms). -/
def epiCoverage [Regular 𝒯] : Coverage 𝒯 where
  coverings X := {R | ∃ (U : 𝒯) (e : U ⟶ X), IsRegularEpi e ∧ R = Presieve.singleton e}
  pullback _ _ f R := by
    rintro ⟨U, e, he, rfl⟩
    refine ⟨Presieve.singleton (pullback.snd e f), ⟨_, _, ?_, rfl⟩, ?_⟩
    · infer_instance
    · rintro Z g ⟨⟩
      exact ⟨U, pullback.fst e f, e, Presieve.singleton_self e, pullback.condition⟩

/-- A pseudofunctor is **a stack for a coverage** when it has effective descent along every
covering family. -/
def IsStackForCoverage (F : Pseudofunctor (LocallyDiscrete 𝒯ᵒᵖ) Cat.{v, max u v})
    (J : Coverage 𝒯) : Prop :=
  ∀ (X : 𝒯) (R : Presieve X), R ∈ J.coverings X → F.IsStackFor R

/-- **Proposition 38.9, stack clause**: in a Barr-exact category, the groupoids of presentations
and invertible translations form a stack for the epimorphism coverage. -/
theorem presGroupoids_isStack [EffectiveTopos.ExactCategory 𝒯] :
    IsStackForCoverage (presGroupoids 𝒯) (epiCoverage 𝒯) := by
  rintro X R ⟨U, e, he, rfl⟩
  exact isStackFor_presGroupoids e

/-! ## Proposition 38.9 -/

/-- **Proposition 38.9**, one field for each clause, for a regular epimorphism `e : U ↠ X` of a
Barr-exact category (in a topos, any epimorphism). -/
structure PresentationDescent [EffectiveTopos.ExactCategory 𝒯] {U X : 𝒯} (e : U ⟶ X)
    [IsRegularEpi e] : Prop where
  /-- Pullback identifies `𝒯/X` with the descent data along `e`. -/
  objects : ((selfIndexing 𝒯).toDescentData (fun _ : Unit => e)).IsEquivalence
  /-- In the literal form: objects over `U` with an isomorphism between their two pullbacks to
  `U ×_X U` satisfying the cocycle equation. -/
  literal : Nonempty (Over X ≌ Descent.Data' e)
  /-- Pullback identifies `Pres(𝒯)_X` with the presentations `C_U ↠ U` with descent data. -/
  presentations : ∃ E : PresAt X ≌ Descent.PresData e,
    E.functor ⋙ ObjectProperty.ι _ =
      ObjectProperty.ι _ ⋙ (selfIndexing 𝒯).toDescentData (fun _ : Unit => e)
  /-- The same, with the isomorphism between the two pullbacks to `U ×_X U`. -/
  presentations' : Nonempty (PresAt X ≌ Descent.PresData' e)
  /-- Morphisms are the maps respecting the descent isomorphisms. -/
  morphisms : ∀ {D₁ D₂ : Descent.Data e} (ψ : D₁.obj () ⟶ D₂.obj ()),
    (∃ Φ : D₁ ⟶ D₂, Φ.hom () = ψ) ↔
      ∀ {T : 𝒯} (u v : T ⟶ U) (h : u ≫ e = v ≫ e) (c : T ⟶ (D₁.obj ()).left)
        (hc : c ≫ (D₁.obj ()).hom = u),
        Descent.transport D₂ u v h (c ≫ ψ.left) (by rw [Category.assoc, Over.w ψ, hc]) =
          Descent.transport D₁ u v h c hc ≫ ψ.left
  /-- Finite diagrams of names and interpretation maps descend with their equations. -/
  diagrams : ∀ (J : Type) [SmallCategory J] [FinCategory J],
    Nonempty ((J ⥤ Over X) ≌ (J ⥤ Descent.Data e))
  /-- Finite diagrams of presentations descend with their equations. -/
  presDiagrams : ∀ (J : Type) [SmallCategory J] [FinCategory J],
    Nonempty ((J ⥤ PresAt X) ≌ (J ⥤ Descent.PresData e))
  /-- Monomorphisms are checked after the pullback. -/
  monos : ∀ {M N : Over X} (φ : M ⟶ N), Mono φ ↔ Mono ((Over.pullback e).map φ)
  /-- Isomorphisms are checked after the pullback. -/
  isos : (Over.pullback e).ReflectsIsomorphisms
  /-- Finite limits are checked after the pullback. -/
  finiteLimits : ReflectsFiniteLimits (Over.pullback e)
  /-- Partial domain–value spans descend, retaining their actual domain monos. -/
  partialMaps : ∀ S : WalkingSpan ⥤ Descent.Data e,
    Mono ((S.map WalkingSpan.Hom.fst).hom ()) →
      Mono (((Descent.diagramEquivalence e WalkingSpan).inverse.obj S).map WalkingSpan.Hom.fst)
  /-- The groupoids of presentations and invertible translations have effective descent along
  `e`. -/
  stack : (presGroupoids 𝒯).IsStackFor (Presieve.singleton e)

/-- **Proposition 38.9.** -/
theorem presentationDescent [EffectiveTopos.ExactCategory 𝒯] {U X : 𝒯} (e : U ⟶ X)
    [IsRegularEpi e] : PresentationDescent e where
  objects := inferInstance
  literal := ⟨Descent.equivalence' e⟩
  presentations := ⟨Descent.presEquivalence e, rfl⟩
  presentations' := ⟨Descent.presEquivalence' e⟩
  morphisms ψ := by
    constructor
    · rintro ⟨Φ, rfl⟩ T u v h c hc
      exact Descent.transport_hom Φ u v h c hc
    · intro hψ
      exact ⟨Descent.homMk ψ hψ, rfl⟩
  diagrams J _ _ := ⟨Descent.diagramEquivalence e J⟩
  presDiagrams J _ _ := ⟨Descent.presDiagramEquivalence e J⟩
  monos φ := Descent.mono_iff_mono_pullback φ
  isos := inferInstance
  finiteLimits := inferInstance
  partialMaps S h := by
    have := h
    exact Descent.mono_descended_span e S
  stack := isStackFor_presGroupoids e

end PresStack

end EffectiveDomainTheory.Indexed
