import EffectiveDomainTheory.OrderTheory.DcpoProducts
import EffectiveDomainTheory.DomainTheory.AdmittedProducts

/-!
# Terminal object and equalizers of internal dcpos (used in Proposition 14.5)

The one-object Ω-category is a dcpo: the unique map `Idl 1 → 1` is a retraction of Yoneda,
which by the recognition theorem of §§7–9 makes it an algebra.

An equalizer of Scott-continuous maps `f, g : D → E` is the subobject `K = {x | f x = g x}`
with the induced Ω-order. It is closed under internal directed suprema: for an ideal `I`
of `K`, `f (sup I) = sup (f I) = sup (g I) = g (sup I)`. The supremum of `K` is the
factorization of `Idl K → Idl D → D` through `K`, and the inclusion is Scott continuous by
construction. A Scott-continuous map that equalizes `f` and `g` factors through `K`, and
the factorization is again Scott continuous because the inclusion is monic.
-/

noncomputable section

universe u v

namespace EffectiveDomainTheory.Ideal

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open IndexedLogic

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω Γ : C} {ρ : SubobjectRepresentableBy Ω}

/-! ## The terminal dcpo -/

/-- The unique map `Idl 1 → 1`. -/
def terminalSup : obj (OmegaCat.unitCategory ρ) ⟶ OmegaCat.unitCategory ρ :=
  OmegaFunctor.ofArrow (toUnit _) (fun _ _ _ _ => OmegaCat.unitCategory_relates ..)

theorem terminalSup_unit : yoneda (OmegaCat.unitCategory ρ) ≫ terminalSup = 𝟙 _ :=
  OmegaFunctor.ext (isTerminalTensorUnit.hom_ext _ _)

/-- The one-point dcpo. -/
def terminalDcpo (ρ : SubobjectRepresentableBy Ω) : Algebra ρ :=
  algebraOfSup terminalSup (retract_yoneda_recognition _ terminalSup_unit).1
    (retract_yoneda_recognition _ terminalSup_unit).2

/-- The unique Scott-continuous map to the one-point dcpo. -/
def toTerminalDcpo (D : Algebra ρ) : D ⟶ terminalDcpo ρ where
  f := OmegaFunctor.ofArrow (toUnit _) (fun _ _ _ _ => OmegaCat.unitCategory_relates ..)
  h := OmegaFunctor.ext (isTerminalTensorUnit.hom_ext _ _)

theorem terminalDcpo_hom_ext {D : Algebra ρ} (f g : D ⟶ terminalDcpo ρ) : f = g :=
  Monad.Algebra.Hom.ext (OmegaFunctor.ext (isTerminalTensorUnit.hom_ext _ _))

def terminalDcpoIsTerminal : IsTerminal (terminalDcpo ρ) :=
  IsTerminal.ofUniqueHom toTerminalDcpo fun _ _ => terminalDcpo_hom_ext _ _

/-! ## Equalizers -/

section Equalizer

variable {D E : Algebra ρ} (f g : D ⟶ E)

/-- The equalized points `{x | f x = g x}`. -/
abbrev equalizerLocus : Subobject D.A.carrier := equalizerSubobject f.f.arrow g.f.arrow

/-- The equalized points with the induced order. -/
abbrev equalizerCat : OmegaCat ρ := D.A.induced (equalizerLocus f g).arrow

/-- The inclusion of the equalized points. -/
abbrev equalizerIncl : equalizerCat f g ⟶ D.A := D.A.inductionMap (equalizerLocus f g).arrow

theorem equalizerIncl_comp : equalizerIncl f g ≫ f.f = equalizerIncl f g ≫ g.f :=
  OmegaFunctor.ext (equalizerSubobject_arrow_comp f.f.arrow g.f.arrow)

variable {f g} in
/-- The inclusion of the equalizer is monic. -/
theorem equalizerIncl_cancel {R : OmegaCat ρ} {k l : R ⟶ equalizerCat f g}
    (h : k ≫ equalizerIncl f g = l ≫ equalizerIncl f g) : k = l := by
  apply OmegaFunctor.ext
  apply (cancel_mono (equalizerLocus f g).arrow).mp
  exact congrArg OmegaFunctor.arrow h

/-- Suprema of equalized ideals are equalized. -/
theorem equalizer_sup_factors : (equalizerLocus f g).Factors
    ((completionFunctor.map (equalizerIncl f g)).arrow ≫ D.a.arrow) := by
  rw [equalizerSubobject_factors_iff]
  have h : completionFunctor.map (equalizerIncl f g) ≫ D.a ≫ f.f =
      completionFunctor.map (equalizerIncl f g) ≫ D.a ≫ g.f := by
    rw [← f.h, ← g.h]
    change completionFunctor.map _ ≫ completionFunctor.map f.f ≫ E.a =
      completionFunctor.map _ ≫ completionFunctor.map g.f ≫ E.a
    rw [← Category.assoc, ← Functor.map_comp, equalizerIncl_comp, Functor.map_comp,
      Category.assoc]
  simpa only [OmegaFunctor.arrow_comp, Category.assoc] using congrArg OmegaFunctor.arrow h

/-- The supremum map of the equalizer. -/
def equalizerSup : obj (equalizerCat f g) ⟶ equalizerCat f g :=
  OmegaFunctor.ofArrow ((equalizerLocus f g).factorThru _ (equalizer_sup_factors f g)) (by
    intro T x y h
    apply (OmegaCat.induced_relates ..).mpr
    have hk := (completionFunctor.map (equalizerIncl f g) ≫ D.a).map_rel h
    rw [OmegaFunctor.arrow_comp, ← Subobject.factorThru_arrow _ _ (equalizer_sup_factors f g),
      ← Category.assoc, ← Category.assoc] at hk
    exact hk)

theorem equalizerSup_incl :
    equalizerSup f g ≫ equalizerIncl f g = completionFunctor.map (equalizerIncl f g) ≫ D.a :=
  OmegaFunctor.ext (Subobject.factorThru_arrow _ _ (equalizer_sup_factors f g))

theorem equalizerSup_unit : yoneda (equalizerCat f g) ≫ equalizerSup f g = 𝟙 _ := by
  apply equalizerIncl_cancel
  have nat := (completionMonad (ρ := ρ)).η.naturality (equalizerIncl f g)
  change equalizerIncl f g ≫ yoneda D.A = yoneda _ ≫ completionFunctor.map _ at nat
  rw [Category.assoc, equalizerSup_incl, ← Category.assoc, ← nat, Category.assoc, D.unit,
    Category.comp_id, Category.id_comp]

/-- The equalizer dcpo. -/
def equalizerDcpo : Algebra ρ :=
  algebraOfSup (equalizerSup f g) (retract_yoneda_recognition _ (equalizerSup_unit f g)).1
    (retract_yoneda_recognition _ (equalizerSup_unit f g)).2

/-- The Scott-continuous inclusion of the equalizer. -/
def equalizerι : equalizerDcpo f g ⟶ D where
  f := equalizerIncl f g
  h := (equalizerSup_incl f g).symm

theorem equalizerι_comp : equalizerι f g ≫ f = equalizerι f g ≫ g :=
  Monad.Algebra.Hom.ext (equalizerIncl_comp f g)

variable {f g}

theorem equalizer_lift_factors {B : Algebra ρ} (h : B ⟶ D) (w : h ≫ f = h ≫ g) :
    (equalizerLocus f g).Factors h.f.arrow := by
  rw [equalizerSubobject_factors_iff]
  simpa only [Monad.Algebra.comp_f, OmegaFunctor.arrow_comp] using
    congrArg (fun k : B ⟶ E => k.f.arrow) w

/-- The underlying monotone factorization of an equalizing map. -/
def equalizerLiftMap {B : Algebra ρ} (h : B ⟶ D) (w : h ≫ f = h ≫ g) :
    B.A ⟶ equalizerCat f g :=
  OmegaFunctor.ofArrow ((equalizerLocus f g).factorThru _ (equalizer_lift_factors h w)) (by
    intro T x y hxy
    apply (OmegaCat.induced_relates ..).mpr
    have hk := h.f.map_rel hxy
    rw [← Subobject.factorThru_arrow _ _ (equalizer_lift_factors h w), ← Category.assoc,
      ← Category.assoc] at hk
    exact hk)

theorem equalizerLiftMap_incl {B : Algebra ρ} (h : B ⟶ D) (w : h ≫ f = h ≫ g) :
    equalizerLiftMap h w ≫ equalizerIncl f g = h.f :=
  OmegaFunctor.ext (Subobject.factorThru_arrow _ _ (equalizer_lift_factors h w))

/-- The factorization of an equalizing map through the equalizer. -/
def equalizerLift {B : Algebra ρ} (h : B ⟶ D) (w : h ≫ f = h ≫ g) :
    B ⟶ equalizerDcpo f g where
  f := equalizerLiftMap h w
  h := by
    change completionFunctor.map (equalizerLiftMap h w) ≫ equalizerSup f g =
      B.a ≫ equalizerLiftMap h w
    apply equalizerIncl_cancel
    rw [Category.assoc, equalizerSup_incl, ← Category.assoc, ← Functor.map_comp,
      equalizerLiftMap_incl, Category.assoc, equalizerLiftMap_incl]
    exact h.h

@[simp] theorem equalizerLift_ι {B : Algebra ρ} (h : B ⟶ D) (w : h ≫ f = h ≫ g) :
    equalizerLift h w ≫ equalizerι f g = h :=
  Monad.Algebra.Hom.ext (equalizerLiftMap_incl h w)

theorem equalizer_hom_ext {B : Algebra ρ} {k l : B ⟶ equalizerDcpo f g}
    (h : k ≫ equalizerι f g = l ≫ equalizerι f g) : k = l :=
  Monad.Algebra.Hom.ext (equalizerIncl_cancel (congrArg Monad.Algebra.Hom.f h))

variable (f g)

/-- The equalizer fork is a limit in internal dcpos. -/
def equalizerIsLimit : IsLimit (Fork.ofι (equalizerι f g) (equalizerι_comp f g)) :=
  Fork.IsLimit.mk' _ fun s =>
    ⟨equalizerLift s.ι s.condition, equalizerLift_ι _ _, fun hm =>
      equalizer_hom_ext (hm.trans (equalizerLift_ι _ _).symm)⟩

end Equalizer

end EffectiveDomainTheory.Ideal
