import EffectiveTopos.Topos.QuantifierSubstitution
import EffectiveTopos.Topos.Partiality.Domains
import Mathlib.CategoryTheory.Subobject.Limits
import Mathlib.CategoryTheory.Monoidal.Closed.Basic
import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic

/-!
# Internal logic in a parameter context

Predicates are subobjects in the context, not predicates on global points. We use the
regular-image existential and the subobject classifier from the categorical foundations.
-/

noncomputable section

universe u v

namespace EffectiveDomainTheory.InternalLogic

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory

variable {C : Type u} [Category.{v} C]

theorem factors_iff_arrow {X Y : C} (P : Subobject Y) (f : X ⟶ Y) :
    P.Factors f ↔ ∃ h : X ⟶ P, h ≫ P.arrow = f :=
  ⟨fun h => ⟨P.factorThru f h, P.factorThru_arrow f h⟩,
    fun ⟨h, hh⟩ => hh ▸ Subobject.factors_comp_arrow h⟩

theorem classified_comp [HasPullbacks C] {Ω X Y : C} (ρ : SubobjectRepresentableBy Ω)
    (f : X ⟶ Y) (χ : Y ⟶ Ω) :
    ρ.homEquiv (f ≫ χ) = (Subobject.pullback f).obj (ρ.homEquiv χ) :=
  ρ.homEquiv_comp f χ

section Regular

variable [Regular C]

/-- A representative of a family after a regular-epimorphic change of context (§2.1). -/
structure LocalRepresentative {V W S : C} (e : V ⟶ W) (f : S ⟶ W) where
  context : C
  cover : context ⟶ S
  isRegularEpi : IsRegularEpi cover
  representative : context ⟶ V
  comm : representative ≫ e = cover ≫ f

/-- Pull back the presentation; no section of its cover is needed. -/
def localRepresentative {V W S : C} (e : V ⟶ W) [IsRegularEpi e] (f : S ⟶ W) :
    LocalRepresentative e f where
  context := pullback e f
  cover := pullback.snd e f
  isRegularEpi := inferInstance
  representative := pullback.fst e f
  comm := pullback.condition

theorem descends_iff {V W Z : C} (e : V ⟶ W) [IsRegularEpi e] (g : V ⟶ Z) :
    (∃! h : W ⟶ Z, e ≫ h = g) ↔ pullback.fst e e ≫ g = pullback.snd e e ≫ g := by
  constructor
  · rintro ⟨h, rfl, _⟩
    simp only [← Category.assoc, pullback.condition]
  · intro condition
    let coequalizer := IsKernelPair.toCoequalizer' (IsKernelPair.of_hasPullback e)
    have fac : e ≫ coequalizer.desc (Cofork.ofπ g condition) = g :=
      Cofork.IsColimit.π_desc coequalizer
    refine ⟨coequalizer.desc (Cofork.ofπ g condition), fac, ?_⟩
    intro h hh
    exact (cancel_epi e).mp (hh.trans fac.symm)

/-- Pulling a predicate back along a cover and taking its image recovers it. -/
theorem exists_pullback_cover {X Y : C} (q : X ⟶ Y) [IsRegularEpi q] (P : Subobject Y) :
    (Subobject.«exists» q).obj ((Subobject.pullback q).obj P) = P := by
  have h : (Subobject.«exists» q).obj ⊤ = (⊤ : Subobject Y) := by
    rw [Subobject.top_eq_id X, Subobject.exists_mk_eq_imageSubobject, Category.id_comp]
    simpa only [Category.comp_id, imageSubobject_mono, ← Subobject.top_eq_id] using
      imageSubobject_comp_of_strongEpi q (𝟙 Y)
  simpa only [top_inf_eq, h] using
    Regular.exists_inf_pullback_eq_exists_inf q (⊤ : Subobject X) P

/-- The regular image of a predicate stated only on the extent `P`. -/
abbrev dependentExists {X : C} (P : Subobject X) (Q : Subobject (P : C)) : Subobject X :=
  (Subobject.«exists» P.arrow).obj Q

theorem dependentExists_eq {X : C} (P : Subobject X) (Q : Subobject (P : C)) :
    dependentExists P Q = Subobject.mk (Q.arrow ≫ P.arrow) :=
  Subobject.exists_eq_mk_of_mono P.arrow Q

/-- A total single-valued relation has a unique value arrow. -/
def uniqueValue {R X Y : C} (source : R ⟶ X) [Mono source] [IsRegularEpi source]
    (value : R ⟶ Y) : X ⟶ Y :=
  letI := isIso_of_mono_of_strongEpi source
  inv source ≫ value

omit [Regular C] in
@[simp, reassoc]
theorem uniqueValue_spec {R X Y : C} (source : R ⟶ X) [Mono source] [IsRegularEpi source]
    (value : R ⟶ Y) : source ≫ uniqueValue source value = value := by
  let := isIso_of_mono_of_strongEpi source
  simp [uniqueValue]

end Regular

variable [CartesianMonoidalCategory C]

/-- A product of a change of context with an identity is a base change. -/
theorem firstProjection_pullback {X Y : C} (T : C) (f : X ⟶ Y) :
    IsPullback (f ▷ T) (fst X T) (fst Y T) f := by
  apply IsPullback.mk' (whiskerRight_fst _ _)
  · intro K a b ha hb
    apply CartesianMonoidalCategory.hom_ext _ _ hb
    simpa only [Category.assoc, whiskerRight_snd] using congrArg (· ≫ snd Y T) ha
  · intro K a b h
    refine ⟨lift b (a ≫ snd Y T), ?_, lift_fst _ _⟩
    apply CartesianMonoidalCategory.hom_ext <;> simp [← h]

section Powers

variable [Regular C] [MonoidalClosed C]
variable {Ω : C} (ρ : SubobjectRepresentableBy Ω)
variable {X Y T : C}

/-- The object representing predicates on `X` in varying parameter contexts. -/
abbrev Power (X : C) : C := (ihom X).obj Ω

def powerEquiv (X Y : C) : (Y ⟶ Power (Ω := Ω) X) ≃ Subobject (X ⊗ Y) :=
  ((ihom.adjunction X).homEquiv Y Ω).symm.trans ρ.homEquiv

abbrev family (ρ : SubobjectRepresentableBy Ω) (g : Y ⟶ Power (Ω := Ω) X) :
    Subobject (X ⊗ Y) := powerEquiv ρ X Y g

abbrev classify (ρ : SubobjectRepresentableBy Ω) (P : Subobject (X ⊗ Y)) :
    Y ⟶ Power (Ω := Ω) X := (powerEquiv ρ X Y).symm P

@[simp] theorem family_classify (P : Subobject (X ⊗ Y)) :
    family ρ (classify ρ P) = P := Equiv.apply_symm_apply _ _

theorem family_substitute (f : T ⟶ Y) (g : Y ⟶ Power (Ω := Ω) X) :
    family ρ (f ≫ g) = (Subobject.pullback (X ◁ f)).obj (family ρ g) := by
  change ρ.homEquiv (MonoidalClosed.uncurry (f ≫ g)) = _
  rw [MonoidalClosed.uncurry_natural_left, ρ.homEquiv_comp]
  rfl

omit [Regular C] [MonoidalClosed C] in
/-- The projection onto a parameter is stable under substitution. -/
theorem projection_pullback (X : C) (f : T ⟶ Y) :
    IsPullback (X ◁ f) (snd X T) (snd X Y) f := by
  apply IsPullback.mk' (whiskerLeft_snd _ _)
  · intro W a b h₁ h₂
    apply CartesianMonoidalCategory.hom_ext a b _ h₂
    simpa only [Category.assoc, whiskerLeft_fst] using congrArg (· ≫ fst X Y) h₁
  · intro W a b h
    refine ⟨lift (a ≫ fst X Y) b, ?_, lift_snd _ _⟩
    apply CartesianMonoidalCategory.hom_ext <;> simp [h]

/-- The graph of `f` as a predicate on `X` with parameter in `Y`. -/
def graph (f : X ⟶ Y) : Subobject (X ⊗ Y) := Subobject.mk (lift (𝟙 X) f)

instance mono_pullback_pair (f : X ⟶ Y) (g : T ⟶ Y) :
    Mono (lift (pullback.fst f g) (pullback.snd f g)) where
  right_cancellation a b h := by
    apply pullback.hom_ext
    · simpa only [Category.assoc, lift_fst] using congrArg (· ≫ fst X T) h
    · simpa only [Category.assoc, lift_snd] using congrArg (· ≫ snd X T) h

omit [MonoidalClosed C] in
theorem pullback_graph (f : X ⟶ Y) (g : T ⟶ Y) :
    (Subobject.pullback (X ◁ g)).obj (graph f) =
      Subobject.mk (lift (pullback.fst f g) (pullback.snd f g)) := by
  unfold graph
  apply Subobject.pullback_obj_mk (f' := pullback.fst f g)
  apply IsPullback.mk'
  · apply CartesianMonoidalCategory.hom_ext <;> simp [pullback.condition]
  · intro W a b ha hb
    apply pullback.hom_ext ha
    simpa only [Category.assoc, lift_snd] using congrArg (· ≫ snd X T) hb
  · intro W a b hab
    have h₁ : a = b ≫ fst X T := by
      simpa only [Category.assoc, lift_fst, Category.comp_id, whiskerLeft_fst] using
        congrArg (· ≫ fst X Y) hab
    have h₂ : a ≫ f = (b ≫ snd X T) ≫ g := by
      simpa only [Category.assoc, lift_snd, whiskerLeft_snd] using
        congrArg (· ≫ snd X Y) hab
    refine ⟨pullback.lift a (b ≫ snd X T) h₂, by simp, ?_⟩
    apply CartesianMonoidalCategory.hom_ext <;> simp [h₁]

/-- Universal quantification is the locus where the whole fiber of `f` lies in `P`.
We construct it as equality of two families representing the fiber and its intersection
with `P`, rather than taking an external intersection of predicates on points. -/
def forallAlong (f : X ⟶ Y) (P : Subobject X) : Subobject Y :=
  equalizerSubobject (classify ρ (graph f))
    (classify ρ (graph f ⊓ (Subobject.pullback (fst X Y)).obj P))

theorem factors_forallAlong (f : X ⟶ Y) (P : Subobject X) (g : T ⟶ Y) :
    (forallAlong ρ f P).Factors g ↔ P.Factors (pullback.fst f g) := by
  unfold forallAlong
  rw [equalizerSubobject_factors_iff, ← (powerEquiv ρ X T).injective.eq_iff]
  change family ρ _ = family ρ _ ↔ _
  rw [family_substitute, family_substitute, family_classify, family_classify,
    Subobject.inf_pullback, ← Subobject.pullback_comp, whiskerLeft_fst,
    eq_comm, inf_eq_left, pullback_graph, EffectiveTopos.subobject_mk_le_pullback_iff]
  simpa only [Category.assoc, lift_fst] using (factors_iff_arrow P (pullback.fst f g)).symm

theorem forallAlong_adj (f : X ⟶ Y) (P : Subobject X) (Q : Subobject Y) :
    (Subobject.pullback f).obj Q ≤ P ↔ Q ≤ forallAlong ρ f P := by
  have factor : Q ≤ forallAlong ρ f P ↔ (forallAlong ρ f P).Factors Q.arrow :=
    ⟨fun h => Subobject.factors_of_le _ h (Subobject.factors_self Q), Subobject.le_of_factors⟩
  have h : (Subobject.pullback f).obj Q = Subobject.mk (pullback.fst f Q.arrow) := by
    nth_rw 1 [← Subobject.mk_arrow Q]
    exact Subobject.pullback_obj_mk (IsPullback.of_hasPullback f Q.arrow).flip
  rw [factor, factors_forallAlong, h, EffectiveTopos.subobject_mk_le_iff, factors_iff_arrow]

theorem forallAlong_substitute {W : C} {a : W ⟶ X} {b : W ⟶ T} {f : X ⟶ Y} {g : T ⟶ Y}
    (square : IsPullback a b f g) (P : Subobject X) :
    (Subobject.pullback g).obj (forallAlong ρ f P) =
      forallAlong ρ b ((Subobject.pullback a).obj P) := by
  apply eq_of_forall_le_iff
  intro Q
  rw [← (Subobject.existsPullbackAdj g).gc, ← forallAlong_adj,
    EffectiveTopos.subobject_exists_beckChevalley square.flip,
    (Subobject.existsPullbackAdj a).gc, forallAlong_adj]

end Powers

end EffectiveDomainTheory.InternalLogic
