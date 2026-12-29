import EffectiveDomainTheory.Semidecidability.RelativeModest

/-!
# Modest objects are equivalent to PER presentations (Proposition 4.8)

`PerPresentation p` is the category of PER presentations. Its objects are the partial equivalence
relations on the names. A map `ρ → τ` is an extensional tracker `b`, which is defined on `|ρ|` and
satisfies `ρ(a, a') → τ(ba, ba')`. Two trackers `b`, `c` are the same map when `τ(ba, ca)` for every
`a ∈ |ρ|`. Trackers compose by the composition combinator.

`perRealization` sends `ρ` to the modest object `X_ρ` and a tracker to the map it represents. It is
full, faithful and essentially surjective, so PER presentations are **equivalent to the modest
objects** (`perEquivalence`).
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v

namespace EffectiveDomainTheory.Relative

open EffectiveTopos EffectiveTopos.Computability EffectiveTopos.Realizability
open EffectiveTopos.RealizabilityObject EffectiveTopos.Partiality
open CategoryTheory CategoryTheory.Limits

variable {A : Type u} {p : RelativePCA A}

namespace PER

variable {ρ τ υ : PER A} {b c d : A}

variable (ρ τ) in
/-- Two trackers `b`, `c` represent the same map when `τ(ba, ca)` for every `a ∈ |ρ|`. -/
def TrackerRel (p : RelativePCA A) (b c : A) : Prop :=
  ∀ a ∈ ρ.support, ∃ e e', e ∈ p.app b a ∧ e' ∈ p.app c a ∧ τ.rel e e'

variable (p ρ τ) in
/-- The extensional trackers, up to `τ`-equality of their values. -/
instance trackerSetoid : Setoid {b : A // PER.Tracker p ρ τ b} where
  r b c := TrackerRel ρ τ p b.val c.val
  iseqv :=
    { refl := fun b a ha => b.property.2 a a ha
      symm := fun h a ha =>
        let ⟨e, e', he, he', r⟩ := h a ha
        ⟨e', e, he', he, τ.symm r⟩
      trans := fun h k a ha => by
        obtain ⟨e, e', he, he', r⟩ := h a ha
        obtain ⟨f, f', hf, hf', s⟩ := k a ha
        rw [Part.mem_unique he' hf] at r
        exact ⟨e, f', he, hf', τ.trans r s⟩ }

theorem tracker_identity (ρ : PER A) : PER.Tracker p ρ ρ p.identity :=
  ⟨RelativePCA.identity_mem, fun a a' h => ⟨a, a', by simp, by simp, h⟩⟩

theorem mem_app_compose {a e f : A} (he : e ∈ p.app b a) (hf : f ∈ p.app c e) :
    f ∈ p.app (p.compose c b) a := by
  rw [p.app_compose]
  exact Part.mem_bind_iff.mpr ⟨e, he, hf⟩

/-- Trackers compose by the composition combinator. -/
theorem Tracker.comp (hb : PER.Tracker p ρ τ b) (hc : PER.Tracker p τ υ c) :
    PER.Tracker p ρ υ (p.compose c b) := by
  refine ⟨by have := hb.1; have := hc.1; permitted, fun a a' h => ?_⟩
  obtain ⟨e, e', he, he', r⟩ := hb.2 a a' h
  obtain ⟨f, f', hf, hf', s⟩ := hc.2 e e' r
  exact ⟨f, f', mem_app_compose he hf, mem_app_compose he' hf', s⟩

theorem TrackerRel.comp {b' c' : A} (hc : PER.Tracker p τ υ c) (h : TrackerRel ρ τ p b b')
    (k : TrackerRel τ υ p c c') : TrackerRel ρ υ p (p.compose c b) (p.compose c' b') := by
  intro a ha
  obtain ⟨e, e', he, he', r⟩ := h a ha
  obtain ⟨f, f', hf, hf', s⟩ := hc.2 e e' r
  obtain ⟨g, g', hg, hg', t⟩ := k e' (τ.right_mem r)
  rw [Part.mem_unique hf' hg] at s
  exact ⟨f, g', mem_app_compose he hf, mem_app_compose he' hg', υ.trans s t⟩

end PER

/-- **A PER presentation**: a partial equivalence relation on the names of `p`. -/
structure PerPresentation (p : RelativePCA A) where
  /-- The partial equivalence relation. -/
  per : PER A

/-- The category of PER presentations and extensional trackers. -/
instance : Category (PerPresentation p) where
  Hom ρ τ := Quotient (PER.trackerSetoid p ρ.per τ.per)
  id ρ := ⟦⟨p.identity, PER.tracker_identity ρ.per⟩⟧
  comp f g := Quotient.map₂ (fun b c => ⟨p.compose c.val b.val, b.property.comp c.property⟩)
    (fun _ _ h c _ k => PER.TrackerRel.comp c.property h k) f g
  id_comp {ρ τ} f := by
    induction f using Quotient.inductionOn with
    | h b =>
      refine Quotient.sound fun a ha => ?_
      obtain ⟨e, e', he, he', r⟩ := b.property.2 a a ha
      exact ⟨e, e', PER.mem_app_compose (by simp) he, he', r⟩
  comp_id {ρ τ} f := by
    induction f using Quotient.inductionOn with
    | h b =>
      refine Quotient.sound fun a ha => ?_
      obtain ⟨e, e', he, he', r⟩ := b.property.2 a a ha
      exact ⟨e, e', PER.mem_app_compose he (by simp), he', r⟩
  assoc {ρ τ υ φ} f g h := by
    induction f using Quotient.inductionOn with
    | h b =>
    induction g using Quotient.inductionOn with
    | h c =>
    induction h using Quotient.inductionOn with
    | h d =>
      refine Quotient.sound fun a ha => ?_
      obtain ⟨e, _, he, -, r⟩ := b.property.2 a a ha
      obtain ⟨f, _, hf, -, s⟩ := c.property.2 e e (τ.per.left_mem r)
      obtain ⟨g, _, hg, -, t⟩ := d.property.2 f f (υ.per.left_mem s)
      exact ⟨g, g, PER.mem_app_compose (PER.mem_app_compose he hf) hg,
        PER.mem_app_compose he (PER.mem_app_compose hf hg), φ.per.left_mem t⟩

/-- The map of `RT(B, A)` represented by a class of trackers. -/
def perDenotation (ρ τ : PER A) (f : Quotient (PER.trackerSetoid p ρ τ)) :
    Assembly.quotientObject (perAssembly.{u, v} (p := p) ρ) ⟶
      Assembly.quotientObject (perAssembly τ) :=
  Quotient.lift (fun b => Assembly.quotientMap (perMap ρ τ b.val b.property))
    (fun b c h => congrArg Assembly.quotientMap
      ((perMap_eq_iff b.property c.property).mpr h)) f

theorem perMap_comp {ρ τ υ : PER A} {b c : A} (hb : PER.Tracker p ρ τ b)
    (hc : PER.Tracker p τ υ c) :
    perMap.{u, v} ρ τ b hb ≫ perMap τ υ c hc = perMap ρ υ (p.compose c b) (hb.comp hc) := by
  apply Assembly.Hom.ext
  rintro ⟨x⟩
  induction x using Quotient.inductionOn with
  | h a =>
    change (ULift.up (Quotient.mk _ (PER.trackerValue hc (PER.trackerValue hb a))) :
      perAssembly.{u, v} (p := p) υ) = ULift.up (Quotient.mk _ (PER.trackerValue (hb.comp hc) a))
    have h : PER.trackerValue hc (PER.trackerValue hb a) = PER.trackerValue (hb.comp hc) a :=
      Subtype.ext (Part.mem_unique
        (PER.mem_app_compose (PER.trackerValue_mem hb a) (PER.trackerValue_mem hc _))
        (PER.trackerValue_mem (hb.comp hc) a))
    rw [h]

theorem perMap_identity (ρ : PER A) :
    perMap.{u, v} (p := p) ρ ρ p.identity (PER.tracker_identity ρ) = 𝟙 _ := by
  apply Assembly.Hom.ext
  rintro ⟨x⟩
  induction x using Quotient.inductionOn with
  | h a =>
    change (ULift.up (Quotient.mk _ (PER.trackerValue (PER.tracker_identity (p := p) ρ) a)) :
      perAssembly.{u, v} (p := p) ρ) = ULift.up (Quotient.mk _ a)
    have h : PER.trackerValue (PER.tracker_identity (p := p) ρ) a = a :=
      Subtype.ext (Part.mem_unique (PER.trackerValue_mem (PER.tracker_identity (p := p) ρ) a)
        (by simp))
    rw [h]

variable (p) in
/-- The modest objects of `RT(B, A)`. -/
abbrev ModestObjects :=
  ObjectProperty.FullSubcategory (IsModestObject : RealizabilityObject.{u, max u v} p → Prop)

variable (p) in
/-- The modest object `X_ρ` of a PER presentation. -/
def perRealization : PerPresentation p ⥤ ModestObjects.{u, v} p where
  obj ρ := ⟨Assembly.quotientObject (perAssembly ρ.per), perAssembly ρ.per, inferInstance,
    ⟨Iso.refl _⟩⟩
  map {ρ τ} f := ObjectProperty.homMk (perDenotation ρ.per τ.per f)
  map_id ρ := by
    apply ObjectProperty.hom_ext
    change Assembly.quotientMap (perMap ρ.per ρ.per p.identity (PER.tracker_identity ρ.per)) = 𝟙 _
    rw [perMap_identity]
    exact Assembly.embedding.map_id _
  map_comp {ρ τ υ} f g := by
    induction f using Quotient.inductionOn with
    | h b =>
    induction g using Quotient.inductionOn with
    | h c =>
      apply ObjectProperty.hom_ext
      change Assembly.quotientMap (perMap ρ.per υ.per _ (b.property.comp c.property)) =
        Assembly.quotientMap (perMap ρ.per τ.per _ b.property) ≫
          Assembly.quotientMap (perMap τ.per υ.per _ c.property)
      rw [← perMap_comp]
      exact Assembly.embedding.map_comp _ _

instance : (perRealization.{u, v} p).Full where
  map_surjective {ρ τ} f := by
    obtain ⟨b, hb, h⟩ := perMap_quotient_surjective f.hom
    exact ⟨⟦⟨b, hb⟩⟧, ObjectProperty.hom_ext _ h⟩

instance : (perRealization.{u, v} p).Faithful where
  map_injective {ρ τ f g} h := by
    induction f using Quotient.inductionOn with
    | h b =>
    induction g using Quotient.inductionOn with
    | h c =>
      have k : Assembly.quotientMap (perMap.{u, v} ρ.per τ.per b.val b.property) =
          Assembly.quotientMap (perMap ρ.per τ.per c.val c.property) :=
        congrArg (fun k : (perRealization p).obj ρ ⟶ (perRealization p).obj τ =>
          InducedCategory.Hom.hom k) h
      exact Quotient.sound ((perMap_eq_iff b.property c.property).mp
        (Assembly.embedding.map_injective k))

instance : (perRealization.{u, v} p).EssSurj where
  mem_essImage Y := by
    obtain ⟨X, hX, ⟨e⟩⟩ := Y.property
    exact ⟨⟨kernelPER X⟩, ⟨ObjectProperty.isoMk _
      ((Assembly.embedding.mapIso (modest_iso_perAssembly X)).symm ≪≫ e)⟩⟩

instance : (perRealization.{u, v} p).IsEquivalence where

variable (p) in
/-- **Proposition 4.8.** Modest objects are equivalent to PER presentations. -/
def perEquivalence : PerPresentation p ≌ ModestObjects.{u, v} p :=
  (perRealization.{u, v} p).asEquivalence

end EffectiveDomainTheory.Relative
