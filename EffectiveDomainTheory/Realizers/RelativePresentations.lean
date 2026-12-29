import EffectiveDomainTheory.Realizers.RelativeFormulas

/-!
# Transport of exact-completion presentations (Proposition 26.7)

Choose exact-completion presentations of objects of `RT(B, A)`: partitioned name assemblies
with regular epic covers (`CoverOf X`). Proposition 26.7 says that tracked lifts of maps, taken
modulo equality after the quotient maps, present the same category. Equations hold iff the
lifted pairs factor through the target kernel pairs, and the conclusion does not depend on the
selected covers.

* `TrackedLift PX PY`: a tracked map of names that descends to a map `X → Y`;
  `TrackedLift.interpret` is the descended map.
* `TrackedLift.exists_interpret_eq`: every map lifts on the projective source cover through the
  target cover.
* `TrackedLift.interpret_eq_iff`: two lifts have the same interpretation iff they agree after the
  target quotient. `TrackedLift.interpretEquiv` is the resulting bijection between lifts modulo
  this equality and the hom-set. Composition and identities are respected
  (`TrackedLift.interpret_comp`, `TrackedLift.interpret_id`).
* `TrackedLift.interpret_eq_iff_proofNames`: equality of interpretations holds iff the lifted
  pair has a tracked proof-name map into any selected proof cover of the kernel pair of the
  target cover. This is the presentation of an equation, such as an algebra law, by tracked
  proof names.
* `CoverOf.exists_comparison`: two presentations of the same object are compared by tracked
  lifts of the identity in both directions, whose composites interpret identities.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v

namespace EffectiveDomainTheory.Relative

open EffectiveTopos EffectiveTopos.Computability EffectiveTopos.Realizability
open EffectiveTopos.RealizabilityObject
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory
open InternalLogic

variable {A : Type u} {p : RelativePCA A}

/-- The image of a regular epimorphism followed by a mono is the mono. -/
theorem imageSubobject_regularEpi_comp {C : Type*} [Category C] [Regular C] {X Y Z : C}
    (e : X ⟶ Y) [IsRegularEpi e] (m : Y ⟶ Z) [Mono m] :
    imageSubobject (e ≫ m) = Subobject.mk m := by
  rw [← exists_imageSubobject, imageSubobject_eq_exists_top e, ← Subobject.pullback_top e,
    exists_pullback_cover, ← imageSubobject_eq_exists_top, imageSubobject_mono]

/-- An image lies in an equalizer iff the map equalizes. -/
theorem imageSubobject_le_equalizerSubobject_iff {C : Type*} [Category C] [HasImages C]
    [HasEqualizers C] {W Y Z : C} (f : W ⟶ Y) (a b : Y ⟶ Z) :
    imageSubobject f ≤ equalizerSubobject a b ↔ f ≫ a = f ≫ b := by
  constructor
  · intro h
    have hf : f = factorThruImageSubobject f ≫ Subobject.ofLE _ _ h ≫
        (equalizerSubobject a b).arrow := by simp
    rw [hf]
    simp only [Category.assoc]
    rw [equalizerSubobject_arrow_comp]
  · intro h
    have hfac := (equalizerSubobject_factors_iff a b f).mpr h
    exact imageSubobject_le f (Subobject.factorThru _ f hfac) (Subobject.factorThru_arrow _ _ _)

/-- An exact-completion presentation of `X`: partitioned names and a regular epic cover. -/
structure CoverOf (X : RealizabilityObject.{u, max u v} p) where
  /-- The names `P_X`. -/
  names : Assembly.{u, max u v} p
  [partitioned : Assembly.IsPartitioned names]
  /-- The cover `q_X : P_X ↠ X`. -/
  cover : Assembly.quotientObject names ⟶ X
  [regularEpi : IsRegularEpi cover]

attribute [instance] CoverOf.partitioned CoverOf.regularEpi

/-- Every object has a presentation. -/
theorem CoverOf.nonempty (X : RealizabilityObject.{u, max u v} p) : Nonempty (CoverOf X) := by
  obtain ⟨c⟩ := exists_partitionedPresentation X
  have := c.regularEpi
  exact ⟨⟨c.base, c.quotient⟩⟩

variable {X Y Z : RealizabilityObject.{u, max u v} p}

/-- A tracked map of names that descends along the covers to a map `X → Y`. -/
def TrackedLift (PX : CoverOf X) (PY : CoverOf Y) : Type _ :=
  {l : PX.names ⟶ PY.names // ∃ f : X ⟶ Y, Assembly.quotientMap l ≫ PY.cover = PX.cover ≫ f}

namespace TrackedLift

variable {PX : CoverOf X} {PY : CoverOf Y} {PZ : CoverOf Z}

/-- The interpretation of a lift: the map it descends to. -/
def interpret (l : TrackedLift PX PY) : X ⟶ Y := l.property.choose

theorem interpret_spec (l : TrackedLift PX PY) :
    Assembly.quotientMap l.val ≫ PY.cover = PX.cover ≫ l.interpret :=
  l.property.choose_spec

/-- A lift of `f` interprets `f`. -/
theorem interpret_eq_of_spec (l : TrackedLift PX PY) {f : X ⟶ Y}
    (hf : Assembly.quotientMap l.val ≫ PY.cover = PX.cover ≫ f) : l.interpret = f :=
  (cancel_epi PX.cover).mp (l.interpret_spec.symm.trans hf)

/-- Two lifts have the same interpretation iff they agree after the target quotient. -/
theorem interpret_eq_iff (l l' : TrackedLift PX PY) :
    l.interpret = l'.interpret ↔
      Assembly.quotientMap l.val ≫ PY.cover = Assembly.quotientMap l'.val ≫ PY.cover := by
  rw [l.interpret_spec, l'.interpret_spec]
  exact (cancel_epi PX.cover).symm

/-- Every map lifts on the projective source cover through the target cover. -/
theorem exists_interpret_eq (PX : CoverOf X) (PY : CoverOf Y) (f : X ⟶ Y) :
    ∃ l : TrackedLift PX PY, l.interpret = f := by
  obtain ⟨g, hg⟩ := exists_lift_of_partitioned PY.cover (PX.cover ≫ f)
  obtain ⟨l, rfl⟩ := Assembly.embedding_full g
  exact ⟨⟨l, f, hg⟩, interpret_eq_of_spec _ hg⟩

/-- Composition of lifts. -/
def comp (l : TrackedLift PX PY) (m : TrackedLift PY PZ) : TrackedLift PX PZ :=
  ⟨l.val ≫ m.val, l.interpret ≫ m.interpret, by
    rw [quotientMap_comp, Category.assoc, m.interpret_spec, reassoc_of% l.interpret_spec]⟩

/-- Composition of lifts represents composition after descent. -/
theorem interpret_comp (l : TrackedLift PX PY) (m : TrackedLift PY PZ) :
    (l.comp m).interpret = l.interpret ≫ m.interpret :=
  interpret_eq_of_spec _ (by
    change Assembly.quotientMap (l.val ≫ m.val) ≫ _ = _
    rw [quotientMap_comp, Category.assoc, m.interpret_spec, reassoc_of% l.interpret_spec])

variable (PX) in
/-- The identity lift. -/
def id : TrackedLift PX PX :=
  ⟨𝟙 _, 𝟙 _, by
    rw [show Assembly.quotientMap (𝟙 PX.names) = 𝟙 _ from Assembly.embedding.map_id _,
      Category.id_comp, Category.comp_id]⟩

theorem interpret_id : (id PX).interpret = 𝟙 X :=
  interpret_eq_of_spec _ (by
    change Assembly.quotientMap (𝟙 PX.names) ≫ _ = _
    rw [show Assembly.quotientMap (𝟙 PX.names) = 𝟙 _ from Assembly.embedding.map_id _,
      Category.id_comp, Category.comp_id])

variable (PX PY) in
/-- Lifts modulo equality after the target quotient. -/
def setoid : Setoid (TrackedLift PX PY) where
  r l l' := Assembly.quotientMap l.val ≫ PY.cover = Assembly.quotientMap l'.val ≫ PY.cover
  iseqv := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩

variable (PX PY) in
/-- **Proposition 26.7**: tracked lifts modulo equality after the quotient maps have precisely
the original hom-sets. -/
def interpretEquiv : Quotient (setoid PX PY) ≃ (X ⟶ Y) where
  toFun := Quotient.lift interpret fun l l' h => (interpret_eq_iff l l').mpr h
  invFun f := Quotient.mk _ (exists_interpret_eq PX PY f).choose
  left_inv := by
    rintro ⟨l⟩
    apply Quotient.sound
    change Assembly.quotientMap _ ≫ PY.cover = _
    exact (interpret_eq_iff _ _).mp (exists_interpret_eq PX PY l.interpret).choose_spec
  right_inv f := (exists_interpret_eq PX PY f).choose_spec

/-- The kernel pair of the target cover, as a relation on pairs of names. -/
def kernelRelation (PY : CoverOf Y) :
    Subobject (Assembly.quotientObject (Assembly.product PY.names PY.names)) :=
  equalizerSubobject (Assembly.quotientMap (Assembly.fst PY.names PY.names) ≫ PY.cover)
    (Assembly.quotientMap (Assembly.snd PY.names PY.names) ≫ PY.cover)

/-- Every relation on a partitioned assembly has a partitioned proof cover. -/
theorem ProofCover.nonempty {P : Assembly.{u, max u v} p} [Assembly.IsPartitioned P]
    (R : Subobject (Assembly.quotientObject P)) : Nonempty (ProofCover (𝟙 _) R) := by
  obtain ⟨c⟩ := exists_partitionedPresentation (R : RealizabilityObject.{u, max u v} p)
  have := c.regularEpi
  obtain ⟨d, hd⟩ := Assembly.embedding_full (c.quotient ≫ R.arrow)
  refine ⟨⟨c.base, inferInstance, d, ?_⟩⟩
  rw [show Assembly.quotientMap d = _ from hd, imageSubobject_regularEpi_comp,
    Subobject.mk_arrow, Subobject.pullback_id]

/-- **Proposition 26.7**, equations. For any selected proof cover `E` of the kernel pair of the
target cover, two lifts have the same interpretation iff their pair has a tracked proof-name
map into `E`. -/
theorem interpret_eq_iff_proofNames (E : ProofCover (𝟙 _) (kernelRelation PY))
    (l l' : TrackedLift PX PY) :
    l.interpret = l'.interpret ↔
      ∃ t : PX.names ⟶ E.obj, t ≫ E.endpoint = Assembly.pairLift l.val l'.val := by
  have hE : imageSubobject (Assembly.quotientMap E.endpoint) = kernelRelation PY := by
    rw [E.image_eq, Subobject.pullback_id]
  rw [interpret_eq_iff, ← image_le_iff_exists_map, hE, kernelRelation,
    imageSubobject_le_equalizerSubobject_iff]
  have h₁ : Assembly.quotientMap (Assembly.pairLift l.val l'.val) ≫
      Assembly.quotientMap (Assembly.fst PY.names PY.names) = Assembly.quotientMap l.val := by
    rw [← quotientMap_comp, Assembly.pairLift_fst]
  have h₂ : Assembly.quotientMap (Assembly.pairLift l.val l'.val) ≫
      Assembly.quotientMap (Assembly.snd PY.names PY.names) = Assembly.quotientMap l'.val := by
    rw [← quotientMap_comp, Assembly.pairLift_snd]
  rw [← Category.assoc, ← Category.assoc, h₁, h₂]

end TrackedLift

/-- **Proposition 26.7**, independence. Two presentations of `X` are compared by tracked lifts
of the identity in both directions, and their composites interpret identities. -/
theorem CoverOf.exists_comparison (PX PX' : CoverOf X) :
    ∃ (l : TrackedLift PX PX') (l' : TrackedLift PX' PX), l.interpret = 𝟙 X ∧
      l'.interpret = 𝟙 X ∧ (l.comp l').interpret = 𝟙 X ∧ (l'.comp l).interpret = 𝟙 X := by
  obtain ⟨l, hl⟩ := TrackedLift.exists_interpret_eq PX PX' (𝟙 X)
  obtain ⟨l', hl'⟩ := TrackedLift.exists_interpret_eq PX' PX (𝟙 X)
  exact ⟨l, l', hl, hl', by rw [TrackedLift.interpret_comp, hl, hl', Category.comp_id],
    by rw [TrackedLift.interpret_comp, hl, hl', Category.comp_id]⟩

end EffectiveDomainTheory.Relative
