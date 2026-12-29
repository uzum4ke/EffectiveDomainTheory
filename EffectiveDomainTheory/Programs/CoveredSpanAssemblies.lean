import EffectiveDomainTheory.Programs.PartialCoveredSpans
import EffectiveDomainTheory.Semidecidability.EffectiveToposModel
import EffectiveTopos.Topos.Projective

/-!
# Tracked representatives of covered spans (Proposition 38.3, Theorems 38.4 and 38.5)

Let `q : C ↠ X` and `r : D ↠ Y` be name presentations in `RT(B, A)` whose name objects are
assemblies. A covered span between them need not be tracked: its apex is an arbitrary object.

* `TrackedSpan q r`: a covered span whose apex is a partitioned assembly and whose two legs are
  maps of assemblies, hence tracked.
* `trackedCanonical q r f`: for `f : X → Y`, the fibre product `C ×_Y D`, formed from `q ≫ f` and
  `r`, is a subobject of `C × D`, hence an assembly (`assemblyPullback`). Its canonical
  partitioned cover `partitionedCover`, followed by the two projections, is a tracked span that
  denotes `f` (`denote_trackedCanonical`). This is the tracked clause of **Proposition 38.3**.
* `mk_trackedCanonical`: every arrow class of covered spans between such presentations is the
  class of this tracked span, the tracked clause of **Theorem 38.4**.

* `exists_trackedPartial`: for any dominance on `RT(B, A)`, every arrow class of partial covered
  spans between presentations with assembly names has a representative whose apex is a partitioned
  assembly and whose legs are maps of assemblies, the tracked clause of **Theorem 38.5**. The
  representative is the image of the canonical span in `C × D`, an assembly, refined by its
  canonical partitioned cover.

No section of a name cover and no projectivity of a fixed carrier is used. In `Eff`:
`eff_mk_trackedCanonical`; `eff_den_isEquivalence` and `eff_partial_den_isEquivalence`
(Theorems 38.4 and 38.5 for the Rosolini dominance `Σ`); `eff_restriction`; and
`eff_exists_trackedPartial`.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open EffectiveTopos EffectiveTopos.Computability EffectiveTopos.RealizabilityObject

namespace CovPres

variable {A : Type u} {p : RelativePCA A}

/-- The name presentation `q : C ↠ X` whose object of names is the assembly `C`. -/
abbrev assemblyPres {X : RealizabilityObject.{u, max u v} p} (C : Assembly.{u, max u v} p)
    (q : Assembly.quotientObject C ⟶ X) [IsRegularEpi q] :
    Pres (RealizabilityObject.{u, max u v} p) :=
  ⟨X, Assembly.quotientObject C, q, inferInstance⟩

variable {X Y : RealizabilityObject.{u, max u v} p} {C D : Assembly.{u, max u v} p}
variable (q : Assembly.quotientObject C ⟶ X) [IsRegularEpi q]
variable (r : Assembly.quotientObject D ⟶ Y) [IsRegularEpi r]

/-- A tracked covered span from `q` to `r`: its apex is a partitioned assembly and its legs are
maps of assemblies. -/
structure TrackedSpan where
  /-- The refined names, a partitioned assembly. -/
  apex : Assembly.{u, max u v} p
  partitioned : Assembly.IsPartitioned apex
  /-- The tracked refinement of the source names. -/
  leg : apex ⟶ C
  isRegularEpi_leg : IsRegularEpi (Assembly.quotientMap leg)
  /-- The tracked output names. -/
  out : apex ⟶ D
  /-- The interpreted output is constant on the kernel pair of the refined source cover. -/
  descends :
    pullback.fst (Assembly.quotientMap leg ≫ q) (Assembly.quotientMap leg ≫ q) ≫
        Assembly.quotientMap out ≫ r =
      pullback.snd (Assembly.quotientMap leg ≫ q) (Assembly.quotientMap leg ≫ q) ≫
        Assembly.quotientMap out ≫ r

attribute [instance] TrackedSpan.partitioned

variable {q r} in
/-- The covered span underlying a tracked span. -/
def TrackedSpan.toCoveredSpan (t : TrackedSpan q r) :
    CoveredSpan (assemblyPres C q) (assemblyPres D r) where
  apex := Assembly.quotientObject t.apex
  leg := Assembly.quotientMap t.leg
  isRegularEpi_leg := t.isRegularEpi_leg
  out := Assembly.quotientMap t.out
  descends := t.descends

theorem quotientMap_comp {U V W : Assembly.{u, max u v} p} (a : U ⟶ V) (b : V ⟶ W) :
    Assembly.quotientMap (a ≫ b) = Assembly.quotientMap a ≫ Assembly.quotientMap b :=
  Assembly.embedding.map_comp a b

/-- **Proposition 38.3**, tracked refinement: the canonical partitioned cover of the assembly
`C ×_Y D`, followed by its two projections. -/
def trackedCanonical (f : X ⟶ Y) : TrackedSpan q r :=
  let K := assemblyPullback (q ≫ f) r
  have hK : Assembly.quotientMap K.left ≫ q ≫ f = Assembly.quotientMap K.right ≫ r :=
    K.isPullback.w
  have : IsRegularEpi (Assembly.quotientMap K.left) := regularEpi_of_isPullback K.isPullback.flip
  have : IsRegularEpi (Assembly.quotientMap (Assembly.partitionedπ K.source)) :=
    inferInstanceAs (IsRegularEpi (Assembly.embedding.map (Assembly.partitionedπ K.source)))
  { apex := Assembly.partitionedCover K.source
    partitioned := inferInstance
    leg := Assembly.partitionedπ K.source ≫ K.left
    isRegularEpi_leg := by rw [quotientMap_comp]; infer_instance
    out := Assembly.partitionedπ K.source ≫ K.right
    descends := CoveredSpan.kernelPair_eq_of_factor _ f (by
      rw [quotientMap_comp, quotientMap_comp, Category.assoc, Category.assoc, hK,
        Category.assoc]) }

omit [IsRegularEpi q] in
theorem trackedCanonical_spec (f : X ⟶ Y) :
    Assembly.quotientMap (trackedCanonical q r f).leg ≫ q ≫ f =
      Assembly.quotientMap (trackedCanonical q r f).out ≫ r := by
  have hK : Assembly.quotientMap (assemblyPullback (q ≫ f) r).left ≫ q ≫ f =
      Assembly.quotientMap (assemblyPullback (q ≫ f) r).right ≫ r :=
    (assemblyPullback (q ≫ f) r).isPullback.w
  change Assembly.quotientMap (_ ≫ _) ≫ q ≫ f = Assembly.quotientMap (_ ≫ _) ≫ r
  rw [quotientMap_comp, quotientMap_comp, Category.assoc, Category.assoc, hK]

theorem denote_trackedCanonical (f : X ⟶ Y) :
    (trackedCanonical q r f).toCoveredSpan.denote = f :=
  ((trackedCanonical q r f).toCoveredSpan.denote_unique (trackedCanonical_spec q r f)).symm

/-- **Theorem 38.4**, tracked representatives: every arrow class of covered spans between
presentations with assembly names is the class of a tracked span on the canonical partitioned
refinement. -/
theorem mk_trackedCanonical (φ : (⟨assemblyPres C q⟩ : CovPres _) ⟶ ⟨assemblyPres D r⟩) :
    (⟦(trackedCanonical q r (Hom.denote φ)).toCoveredSpan⟧ : Hom _ _) = φ :=
  Hom.denote_injective (by rw [Hom.denote_mk, denote_trackedCanonical])

section Partial

open EffectiveTopos.Partiality (IsDominance)

variable {Ω : RealizabilityObject.{u, max u v} p} {ρ : SubobjectRepresentableBy Ω}
  {σ : Subobject Ω} (hD : IsDominance ρ σ)
  (L : ∀ A : RealizabilityObject.{u, max u v} p, PartialMapClassifier ρ σ A)

/-- A span into assembly names representing `F` has a tracked representative: the image of the
span in `C × D` is an assembly, and its canonical partitioned cover represents `F`. -/
theorem exists_tracked_represents {R : RealizabilityObject.{u, max u v} p}
    {F : X ⟶ (L Y).obj} {a₀ : R ⟶ Assembly.quotientObject C} {b₀ : R ⟶ Assembly.quotientObject D}
    (hF : PartialSpan.Represents (L := L) (P := assemblyPres C q) (Q := assemblyPres D r) a₀ b₀ F) :
    ∃ (W : Assembly.{u, max u v} p) (_ : Assembly.IsPartitioned W) (a : W ⟶ C) (b : W ⟶ D),
      PartialSpan.Represents (L := L) (P := assemblyPres C q) (Q := assemblyPres D r)
        (Assembly.quotientMap a) (Assembly.quotientMap b) F := by
  let k := pairLift a₀ b₀ ≫ (Assembly.productComparisonIso C D).inv
  have hk₁ : k ≫ Assembly.quotientMap (Assembly.fst C D) = a₀ := by
    have : (Assembly.productComparisonIso C D).hom ≫ productFst _ _ =
        Assembly.quotientMap (Assembly.fst C D) := pairLift_fst _ _
    rw [← this, Category.assoc, Iso.inv_hom_id_assoc, pairLift_fst]
  have hk₂ : k ≫ Assembly.quotientMap (Assembly.snd C D) = b₀ := by
    have : (Assembly.productComparisonIso C D).hom ≫ productSnd _ _ =
        Assembly.quotientMap (Assembly.snd C D) := pairLift_snd _ _
    rw [← this, Category.assoc, Iso.inv_hom_id_assoc, pairLift_snd]
  obtain ⟨Z, i, m, hm⟩ := exists_assembly_subobject (imageSubobject k).arrow
  let e : R ⟶ Assembly.quotientObject Z := factorThruImageSubobject k ≫ i.inv
  have he : Epi e := by
    have : IsRegularEpi (factorThruImageSubobject k) := by
      unfold factorThruImageSubobject
      infer_instance
    dsimp [e]
    infer_instance
  have hem : e ≫ Assembly.quotientMap m = k := by
    rw [← hm, Category.assoc, Iso.inv_hom_id_assoc, imageSubobject_arrow_comp]
  have hZ := hF.descend e (p' := Assembly.quotientMap (m ≫ Assembly.fst C D))
    (h' := Assembly.quotientMap (m ≫ Assembly.snd C D))
    (by rw [quotientMap_comp, reassoc_of% hem, hk₁])
    (by rw [quotientMap_comp, reassoc_of% hem, hk₂])
  have : IsRegularEpi (Assembly.quotientMap (Assembly.partitionedπ Z)) :=
    inferInstanceAs (IsRegularEpi (Assembly.embedding.map (Assembly.partitionedπ Z)))
  refine ⟨Assembly.partitionedCover Z, inferInstance,
    Assembly.partitionedπ Z ≫ m ≫ Assembly.fst C D, Assembly.partitionedπ Z ≫ m ≫ Assembly.snd C D,
    ?_⟩
  rw [quotientMap_comp _ (m ≫ Assembly.fst C D), quotientMap_comp _ (m ≫ Assembly.snd C D)]
  exact hZ.precomp (Assembly.quotientMap (Assembly.partitionedπ Z))

/-- **Theorem 38.5**, tracked representatives: every arrow class of partial covered spans between
presentations with assembly names has a representative on a partitioned assembly with tracked
legs. -/
theorem exists_trackedPartial
    (φ : (⟨assemblyPres C q⟩ : PCovPres hD L) ⟶ ⟨assemblyPres D r⟩) :
    ∃ (W : Assembly.{u, max u v} p) (_ : Assembly.IsPartitioned W) (a : W ⟶ C) (b : W ⟶ D)
      (hab : PartialSpan.Represents (L := L) (P := assemblyPres C q) (Q := assemblyPres D r)
        (Assembly.quotientMap a) (Assembly.quotientMap b) (PCovPres.Hom.denote φ)),
      (⟦PartialSpan.ofRepresents _ _ hab⟧ : PCovPres.Hom _ _) = φ := by
  obtain ⟨W, hW, a, b, hab⟩ := exists_tracked_represents q r L
    (PartialSpan.represents_canonical L (P := assemblyPres C q) (Q := assemblyPres D r)
      (PCovPres.Hom.denote φ))
  exact ⟨W, hW, a, b, hab, PCovPres.Hom.denote_injective
    (PartialSpan.denote_ofRepresents L _ _ hab)⟩

end Partial

end CovPres

namespace EffectiveToposModel

open CovPres EffectiveTopos.Partiality

/-- **Theorem 38.4** in `Eff`, tracked representatives: for name presentations with assembly
names, every arrow class of covered spans has a tracked representative on a partitioned
refinement. -/
theorem eff_mk_trackedCanonical {X Y : E.{v}} {C D : NativeAssembly.{v}}
    (q : Assembly.quotientObject C ⟶ X) [IsRegularEpi q]
    (r : Assembly.quotientObject D ⟶ Y) [IsRegularEpi r]
    (φ : (⟨assemblyPres C q⟩ : CovPres E.{v}) ⟶ ⟨assemblyPres D r⟩) :
    (⟦(trackedCanonical q r (CovPres.Hom.denote φ)).toCoveredSpan⟧ : CovPres.Hom _ _) = φ :=
  mk_trackedCanonical q r φ

/-- **Theorem 38.4** in `Eff`: denotation of covered spans is an equivalence. -/
theorem eff_den_isEquivalence : (CovPres.den E.{v}).IsEquivalence := inferInstance

/-- **Theorem 38.5** in `Eff`: denotation of partial covered spans is an equivalence with the
category of `Σ`-partial maps, for the Rosolini dominance and its native partial-map classifier. -/
theorem eff_partial_den_isEquivalence :
    (PCovPres.den rosoliniDominance.{v} nativeClassifier).IsEquivalence := inferInstance

/-- **Theorem 38.5** in `Eff`: the restriction structure on partial covered spans. -/
def eff_restriction : Restriction (PCovPres rosoliniDominance.{v} nativeClassifier) :=
  PCovPres.restriction _ _

/-- **Theorem 38.5** in `Eff`, tracked representatives. -/
theorem eff_exists_trackedPartial {X Y : E.{v}} {C D : NativeAssembly.{v}}
    (q : Assembly.quotientObject C ⟶ X) [IsRegularEpi q]
    (r : Assembly.quotientObject D ⟶ Y) [IsRegularEpi r]
    (φ : (⟨assemblyPres C q⟩ : PCovPres rosoliniDominance.{v} nativeClassifier) ⟶
      ⟨assemblyPres D r⟩) :
    ∃ (W : NativeAssembly.{v}) (_ : Assembly.IsPartitioned W) (a : W ⟶ C) (b : W ⟶ D)
      (hab : PartialSpan.Represents (L := nativeClassifier) (P := assemblyPres C q)
        (Q := assemblyPres D r) (Assembly.quotientMap a) (Assembly.quotientMap b)
        (PCovPres.Hom.denote φ)),
      (⟦PartialSpan.ofRepresents _ _ hab⟧ : PCovPres.Hom _ _) = φ :=
  exists_trackedPartial q r _ _ φ

end EffectiveToposModel

end EffectiveDomainTheory
