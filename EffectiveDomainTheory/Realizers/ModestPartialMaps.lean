import EffectiveDomainTheory.Realizers.ModestProofCovers
import EffectiveDomainTheory.Semidecidability.ChoiceFreeFoundation
import EffectiveDomainTheory.Realizers.RelativePartialMaps
import EffectiveDomainTheory.Programs.RelativeEnhancement
import EffectiveDomainTheory.Programs.RelativeCoding
import EffectiveDomainTheory.Realizers.CoveredWitnesses

/-!
# Partial maps with modest target names (Theorem 27.1, Proposition 27.2, Corollary 27.3,
Theorems 39.1(4) and 39.2)

All constructions are in a nondegenerate algebra, where the stream object is modest.

* **Theorem 27.1 (ii), externalization.** `ChoiceFree.PartialPresentation.toPartial_surjective`:
  every map `P → LΣ X_τ` from a partitioned `P` is presented. Its classifier is lifted to a stream
  through the modest stream object and its value to the modest support assembly `P_τ`, both by
  Lemma 4.6. `ChoiceFree.ExtPartialMap.toPartial_surjective`: every internal partial map
  `X_ρ ⇀ X_τ` is represented by an external partial map whose tracker searches for a first hit.
  Hence internalization is full (`ChoiceFree.ExternalPartial.realize_full`). With the PER
  presentation of a modest assembly by unique-value comprehension
  (`ChoiceFree.modest_iso_perAssembly`), it is an equivalence onto the modest objects
  (`ChoiceFree.ExternalPartial.isEquivalence_realizeModest`).
* **Proposition 27.2** (Exact implementation with modest target names). For partitioned names `C`,
  a semidecidable `S ≤ C` and a modest cover `r : D ↠ Y`, `ChoiceFree.exists_exactImplementation`
  gives a stream `θ` with `streamClassifier θ = S` and a map `w` on `Hit θ` tracked by
  `firstHitCode t s`: search the stream for its first hit and run the tracker `s` of the lifted
  value `v : H_θ → D` there. After `r`, `w` interprets the given value. Hence
  `ChoiceFree.exists_adequate`: every `Σ`-partial map has a partial implementation on `C` with
  domain exactly `q⁻¹(dom f)` and output in `D`. `Adequate.reindex`: implementations pull back
  along tracked parameter maps. `Adequate.reindex_spans`: substitution pulls back the domain
  mono, and implementations obtained from other stream or value representatives have the same
  interpreted spans before and after substitution.
* **Corollary 27.3**, modest-target clause. `ChoiceFree.exists_hitWitness`: the pulled-back domain
  of an implemented partial operation is classified by a stream lifted through the modest stream
  object, and its value lifts to the modest target names on the hit assembly. The resulting
  finite-hit span represents the operation (`ChoiceFree.exists_represents_hits`, with
  `CovPres.represents_hits` of `CoveredWitnesses`). `ChoiceFree.hitWitness_change`: changing the
  stream representative transports hits by first-hit search, and changing the output name leaves
  a witness in the kernel pair of the output cover.
* **Theorem 39.1(4)**, second sentence. For a modest target name cover, the compiler maps of
  39.1(2) are constructed by Lemma 4.6 and Proposition 27.2:
  `ChoiceFree.exists_total_implementation` and `ChoiceFree.exists_adequate`.
* **Theorem 39.2**, modest clause. When `C_P` is modest, `ChoiceFree.exists_iterCode` and
  `ChoiceFree.exists_feedbackCode` construct the upper arrows of the two squares by Lemma 4.6.
* The selections in `ExtPartialMap.value`, `ExtPartialMap.toPartial` and
  `PartialPresentation.domValue` pick uniquely determined values
  (`ExtPartialMap.value_eq`, `existsUnique_toPartial`, `existsUnique_domValue`).
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v

namespace EffectiveDomainTheory.Relative

open EffectiveTopos EffectiveTopos.Computability EffectiveTopos.Realizability
open EffectiveTopos.RealizabilityObject EffectiveTopos.Partiality
open CategoryTheory CategoryTheory.Limits
open Programs IndexedLogic Admitted
open PartialCombinatoryAlgebra (Term)

variable {A : Type u} {p : RelativePCA A}

/-! ## The uniquely determined selections of §27.1 -/

section Unique

variable {τ : PER A} {P : Assembly.{u, max u v} p}

theorem existsUnique_domValue (R : PartialPresentation τ P) :
    ∃! d : (streamClassifier R.stream : RealizabilityObject p) ⟶
        Assembly.quotientObject (perAssembly τ), R.domCover ≫ d = R.hitValue :=
  ⟨R.domValue, R.domCover_domValue, fun _ hd =>
    (cancel_epi R.domCover).mp (hd.trans R.domCover_domValue.symm)⟩

theorem existsUnique_toPartial {ρ : PER A}
    (L : PartialMapClassifier truthRepresentation (sigmaTruth.{u, v} p)
      (Assembly.quotientObject (perAssembly.{u, v} (p := p) τ)))
    (F : ExtPartialMap p ρ τ) :
    ∃! g : Assembly.quotientObject (perAssembly.{u, v} (p := p) ρ) ⟶ L.obj,
      Assembly.quotientMap (perQuotient ρ) ≫ g = F.toPresentation.toPartial L :=
  ⟨F.toPartial L, F.toPartial_spec L, fun _ hg =>
    (cancel_epi (Assembly.quotientMap (perQuotient ρ))).mp (hg.trans (F.toPartial_spec L).symm)⟩

end Unique

namespace ChoiceFree

variable [Nontrivial A]

/-! ## Theorem 27.1 (ii): externalization -/

namespace PartialPresentation

open Relative.PartialPresentation

variable {τ : PER A} {P : Assembly.{u, max u v} p}
variable (L : PartialMapClassifier truthRepresentation (sigmaTruth.{u, v} p)
  (Assembly.quotientObject (perAssembly.{u, v} (p := p) τ)))

/-- **§27.1**, without external choice: every map `P → LΣ X_τ` from a partitioned `P` is
presented. The domain stream and the value are lifted by Lemma 4.6, through the modest stream
object and the modest support assembly `P_τ`. -/
theorem toPartial_surjective [Assembly.IsPartitioned P] :
    Function.Surjective (Relative.PartialPresentation.toPartial (τ := τ) (P := P) L) := by
  intro a
  let m := pullback.snd L.defined a
  let vm := pullback.fst L.defined a
  have sq : IsPullback vm m L.defined a := IsPullback.of_hasPullback L.defined a
  have hD : Semidecidable p (Subobject.mk m) := L.admissible_pullback_span sq
  obtain ⟨θ, hθ⟩ := ChoiceFree.exists_stream_of_semidecidable _ hD
  have hfac : (Subobject.mk m).Factors (Assembly.quotientMap (hitProj θ)) := by
    rw [← hθ, ← hitProj_image]
    exact (Subobject.factors_iff _ _).mpr ⟨_, imageSubobject_arrow_comp _⟩
  obtain ⟨e₀, he₀⟩ := (Subobject.mk_factors_iff m _).mp hfac
  replace he₀ : e₀ ≫ m = Assembly.quotientMap (hitProj θ) := he₀
  obtain ⟨v, hl⟩ := exists_modest_lift (Assembly.quotientMap (perQuotient τ)) (e₀ ≫ vm)
  have hl' : Assembly.quotientMap (v ≫ perQuotient τ) = e₀ ≫ vm := by
    rw [quotientMap_comp]; exact hl
  have hext : ∀ h h' : hitAssembly θ, h.val.1 = h'.val.1 →
      τ.rel (v h).down.val (v h').down.val := by
    intro h h' hh
    have h₁ : Assembly.quotientMap (Assembly.fiberFst (hitProj θ) (hitProj θ)) ≫ e₀ =
        Assembly.quotientMap (Assembly.fiberSnd (hitProj θ) (hitProj θ)) ≫ e₀ := by
      apply (cancel_mono m).mp
      rw [Category.assoc, Category.assoc, he₀, ← quotientMap_comp, ← quotientMap_comp,
        fiber_hitProj]
    have key : Assembly.fiberFst (hitProj θ) (hitProj θ) ≫ v ≫ perQuotient τ =
        Assembly.fiberSnd (hitProj θ) (hitProj θ) ≫ v ≫ perQuotient τ := by
      apply Assembly.embedding.map_injective
      change Assembly.quotientMap _ = Assembly.quotientMap _
      rw [quotientMap_comp, quotientMap_comp (Assembly.fiberSnd _ _), hl', reassoc_of% h₁]
    let z : Assembly.fiber (hitProj θ) (hitProj θ) := ⟨(h, h'), hh⟩
    exact (perQuotient_eq_iff τ _ _).mp (congrArg (fun k => Assembly.Hom.toFun k z) key)
  let R : PartialPresentation τ P := ⟨θ, v, hext⟩
  refine ⟨R, ?_⟩
  let J := Subobject.isoOfEq _ _ hθ ≪≫ Subobject.underlyingIso m
  have hJm : J.hom ≫ m = (streamClassifier θ).arrow := by
    simp [J, Subobject.isoOfEq]
  have hde : R.domCover ≫ J.hom = e₀ := by
    apply (cancel_mono m).mp
    rw [Category.assoc, hJm, he₀]
    exact domCover_arrow R
  have hJv : J.hom ≫ vm = R.domValue := by
    apply (cancel_epi R.domCover).mp
    rw [domCover_domValue, hitValue, hl', reassoc_of% hde]
  apply L.hom_ext
  intro T x y
  rw [toPartial_test, L.value_iff sq]
  constructor
  · rintro ⟨w, hw₁, hw₂⟩
    exact ⟨w ≫ J.hom, by rw [Category.assoc, hJm, hw₁], by rw [Category.assoc, hJv, hw₂]⟩
  · rintro ⟨w, hw₁, hw₂⟩
    refine ⟨w ≫ J.inv, ?_, ?_⟩
    · rw [Category.assoc, ← hJm, J.inv_hom_id_assoc, hw₁]
    · rw [Category.assoc, ← hJv, J.inv_hom_id_assoc, hw₂]

/-- **§27.1**: presentation classes over a partitioned parameter correspond to maps
`P → LΣ X_τ`, by the choice-free surjectivity. -/
def equiv [Assembly.IsPartitioned P] :
    Quotient (Setoid.ker (Relative.PartialPresentation.toPartial (τ := τ) (P := P) L)) ≃
      (Assembly.quotientObject P ⟶ L.obj) :=
  Setoid.quotientKerEquivOfSurjective _ (toPartial_surjective L)

end PartialPresentation

namespace ExtPartialMap

open Relative.ExtPartialMap

variable {ρ τ : PER A}
variable (L : PartialMapClassifier truthRepresentation (sigmaTruth.{u, v} p)
  (Assembly.quotientObject (perAssembly.{u, v} (p := p) τ)))

/-- **Theorem 27.1**, externalization without external choice: every internal partial map
`X_ρ → LΣ X_τ` is represented. The classifier and the value are lifted by Lemma 4.6; the tracker
searches for a first hit and outputs the lifted value there. -/
theorem toPartial_surjective :
    Function.Surjective (Relative.ExtPartialMap.toPartial (p := p) (ρ := ρ) L) := by
  intro z
  obtain ⟨R, hR⟩ := ChoiceFree.PartialPresentation.toPartial_surjective L
    (Assembly.quotientMap (perQuotient.{u, v} (p := p) ρ) ≫ z)
  have hker : (R.reindex (Assembly.fiberFst (perQuotient ρ) (perQuotient ρ))).toPartial L =
      (R.reindex (Assembly.fiberSnd (perQuotient ρ) (perQuotient ρ))).toPartial L := by
    rw [PartialPresentation.toPartial_reindex, PartialPresentation.toPartial_reindex, hR,
      ← Category.assoc, ← Category.assoc, ← quotientMap_comp, ← quotientMap_comp,
      kernel_condition]
  obtain ⟨hHit, hval⟩ := (PartialPresentation.toPartial_eq_iff L _ _).mp hker
  have hsat : ∀ a a' : perCover.{u, v} (p := p) ρ, ρ.rel a.down.val a'.down.val →
      a ∈ Hit R.stream → a' ∈ Hit R.stream := by
    intro a a' h ha
    have hz : (⟨(a, a'), (perQuotient_eq_iff ρ a a').mpr h⟩ :
        Assembly.fiber (perQuotient.{u, v} (p := p) ρ) (perQuotient ρ)) ∈
          Hit (R.reindex (Assembly.fiberFst (perQuotient ρ) (perQuotient ρ))).stream := ha
    rw [hHit] at hz
    exact hz
  obtain ⟨t, ht, hts⟩ := stream_family_name R.stream
  obtain ⟨s, hs, hsv⟩ := R.value.tracked
  have happ : ∀ (a : perCover.{u, v} (p := p) ρ) (ha : a ∈ Hit R.stream),
      (R.value ⟨(a, ULift.up (Nat.find ha)), Nat.find_spec ha⟩).down.val ∈
        p.app (firstHitCode p t s) a.down.val := by
    intro a ha
    obtain ⟨c, hc, hcs⟩ := hts a.down.val a rfl
    rw [app_firstHitCode hc hcs ha]
    obtain ⟨b, hb, hbv⟩ := hsv _ ⟨(a, ULift.up (Nat.find ha)), Nat.find_spec ha⟩
      ⟨a.down.val, rfl, rfl⟩
    subst hbv
    exact hb
  let F : ExtPartialMap p ρ τ :=
    { stream := R.stream
      saturated := hsat
      tracker := firstHitCode p t s
      tracker_mem := firstHitCode_mem ht hs
      defined := fun a ha => ⟨_, happ a ha,
        (R.value ⟨(a, ULift.up (Nat.find ha)), Nat.find_spec ha⟩).down.property⟩
      extensional := fun a a' ha ha' h b hb b' hb' => by
        rw [← Part.mem_unique (happ a ha) hb, ← Part.mem_unique (happ a' ha') hb']
        exact hval ⟨(⟨(a, a'), (perQuotient_eq_iff ρ a a').mpr h⟩, ULift.up (Nat.find ha)),
          Nat.find_spec ha⟩ ⟨(⟨(a, a'), (perQuotient_eq_iff ρ a a').mpr h⟩,
            ULift.up (Nat.find ha')), Nat.find_spec ha'⟩ rfl }
  refine ⟨F, ?_⟩
  apply (cancel_epi (Assembly.quotientMap (perQuotient ρ))).mp
  rw [toPartial_spec, ← hR, PartialPresentation.toPartial_eq_iff]
  refine ⟨rfl, ?_⟩
  rintro ⟨⟨a, n⟩, hn⟩ ⟨⟨a', m⟩, hm⟩ rfl
  change τ.rel (F.value a ⟨n.down, hn⟩).down.val _
  rw [F.value_eq ⟨n.down, hn⟩ (happ a ⟨n.down, hn⟩)]
  exact R.extensional _ _ rfl

end ExtPartialMap

/-! ## Theorem 27.1: internalization is full, and an equivalence onto modest objects -/

omit [Nontrivial A] in
theorem existsUnique_class (X : Assembly.{u, max u v} p) [X.IsModest] (x : X) :
    ∃! c : Quotient (kernelPER X).setoid,
      ∃ a, ∃ h : X.realizes a x, c = Quotient.mk _ ⟨a, x, h, h⟩ := by
  obtain ⟨a, ha⟩ := X.inhabited x
  refine ⟨_, ⟨a, ha, rfl⟩, ?_⟩
  rintro c ⟨b, hb, rfl⟩
  exact Quotient.sound ⟨x, hb, ha⟩

/-- **Proposition 4.8**, objects, by unique-value comprehension: a modest assembly is isomorphic
to its PER quotient. An element goes to the class of its names, a class to the element its names
realize. -/
def modest_iso_perAssembly (X : Assembly.{u, max u v} p) [X.IsModest] :
    X ≅ perAssembly.{u, v} (kernelPER X) where
  hom :=
    { toFun := fun x => ULift.up (uniqueChoice (existsUnique_class X x))
      tracked := ⟨p.identity, RelativePCA.identity_mem, fun a x ha => by
        refine ⟨a, by simp, (⟨x, ha, ha⟩ : (kernelPER X).rel a a), ?_⟩
        obtain ⟨b, hb, e⟩ := uniqueChoice_spec (existsUnique_class X x)
        exact (Quotient.sound (show (kernelPER X).rel a b from ⟨x, ha, hb⟩)).trans e.symm⟩ }
  inv :=
    { toFun := fun c => Quotient.lift (fun a : (kernelPER X).support =>
          uniqueChoice (existsUnique_realized X a))
        (fun a b h => by
          obtain ⟨x, ha, hb⟩ := h
          exact (uniqueChoice_eq _ ha).trans (uniqueChoice_eq _ hb).symm) c.down
      tracked := ⟨p.identity, RelativePCA.identity_mem, by
        rintro a ⟨c⟩ ⟨ha, rfl⟩
        exact ⟨a, by simp, uniqueChoice_spec (existsUnique_realized X ⟨a, ha⟩)⟩⟩ }
  hom_inv_id := by
    apply Assembly.Hom.ext
    intro x
    obtain ⟨b, hb, e⟩ := uniqueChoice_spec (existsUnique_class X x)
    change Quotient.lift _ _ (uniqueChoice (existsUnique_class X x)) = x
    rw [e]
    exact uniqueChoice_eq _ hb
  inv_hom_id := by
    apply Assembly.Hom.ext
    rintro ⟨c⟩
    induction c using Quotient.inductionOn with
    | h a =>
      change ULift.up (uniqueChoice (existsUnique_class X
        (uniqueChoice (existsUnique_realized X a)))) = ULift.up (Quotient.mk _ a)
      have hx := uniqueChoice_spec (existsUnique_realized X a)
      obtain ⟨b, hb, e⟩ := uniqueChoice_spec (existsUnique_class X
        (uniqueChoice (existsUnique_realized X a)))
      rw [e]
      exact congrArg ULift.up (Quotient.sound ⟨_, hb, hx⟩)

namespace ExternalPartial

open Relative.ExternalPartial

/-- **Theorem 27.1**: internalization is full, by the choice-free externalization. -/
theorem realize_full : (realize (p := p)).Full where
  map_surjective {X Y} φ := by
    obtain ⟨F, hF⟩ := ExtPartialMap.toPartial_surjective (sigmaLift _) φ.of
    exact ⟨⟦F⟧, Kleisli.hom_ext hF⟩

omit [Nontrivial A] in
/-- **Theorem 27.1**: every modest object of `ParΣ(R)` is internalized from a PER, through its
PER presentation by unique-value comprehension. The algebra is nondegenerate: `ParΣ(R)` is built
from the dominance, whose choice-free proof (`ChoiceFree.rosoliniDominance`) is for a
nondegenerate algebra. -/
theorem realizeModest_essSurj [Nontrivial A] : (realizeModest (p := p)).EssSurj where
  mem_essImage Y := by
    obtain ⟨X, hX, ⟨e⟩⟩ := Y.property
    have := hX
    exact ⟨⟨kernelPER X⟩, ⟨ObjectProperty.isoMk _ ((Kleisli.Adjunction.toKleisli _).mapIso
      ((Assembly.embedding.mapIso (modest_iso_perAssembly X)).symm ≪≫ e))⟩⟩

/-- **Theorem 27.1** (partial-map adequacy), without external choice: external partial maps are
equivalent to the full subcategory of `ParΣ(R)` on modest objects. -/
theorem isEquivalence_realizeModest : (realizeModest (p := p)).IsEquivalence := by
  have := realize_full (p := p)
  have := realizeModest_essSurj (p := p)
  exact {}

end ExternalPartial

/-! ## Proposition 27.2: exact implementation with modest target names -/

section Exact

variable {C : Assembly.{u, max u v} p}

/-- First-hit search on the hit support: a name of `c` goes to the name of `c` paired with the
first hit stage. Tracked by `firstHitCode t 1` for a tracker `t` of the stream. -/
def firstHitMap (θ : C ⟶ streams.{u, v} p) (t : A) (ht : t ∈ p.permitted)
    (hts : ∀ a x, C.realizes a x → ∃ c, c ∈ p.app t a ∧ StreamName p c (streamBits p (θ x))) :
    Assembly.restrict C (fun c => c ∈ Hit θ) ⟶ hitAssembly θ where
  toFun c := ⟨(c.val, ULift.up (Nat.find c.property)), Nat.find_spec c.property⟩
  tracked := ⟨firstHitCode p t p.identity, firstHitCode_mem ht RelativePCA.identity_mem,
    fun a c ha => by
      obtain ⟨d, hd, hds⟩ := hts a c.val ha
      refine ⟨p.pair a (numeral p (Nat.find c.property)), ?_, a, rfl, ha⟩
      rw [app_firstHitCode hd hds c.property]
      simp⟩

omit [Nontrivial A] in
theorem firstHitMap_proj (θ : C ⟶ streams.{u, v} p) (t ht hts) :
    firstHitMap θ t ht hts ≫ hitProj θ = Assembly.inclusion C (fun c => c ∈ Hit θ) :=
  Assembly.Hom.ext fun _ => rfl

/-- A hit names an element of the hit support. -/
def hitToSupport (θ : C ⟶ streams.{u, v} p) :
    hitAssembly θ ⟶ Assembly.restrict C (fun c => c ∈ Hit θ) where
  toFun h := ⟨h.val.1, h.val.2.down, h.property⟩
  tracked := ⟨p.first, RelativePCA.first_mem, by
    rintro _ h ⟨a, rfl, ha⟩
    exact ⟨a, by simp, ha⟩⟩

omit [Nontrivial A] in
theorem hitToSupport_inclusion (θ : C ⟶ streams.{u, v} p) :
    hitToSupport θ ≫ Assembly.inclusion C (fun c => c ∈ Hit θ) = hitProj θ :=
  Assembly.Hom.ext fun _ => rfl

omit [Nontrivial A] in
/-- The hit support of a stream, as an assembly, presents its classifier. -/
theorem imageSubobject_hitSupport (θ : C ⟶ streams.{u, v} p) :
    imageSubobject (Assembly.quotientMap (Assembly.inclusion C (fun c => c ∈ Hit θ))) =
      streamClassifier θ := by
  obtain ⟨t, ht, hts⟩ := stream_family_name θ
  rw [← hitProj_image]
  apply le_antisymm
  · rw [← firstHitMap_proj θ t ht hts, quotientMap_comp]
    exact imageSubobject_comp_le _ _
  · rw [← hitToSupport_inclusion θ, quotientMap_comp]
    exact imageSubobject_comp_le _ _

omit [Nontrivial A] in
/-- **§27.1**, one direction of the comparison of two presentations with equal supports, without
external choice. A hit of `R` goes to the first hit of `R'` over the same parameter
(`firstHitMap`), so no lift through the hit cover of `R'` is selected. The statement of
`Relative.PartialPresentation.test_transfer`. -/
theorem PartialPresentation.test_transfer {τ : PER A} {P : Assembly.{u, max u v} p}
    (L : PartialMapClassifier truthRepresentation (sigmaTruth.{u, v} p)
      (Assembly.quotientObject (perAssembly.{u, v} (p := p) τ)))
    [Assembly.IsPartitioned P] (R R' : Relative.PartialPresentation τ P)
    (hHit : Hit R.stream = Hit R'.stream)
    (hval : ∀ (h : hitAssembly R.stream) (h' : hitAssembly R'.stream), h.val.1 = h'.val.1 →
      τ.rel (R.value h).down.val (R'.value h').down.val)
    {T : RealizabilityObject p} (x : T ⟶ Assembly.quotientObject P)
    (y : T ⟶ Assembly.quotientObject (perAssembly τ)) :
    x ≫ R.toPartial L = y ≫ L.defined → x ≫ R'.toPartial L = y ≫ L.defined := by
  have hle : streamClassifier R.stream ≤ streamClassifier R'.stream :=
    ((streamClassifier_eq_iff _ _).mpr hHit).le
  obtain ⟨t, ht, hts⟩ := stream_family_name R'.stream
  let m : Assembly.restrict P (fun c => c ∈ Hit R.stream) ⟶
      Assembly.restrict P (fun c => c ∈ Hit R'.stream) :=
    { toFun c := ⟨c.val, hHit ▸ c.property⟩
      tracked := ⟨p.identity, RelativePCA.identity_mem, fun a _ ha => ⟨a, by simp, ha⟩⟩ }
  let k' := hitToSupport R.stream ≫ m ≫ firstHitMap R'.stream t ht hts
  have hk' : k' ≫ hitProj R'.stream = hitProj R.stream := Assembly.Hom.ext fun _ => rfl
  have hk : Assembly.quotientMap k' ≫ R'.domCover = R.domCover ≫ Subobject.ofLE _ _ hle := by
    apply (cancel_mono (streamClassifier R'.stream).arrow).mp
    rw [Category.assoc, Relative.PartialPresentation.domCover_arrow, ← quotientMap_comp, hk',
      Category.assoc, Subobject.ofLE_arrow, Relative.PartialPresentation.domCover_arrow]
  have hdv : Subobject.ofLE _ _ hle ≫ R'.domValue = R.domValue := by
    apply (cancel_epi R.domCover).mp
    rw [← Category.assoc, ← hk, Category.assoc, Relative.PartialPresentation.domCover_domValue,
      Relative.PartialPresentation.domCover_domValue, Relative.PartialPresentation.hitValue,
      Relative.PartialPresentation.hitValue]
    change Assembly.quotientMap _ ≫ _ = _
    rw [← quotientMap_comp]
    congr 1
    exact Assembly.Hom.ext fun h => (perQuotient_eq_iff τ _ _).mpr
      (τ.symm (hval h (k' h) (congrArg (fun m => Assembly.Hom.toFun m h) hk').symm))
  rw [Relative.PartialPresentation.toPartial_test, Relative.PartialPresentation.toPartial_test]
  rintro ⟨w, hw₁, hw₂⟩
  exact ⟨w ≫ Subobject.ofLE _ _ hle, by rw [Category.assoc, Subobject.ofLE_arrow, hw₁],
    by rw [Category.assoc, hdv, hw₂]⟩

variable [Assembly.IsPartitioned C] {D : Assembly.{u, max u v} p} [D.IsModest]
  {Y : RealizabilityObject.{u, max u v} p} (r : Assembly.quotientObject D ⟶ Y) [IsRegularEpi r]

/-- **Proposition 27.2 (i)–(ii)** (Exact implementation with modest target names). On partitioned
names `C`, let `S` be semidecidable and `v : S → Y`. A stream `θ` classifies exactly `S`. The map
`w` on its hit support is tracked by `firstHitCode t s`: search the stream for its first hit and
run the tracker `s` of the lifted value `H_θ → D` on that hit name. After `r` it interprets `v`. -/
theorem exists_exactImplementation (S : Subobject (Assembly.quotientObject C))
    (hS : Semidecidable p S) (v : (S : RealizabilityObject.{u, max u v} p) ⟶ Y) :
    ∃ θ : C ⟶ streams.{u, v} p, streamClassifier θ = S ∧
      ∃ t s : A, t ∈ p.permitted ∧ s ∈ p.permitted ∧
        ∃ w : Assembly.restrict C (fun c => c ∈ Hit θ) ⟶ D,
          (∀ a (c : Assembly.restrict C (fun c => c ∈ Hit θ)), C.realizes a c.val →
            ∃ b ∈ p.app (firstHitCode p t s) a, D.realizes b (w c)) ∧
          ∀ j : Assembly.quotientObject (Assembly.restrict C (fun c => c ∈ Hit θ)) ⟶
              (S : RealizabilityObject.{u, max u v} p),
            j ≫ S.arrow = Assembly.quotientMap (Assembly.inclusion C (fun c => c ∈ Hit θ)) →
              Assembly.quotientMap w ≫ r = j ≫ v := by
  obtain ⟨θ, hθ⟩ := exists_stream_of_semidecidable S hS
  obtain ⟨t, ht, hts⟩ := stream_family_name θ
  have hfac : S.Factors (Assembly.quotientMap (hitProj θ)) := by
    rw [← hθ, ← hitProj_image]
    exact (Subobject.factors_iff _ _).mpr ⟨_, imageSubobject_arrow_comp _⟩
  let e := S.factorThru _ hfac
  have he : e ≫ S.arrow = Assembly.quotientMap (hitProj θ) := Subobject.factorThru_arrow _ _ _
  obtain ⟨g, hg⟩ := exists_modest_lift r (e ≫ v)
  obtain ⟨s, hs, hsv⟩ := g.tracked
  refine ⟨θ, hθ, t, s, ht, hs, firstHitMap θ t ht hts ≫ g, ?_, ?_⟩
  · intro a c ha
    obtain ⟨d, hd, hds⟩ := hts a c.val ha
    obtain ⟨b, hb, hbv⟩ := hsv (p.pair a (numeral p (Nat.find c.property)))
      (firstHitMap θ t ht hts c) ⟨a, rfl, ha⟩
    exact ⟨b, by rw [app_firstHitCode hd hds c.property]; exact hb, hbv⟩
  · intro j hj
    have hje : j = Assembly.quotientMap (firstHitMap θ t ht hts) ≫ e := by
      apply (cancel_mono S.arrow).mp
      rw [hj, Category.assoc, he, ← quotientMap_comp, firstHitMap_proj]
    rw [hje, quotientMap_comp, Category.assoc, hg, Category.assoc]

/-- **Proposition 27.2**, the lift on a domain: a map from a semidecidable subobject of
partitioned names lifts through a modest cover, by first-hit search. -/
theorem exists_domainLift (S : Subobject (Assembly.quotientObject C)) (hS : Semidecidable p S)
    (v : (S : RealizabilityObject.{u, max u v} p) ⟶ Y) :
    ∃ d : (S : RealizabilityObject.{u, max u v} p) ⟶ Assembly.quotientObject D, d ≫ r = v := by
  obtain ⟨θ, hθ, t, s, -, -, w, -, hw⟩ := exists_exactImplementation r S hS v
  have : Mono (Assembly.quotientMap (Assembly.inclusion C (fun c => c ∈ Hit θ))) :=
    Assembly.embedding.map_mono _
  have hSm : S = Subobject.mk
      (Assembly.quotientMap (Assembly.inclusion C (fun c => c ∈ Hit θ))) := by
    rw [← imageSubobject_mono, imageSubobject_hitSupport, hθ]
  let J := Subobject.isoOfEq _ _ hSm ≪≫ Subobject.underlyingIso
    (Assembly.quotientMap (Assembly.inclusion C (fun c => c ∈ Hit θ)))
  have hJ : J.inv ≫ S.arrow =
      Assembly.quotientMap (Assembly.inclusion C (fun c => c ∈ Hit θ)) := by
    simp [J, Subobject.isoOfEq]
  refine ⟨J.hom ≫ Assembly.quotientMap w, ?_⟩
  rw [Category.assoc, hw J.inv hJ, Iso.hom_inv_id_assoc]

omit [Nontrivial A] in
/-- **Proposition 27.2** for total maps, and **Theorem 39.1(4)**: a map out of partitioned names
lifts through a modest target cover, by Lemma 4.6. -/
theorem exists_total_implementation {X : RealizabilityObject.{u, max u v} p}
    (q : Assembly.quotientObject C ⟶ X) (f : X ⟶ Y) :
    ∃ u : C ⟶ D, Assembly.quotientMap u ≫ r = q ≫ f :=
  exists_modest_lift r (q ≫ f)

variable (L : ∀ Y : RealizabilityObject.{u, max u v} p,
  PartialMapClassifier truthRepresentation (sigmaTruth.{u, v} p) Y)

/-- **Proposition 27.2** and **Theorem 39.1(2), (4)**. Let `q : C ↠ X` have partitioned names and
let `r : D ↠ Y` be a modest assembly cover. Every `Σ`-partial map `U : X ⇀ Y` has a partial
implementation on `C` with domain exactly `q⁻¹(dom U)` and output in `D`, without external
choice. -/
theorem exists_adequate {X : RealizabilityObject.{u, max u v} p}
    (q : Assembly.quotientObject C ⟶ X) (U : X ⟶ (L Y).obj) :
    ∃ u : Assembly.quotientObject C ⟶ (L (Assembly.quotientObject D)).obj,
      Adequate rosoliniDominance L q r U u := by
  let S := domainOf L (q ≫ U)
  have hS : Admissible truthRepresentation (sigmaTruth.{u, v} p) S := domainOf_admissible L _
  let v : (S : RealizabilityObject p) ⟶ Y :=
    Subobject.pullbackπ (q ≫ U) (Subobject.mk (L Y).defined) ≫
      (Subobject.underlyingIso (L Y).defined).hom
  have hv : IsPullback v S.arrow (L Y).defined (q ≫ U) :=
    (Subobject.isPullback (q ≫ U) (Subobject.mk (L Y).defined)).of_iso (Iso.refl _)
      (Subobject.underlyingIso (L Y).defined) (Iso.refl _) (Iso.refl _) (by simp [v])
      (by simp [S, domainOf]) (by simp) (by simp)
  obtain ⟨d, hd⟩ := exists_domainLift r S hS v
  have hS' : Admissible truthRepresentation (sigmaTruth.{u, v} p) (Subobject.mk S.arrow) := by
    rwa [Subobject.mk_arrow]
  refine ⟨(L _).name S.arrow d hS', (L Y).hom_ext fun {T} n y => ?_⟩
  rw [← Category.assoc, lifting_map_value, (L Y).value_iff hv]
  constructor
  · rintro ⟨e, he, rfl⟩
    obtain ⟨w, hw, rfl⟩ := ((L _).value_iff ((L _).name_pullback S.arrow d hS') n e).mp he
    exact ⟨w, hw, by rw [← hd, Category.assoc]⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨w ≫ d, ((L _).value_iff ((L _).name_pullback S.arrow d hS') _ _).mpr ⟨w, hw, rfl⟩,
      by rw [Category.assoc, hd]⟩

end Exact

/-- **Proposition 27.2 (iii)**, parameters. An implementation pulls back along a tracked change of
parameter names over a change of parameter. -/
theorem Adequate.reindex
    (L : ∀ Y : RealizabilityObject.{u, max u v} p,
      PartialMapClassifier truthRepresentation (sigmaTruth.{u, v} p) Y)
    {N N' X X' D Y : RealizabilityObject.{u, max u v} p} {q : N ⟶ X} {r : D ⟶ Y}
    {U : X ⟶ (L Y).obj} {u : N ⟶ (L D).obj} (h : Adequate rosoliniDominance L q r U u)
    {q' : N' ⟶ X'} (c : N' ⟶ N) (x : X' ⟶ X) (hc : c ≫ q = q' ≫ x) :
    Adequate rosoliniDominance L q' r (x ≫ U) (c ≫ u) := by
  unfold Adequate at h ⊢
  rw [Category.assoc, h, reassoc_of% hc]

/-- **Proposition 27.2 (iii)**, parameters. Substitution pulls back the domain mono of an
implementation. Two implementations of one operation, for instance obtained by repeating the
construction with other stream or value representatives, have the same interpreted span, before
and after substitution. Iterated substitutions agree since `c' ≫ c ≫ u = (c' ≫ c) ≫ u`. -/
theorem Adequate.reindex_spans
    (L : ∀ Y : RealizabilityObject.{u, max u v} p,
      PartialMapClassifier truthRepresentation (sigmaTruth.{u, v} p) Y)
    {N N' X D Y : RealizabilityObject.{u, max u v} p} {q : N ⟶ X} {r : D ⟶ Y}
    {U : X ⟶ (L Y).obj} {u u' : N ⟶ (L D).obj} (h : Adequate rosoliniDominance L q r U u)
    (h' : Adequate rosoliniDominance L q r U u') (c : N' ⟶ N) :
    domainOf L (c ≫ u) = (Subobject.pullback c).obj (domainOf L u) ∧
      (c ≫ u) ≫ (PartialMapClassifier.liftingFunctor rosoliniDominance L).map r =
        (c ≫ u') ≫ (PartialMapClassifier.liftingFunctor rosoliniDominance L).map r :=
  ⟨Subobject.pullback_comp c u _, by rw [Category.assoc, Category.assoc, h.same_denotation h']⟩

/-! ## Corollary 27.3: finite-hit witnesses with modest target names -/

section Witness

variable {C D : Assembly.{u, max u v} p} [Assembly.IsPartitioned C] [D.IsModest]
  {X Y : RealizabilityObject.{u, max u v} p} (q : Assembly.quotientObject C ⟶ X)
  (r : Assembly.quotientObject D ⟶ Y) [IsRegularEpi r]
  (L : ∀ Y : RealizabilityObject.{u, max u v} p,
    PartialMapClassifier truthRepresentation (sigmaTruth.{u, v} p) Y)

/-- **Corollary 27.3**, modest target names. The pulled-back domain of an implemented partial
operation is classified by a stream on the partitioned input names, lifted through the modest
stream object, and the value lifts to the modest output names on the hit assembly, both by
Lemma 4.6. -/
theorem exists_hitWitness (F : X ⟶ (L Y).obj) :
    ∃ (θ : C ⟶ streams.{u, v} p) (w : hitAssembly θ ⟶ D),
      streamClassifier θ = pull q (domainOf L F) ∧
        Assembly.quotientMap (hitProj θ) ≫ q ≫ F =
          Assembly.quotientMap w ≫ r ≫ (L Y).defined := by
  have hS : Semidecidable p (pull q (domainOf L F)) :=
    semidecidable_pullback q (domainOf_admissible L F)
  obtain ⟨θ, hθ⟩ := exists_stream_of_semidecidable _ hS
  have hdom : pull q (domainOf L F) = domainOf L (q ≫ F) := by
    simp only [pull, domainOf, Subobject.pullback_comp]
  have hfac : (domainOf L (q ≫ F)).Factors (Assembly.quotientMap (hitProj θ)) := by
    rw [← hdom, ← hθ, ← hitProj_image]
    exact (Subobject.factors_iff _ _).mpr ⟨_, imageSubobject_arrow_comp _⟩
  obtain ⟨y, hy⟩ := (factors_domainOf L (q ≫ F) _).mp hfac
  obtain ⟨w, hw⟩ := exists_modest_lift r y
  exact ⟨θ, w, hθ, by rw [hy, ← hw, Category.assoc]⟩

/-- **Corollary 27.3**, modest target names: the finite-hit witness span `C ← H_θ → D`, with its
stream and value constructed by Lemma 4.6, represents the operation with exactly its
pulled-back domain. -/
theorem exists_represents_hits [IsRegularEpi q] (F : X ⟶ (L Y).obj) :
    ∃ (θ : C ⟶ streams.{u, v} p) (w : hitAssembly θ ⟶ D),
      PartialSpan.Represents (L := L) (P := CovPres.assemblyPres C q)
        (Q := CovPres.assemblyPres D r) (Assembly.quotientMap (hitProj θ))
        (Assembly.quotientMap w) F := by
  obtain ⟨θ, w, hθ, hw⟩ := exists_hitWitness q r L F
  exact ⟨θ, w, CovPres.represents_hits hθ hw⟩

omit [Nontrivial A] [Assembly.IsPartitioned C] [D.IsModest] [IsRegularEpi r] in
/-- **Corollary 27.3**, change of representatives. If two streams classify the same pulled-back
domain, first-hit search transports the hits of one to the other over `C`, and the two lifted
output values on a hit name are related by a witness in the kernel pair of the output cover. -/
theorem hitWitness_change {θ θ' : C ⟶ streams.{u, v} p}
    (h : streamClassifier θ = streamClassifier θ')
    {w : hitAssembly θ ⟶ D} {w' : hitAssembly θ' ⟶ D} (F : X ⟶ (L Y).obj)
    (hw : Assembly.quotientMap (hitProj θ) ≫ q ≫ F =
      Assembly.quotientMap w ≫ r ≫ (L Y).defined)
    (hw' : Assembly.quotientMap (hitProj θ') ≫ q ≫ F =
      Assembly.quotientMap w' ≫ r ≫ (L Y).defined) :
    ∃ (s : hitAssembly θ ⟶ hitAssembly θ')
      (k : Assembly.quotientObject (hitAssembly θ) ⟶ pullback r r),
      s ≫ hitProj θ' = hitProj θ ∧ k ≫ pullback.fst r r = Assembly.quotientMap w ∧
        k ≫ pullback.snd r r = Assembly.quotientMap (s ≫ w') := by
  have e := (streamClassifier_eq_iff θ θ').mp h
  have hs := hitSearch_proj θ θ' e.subset
  refine ⟨hitSearch θ θ' e.subset, pullback.lift (Assembly.quotientMap w)
    (Assembly.quotientMap (hitSearch θ θ' e.subset ≫ w')) ?_, hs, pullback.lift_fst _ _ _,
    pullback.lift_snd _ _ _⟩
  rw [← cancel_mono (L Y).defined, Category.assoc, Category.assoc, ← hw, quotientMap_comp,
    Category.assoc, ← hw', ← reassoc_of% (quotientMap_comp (hitSearch θ θ' e.subset) (hitProj θ')),
    hs]

end Witness

/-! ## Theorem 39.2: the codes of iteration and feedback with modest `C_P` -/

section Codes

variable (L : ∀ Y : RealizabilityObject.{u, max u v} p,
  PartialMapClassifier truthRepresentation (sigmaTruth.{u, v} p) Y)
variable (X Y U : (submonad (truthRepresentation.{u, v} (p := p)) (sigmaTruth.{u, v} p)).Algebra)
variable {N D : Assembly.{u, max u v} p} [Assembly.IsPartitioned N] [D.IsModest]

/-- The numeral object of the model is overt, by the choice-free Theorem 4.15. -/
theorem modelNumerals_overt :
    Overt truthRepresentation (sigmaTruth.{u, v} p) (modelNumerals.{u, v} p).N :=
  numerals_overt

/-- **Theorem 39.2**, the code of iteration, when `C_P` is modest: Lemma 4.6 constructs the upper
arrow of the iteration square. -/
theorem exists_iterCode
    (q : Assembly.quotientObject N ⟶
      (AlgebraIteration.equations L rosoliniDominance.{u, v} X Y).A.carrier)
    (r : Assembly.quotientObject D ⟶
      (AlgebraIteration.solutions L rosoliniDominance.{u, v} X Y).A.carrier)
    [IsRegularEpi r] : ∃ c : N ⟶ D, Denotes q r (Assembly.quotientMap c)
      (AlgebraIteration.iterationMap L rosoliniDominance.{u, v} X Y bot_mem_sigma
        modelNumerals_overt.{u, v}).f.arrow :=
  exists_modest_lift r _

/-- **Theorem 39.2**, the code of feedback, when `C_P` is modest. -/
theorem exists_feedbackCode
    (q : Assembly.quotientObject N ⟶
      (AlgebraTrace.entries L rosoliniDominance.{u, v} (X ⨿ U) Y U).A.carrier)
    (r : Assembly.quotientObject D ⟶
      (AlgebraIteration.solutions L rosoliniDominance.{u, v} X Y).A.carrier)
    [IsRegularEpi r] : ∃ c : N ⟶ D, Denotes q r (Assembly.quotientMap c)
      (AlgebraTrace.traceMorphism L rosoliniDominance.{u, v} bot_mem_sigma
        modelNumerals_overt.{u, v} X Y U).f.arrow :=
  exists_modest_lift r _

end Codes

end ChoiceFree

end EffectiveDomainTheory.Relative
