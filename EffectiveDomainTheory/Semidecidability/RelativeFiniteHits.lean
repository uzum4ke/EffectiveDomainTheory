import EffectiveDomainTheory.Semidecidability.RelativeStreams
import EffectiveDomainTheory.Semidecidability.Overtness
import EffectiveTopos.Topos.AssemblyClassifier
import EffectiveTopos.Topos.LogicAgreement
import EffectiveTopos.Topos.Partiality.Domains

/-!
# Finite-hit predicates and their witnesses (§4, Lemma 4.12, §4.1)

A morphism `θ : P → 2ᴺ` is a family of total binary streams. Evaluation on a name of `p` is
uniformly tracked in `B`. This file covers the following.

* `streamObservation`: the observation `α ↦ ∃ n, α(n) = 1`. Its truth realizers are the
  numerals of the hit stages. `sigmaTruth` is its image, the canonical Rosolini object `Σ`.
* `hitAssembly θ`: the hit assembly `H_θ = {(p, n) | θ_p(n) = 1}`, which is partitioned when
  `P` is. `hitProj_image` shows that its projection to `P` has regular image classified by
  `e θ`.
* `support_order`: Lemma 4.12, `e θ ≤ e η ↔ Hit θ ⊆ Hit η`.
* `hitSearch`: first-hit search, a tracked map `H_θ → H_η` over `P`. Equal supports give maps
  both ways and therefore the same classifier (`streamClassifier_eq_iff`).
* `Presents θ Q`: the stream presentation, on the canonical partitioned cover, of a
  realizability predicate `Q` on an assembly. Its two clauses are a uniform witness extraction
  and a support condition. `semidecidable_denoteRaw_iff` shows that such presentations are
  exactly the semidecidable subobjects of an assembly.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v

namespace EffectiveDomainTheory.Relative

open EffectiveTopos EffectiveTopos.Computability EffectiveTopos.Realizability
open EffectiveTopos.RealizabilityObject EffectiveTopos.Partiality
open CategoryTheory CategoryTheory.Limits
open Programs
open PartialCombinatoryAlgebra (Term)

/-- In a category with images, a strong epi followed by a mono has image the mono. -/
theorem imageSubobject_strongEpi_comp {C : Type*} [Category C] {X Y Z : C} (e : X ⟶ Z)
    [StrongEpi e] (m : Z ⟶ Y) [Mono m] [HasImage (e ≫ m)] :
    imageSubobject (e ≫ m) = Subobject.mk m := by
  apply le_antisymm (imageSubobject_le_mk m (e ≫ m) e rfl)
  have sq : CommSq (factorThruImageSubobject (e ≫ m)) e (imageSubobject (e ≫ m)).arrow m :=
    ⟨imageSubobject_arrow_comp _⟩
  exact Subobject.mk_le_of_comm sq.lift sq.fac_right

variable {A : Type u} (p : RelativePCA A)

/-! ## Observation and `Σ` -/

/-- The hit realizers of a stream: numerals of its hit stages. -/
def hitTruth (s : streams.{u, v} p) : ULift.{v} (Set A) :=
  ULift.up {a | ∃ n, a = numeral p n ∧ streamBits p s n = true}

/-- The finite-hit observation `2ᴺ → Ω`, `α ↦ ∃ n, α(n) = 1`. -/
def streamObservation : streamObject.{u, v} p ⟶ truthValues.{u, v} p :=
  truthFunction (hitTruth p)

/-- The canonical Rosolini object of `RT(B, A)`: the image of observation. -/
def sigmaTruth : Subobject (truthValues.{u, v} p) := imageSubobject (streamObservation p)

abbrev sigmaObject : RealizabilityObject.{u, max u v} p := (sigmaTruth.{u, v} p : _)

/-- The classifier `e : 2ᴺ ↠ Σ`. -/
def presentStream : streamObject.{u, v} p ⟶ sigmaObject.{u, v} p :=
  factorThruImageSubobject (streamObservation p)

instance : IsRegularEpi (presentStream.{u, v} p) := by
  unfold presentStream factorThruImageSubobject
  infer_instance

@[reassoc (attr := simp)]
theorem presentStream_arrow :
    presentStream.{u, v} p ≫ (sigmaTruth p).arrow = streamObservation p :=
  imageSubobject_arrow_comp _

/-- A subobject is semidecidable when its classifier factors through `Σ`. -/
abbrev Semidecidable {X : RealizabilityObject.{u, max u v} p} (P : Subobject X) : Prop :=
  Admissible truthRepresentation (sigmaTruth.{u, v} p) P

variable {p}

/-- Semidecidability is witnessed by a stream on a regular cover: no global choice of a
representative is made. -/
theorem semidecidable_iff_locally_stream {X : RealizabilityObject.{u, max u v} p}
    (P : Subobject X) :
    Semidecidable p P ↔ ∃ (T : RealizabilityObject.{u, max u v} p) (q : T ⟶ X),
      IsRegularEpi q ∧ ∃ s : T ⟶ streamObject.{u, v} p,
        classifiedSubobject (s ≫ streamObservation p) = (Subobject.pullback q).obj P :=
  admissible_iff_local_hit (ρ := truthRepresentation) (streamObservation p) P

theorem semidecidable_of_cover {X Y : RealizabilityObject.{u, max u v} p} (q : X ⟶ Y)
    [IsRegularEpi q] (P : Subobject Y)
    (h : Semidecidable p ((Subobject.pullback q).obj P)) : Semidecidable p P :=
  admissible_of_cover (ρ := truthRepresentation) q P h

theorem semidecidable_pullback {X Y : RealizabilityObject.{u, max u v} p} (f : X ⟶ Y)
    {P : Subobject Y} (h : Semidecidable p P) :
    Semidecidable p ((Subobject.pullback f).obj P) :=
  admissible_pullback _ _ f h

/-! ## Hit predicates and hit assemblies -/

variable {X : Assembly.{u, max u v} p}

/-- The realizability predicate of a family of streams: realized by numerals of hit stages. -/
def hitPred (θ : X ⟶ streams.{u, v} p) : Predicate (A := A) X :=
  fun a x => ∃ n, a = numeral p n ∧ streamBits p (θ x) n = true

/-- The hit support `Hit(θ) = {x | ∃ n, θₓ(n) = 1}`. -/
def Hit (θ : X ⟶ streams.{u, v} p) : Set X := {x | ∃ n, streamBits p (θ x) n = true}

/-- The classifier `i e θ` of a family of streams. -/
abbrev streamClassifier (θ : X ⟶ streams.{u, v} p) : Subobject (Assembly.quotientObject X) :=
  classifiedSubobject (Assembly.quotientMap θ ≫ streamObservation p)

theorem streamClassifier_eq (θ : X ⟶ streams.{u, v} p) :
    streamClassifier θ = denoteRaw (hitPred θ) := by
  change classifiedSubobject (Assembly.quotientMap θ ≫ truthFunction (hitTruth p)) = _
  rw [truthFunction_precomp]
  rfl

/-- `e θ = presentStream ∘ θ` classifies the same subobject. -/
theorem streamClassifier_presented (θ : X ⟶ streams.{u, v} p) :
    classifiedSubobject ((Assembly.quotientMap θ ≫ presentStream p) ≫ (sigmaTruth p).arrow) =
      streamClassifier θ := by
  rw [Category.assoc, presentStream_arrow]

theorem streamClassifier_semidecidable (θ : X ⟶ streams.{u, v} p) :
    Semidecidable p (streamClassifier θ) :=
  ⟨Assembly.quotientMap θ ≫ presentStream p, streamClassifier_presented θ⟩

/-- The hit assembly `H_θ`. A pair `(x, n)` is named by a name of `x` paired with `n`. -/
abbrev hitAssembly (θ : X ⟶ streams.{u, v} p) : Assembly.{u, max u v} p where
  Carrier := {xn : X × ULift.{max u v} ℕ // streamBits p (θ xn.1) xn.2.down = true}
  realizes r xn := ∃ a, r = p.pair a (numeral p xn.val.2.down) ∧ X.realizes a xn.val.1
  inhabited xn := by
    obtain ⟨a, ha⟩ := X.inhabited xn.val.1
    exact ⟨_, a, rfl, ha⟩

instance [Assembly.IsPartitioned X] (θ : X ⟶ streams.{u, v} p) :
    Assembly.IsPartitioned (hitAssembly θ) where
  unique_realizer := by
    rintro xn _ _ ⟨a, rfl, ha⟩ ⟨b, rfl, hb⟩
    rw [Assembly.IsPartitioned.unique_realizer _ _ _ ha hb]

/-- The projection `H_θ → P`. -/
def hitProj (θ : X ⟶ streams.{u, v} p) : hitAssembly θ ⟶ X where
  toFun xn := xn.val.1
  tracked := ⟨p.first, RelativePCA.first_mem, by
    rintro _ xn ⟨a, rfl, ha⟩
    exact ⟨a, by simp, ha⟩⟩

/-- The hit assembly covers the membership assembly of the hit predicate. -/
def hitToMembership (θ : X ⟶ streams.{u, v} p) :
    hitAssembly θ ⟶ membershipAssembly (predicateTruth (hitPred θ)) where
  toFun xn := ⟨xn.val.1, numeral p xn.val.2.down, xn.val.2.down, rfl, xn.property⟩
  tracked := ⟨p.identity, RelativePCA.identity_mem, by
    rintro _ xn ⟨a, rfl, ha⟩
    exact ⟨_, by simp, a, _, rfl, ha, _, rfl, xn.property⟩⟩

theorem hitToMembership_cover (θ : X ⟶ streams.{u, v} p) :
    Assembly.Cover (hitToMembership θ) := by
  refine ⟨p.identity, RelativePCA.identity_mem, ?_⟩
  rintro _ x ⟨a, _, rfl, ha, n, rfl, hn⟩
  exact ⟨⟨(x.val, ULift.up n), hn⟩, _, rfl, by simp, a, rfl, ha⟩

theorem hitToMembership_fac (θ : X ⟶ streams.{u, v} p) :
    hitToMembership θ ≫ membershipInclusion (predicateTruth (hitPred θ)) = hitProj θ :=
  Assembly.Hom.ext fun _ => rfl

/-- The projection of the hit assembly has regular image classified by `i e θ`. -/
theorem hitProj_image (θ : X ⟶ streams.{u, v} p) :
    imageSubobject (Assembly.quotientMap (hitProj θ)) = streamClassifier θ := by
  have : IsRegularEpi (hitToMembership θ) :=
    Assembly.isRegularEpi_of_cover _ (hitToMembership_cover θ)
  have : IsRegularEpi (Assembly.quotientMap (hitToMembership θ)) := by
    change IsRegularEpi (Assembly.embedding.map (hitToMembership θ))
    infer_instance
  rw [streamClassifier_eq, denoteRaw, classifiedSubobject_truthFunction,
    ← hitToMembership_fac, show Assembly.quotientMap (hitToMembership θ ≫
      membershipInclusion (predicateTruth (hitPred θ))) =
        Assembly.quotientMap (hitToMembership θ) ≫
          Assembly.quotientMap (membershipInclusion (predicateTruth (hitPred θ))) from
      Assembly.embedding.map_comp _ _]
  exact imageSubobject_strongEpi_comp _ _

/-! ## First-hit search between hit assemblies -/

variable (p) in
/-- The first-hit search program on a name pair `⟨a, n⟩`: it returns `⟨a, m⟩`, where `m` is
the first hit of the stream named by `t a`. -/
def hitSearchCode (t : A) : A :=
  p.abstract (0 : Fin 1) (fun _ => p.k)
    (Term.pair p.toPartialCombinatoryAlgebra (.app (.atom p.first) (.var 0))
      (.app (.atom (searchCode p)) (.app (.atom t) (.app (.atom p.first) (.var 0)))))

theorem hitSearchCode_mem {t : A} (ht : t ∈ p.permitted) : hitSearchCode p t ∈ p.permitted :=
  RelativePCA.abstract_mem _ (fun _ => p.k_mem)
    (RelativePCA.AtomsIn.pair ⟨RelativePCA.first_mem, trivial⟩
      ⟨searchCode_mem p, ht, RelativePCA.first_mem, trivial⟩)

theorem app_hitSearchCode {t a b c : A} {s : ℕ → Bool} (hc : c ∈ p.app t a)
    (hs : StreamName p c s) (h : ∃ n, s n = true) :
    p.pair a (numeral p (Nat.find h)) ∈ p.app (hitSearchCode p t) (p.pair a b) := by
  simp [hitSearchCode, p.app_abstract, PartialCombinatoryAlgebra.evaluate,
    Part.eq_some_iff.mpr hc, search_spec p hs h]

/-- Lemma 4.12, reverse direction, at the witness level: first-hit search is a tracked map of hit
assemblies over the parameter. Support inclusion guarantees termination. -/
def hitSearch (θ η : X ⟶ streams.{u, v} p) (h : Hit θ ⊆ Hit η) : hitAssembly θ ⟶ hitAssembly η where
  toFun xn := ⟨(xn.val.1, ULift.up (Nat.find (h ⟨xn.val.2.down, xn.property⟩))),
    Nat.find_spec (p := fun n => streamBits p (η xn.val.1) n = true)
      (h ⟨xn.val.2.down, xn.property⟩)⟩
  tracked := by
    obtain ⟨t, htB, ht⟩ := stream_family_name η
    refine ⟨hitSearchCode p t, hitSearchCode_mem htB, ?_⟩
    rintro _ xn ⟨a, rfl, ha⟩
    obtain ⟨c, hc, hcs⟩ := ht a xn.val.1 ha
    exact ⟨_, app_hitSearchCode hc hcs (h ⟨_, xn.property⟩), a, rfl, ha⟩

@[reassoc (attr := simp)]
theorem hitSearch_proj (θ η : X ⟶ streams.{u, v} p) (h : Hit θ ⊆ Hit η) :
    hitSearch θ η h ≫ hitProj η = hitProj θ := Assembly.Hom.ext fun _ => rfl

/-- **Lemma 4.12** (support order). The statement in the manuscript is for a partitioned
assembly. This proof works for any assembly. -/
theorem support_order (θ η : X ⟶ streams.{u, v} p) :
    streamClassifier θ ≤ streamClassifier η ↔ Hit θ ⊆ Hit η := by
  constructor
  · intro hle x ⟨n, hn⟩
    rw [streamClassifier_eq, streamClassifier_eq, denoteRaw_le_iff] at hle
    obtain ⟨r, -, hr⟩ := hle
    obtain ⟨a, ha⟩ := X.inhabited x
    obtain ⟨b, -, m, -, hm⟩ := hr _ x ⟨a, numeral p n, rfl, ha, n, rfl, hn⟩
    exact ⟨m, hm⟩
  · intro h
    rw [← hitProj_image, ← hitProj_image, ← hitSearch_proj θ η h,
      show Assembly.quotientMap (hitSearch θ η h ≫ hitProj η) =
        Assembly.quotientMap (hitSearch θ η h) ≫ Assembly.quotientMap (hitProj η) from
        Assembly.embedding.map_comp _ _]
    exact imageSubobject_comp_le _ _

/-- Equal supports give the same classifier, and conversely. -/
theorem streamClassifier_eq_iff (θ η : X ⟶ streams.{u, v} p) :
    streamClassifier θ = streamClassifier η ↔ Hit θ = Hit η := by
  constructor
  · intro h
    exact le_antisymm ((support_order θ η).mp h.le) ((support_order η θ).mp h.ge)
  · intro h
    exact le_antisymm ((support_order θ η).mpr h.le) ((support_order η θ).mpr h.ge)

/-! ## Stream presentations of predicates on an assembly -/

/-- Points of the canonical partitioned cover. -/
abbrev coverPoint (a : A) (x : X) (h : X.realizes a x) : Assembly.partitionedCover X :=
  ⟨(a, x), h⟩

/-- A stream family on the canonical partitioned cover presents the predicate `Q`. A hit at
`(a, x)` yields, uniformly, a `Q`-realizer for `x`. Conversely `x` has a hit at `(a, x)` as
soon as it has some `Q`-realizer. -/
structure Presents (θ : Assembly.partitionedCover X ⟶ streams.{u, v} p)
    (Q : Predicate (A := A) X) : Prop where
  witness : ∃ r ∈ p.permitted, ∀ a x (h : X.realizes a x) n,
    streamBits p (θ (coverPoint a x h)) n = true →
      ∃ c, c ∈ p.app r (p.pair a (numeral p n)) ∧ Q c x
  support : ∀ a x (h : X.realizes a x), (∃ c, Q c x) →
    ∃ n, streamBits p (θ (coverPoint a x h)) n = true

variable (p) in
/-- The search program on the canonical cover: on `⟨a, c⟩` search the stream named `t a`. -/
def coverSearchCode (t : A) : A :=
  p.abstract (0 : Fin 1) (fun _ => p.k)
    (.app (.atom (searchCode p)) (.app (.atom t) (.app (.atom p.first) (.var 0))))

theorem coverSearchCode_mem {t : A} (ht : t ∈ p.permitted) :
    coverSearchCode p t ∈ p.permitted :=
  RelativePCA.abstract_mem _ (fun _ => p.k_mem)
    ⟨searchCode_mem p, ht, RelativePCA.first_mem, trivial⟩

theorem app_coverSearchCode {t a b c : A} {s : ℕ → Bool} (hc : c ∈ p.app t a)
    (hs : StreamName p c s) (h : ∃ n, s n = true) :
    numeral p (Nat.find h) ∈ p.app (coverSearchCode p t) (p.pair a b) := by
  simp [coverSearchCode, p.app_abstract, PartialCombinatoryAlgebra.evaluate,
    Part.eq_some_iff.mpr hc, search_spec p hs h]

/-- The pullback of `denoteRaw Q` to the canonical partitioned cover. -/
theorem denoteRaw_cover (Q : Predicate (A := A) X) :
    (Subobject.pullback (Assembly.quotientMap (Assembly.partitionedπ X))).obj (denoteRaw Q) =
      denoteRaw (fun c (y : Assembly.partitionedCover X) => Q c y.val.2) := by
  rw [denoteRaw, ← classifiedSubobject_comp, truthFunction_precomp]
  rfl

/-- A presentation classifies the pullback of `Q` to the canonical cover. -/
theorem Presents.classifies {θ : Assembly.partitionedCover X ⟶ streams.{u, v} p}
    {Q : Predicate (A := A) X} (h : Presents θ Q) :
    streamClassifier θ =
      (Subobject.pullback (Assembly.quotientMap (Assembly.partitionedπ X))).obj (denoteRaw Q) := by
  rw [denoteRaw_cover, streamClassifier_eq]
  apply le_antisymm
  · obtain ⟨r, hrB, hr⟩ := h.witness
    apply (denoteRaw_le_iff _ _).mpr
    refine ⟨p.compose r p.identity, by permitted, ?_⟩
    rintro _ ⟨⟨a, x⟩, hx⟩ ⟨b, _, rfl, rfl, n, rfl, hn⟩
    obtain ⟨c, hc, hQ⟩ := hr _ x hx n hn
    exact ⟨c, by simpa [p.app_compose] using hc, hQ⟩
  · obtain ⟨t, htB, ht⟩ := stream_family_name θ
    apply (denoteRaw_le_iff _ _).mpr
    refine ⟨coverSearchCode p t, coverSearchCode_mem htB, ?_⟩
    rintro _ ⟨⟨a, x⟩, hx⟩ ⟨b, c, rfl, hb, hQ⟩
    subst hb
    obtain ⟨d, hd, hds⟩ := ht _ ⟨⟨b, x⟩, hx⟩ rfl
    have hit := h.support _ x hx ⟨c, hQ⟩
    exact ⟨_, app_coverSearchCode hd hds hit, _, rfl, Nat.find_spec hit⟩

/-- Conversely, a stream classifying the pullback of `Q` presents it. -/
theorem presents_of_classifies {θ : Assembly.partitionedCover X ⟶ streams.{u, v} p}
    {Q : Predicate (A := A) X}
    (h : streamClassifier θ =
      (Subobject.pullback (Assembly.quotientMap (Assembly.partitionedπ X))).obj (denoteRaw Q)) :
    Presents θ Q := by
  rw [denoteRaw_cover, streamClassifier_eq] at h
  obtain ⟨r, hrB, hr⟩ := (denoteRaw_le_iff _ _).mp h.le
  obtain ⟨s, -, hs⟩ := (denoteRaw_le_iff _ _).mp h.ge
  refine ⟨⟨r, hrB, fun a x hx n hn => ?_⟩, fun a x hx ⟨c, hc⟩ => ?_⟩
  · exact hr _ ⟨⟨a, x⟩, hx⟩ ⟨a, numeral p n, rfl, rfl, n, rfl, hn⟩
  · obtain ⟨b, -, n, -, hn⟩ := hs _ ⟨⟨a, x⟩, hx⟩ ⟨a, c, rfl, rfl, hc⟩
    exact ⟨n, hn⟩

/-- Semidecidable subobjects of an assembly are exactly those presented by streams on its
canonical partitioned cover. -/
theorem semidecidable_denoteRaw_iff (Q : Predicate (A := A) X) :
    Semidecidable p (denoteRaw Q) ↔
      ∃ θ : Assembly.partitionedCover X ⟶ streams.{u, v} p, Presents θ Q := by
  constructor
  · intro hQ
    obtain ⟨T, q, hq, s, hs⟩ := (semidecidable_iff_locally_stream _).mp hQ
    obtain ⟨l, hl⟩ := exists_lift_of_partitioned q
      (Assembly.quotientMap (Assembly.partitionedπ X))
    obtain ⟨θ, hθ⟩ := Assembly.embedding_full (l ≫ s)
    refine ⟨θ, presents_of_classifies ?_⟩
    change classifiedSubobject (Assembly.quotientMap θ ≫ streamObservation p) = _
    rw [hθ, Category.assoc, classifiedSubobject_comp, hs, ← Subobject.pullback_comp, hl]
  · rintro ⟨θ, hθ⟩
    have : IsRegularEpi (Assembly.quotientMap (Assembly.partitionedπ X)) := by
      change IsRegularEpi (Assembly.embedding.map (Assembly.partitionedπ X))
      infer_instance
    apply (semidecidable_iff_locally_stream _).mpr
    exact ⟨_, _, inferInstance, Assembly.quotientMap θ, hθ.classifies⟩

/-- Every subobject of an assembly is denoted by a predicate entailing realizability. -/
theorem rawPresentation (S : Subobject (Assembly.quotientObject X)) :
    ∃ (Q : Predicate (A := A) X) (h : Entails p Q X.realizes),
      contextDenote (⟨LogicalPredicates.mk Q, h⟩ : AssemblyPredicates X) = S := by
  obtain ⟨⟨Q, hQ⟩, rfl⟩ := contextDenote_surjective X S
  induction Q using Quotient.inductionOn with | _ Q => exact ⟨Q, hQ, rfl⟩

end EffectiveDomainTheory.Relative
