import EffectiveDomainTheory.Realizers.RelativeRoundedPoints
import EffectiveDomainTheory.Foundations.IndexedLogic

/-!
# Witness presentations of semidecidable relations (§25.2: Lemma 25.3, Corollary 25.4)

Fix a context: a partitioned assembly `P` of names, an object `X` and a regular epimorphism
`q : P ↠ X`. For a coherent formula `φ` put `Q_φ = P ×_X ⟦φ⟧`. We construct a
partitioned proof-name assembly `P_φ` over `P` by the clauses of §25.2:

* equality: the subset of `P` on which the two evaluated names agree (`ProofCover.equality`);
* an ordinary relation: the pullback of its proof-name endpoint along the term evaluators
  (`ProofCover.substitute`);
* a semidecidable relation: the hit assembly of the substituted stream (`ProofCover.ofStream`);
* truth: the context itself (`ProofCover.top`); falsity: the empty assembly (`ProofCover.bot`);
* `P_{φ∧ψ} = P_φ ×_P P_ψ` (`ProofCover.inf`), `P_{φ∨ψ} = P_φ + P_ψ` (`ProofCover.sup`);
* `P_{∃y φ} = P_φ` with the `y`-endpoint forgotten (`ProofCover.exists`). The proof name keeps
  the witness name.

A `ProofCover q R` is a partitioned assembly with an endpoint map whose regular image is
`q* R`. Equivalently (`ProofCover.toProofNames`), the canonical map `P_R → Q_R` is regular epic.

Contexts are `NameContext`s, extended by a presented sort with `NameContext.extend`. Formulas
(`Formula`) are built from these atoms and connectives, with `Formula.interp` the interpretation
and `Formula.proofCover` the clause-by-clause proof object.

* **Lemma 25.3**: every clause gives a `ProofCover`, so `P_φ → Q_φ` is regular epic for every
  formula (`Formula.cover_regularEpi`). For a context presented by an assembly cover, as with PER
  presentations of modest carriers, covers admit tracked equality transport
  (`ProofCover.transport`, through Proposition 25.1). Any two covers of the same relation are
  compared by maps over the names (`ProofCover.compare`). In particular the substituted cover is
  compared with any cover of the pulled-back relation (`Formula.substitute_compare`).
* **Corollary 25.4**: a sequent `φ ⊢ ψ` is valid iff there is a tracked map `P_φ → P_ψ` over
  `P` (`Formula.sequent_valid_iff`). Existence is independent of the selected covers.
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
open IndexedLogic InternalLogic

variable {A : Type u} {p : RelativePCA A}

theorem imageSubobject_eq_exists_top {C : Type*} [Category C] [HasImages C] [HasPullbacks C]
    {X Y : C} (f : X ⟶ Y) : imageSubobject f = (Subobject.«exists» f).obj ⊤ := by
  rw [Subobject.top_eq_id, Subobject.exists_mk_eq_imageSubobject, Category.id_comp]

theorem quotientMap_comp {X Y Z : Assembly.{u, max u v} p} (f : X ⟶ Y) (g : Y ⟶ Z) :
    Assembly.quotientMap (f ≫ g) = Assembly.quotientMap f ≫ Assembly.quotientMap g :=
  Assembly.embedding.map_comp f g

instance isRegularEpi_whiskerLeft {C : Type*} [Category C] [Regular C]
    [CartesianMonoidalCategory C] (X : C) {Y Z : C} (f : Y ⟶ Z) [IsRegularEpi f] :
    IsRegularEpi (X ◁ f) :=
  Regular.regularEpiIsStableUnderBaseChange.of_isPullback (projection_pullback X f).flip
    (show IsRegularEpi f from inferInstance)

/-- The first projection is the base change of `f` along `f ▷ X`. -/
theorem projection_pullback_fst {C : Type*} [Category C] [CartesianMonoidalCategory C]
    {T Y : C} (X : C) (f : T ⟶ Y) : IsPullback (f ▷ X) (fst T X) (fst Y X) f := by
  apply IsPullback.mk' (whiskerRight_fst _ _)
  · intro W a b h₁ h₂
    apply CartesianMonoidalCategory.hom_ext a b h₂
    simpa only [Category.assoc, whiskerRight_snd] using congrArg (· ≫ snd Y X) h₁
  · intro W a b h
    refine ⟨lift b (a ≫ snd Y X), ?_, lift_fst _ _⟩
    apply CartesianMonoidalCategory.hom_ext <;> simp [h]

theorem imageSubobject_le_iff_top_le {C : Type*} [Category C] [HasImages C] [HasPullbacks C]
    {X Y : C} (f : X ⟶ Y) (T : Subobject Y) :
    imageSubobject f ≤ T ↔ ⊤ ≤ (Subobject.pullback f).obj T := by
  rw [imageSubobject_eq_exists_top]
  exact (Subobject.existsPullbackAdj f).gc _ _

theorem top_le_pullback_imageSubobject {C : Type*} [Category C] [HasImages C] [HasPullbacks C]
    {X Y : C} (f : X ⟶ Y) : ⊤ ≤ (Subobject.pullback f).obj (imageSubobject f) :=
  (imageSubobject_le_iff_top_le f _).mp le_rfl

/-- If `e ≫ m` has image `m` for a mono `m`, then `e` is regular epic. -/
theorem isRegularEpi_of_imageSubobject_eq {C : Type*} [Category C] [Regular C] {X Y Z : C}
    (e : X ⟶ Y) (m : Y ⟶ Z) [Mono m] (h : imageSubobject (e ≫ m) = Subobject.mk m) :
    IsRegularEpi e := by
  have he : e = factorThruImageSubobject (e ≫ m) ≫ (Subobject.isoOfEq _ _ h).hom ≫
      (Subobject.underlyingIso m).hom := by
    rw [← cancel_mono m]
    simp [Subobject.isoOfEq]
  rw [he]
  have := isRegularEpi_comp (Subobject.isoOfEq _ _ h).hom (Subobject.underlyingIso m).hom
  exact isRegularEpi_comp _ _

/-! ### Tagged sums and empty assemblies -/

section Sums

variable (p) in
/-- Case distinction on a tagged name: `⟨b, x⟩ ↦ (if b then r else s) x`. -/
def caseCode (r s : A) : A := p.sApply (p.compose (p.pair r s) p.first) p.second

theorem app_caseCode (r s x : A) (t : Bool) :
    p.app (caseCode p r s) (p.pair (Programs.bit p t) x) = p.app (if t then r else s) x := by
  have h := Programs.app₂_bit p t r s
  simp only [Programs.app₂] at h
  simp [caseCode, p.app_sApply, p.app_compose, p.app_pair, h]

theorem caseCode_mem {r s : A} (hr : r ∈ p.permitted) (hs : s ∈ p.permitted) :
    caseCode p r s ∈ p.permitted := by
  unfold caseCode
  permitted

/-- The tagged sum of two assemblies: `inl x` is realized by `⟨true, a⟩` and `inr y` by
`⟨false, b⟩`, for realizers `a` of `x` and `b` of `y`. -/
def sumAssembly (X Y : Assembly.{u, v} p) : Assembly.{u, v} p where
  Carrier := X ⊕ Y
  realizes r := Sum.elim (fun x => ∃ a, r = p.pair (Programs.bit p true) a ∧ X.realizes a x)
    (fun y => ∃ b, r = p.pair (Programs.bit p false) b ∧ Y.realizes b y)
  inhabited
    | .inl x => let ⟨a, ha⟩ := X.inhabited x; ⟨_, a, rfl, ha⟩
    | .inr y => let ⟨b, hb⟩ := Y.inhabited y; ⟨_, b, rfl, hb⟩

variable {X Y Z : Assembly.{u, v} p}

theorem sumAssembly_realizes_inl (r : A) (x : X) : (sumAssembly X Y).realizes r (Sum.inl x) ↔
    ∃ a, r = p.pair (Programs.bit p true) a ∧ X.realizes a x := Iff.rfl

theorem sumAssembly_realizes_inr (r : A) (y : Y) : (sumAssembly X Y).realizes r (Sum.inr y) ↔
    ∃ b, r = p.pair (Programs.bit p false) b ∧ Y.realizes b y := Iff.rfl

instance [Assembly.IsPartitioned X] [Assembly.IsPartitioned Y] :
    Assembly.IsPartitioned (sumAssembly X Y) where
  unique_realizer z a b ha hb := by
    cases z with
    | inl x =>
      obtain ⟨a', rfl, ha'⟩ := (sumAssembly_realizes_inl a x).mp ha
      obtain ⟨b', rfl, hb'⟩ := (sumAssembly_realizes_inl b x).mp hb
      rw [Assembly.IsPartitioned.unique_realizer x a' b' ha' hb']
    | inr y =>
      obtain ⟨a', rfl, ha'⟩ := (sumAssembly_realizes_inr a y).mp ha
      obtain ⟨b', rfl, hb'⟩ := (sumAssembly_realizes_inr b y).mp hb
      rw [Assembly.IsPartitioned.unique_realizer y a' b' ha' hb']

variable (X Y) in
/-- The left summand inclusion, tracked by `a ↦ ⟨true, a⟩`. -/
def sumInl : X ⟶ sumAssembly X Y where
  toFun := Sum.inl
  tracked := ⟨p.fanout (p.kApply (Programs.bit p true)) p.identity, by permitted,
    fun a x ha => ⟨_, by simp [p.app_fanout, p.app_kApply],
      (sumAssembly_realizes_inl _ x).mpr ⟨a, rfl, ha⟩⟩⟩

variable (X Y) in
/-- The right summand inclusion, tracked by `b ↦ ⟨false, b⟩`. -/
def sumInr : Y ⟶ sumAssembly X Y where
  toFun := Sum.inr
  tracked := ⟨p.fanout (p.kApply (Programs.bit p false)) p.identity, by permitted,
    fun a y ha => ⟨_, by simp [p.app_fanout, p.app_kApply],
      (sumAssembly_realizes_inr _ y).mpr ⟨a, rfl, ha⟩⟩⟩

/-- Case analysis out of a tagged sum, tracked by the case combinator. -/
def sumDesc (f : X ⟶ Z) (g : Y ⟶ Z) : sumAssembly X Y ⟶ Z where
  toFun := Sum.elim f g
  tracked := by
    obtain ⟨r, hr, hrf⟩ := f.tracked
    obtain ⟨s, hs, hsg⟩ := g.tracked
    refine ⟨caseCode p r s, caseCode_mem hr hs, ?_⟩
    rintro c (x | y) hc
    · obtain ⟨a, rfl, ha⟩ := (sumAssembly_realizes_inl c x).mp hc
      obtain ⟨b, hb, hbx⟩ := hrf a x ha
      exact ⟨b, by rw [app_caseCode]; simpa using hb, hbx⟩
    · obtain ⟨a, rfl, ha⟩ := (sumAssembly_realizes_inr c y).mp hc
      obtain ⟨b, hb, hby⟩ := hsg a y ha
      exact ⟨b, by rw [app_caseCode]; simpa using hb, hby⟩

@[simp] theorem sumInl_desc (f : X ⟶ Z) (g : Y ⟶ Z) : sumInl X Y ≫ sumDesc f g = f :=
  Assembly.Hom.ext fun _ => rfl

@[simp] theorem sumInr_desc (f : X ⟶ Z) (g : Y ⟶ Z) : sumInr X Y ≫ sumDesc f g = g :=
  Assembly.Hom.ext fun _ => rfl

theorem sum_hom_ext {h k : sumAssembly X Y ⟶ Z} (h₁ : sumInl X Y ≫ h = sumInl X Y ≫ k)
    (h₂ : sumInr X Y ≫ h = sumInr X Y ≫ k) : h = k :=
  Assembly.Hom.ext fun
    | .inl x => congrArg (fun m => Assembly.Hom.toFun m x) h₁
    | .inr y => congrArg (fun m => Assembly.Hom.toFun m y) h₂

variable (X Z) in
/-- The unique map out of an empty assembly, tracked by any permitted element. -/
def emptyDesc [IsEmpty X] : X ⟶ Z where
  toFun x := isEmptyElim x
  tracked := ⟨p.k, p.k_mem, fun _ x => isEmptyElim x⟩

end Sums

/-- A mono into the quotient of an assembly is an iso once a map from a partitioned cover of its
domain lands in assembly maps admitting a section. -/
theorem eq_top_of_section {E : Assembly.{u, max u v} p}
    (S : Subobject (Assembly.quotientObject E))
    (h : ∀ (Q : Assembly.{u, max u v} p) [Assembly.IsPartitioned Q]
      (c : Assembly.quotientObject Q ⟶ (S : RealizabilityObject.{u, max u v} p)),
      IsRegularEpi c → ∃ s : E ⟶ Q, Assembly.quotientMap s ≫ c ≫ S.arrow = 𝟙 _) :
    S = ⊤ := by
  obtain ⟨c⟩ := exists_partitionedPresentation (S : RealizabilityObject.{u, max u v} p)
  obtain ⟨s, hs⟩ := h c.base c.quotient c.regularEpi
  have : IsSplitEpi S.arrow :=
    IsSplitEpi.mk' ⟨Assembly.quotientMap s ≫ c.quotient, by rw [Category.assoc]; exact hs⟩
  have : IsIso S.arrow := isIso_of_mono_of_isSplitEpi _
  exact Subobject.eq_top_of_isIso_arrow S

/-- On an empty assembly every subobject of the quotient is total. -/
theorem subobject_eq_top_of_isEmpty (E : Assembly.{u, max u v} p) [IsEmpty E]
    (S : Subobject (Assembly.quotientObject E)) : S = ⊤ :=
  eq_top_of_section S fun Q _ c _ => ⟨emptyDesc E Q, by
    rw [← Assembly.embedding.map_preimage
        (Assembly.quotientMap (emptyDesc E Q) ≫ c ≫ S.arrow),
      show Assembly.embedding.preimage (Assembly.quotientMap (emptyDesc E Q) ≫ c ≫ S.arrow) =
        𝟙 E from Assembly.Hom.ext fun x => isEmptyElim x]
    exact Assembly.embedding.map_id E⟩

/-- The two summand inclusions of a tagged sum of partitioned assemblies jointly cover it. -/
theorem sup_imageSubobject_sum (X Y : Assembly.{u, max u v} p) [Assembly.IsPartitioned X]
    [Assembly.IsPartitioned Y] :
    imageSubobject (Assembly.quotientMap (sumInl X Y)) ⊔
      imageSubobject (Assembly.quotientMap (sumInr X Y)) = ⊤ := by
  refine eq_top_of_section _ fun Q _ c _ => ?_
  obtain ⟨g, hg⟩ := Assembly.embedding_full (c ≫ Subobject.arrow _)
  have lift (W : Assembly.{u, max u v} p) [Assembly.IsPartitioned W] (i : W ⟶ sumAssembly X Y)
      (hi : imageSubobject (Assembly.quotientMap i) ≤ imageSubobject (Assembly.quotientMap
        (sumInl X Y)) ⊔ imageSubobject (Assembly.quotientMap (sumInr X Y))) :
      ∃ k : W ⟶ Q, k ≫ g = i := by
    obtain ⟨l, hl⟩ := exists_lift_of_partitioned c
      (factorThruImageSubobject (Assembly.quotientMap i) ≫ Subobject.ofLE _ _ hi)
    obtain ⟨k, rfl⟩ := Assembly.embedding_full l
    refine ⟨k, Assembly.embedding.map_injective ?_⟩
    change Assembly.quotientMap (k ≫ g) = Assembly.quotientMap i
    rw [quotientMap_comp, show Assembly.quotientMap g = _ from hg, reassoc_of% hl]
    simp
  obtain ⟨k₁, hk₁⟩ := lift X (sumInl X Y) le_sup_left
  obtain ⟨k₂, hk₂⟩ := lift Y (sumInr X Y) le_sup_right
  refine ⟨sumDesc k₁ k₂, ?_⟩
  have : sumDesc k₁ k₂ ≫ g = 𝟙 _ := sum_hom_ext
    (by rw [← Category.assoc, sumInl_desc, hk₁, Category.comp_id])
    (by rw [← Category.assoc, sumInr_desc, hk₂, Category.comp_id])
  rw [← show Assembly.quotientMap g = _ from hg, ← quotientMap_comp, this]
  exact Assembly.embedding.map_id _

/-! ### Proof covers -/

section Covers

variable {P : Assembly.{u, max u v} p} {X : RealizabilityObject.{u, max u v} p}

/-- A partitioned proof-name presentation of `R ≤ X` over the names `q : P ↠ X`. It is a
partitioned assembly with an endpoint map to `P` whose regular image is `P ×_X R`. -/
structure ProofCover (q : Assembly.quotientObject P ⟶ X) (R : Subobject X) where
  /-- The proof-name assembly `P_R`. -/
  obj : Assembly.{u, max u v} p
  partitioned : Assembly.IsPartitioned obj
  /-- The endpoint `∂ : P_R → P`. -/
  endpoint : obj ⟶ P
  image_eq : imageSubobject (Assembly.quotientMap endpoint) = (Subobject.pullback q).obj R

attribute [instance] ProofCover.partitioned

variable {q : Assembly.quotientObject P ⟶ X}

/-- **Lemma 25.3**: the canonical map `P_R → Q_R = P ×_X R` of a proof cover, a regular
epimorphism from a projective object. -/
def ProofCover.toProofNames {R : Subobject X} (N : ProofCover q R) : ProofNames q R where
  obj := Assembly.quotientObject N.obj
  projective := regularProjective_quotientObject N.obj
  cover := factorThruImageSubobject (Assembly.quotientMap N.endpoint) ≫
    (Subobject.isoOfEq _ _ N.image_eq).hom
  isRegularEpi := isRegularEpi_comp _ _

@[simp] theorem ProofCover.toProofNames_endpoint {R : Subobject X} (N : ProofCover q R) :
    N.toProofNames.endpoint = Assembly.quotientMap N.endpoint := by
  simp [ProofNames.endpoint, ProofCover.toProofNames, Subobject.isoOfEq]

/-- Lemma 25.3 and Corollary 25.4: proof covers of `R ≤ S` are related by tracked maps over the
names exactly when `R ≤ S`. -/
theorem ProofCover.le_iff [IsRegularEpi q] {R S : Subobject X} (N : ProofCover q R)
    (M : ProofCover q S) : R ≤ S ↔ ∃ t : N.obj ⟶ M.obj, t ≫ M.endpoint = N.endpoint := by
  rw [relative_witness_extraction q N.toProofNames M.toProofNames rfl rfl]
  simp only [ProofCover.toProofNames_endpoint, eqToHom_refl, Category.id_comp]
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨t, Assembly.embedding.map_injective (by rw [Functor.map_comp]; exact ht)⟩
  · rintro ⟨t, ht⟩
    exact ⟨t, by rw [← quotientMap_comp, ht]⟩

/-- Lemma 25.3: any two covers of the same interpreted relation are compared by tracked maps
over the names in both directions. -/
theorem ProofCover.compare [IsRegularEpi q] {R : Subobject X} (N M : ProofCover q R) :
    (∃ t : N.obj ⟶ M.obj, t ≫ M.endpoint = N.endpoint) ∧
      ∃ t : M.obj ⟶ N.obj, t ≫ N.endpoint = M.endpoint :=
  ⟨(N.le_iff M).mp le_rfl, (M.le_iff N).mp le_rfl⟩

/-! #### The clauses -/

/-- Truth uses the context itself. -/
def ProofCover.top [Assembly.IsPartitioned P] (q : Assembly.quotientObject P ⟶ X) :
    ProofCover q ⊤ where
  obj := P
  partitioned := inferInstance
  endpoint := 𝟙 P
  image_eq := by
    rw [Subobject.pullback_top, show Assembly.quotientMap (𝟙 P) = 𝟙 _ from
      Assembly.embedding.map_id P, imageSubobject_mono, ← Subobject.top_eq_id]

/-- An ordinary relation substituted along a term with tracked evaluator `t̃`: pull back the
proof-name endpoint along `t̃`. This is also the substitution clause. -/
def ProofCover.substitute {P' : Assembly.{u, max u v} p} [Assembly.IsPartitioned P']
    {X' : RealizabilityObject.{u, max u v} p} {q' : Assembly.quotientObject P' ⟶ X'}
    {R : Subobject X} (N : ProofCover q R) (t : X' ⟶ X) (t' : P' ⟶ P)
    (ht : Assembly.quotientMap t' ≫ q = q' ≫ t) :
    ProofCover q' ((Subobject.pullback t).obj R) where
  obj := Assembly.fiber t' N.endpoint
  partitioned := Assembly.isPartitioned_fiber _ _
  endpoint := Assembly.fiberFst t' N.endpoint
  image_eq := by
    rw [imageSubobject_eq_exists_top, ← Subobject.pullback_top
      (Assembly.quotientMap (Assembly.fiberSnd t' N.endpoint)),
      ← EffectiveTopos.subobject_exists_beckChevalley
        (isPullback_quotientMap_fiber t' N.endpoint).flip,
      ← imageSubobject_eq_exists_top, N.image_eq, ← Subobject.pullback_comp, ht,
      Subobject.pullback_comp]

/-- A semidecidable relation, presented on the names by a saturated stream: its hit assembly. -/
def ProofCover.ofStream [Assembly.IsPartitioned P] {R : Subobject X}
    (θ : P ⟶ streams.{u, v} p) (hθ : streamClassifier θ = (Subobject.pullback q).obj R) :
    ProofCover q R :=
  ⟨hitAssembly θ, inferInstance, hitProj θ, by rw [hitProj_image, hθ]⟩

/-- Every semidecidable relation has a hit-assembly proof cover. -/
theorem ProofCover.exists_ofStream [Assembly.IsPartitioned P] {R : Subobject X}
    (hR : Semidecidable p R) : ∃ θ : P ⟶ streams.{u, v} p,
      streamClassifier θ = (Subobject.pullback q).obj R :=
  exists_stream_of_semidecidable _ (semidecidable_pullback q hR)

/-- Pulling back an equalizer. -/
theorem pullback_equalizerSubobject {C : Type*} [Category C] [Regular C]
    {W Y Z : C} (q : W ⟶ Y) (a b : Y ⟶ Z) :
    (Subobject.pullback q).obj (equalizerSubobject a b) = equalizerSubobject (q ≫ a) (q ≫ b) :=
  eq_of_holds fun _ x => by
    rw [← pull, holds_pull, equalizerSubobject_factors_iff, equalizerSubobject_factors_iff,
      Category.assoc, Category.assoc]

/-- Equality of two terms whose evaluators `f, g` land in an assembly `Y`: the subset of names
on which the two evaluated names agree. For a PER assembly `Y` this is PER-equivalence of the
evaluated names. -/
def ProofCover.equality [Assembly.IsPartitioned P] {Y : Assembly.{u, max u v} p}
    (a b : X ⟶ Assembly.quotientObject Y) (f g : P ⟶ Y) (hf : q ≫ a = Assembly.quotientMap f)
    (hg : q ≫ b = Assembly.quotientMap g) : ProofCover q (equalizerSubobject a b) where
  obj := Assembly.restrict P fun x => f x = g x
  partitioned := Assembly.isPartitioned_restrict _ _
  endpoint := Assembly.inclusion _ _
  image_eq := by
    have : Mono (Assembly.quotientMap (Assembly.inclusion P fun x => f x = g x)) :=
      Assembly.embedding.map_mono _
    rw [pullback_equalizerSubobject, imageSubobject_mono]
    refine eq_of_holds fun _ x => ?_
    rw [Subobject.mk_factors_iff, equalizerSubobject_factors_iff, hf, hg]
    constructor
    · rintro ⟨y, rfl⟩
      change (y ≫ Assembly.quotientMap _) ≫ _ = (y ≫ Assembly.quotientMap _) ≫ _
      rw [Category.assoc, Category.assoc, ← quotientMap_comp, ← quotientMap_comp]
      exact congrArg _ (congrArg _ (Assembly.equalizerFork f g).condition)
    · intro h
      obtain ⟨y, hy⟩ := Fork.IsLimit.lift' (Assembly.embeddedEqualizerIsLimit f g) x h
      exact ⟨y, hy⟩

/-- `P_{φ∧ψ} = P_φ ×_P P_ψ`. Its image is the intersection by Beck–Chevalley and Frobenius. -/
def ProofCover.inf {R S : Subobject X} (N : ProofCover q R) (M : ProofCover q S) :
    ProofCover q (R ⊓ S) where
  obj := Assembly.fiber N.endpoint M.endpoint
  partitioned := Assembly.isPartitioned_fiber _ _
  endpoint := Assembly.fiberFst N.endpoint M.endpoint ≫ N.endpoint
  image_eq := by
    rw [Subobject.inf_pullback, ← N.image_eq, ← M.image_eq, quotientMap_comp,
      ← exists_imageSubobject, imageSubobject_eq_exists_top (Assembly.quotientMap
        (Assembly.fiberFst _ _)), ← Subobject.pullback_top
      (Assembly.quotientMap (Assembly.fiberSnd N.endpoint M.endpoint)),
      ← EffectiveTopos.subobject_exists_beckChevalley
        (isPullback_quotientMap_fiber N.endpoint M.endpoint).flip,
      ← imageSubobject_eq_exists_top, ← top_inf_eq ((Subobject.pullback _).obj _),
      Regular.exists_inf_pullback_eq_exists_inf, ← imageSubobject_eq_exists_top]

/-- Falsity uses the empty assembly. -/
def ProofCover.bot [Assembly.IsPartitioned P] (q : Assembly.quotientObject P ⟶ X) :
    ProofCover q ⊥ where
  obj := Assembly.restrict P fun _ => False
  partitioned := Assembly.isPartitioned_restrict _ _
  endpoint := Assembly.inclusion _ _
  image_eq := by
    have : IsEmpty (Assembly.restrict P fun _ => False) := ⟨fun x => x.property⟩
    refine le_antisymm ((imageSubobject_le_iff_top_le _ _).mpr
      (subobject_eq_top_of_isEmpty _ _).ge) ?_
    rw [show (Subobject.pullback q).obj ⊥ = ⊥ from substitute_bot q]
    exact bot_le

/-- `P_{φ∨ψ} = P_φ + P_ψ`: the image of the tagged sum is the union of the two images. -/
def ProofCover.sup {R S : Subobject X} (N : ProofCover q R) (M : ProofCover q S) :
    ProofCover q (R ⊔ S) where
  obj := sumAssembly N.obj M.obj
  partitioned := inferInstance
  endpoint := sumDesc N.endpoint M.endpoint
  image_eq := by
    rw [show (Subobject.pullback q).obj (R ⊔ S) = (Subobject.pullback q).obj R ⊔
      (Subobject.pullback q).obj S from substitute_sup q R S, ← N.image_eq, ← M.image_eq]
    refine le_antisymm ?_ (sup_le ?_ ?_)
    · rw [imageSubobject_le_iff_top_le, ← sup_imageSubobject_sum N.obj M.obj]
      refine sup_le ?_ ?_
      · rw [imageSubobject_le_iff_top_le, ← Subobject.pullback_comp, ← quotientMap_comp,
          sumInl_desc]
        exact (top_le_pullback_imageSubobject _).trans
          ((RealizabilityObject.substitute _).monotone le_sup_left)
      · rw [imageSubobject_le_iff_top_le, ← Subobject.pullback_comp, ← quotientMap_comp,
          sumInr_desc]
        exact (top_le_pullback_imageSubobject _).trans
          ((RealizabilityObject.substitute _).monotone le_sup_right)
    · rw [← sumInl_desc N.endpoint M.endpoint, quotientMap_comp]
      exact imageSubobject_comp_le _ _
    · rw [← sumInr_desc N.endpoint M.endpoint, quotientMap_comp]
      exact imageSubobject_comp_le _ _

/-- **Lemma 25.3**: the canonical map `P_R → Q_R = P ×_X R` of a proof cover is regular epic. -/
theorem ProofCover.cover_regularEpi {R : Subobject X} (N : ProofCover q R) :
    ∃ c : Assembly.quotientObject N.obj ⟶
        ((Subobject.pullback q).obj R : RealizabilityObject.{u, max u v} p),
      IsRegularEpi c ∧ c ≫ ((Subobject.pullback q).obj R).arrow =
        Assembly.quotientMap N.endpoint :=
  ⟨N.toProofNames.cover, N.toProofNames.isRegularEpi, N.toProofNames_endpoint⟩

end Covers

/-- **Lemma 25.3**, equality transport. For a context presented by an assembly cover
`q : P ↠ X`, every proof cover admits a tracked equality-transport operation: a proof over a
name `a` together with an equality name `(a, a')` yields a proof over `a'`. -/
theorem ProofCover.transport {P X : Assembly.{u, max u v} p} [Assembly.IsPartitioned P]
    (q : P ⟶ X) [IsRegularEpi (Assembly.quotientMap q)]
    {R : Subobject (Assembly.quotientObject X)}
    (N : ProofCover (Assembly.quotientMap q) R) : Nonempty (EqualityTransport q N.endpoint) := by
  rw [← relative_extensional_cover_criterion]
  have hR : interpretedRelation (Assembly.quotientMap q) (Assembly.quotientMap N.endpoint) = R := by
    rw [interpretedRelation, ← exists_imageSubobject, N.image_eq, exists_pullback_cover]
  have h₁ : (Subobject.pullback (Assembly.quotientMap q)).obj
      (interpretedRelation (Assembly.quotientMap q) (Assembly.quotientMap N.endpoint)) =
        Subobject.mk (pullback.fst (Assembly.quotientMap q) (interpretedRelation
          (Assembly.quotientMap q) (Assembly.quotientMap N.endpoint)).arrow) := by
    conv_lhs => rw [← Subobject.mk_arrow (interpretedRelation _ _)]
    exact Subobject.pullback_obj_mk (IsPullback.of_hasPullback _ _).flip
  apply isRegularEpi_of_imageSubobject_eq _ (pullback.fst _ _)
  rw [coverComparison, pullback.lift_fst, ← h₁, hR, N.image_eq]

/-! ### Contexts and the existential clause -/

variable (p) in
/-- A finite context `x⃗`: partitioned names `P⃗x`, the carrier `X⃗x` and the regular epic cover
`q⃗x : P⃗x ↠ X⃗x`. -/
structure NameContext where
  /-- The names `P⃗x`. -/
  names : Assembly.{u, max u v} p
  [partitioned : Assembly.IsPartitioned names]
  /-- The carrier `X⃗x`. -/
  obj : RealizabilityObject.{u, max u v} p
  /-- The cover `q⃗x`. -/
  cover : Assembly.quotientObject names ⟶ obj
  [regularEpi : IsRegularEpi cover]

attribute [instance] NameContext.partitioned NameContext.regularEpi

theorem quotientMap_fst_eq (PX V : Assembly.{u, max u v} p) :
    (Assembly.productComparisonIso PX V).hom ≫
        fst (Assembly.quotientObject PX) (Assembly.quotientObject V) =
      Assembly.quotientMap (Assembly.fst PX V) :=
  RealizabilityObject.pairLift_fst _ _

/-- Context extension `x⃗, y`: names are pairs of names and the cover is the product cover. -/
def NameContext.extend (Γ S : NameContext.{u, v} p) : NameContext.{u, v} p where
  names := Assembly.product Γ.names S.names
  obj := Γ.obj ⊗ S.obj
  cover := (Assembly.productComparisonIso Γ.names S.names).hom ≫ (Γ.cover ⊗ₘ S.cover)
  regularEpi := by
    rw [tensorHom_def]
    have := isRegularEpi_comp (Γ.cover ▷ Assembly.quotientObject S.names) (Γ.obj ◁ S.cover)
    exact isRegularEpi_comp _ _

/-- `P_{∃y φ(x⃗,y)} = P_φ` with the `y`-endpoint forgotten. The proof name keeps its witness
name; only its projection to the context forgets it. -/
def ProofCover.exists {Γ S : NameContext.{u, v} p} {R : Subobject (Γ.obj ⊗ S.obj)}
    (N : ProofCover (Γ.extend S).cover R) :
    ProofCover Γ.cover ((Subobject.«exists» (fst Γ.obj S.obj)).obj R) where
  obj := N.obj
  partitioned := N.partitioned
  endpoint := N.endpoint ≫ Assembly.fst Γ.names S.names
  image_eq := by
    have hN : imageSubobject (Assembly.quotientMap N.endpoint) = (Subobject.pullback
        ((Assembly.productComparisonIso Γ.names S.names).hom ≫ (Γ.cover ⊗ₘ S.cover))).obj R :=
      N.image_eq
    rw [quotientMap_comp, ← exists_imageSubobject, hN, ← quotientMap_fst_eq,
      Subobject.exists_comp, Subobject.pullback_comp, exists_pullback_cover, tensorHom_def,
      Subobject.pullback_comp, ← EffectiveTopos.subobject_exists_beckChevalley
        (projection_pullback_fst _ Γ.cover), ← whiskerLeft_fst Γ.obj S.cover,
      Subobject.exists_comp, exists_pullback_cover]

/-- A substituted stream classifies the pulled-back relation. -/
theorem streamClassifier_comp {Y X : Assembly.{u, max u v} p} (t : Y ⟶ X)
    (θ : X ⟶ streams.{u, v} p) :
    streamClassifier (t ≫ θ) = (Subobject.pullback (Assembly.quotientMap t)).obj
      (streamClassifier θ) := by
  change classifiedSubobject (Assembly.quotientMap (t ≫ θ) ≫ streamObservation p) = _
  rw [quotientMap_comp, Category.assoc, classifiedSubobject_comp]

/-! ### Formulas -/

/-- Coherent formulas in a context of names. Atoms carry their tracked data: terms
come with tracked evaluators on names, ordinary relations with selected proof covers, and
semidecidable relations with saturated streams. -/
inductive Formula : NameContext.{u, v} p → Type (max u v + 1) where
  /-- Equality of two terms valued in an assembly `Y`, with tracked name evaluators. -/
  | eq {Γ : NameContext.{u, v} p} {Y : Assembly.{u, max u v} p}
      (a b : Γ.obj ⟶ Assembly.quotientObject Y) (f g : Γ.names ⟶ Y)
      (hf : Γ.cover ≫ a = Assembly.quotientMap f) (hg : Γ.cover ≫ b = Assembly.quotientMap g) :
      Formula Γ
  /-- An ordinary relation with a selected proof cover, substituted along a tracked term. -/
  | rel {Γ Δ : NameContext.{u, v} p} {R : Subobject Δ.obj} (N : ProofCover Δ.cover R)
      (t : Γ.obj ⟶ Δ.obj) (t' : Γ.names ⟶ Δ.names)
      (ht : Assembly.quotientMap t' ≫ Δ.cover = Γ.cover ≫ t) : Formula Γ
  /-- A semidecidable relation presented by a saturated stream, substituted along a tracked term. -/
  | pos {Γ Δ : NameContext.{u, v} p} {R : Subobject Δ.obj} (θ : Δ.names ⟶ streams.{u, v} p)
      (hθ : streamClassifier θ = (Subobject.pullback Δ.cover).obj R)
      (t : Γ.obj ⟶ Δ.obj) (t' : Γ.names ⟶ Δ.names)
      (ht : Assembly.quotientMap t' ≫ Δ.cover = Γ.cover ≫ t) : Formula Γ
  | top {Γ : NameContext.{u, v} p} : Formula Γ
  | bot {Γ : NameContext.{u, v} p} : Formula Γ
  | conj {Γ : NameContext.{u, v} p} : Formula Γ → Formula Γ → Formula Γ
  | disj {Γ : NameContext.{u, v} p} : Formula Γ → Formula Γ → Formula Γ
  /-- Existential quantification over a presented sort. -/
  | ex {Γ : NameContext.{u, v} p} (S : NameContext.{u, v} p) : Formula (Γ.extend S) → Formula Γ

/-- The internal interpretation `⟦φ⟧ ≤ X⃗x`. -/
def Formula.interp : {Γ : NameContext.{u, v} p} → Formula Γ → Subobject Γ.obj
  | _, .eq a b _ _ _ _ => equalizerSubobject a b
  | _, .rel (R := R) _ t _ _ => (Subobject.pullback t).obj R
  | _, .pos (R := R) _ _ t _ _ => (Subobject.pullback t).obj R
  | _, .top => ⊤
  | _, .bot => ⊥
  | _, .conj φ ψ => φ.interp ⊓ ψ.interp
  | _, .disj φ ψ => φ.interp ⊔ ψ.interp
  | _, .ex S φ => (Subobject.«exists» (fst _ S.obj)).obj φ.interp

/-- The proof-name object `P_φ` over `P⃗x`, built clause by clause (§25.2). -/
def Formula.proofCover : {Γ : NameContext.{u, v} p} → (φ : Formula Γ) →
    ProofCover Γ.cover φ.interp
  | _, .eq a b f g hf hg => ProofCover.equality a b f g hf hg
  | _, .rel N t t' ht => N.substitute t t' ht
  | _, .pos θ hθ t t' ht => ProofCover.ofStream (t' ≫ θ) (by
      rw [streamClassifier_comp, hθ, ← Subobject.pullback_comp, ht, Subobject.pullback_comp]
      rfl)
  | Γ, .top => ProofCover.top Γ.cover
  | Γ, .bot => ProofCover.bot Γ.cover
  | _, .conj φ ψ => φ.proofCover.inf ψ.proofCover
  | _, .disj φ ψ => φ.proofCover.sup ψ.proofCover
  | _, .ex _ φ => φ.proofCover.exists

/-- **Lemma 25.3** (Formula covers). For every formula, the canonical map `P_φ → Q_φ`, from the
proof-name object to `Q_φ = P⃗x ×_{X⃗x} ⟦φ⟧` over `P⃗x`, is regular epic. -/
theorem Formula.cover_regularEpi {Γ : NameContext.{u, v} p} (φ : Formula Γ) :
    ∃ c : Assembly.quotientObject φ.proofCover.obj ⟶
        ((Subobject.pullback Γ.cover).obj φ.interp : RealizabilityObject.{u, max u v} p),
      IsRegularEpi c ∧ c ≫ ((Subobject.pullback Γ.cover).obj φ.interp).arrow =
        Assembly.quotientMap φ.proofCover.endpoint :=
  φ.proofCover.cover_regularEpi

/-- **Lemma 25.3**, substitution. Substituting the cover of `φ` along a tracked context map and
any cover of the substituted relation are compared by tracked maps over the names, in both
directions. -/
theorem Formula.substitute_compare {Γ Δ : NameContext.{u, v} p} (φ : Formula Δ)
    (t : Γ.obj ⟶ Δ.obj) (t' : Γ.names ⟶ Δ.names)
    (ht : Assembly.quotientMap t' ≫ Δ.cover = Γ.cover ≫ t)
    (M : ProofCover Γ.cover ((Subobject.pullback t).obj φ.interp)) :
    (∃ s : (φ.proofCover.substitute t t' ht).obj ⟶ M.obj,
        s ≫ M.endpoint = (φ.proofCover.substitute t t' ht).endpoint) ∧
      ∃ s : M.obj ⟶ (φ.proofCover.substitute t t' ht).obj,
        s ≫ (φ.proofCover.substitute t t' ht).endpoint = M.endpoint :=
  (φ.proofCover.substitute t t' ht).compare M

/-- **Corollary 25.4** (Lifting inclusions of presented relations). The sequent `φ ⊢ ψ` is valid
internally iff there is a tracked map `P_φ → P_ψ` over `P⃗x`. -/
theorem Formula.sequent_valid_iff {Γ : NameContext.{u, v} p} (φ ψ : Formula Γ) :
    φ.interp ≤ ψ.interp ↔ ∃ t : φ.proofCover.obj ⟶ ψ.proofCover.obj,
      t ≫ ψ.proofCover.endpoint = φ.proofCover.endpoint :=
  φ.proofCover.le_iff ψ.proofCover

/-- **Corollary 25.4**, independence of the selected covers: for any proof covers of `⟦φ⟧` and
`⟦ψ⟧`, the existence of a tracked map over `P⃗x` is equivalent to validity. -/
theorem Formula.sequent_valid_iff_of_covers {Γ : NameContext.{u, v} p} (φ ψ : Formula Γ)
    (N : ProofCover Γ.cover φ.interp) (M : ProofCover Γ.cover ψ.interp) :
    φ.interp ≤ ψ.interp ↔ ∃ t : N.obj ⟶ M.obj, t ≫ M.endpoint = N.endpoint :=
  N.le_iff M

end EffectiveDomainTheory.Relative
