import EffectiveDomainTheory.Realizers.RelativeSigma

/-!
# External projectivity, canonical covers and lifting to modest names (§4)

* Remark 4.5, the dependence on external choice. `constantNamed X a₀` names every element of a
  set by one name. An external surjection `u` becomes a cover `constantNamedMap a₀ u`
  (`isRegularEpi_constantNamedMap`). A projective lift of the identity splits `u`
  (`exists_section_of_lift`). Upstream's projectivity of all partitioned assemblies,
  `RealizabilityObject.exists_lift_of_partitioned`, therefore splits every external surjection
  (`exists_section_of_partitioned_projectivity`).
* Remark 4.5, canonical covers. For an assembly, `Assembly.partitionedCover` (upstream) is the
  cover `{(x, n) : n ⊩ x}`. For an object with realizability equality `E`, `equalityCover X E`
  is the partitioned assembly `{(x, n) : n ∈ E(x, x)}` named by `n`. Its projection
  `equalityCoverMap X E` is a regular epimorphism (`isRegularEpi_equalityCoverMap`). Neither
  cover chooses a realizer for each element.
* Lemma 4.6. `exists_modest_lift`: a map from a partitioned assembly lifts through a regular
  epimorphism out of a modest assembly. The lift is built by unique-value comprehension
  (`uniqueChoice`), applied to a value that partitionedness, determinacy of application and
  modesty make unique. Neither `Assembly.realizer` nor `exists_lift_of_partitioned` is used.
* Modest targets. `perCover ρ` is modest as well as partitioned. In a nondegenerate algebra the
  Boolean assembly, hence the stream object `2ᴺ`, is modest (`bits_isModest`).
* Streams without external choice, for a nondegenerate algebra (namespace `ChoiceFree`):
  `exists_stream_lift` lifts a map into `Σ` to a stream by Lemma 4.6, through the modest stream
  object. `exists_stream_of_semidecidable` and `semidecidable_denoteRaw_iff` are the stream
  presentations of semidecidable subobjects, constructed this way.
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

variable {A : Type u} {p : RelativePCA A}

/-! ## Unique-value comprehension -/

/-- Unique-value comprehension: the element singled out by a property with exactly one
witness. The choice operator is applied only to a uniquely determined witness. -/
def uniqueChoice {α : Sort*} {P : α → Prop} (h : ∃! x, P x) : α :=
  Classical.choose h.exists

theorem uniqueChoice_spec {α : Sort*} {P : α → Prop} (h : ∃! x, P x) : P (uniqueChoice h) :=
  Classical.choose_spec h.exists

theorem uniqueChoice_eq {α : Sort*} {P : α → Prop} (h : ∃! x, P x) {x : α} (hx : P x) :
    uniqueChoice h = x :=
  h.unique (uniqueChoice_spec h) hx

/-! ## Application of combinators -/

private theorem mem_compose {f g a b c : A} (hb : b ∈ p.app g a) (hc : c ∈ p.app f b) :
    c ∈ p.app (p.compose f g) a := by
  rw [p.app_compose]
  exact Part.mem_bind hb hc

private theorem mem_fanout {f g a b c : A} (hb : b ∈ p.app f a) (hc : c ∈ p.app g a) :
    p.pair b c ∈ p.app (p.fanout f g) a := by
  rw [p.app_fanout]
  exact Part.mem_bind hb (Part.mem_map _ hc)

private theorem mem_first (a b : A) : a ∈ p.app p.first (p.pair a b) := by simp

private theorem mem_second (a b : A) : b ∈ p.app p.second (p.pair a b) := by simp

/-! ## Remark 4.5: projectivity entails external choice -/

/-- The constant naming function: every element of `X` is named by `a₀`. -/
abbrev constantNamed (X : Type v) (a₀ : A) : Assembly.{u, v} p where
  Carrier := X
  realizes a _ := a = a₀
  inhabited _ := ⟨a₀, rfl⟩

instance (X : Type v) (a₀ : A) : Assembly.IsPartitioned (constantNamed (p := p) X a₀) where
  unique_realizer _ _ _ h k := h.trans k.symm

/-- An external function between constantly named sets, tracked by the identity. -/
def constantNamedMap {X Y : Type v} (a₀ : A) (u : X → Y) :
    constantNamed (p := p) X a₀ ⟶ constantNamed Y a₀ where
  toFun := u
  tracked := ⟨p.identity, by permitted, fun a _ h => ⟨a, by simp, h⟩⟩

/-- An external surjection between constantly named sets is a cover: the constant name lifts. -/
theorem constantNamedMap_cover {X Y : Type v} (a₀ : A) {u : X → Y}
    (hu : Function.Surjective u) : Assembly.Cover (constantNamedMap (p := p) a₀ u) := by
  refine ⟨p.identity, by permitted, fun a y h => ?_⟩
  obtain ⟨x, rfl⟩ := hu y
  exact ⟨x, a, rfl, by simp, h⟩

/-- **Remark 4.5**: the constantly named external surjection is a regular epimorphism. -/
theorem isRegularEpi_constantNamedMap {X Y : Type v} (a₀ : A) {u : X → Y}
    (hu : Function.Surjective u) :
    IsRegularEpi (Assembly.quotientMap (constantNamedMap (p := p) a₀ u)) := by
  have : IsRegularEpi (constantNamedMap (p := p) a₀ u) :=
    Assembly.isRegularEpi_of_cover _ (constantNamedMap_cover a₀ hu)
  change IsRegularEpi (Assembly.embedding.map _)
  infer_instance

/-- **Remark 4.5**: a lift of the identity of the constantly named `Y` through the constantly
named surjection splits the external function. -/
theorem exists_section_of_lift {X Y : Type v} (a₀ : A) {u : X → Y}
    (g : Assembly.quotientObject (constantNamed (p := p) Y a₀) ⟶
      Assembly.quotientObject (constantNamed X a₀))
    (hg : g ≫ Assembly.quotientMap (constantNamedMap a₀ u) = 𝟙 _) :
    ∃ s : Y → X, ∀ y, u (s y) = y := by
  obtain ⟨s, rfl⟩ := Assembly.embedding_full g
  have h : Assembly.embedding.map (s ≫ constantNamedMap a₀ u) =
      Assembly.embedding.map (𝟙 (constantNamed (p := p) Y a₀)) := by
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id]
    exact hg
  have h' := Assembly.embedding.map_injective h
  exact ⟨s.toFun, fun y =>
    congrArg (fun k : constantNamed (p := p) Y a₀ ⟶ constantNamed Y a₀ => k.toFun y) h'⟩

/-- **Remark 4.5**: projectivity of every arbitrary-carrier partitioned assembly, which upstream
proves as `RealizabilityObject.exists_lift_of_partitioned`, splits every external surjection.
The section is extracted from the projective lift of the identity of `constantNamed Y a₀`;
the conclusion is the external axiom of choice for `u`. -/
theorem exists_section_of_partitioned_projectivity (p : RelativePCA A) {X Y : Type v} (a₀ : A)
    {u : X → Y} (hu : Function.Surjective u) : ∃ s : Y → X, ∀ y, u (s y) = y := by
  have := isRegularEpi_constantNamedMap (p := p) a₀ hu
  obtain ⟨g, hg⟩ := RealizabilityObject.exists_lift_of_partitioned
    (Assembly.quotientMap (constantNamedMap (p := p) a₀ u)) (𝟙 _)
  exact exists_section_of_lift a₀ g hg

/-! ## Remark 4.5: canonical covers -/

/-- Equality programs for an object, obtained from a representative of its realizability
equality. The representative is taken by `Quotient.exists_rep`, by induction on the quotient,
so the existence statement uses no choice. -/
theorem nonempty_equalityPrograms (X : RealizabilityObject.{u, v} p) :
    Nonempty (RealizabilityObject.EqualityPrograms X) := by
  obtain ⟨P, hP⟩ : ∃ P, Realizability.Relation.mk P = X.equality := Quotient.exists_rep _
  have hs : Realizability.Relation.mk (p := p) P =
      Realizability.Relation.mk (fun a xy => P a (xy.2, xy.1)) := by
    change Realizability.Relation.mk P = (Realizability.Relation.mk P).dagger
    rw [hP, X.symmetric]
  obtain ⟨s, hsB, hs'⟩ := (Quotient.eq.mp hs).1
  have ht : (Realizability.Relation.mk (p := p) P).comp (Realizability.Relation.mk P) =
      Realizability.Relation.mk P := by rw [hP, X.idempotent]
  obtain ⟨t, htB, ht'⟩ := (Quotient.eq.mp ht).1
  exact ⟨⟨P, hP, s, hsB, fun a x y => hs' a (x, y), t, htB,
    fun a b x y z ha hb => ht' (p.pair a b) (x, z) ⟨y, a, b, rfl, ha, hb⟩⟩⟩

/-- **Remark 4.5**: the canonical cover `{(x, n) : n ∈ E(x, x)}` of an object with
realizability equality `E`, named by `n`. -/
abbrev equalityCover (X : RealizabilityObject.{u, max u v} p)
    (E : RealizabilityObject.EqualityPrograms X) : Assembly.{u, max u v} p where
  Carrier := {xn : X × A // E.predicate xn.2 (xn.1, xn.1)}
  realizes a w := a = w.val.2
  inhabited w := ⟨w.val.2, rfl⟩

instance (X : RealizabilityObject.{u, max u v} p) (E : RealizabilityObject.EqualityPrograms X) :
    Assembly.IsPartitioned (equalityCover X E) where
  unique_realizer _ _ _ h k := h.trans k.symm

/-- **Remark 4.5**: the projection of the canonical cover. Its tracker is the identity. -/
def equalityCoverMap (X : RealizabilityObject.{u, max u v} p)
    (E : RealizabilityObject.EqualityPrograms X) :
    Assembly.quotientObject (equalityCover X E) ⟶ X :=
  RealizabilityObject.mapOfSupport E (fun w => w.val.1) p.identity (by permitted)
    (fun a w h => ⟨a, by simp, by rw [h]; exact w.property⟩)

/-- **Remark 4.5**: the canonical cover covers. A name `n ∈ E(x, x)` is computed from any
evidence of `E(x, y)`, so no realizer is chosen for each `x`. -/
theorem isRegularEpi_equalityCoverMap (X : RealizabilityObject.{u, max u v} p)
    (E : RealizabilityObject.EqualityPrograms X) : IsRegularEpi (equalityCoverMap X E) := by
  apply RealizabilityObject.regularEpi_of_full_image
  apply le_antisymm (equalityCoverMap X E).single
  have hrel : (equalityCoverMap X E).relation =
      Realizability.Relation.mk
        (RealizabilityObject.supportedGraph E (fun w : equalityCover X E => w.val.1)) :=
    RealizabilityObject.mapOfSupport_relation E _ _ _ _
  rw [hrel, ← E.represents, Realizability.Relation.dagger_mk, Realizability.Relation.comp_mk,
    Realizability.Relation.mk_le_mk]
  refine ⟨p.fanout (p.fanout E.leftCode E.leftCode) (p.fanout E.leftCode p.identity),
    by permitted, ?_⟩
  rintro m ⟨x, y⟩ hm
  obtain ⟨n, hn, hxx⟩ := E.leftSpec m x y hm
  refine ⟨p.pair (p.pair n n) (p.pair n m), mem_fanout (mem_fanout hn hn) (mem_fanout hn
    (by simp)), ⟨(x, n), hxx⟩, p.pair n n, p.pair n m, rfl, ⟨n, n, rfl, rfl, hxx⟩,
    ⟨n, m, rfl, rfl, hm⟩⟩

/-! ## Lemma 4.6 -/

/-- **Lemma 4.6** (lifting to a modest name object). Let `C` be partitioned, `D` modest and
`r : D ↠ Y` a regular epimorphism. Every `f : C → Y` has a tracked lift `g : C → D` with
`g ≫ r = f`.

Regular epimorphy makes `r(d) = f(c)` total in `c`. A realizer of this totality, applied to the
unique name of `c`, yields a name `n_c` of some `d` together with evidence of `r(d) = f(c)`.
Modesty makes `n_c ⊩ d` functional, and unique-value comprehension defines `g(c) = d`. The
program extracting `n_c` tracks `g`. No element of a multiply inhabited fibre is selected. -/
theorem exists_modest_lift {C D : Assembly.{u, v} p} [C.IsPartitioned] [D.IsModest]
    {Y : RealizabilityObject.{u, v} p} (r : Assembly.quotientObject D ⟶ Y) [IsRegularEpi r]
    (f : Assembly.quotientObject C ⟶ Y) :
    ∃ g : C ⟶ D, Assembly.quotientMap g ≫ r = f := by
  have hfull := RealizabilityObject.full_image_of_regularEpi r
  have hS : f.relation.dagger.comp f.relation ≤ r.relation.dagger.comp r.relation := by
    rw [hfull]
    exact f.single
  have hK : f.relation.comp (r.relation.dagger.comp r.relation) ≤ f.relation := by
    rw [hfull, f.right]
  have hT : Realizability.Relation.mk (Assembly.diagonalPred C) ≤
      f.relation.comp f.relation.dagger := f.total
  have hL : r.relation ≤
      (Realizability.Relation.mk (Assembly.diagonalPred D)).comp r.relation := r.left.ge
  obtain ⟨F, hF⟩ : ∃ F, Realizability.Relation.mk F = f.relation :=
    Quotient.exists_rep f.relation
  obtain ⟨R, hR⟩ : ∃ R, Realizability.Relation.mk R = r.relation :=
    Quotient.exists_rep r.relation
  rw [← hF, ← hR] at hS hK
  rw [← hF] at hT
  rw [← hR] at hL
  simp only [Realizability.Relation.dagger_mk, Realizability.Relation.comp_mk,
    Realizability.Relation.mk_le_mk] at hS hK hT hL
  obtain ⟨t, htB, ht⟩ := hT
  obtain ⟨s, hsB, hs⟩ := hS
  obtain ⟨l, hlB, hl⟩ := hL
  obtain ⟨k, hkB, hk⟩ := hK
  -- The extraction: from the name of `c`, a name `n` of some `d`, evidence `u` of `r(d) = y`
  -- and evidence `v` of `f(c) = y`.
  obtain ⟨eN, heN, eU, heU, eV, heV, spec⟩ : ∃ eN ∈ p.permitted, ∃ eU ∈ p.permitted,
      ∃ eV ∈ p.permitted, ∀ a c, C.realizes a c → ∃ n ∈ p.app eN a, ∃ d, D.realizes n d ∧
        ∃ y, (∃ u ∈ p.app eU a, R u (d, y)) ∧ ∃ v ∈ p.app eV a, F v (c, y) := by
    refine ⟨p.compose p.first (p.compose l (p.compose p.first (p.compose s t))), by permitted,
      p.compose p.second (p.compose l (p.compose p.first (p.compose s t))), by permitted,
      p.compose p.first t, by permitted, fun a c ha => ?_⟩
    obtain ⟨w₁, hw₁, y, a₁, b₁, rfl, ha₁, hb₁⟩ := ht a (c, c) ⟨rfl, ha⟩
    obtain ⟨w₂, hw₂, d, u₁, u₂, rfl, hu₁, -⟩ := hs _ (y, y) ⟨c, a₁, b₁, rfl, ha₁, hb₁⟩
    obtain ⟨w₃, hw₃, d', n, u₃, rfl, ⟨hdd, hn⟩, hu₃⟩ := hl u₁ (d, y) hu₁
    have hdd' : d = d' := hdd
    subst hdd'
    have h₃ : p.pair n u₃ ∈ p.app (p.compose l (p.compose p.first (p.compose s t))) a :=
      mem_compose (mem_compose (mem_compose hw₁ hw₂) (mem_first _ _)) hw₃
    exact ⟨n, mem_compose h₃ (mem_first _ _), d, hn, y,
      ⟨u₃, mem_compose h₃ (mem_second _ _), hu₃⟩, a₁, mem_compose hw₁ (mem_first _ _), ha₁⟩
  -- Unique-value comprehension: the realized value is unique.
  have hvalue : ∀ c, ∃! d, ∃ a, C.realizes a c ∧ ∃ n ∈ p.app eN a, D.realizes n d := by
    intro c
    obtain ⟨a, ha⟩ := C.inhabited c
    obtain ⟨n, hn, d, hnd, -⟩ := spec a c ha
    refine ⟨d, ⟨a, ha, n, hn, hnd⟩, ?_⟩
    rintro d' ⟨a', ha', n', hn', hnd'⟩
    obtain rfl := Assembly.IsPartitioned.unique_realizer c a a' ha ha'
    obtain rfl := Part.mem_unique hn hn'
    exact Assembly.IsModest.eq_of_realizes n d' d hnd' hnd
  have hvalue_eq : ∀ a c, C.realizes a c → ∀ n ∈ p.app eN a, ∀ d, D.realizes n d →
      uniqueChoice (hvalue c) = d :=
    fun a c ha n hn d hnd => uniqueChoice_eq (hvalue c) ⟨a, ha, n, hn, hnd⟩
  let g : C ⟶ D :=
    { toFun := fun c => uniqueChoice (hvalue c)
      tracked := ⟨eN, heN, fun a c ha => by
        obtain ⟨n, hn, d, hnd, -⟩ := spec a c ha
        refine ⟨n, hn, ?_⟩
        change D.realizes n (uniqueChoice (hvalue c))
        rw [hvalue_eq a c ha n hn d hnd]
        exact hnd⟩ }
  refine ⟨g, RealizabilityObject.Hom.eq_of_le ?_⟩
  change (Realizability.Relation.mk (Assembly.graphPred g)).comp r.relation ≤ f.relation
  rw [← hF, ← hR, Realizability.Relation.comp_mk, Realizability.Relation.mk_le_mk]
  refine ⟨p.compose k (p.fanout (p.compose eV p.first) (p.fanout (p.compose eU p.first)
    p.second)), by permitted, ?_⟩
  rintro _ ⟨c, y'⟩ ⟨d, a, u', rfl, ⟨hgd, ha⟩, hu'⟩
  obtain ⟨n, hn, d₀, hnd₀, y, ⟨u, hu, hu₀⟩, v, hv, hv₀⟩ := spec a c ha
  obtain rfl : d₀ = d := (hvalue_eq a c ha n hn d₀ hnd₀).symm.trans hgd
  obtain ⟨z, hz, hFz⟩ := hk (p.pair v (p.pair u u')) (c, y')
    ⟨y, v, p.pair u u', rfl, hv₀, d₀, u, u', rfl, hu₀, hu'⟩
  exact ⟨z, mem_compose (mem_fanout (mem_compose (mem_first _ _) hv)
    (mem_fanout (mem_compose (mem_first _ _) hu) (mem_second _ _))) hz, hFz⟩

/-! ## Modest targets -/

/-- The support assembly `P_ρ` is modest: a name realizes only itself. -/
instance perCover_isModest (ρ : PER A) : (perCover.{u, v} (p := p) ρ).IsModest where
  eq_of_realizes _ _ _ hx hy := ULift.ext (Subtype.ext (hx.symm.trans hy))

/-- In a nondegenerate algebra the Boolean assembly is modest. -/
instance bits_isModest [Nontrivial A] : (bits.{u, v} p).IsModest where
  eq_of_realizes _ _ _ hx hy :=
    ULift.ext (bit_injective (p := p) ((show _ = _ from hx).symm.trans hy))

example [Nontrivial A] : (streams.{u, v} p).IsModest := inferInstance

/-! ## Streams without external choice -/

namespace ChoiceFree

variable [Nontrivial A]

/-- The stream lift of Theorem 4.14: Lemma 4.6 through the modest stream object `2ᴺ ↠ Σ`. -/
theorem exists_stream_lift {V : Assembly.{u, max u v} p} [V.IsPartitioned]
    (f : Assembly.quotientObject V ⟶ sigmaObject.{u, v} p) :
    ∃ θ : V ⟶ streams.{u, v} p, Assembly.quotientMap θ ≫ presentStream p = f :=
  exists_modest_lift (presentStream p) f

/-- On a partitioned assembly, every Σ-classified subobject is the classifier of a stream
family on the assembly itself, lifted through the modest stream object. -/
theorem exists_stream_of_semidecidable {V : Assembly.{u, max u v} p} [V.IsPartitioned]
    (P : Subobject (Assembly.quotientObject V)) (h : Semidecidable p P) :
    ∃ θ : V ⟶ streams.{u, v} p, streamClassifier θ = P := by
  obtain ⟨f, rfl⟩ := h
  obtain ⟨θ, hθ⟩ := exists_stream_lift f
  refine ⟨θ, ?_⟩
  change classifiedSubobject (Assembly.quotientMap θ ≫ streamObservation p) = _
  rw [← presentStream_arrow, ← Category.assoc, hθ]
  rfl

/-- Semidecidable subobjects of an assembly are exactly those presented by streams on its
canonical partitioned cover `{(x, n) : n ⊩ x}`. -/
theorem semidecidable_denoteRaw_iff {X : Assembly.{u, max u v} p} (Q : Predicate (A := A) X) :
    Semidecidable p (denoteRaw Q) ↔
      ∃ θ : Assembly.partitionedCover X ⟶ streams.{u, v} p, Presents θ Q := by
  have : IsRegularEpi (Assembly.quotientMap (Assembly.partitionedπ X)) := by
    change IsRegularEpi (Assembly.embedding.map (Assembly.partitionedπ X))
    infer_instance
  constructor
  · intro hQ
    obtain ⟨θ, hθ⟩ := exists_stream_of_semidecidable _ (semidecidable_pullback
      (Assembly.quotientMap (Assembly.partitionedπ X)) hQ)
    exact ⟨θ, presents_of_classifies hθ⟩
  · rintro ⟨θ, hθ⟩
    apply (semidecidable_iff_locally_stream _).mpr
    exact ⟨_, _, inferInstance, Assembly.quotientMap θ, hθ.classifies⟩

end ChoiceFree

end EffectiveDomainTheory.Relative
