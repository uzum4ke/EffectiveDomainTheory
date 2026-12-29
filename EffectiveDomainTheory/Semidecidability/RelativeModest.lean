import EffectiveDomainTheory.Semidecidability.RelativeDominance

/-!
# Modest objects, PER presentations and finite-hit classification (§4 and §24)

* `PER`: partial equivalence relations on the ambient algebra `A`. Each one has a modest
  assembly `perAssembly ρ`, written `X_ρ`, and a canonical partitioned cover
  `perCover ρ ↠ X_ρ`, written `P_ρ`, carried by the names `|ρ|`.
* Proposition 4.8. `modest_iso_perAssembly`: every modest assembly is isomorphic to the
  assembly of its kernel PER. `perMap`: a map `X_ρ → X_τ` is represented by an extensional
  tracker `b ∈ B` (`perMap_surjective`). Two trackers represent the same map exactly when
  they are `τ`-equivalent on `|ρ|` (`perMap_eq_iff`). In `RT(B, A)` this holds through the
  full embedding.
* Lemma 4.9. `IsModest.product`, `IsModest.exponential` and `IsModest.of_mono`, with their
  versions for objects of `RT(B, A)`. `functionPER` is the manuscript's function PER, and
  `kernelPER_exponential` identifies it with the kernel PER of the exponential.
* Theorem 4.14. `finiteHitClassification`: maps `X_ρ → Σ` correspond to tracked streams on
  `P_ρ` with `ρ`-invariant support, modulo equality of supports.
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

/-! ## Realizability predicates: pullback and image -/

theorem denoteRaw_pullback {X Y : Assembly.{u, max u v} p} (f : X ⟶ Y)
    (Q : Predicate (A := A) Y) :
    (Subobject.pullback (Assembly.quotientMap f)).obj (denoteRaw Q) =
      denoteRaw (fun c x => Q c (f x)) := by
  rw [denoteRaw, ← classifiedSubobject_comp, truthFunction_precomp]
  rfl

theorem denoteRaw_meet_realizes {X : Assembly.{u, max u v} p} (Q : Predicate (A := A) X) :
    denoteRaw (meet p X.realizes Q) = denoteRaw Q :=
  denote_normalize (LogicalPredicates.mk Q)

theorem denoteRaw_exists {X Y : Assembly.{u, max u v} p} (f : X ⟶ Y)
    (Q : Predicate (A := A) X) (hQ : Entails p Q X.realizes) :
    (Subobject.«exists» (Assembly.quotientMap f)).obj (denoteRaw Q) =
      denoteRaw (existsAlong f Q) :=
  (contextDenote_exists f ⟨LogicalPredicates.mk Q, hQ⟩).symm

/-! ## Modest assemblies -/

/-- An assembly is modest when distinct elements have disjoint sets of names. -/
class _root_.EffectiveTopos.Assembly.IsModest (X : Assembly.{u, v} p) : Prop where
  eq_of_realizes : ∀ a x y, X.realizes a x → X.realizes a y → x = y

/-- An object of `RT(B, A)` is modest when it is isomorphic to an embedded modest assembly. -/
def IsModestObject (Y : RealizabilityObject.{u, max u v} p) : Prop :=
  ∃ X : Assembly.{u, max u v} p, X.IsModest ∧ Nonempty (Assembly.quotientObject X ≅ Y)

theorem IsModestObject.of_iso {Y Z : RealizabilityObject.{u, max u v} p} (h : IsModestObject Y)
    (e : Y ≅ Z) : IsModestObject Z := by
  obtain ⟨X, hX, ⟨f⟩⟩ := h
  exact ⟨X, hX, ⟨f ≪≫ e⟩⟩

/-! ## Partial equivalence relations -/

variable (p) in
/-- A partial equivalence relation on the ambient names. -/
structure PER (A : Type u) where
  rel : A → A → Prop
  symm : ∀ {a b}, rel a b → rel b a
  trans : ∀ {a b c}, rel a b → rel b c → rel a c

namespace PER

variable (ρ : PER A)

/-- The valid names `|ρ| = {a | ρ(a, a)}`. -/
def support : Set A := {a | ρ.rel a a}

theorem left_mem {a b : A} (h : ρ.rel a b) : a ∈ ρ.support := ρ.trans h (ρ.symm h)

theorem right_mem {a b : A} (h : ρ.rel a b) : b ∈ ρ.support := ρ.trans (ρ.symm h) h

instance setoid : Setoid ρ.support where
  r a b := ρ.rel a b
  iseqv := ⟨fun a => a.property, ρ.symm, ρ.trans⟩

end PER

/-- `X_ρ`: the classes of `ρ`, named by their members. -/
abbrev perAssembly (ρ : PER A) : Assembly.{u, max u v} p where
  Carrier := ULift.{v} (Quotient ρ.setoid)
  realizes a x := ∃ h : a ∈ ρ.support, Quotient.mk _ ⟨a, h⟩ = x.down
  inhabited x := by
    obtain ⟨⟨a, h⟩, hx⟩ := Quotient.exists_rep x.down
    exact ⟨a, h, hx⟩

theorem perAssembly_realizes_iff (ρ : PER A) (a b : A) (hb : b ∈ ρ.support) :
    (perAssembly.{u, v} (p := p) ρ).realizes a (ULift.up (Quotient.mk _ ⟨b, hb⟩)) ↔
      ρ.rel a b := by
  constructor
  · rintro ⟨ha, h⟩
    exact Quotient.exact h
  · intro h
    exact ⟨ρ.left_mem h, Quotient.sound h⟩

instance (ρ : PER A) : Assembly.IsModest (perAssembly.{u, v} (p := p) ρ) where
  eq_of_realizes := by
    rintro a ⟨x⟩ ⟨y⟩ ⟨ha, rfl⟩ ⟨ha', rfl⟩
    rfl

/-- `P_ρ`: the partitioned assembly of valid names. -/
abbrev perCover (ρ : PER A) : Assembly.{u, max u v} p where
  Carrier := ULift.{v} ρ.support
  realizes a x := a = x.down.val
  inhabited _ := ⟨_, rfl⟩

instance (ρ : PER A) : Assembly.IsPartitioned (perCover.{u, v} (p := p) ρ) where
  unique_realizer _ _ _ h k := h.trans k.symm

/-- The canonical cover `P_ρ ↠ X_ρ`. -/
def perQuotient (ρ : PER A) : perCover.{u, v} (p := p) ρ ⟶ perAssembly ρ where
  toFun a := ULift.up (Quotient.mk _ a.down)
  tracked := ⟨p.identity, RelativePCA.identity_mem, by
    rintro _ a rfl
    exact ⟨_, by simp, a.down.property, rfl⟩⟩

theorem perQuotient_cover (ρ : PER A) : Assembly.Cover (perQuotient.{u, v} (p := p) ρ) := by
  refine ⟨p.identity, RelativePCA.identity_mem, ?_⟩
  rintro b ⟨x⟩ ⟨hb, rfl⟩
  exact ⟨ULift.up ⟨b, hb⟩, b, rfl, by simp, rfl⟩

instance (ρ : PER A) : IsRegularEpi (perQuotient.{u, v} (p := p) ρ) :=
  Assembly.isRegularEpi_of_cover _ (perQuotient_cover ρ)

instance (ρ : PER A) : IsRegularEpi (Assembly.quotientMap (perQuotient.{u, v} (p := p) ρ)) := by
  change IsRegularEpi (Assembly.embedding.map _)
  infer_instance

theorem perQuotient_eq_iff (ρ : PER A) (a b : perCover.{u, v} (p := p) ρ) :
    perQuotient ρ a = perQuotient ρ b ↔ ρ.rel a.down.val b.down.val := by
  constructor
  · intro h
    exact Quotient.exact (congrArg ULift.down h)
  · intro h
    exact congrArg ULift.up (Quotient.sound h)

/-! ## Proposition 4.8 -/

/-- The kernel PER of an assembly: two names denote the same element. -/
def kernelPER (X : Assembly.{u, v} p) [X.IsModest] : PER A where
  rel a b := ∃ x, X.realizes a x ∧ X.realizes b x
  symm := fun ⟨x, ha, hb⟩ => ⟨x, hb, ha⟩
  trans := fun ⟨x, ha, hb⟩ ⟨_, hb', hc⟩ => by
    obtain rfl := Assembly.IsModest.eq_of_realizes _ _ _ hb hb'
    exact ⟨x, ha, hc⟩

/-- **Proposition 4.8**, objects: a modest assembly is isomorphic to its PER quotient. -/
def modest_iso_perAssembly (X : Assembly.{u, max u v} p) [X.IsModest] :
    X ≅ perAssembly.{u, v} (kernelPER X) where
  hom :=
    { toFun := fun x => ULift.up (Quotient.mk _ ⟨(X.inhabited x).choose,
        x, (X.inhabited x).choose_spec, (X.inhabited x).choose_spec⟩)
      tracked := ⟨p.identity, RelativePCA.identity_mem, fun a x ha =>
        ⟨a, by simp, ⟨x, ha, ha⟩, Quotient.sound
          (⟨x, ha, (X.inhabited x).choose_spec⟩ : (kernelPER X).rel a _)⟩⟩ }
  inv :=
    { toFun := fun c => Quotient.lift (fun a : (kernelPER X).support => a.property.choose)
        (fun a b h => by
          obtain ⟨x, ha, hb⟩ := h
          exact (Assembly.IsModest.eq_of_realizes _ _ _ a.property.choose_spec.1 ha).trans
            (Assembly.IsModest.eq_of_realizes _ _ _ hb b.property.choose_spec.1)) c.down
      tracked := ⟨p.identity, RelativePCA.identity_mem, by
        rintro a ⟨c⟩ ⟨ha, rfl⟩
        exact ⟨a, by simp, (⟨a, ha⟩ : (kernelPER X).support).property.choose_spec.1⟩⟩ }
  hom_inv_id := by
    apply Assembly.Hom.ext
    intro x
    have hprf : (kernelPER X).rel (X.inhabited x).choose (X.inhabited x).choose :=
      ⟨x, (X.inhabited x).choose_spec, (X.inhabited x).choose_spec⟩
    exact Assembly.IsModest.eq_of_realizes _ _ _ hprf.choose_spec.1 (X.inhabited x).choose_spec
  inv_hom_id := by
    apply Assembly.Hom.ext
    rintro ⟨c⟩
    induction c using Quotient.inductionOn with
    | h a =>
      exact congrArg ULift.up (Quotient.sound (show (kernelPER X).rel _ _ from
        ⟨_, (X.inhabited _).choose_spec, a.property.choose_spec.1⟩))

variable (p) in
/-- An extensional tracker from `ρ` to `τ`: a permitted `b ∈ B`, defined on `|ρ|`, sending
`ρ`-equivalent names to `τ`-equivalent values. -/
def PER.Tracker (ρ τ : PER A) (b : A) : Prop :=
  b ∈ p.permitted ∧ ∀ a a', ρ.rel a a' → ∃ c c', c ∈ p.app b a ∧ c' ∈ p.app b a' ∧ τ.rel c c'

namespace PER

variable {ρ τ : PER A} {b : A}

/-- The value of an extensional tracker at a valid name. -/
def trackerValue (h : PER.Tracker p ρ τ b) (a : ρ.support) : τ.support :=
  ⟨(h.2 a a a.property).choose, τ.left_mem (h.2 a a a.property).choose_spec.choose_spec.2.2⟩

theorem trackerValue_mem (h : PER.Tracker p ρ τ b) (a : ρ.support) :
    (trackerValue h a).val ∈ p.app b a.val :=
  (h.2 a a a.property).choose_spec.choose_spec.1

theorem trackerValue_rel (h : PER.Tracker p ρ τ b) {a a' : ρ.support} (r : ρ.rel a a') :
    τ.rel (trackerValue h a) (trackerValue h a') := by
  obtain ⟨c, c', hc, hc', hcc⟩ := h.2 a a' r
  rw [Part.mem_unique (trackerValue_mem h a) hc, Part.mem_unique (trackerValue_mem h a') hc']
  exact hcc

end PER

/-- **Proposition 4.8**, maps: the map `X_ρ → X_τ` represented by an extensional tracker. -/
def perMap (ρ τ : PER A) (b : A) (h : PER.Tracker p ρ τ b) :
    perAssembly.{u, v} (p := p) ρ ⟶ perAssembly τ where
  toFun x := ULift.up (Quotient.map (PER.trackerValue h) (fun _ _ r => PER.trackerValue_rel h r)
    x.down)
  tracked := ⟨b, h.1, by
    rintro a ⟨x⟩ ⟨ha, rfl⟩
    exact ⟨_, PER.trackerValue_mem h ⟨a, ha⟩, (PER.trackerValue h ⟨a, ha⟩).property, rfl⟩⟩

theorem perMap_mk (ρ τ : PER A) (b : A) (h : PER.Tracker p ρ τ b) (a : ρ.support) :
    perMap.{u, v} ρ τ b h (ULift.up (Quotient.mk _ a)) =
      ULift.up (Quotient.mk _ (PER.trackerValue h a)) := rfl

/-- Every map of PER assemblies is represented by an extensional tracker. -/
theorem perMap_surjective {ρ τ : PER A} (f : perAssembly.{u, v} (p := p) ρ ⟶ perAssembly τ) :
    ∃ b, ∃ h : PER.Tracker p ρ τ b, perMap ρ τ b h = f := by
  obtain ⟨r, hrB, hr⟩ := f.tracked
  have track : PER.Tracker p ρ τ r := by
    refine ⟨hrB, fun a a' haa => ?_⟩
    have hx := (perAssembly_realizes_iff.{u, v} (p := p) ρ a a (ρ.left_mem haa)).mpr
      (ρ.left_mem haa)
    have hx' := (perAssembly_realizes_iff.{u, v} (p := p) ρ a' a (ρ.left_mem haa)).mpr
      (ρ.symm haa)
    obtain ⟨c, hc, hcs, e⟩ := hr a _ hx
    obtain ⟨c', hc', hcs', e'⟩ := hr a' _ hx'
    exact ⟨c, c', hc, hc', Quotient.exact (e.trans e'.symm)⟩
  refine ⟨r, track, Assembly.Hom.ext ?_⟩
  rintro ⟨x⟩
  induction x using Quotient.inductionOn with
  | h a =>
    obtain ⟨c, hc, hcs, e⟩ := hr a.val (ULift.up (Quotient.mk _ a)) ⟨a.property, rfl⟩
    have hv : PER.trackerValue track a = ⟨c, hcs⟩ :=
      Subtype.ext (Part.mem_unique (PER.trackerValue_mem track a) hc)
    apply ULift.ext
    change Quotient.mk _ (PER.trackerValue track a) = _
    rw [hv]
    exact e

/-- Two trackers represent the same map exactly when they are `τ`-equivalent on `|ρ|`. -/
theorem perMap_eq_iff {ρ τ : PER A} {b c : A} (hb : PER.Tracker p ρ τ b)
    (hc : PER.Tracker p ρ τ c) :
    perMap.{u, v} ρ τ b hb = perMap ρ τ c hc ↔
      ∀ a ∈ ρ.support, ∃ d d', d ∈ p.app b a ∧ d' ∈ p.app c a ∧ τ.rel d d' := by
  constructor
  · intro h a ha
    have := congrArg (fun f => (f (ULift.up (Quotient.mk _ ⟨a, ha⟩))).down) h
    exact ⟨_, _, PER.trackerValue_mem hb ⟨a, ha⟩, PER.trackerValue_mem hc ⟨a, ha⟩,
      Quotient.exact this⟩
  · intro h
    apply Assembly.Hom.ext
    rintro ⟨x⟩
    induction x using Quotient.inductionOn with
    | h a =>
      obtain ⟨d, d', hd, hd', hdd⟩ := h a a.property
      apply ULift.ext
      change Quotient.mk _ (PER.trackerValue hb a) = Quotient.mk _ (PER.trackerValue hc a)
      refine Quotient.sound ?_
      change τ.rel _ _
      rw [Part.mem_unique (PER.trackerValue_mem hb a) hd,
        Part.mem_unique (PER.trackerValue_mem hc a) hd']
      exact hdd

/-- In `RT(B, A)` the maps `X_ρ → X_τ` are the tracker classes: the embedding is full and
faithful. -/
theorem perMap_quotient_surjective {ρ τ : PER A}
    (f : Assembly.quotientObject (perAssembly.{u, v} (p := p) ρ) ⟶
      Assembly.quotientObject (perAssembly τ)) :
    ∃ b, ∃ h : PER.Tracker p ρ τ b, Assembly.quotientMap (perMap ρ τ b h) = f := by
  obtain ⟨g, rfl⟩ := Assembly.embedding_full f
  obtain ⟨b, h, rfl⟩ := perMap_surjective g
  exact ⟨b, h, rfl⟩

/-! ## Lemma 4.9 -/

instance Assembly.IsModest.product (X Y : Assembly.{u, v} p) [X.IsModest] [Y.IsModest] :
    (Assembly.product X Y).IsModest where
  eq_of_realizes := by
    rintro _ ⟨x, y⟩ ⟨x', y'⟩ ⟨a, b, rfl, ha, hb⟩ ⟨a', b', he, ha', hb'⟩
    have h1 : a = a' := Part.some_injective
      ((p.first_pair a b).symm.trans (he ▸ p.first_pair a' b'))
    have h2 : b = b' := Part.some_injective
      ((p.second_pair a b).symm.trans (he ▸ p.second_pair a' b'))
    subst h1 h2
    exact Prod.ext (Assembly.IsModest.eq_of_realizes _ _ _ ha ha')
      (Assembly.IsModest.eq_of_realizes _ _ _ hb hb')

instance Assembly.IsModest.exponential (X Y : Assembly.{u, max u v} p) [Y.IsModest] :
    (Assembly.exponential X Y).IsModest where
  eq_of_realizes := by
    intro r f g hf hg
    apply Assembly.AmbientHom.ext
    intro x
    obtain ⟨a, ha⟩ := X.inhabited x
    obtain ⟨c, hc, hcf⟩ := hf a x ha
    obtain ⟨c', hc', hcg⟩ := hg a x ha
    rw [Part.mem_unique hc hc'] at hcf
    exact Assembly.IsModest.eq_of_realizes _ _ _ hcf hcg

theorem Assembly.IsModest.of_mono {X Y : Assembly.{u, v} p} (m : X ⟶ Y) [Mono m] [Y.IsModest] :
    X.IsModest where
  eq_of_realizes := by
    intro a x y hx hy
    obtain ⟨r, -, hr⟩ := m.tracked
    obtain ⟨c, hc, hcx⟩ := hr a x hx
    obtain ⟨c', hc', hcy⟩ := hr a y hy
    rw [Part.mem_unique hc hc'] at hcx
    exact (Assembly.mono_iff_injective m).mp inferInstance
      (Assembly.IsModest.eq_of_realizes _ _ _ hcx hcy)

/-- **Lemma 4.9**: finite products of modest objects are modest. -/
theorem IsModestObject.prod {Y Z : RealizabilityObject.{u, max u v} p} (hY : IsModestObject Y)
    (hZ : IsModestObject Z) : IsModestObject (product Y Z) := by
  obtain ⟨X, _, ⟨e⟩⟩ := hY
  obtain ⟨W, _, ⟨f⟩⟩ := hZ
  exact ⟨Assembly.product X W, inferInstance,
    ⟨Assembly.productComparisonIso X W ≪≫ MonoidalCategory.tensorIso e f⟩⟩

/-- **Lemma 4.9**: exponentials between modest objects are modest. -/
theorem IsModestObject.exponential {Y Z : RealizabilityObject.{u, max u v} p}
    (hY : IsModestObject Y) (hZ : IsModestObject Z) :
    IsModestObject ((CategoryTheory.ihom Y).obj Z) := by
  obtain ⟨X, _, ⟨e⟩⟩ := hY
  obtain ⟨W, _, ⟨f⟩⟩ := hZ
  exact ⟨Assembly.exponential X W, inferInstance, ⟨Assembly.embeddedExponentialIso X W ≪≫
    (CategoryTheory.ihom _).mapIso f ≪≫ (MonoidalClosed.internalHom.mapIso e.symm.op).app Z⟩⟩

/-- **Lemma 4.9**: subobjects of modest objects are modest. -/
theorem IsModestObject.of_mono {U Y : RealizabilityObject.{u, max u v} p} (m : U ⟶ Y) [Mono m]
    (hY : IsModestObject Y) : IsModestObject U := by
  obtain ⟨X, _, ⟨e⟩⟩ := hY
  obtain ⟨C, i, c, hc⟩ := exists_assembly_subobject (m ≫ e.inv)
  have : Mono (Assembly.quotientMap c) := by rw [← hc]; infer_instance
  have : Mono c := Assembly.embedding.mono_of_mono_map this
  exact ⟨C, Assembly.IsModest.of_mono c, ⟨i⟩⟩

/-- The function PER of Lemma 4.9. Its support consists of names defined and `τ`-valid on
`|ρ|` that respect `ρ`. Two names are related when they agree up to `τ` on every valid
input. -/
def functionPER (ρ τ : PER A) : PER A where
  rel a a' := (∀ x x', ρ.rel x x' → ∃ c c', c ∈ p.app a x ∧ c' ∈ p.app a x' ∧ τ.rel c c') ∧
    (∀ x x', ρ.rel x x' → ∃ c c', c ∈ p.app a' x ∧ c' ∈ p.app a' x' ∧ τ.rel c c') ∧
    ∀ x ∈ ρ.support, ∃ c c', c ∈ p.app a x ∧ c' ∈ p.app a' x ∧ τ.rel c c'
  symm := fun ⟨h, h', e⟩ => ⟨h', h, fun x hx => by
    obtain ⟨c, c', hc, hc', r⟩ := e x hx
    exact ⟨c', c, hc', hc, τ.symm r⟩⟩
  trans := fun ⟨h, _, e⟩ ⟨_, h'', e'⟩ => ⟨h, h'', fun x hx => by
    obtain ⟨c, c', hc, hc', r⟩ := e x hx
    obtain ⟨d, d', hd, hd', r'⟩ := e' x hx
    rw [Part.mem_unique hc' hd] at r
    exact ⟨c, d', hc, hd', τ.trans r r'⟩⟩

/-! ## Theorem 4.14: finite-hit classification -/

section Classification

variable (ρ : PER A)

/-- A family of streams on `P_ρ` whose hit support is invariant under `ρ`. Equivalent names
need not have the same stream, nor the same first-hit stage. -/
def SupportInvariant (θ : perCover.{u, v} (p := p) ρ ⟶ streams.{u, v} p) : Prop :=
  ∀ a b : perCover.{u, v} (p := p) ρ, ρ.rel a.down.val b.down.val → a ∈ Hit θ → b ∈ Hit θ

variable {ρ}

theorem streamClassifier_eq_pred (θ : perCover.{u, v} (p := p) ρ ⟶ streams.{u, v} p)
    (Q : Predicate (A := A) (perAssembly.{u, v} (p := p) ρ))
    (h : streamClassifier θ = denoteRaw (fun c a => Q c (perQuotient ρ a))) (a : perCover ρ) :
    a ∈ Hit θ ↔ ∃ c, Q c (perQuotient ρ a) := by
  rw [streamClassifier_eq] at h
  constructor
  · rintro ⟨n, hn⟩
    obtain ⟨r, -, hr⟩ := (denoteRaw_le_iff _ _).mp h.le
    obtain ⟨c, -, hc⟩ := hr _ a ⟨a.down.val, numeral p n, rfl, rfl, n, rfl, hn⟩
    exact ⟨c, hc⟩
  · rintro ⟨c, hc⟩
    obtain ⟨r, -, hr⟩ := (denoteRaw_le_iff _ _).mp h.ge
    obtain ⟨b, -, n, -, hn⟩ := hr _ a ⟨a.down.val, c, rfl, rfl, hc⟩
    exact ⟨n, hn⟩

/-- Saturation: an invariant hit support is the pullback of its own image in `X_ρ`. First-hit
search transports a hit across `ρ`-equivalent names; the output stage may differ. -/
theorem pullback_exists_streamClassifier {θ : perCover.{u, v} (p := p) ρ ⟶ streams.{u, v} p}
    (hθ : SupportInvariant ρ θ) :
    (Subobject.pullback (Assembly.quotientMap (perQuotient ρ))).obj
      ((Subobject.«exists» (Assembly.quotientMap (perQuotient ρ))).obj (streamClassifier θ)) =
      streamClassifier θ := by
  rw [streamClassifier_eq, ← denoteRaw_meet_realizes, denoteRaw_exists _ _ (meet_left p _ _),
    denoteRaw_pullback, denoteRaw_meet_realizes]
  apply le_antisymm
  · apply (denoteRaw_le_iff _ _).mpr
    obtain ⟨t, htB, ht⟩ := stream_family_name θ
    refine ⟨coverSearchCode p t, coverSearchCode_mem htB, ?_⟩
    rintro _ b ⟨_, c, rfl, rfl, a, hab, _, _, rfl, rfl, n, rfl, hn⟩
    have hit := hθ a b ((perQuotient_eq_iff ρ a b).mp hab) ⟨n, hn⟩
    obtain ⟨d, hd, hds⟩ := ht _ b rfl
    exact ⟨_, app_coverSearchCode hd hds hit, _, rfl, Nat.find_spec hit⟩
  · apply (denoteRaw_le_iff _ _).mpr
    refine ⟨p.identity, RelativePCA.identity_mem, ?_⟩
    rintro _ b ⟨_, c, rfl, rfl, hc⟩
    exact ⟨_, by simp, b, rfl, _, c, rfl, rfl, hc⟩

/-- Theorem 4.14: every map `X_ρ → Σ` is presented by an invariant stream family on `P_ρ`. -/
theorem exists_stream_of_map (f : Assembly.quotientObject (perAssembly.{u, v} (p := p) ρ) ⟶
    sigmaObject.{u, v} p) :
    ∃ θ : perCover.{u, v} (p := p) ρ ⟶ streams.{u, v} p, SupportInvariant ρ θ ∧
      Assembly.quotientMap θ ≫ presentStream p = Assembly.quotientMap (perQuotient ρ) ≫ f := by
  obtain ⟨g, hg⟩ := exists_lift_of_partitioned (presentStream p)
    (Assembly.quotientMap (perQuotient ρ) ≫ f)
  obtain ⟨θ, hθ⟩ := Assembly.embedding_full g
  have hθ' : Assembly.quotientMap θ = g := hθ
  refine ⟨θ, ?_, hθ'.symm ▸ hg⟩
  obtain ⟨Q, hQ, hS⟩ := rawPresentation (classifiedSubobject (f ≫ (sigmaTruth p).arrow))
  have hcl : streamClassifier θ = denoteRaw (fun c a => Q c (perQuotient ρ a)) := by
    have hS' : denoteRaw Q = classifiedSubobject (f ≫ (sigmaTruth p).arrow) := hS
    rw [← denoteRaw_pullback, hS', ← classifiedSubobject_comp, streamClassifier,
      ← presentStream_arrow, ← Category.assoc, hθ', hg, Category.assoc]
  intro a b hab ha
  have hq : perQuotient ρ a = perQuotient ρ b := (perQuotient_eq_iff ρ a b).mpr hab
  rw [streamClassifier_eq_pred θ Q hcl] at ha ⊢
  rwa [← hq]

/-- Theorem 4.14: an invariant stream family descends to a map `X_ρ → Σ`. -/
theorem exists_map_of_stream {θ : perCover.{u, v} (p := p) ρ ⟶ streams.{u, v} p}
    (hθ : SupportInvariant ρ θ) :
    ∃ f : Assembly.quotientObject (perAssembly.{u, v} (p := p) ρ) ⟶ sigmaObject.{u, v} p,
      Assembly.quotientMap (perQuotient ρ) ≫ f = Assembly.quotientMap θ ≫ presentStream p := by
  let q := Assembly.quotientMap (perQuotient.{u, v} (p := p) ρ)
  let S := (Subobject.«exists» q).obj (streamClassifier θ)
  have hS : Semidecidable p S := by
    apply semidecidable_of_cover q
    rw [pullback_exists_streamClassifier hθ]
    exact streamClassifier_semidecidable θ
  obtain ⟨f, hf⟩ := (admissible_iff_factor _ _ _).mp hS
  refine ⟨f, (cancel_mono (sigmaTruth p).arrow).mp ?_⟩
  apply truthRepresentation.homEquiv.injective
  change classifiedSubobject _ = classifiedSubobject _
  rw [Category.assoc, Category.assoc, presentStream_arrow, hf, classifiedSubobject_comp]
  change (Subobject.pullback q).obj (truthRepresentation.homEquiv
    (truthRepresentation.homEquiv.symm S)) = _
  rw [Equiv.apply_symm_apply, pullback_exists_streamClassifier hθ]

/-- Theorem 4.14: descended maps are equal exactly when the supports are equal. -/
theorem map_eq_iff_hit_eq {θ η : perCover.{u, v} (p := p) ρ ⟶ streams.{u, v} p}
    {f g : Assembly.quotientObject (perAssembly.{u, v} (p := p) ρ) ⟶ sigmaObject.{u, v} p}
    (hf : Assembly.quotientMap (perQuotient ρ) ≫ f = Assembly.quotientMap θ ≫ presentStream p)
    (hg : Assembly.quotientMap (perQuotient ρ) ≫ g = Assembly.quotientMap η ≫ presentStream p) :
    f = g ↔ Hit θ = Hit η := by
  rw [← streamClassifier_eq_iff]
  constructor
  · rintro rfl
    change classifiedSubobject _ = classifiedSubobject _
    rw [← presentStream_arrow, ← Category.assoc, ← hf, ← Category.assoc, hg]
  · intro h
    apply (cancel_epi (Assembly.quotientMap (perQuotient.{u, v} (p := p) ρ))).mp
    rw [hf, hg]
    apply (cancel_mono (sigmaTruth p).arrow).mp
    apply truthRepresentation.homEquiv.injective
    change classifiedSubobject _ = classifiedSubobject _
    simpa only [Category.assoc, presentStream_arrow] using h

variable (ρ) in
/-- Invariant stream families, identified when their supports agree. -/
def invariantStreamSetoid : Setoid {θ : perCover.{u, v} (p := p) ρ ⟶ streams.{u, v} p //
    SupportInvariant ρ θ} where
  r θ η := Hit θ.val = Hit η.val
  iseqv := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩

variable (ρ) in
/-- **Theorem 4.14** (finite-hit classification). Maps `X_ρ → Σ` correspond to tracked streams
on `P_ρ` with `ρ`-invariant hit support, modulo equality of supports. A map corresponds to a
stream presenting it: `θ ≫ e = q ≫ f`. -/
def finiteHitClassification :
    (Assembly.quotientObject (perAssembly.{u, v} (p := p) ρ) ⟶ sigmaObject.{u, v} p) ≃
      Quotient (invariantStreamSetoid.{u, v} (p := p) ρ) where
  toFun f := Quotient.mk _ ⟨(exists_stream_of_map f).choose,
    (exists_stream_of_map f).choose_spec.1⟩
  invFun := Quotient.lift (fun θ => (exists_map_of_stream θ.property).choose) (fun θ η h =>
    (map_eq_iff_hit_eq (exists_map_of_stream θ.property).choose_spec
      (exists_map_of_stream η.property).choose_spec).mpr h)
  left_inv f := by
    change (exists_map_of_stream (exists_stream_of_map f).choose_spec.1).choose = f
    exact (map_eq_iff_hit_eq
      (exists_map_of_stream (exists_stream_of_map f).choose_spec.1).choose_spec
      (exists_stream_of_map f).choose_spec.2.symm).mpr rfl
  right_inv := by
    rintro ⟨θ⟩
    apply Quotient.sound
    change Hit _ = Hit θ.val
    have h := (exists_map_of_stream θ.property).choose_spec
    exact (map_eq_iff_hit_eq
      (exists_stream_of_map (exists_map_of_stream θ.property).choose).choose_spec.2.symm h).mp rfl

theorem finiteHitClassification_spec (f : Assembly.quotientObject
    (perAssembly.{u, v} (p := p) ρ) ⟶ sigmaObject.{u, v} p)
    (θ : perCover.{u, v} (p := p) ρ ⟶ streams.{u, v} p) (hθ : SupportInvariant ρ θ)
    (h : Assembly.quotientMap θ ≫ presentStream p = Assembly.quotientMap (perQuotient ρ) ≫ f) :
    finiteHitClassification ρ f = Quotient.mk _ ⟨θ, hθ⟩ := by
  apply Quotient.sound
  exact (map_eq_iff_hit_eq (exists_stream_of_map f).choose_spec.2.symm h.symm).mp rfl

end Classification

end EffectiveDomainTheory.Relative
