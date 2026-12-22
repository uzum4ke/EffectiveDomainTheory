import EffectiveDomainTheory.RelativeModest

/-!
# Finite-hit name presentations of Σ (Lemma 24.1)

* `sigmaAssembly`: the quotient `S` of total-stream names modulo equality of hit support. Its
  carrier is the hit truth value of a stream. A name is any name of a stream with that hit
  value.
* `sigmaIso : Σ ≅ S`. The classifier `e : 2ᴺ ↠ Σ` factors through the regular epi
  `2ᴺ ↠ S`, followed by a mono `S ↣ Ω` (`sigmaObservation_mono`).
* Nondegenerate case: if `A` has two distinct elements, the Boolean combinators are
  distinct (`bit_injective`). Then `S` is modest (`sigmaAssembly_modest`), so Σ is a modest
  object (`sigma_modest`). Its PER relates two stream names with the same hit support
  (`sigma_kernelPER_iff`).
* One-element case, an extension: Lemma 24.1 has no such case, which comes from Lemma 5.7 of the
  earlier manuscript, *Synthetic Algorithmic Information and Randomness*. `unitPCA` is the
  one-element PCA. Over a subsingleton algebra every function of assemblies is tracked
  (`tracked_of_subsingleton`). Modest objects are subterminal (`IsModestObject.subterminal`), and
  `Σ ≅ 2` (`sigmaIsoBits`).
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

variable {A : Type u} {p : RelativePCA A}

/-- In a nondegenerate algebra the two Boolean combinators are distinct: they select opposite
projections. -/
theorem bit_injective [Nontrivial A] : Function.Injective (bit p) := by
  intro b c hbc
  obtain ⟨x, y, hxy⟩ := exists_pair_ne A
  have h1 := app₂_bit p b x y
  have h2 := app₂_bit p c x y
  rw [hbc, h2] at h1
  have := Part.some_injective h1
  cases b <;> cases c <;> simp_all [eq_comm]

variable (p) in
/-- The constantly false stream; its name `K (K I)` is permitted. -/
def falseStream : streams.{u, v} p :=
  mkStream (fun _ => false) ⟨p.kApply (bit p false), fun _ => by simp [p.app_kApply]⟩

theorem falseStream_permitted :
    ∃ b ∈ p.permitted, (streams.{u, v} p).realizes b (falseStream p) :=
  ⟨p.kApply (bit p false), RelativePCA.kApply_mem (bit_mem p false),
    (streams_realizes_iff _ _).mpr fun n => by
      rw [show streamBits p (falseStream.{u, v} p) n = false from rfl]
      simp [p.app_kApply]⟩

variable (p) in
/-- `S`: stream names modulo equality of hit support. -/
abbrev sigmaAssembly : Assembly.{u, max u v} p where
  Carrier := ULift.{max u v} Prop
  realizes a P := ∃ s : streams.{u, v} p, (streams p).realizes a s ∧
    ((∃ n, streamBits p s n = true) ↔ P.down)
  inhabited P := by
    by_cases h : P.down
    · obtain ⟨b, -, hb⟩ := trueStream_permitted (p := p)
      exact ⟨b, trueStream p, hb, iff_of_true ⟨0, rfl⟩ h⟩
    · obtain ⟨b, -, hb⟩ := falseStream_permitted (p := p)
      exact ⟨b, falseStream p, hb, iff_of_false (fun ⟨_, hn⟩ => Bool.false_ne_true hn) h⟩

variable (p) in
/-- The hit value of a stream. -/
def statusMap : streams.{u, v} p ⟶ sigmaAssembly.{u, v} p where
  toFun s := ULift.up (∃ n, streamBits p s n = true)
  tracked := ⟨p.identity, RelativePCA.identity_mem, fun a s ha =>
    ⟨a, by simp, s, ha, Iff.rfl⟩⟩

theorem statusMap_cover : Assembly.Cover (statusMap.{u, v} p) := by
  refine ⟨p.identity, RelativePCA.identity_mem, ?_⟩
  rintro b P ⟨s, hs, hiff⟩
  exact ⟨s, b, ULift.ext (propext hiff), by simp, hs⟩

instance : IsRegularEpi (Assembly.quotientMap (statusMap.{u, v} p)) := by
  have : IsRegularEpi (statusMap.{u, v} p) := Assembly.isRegularEpi_of_cover _ statusMap_cover
  change IsRegularEpi (Assembly.embedding.map _)
  infer_instance

variable (p) in
/-- The truth value of a hit value: every name realizes a true one. -/
def sigmaObservation : Assembly.quotientObject (sigmaAssembly.{u, v} p) ⟶ truthValues.{u, v} p :=
  truthFunction fun P => ULift.up {_a | P.down}

variable (p) in
/-- `λ a. ⟨λ d. search a, I⟩`: the truth equality between a hit value and the hit numerals.
The search is delayed, so the pair is defined even for a stream with no hit. -/
def statusTruthCode : A :=
  p.abstract (0 : Fin 2) (fun _ => p.k)
    (Term.pair p.toPartialCombinatoryAlgebra
      (p.abstractTerm 1 (.app (.atom (searchCode p)) (.var 0))) (.atom p.identity))

theorem statusTruthCode_mem : statusTruthCode p ∈ p.permitted :=
  RelativePCA.abstract_mem _ (fun _ => p.k_mem) (RelativePCA.AtomsIn.pair
    (RelativePCA_abstractTerm_atoms p _ ⟨searchCode_mem p, trivial⟩) RelativePCA.identity_mem)

theorem status_observation :
    Assembly.quotientMap (statusMap.{u, v} p) ≫ sigmaObservation p = streamObservation p := by
  rw [sigmaObservation, truthFunction_precomp]
  apply (truthFunction_eq_iff _ _).mpr
  refine ⟨statusTruthCode p, statusTruthCode_mem, fun a s ha => ?_⟩
  have hs := (streams_realizes_iff a s).mp ha
  refine ⟨_, by simp [statusTruthCode, p.app_abstract, PartialCombinatoryAlgebra.evaluate]; rfl,
    p.abstract 1 (Function.update (fun _ => p.k) 0 a) (.app (.atom (searchCode p)) (.var 0)),
    p.identity, rfl, ?_, ?_⟩
  · intro b hb
    refine ⟨numeral p (Nat.find hb), ?_, _, rfl, Nat.find_spec hb⟩
    simp [p.app_abstract, PartialCombinatoryAlgebra.evaluate, search_spec p hs hb]
  · rintro b ⟨n, rfl, hn⟩
    exact ⟨numeral p n, by simp, n, hn⟩

instance sigmaObservation_mono : Mono (sigmaObservation.{u, v} p) := by
  constructor
  intro T g h hgh
  let C := assemblyPresentation T
  apply (cancel_epi C.quotient).mp
  obtain ⟨g', hg'⟩ := Assembly.embedding_full (C.quotient ≫ g)
  obtain ⟨h', hh'⟩ := Assembly.embedding_full (C.quotient ≫ h)
  have heq : truthFunction ((fun P => ULift.up {_a | P.down}) ∘ g') =
      truthFunction ((fun P : sigmaAssembly.{u, v} p => ULift.up {_a : A | P.down}) ∘ h') := by
    rw [← truthFunction_precomp, ← truthFunction_precomp, hg', hh', Category.assoc,
      Category.assoc]
    exact congrArg (C.quotient ≫ ·) hgh
  obtain ⟨r, -, hr⟩ := (truthFunction_eq_iff _ _).mp heq
  have : g' = h' := by
    apply Assembly.Hom.ext
    intro x
    obtain ⟨a, ha⟩ := C.base.inhabited x
    obtain ⟨b, -, f₁, f₂, rfl, hf₁, hf₂⟩ := hr a x ha
    apply ULift.ext
    apply propext
    constructor
    · intro hx
      obtain ⟨c, -, hc⟩ := hf₁ a hx
      exact hc
    · intro hx
      obtain ⟨c, -, hc⟩ := hf₂ a hx
      exact hc
  rw [← hg', ← hh', this]

/-- The canonical Rosolini object is the image `S ↣ Ω` of observation. -/
theorem sigmaTruth_eq_mk :
    sigmaTruth.{u, v} p = Subobject.mk (sigmaObservation.{u, v} p) := by
  have h := imageSubobject_strongEpi_comp (Assembly.quotientMap (statusMap.{u, v} p))
    (sigmaObservation p)
  simp only [status_observation] at h
  exact h

/-- `Σ ≅ S`. -/
def sigmaIso : sigmaObject.{u, v} p ≅ Assembly.quotientObject (sigmaAssembly.{u, v} p) :=
  Subobject.isoOfEq _ _ sigmaTruth_eq_mk ≪≫ Subobject.underlyingIso _

/-! ## The nondegenerate case -/

/-- **Lemma 24.1**, nondegenerate case: the names of `S` determine their hit value. -/
theorem sigmaAssembly_modest [Nontrivial A] : (sigmaAssembly.{u, v} p).IsModest where
  eq_of_realizes := by
    rintro a ⟨P⟩ ⟨Q⟩ ⟨s, hs, hP⟩ ⟨s', hs', hQ⟩
    have hss : ∀ n, streamBits p s n = streamBits p s' n := fun n => bit_injective
      (Part.some_injective (((streams_realizes_iff a s).mp hs n).symm.trans
        ((streams_realizes_iff a s').mp hs' n)))
    simp only [hss] at hP
    exact ULift.ext (propext (hP.symm.trans hQ))

/-- **Lemma 24.1**, nondegenerate case: Σ is modest. -/
theorem sigma_modest [Nontrivial A] : IsModestObject (sigmaObject.{u, v} p) :=
  ⟨sigmaAssembly p, sigmaAssembly_modest, ⟨sigmaIso.symm⟩⟩

/-- The PER of Σ: total-stream names, identified when their hit supports agree. -/
theorem sigma_kernelPER_iff [Nontrivial A] (a a' : A) :
    have := sigmaAssembly_modest (p := p)
    (kernelPER (sigmaAssembly.{u, v} p)).rel a a' ↔
      ∃ s s' : streams.{u, v} p, (streams p).realizes a s ∧ (streams p).realizes a' s' ∧
        ((∃ n, streamBits p s n = true) ↔ ∃ n, streamBits p s' n = true) := by
  constructor
  · rintro ⟨P, ⟨s, hs, hP⟩, ⟨s', hs', hP'⟩⟩
    exact ⟨s, s', hs, hs', hP.trans hP'.symm⟩
  · rintro ⟨s, s', hs, hs', h⟩
    exact ⟨ULift.up (∃ n, streamBits p s n = true), ⟨s, hs, Iff.rfl⟩, ⟨s', hs', h.symm⟩⟩

/-! ## The one-element algebra -/

/-- The one-element partial combinatory algebra. -/
def unitPCA : PartialCombinatoryAlgebra PUnit.{u + 1} where
  app _ _ := Part.some PUnit.unit
  k := PUnit.unit
  s := PUnit.unit
  k_total _ := trivial
  s_total₁ _ := trivial
  s_total₂ _ _ := ⟨trivial, trivial⟩
  k_rule _ _ := by simp
  s_rule _ _ _ := by simp

section Subsingleton

variable [Subsingleton A]

/-- Application is total in a one-element algebra, because `K a` is defined. -/
theorem app_dom_of_subsingleton (a b : A) : (p.app a b).Dom := by
  rw [Subsingleton.elim a p.k]
  exact p.k_total b

/-- Over a one-element algebra every function of assemblies is tracked by `K`. -/
theorem tracked_of_subsingleton {X Y : Assembly.{u, v} p} (f : X → Y) :
    Assembly.Tracks p.k f := by
  intro a x _
  obtain ⟨b, hb⟩ := Y.inhabited (f x)
  refine ⟨b, ?_, hb⟩
  obtain ⟨c, hc⟩ := Part.dom_iff_mem.mp (app_dom_of_subsingleton (p := p) p.k a)
  rwa [Subsingleton.elim b c]

/-- Every function of assemblies is a map. -/
def homOfSubsingleton {X Y : Assembly.{u, v} p} (f : X → Y) : X ⟶ Y where
  toFun := f
  tracked := ⟨p.k, p.k_mem, tracked_of_subsingleton f⟩

/-- A modest assembly over a one-element algebra has at most one element. -/
theorem subsingleton_of_modest (X : Assembly.{u, v} p) [X.IsModest] : Subsingleton X := by
  constructor
  intro x y
  obtain ⟨a, ha⟩ := X.inhabited x
  obtain ⟨b, hb⟩ := X.inhabited y
  rw [Subsingleton.elim a b] at ha
  exact Assembly.IsModest.eq_of_realizes _ _ _ ha hb

/-- The one-element case of the earlier Lemma 5.7 (an extension): modest objects are subterminal.
-/
theorem IsModestObject.subterminal {Y : RealizabilityObject.{u, max u v} p}
    (hY : IsModestObject Y) {T : RealizabilityObject.{u, max u v} p} (f g : T ⟶ Y) : f = g := by
  obtain ⟨X, hX, ⟨e⟩⟩ := hY
  have := subsingleton_of_modest X
  let C := assemblyPresentation T
  apply (cancel_epi C.quotient).mp
  apply (cancel_mono e.inv).mp
  obtain ⟨f', hf'⟩ := Assembly.embedding_full (C.quotient ≫ f ≫ e.inv)
  obtain ⟨g', hg'⟩ := Assembly.embedding_full (C.quotient ≫ g ≫ e.inv)
  have : f' = g' := Assembly.Hom.ext fun _ => Subsingleton.elim _ _
  simp only [Category.assoc]
  rw [← hf', ← hg', this]

/-- Over a one-element algebra the hit values are the two Booleans. -/
def sigmaAssemblyIsoBits : sigmaAssembly.{u, v} p ≅ bits.{u, v} p where
  hom := homOfSubsingleton fun P => ULift.up (@decide P.down (Classical.dec _))
  inv := homOfSubsingleton fun b => ULift.up (b.down = true)
  hom_inv_id := Assembly.Hom.ext fun P => ULift.ext (propext (by
    change (@decide P.down (Classical.dec _) = true) ↔ P.down
    simp))
  inv_hom_id := Assembly.Hom.ext fun b => ULift.ext (by
    change @decide (b.down = true) (Classical.dec _) = b.down
    cases b.down <;> simp)

/-- The one-element case of the earlier Lemma 5.7 (an extension): `Σ ≅ 2`, and `2 ≅ 1 + 1` by
`bitCoproduct`. -/
def sigmaIsoBits : sigmaObject.{u, v} p ≅ bitObject.{u, v} p :=
  sigmaIso ≪≫ Assembly.embedding.mapIso sigmaAssemblyIsoBits

end Subsingleton

end EffectiveDomainTheory.Relative
