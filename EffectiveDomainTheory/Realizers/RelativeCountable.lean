import EffectiveDomainTheory.Realizers.RelativeSearch
import EffectiveDomainTheory.Semidecidability.RelativeDominance
import EffectiveDomainTheory.Semidecidability.RelativeNative
import EffectiveTopos.Topos.Partiality.HaltingSeparation

/-!
# Countable carriers need not be overt (Example 28.1)

The manuscript: "Let `S ⊆ N` be an external non-c.e. subset and give it the partitioned naming
map `s ↦ s` in `Eff`. Its inclusion `j : S → N` is tracked, and equality of a name `j(s)` with
a numerical parameter is decidable. If this modest object were overt, the predicate
`n ↦ ∃Σ_S s [j(s) = n]` would be a Σ-predicate on `N`. Finite-hit classification would then
make its support `S` c.e., a contradiction."

The argument works over any relative PCA. Over `K₁` it is read in upstream `EffectiveTopos`.
Upstream supplies c.e. sets (`Partiality.Recognizes`) and the non-c.e. co-halting set
(`Partiality.cohalting_not_semidecidable`). No external computability library is used.

* `Programs.eqFrom`, `Programs.app_eqAt`: equality of Curry numerals is decided by a permitted
  program. `Programs.eqStreamCode` turns a name pair `⟨m, n⟩` into the constant stream `[m = n]`.
* `Relative.subsetAssembly p S`: the subset `S ⊆ ℕ` named by its Curry numerals. It is
  partitioned, and modest in a nontrivial algebra (`subsetAssembly_modest`).
  `subsetSubobject p S` is its inclusion into the natural numbers object.
* `Relative.graphStream`: the decidable graph `[j(s) = n]` as a stream family.
* `Relative.semidecidable_of_overt`: **if `X_S` is overt, then `S ↪ N` is Σ-classified.**
  `Relative.exists_hit_of_overt`: then `S` is the hit support of a tracked stream family on `N`,
  i.e. c.e. relative to `p`.
* `NativeComparison.rawSubset S`: the manuscript's object in `Eff`, with naming `s ↦ s`.
  `NativeComparison.exists_rawSubsetIso`: it is isomorphic to the relative `X_S` at `K₁`.
* `NativeComparison.recognizes_of_overt` and `ce_of_overt`: if `rawSubset S` is overt in `Eff`,
  then `S` is c.e. in upstream's sense.
* `NativeComparison.coHalting_not_overt`: **Example 28.1.** The modest countable object
  `{n | n·n↑}` with naming `s ↦ s` is not overt in `Eff`.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v

namespace EffectiveDomainTheory

/-! ## Equality of numerals -/

namespace Programs

open EffectiveTopos.Computability
open PartialCombinatoryAlgebra (Term)

variable {A : Type u} (p : RelativePCA A)

/-- The equality step
`λ f m n. (zero? m) (λd. zero? n) (λd. (zero? n) (λd. false) (λd. f (pred m) (pred n)) K) K`. -/
def eqTerm : Term A (Fin 4) :=
  .app (.app (.app (.app (.atom p.first) (.var 1))
      (p.abstractTerm 3 (.app (.atom p.first) (.var 2))))
    (p.abstractTerm 3
      (.app (.app (.app (.app (.atom p.first) (.var 2)) (p.abstractTerm 3 (.atom p.falsehood)))
        (p.abstractTerm 3 (.app (.app (.var 0) (.app (.atom p.second) (.var 1)))
          (.app (.atom p.second) (.var 2)))))
        (.atom p.k))))
    (.atom p.k)

/-- The step functional of equality. -/
def eqStep : A := p.abstract 0 (fun _ => p.k) (p.abstractTerm 1 (p.abstractTerm 2 (eqTerm p)))

/-- The equality program `m ↦ n ↦ [m = n]`. -/
def eqFrom : A := fixAt p (eqStep p)

/-- Equality with the numeral named `a`, as a function of the second argument. -/
def eqAt (a : A) : A :=
  p.abstract 2 (Function.update (Function.update (fun _ => p.k) 0 (eqFrom p)) 1 a) (eqTerm p)

theorem app_eqFrom (a : A) : p.app (eqFrom p) a = Part.some (eqAt p a) := by
  rw [eqFrom, app_fixAt]
  simp [app₂, eqStep, eqAt, p.app_abstract]
  rfl

/-- Equality of Curry numerals is decided by `eqFrom`. -/
theorem app_eqAt (m n : ℕ) :
    p.app (eqAt p (numeral p m)) (numeral p n) = Part.some (bit p (decide (m = n))) := by
  induction m generalizing n with
  | zero =>
    conv_lhs => rw [eqAt, p.app_abstract]
    cases n <;>
      simp [eqTerm, PartialCombinatoryAlgebra.evaluate, PartialCombinatoryAlgebra.abstract,
        app_first_numeral, p.app_kApply, p.app_sApply, p.kApply_spec]
  | succ m ih =>
    conv_lhs => rw [eqAt, p.app_abstract]
    cases n <;>
      simp [eqTerm, PartialCombinatoryAlgebra.evaluate, PartialCombinatoryAlgebra.abstract,
        app_first_numeral, p.app_kApply, p.app_sApply, p.kApply_spec, p.falsehood_rule,
        p.app_abstract, app_second_numeral_succ, app_eqFrom, ih]

theorem atoms_eqTerm : RelativePCA.AtomsIn p.permitted (eqTerm p) :=
  ⟨⟨⟨⟨RelativePCA.first_mem, trivial⟩,
    RelativePCA_abstractTerm_atoms p _ ⟨RelativePCA.first_mem, trivial⟩⟩,
    RelativePCA_abstractTerm_atoms p _
      ⟨⟨⟨⟨RelativePCA.first_mem, trivial⟩,
        RelativePCA_abstractTerm_atoms p _ RelativePCA.falsehood_mem⟩,
        RelativePCA_abstractTerm_atoms p _
          ⟨⟨trivial, RelativePCA.second_mem, trivial⟩, RelativePCA.second_mem, trivial⟩⟩,
        p.k_mem⟩⟩, p.k_mem⟩

@[permitted_rule] theorem eqFrom_mem : eqFrom p ∈ p.permitted :=
  fixAt_mem p (RelativePCA.abstract_mem _ (fun _ => p.k_mem)
    (RelativePCA_abstractTerm_atoms p _
      (RelativePCA_abstractTerm_atoms p _ (atoms_eqTerm p))))

/-- On a name pair `⟨m, n⟩`, the constant stream `[m = n]`, named by `K [m = n]`. -/
def eqStreamCode : A :=
  p.abstract (0 : Fin 1) (fun _ => p.k)
    (.app (.atom p.k) (.app (.app (.atom (eqFrom p)) (.app (.atom p.first) (.var 0)))
      (.app (.atom p.second) (.var 0))))

theorem app_eqStreamCode (m n : ℕ) :
    p.app (eqStreamCode p) (p.pair (numeral p m) (numeral p n)) =
      Part.some (p.kApply (bit p (decide (m = n)))) := by
  simp [eqStreamCode, p.app_abstract, PartialCombinatoryAlgebra.evaluate, app_eqFrom, app_eqAt,
    p.kApply_spec]

@[permitted_rule] theorem eqStreamCode_mem : eqStreamCode p ∈ p.permitted :=
  RelativePCA.abstract_mem _ (fun _ => p.k_mem)
    ⟨p.k_mem, ⟨eqFrom_mem p, RelativePCA.first_mem, trivial⟩, RelativePCA.second_mem, trivial⟩

/-- In a nontrivial algebra distinct numbers have distinct Curry numerals. -/
theorem numeral_injective [Nontrivial A] : Function.Injective (numeral p) := by
  intro m n h
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => rfl
    | succ n =>
      have := congrArg (p.app p.first) h
      rw [app_first_numeral, app_first_numeral] at this
      simpa using Relative.bit_injective (Part.some_injective this)
  | succ m ih =>
    cases n with
    | zero =>
      have := congrArg (p.app p.first) h
      rw [app_first_numeral, app_first_numeral] at this
      simpa using Relative.bit_injective (Part.some_injective this)
    | succ n =>
      have := congrArg (p.app p.second) h
      rw [app_second_numeral_succ, app_second_numeral_succ] at this
      exact congrArg (· + 1) (ih (Part.some_injective this))

end Programs

/-! ## The relative argument -/

namespace Relative

open EffectiveTopos EffectiveTopos.Computability EffectiveTopos.Realizability
open EffectiveTopos.RealizabilityObject
open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open Programs
open PartialCombinatoryAlgebra (Term)

variable {A : Type u} (p : RelativePCA A) (S : Set ℕ)

/-- `X_S`: the subset `S ⊆ ℕ`, each `s` named by its Curry numeral. -/
abbrev subsetAssembly : Assembly.{u, max u v} p :=
  Assembly.restrict (numerals.{u, v} p) fun n => n.down ∈ S

instance : Assembly.IsPartitioned (subsetAssembly.{u, v} p S) where
  unique_realizer _ _ _ h k := h.trans k.symm

/-- `X_S` is modest: a name determines the number. -/
instance subsetAssembly_modest [Nontrivial A] : (subsetAssembly.{u, v} p S).IsModest where
  eq_of_realizes _ _ _ hx hy :=
    Subtype.ext (ULift.ext (numeral_injective p ((show _ = _ from hx).symm.trans hy)))

/-- The inclusion `j : X_S → N`, tracked by the identity. -/
abbrev subsetInclusion : subsetAssembly.{u, v} p S ⟶ numerals.{u, v} p :=
  Assembly.inclusion _ _

/-- `S` as a subobject of the natural numbers object of `RT(B, A)`. -/
def subsetSubobject : Subobject (numeralObject.{u, v} p) :=
  Subobject.mk (Assembly.quotientMap (subsetInclusion.{u, v} p S))

/-- The decidable graph of `j`: on `(s, n)` the constant stream `[j(s) = n]`. -/
def graphStream :
    Assembly.product (subsetAssembly.{u, v} p S) (numerals.{u, v} p) ⟶ streams.{u, v} p where
  toFun x := mkStream (fun _ => decide (x.1.val.down = x.2.down))
    ⟨p.kApply (bit p (decide (x.1.val.down = x.2.down))), fun _ => by simp [p.app_kApply]⟩
  tracked := ⟨eqStreamCode p, eqStreamCode_mem p, by
    rintro _ ⟨s, n⟩ ⟨a, b, rfl, ha, hb⟩
    refine ⟨p.kApply (bit p (decide (s.val.down = n.down))), ?_, ?_⟩
    · rw [show a = numeral p s.val.down from ha, show b = numeral p n.down from hb,
        app_eqStreamCode]
      exact Part.mem_some _
    · exact (streams_realizes_iff _ _).mpr fun _ => by rw [p.app_kApply]; rfl⟩

variable {p S} in
theorem graphStream_hit {x : Assembly.product (subsetAssembly.{u, v} p S) (numerals.{u, v} p)}
    {k : ℕ} (h : streamBits p (graphStream p S x) k = true) : x.1.val = x.2 :=
  ULift.ext (of_decide_eq_true h)

/-- The diagonal section `s ↦ ((s, j s), 0)` of the hit assembly of the graph. -/
def graphSection : subsetAssembly.{u, v} p S ⟶ hitAssembly (graphStream.{u, v} p S) where
  toFun s := ⟨((s, s.val), ULift.up 0),
    (decide_eq_true rfl : decide (s.val.down = s.val.down) = true)⟩
  tracked := ⟨p.abstract (0 : Fin 1) (fun _ => p.k)
      (Term.pair p.toPartialCombinatoryAlgebra
        (Term.pair p.toPartialCombinatoryAlgebra (.var 0) (.var 0)) (.atom (numeral p 0))),
    RelativePCA.abstract_mem _ (fun _ => p.k_mem)
      (RelativePCA.AtomsIn.pair (RelativePCA.AtomsIn.pair RelativePCA.AtomsIn.var
        RelativePCA.AtomsIn.var) (RelativePCA.AtomsIn.atom (numeral_mem p 0))),
    fun a s ha => ⟨_, by simp [p.app_abstract, PartialCombinatoryAlgebra.evaluate],
      _, rfl, a, a, rfl, ha, ha⟩⟩

/-- On the hit assembly of the graph, `j` of the first coordinate is the second. -/
theorem graph_fst_inclusion :
    (hitProj (graphStream.{u, v} p S) ≫ Assembly.fst _ _) ≫ subsetInclusion p S =
      hitProj (graphStream p S) ≫ Assembly.snd _ _ :=
  Assembly.Hom.ext fun x => graphStream_hit x.property

theorem graphSection_snd :
    graphSection p S ≫ hitProj (graphStream.{u, v} p S) ≫ Assembly.snd _ _ =
      subsetInclusion p S :=
  Assembly.Hom.ext fun _ => rfl

/-- The existential image of the graph along the parameter is the image of `j`. -/
theorem exists_graph :
    (Subobject.«exists» (snd (Assembly.quotientObject (subsetAssembly.{u, v} p S))
        (numeralObject.{u, v} p))).obj
      ((Subobject.pullback (Assembly.productComparisonIso _ _).inv).obj
        (streamClassifier (graphStream.{u, v} p S))) = subsetSubobject p S := by
  let c := (Assembly.productComparisonIso (subsetAssembly.{u, v} p S) (numerals.{u, v} p)).hom
  rw [← exists_pullback_of_isIso c ((Subobject.pullback (Assembly.productComparisonIso _ _).inv).obj
      (streamClassifier (graphStream.{u, v} p S))), ← Subobject.exists_comp, quotientMap_snd_eq,
    ← Subobject.pullback_comp, Iso.hom_inv_id, Subobject.pullback_id, ← hitProj_image,
    exists_imageSubobject, ← show Assembly.quotientMap (hitProj (graphStream.{u, v} p S) ≫
      Assembly.snd _ _) = Assembly.quotientMap (hitProj (graphStream p S)) ≫
        Assembly.quotientMap (Assembly.snd _ _) from Assembly.embedding.map_comp _ _,
    subsetSubobject, ← imageSubobject_mono]
  apply le_antisymm
  · exact (image_le_iff_exists_map _ _).mpr ⟨_, graph_fst_inclusion p S⟩
  · exact (image_le_iff_exists_map _ _).mpr ⟨_, graphSection_snd p S⟩

/-- **Example 28.1, relative form.** If `X_S` is overt, then `n ↦ ∃ s ∈ S, j(s) = n` is a
Σ-predicate on `N`: the subobject `S ↪ N` is Σ-classified. -/
theorem semidecidable_of_overt
    (h : Overt truthRepresentation (sigmaTruth.{u, v} p)
      (Assembly.quotientObject (subsetAssembly.{u, v} p S))) :
    Semidecidable p (subsetSubobject.{u, v} p S) := by
  rw [← exists_graph]
  exact h _ _ (semidecidable_pullback _ (streamClassifier_semidecidable _))

/-- If `X_S` is overt, then finite-hit classification makes `S` c.e. relative to `p`: it is the
hit support of a tracked stream family on `N`. -/
theorem exists_hit_of_overt
    (h : Overt truthRepresentation (sigmaTruth.{u, v} p)
      (Assembly.quotientObject (subsetAssembly.{u, v} p S))) :
    ∃ θ : numerals.{u, v} p ⟶ streams.{u, v} p, Hit θ = {n | n.down ∈ S} := by
  obtain ⟨θ, hθ⟩ := exists_stream_of_semidecidable _ (semidecidable_of_overt p S h)
  rw [← hitProj_image, subsetSubobject, ← imageSubobject_mono] at hθ
  -- `numerals` is reducible, which hides the generic instance from instance search.
  have : Assembly.IsPartitioned (hitAssembly θ) := instIsPartitionedHitAssembly θ
  obtain ⟨f, hf⟩ := (image_le_iff_exists_map _ _).mp hθ.le
  obtain ⟨g, hg⟩ := (image_le_iff_exists_map _ _).mp hθ.ge
  refine ⟨θ, Set.ext fun n => ⟨fun ⟨k, hk⟩ => ?_, fun hn => ?_⟩⟩
  · have := congrArg (fun φ => φ.toFun ⟨(n, ULift.up k), hk⟩) hf
    change (f _).val = n at this
    exact this ▸ (f _).property
  · have := congrArg (fun φ => φ.toFun ⟨n, hn⟩) hg
    change (g _).val.1 = n at this
    exact ⟨_, this ▸ (g ⟨n, hn⟩).property⟩

end Relative

/-! ## Example 28.1 in `Eff` -/

namespace NativeComparison

open EffectiveTopos EffectiveTopos.Computability EffectiveTopos.Realizability
open EffectiveTopos.Partiality EffectiveTopos.RealizabilityObject Relative
open CategoryTheory CategoryTheory.Limits

local notation "K₁" => TuringMachine.nativeAlgebra.absolute

/-- `numeralIso` sends the relative numeral `n` to upstream's numeral `n`. -/
theorem elementPoint_numeralIso (n : ℕ) :
    elementPoint (numerals.{0, v} K₁) (ULift.up n) ≫ numeralIso.{v}.hom =
      elementPoint Assembly.naturalNumbers.{v} (ULift.up n) := by
  induction n with
  | zero =>
    change numeralZero.{0, v} K₁ ≫ numeralIso.{v}.hom = naturalZero.{v}
    rw [numeralIso, IsNaturalNumbersObject.zero_iso_hom,
      naturalOneIsTerminal.hom_ext (naturalOneIsTerminal.from _) (𝟙 _), Category.id_comp]
  | succ n ih =>
    have hs := elementPoint_natural (succHom.{0, v} K₁) (ULift.up n)
    have ht := elementPoint_natural Assembly.naturalSucc.{v} (ULift.up n)
    change elementPoint _ _ ≫ numeralSucc.{0, v} K₁ = elementPoint _ (ULift.up (n + 1)) at hs
    change elementPoint _ _ ≫ naturalSucc.{v} = elementPoint _ (ULift.up (n + 1)) at ht
    rw [← hs, Category.assoc, numeralIso, IsNaturalNumbersObject.succ_iso_hom,
      ← Category.assoc, ← numeralIso, ih, ht]

theorem elementPoint_numeralIso_inv (n : ℕ) :
    elementPoint Assembly.naturalNumbers.{v} (ULift.up n) ≫ numeralIso.{v}.inv =
      elementPoint (numerals.{0, v} K₁) (ULift.up n) := by
  rw [← elementPoint_numeralIso, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- An assembly map presenting `numeralIso`: it is the identity on numbers. -/
theorem exists_numeral_hom :
    ∃ f : numerals.{0, v} K₁ ⟶ Assembly.naturalNumbers.{v},
      Assembly.quotientMap f = numeralIso.{v}.hom ∧ ∀ n, (f n).down = n.down := by
  obtain ⟨f, hf⟩ := Assembly.embedding_full numeralIso.{v}.hom
  refine ⟨f, hf, fun ⟨n⟩ => ?_⟩
  have := elementPoint_natural f (ULift.up n)
  change _ ≫ Assembly.quotientMap f = _ at this
  rw [hf, elementPoint_numeralIso] at this
  exact congrArg ULift.down (elementPoint_injective _ this).symm

theorem exists_numeral_inv :
    ∃ g : Assembly.naturalNumbers.{v} ⟶ numerals.{0, v} K₁,
      Assembly.quotientMap g = numeralIso.{v}.inv ∧ ∀ n, (g n).down = n.down := by
  obtain ⟨g, hg⟩ := Assembly.embedding_full numeralIso.{v}.inv
  refine ⟨g, hg, fun ⟨n⟩ => ?_⟩
  have := elementPoint_natural g (ULift.up n)
  change _ ≫ Assembly.quotientMap g = _ at this
  rw [hg, elementPoint_numeralIso_inv] at this
  exact congrArg ULift.down (elementPoint_injective _ this).symm

variable (S : Set ℕ)

/-- The manuscript's object: `S ⊆ ℕ` with the partitioned naming map `s ↦ s`. -/
abbrev rawSubset : NativeAssembly.{v} :=
  Assembly.restrict Assembly.naturalNumbers fun n => n.down ∈ S

instance : Assembly.IsPartitioned (rawSubset.{v} S) where
  unique_realizer _ _ _ h k := h.trans k.symm

instance rawSubset_modest : (rawSubset.{v} S).IsModest where
  eq_of_realizes _ _ _ hx hy :=
    Subtype.ext (ULift.ext ((show _ = _ from hx).symm.trans hy))

/-- The inclusion `j : S → N` in `Eff`. -/
abbrev rawInclusion : rawSubset.{v} S ⟶ Assembly.naturalNumbers.{v} := Assembly.inclusion _ _

/-- `S` as a subobject of upstream's natural numbers object. -/
def rawSubobject : Subobject naturalNumbers.{v} :=
  Subobject.mk (Assembly.quotientMap (rawInclusion.{v} S))

/-- The raw subset and the relative `X_S` at `K₁` are the same object of `Eff`. -/
theorem exists_rawSubsetIso :
    ∃ e : Assembly.quotientObject (rawSubset.{v} S) ≅
        Assembly.quotientObject (subsetAssembly.{0, v} K₁ S),
      e.hom ≫ Assembly.quotientMap (subsetInclusion.{0, v} K₁ S) =
        Assembly.quotientMap (rawInclusion.{v} S) ≫ numeralIso.{v}.inv := by
  obtain ⟨f, -, hf⟩ := exists_numeral_hom.{v}
  obtain ⟨g, hg, hg'⟩ := exists_numeral_inv.{v}
  let r : rawSubset.{v} S ⟶ subsetAssembly.{0, v} K₁ S :=
    Assembly.restrictLift _ (rawInclusion S ≫ g) fun x => by
      change (g x.val).down ∈ S
      rw [hg']
      exact x.property
  let r' : subsetAssembly.{0, v} K₁ S ⟶ rawSubset.{v} S :=
    Assembly.restrictLift _ (subsetInclusion K₁ S ≫ f) fun x => by
      change (f x.val).down ∈ S
      rw [hf]
      exact x.property
  have h₁ : r ≫ r' = 𝟙 _ := Assembly.Hom.ext fun x =>
    Subtype.ext (ULift.ext ((hf _).trans (hg' _)))
  have h₂ : r' ≫ r = 𝟙 _ := Assembly.Hom.ext fun x =>
    Subtype.ext (ULift.ext ((hg' _).trans (hf _)))
  refine ⟨Assembly.embedding.mapIso ⟨r, r', h₁, h₂⟩, ?_⟩
  change Assembly.embedding.map r ≫ Assembly.embedding.map (subsetInclusion K₁ S) = _
  rw [← hg]
  calc Assembly.embedding.map r ≫ Assembly.embedding.map (subsetInclusion K₁ S)
      _ = Assembly.embedding.map (r ≫ subsetInclusion K₁ S) :=
        (Assembly.embedding.map_comp _ _).symm
      _ = Assembly.embedding.map (rawInclusion S ≫ g) := rfl
      _ = Assembly.embedding.map (rawInclusion S) ≫ Assembly.embedding.map g :=
        Assembly.embedding.map_comp _ _

/-- Transport of the relative conclusion to `Eff`: if `S`, named by `s ↦ s`, is overt, then
`S ↪ N` is semidecidable in `Eff`. -/
theorem semidecidable_rawSubobject_of_overt
    (h : Overt truthRepresentation semidecidableTruth.{v}
      (Assembly.quotientObject (rawSubset.{v} S))) :
    Partiality.Semidecidable (rawSubobject.{v} S) := by
  obtain ⟨e, he⟩ := exists_rawSubsetIso.{v} S
  have hrel : Overt truthRepresentation (sigmaTruth.{0, v} K₁)
      (Assembly.quotientObject (subsetAssembly.{0, v} K₁ S)) := by
    rw [sigmaTruth_native]
    exact h.of_cover e.hom
  have hpull := semidecidable_pullback numeralIso.{v}.inv (semidecidable_of_overt K₁ S hrel)
  rw [subsetSubobject, Subobject.pullback_obj_mk (IsPullback.of_horiz_isIso ⟨he⟩)] at hpull
  exact (semidecidable_native_iff _).mp hpull

/-- If `S`, named by `s ↦ s`, is overt in `Eff`, then `S` is c.e. in upstream's sense: some
machine index recognizes the inclusion `S ↪ N`. -/
theorem recognizes_of_overt
    (h : Overt truthRepresentation semidecidableTruth.{v}
      (Assembly.quotientObject (rawSubset.{v} S))) :
    ∃ r, Recognizes r (fiberPred (rawInclusion.{v} S)) := by
  apply recognizes_of_semidecidable
  rw [← mk_quotientMap_eq]
  exact semidecidable_rawSubobject_of_overt S h

/-- Consequently `S` is the domain of a program of `K₁`. -/
theorem ce_of_overt
    (h : Overt truthRepresentation semidecidableTruth.{v}
      (Assembly.quotientObject (rawSubset.{v} S))) :
    ∃ r : ℕ, ∀ n, ((K₁).app r n).Dom ↔ n ∈ S := by
  obtain ⟨r, hr⟩ := recognizes_of_overt S h
  refine ⟨r, fun n => ⟨fun hd => ?_, fun hn => ?_⟩⟩
  · obtain ⟨b, hb⟩ := Part.dom_iff_mem.mp hd
    obtain ⟨u, -, hu⟩ := (hr n (ULift.up n) rfl).2 b hb
    have hu' : u.val = ULift.up n := hu
    have hS := u.property
    rw [hu'] at hS
    exact hS
  · exact (hr n (ULift.up n) rfl).1 ⟨n, ⟨ULift.up n, hn⟩, rfl, rfl⟩

/-- The co-halting set `{n | n · n↑}`. -/
def coHalting : Set ℕ := {n | ¬ ((K₁).app n n).Dom}

/-- Named by `s ↦ s`, the co-halting set is upstream's complement of the diagonal halting
subobject. -/
theorem rawSubobject_coHalting : rawSubobject.{v} coHalting = diagonalHalting.{v}ᶜ := by
  rw [diagonalHalting, ← contextDenote_compl, rawSubobject, mk_quotientMap_eq]
  change denoteRaw _ = denoteRaw (meet K₁ Assembly.naturalNumbers.{v}.realizes
    (impPred K₁ (fun a (n : Assembly.naturalNumbers.{v}) =>
      a = n.down ∧ ((K₁).app n.down n.down).Dom) botPred))
  apply le_antisymm
  · rw [denoteRaw_le_iff]
    refine ⟨(K₁).fanout (K₁).first ((K₁).kApply (K₁).identity), trivial, ?_⟩
    rintro _ x ⟨a, b, rfl, ha, u, hu, rfl⟩
    refine ⟨(K₁).pair a (K₁).identity, by simp [TuringMachine.nativeAlgebra.app_fanout],
      a, _, rfl, ha, ?_⟩
    rintro c ⟨-, hd⟩
    exact (u.property hd).elim
  · rw [denoteRaw_le_iff]
    refine ⟨(K₁).first, trivial, ?_⟩
    rintro _ x ⟨a, q, rfl, ha, -, b, rfl, -, hb⟩
    refine ⟨a, by simp, ⟨x, fun hd => ?_⟩, ha, rfl⟩
    obtain ⟨_, -, hfalse⟩ := hb x.down ⟨rfl, hd⟩
    exact hfalse

/-- **Example 28.1** (countable carriers need not be overt). The co-halting set with the
partitioned naming map `s ↦ s` is a modest countable object of `Eff` that is not overt. -/
theorem coHalting_not_overt :
    ¬ Overt truthRepresentation semidecidableTruth.{v}
      (Assembly.quotientObject (rawSubset.{v} coHalting)) := fun h =>
  cohalting_not_semidecidable.{v}
    (rawSubobject_coHalting.{v} ▸ semidecidable_rawSubobject_of_overt coHalting h)

end NativeComparison

end EffectiveDomainTheory
