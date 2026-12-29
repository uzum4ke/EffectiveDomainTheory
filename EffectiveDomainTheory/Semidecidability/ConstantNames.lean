import EffectiveDomainTheory.Semidecidability.ModestLift
import EffectiveDomainTheory.PartialFunctions.DecidableTwo
import EffectiveDomainTheory.PartialFunctions.RelativePrinciples
import EffectiveDomainTheory.PartialFunctions.Slices.SliceClosed
import EffectiveDomainTheory.Realizers.RelativeFormulas

/-!
# An overt subobject which is not semidecidable (§6)

Let `T` be the assembly on the elements of `2` in which both have the same name `a₀`. The identity
on carriers is a mono `2 ↪ T` from the ordinary Boolean assembly.

* `Relative.factors_constantName`: **every `Σ`-predicate on `T` is constant in its `T`-argument**,
  with parameters: on a partitioned cover of the parameters the predicate lifts to a stream, and
  both inputs have the same name, hence give the same bits.
* `Relative.exists_constantNamed`: evaluation at one element computes existential quantification
  over `T`, and so **`T` is overt** (`Relative.constantNamed_overt`).
* `Relative.boolInclusion`: the mono `2 ↪ T`. It contains both global elements
  (`Relative.boolInclusion_contains`) but is proper (`Relative.boolInclusion_not_isIso`), since no
  tracker recovers the Boolean from the common name. Hence **the overt subobject `2` of the overt
  object `T` is not semidecidable** (`Relative.overt_not_semidecidable`).
* `Relative.constantNamed_equality`: **equality on `T` is not semidecidable, and so not decidable.**
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v

namespace EffectiveDomainTheory.Relative

open EffectiveTopos EffectiveTopos.Computability EffectiveTopos.Realizability
open EffectiveTopos.RealizabilityObject EffectiveTopos.Partiality
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory
open Programs IndexedLogic InternalLogic

variable {A : Type u} {p : RelativePCA A} [Nontrivial A]

/-- Two maps into streams which send names to the same names are equal. -/
theorem stream_eq_of_name {V : Assembly.{u, max u v} p} (θ : V ⟶ streams.{u, v} p) {x y : V} {a : A}
    (hx : V.realizes a x) (hy : V.realizes a y) : θ x = θ y := by
  obtain ⟨t, -, ht⟩ := θ.tracked
  obtain ⟨b, hb, hbx⟩ := ht a x hx
  obtain ⟨c, hc, hcy⟩ := ht a y hy
  obtain rfl := Part.mem_unique hb hc
  exact Assembly.IsModest.eq_of_realizes _ _ _ hbx hcy

omit [Nontrivial A] in
/-- The pairing of two maps of assemblies, compared with the pairing in the topos. -/
theorem lift_quotientMap_productIso {V X Y : Assembly.{u, max u v} p} (f : V ⟶ X) (g : V ⟶ Y) :
    Assembly.quotientMap (Assembly.pairLift f g) ≫ (Assembly.productComparisonIso X Y).hom =
      lift (Assembly.quotientMap f) (Assembly.quotientMap g) := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [lift_fst, Category.assoc, quotientMap_fst_eq, ← quotientMap_comp]
    rfl
  · rw [lift_snd, Category.assoc, quotientMap_snd_eq, ← quotientMap_comp]
    rfl

variable (X : Type (max u v)) (a₀ : A)

/-- The object of the assembly on `X` in which every element has the name `a₀`. -/
abbrev constantNamedObject : RealizabilityObject.{u, max u v} p :=
  Assembly.quotientObject (constantNamed.{u, max u v} (p := p) X a₀)

variable {X a₀} {S Z : RealizabilityObject.{u, max u v} p}

/-- **A semidecidable predicate on `T` is constant in its `T`-argument**, with parameters. -/
theorem factors_constantName {P : Subobject (constantNamedObject (p := p) X a₀ ⊗ S)}
    (hP : Semidecidable p P) (t t' : Z ⟶ constantNamedObject X a₀) (s : Z ⟶ S)
    (h : P.Factors (lift t s)) : P.Factors (lift t' s) := by
  obtain ⟨W⟩ := RealizabilityObject.exists_partitionedPresentation Z
  let q := W.quotient
  obtain ⟨t₀, ht₀⟩ := Assembly.embedding.map_surjective (q ≫ t)
  obtain ⟨t₁, ht₁⟩ := Assembly.embedding.map_surjective (q ≫ t')
  let V := Assembly.product (constantNamed.{u, max u v} (p := p) X a₀) W.base
  obtain ⟨m, hmd⟩ : ∃ m : Assembly.quotientObject V ⟶ constantNamedObject (p := p) X a₀ ⊗ S,
      m = (Assembly.productComparisonIso _ _).hom ≫
        (constantNamedObject (p := p) X a₀ ◁ (q ≫ s)) := ⟨_, rfl⟩
  obtain ⟨θ, hθ⟩ := ChoiceFree.exists_stream_of_semidecidable ((Subobject.pullback m).obj P)
    (semidecidable_pullback m hP)
  have hm (r : W.base ⟶ constantNamed.{u, max u v} (p := p) X a₀) :
      Assembly.quotientMap (Assembly.pairLift r (𝟙 W.base)) ≫ m =
        lift (Assembly.quotientMap r) (q ≫ s) := by
    rw [hmd, ← Category.assoc, lift_quotientMap_productIso, lift_whiskerLeft]
    congr 1
    exact (congrArg (· ≫ q ≫ s) (Assembly.embedding.map_id W.base)).trans (Category.id_comp _)
  have key : Assembly.pairLift t₀ (𝟙 W.base) ≫ θ = Assembly.pairLift t₁ (𝟙 W.base) ≫ θ := by
    refine Assembly.Hom.ext fun w => ?_
    obtain ⟨a, ha⟩ := W.base.inhabited w
    exact stream_eq_of_name θ (a := p.pair a₀ a) ⟨a₀, a, rfl, rfl, ha⟩ ⟨a₀, a, rfl, rfl, ha⟩
  have hc : pull (Assembly.quotientMap (Assembly.pairLift t₀ (𝟙 W.base)) ≫ m) P =
      pull (Assembly.quotientMap (Assembly.pairLift t₁ (𝟙 W.base)) ≫ m) P := by
    have c (r : W.base ⟶ constantNamed.{u, max u v} (p := p) X a₀) :
        pull (Assembly.quotientMap (Assembly.pairLift r (𝟙 W.base)) ≫ m) P =
          streamClassifier (Assembly.pairLift r (𝟙 W.base) ≫ θ) :=
      (Subobject.pullback_comp _ _ _).trans ((congrArg _ hθ.symm).trans
        (streamClassifier_comp _ θ).symm)
    rw [c, c, key]
  rw [hm, hm] at hc
  have h₀ : (pull (lift (Assembly.quotientMap t₀) (q ≫ s)) P).Factors (𝟙 _) := by
    refine (holds_pull _ _ _).mpr ?_
    rw [Category.id_comp, show Assembly.quotientMap t₀ = q ≫ t from ht₀, ← comp_lift]
    exact holds_precomp h q
  rw [hc] at h₀
  have h₁ := (holds_pull _ _ _).mp h₀
  rw [Category.id_comp, show Assembly.quotientMap t₁ = q ≫ t' from ht₁, ← comp_lift] at h₁
  exact holds_of_cover q h₁

section Points

variable (X) (ha : a₀ ∈ p.permitted)

/-- The global element of `T` given by an element of its carrier. -/
def constantNamedPoint (ha : a₀ ∈ p.permitted) (x : X) :
    globalOne p ⟶ constantNamedObject X a₀ :=
  assemblyPoint (constantNamed.{u, max u v} (p := p) X a₀) ⟨x, a₀, ha, rfl⟩

variable {X}

omit [Nontrivial A] in
theorem constantNamedPoint_injective :
    Function.Injective (constantNamedPoint (p := p) X ha) := fun _ _ h =>
  congrArg Subtype.val (assemblyPoint_injective (constantNamed.{u, max u v} (p := p) X a₀) h)

/-- **Evaluation at one element computes existential quantification over `T`.** -/
theorem exists_constantNamed (x : X) {P : Subobject (constantNamedObject (p := p) X a₀ ⊗ S)}
    (hP : Semidecidable p P) :
    existsOn (constantNamedObject X a₀) P =
      pull (lift (globalOneIsTerminal.from S ≫ constantNamedPoint X ha x) (𝟙 S)) P := by
  refine eq_of_holds fun T s => (holds_existsOn P s).trans ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨V, e, he, t, ht⟩ := h
    refine holds_of_cover e ((holds_pull _ _ _).mpr ?_)
    rw [comp_lift, Category.comp_id]
    exact factors_constantName hP t _ (e ≫ s) ht
  · refine Locally.here ⟨s ≫ globalOneIsTerminal.from S ≫ constantNamedPoint X ha x, ?_⟩
    have k := (holds_pull _ _ _).mp h
    rw [comp_lift, Category.comp_id] at k
    rwa [Category.id_comp]

include ha

/-- **`T` is overt.** -/
theorem constantNamed_overt (x : X) :
    Overt truthRepresentation (sigmaTruth.{u, v} p) (constantNamedObject (p := p) X a₀) := by
  intro S P hP
  have k := exists_constantNamed ha x hP
  change Semidecidable p (existsOn _ P)
  rw [k]
  exact semidecidable_pullback _ hP

/-- **Equality on `T` is not semidecidable** when `T` has two elements. -/
theorem constantNamed_equality {x y : X} (h : x ≠ y) :
    ¬ Semidecidable p (Slice.diag (constantNamedObject (p := p) X a₀)) := by
  intro hP
  have k := factors_constantName hP (constantNamedPoint X ha x) (constantNamedPoint X ha y)
    (constantNamedPoint X ha x) ((Slice.factors_diag _ _).mpr rfl)
  exact h (constantNamedPoint_injective ha ((Slice.factors_diag _ _).mp k).symm)

/-- **Equality on `T` is not decidable** when `T` has two elements. -/
theorem constantNamed_not_decidable {x y : X} (h : x ≠ y) :
    ¬ Truth.IsDecidable truthRepresentation
      (Slice.diag (constantNamedObject (p := p) X a₀)) := fun hd =>
  constantNamed_equality ha h (semidecidable_of_decidable hd)

end Points

section Boolean

variable (ha : a₀ ∈ p.permitted)

omit [Nontrivial A] in
/-- The identity on carriers, from the Boolean assembly to the assembly on the same two elements
with the constant name `a₀`. -/
def boolRename : bits.{u, v} p ⟶ constantNamed.{u, max u v} (ULift.{max u v} Bool) a₀ :=
  bitCases p fun b => ⟨ULift.up b, a₀, ha, rfl⟩

omit [Nontrivial A] in
theorem boolRename_apply (b : bits.{u, v} p) : boolRename ha b = b := rfl

/-- **The mono `2 ↪ T`.** -/
def boolInclusion : bitObject.{u, v} p ⟶ constantNamedObject (ULift.{max u v} Bool) a₀ :=
  Assembly.quotientMap (boolRename ha)

omit [Nontrivial A] in
instance : Mono (boolInclusion.{u, v} (p := p) ha) := by
  have : Mono (boolRename.{u, v} (p := p) ha) :=
    Assembly.mono_of_injective _ fun x y h => h
  exact inferInstanceAs (Mono (Assembly.quotientMap (boolRename ha)))

omit [Nontrivial A] in
/-- The mono `2 ↪ T` contains both global elements of `T`. -/
theorem boolInclusion_contains (b : ULift.{max u v} Bool) :
    (Subobject.mk (boolInclusion.{u, v} (p := p) ha)).Factors (constantNamedPoint _ ha b) :=
  (Subobject.mk_factors_iff _ _).mpr ⟨assemblyPoint _ (bitAssemblyPoint p b.down),
    assemblyPoint_natural (boolRename ha) (bitAssemblyPoint p b.down)⟩

/-- The mono `2 ↪ T` is proper: no tracker recovers the Boolean from the common name. -/
theorem boolInclusion_not_isIso : ¬ IsIso (boolInclusion.{u, v} (p := p) ha) := by
  intro h
  obtain ⟨g, hg⟩ := Assembly.embedding.map_surjective (inv (boolInclusion.{u, v} (p := p) ha))
  have k : g ≫ boolRename ha = 𝟙 _ := Assembly.embedding.map_injective (by
    rw [Assembly.embedding.map_comp, hg, Assembly.embedding.map_id]
    exact IsIso.inv_hom_id (boolInclusion ha))
  have hv (b : ULift.{max u v} Bool) : g b = b := congrArg (fun f => f b) k
  obtain ⟨t, -, ht⟩ := g.tracked
  obtain ⟨c, hc, hcb⟩ := ht a₀ (ULift.up true) rfl
  obtain ⟨d, hd, hdb⟩ := ht a₀ (ULift.up false) rfl
  have hc' : c = bit p true := hcb.trans (congrArg (fun b => bit p b.down) (hv (ULift.up true)))
  have hd' : d = bit p false := hdb.trans (congrArg (fun b => bit p b.down) (hv (ULift.up false)))
  have e : bit p true = bit p false := hc'.symm.trans ((Part.mem_unique hc hd).trans hd')
  exact Bool.noConfusion (bit_injective e)

/-- **The mono `2 ↪ T` is not semidecidable.** -/
theorem boolInclusion_not_semidecidable :
    ¬ Semidecidable p (Subobject.mk (boolInclusion.{u, v} (p := p) ha)) := by
  intro hP
  refine boolInclusion_not_isIso ha ((Subobject.isIso_iff_mk_eq_top _).mpr
    (top_le_iff.mp (le_iff_holds.mpr fun T z _ => ?_)))
  have k := factors_constantName (semidecidable_pullback (fst _ (𝟙_ _)) hP)
    (globalOneIsTerminal.from T ≫ constantNamedPoint _ ha (ULift.up true)) z (toUnit T)
    ((holds_pull _ _ _).mpr (by
      rw [lift_fst]
      exact holds_precomp (boolInclusion_contains ha _) _))
  have k' := (holds_pull _ _ _).mp k
  rwa [lift_fst] at k'

/-- **An overt subobject of an overt object need not be semidecidable.** The object `2` and the
object `T` are overt, and the mono `2 ↪ T` is not semidecidable. -/
theorem overt_not_semidecidable :
    Overt truthRepresentation (sigmaTruth.{u, v} p) (bitObject.{u, v} p) ∧
      Overt truthRepresentation (sigmaTruth.{u, v} p)
        (constantNamedObject (p := p) (ULift.{max u v} Bool) a₀) ∧
      ¬ Semidecidable p (Subobject.mk (boolInclusion.{u, v} (p := p) ha)) :=
  ⟨Overt.of_cover (twoIsoBits.{u, v} p).hom two_overt, constantNamed_overt ha (ULift.up true),
    boolInclusion_not_semidecidable ha⟩

end Boolean

end EffectiveDomainTheory.Relative
