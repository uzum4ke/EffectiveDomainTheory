import EffectiveDomainTheory.Realizers.RelativeLifting

/-!
# No map `Ω → Σ` fixes both endpoints (§34.6)

In the realizability topos over a nontrivial relative partial combinatory algebra, let `U` be the
two-element partitioned assembly whose elements have the same name. The classifier `U → Ω` of the
singleton `{1}` sends `0` to `⊥` and `1` to `⊤`. A map `Ω → Σ` fixing both endpoints would
distinguish the two elements in `Σ`. This contradicts modesty of `Σ` (Lemma 24.1).

* `Relative.twin`: the assembly `U`.
* `Relative.twin_points_eq`: a map from `U` to a modest object identifies the two elements.
* **`Relative.not_exists_fixing_endpoints`**: no map `Ω → Σ` fixes `⊥` and `⊤`.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory.Relative

open EffectiveTopos EffectiveTopos.Computability EffectiveTopos.Realizability
open EffectiveTopos.RealizabilityObject
open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open IndexedLogic InternalLogic

variable {A : Type u} {p : RelativePCA A}

variable (p) in
/-- The two-element assembly whose elements have the same single name. -/
abbrev twin : Assembly.{u, max u v} p where
  Carrier := ULift.{max u v} Bool
  realizes a _ := a = p.k
  inhabited _ := ⟨p.k, rfl⟩

instance : Assembly.IsPartitioned (twin.{u, v} p) where
  unique_realizer _ _ _ ha hb := Eq.trans ha hb.symm

/-- The two elements, as points of `U`. -/
def twinPoint (i : Bool) : globalOne.{u, v} p ⟶ Assembly.quotientObject (twin.{u, v} p) :=
  assemblyPoint (twin p) ⟨ULift.up i, p.k, p.k_mem, rfl⟩

/-- The two elements of `U` are disjoint. -/
theorem degenerate_of_twinPoint {S : RealizabilityObject.{u, max u v} p}
    {g h : S ⟶ globalOne.{u, v} p} (e : g ≫ twinPoint false = h ≫ twinPoint true) :
    Truth.Degenerate truthRepresentation.{u, v} S := by
  obtain ⟨V, _, q, hq⟩ := exists_partitioned_cover S
  refine Truth.Degenerate.of_cover q (degenerate_quotientObject_iff.mpr ⟨fun x => ?_⟩)
  obtain ⟨l, hl⟩ := Assembly.embedding_full (q ≫ g)
  obtain ⟨m, hm⟩ := Assembly.embedding_full (q ≫ h)
  have k : Assembly.quotientMap (l ≫ Assembly.constPoint _
        (Y := twin.{u, v} p) ⟨ULift.up false, p.k, p.k_mem, rfl⟩) =
      Assembly.quotientMap (m ≫ Assembly.constPoint _
        (Y := twin.{u, v} p) ⟨ULift.up true, p.k, p.k_mem, rfl⟩) := by
    refine (Assembly.embedding.map_comp l _).trans (Eq.trans ?_
      (Assembly.embedding.map_comp m _).symm)
    change Assembly.quotientMap l ≫ Assembly.quotientMap _ =
      Assembly.quotientMap m ≫ Assembly.quotientMap _
    rw [hl, hm, Category.assoc, Category.assoc]
    exact congrArg (q ≫ ·) e
  have k' : (ULift.up false : ULift.{max u v} Bool) = ULift.up true :=
    congrArg (fun (j : V ⟶ twin.{u, v} p) => j x) (Assembly.embedding.map_injective k)
  exact absurd (congrArg ULift.down k') Bool.false_ne_true

/-- **A map from `U` to a modest object identifies the two elements**, since they have the same
name. -/
theorem twin_points_eq {Y : RealizabilityObject.{u, max u v} p} (hY : IsModestObject Y)
    (f : Assembly.quotientObject (twin.{u, v} p) ⟶ Y) :
    twinPoint false ≫ f = twinPoint true ≫ f := by
  obtain ⟨X, hX, ⟨i⟩⟩ := hY
  obtain ⟨h, hh⟩ := Assembly.embedding_full (f ≫ i.inv)
  obtain ⟨r, -, hr⟩ := h.tracked
  have e : h (ULift.up false) = h (ULift.up true) := by
    obtain ⟨b, hb, hb'⟩ := hr p.k (ULift.up false) rfl
    obtain ⟨c, hc, hc'⟩ := hr p.k (ULift.up true) rfl
    obtain rfl := Part.mem_unique hb hc
    exact hX.eq_of_realizes _ _ _ hb' hc'
  have k : ∀ b : Bool, twinPoint b ≫ f ≫ i.inv = Assembly.quotientMap (Assembly.constPoint _
      (Y := twin.{u, v} p) ⟨ULift.up b, p.k, p.k_mem, rfl⟩ ≫ h) := fun b => by
    rw [← hh]
    exact (Assembly.embedding.map_comp _ h).symm
  refine (cancel_mono i.inv).mp ?_
  rw [Category.assoc, Category.assoc, k, k]
  refine congrArg Assembly.quotientMap (Assembly.Hom.ext fun x => ?_)
  exact e

/-- **No map `Ω → Σ` fixes both endpoints.** -/
theorem not_exists_fixing_endpoints [Nontrivial A] :
    ¬ ∃ f : truthValues.{u, v} p ⟶ sigmaObject.{u, v} p,
      Truth.bot truthRepresentation.{u, v} ≫ f ≫ (sigmaTruth.{u, v} p).arrow =
        Truth.bot truthRepresentation.{u, v} ∧
      Truth.top truthRepresentation.{u, v} ≫ f ≫ (sigmaTruth.{u, v} p).arrow =
        Truth.top truthRepresentation.{u, v} := by
  rintro ⟨f, h₀, h₁⟩
  have : Mono (twinPoint.{u, v} (p := p) true) := globalOneIsTerminal.mono_from _
  let s : Assembly.quotientObject (twin.{u, v} p) ⟶ truthValues.{u, v} p :=
    Truth.name truthRepresentation.{u, v} (Subobject.mk (twinPoint true))
  have s₁ : twinPoint true ≫ s = toUnit _ ≫ Truth.top truthRepresentation.{u, v} :=
    Truth.eq_top_of_holds ((Truth.holds_name _ _ _).mpr (Subobject.mk_factors_self _))
  have s₀ : twinPoint false ≫ s = toUnit _ ≫ Truth.bot truthRepresentation.{u, v} :=
    Truth.eq_bot_of_not fun S e he => by
      rw [← Category.assoc] at he
      obtain ⟨g, hg⟩ := (Subobject.mk_factors_iff _ _).mp ((Truth.holds_name _ _ _).mp he)
      exact degenerate_of_twinPoint (g := e) (h := g) hg.symm
  have k := congrArg (· ≫ (sigmaTruth.{u, v} p).arrow) (twin_points_eq sigma_modest (s ≫ f))
  simp only [Category.assoc] at k
  rw [reassoc_of% s₀, reassoc_of% s₁, h₀, h₁] at k
  have hd : Truth.Degenerate truthRepresentation.{u, v} (globalOne.{u, v} p) := by
    rw [← Truth.holds_bot (toUnit _), k]
    exact Truth.holds_top _
  exact (degenerate_quotientObject_iff.mp hd).false PUnit.unit

end EffectiveDomainTheory.Relative
