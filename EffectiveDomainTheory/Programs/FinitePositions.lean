import EffectiveDomainTheory.Programs.NamedSignatures
import EffectiveDomainTheory.PartialFunctions.RelativePrinciples
import EffectiveDomainTheory.Semidecidability.Compactness

/-!
# The argument positions of a signature are uniformly finite (Construction 40.4)

"Sequence the partial arguments": the strength of `L` gives `seq : ∏ₖ L X_{sₖ} → L (∏ₖ X_{sₖ})`,
"its extent is the conjunction of the argument extents". For a named signature with arbitrarily many
constructors the product is taken over the positions of a varying constructor. The conjunction is
then a universal quantifier along the arity map `Pos → Op`, and it is semidecidable since the
positions of `r` are the numbers below the arity of `r`, uniformly in `r`.

* `natMap`: the numeral-valued maps of names; `natMap_zero`, `natMap_succ`, `natMap_add`.
* `factors_lt_natMap`: on names, the strict order of `N` is the order of the numbers.
* `isPullback_positions`: the arity map is the base change of `Fin(n) → N` along the arity.
* `relativelyCompact_positions`: the arity map is relatively `Σ`-compact, by Lemma 6.6.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v

namespace EffectiveDomainTheory.Relative

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos EffectiveTopos.Computability EffectiveTopos.Realizability
open EffectiveTopos.RealizabilityObject
open Programs TermSignature

variable {A : Type u} {p : RelativePCA A}
variable {X Y : Type (max u v)} [Named p X] [Named p Y]

/-- A tracked number-valued function as a map into `N`. -/
def natMap (f : X → ℕ) (hf : Tracked p f) : Names.{u, v} p X ⟶ (modelNumerals.{u, v} p).N :=
  mapNames.{u, v} (Y := ULift.{max u v} ℕ) (fun x => ULift.up (f x)) hf

theorem comp_natMap {g : Y → X} (hg : Tracked p g) {f : X → ℕ} (hf : Tracked p f) :
    mapNames.{u, v} g hg ≫ natMap.{u, v} f hf = natMap.{u, v} (fun y => f (g y)) (hf.comp hg) :=
  mapNames_comp hg (g := fun x => (ULift.up (f x) : ULift.{max u v} ℕ)) hf

theorem natMap_congr {f g : X → ℕ} {hf : Tracked p f} {hg : Tracked p g} (h : ∀ x, f x = g x) :
    natMap.{u, v} f hf = natMap.{u, v} g hg :=
  mapNames_congr _ _ fun x => congrArg ULift.up (h x)

theorem natMap_injective {f g : X → ℕ} {hf : Tracked p f} {hg : Tracked p g}
    (h : natMap.{u, v} f hf = natMap.{u, v} g hg) (x : X) : f x = g x :=
  congrArg ULift.down (mapNames_injective.{u, v} (Y := ULift.{max u v} ℕ) h x)

theorem exists_natMap (f : Names.{u, v} p X ⟶ (modelNumerals.{u, v} p).N) :
    ∃ (g : X → ℕ) (hg : Tracked p g), natMap.{u, v} g hg = f := by
  obtain ⟨g, hg, e⟩ := exists_mapNames.{u, v} (Y := ULift.{max u v} ℕ) f
  exact ⟨fun x => (g x).down, hg, e⟩

theorem natMap_zero : natMap.{u, v} (fun _ : X => 0) (Tracked.const (numeral_mem p 0)) =
    (modelNumerals.{u, v} p).zeroAt _ := by
  let t : assemblyOf p X ⟶ Assembly.partitionedUnit.{u, max u v} p :=
    (Assembly.partitionedUnitIsTerminal (p := p)).from _
  have e : natMap.{u, v} (fun _ : X => 0) (Tracked.const (numeral_mem p 0)) =
      Assembly.quotientMap t ≫ numeralZero.{u, v} p := by
    change Assembly.embedding.map _ = Assembly.embedding.map _ ≫ Assembly.embedding.map _
    rw [← Assembly.embedding.map_comp]
    rfl
  rw [e]
  refine Eq.trans ?_ (Category.assoc _ _ _)
  exact congrArg (· ≫ numeralZero.{u, v} p) (globalOneIsTerminal.hom_ext _ _)

theorem natMap_succ {f : X → ℕ} (hf : Tracked p f) :
    natMap.{u, v} f hf ≫ (modelNumerals.{u, v} p).succ =
      natMap.{u, v} (fun x => f x + 1) (Tracked.succ.comp hf) := by
  change Assembly.embedding.map _ ≫ Assembly.embedding.map _ = Assembly.embedding.map _
  rw [← Assembly.embedding.map_comp]
  rfl

/-- **Addition on names is addition of numbers.** -/
theorem natMap_add {f g : X → ℕ} (hf : Tracked p f) (hg : Tracked p g) :
    lift (natMap.{u, v} f hf) (natMap.{u, v} g hg) ≫ (modelNumerals.{u, v} p).add =
      natMap.{u, v} (fun x => f x + g x) (Tracked.add.comp (hf.pair hg)) := by
  -- pairs of numbers name the pairs of `N ⊗ N`
  let 𝒩 := modelNumerals.{u, v} p
  let M := ULift.{max u v} ℕ × ULift.{max u v} ℕ
  let π₁ : Names.{u, v} p M ⟶ 𝒩.N := natMap (fun z => z.1.down) Tracked.fst
  let π₂ : Names.{u, v} p M ⟶ 𝒩.N := natMap (fun z => z.2.down) Tracked.snd
  let κ : Names.{u, v} p M ⟶ 𝒩.N ⊗ 𝒩.N := lift π₁ π₂
  have point : ∀ {W : Type (max u v)} [Named p W] {a b : W → ℕ} (ha : Tracked p a)
      (hb : Tracked p b), mapNames.{u, v} (fun w => ((ULift.up (a w), ULift.up (b w)) : M))
        (ha.pair hb) ≫ κ = lift (natMap.{u, v} a ha) (natMap.{u, v} b hb) := by
    intro W _ a b ha hb
    rw [comp_lift]
    exact congrArg₂ lift (comp_natMap _ _) (comp_natMap _ _)
  have : IsIso κ := by
    have hm : Mono κ := ⟨fun {T} s t h => by
      obtain ⟨W, _, c, _⟩ := exists_names.{u, v} T
      rw [← cancel_epi c]
      obtain ⟨s', hs, es⟩ := exists_mapNames.{u, v} (c ≫ s)
      obtain ⟨t', ht, et⟩ := exists_mapNames.{u, v} (c ≫ t)
      have k : mapNames.{u, v} s' hs ≫ κ = mapNames.{u, v} t' ht ≫ κ := by
        rw [es, et, Category.assoc, Category.assoc, h]
      have k₁ := congrArg (· ≫ fst _ _) k
      have k₂ := congrArg (· ≫ snd _ _) k
      simp only [κ, Category.assoc, lift_fst, lift_snd] at k₁ k₂
      rw [comp_natMap, comp_natMap] at k₁ k₂
      rw [← es, ← et]
      exact mapNames_congr _ _ fun w => Prod.ext (ULift.down_injective (natMap_injective k₁ w))
        (ULift.down_injective (natMap_injective k₂ w))⟩
    obtain ⟨W, _, c, _⟩ := exists_names.{u, v} (𝒩.N ⊗ 𝒩.N)
    obtain ⟨a, ha, ea⟩ := exists_natMap.{u, v} (c ≫ fst _ _)
    obtain ⟨b, hb, eb⟩ := exists_natMap.{u, v} (c ≫ snd _ _)
    have e : mapNames.{u, v} (fun w => ((ULift.up (a w), ULift.up (b w)) : M)) (ha.pair hb) ≫ κ =
        c := by
      refine (point ha hb).trans ?_
      rw [ea, eb]
      exact CartesianMonoidalCategory.hom_ext _ _ (lift_fst _ _) (lift_snd _ _)
    have : IsRegularEpi (mapNames.{u, v} (fun w => ((ULift.up (a w), ULift.up (b w)) : M))
      (ha.pair hb) ≫ κ) := by rw [e]; infer_instance
    have : IsRegularEpi κ := isRegularEpi_of_comp
      (mapNames.{u, v} (fun w => ((ULift.up (a w), ULift.up (b w)) : M)) (ha.pair hb)) κ
    exact isIso_of_mono_of_strongEpi κ
  have tplus : Tracked p (fun z : M => z.1.down + z.2.down) :=
    Tracked.add.comp (f := fun z : M => (z.1.down, z.2.down)) (Tracked.id (X := M))
  let plus : 𝒩.N ⊗ 𝒩.N ⟶ 𝒩.N := inv κ ≫ natMap (fun z : M => z.1.down + z.2.down) tplus
  have hplus : ∀ {W : Type (max u v)} [Named p W] {a b : W → ℕ} (ha : Tracked p a)
      (hb : Tracked p b), lift (natMap.{u, v} a ha) (natMap.{u, v} b hb) ≫ plus =
        natMap.{u, v} (fun w => a w + b w) (Tracked.add.comp (ha.pair hb)) := by
    intro W _ a b ha hb
    rw [← point ha hb, Category.assoc, IsIso.hom_inv_id_assoc]
    exact comp_natMap _ _
  refine Eq.trans ?_ (hplus hf hg)
  refine 𝒩.induction_eq (f := 𝒩.add) (g := plus) (fun T γ => ?_) (fun T n γ h => ?_) _ _
  · obtain ⟨W, _, c, _⟩ := exists_names.{u, v} T
    obtain ⟨b, hb, eb⟩ := exists_natMap.{u, v} (c ≫ γ)
    rw [← cancel_epi c, ← Category.assoc, ← Category.assoc, comp_lift, 𝒩.comp_zeroAt, ← eb,
      𝒩.zero_add, ← natMap_zero, hplus]
    exact natMap_congr fun w => (Nat.zero_add _).symm
  · obtain ⟨W, _, c, _⟩ := exists_names.{u, v} T
    obtain ⟨a, ha, ea⟩ := exists_natMap.{u, v} (c ≫ n)
    obtain ⟨b, hb, eb⟩ := exists_natMap.{u, v} (c ≫ γ)
    have h' : lift (natMap.{u, v} a ha) (natMap.{u, v} b hb) ≫ 𝒩.add =
        lift (natMap.{u, v} a ha) (natMap.{u, v} b hb) ≫ plus := by
      rw [ea, eb, ← comp_lift, Category.assoc, Category.assoc, h]
    rw [← cancel_epi c, ← Category.assoc, ← Category.assoc, comp_lift, ← Category.assoc, ← ea, ← eb,
      𝒩.succ_add, h', hplus, natMap_succ, natMap_succ, hplus]
    exact natMap_congr fun w => by omega

/-- **On names the strict order of `N` is the order of the numbers.** -/
theorem factors_lt_natMap {i k : X → ℕ} (hi : Tracked p i) (hk : Tracked p k) :
    (modelNumerals.{u, v} p).lt.Factors (lift (natMap.{u, v} i hi) (natMap.{u, v} k hk)) ↔
      ∀ x, i x < k x := by
  let 𝒩 := modelNumerals.{u, v} p
  refine (𝒩.factors_lt _ _).trans ⟨?_, fun h => ?_⟩
  · rintro ⟨S, e, _, d, hd⟩ x
    obtain ⟨W, _, c, _⟩ := exists_names.{u, v} S
    obtain ⟨g, hg, eg⟩ := exists_mapNames.{u, v} (c ≫ e)
    obtain ⟨d', hd', ed⟩ := exists_natMap.{u, v} (c ≫ d)
    -- every name is hit by the cover
    have : IsRegularEpi (c ≫ e) := isRegularEpi_comp _ _
    obtain ⟨s, hs⟩ := names_projective (c ≫ e) (𝟙 (Names.{u, v} p X))
    obtain ⟨s, ts, rfl⟩ := exists_mapNames.{u, v} s
    have hgs : g (s x) = x := by
      rw [← eg, mapNames_comp, ← mapNames_id] at hs
      exact mapNames_injective hs x
    have k₁ := congrArg (c ≫ ·) hd
    rw [← Category.assoc, comp_lift, ← ed, ← Category.assoc, ← Category.assoc, ← eg,
      ← Category.assoc c e, ← eg, comp_natMap, comp_natMap, natMap_succ, natMap_add] at k₁
    have k₂ := natMap_injective k₁ (s x)
    simp only [hgs] at k₂
    omega
  · have hd : Tracked p (fun x => k x - (i x + 1)) :=
      tracked_monus.comp (hk.pair (Tracked.succ.comp hi))
    refine IndexedLogic.Locally.here ⟨natMap.{u, v} _ hd, ?_⟩
    rw [Category.id_comp, Category.id_comp, natMap_succ, natMap_add]
    exact natMap_congr fun x => by have := h x; omega

variable {I : Type} {R : Type (max u v)} {G : TreeSignature I R}
variable [Named p I] [Named p R] [Named p G.Srt] (hG : TrackedSignature p G)

/-- The arity of a constructor. -/
def arity : Names.{u, v} p R ⟶ (modelNumerals.{u, v} p).N :=
  natMap (fun r => (G.dom r).length) (tracked_length.comp hG.dom)

/-- **The argument positions are the numbers below the arity**, uniformly in the constructor. -/
theorem isPullback_positions : ∃ a : Names.{u, v} p (Position G) ⟶
      ((modelNumerals.{u, v} p).lt : RealizabilityObject.{u, max u v} p),
    IsPullback a (namedSignature.{u, v} hG).ar (modelNumerals.{u, v} p).finFamily
      (arity.{u, v} hG) := by
  let 𝒩 := modelNumerals.{u, v} p
  have hj : Tracked p (fun z : Position G => z.1.2) := Tracked.snd.comp Tracked.subtypeVal
  have hn : Tracked p (fun z : Position G => (G.dom z.1.1).length) :=
    (tracked_length.comp hG.dom).comp tracked_positionOp
  have hlt : 𝒩.lt.Factors (lift (natMap.{u, v} _ hj) (natMap.{u, v} _ hn)) :=
    (factors_lt_natMap hj hn).mpr fun z => z.2
  let a := 𝒩.lt.factorThru _ hlt
  have ea : a ≫ 𝒩.lt.arrow = lift (natMap.{u, v} _ hj) (natMap.{u, v} _ hn) :=
    Subobject.factorThru_arrow _ _ _
  have w : a ≫ 𝒩.finFamily = (namedSignature.{u, v} hG).ar ≫ arity.{u, v} hG := by
    rw [← Category.assoc, ea, lift_snd]
    exact (comp_natMap (tracked_positionOp (p := p) (G := G))
      (tracked_length.comp hG.dom)).symm
  refine ⟨a, ?_⟩
  let κ := pullback.lift _ _ w
  have hκ : Mono κ := ⟨fun {T} s t h => by
    obtain ⟨W, _, c, _⟩ := exists_names.{u, v} T
    rw [← cancel_epi c]
    obtain ⟨s', hs, es⟩ := exists_mapNames.{u, v} (c ≫ s)
    obtain ⟨t', ht, et⟩ := exists_mapNames.{u, v} (c ≫ t)
    have k : mapNames.{u, v} s' hs ≫ κ = mapNames.{u, v} t' ht ≫ κ := by
      rw [es, et, Category.assoc, Category.assoc, h]
    have k₁ := congrArg (· ≫ pullback.fst _ _ ≫ 𝒩.lt.arrow ≫ fst _ _) k
    have k₂ := congrArg (· ≫ pullback.snd _ _) k
    simp only [κ, Category.assoc, pullback.lift_fst_assoc, pullback.lift_snd] at k₁ k₂
    rw [reassoc_of% ea, lift_fst, comp_natMap, comp_natMap] at k₁
    rw [mapNames_comp, mapNames_comp] at k₂
    rw [← es, ← et]
    exact mapNames_congr _ _ fun x => Subtype.ext
      (Prod.ext (mapNames_injective k₂ x) (natMap_injective k₁ x))⟩
  obtain ⟨W, _, c, _⟩ := exists_names.{u, v} (pullback 𝒩.finFamily (arity.{u, v} hG))
  obtain ⟨j, tj, ej⟩ := exists_natMap.{u, v} (c ≫ pullback.fst _ _ ≫ 𝒩.lt.arrow ≫ fst _ _)
  obtain ⟨r, tr, er⟩ := exists_mapNames.{u, v} (Y := R) (c ≫ pullback.snd _ _)
  have en : natMap.{u, v} (fun x => (G.dom (r x)).length) ((tracked_length.comp hG.dom).comp tr) =
      c ≫ pullback.fst _ _ ≫ 𝒩.lt.arrow ≫ snd _ _ := by
    have k : c ≫ pullback.fst 𝒩.finFamily (arity.{u, v} hG) ≫ 𝒩.finFamily =
        (c ≫ pullback.snd 𝒩.finFamily (arity.{u, v} hG)) ≫ arity.{u, v} hG := by
      rw [pullback.condition, Category.assoc]
    rw [← er] at k
    exact (comp_natMap tr _).symm.trans k.symm
  have hlt' : ∀ x, j x < (G.dom (r x)).length := by
    refine (factors_lt_natMap.{u, v} tj ((tracked_length.comp hG.dom).comp tr)).mp ?_
    have k : lift (natMap.{u, v} j tj) (natMap.{u, v} _ ((tracked_length.comp hG.dom).comp tr)) =
        (c ≫ pullback.fst _ _) ≫ 𝒩.lt.arrow := by
      rw [ej, en]
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · rw [lift_fst, Category.assoc, Category.assoc]
      · rw [lift_snd, Category.assoc, Category.assoc]
    rw [k]
    exact Subobject.factors_comp_arrow _
  have hm : Tracked p (fun x => (⟨(r x, j x), hlt' x⟩ : Position G)) :=
    Tracked.subtypeMk (tr.pair tj) hlt'
  have e : mapNames.{u, v} _ hm ≫ κ = c := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, ← cancel_mono 𝒩.lt.arrow, Category.assoc, ea,
        comp_lift, comp_natMap, comp_natMap]
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · rw [lift_fst, Category.assoc, Category.assoc, ← ej]
      · rw [lift_snd, Category.assoc, Category.assoc, ← en]
    · rw [Category.assoc, pullback.lift_snd, ← er]
      exact mapNames_comp _ _
  have : IsRegularEpi (mapNames.{u, v} _ hm ≫ κ) := by rw [e]; infer_instance
  have : IsRegularEpi κ := isRegularEpi_of_comp (mapNames.{u, v} _ hm) κ
  have : IsIso κ := isIso_of_mono_of_strongEpi κ
  exact IsPullback.of_iso_pullback ⟨w⟩ (asIso κ) (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)

/-- **The arity map is relatively `Σ`-compact**: a conjunction over the argument positions of a
varying constructor is semidecidable. -/
theorem relativelyCompact_positions : RelativelyCompact truthRepresentation (sigmaTruth.{u, v} p)
    (namedSignature.{u, v} hG).ar :=
  let ⟨_, h⟩ := isPullback_positions hG
  (NumeralObject.relativelyCompact_fin isRosolini).of_isPullback h

end EffectiveDomainTheory.Relative
