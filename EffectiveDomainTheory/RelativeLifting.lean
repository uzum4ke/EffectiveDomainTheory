import EffectiveDomainTheory.RelativeAdequacy
import EffectiveDomainTheory.RelativePrinciples
import EffectiveDomainTheory.SearchableSquareCompat

/-!
# Domain lifting in the adequacy square of `RT(B, A)` (Corollary 26.6, Theorem 29.1)

"Lifting uses the tagged carrier": the presentation of `(D_r)⊥` has the basis `1 + B`
(Theorem 22.2). In `RT(B, A)` the hypotheses `⊥ ∈ Σ` and overtness of `2` hold
(`Relative.bot_mem_sigma`, `Relative.two_overt`). The remaining one is that `1 + B` is modest when
`B` is (`Relative.IsModestObject.onePlus`): it embeds into the assembly of tagged names
`Relative.tagged X`, with names `⟨K I, K⟩` for the new point and `⟨K, c⟩` for the element named
by `c`. As in Lemma 24.1, the algebra must have two distinct elements: over the one-element algebra
modest objects are subterminal, and `1 + 1` is not.

* `Relative.liftedPresentation Y` is a tracked presentation of the lifted domain of a tracked
  presentation `Y`. Its completion is `(D_r)⊥` (`liftedSemanticIso`) and its Kleisli splitting is
  the lifted algebra `L̃Σ A_r` (`liftedSplittingIso`), compatibly with the units
  (`liftedSplittingIso_eta`).
* `Relative.liftSplit` is `L̃Σ` on `A_Σ,sp`, and `Relative.liftTracked` the corresponding functor on
  `Ap_trk`. Kleisli splitting intertwines them, naturally in tracked rounded relations
  (`trackedLiftComparison`).
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality IndexedLogic InternalLogic

section General

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω : C} {ρ : SubobjectRepresentableBy Ω}
variable {T U X Y Z : C}

/-- A map out of a disjoint union is monic when its two restrictions are monic and disjoint. -/
theorem FiniteSums.IsDisjointUnion.mono_of_disjoint {i : X ⟶ U} {j : Y ⟶ U}
    (h : IsDisjointUnion ρ i j) {k : U ⟶ Z} (hi : Mono (i ≫ k)) (hj : Mono (j ≫ k))
    (hd : ∀ ⦃T : C⦄ (x : T ⟶ X) (y : T ⟶ Y), x ≫ i ≫ k = y ≫ j ≫ k → Truth.Degenerate ρ T) :
    Mono k where
  right_cancellation {T} z z' hz := by
    refine h.hom_ext_cases z (fun S e x hx => ?_) (fun S e y hy => ?_)
    · refine h.hom_ext_cases (e ≫ z') (fun V d x' hx' => ?_) (fun V d y' hy' => ?_)
      · have k₁ : d ≫ x = x' := (cancel_mono (i ≫ k)).mp (by
          rw [Category.assoc, ← reassoc_of% hx, ← reassoc_of% hx', hz])
        rw [hx, hx', ← k₁, Category.assoc]
      · refine eq_of_degenerate (hd (d ≫ x) y' ?_) _ _
        rw [Category.assoc, ← reassoc_of% hx, ← reassoc_of% hy', hz]
    · refine h.hom_ext_cases (e ≫ z') (fun V d x' hx' => ?_) (fun V d y' hy' => ?_)
      · refine eq_of_degenerate (hd x' (d ≫ y) ?_) _ _
        rw [Category.assoc, ← reassoc_of% hy, ← reassoc_of% hx', hz]
      · have k₁ : d ≫ y = y' := (cancel_mono (j ≫ k)).mp (by
          rw [Category.assoc, ← reassoc_of% hy, ← reassoc_of% hy', hz])
        rw [hy, hy', ← k₁, Category.assoc]

/-- `1 + B` is the disjoint union of the new least point and `B`. -/
theorem OnePlus.isDisjointUnion (P : OmegaCat ρ) :
    FiniteSums.IsDisjointUnion ρ (star P) (bar P) where
  mono_left := isTerminalTensorUnit.mono_from _
  mono_right := bar_mono
  disjoint T x y h := degenerate_of_bar_le_star (a := y) (by
    rw [← h, toUnit_unique x (toUnit T)]
    exact (obj P).refl _)
  cover R hs hb := eq_top_iff.mpr (le_iff_holds.mpr fun T z _ => by
    have k := OnePlus.cases z (pull z R)
      (fun S e b hz => by rw [holds_pull, hz]; exact holds_precomp hb b)
      (fun S e hz => by rw [holds_pull, hz]; exact holds_precomp hs _)
    rwa [holds_pull, Category.id_comp] at k)

end General

namespace Relative

open EffectiveTopos EffectiveTopos.Computability EffectiveTopos.Realizability
open EffectiveTopos.RealizabilityObject
open PartialCombinatoryAlgebra (Term)
open SearchablePresentation

variable {A : Type u} {p : RelativePCA A}

/-! ## Tagged names -/

/-- The assembly `1 + X` with tagged names. -/
def tagged (X : Assembly.{u, v} p) : Assembly.{u, v} p where
  Carrier := Option X
  realizes a z := z.elim (a = p.pair p.falsehood p.k) fun x =>
    ∃ c, X.realizes c x ∧ a = p.pair p.k c
  inhabited z := match z with
    | none => ⟨_, rfl⟩
    | some x => let ⟨c, hc⟩ := X.inhabited x; ⟨_, c, hc, rfl⟩

/-- The program `λc. ⟨K, c⟩`. -/
def tagCode (p : RelativePCA A) : A :=
  p.abstract (0 : Fin 1) (fun _ => p.k)
    (Term.pair p.toPartialCombinatoryAlgebra (.atom p.k) (.var 0))

theorem app_tagCode (c : A) : p.app (tagCode p) c = Part.some (p.pair p.k c) := by
  simp [tagCode, p.app_abstract, PartialCombinatoryAlgebra.evaluate]

theorem tagCode_mem : tagCode p ∈ p.permitted :=
  RelativePCA.abstract_mem _ (fun _ => p.k_mem)
    (RelativePCA.AtomsIn.pair (RelativePCA.AtomsIn.atom p.k_mem) RelativePCA.AtomsIn.var)

/-- The inclusion `X → 1 + X`. -/
def taggedSome (X : Assembly.{u, v} p) : X ⟶ tagged X where
  toFun := some
  tracked := ⟨tagCode p, tagCode_mem, fun c x hc =>
    ⟨p.pair p.k c, by rw [app_tagCode]; exact Part.mem_some _, c, hc, rfl⟩⟩

/-- The new point of `1 + X`. -/
def taggedNone (X : Assembly.{u, v} p) : (tagged X).Point :=
  ⟨none, p.pair p.falsehood p.k, RelativePCA.pair_mem RelativePCA.falsehood_mem p.k_mem, rfl⟩

private theorem pair_injective {a b c d : A} (h : p.pair a b = p.pair c d) : a = c ∧ b = d := by
  have h₁ := congrArg (fun x => p.app p.first x) h
  have h₂ := congrArg (fun x => p.app p.second x) h
  simp only [PartialCombinatoryAlgebra.first_pair, PartialCombinatoryAlgebra.second_pair] at h₁ h₂
  exact ⟨Part.some_injective h₁, Part.some_injective h₂⟩

/-- Tagged names determine the tag and the element. -/
instance [Nontrivial A] (X : Assembly.{u, v} p) [X.IsModest] : (tagged X).IsModest where
  eq_of_realizes a z w hz hw := by
    have ht : p.k ≠ p.falsehood := fun h => Bool.noConfusion
      (bit_injective (p := p) (a₁ := true) (a₂ := false) h)
    match z, w, hz, hw with
    | none, none, _, _ => rfl
    | none, some y, hz, ⟨c, _, hc⟩ => exact absurd (pair_injective (hz.symm.trans hc)).1.symm ht
    | some x, none, ⟨c, _, hc⟩, hw => exact absurd (pair_injective (hc.symm.trans hw)).1 ht
    | some x, some y, ⟨c, hx, hc⟩, ⟨d, hy, hd⟩ =>
      have e := (pair_injective (hc.symm.trans hd)).2
      exact congrArg some (Assembly.IsModest.eq_of_realizes c x y hx (e ▸ hy))

instance (X : Assembly.{u, v} p) : Mono (taggedSome X) :=
  Assembly.mono_of_injective _ fun _ _ h => Option.some_injective _ h

/-- The new point, as a global element of `RT(B, A)`. -/
def taggedPoint (X : Assembly.{u, max u v} p) : 𝟙_ (RealizabilityObject.{u, max u v} p) ⟶
    Assembly.quotientObject (tagged X) :=
  globalOneIsTerminal.from _ ≫
    Assembly.quotientMap (Assembly.constPoint (Assembly.partitionedUnit p) (taggedNone X))

/-- The new point is not in `X`. -/
theorem degenerate_of_taggedPoint {X : Assembly.{u, max u v} p}
    {S : RealizabilityObject.{u, max u v} p} {g : S ⟶ 𝟙_ (RealizabilityObject.{u, max u v} p)}
    {h : S ⟶ Assembly.quotientObject X}
    (e : g ≫ taggedPoint.{u, v} X = h ≫ Assembly.quotientMap (taggedSome X)) :
    Truth.Degenerate truthRepresentation.{u, v} S := by
  obtain ⟨V, _, q, hq⟩ := exists_partitioned_cover S
  refine Truth.Degenerate.of_cover q (degenerate_quotientObject_iff.mpr ⟨fun x => ?_⟩)
  obtain ⟨l, hl⟩ := Assembly.embedding_full
    (q ≫ g ≫ globalOneIsTerminal.from (𝟙_ (RealizabilityObject.{u, max u v} p)))
  obtain ⟨m, hm⟩ := Assembly.embedding_full (q ≫ h)
  have k : Assembly.quotientMap (l ≫ Assembly.constPoint _ (taggedNone X)) =
      Assembly.quotientMap (m ≫ taggedSome X) := by
    refine (Assembly.embedding.map_comp l _).trans (Eq.trans ?_
      (Assembly.embedding.map_comp m _).symm)
    change Assembly.quotientMap l ≫ Assembly.quotientMap _ =
      Assembly.quotientMap m ≫ Assembly.quotientMap _
    rw [hl, hm, Category.assoc, Category.assoc, Category.assoc, ← e, taggedPoint]
  have k' : (none : Option X) = some (m x) :=
    congrArg (fun (j : V ⟶ tagged X) => j x) (Assembly.embedding.map_injective k)
  exact absurd k' (Option.some_ne_none _).symm

/-- **`1 + B` is modest when `B` is.** -/
theorem IsModestObject.onePlus [Nontrivial A]
    {P : OmegaCat (truthRepresentation.{u, v} (p := p))} (hP : IsModestObject P.carrier) :
    IsModestObject (OnePlus.obj P).carrier := by
  obtain ⟨X, _, ⟨e⟩⟩ := hP
  have hm : Mono (Assembly.quotientMap (taggedSome X)) := by
    change Mono (Assembly.embedding.map (taggedSome X))
    infer_instance
  obtain ⟨k, h₁, h₂⟩ := (OnePlus.isDisjointUnion P).exists_desc (taggedPoint.{u, v} X)
    (e.inv ≫ Assembly.quotientMap (taggedSome X))
  have : Mono k := (OnePlus.isDisjointUnion P).mono_of_disjoint
    (by rw [h₁]; exact isTerminalTensorUnit.mono_from _) (by rw [h₂]; infer_instance)
    fun T x y h => by
      rw [h₁, h₂, ← Category.assoc y] at h
      exact degenerate_of_taggedPoint h
  exact IsModestObject.of_mono k ⟨tagged X, inferInstance, ⟨Iso.refl _⟩⟩

/-! ## The one-element algebra -/

/-- The terminal object of `RT(B, A)` is not degenerate. -/
theorem not_degenerate_tensorUnit :
    ¬ Truth.Degenerate truthRepresentation.{u, v} (𝟙_ (RealizabilityObject.{u, max u v} p)) :=
  fun h => (degenerate_quotientObject_iff.mp (h.comp (toUnit (globalOne.{u, v} p)))).false
    PUnit.unit

/-- Over the one-element algebra, `1 + B` is not modest when `B` has a global point: the new
point and the old one are distinct, while a modest object is subterminal (Lemma 24.1). -/
theorem not_modest_onePlus [Subsingleton A] {P : OmegaCat (truthRepresentation.{u, v} (p := p))}
    (b : 𝟙_ (RealizabilityObject.{u, max u v} p) ⟶ P.carrier) :
    ¬ IsModestObject (OnePlus.obj P).carrier := fun h =>
  not_degenerate_tensorUnit ((OnePlus.isDisjointUnion P).disjoint (𝟙 _) b
    (IsModestObject.subterminal h _ _))

/-- **The lifting clause of Corollary 26.6 and Theorem 29.1 needs a nondegenerate pca.** Over the
one-element algebra the one-point basis is modest, but its lift `1 + 1` is not. So `A_Σ,sp` is not
closed under `L̃Σ` there, and the hypothesis `[Nontrivial A]` below cannot be dropped. -/
theorem not_modest_onePlus_unit [Subsingleton A] :
    IsModestObject (OmegaCat.unitCategory (truthRepresentation.{u, v} (p := p))).carrier ∧
      ¬ IsModestObject
        (OnePlus.obj (OmegaCat.unitCategory (truthRepresentation.{u, v} (p := p)))).carrier :=
  ⟨IsModestObject.tensorUnit p, not_modest_onePlus (𝟙 _)⟩

/-! ## The lifting clause -/

variable [Nontrivial A]

/-- The lifted presentation `1 + B` of an internal presentation, in `RT(B, A)`. -/
abbrev onePlusMod (P : ApMod.{u, v} p) : ApMod.{u, v} p :=
  ⟨SearchablePresentation.onePlus _ bot_mem_sigma two_overt P.obj, P.property.onePlus⟩

/-- **Corollary 26.6 and Theorem 29.1**, domain lifting: a tracked presentation of the lifted
domain. -/
def liftedPresentation (Y : ApTrk.{u, v} p) : ApTrk.{u, v} p :=
  (trackedApprox.{u, v} p).objPreimage (onePlusMod ((trackedApprox.{u, v} p).obj Y))

/-- It presents `1 + B`. -/
def liftedPresentationIso (Y : ApTrk.{u, v} p) :
    interpretAp p (liftedPresentation Y) ≅
      SearchablePresentation.onePlus _ bot_mem_sigma two_overt (interpretAp p Y) :=
  (ObjectProperty.ι _).mapIso ((trackedApprox.{u, v} p).objObjPreimageIso
    (onePlusMod ((trackedApprox.{u, v} p).obj Y)))

/-- **Corollary 26.6**, domain lifting: its completion is `(D_r)⊥`. -/
def liftedSemanticIso (Y : ApTrk.{u, v} p) :
    (toEffective (rosoliniDominance.{u, v} (p := p))).obj (interpretAp p (liftedPresentation Y)) ≅
      EffectiveDcpo.ofObservedDcpo.obj
        (Partial.observed ((interpretAp p Y).pres.observed rosoliniDominance)) :=
  (toEffective _).mapIso (liftedPresentationIso Y) ≪≫
    onePlusEffectiveIso _ bot_mem_sigma two_overt (interpretAp p Y)

variable (L : ∀ Y : RealizabilityObject.{u, max u v} p,
  PartialMapClassifier truthRepresentation.{u, v} (sigmaTruth.{u, v} p) Y)

/-- **Theorem 29.1**, domain lifting in `RT(B, A)`: its Kleisli splitting is `L̃Σ A_r`. -/
def liftedSplittingIso (Y : ApTrk.{u, v} p) :
    (kleisliSplitting (rosoliniDominance.{u, v} (p := p))).obj
        (interpretAp p (liftedPresentation Y)) ≅
      (Partial.algebraMonad rosoliniDominance L).obj
        ((kleisliSplitting rosoliniDominance).obj (interpretAp p Y)) :=
  (kleisliSplitting _).mapIso (liftedPresentationIso Y) ≪≫
    onePlusSplittingIso _ bot_mem_sigma two_overt (interpretAp p Y) L

/-! ### Lifting as a functor -/

/-- `A_Σ,sp` is closed under `L̃Σ`. -/
theorem split_lift (X : SplitMod.{u, v} p) : ∃ P : RTSearchable.{u, v} p,
    modest.{u, v} p P.pres.B.carrier ∧ Nonempty ((kleisliSplitting _).obj P ≅
      (Partial.algebraMonad rosoliniDominance L).obj X.obj) := by
  obtain ⟨P, hP, ⟨e⟩⟩ := X.property
  exact ⟨_, IsModestObject.onePlus hP, ⟨onePlusSplittingIso _ bot_mem_sigma two_overt P L ≪≫
    (Partial.algebraMonad rosoliniDominance L).mapIso e⟩⟩

/-- `L̃Σ` on `A_Σ,sp`. -/
def liftSplit : SplitMod.{u, v} p ⥤ SplitMod.{u, v} p :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ (Partial.algebraMonad rosoliniDominance L).toFunctor)
    (split_lift L)

/-- Domain lifting of tracked presentations, on tracked rounded relations. -/
def liftTracked : ApTrk.{u, v} p ⥤ ApTrk.{u, v} p :=
  (trackedSplittingEquiv.{u, v} p).functor ⋙ liftSplit L ⋙ (trackedSplittingEquiv.{u, v} p).inverse

/-- **Theorem 29.1**, domain lifting on arrows: the presentation of domains carries lifting of
tracked presentations to `L̃Σ`, naturally in tracked rounded relations. -/
def trackedLiftComparison : liftTracked.{u, v} L ⋙ (trackedSplittingEquiv.{u, v} p).functor ≅
    (trackedSplittingEquiv.{u, v} p).functor ⋙ liftSplit L :=
  Functor.isoWhiskerLeft ((trackedSplittingEquiv.{u, v} p).functor ⋙ liftSplit L)
      (trackedSplittingEquiv.{u, v} p).counitIso ≪≫ Functor.rightUnitor _

end Relative

end EffectiveDomainTheory
