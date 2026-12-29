import EffectiveDomainTheory.Programs.PresentationEnhancement
import EffectiveDomainTheory.PartialFunctions.RelativePrinciples
import EffectiveDomainTheory.Realizers.RelativeAdequacy
import EffectiveDomainTheory.DomainTheory.RoundedSeparation
import EffectiveDomainTheory.PartialFunctions.Recursion.RecursionWitnesses

/-!
# Presentation enhancement in relative realizability (§38)

* `EffectiveBasis.searchPoints_faithful`: `PtΣ` is faithful on the effective dcpos with an effective
  basis, from Proposition 20.5.
* `Relative.enoughRegularProjectives`, `regularProjective_tensor`, `regularProjective_ctx`: every
  object of `RT(B, A)` has a projective cover, and finite products of projectives are projective.
* `Relative.regularProjective_semidecidable`: the domain of a `Σ`-partial map on a projective object
  is projective. First-hit search gives the section.
* `Relative.exists_adequate`: a `Σ`-partial operation has a partial implementation on names, with
  the exact domain, along every cover of its output object.
* `Relative.denotationEquivalence`: **Theorem 38.21**. `Relative.semanticEquivalence`:
  **Theorem 38.21**, for every full subcategory of effective dcpos.
* `Relative.exists_dagger_implementation`: **equation (38.3)**.
* `Relative.exists_implementedPresentation`: every semantic model of a computational signature has
  an implemented presentation on any projective covers of its sorts (Definition 38.20,
  Theorem 38.21). `ImplementedPresentation.total_agree` and `partial_agree` compare two choices on
  common refinements.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v w w'

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality IndexedLogic CoherentSignature

/-! ## Generic preliminaries -/

section Generic

variable {C : Type w} [Category.{w'} C]

/-- A retract of a projective object is projective. -/
theorem RegularProjective.of_retract {X Y : C} (h : RegularProjective Y) (s : X ⟶ Y) (r : Y ⟶ X)
    (hs : s ≫ r = 𝟙 X) : RegularProjective X := by
  intro Z W e _ f
  obtain ⟨g, hg⟩ := h e (r ≫ f)
  exact ⟨s ≫ g, by rw [Category.assoc, hg, reassoc_of% hs]⟩

/-- A projective object is a retract of each of its covers. -/
theorem RegularProjective.exists_section {X Y : C} (h : RegularProjective X) (q : Y ⟶ X)
    [IsRegularEpi q] : ∃ s : X ⟶ Y, s ≫ q = 𝟙 X := h q (𝟙 X)

variable [Regular C] [CartesianMonoidalCategory C] {Ω : C} {ρ : SubobjectRepresentableBy Ω}
variable {σ : Subobject Ω} {hD : IsDominance ρ σ} {L : ∀ A : C, PartialMapClassifier ρ σ A}

namespace ImplementedPresentation

variable {S : ComputationalSignature} {M : SemanticModel L S}

/-- **Theorem 38.21**, independence of the choices for total operations. On common refinements of
two systems of covers, two implementations of a total operation have the same denotation. -/
theorem total_agree (I J : ImplementedPresentation hD L M) {R : S.Sorts → C}
    (a : ∀ s, R s ⟶ I.names s) (b : ∀ s, R s ⟶ J.names s)
    (h : ∀ s, a s ≫ I.cover s = b s ≫ J.cover s) (ω : S.Total) :
    (ctxMap a _ ≫ I.total ω) ≫ I.cover _ = (ctxMap b _ ≫ J.total ω) ≫ J.cover _ := by
  rw [Category.assoc, Category.assoc, I.total_comm, J.total_comm, ← Category.assoc,
    ← Category.assoc, ← ctxMap_comp, ← ctxMap_comp]
  simp only [h]

/-- **Theorem 38.21**, independence of the choices for partial operations: the two partial maps of
names have the same domain and denote the same values. -/
theorem partial_agree (I J : ImplementedPresentation hD L M) {R : S.Sorts → C}
    (a : ∀ s, R s ⟶ I.names s) (b : ∀ s, R s ⟶ J.names s)
    (h : ∀ s, a s ≫ I.cover s = b s ≫ J.cover s) (ω : S.Partial) :
    (ctxMap a _ ≫ I.partialOp ω) ≫ (PartialMapClassifier.liftingFunctor hD L).map (I.cover _) =
      (ctxMap b _ ≫ J.partialOp ω) ≫
        (PartialMapClassifier.liftingFunctor hD L).map (J.cover _) := by
  rw [Category.assoc, Category.assoc, I.partial_comm, J.partial_comm, ← Category.assoc,
    ← Category.assoc, ← ctxMap_comp, ← ctxMap_comp]
  simp only [h]

end ImplementedPresentation

variable [MonoidalClosed C]

namespace EffectiveBasis

variable (hD : IsDominance ρ σ) (M : ObjectProperty C)

/-- `PtΣ` on the effective dcpos with an effective basis with basis in `M`. With `M = ⊤` this is the
functor on `SearchΣ`. -/
abbrev searchPoints : SearchOf hD M ⥤ C :=
  ObjectProperty.ι _ ⋙ EffectiveDcpo.pointsFunctor

/-- `PtΣ` is faithful on domains with an effective basis (Proposition 20.5). -/
instance searchPoints_faithful : (searchPoints hD M).Faithful where
  map_injective {D E} f g h := by
    obtain ⟨P, -, ⟨e⟩⟩ := D.property
    obtain ⟨Q, -, ⟨e'⟩⟩ := E.property
    have k : (EffectiveDcpo.pointsFunctor : EffectiveDcpo ρ σ ⥤ C).map
          (e.hom ≫ f.hom ≫ e'.inv) =
        (EffectiveDcpo.pointsFunctor : EffectiveDcpo ρ σ ⥤ C).map (e.hom ≫ g.hom ≫ e'.inv) := by
      rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, Functor.map_comp]
      exact congrArg (fun t => _ ≫ t ≫ _) h
    have k' := AbstractBasis.effectivePoints_map_injective hD P.isEffective
      (S := Q.pres) (f := e.hom ≫ f.hom ≫ e'.inv) (g := e.hom ≫ g.hom ≫ e'.inv)
      (OmegaFunctor.ext k)
    rw [cancel_epi, cancel_mono] at k'
    exact ObjectProperty.hom_ext _ k'

end EffectiveBasis

end Generic

namespace Relative

open EffectiveTopos EffectiveTopos.Computability EffectiveTopos.Realizability
open EffectiveTopos.RealizabilityObject
open PartialMapClassifier (liftingFunctor)

variable {A : Type u} {p : RelativePCA A}

/-! ## Projective covers -/

/-- Every object of `RT(B, A)` has a projective cover. -/
theorem enoughRegularProjectives :
    EnoughRegularProjectives (RealizabilityObject.{u, max u v} p) := fun X => by
  obtain ⟨V, _, q, hq⟩ := exists_partitioned_cover X
  exact ⟨_, q, regularProjective_quotientObject V, hq⟩

/-- A projective object is a retract of a partitioned assembly. -/
theorem exists_partitioned_retract {X : RealizabilityObject.{u, max u v} p}
    (hX : RegularProjective X) : ∃ (V : Assembly.{u, max u v} p) (_ : Assembly.IsPartitioned V)
      (s : X ⟶ Assembly.quotientObject V) (r : Assembly.quotientObject V ⟶ X), s ≫ r = 𝟙 X := by
  obtain ⟨V, hV, q, hq⟩ := exists_partitioned_cover X
  obtain ⟨s, hs⟩ := hX.exists_section q
  exact ⟨V, hV, s, q, hs⟩

/-- The product of two projective objects of `RT(B, A)` is projective. -/
theorem regularProjective_tensor {X Y : RealizabilityObject.{u, max u v} p}
    (hX : RegularProjective X) (hY : RegularProjective Y) : RegularProjective (X ⊗ Y) := by
  obtain ⟨V, _, s, r, h⟩ := exists_partitioned_retract hX
  obtain ⟨W, _, s', r', h'⟩ := exists_partitioned_retract hY
  have k : RegularProjective (Assembly.quotientObject V ⊗ Assembly.quotientObject W) :=
    RegularProjective.of_iso (Assembly.productComparisonIso V W).symm
      (regularProjective_quotientObject (Assembly.product V W))
  refine k.of_retract (s ⊗ₘ s') (r ⊗ₘ r') ?_
  apply CartesianMonoidalCategory.hom_ext <;> simp [h, h']

theorem regularProjective_unit :
    RegularProjective (𝟙_ (RealizabilityObject.{u, max u v} p)) :=
  RegularProjective.of_iso (IsTerminal.uniqueUpToIso isTerminalTensorUnit
    (RealizabilityObject.globalOneIsTerminal.{u, v} (p := p)))
      (regularProjective_quotientObject (Assembly.partitionedUnit.{u, max u v} p))

/-- A finite product of projective name objects is projective. -/
theorem regularProjective_ctx {S : Type} {X : S → RealizabilityObject.{u, max u v} p}
    (hX : ∀ s, RegularProjective (X s)) : (Γ : List S) → RegularProjective (ctx X Γ)
  | [] => regularProjective_unit
  | s :: Γ => regularProjective_tensor (regularProjective_ctx hX Γ) (hX s)

/-! ## Domains of partial maps on projective objects -/

/-- A semidecidable subobject of a partitioned assembly is the subassembly of its hits. First-hit
search recovers the missing witness. -/
theorem exists_restrict_eq {V : Assembly.{u, max u v} p} [Assembly.IsPartitioned V]
    (S : Subobject (Assembly.quotientObject V)) (hS : Semidecidable p S) :
    ∃ P : V → Prop, S = Subobject.mk (Assembly.quotientMap (Assembly.inclusion V P)) := by
  obtain ⟨θ, rfl⟩ := exists_stream_of_semidecidable S hS
  refine ⟨fun x => x ∈ Hit θ, le_antisymm ?_ ?_⟩
  · rw [← hitProj_image]
    let t : hitAssembly θ ⟶ Assembly.restrict V (fun x => x ∈ Hit θ) :=
      ⟨fun h => ⟨h.val.1, h.val.2.down, h.property⟩, (hitProj θ).tracked⟩
    have e : t ≫ Assembly.inclusion V (fun x => x ∈ Hit θ) = hitProj θ :=
      Assembly.Hom.ext fun _ => rfl
    exact imageSubobject_le_mk _ _ (Assembly.quotientMap t) (by rw [← quotientMap_comp, e])
  · let i := Assembly.inclusion V (fun x => x ∈ Hit θ)
    obtain ⟨η, hη⟩ := exists_stream_of_semidecidable
      (⊤ : Subobject (Assembly.quotientObject (Assembly.restrict V fun x => x ∈ Hit θ)))
      (assembly_top _)
    have k := (support_order η (i ≫ θ)).mpr fun w _ => w.property
    have e : streamClassifier (i ≫ θ) = pull (Assembly.quotientMap i) (streamClassifier θ) := by
      rw [streamClassifier, quotientMap_comp, Category.assoc, classifiedSubobject_comp]
    rw [hη, e] at k
    have k' := le_iff_holds.mp k (𝟙 _) (Subobject.top_factors _)
    rw [holds_pull, Category.id_comp] at k'
    exact Subobject.mk_le_of_comm ((streamClassifier θ).factorThru _ k')
      (Subobject.factorThru_arrow _ _ _)

/-- **The domain of a `Σ`-partial map on a projective object is projective.** -/
theorem regularProjective_semidecidable {X : RealizabilityObject.{u, max u v} p}
    (hX : RegularProjective X) (S : Subobject X) (hS : Semidecidable p S) :
    RegularProjective (S : RealizabilityObject.{u, max u v} p) := by
  obtain ⟨V, _, s, r, h⟩ := exists_partitioned_retract hX
  obtain ⟨P, hP⟩ := exists_restrict_eq ((Subobject.pullback r).obj S)
    (semidecidable_pullback r hS)
  have k : RegularProjective (((Subobject.pullback r).obj S : Subobject _) :
      RealizabilityObject.{u, max u v} p) := by
    rw [hP]
    exact RegularProjective.of_iso (Subobject.underlyingIso _)
      (regularProjective_quotientObject (Assembly.restrict V P))
  have sq := Subobject.isPullback r S
  refine k.of_retract (sq.lift (𝟙 _) (S.arrow ≫ s) (by simp [h])) (Subobject.pullbackπ r S)
    (sq.lift_fst _ _ _)

variable (L : ∀ Y : RealizabilityObject.{u, max u v} p,
  PartialMapClassifier truthRepresentation (sigmaTruth.{u, v} p) Y)

/-- **Theorem 39.1 (2)** and **(38.4)**, existence for one operation. Let `q : N → X` have
projective source and let `r : D ↠ Y` be any cover. A `Σ`-partial operation `U : X ⇀ Y` has a
partial implementation `u : N ⇀ D`. Its domain is the pulled-back domain of `U`, and its value
denotes that of `U`. -/
theorem exists_adequate {N X D Y : RealizabilityObject.{u, max u v} p}
    (hN : RegularProjective N) (q : N ⟶ X) (r : D ⟶ Y) [IsRegularEpi r] (U : X ⟶ (L Y).obj) :
    ∃ u : N ⟶ (L D).obj, Adequate rosoliniDominance L q r U u := by
  let S := domainOf L (q ≫ U)
  have hS : Admissible truthRepresentation (sigmaTruth.{u, v} p) S := domainOf_admissible L _
  let v : (S : RealizabilityObject p) ⟶ Y :=
    Subobject.pullbackπ (q ≫ U) (Subobject.mk (L Y).defined) ≫
      (Subobject.underlyingIso (L Y).defined).hom
  have hv : IsPullback v S.arrow (L Y).defined (q ≫ U) :=
    (Subobject.isPullback (q ≫ U) (Subobject.mk (L Y).defined)).of_iso (Iso.refl _)
      (Subobject.underlyingIso (L Y).defined) (Iso.refl _) (Iso.refl _) (by simp [v])
      (by simp [S, domainOf]) (by simp) (by simp)
  obtain ⟨d, hd⟩ := regularProjective_semidecidable hN S hS r v
  have hS' : Admissible truthRepresentation (sigmaTruth.{u, v} p) (Subobject.mk S.arrow) := by
    rwa [Subobject.mk_arrow]
  refine ⟨(L D).name S.arrow d hS', (L Y).hom_ext fun {T} n y => ?_⟩
  rw [← Category.assoc, lifting_map_value, (L Y).value_iff hv]
  constructor
  · rintro ⟨e, he, rfl⟩
    obtain ⟨w, hw, rfl⟩ := ((L D).value_iff ((L D).name_pullback S.arrow d hS') n e).mp he
    exact ⟨w, hw, by rw [← hd, Category.assoc]⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨w ≫ d, ((L D).value_iff ((L D).name_pullback S.arrow d hS') _ _).mpr ⟨w, hw, rfl⟩,
      by rw [Category.assoc, hd]⟩

/-! ## Theorem 38.21 -/

/-- **Theorem 38.21** (Conservativity and enhancement by projective name presentations). In
`RT(B, A)`, presented domains over domains with an effective basis with projective name covers, with
implementations of equal denotation identified, form a category equivalent to the category of
domains with an effective basis. The
statement is for effective bases with basis in any class `M`. `M = ⊤` gives `SearchΣ` and
`M = modest` gives `C_ad`. -/
instance denotationEquivalence (M : ObjectProperty (RealizabilityObject.{u, max u v} p)) :
    (PresOver.denFunctor (EffectiveBasis.searchPoints
      (rosoliniDominance.{u, v} (p := p)) M)).IsEquivalence :=
  PresOver.isEquivalence_denFunctor enoughRegularProjectives

/-- **Theorem 38.21** (Presentation enhancement for arbitrary effective domains). For every full
subcategory of effective dcpos, projective presentations with retained semantic arrows, identified
when these agree, are equivalent to the subcategory. -/
instance semanticEquivalence (𝒟 : ObjectProperty
    (EffectiveDcpo (truthRepresentation.{u, v} (p := p)) (sigmaTruth.{u, v} p))) :
    (PresOver.semFunctor (𝒟.ι ⋙ (EffectiveDcpo.pointsFunctor :
      EffectiveDcpo (truthRepresentation.{u, v} (p := p)) (sigmaTruth.{u, v} p) ⥤
        RealizabilityObject.{u, max u v} p))).IsEquivalence :=
  PresOver.isEquivalence_semFunctor enoughRegularProjectives

/-- **Theorem 38.21**, last clause. On domains with an effective basis equality of point denotations
already detects equality of the retained semantic components. -/
theorem denotation_iff_semantic (M : ObjectProperty (RealizabilityObject.{u, max u v} p))
    {P Q : PresOver.Proj (EffectiveBasis.searchPoints
      (rosoliniDominance.{u, v} (p := p)) M)} (φ ψ : P ⟶ Q) :
    PresOver.denRel _ φ ψ ↔ PresOver.semRel _ φ ψ :=
  PresOver.denRel_iff_semRel φ ψ

/-- **Theorem 38.21**, operations. Every arrow of `RT(B, A)` has an implementation between
projective covers of its actual input and output objects, and any two have the same denotation. -/
theorem exists_total_implementation {N X D Y : RealizabilityObject.{u, max u v} p}
    (hN : RegularProjective N) (q : N ⟶ X) (r : D ⟶ Y) [IsRegularEpi r] (f : X ⟶ Y) :
    ∃ u : N ⟶ D, u ≫ r = q ≫ f := hN r (q ≫ f)

/-- **Equation (38.3).** The constructed least-fixed-point map `F† : X → D` has an implementation on
names, over any projective cover of `PtΣ X` and any cover of `PtΣ D`. -/
theorem exists_dagger_implementation
    {X D : ObservedDcpo (truthRepresentation.{u, v} (p := p)) (sigmaTruth.{u, v} p)}
    (F : ObservedDcpo.prod X D ⟶ D) (hb : ObservedDcpo.HasEffectiveBottom D)
    {N N' : RealizabilityObject.{u, max u v} p} (hN : RegularProjective N)
    (qX : N ⟶ ObservedDcpo.pointsFunctor.obj X) (qD : N' ⟶ ObservedDcpo.pointsFunctor.obj D)
    [IsRegularEpi qD] : ∃ u : N ⟶ N', u ≫ qD =
      qX ≫ ObservedDcpo.pointsFunctor.map (ObservedDcpo.dagger modelNumerals_overt F hb) :=
  exists_total_implementation hN qX qD _

/-- **Definition 38.20, Theorem 38.21** and **Theorem 39.1 (2)**. Every semantic model of a
computational signature has an implemented presentation on any given projective covers of its
sorts. -/
theorem exists_implementedPresentation {S : ComputationalSignature} (M : SemanticModel L S)
    (names : S.Sorts → RealizabilityObject.{u, max u v} p) (cover : ∀ s, names s ⟶ M.carrier s)
    (hn : ∀ s, RegularProjective (names s)) (hc : ∀ s, IsRegularEpi (cover s)) :
    ∃ I : ImplementedPresentation rosoliniDominance L M, ∃ h : I.names = names,
      ∀ s, I.cover s = eqToHom (congrFun h s) ≫ cover s := by
  choose t ht using fun ω : S.Total =>
    exists_total_implementation (regularProjective_ctx hn (S.totalArgs ω)) (ctxMap cover _)
      (cover (S.totalRes ω)) (M.total ω)
  choose e he using fun ω : S.Partial =>
    exists_adequate L (regularProjective_ctx hn (S.partialArgs ω)) (ctxMap cover _)
      (cover (S.partialRes ω)) (M.partialOp ω)
  exact ⟨⟨names, cover, hc, t, ht, e, he⟩, rfl, fun s => (Category.id_comp _).symm⟩

/-- Every semantic model of a computational signature has an implemented presentation. -/
theorem nonempty_implementedPresentation {S : ComputationalSignature} (M : SemanticModel L S) :
    ∃ I : ImplementedPresentation rosoliniDominance L M, ∀ s, RegularProjective (I.names s) := by
  choose N q hN hq using fun s => enoughRegularProjectives (M.carrier s)
  obtain ⟨I, h, -⟩ := exists_implementedPresentation L M N q hN hq
  exact ⟨I, fun s => by rw [h]; exact hN s⟩

end Relative

end EffectiveDomainTheory
