import EffectiveDomainTheory.Programs.RelativeIdealNames
import EffectiveDomainTheory.Programs.ImplementedOperations
import EffectiveDomainTheory.PartialFunctions.IntrinsicModels

/-!
# The canonical coding enhancement (Theorems 39.1 and 39.2 and Proposition 29.3)

The semantic image of Theorem B is `C_ad = Search_Σ,mod` (`SearchMod p`), and `adPoints p` is `PtΣ`
on it.

* **Theorem 39.1(1).** `canonicalCover X` is the cover `q_D : C_D ↠ PtΣ D` by the valid names of the
  PER `idealPER X`. `nameCover D` is the cover of an arbitrary object of `C_ad`. The reindexings
  are cartesian in the presentation fibration over `C_ad` (`nameCover_cartesian`), and every map of
  characterized domains has an implementation on canonical names (`exists_canonical_code`).
* **Theorem 39.1(2).** `coding M L` is an implemented presentation of the computational signature
  `compSignature`. The domain sorts have their canonical names (`coding_names_dom`), and the other
  sorts have a partitioned cover of the actual object of `RT(B, A)` (`coding_partitioned`). The
  equations of its codes are those of `ImplementedOperations`.
* **Theorem 39.1(3).** `canonicalEquivalence`: the quotient of projective presentations by equality
  of denotation is equivalent to `C_ad`. `canonicalEquivalence_eq_iff`: parallel implementations are
  identified exactly when their interpreted maps agree.
* **Stability.** `coding_independent` compares `coding M L` with any other implemented presentation
  on common projective refinements, for values and for classified domains.
  `exists_substituted_code` is parameter substitution.
* **Proposition 29.3**, last clause. `presentationFibres` and `changeFibres`: inverse approximable
  relations induce equivalent fibres of the presentation fibration. `exists_change_refinement`
  compares the two canonical covers on a common projective refinement.
* **Theorem 39.2** in `RT(B, A)`. `exists_iterCode` and `exists_feedbackCode` on arbitrary
  projective covers, `presentedEquivalence` and `interactionEquivalence`.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality hiding bind_value unit_bind bind_assoc bind_unit pairWith
  pairWith_value
open IndexedLogic InternalLogic

/-- The transport of a name cover along an isomorphism of presented objects. -/
def PresOver.transport {B : Type*} [Category* B] {C : Type*} [Category* C] {F : B ⥤ C}
    (P : PresOver F) {b : B} (e : P.base ≅ b) : PresOver F where
  base := b
  names := P.names
  cover := P.cover ≫ F.map e.hom
  regular := isRegularEpi_comp_iso _ _

/-! ## Proposition 29.3: equivalent fibres, over a general topos -/

namespace EffectiveBasis

universe w w'

variable {C : Type w} [Category.{w'} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}
variable {hD : IsDominance ρ σ} {P Q : EffectiveBasis hD}

/-- The points of the completions of isomorphic presentations are isomorphic. -/
def pointsIsoOfIso (e : P ≅ Q) :
    (EffectiveDcpo.pointsFunctor : EffectiveDcpo ρ σ ⥤ C).obj ((toEffective hD).obj P) ≅
      (EffectiveDcpo.pointsFunctor : EffectiveDcpo ρ σ ⥤ C).obj ((toEffective hD).obj Q) :=
  EffectiveDcpo.pointsFunctor.mapIso (semanticIsoOfIso hD e)

/-- **Proposition 29.3**, last clause: inverse approximable relations induce equivalent fibres of
the presentation fibration. The equivalence composes a name cover with the isomorphism of points. -/
def presentationFibres (e : P ≅ Q) :
    Functor.Fiber (PresOver.proj (EffectiveDcpo.pointsFunctor : EffectiveDcpo ρ σ ⥤ C))
        ((toEffective hD).obj P) ≌
      Functor.Fiber (PresOver.proj (EffectiveDcpo.pointsFunctor : EffectiveDcpo ρ σ ⥤ C))
        ((toEffective hD).obj Q) :=
  (Functor.Fiber.inducedFunctor (PresAt.incl_proj _)).asEquivalence.symm.trans
    ((PresAt.congr (pointsIsoOfIso e)).trans
      (Functor.Fiber.inducedFunctor (PresAt.incl_proj _)).asEquivalence)

end EffectiveBasis

namespace Relative

open EffectiveTopos EffectiveTopos.Computability EffectiveTopos.Realizability
open EffectiveTopos.RealizabilityObject
open ApproximationTheory CoherentSignature EffectiveBasis
open Admitted IdealSubmonad
open Partial (algebraMonad)

variable {A : Type u}

/-! ## Theorem 39.1(1): the canonical name covers -/

/-- `PtΣ` on the semantic image `C_ad = Search_Σ,mod` of Theorem B. -/
abbrev adPoints (p : RelativePCA A) : SearchMod.{u, v} p ⥤ RealizabilityObject.{u, max u v} p :=
  searchPoints (rosoliniDominance.{u, v} (p := p)) (modest.{u, v} p)

variable {p : RelativePCA A}

/-- **The canonical cover** `q_D : C_D ↠ PtΣ D_r` of a presented computation object, by the valid
names of the PER of effective rounded ideals. -/
def canonicalCover (X : TrackedApprox.{u, v} p) : PresOver (adPoints.{u, v} p) where
  base := (trackedSemanticEquiv.{u, v} p).functor.obj X
  names := Assembly.quotientObject (idealNames.{u, v} X)
  cover := idealPoint X
  regular := idealPoint_regularEpi X

theorem canonicalCover_projective (X : TrackedApprox.{u, v} p) :
    RegularProjective (canonicalCover X).names := regularProjective_quotientObject _

/-- The canonical cover is the quotient of the PER `idealPER X`: the object of names modulo equality
of supports is the object of points. -/
theorem canonicalCover_per (X : TrackedApprox.{u, v} p) :
    Nonempty (Assembly.quotientObject (perAssembly.{u, v} (p := p) (idealPER X)) ≅
      (adPoints.{u, v} p).obj (canonicalCover X).base) := ⟨idealNamesIso X⟩

/-- A tracked presentation of a characterized domain. -/
def presentationOf (D : SearchMod.{u, v} p) : TrackedApprox.{u, v} p :=
  (trackedSemanticEquiv.{u, v} p).functor.objPreimage D

/-- Its comparison with the domain. -/
def presentationOfIso (D : SearchMod.{u, v} p) :
    (trackedSemanticEquiv.{u, v} p).functor.obj (presentationOf D) ≅ D :=
  (trackedSemanticEquiv.{u, v} p).functor.objObjPreimageIso D

/-- **Theorem 39.1(1)**: every characterized domain `D` has a name cover `C_D ↠ PtΣ D`. -/
def nameCover (D : SearchMod.{u, v} p) : PresOver (adPoints.{u, v} p) :=
  (canonicalCover (presentationOf D)).transport (presentationOfIso D)

/-- Its names are the valid names of a presentation of `D`. -/
theorem nameCover_names (D : SearchMod.{u, v} p) : (nameCover D).names =
    Assembly.quotientObject (idealNames.{u, v} (presentationOf D)) := rfl

theorem nameCover_projective (D : SearchMod.{u, v} p) : RegularProjective (nameCover D).names :=
  canonicalCover_projective _

/-- **Theorem 39.1(1)**: the name covers and their reindexings belong to the presentation fibration
over `C_ad`. The reindexing of `C_D` along `f` is its pullback, and is cartesian. -/
theorem nameCover_cartesian {D E : SearchMod.{u, v} p} (f : D ⟶ E) :
    (PresOver.proj (adPoints.{u, v} p)).IsStronglyCartesian f ((nameCover E).pullHom f) :=
  PresOver.pullHom_isStronglyCartesian (nameCover E) (b := D) f

/-- Every map of characterized domains has an implementation on canonical names. -/
theorem exists_canonical_code {D E : SearchMod.{u, v} p} (f : D ⟶ E) :
    ∃ φ : nameCover D ⟶ nameCover E, φ.base = f :=
  PresOver.exists_implementation (P := nameCover D) (Q := nameCover E) (nameCover_projective D) f

/-! ## Theorem 39.1(3): the quotient by equality of denotation -/

/-- **Theorem 39.1(3)**: projective presentations over `C_ad`, modulo equality of denotation, are
equivalent to `C_ad`. -/
def canonicalEquivalence :
    CategoryTheory.Quotient (PresOver.denRel (adPoints.{u, v} p)) ≌ SearchMod.{u, v} p :=
  (PresOver.denFunctor (adPoints.{u, v} p)).asEquivalence

/-- **Theorem 39.1(3)**: parallel implementations are identified exactly when they have the same
interpreted map. -/
theorem canonicalEquivalence_eq_iff {P Q : PresOver.Proj (adPoints.{u, v} p)} (φ ψ : P ⟶ Q) :
    (CategoryTheory.Quotient.functor (PresOver.denRel (adPoints.{u, v} p))).map φ =
        (CategoryTheory.Quotient.functor (PresOver.denRel (adPoints.{u, v} p))).map ψ ↔
      φ.hom.names ≫ Q.obj.cover = ψ.hom.names ≫ Q.obj.cover :=
  CategoryTheory.Quotient.functor_map_eq_iff _ _ _

/-- The presentation of `D` by its canonical names, in the quotient. -/
def canonicalObject (D : SearchMod.{u, v} p) :
    CategoryTheory.Quotient (PresOver.denRel (adPoints.{u, v} p)) :=
  ⟨⟨nameCover D, nameCover_projective D⟩⟩

theorem canonicalEquivalence_canonicalObject (D : SearchMod.{u, v} p) :
    canonicalEquivalence.functor.obj (canonicalObject D) = D := rfl

/-! ## Theorem 39.1(2): the computational signature -/

instance : HasFiniteCoproducts (submonad (truthRepresentation.{u, v} (p := p))
    (sigmaTruth.{u, v} p)).Algebra := algebra_hasFiniteCoproducts bot_mem_sigma

/-- The computational algebra `PtΣ D_r` of a tracked presentation. -/
abbrev domainAlgebra (X : TrackedApprox.{u, v} p) :
    (submonad (truthRepresentation.{u, v} (p := p)) (sigmaTruth.{u, v} p)).Algebra :=
  (pointComparison (rosoliniDominance.{u, v} (p := p))).obj
    ((trackedSemanticEquiv.{u, v} p).functor.obj X).obj

variable (p) in
/-- The data of a computational signature over the characterized domains: tracked presentations of
the domain sorts, with a least element for those in `base`, and parameter objects. -/
structure SignatureData {ι : Type} (κ : Type) (base : ι → Prop) where
  /-- Presentations of the domains. -/
  domain : ι → TrackedApprox.{u, v} p
  /-- The least elements. -/
  bottom : ∀ i, base i → AlgebraRecursion.LeastPoint (domainAlgebra (domain i))
  /-- The parameter objects. -/
  param : κ → RealizabilityObject.{u, max u v} p

section Coding

variable {ι κ : Type} {base : ι → Prop} (M : SignatureData.{u, v} p κ base)
variable (L : ∀ Y : RealizabilityObject.{u, max u v} p,
  PartialMapClassifier truthRepresentation (sigmaTruth.{u, v} p) Y)

/-- The interpretation of the data. -/
def SignatureData.data : CompModel.Data (truthRepresentation.{u, v} (p := p))
    (sigmaTruth.{u, v} p) κ base where
  domain i := domainAlgebra (M.domain i)
  bottom := M.bottom
  param := M.param

/-- The semantic model on the actual objects of `RT(B, A)`. -/
abbrev SignatureData.model : SemanticModel L (compSignature (κ := κ) base) :=
  compModel M.data L rosoliniDominance.{u, v} bot_mem_sigma.{u, v} modelNumerals_overt.{u, v}

/-- The object interpreting a sort. -/
abbrev SignatureData.sortObject (s : CompSort ι κ) : RealizabilityObject.{u, max u v} p :=
  CompModel.carrier M.data L rosoliniDominance.{u, v} s

/-- A chosen partitioned cover of an object of `RT(B, A)`. -/
theorem exists_partitioned_names (Y : RealizabilityObject.{u, max u v} p) :
    ∃ (V : Assembly.{u, max u v} p) (q : Assembly.quotientObject V ⟶ Y),
      Assembly.IsPartitioned V ∧ IsRegularEpi q := by
  obtain ⟨V, hV, q, hq⟩ := exists_partitioned_cover Y
  exact ⟨V, q, hV, hq⟩

/-- The names of a sort, as a partitioned assembly: the canonical names for a domain sort, and a
partitioned cover of the interpreting object for the others. -/
def codeAssembly : CompSort ι κ → Assembly.{u, max u v} p
  | .dom i => idealNames.{u, v} (M.domain i)
  | .par k => (exists_partitioned_names (M.sortObject L (.par k))).choose
  | .one => (exists_partitioned_names (M.sortObject L .one)).choose
  | .sig => (exists_partitioned_names (M.sortObject L .sig)).choose
  | .prod a b => (exists_partitioned_names (M.sortObject L (.prod a b))).choose
  | .sum a b => (exists_partitioned_names (M.sortObject L (.sum a b))).choose
  | .lift a => (exists_partitioned_names (M.sortObject L (.lift a))).choose
  | .fn a b => (exists_partitioned_names (M.sortObject L (.fn a b))).choose

/-- The interpretation of the names of a sort. -/
def codeCover : ∀ s : CompSort ι κ,
    Assembly.quotientObject (codeAssembly M L s) ⟶ M.sortObject L s
  | .dom i => idealPoint (M.domain i)
  | .par k => (exists_partitioned_names (M.sortObject L (.par k))).choose_spec.choose
  | .one => (exists_partitioned_names (M.sortObject L .one)).choose_spec.choose
  | .sig => (exists_partitioned_names (M.sortObject L .sig)).choose_spec.choose
  | .prod a b => (exists_partitioned_names (M.sortObject L (.prod a b))).choose_spec.choose
  | .sum a b => (exists_partitioned_names (M.sortObject L (.sum a b))).choose_spec.choose
  | .lift a => (exists_partitioned_names (M.sortObject L (.lift a))).choose_spec.choose
  | .fn a b => (exists_partitioned_names (M.sortObject L (.fn a b))).choose_spec.choose

theorem codeAssembly_partitioned : ∀ s : CompSort ι κ, Assembly.IsPartitioned (codeAssembly M L s)
  | .dom i => inferInstanceAs (Assembly.IsPartitioned (idealNames.{u, v} (M.domain i)))
  | .par k => (exists_partitioned_names (M.sortObject L (.par k))).choose_spec.choose_spec.1
  | .one => (exists_partitioned_names (M.sortObject L .one)).choose_spec.choose_spec.1
  | .sig => (exists_partitioned_names (M.sortObject L .sig)).choose_spec.choose_spec.1
  | .prod a b => (exists_partitioned_names (M.sortObject L (.prod a b))).choose_spec.choose_spec.1
  | .sum a b => (exists_partitioned_names (M.sortObject L (.sum a b))).choose_spec.choose_spec.1
  | .lift a => (exists_partitioned_names (M.sortObject L (.lift a))).choose_spec.choose_spec.1
  | .fn a b => (exists_partitioned_names (M.sortObject L (.fn a b))).choose_spec.choose_spec.1

theorem codeCover_regular : ∀ s : CompSort ι κ, IsRegularEpi (codeCover M L s)
  | .dom i => idealPoint_regularEpi (M.domain i)
  | .par k => (exists_partitioned_names (M.sortObject L (.par k))).choose_spec.choose_spec.2
  | .one => (exists_partitioned_names (M.sortObject L .one)).choose_spec.choose_spec.2
  | .sig => (exists_partitioned_names (M.sortObject L .sig)).choose_spec.choose_spec.2
  | .prod a b => (exists_partitioned_names (M.sortObject L (.prod a b))).choose_spec.choose_spec.2
  | .sum a b => (exists_partitioned_names (M.sortObject L (.sum a b))).choose_spec.choose_spec.2
  | .lift a => (exists_partitioned_names (M.sortObject L (.lift a))).choose_spec.choose_spec.2
  | .fn a b => (exists_partitioned_names (M.sortObject L (.fn a b))).choose_spec.choose_spec.2

theorem codeNames_projective (s : CompSort ι κ) :
    RegularProjective (Assembly.quotientObject (codeAssembly M L s)) :=
  have := codeAssembly_partitioned M L s
  regularProjective_quotientObject _

/-- **Theorem 39.1(2), the coding enhancement**: implementations of all total and all `Σ`-partial
operations of the signature, on the canonical names of the domains and on partitioned covers of the
parameter objects. -/
def coding : ImplementedPresentation rosoliniDominance.{u, v} L (M.model L) where
  names s := Assembly.quotientObject (codeAssembly M L s)
  cover := codeCover M L
  regular := codeCover_regular M L
  total ω :=
    have := codeCover_regular M L
    (exists_total_implementation (regularProjective_ctx (codeNames_projective M L) _)
      (ctxMap (codeCover M L) _) (codeCover M L _) ((M.model L).total ω)).choose
  total_comm ω :=
    have := codeCover_regular M L
    (exists_total_implementation (regularProjective_ctx (codeNames_projective M L) _)
      (ctxMap (codeCover M L) _) (codeCover M L _) ((M.model L).total ω)).choose_spec
  partialOp ω :=
    have := codeCover_regular M L
    (exists_adequate L (regularProjective_ctx (codeNames_projective M L) _)
      (ctxMap (codeCover M L) _) (codeCover M L _) ((M.model L).partialOp ω)).choose
  partial_comm ω :=
    have := codeCover_regular M L
    (exists_adequate L (regularProjective_ctx (codeNames_projective M L) _)
      (ctxMap (codeCover M L) _) (codeCover M L _) ((M.model L).partialOp ω)).choose_spec

/-- A domain sort is presented by its canonical names. -/
theorem coding_names_dom (i : ι) : (coding M L).names (.dom i) =
    Assembly.quotientObject (idealNames.{u, v} (M.domain i)) := rfl

/-- The interpretation of the names of a domain sort is the canonical cover. -/
theorem coding_cover_dom (i : ι) : (coding M L).cover (.dom i) = idealPoint (M.domain i) := rfl

/-- Every sort is presented by a partitioned assembly. -/
theorem coding_partitioned (s : CompSort ι κ) : ∃ V : Assembly.{u, max u v} p,
    Assembly.IsPartitioned V ∧ (coding M L).names s = Assembly.quotientObject V :=
  ⟨_, codeAssembly_partitioned M L s, rfl⟩

theorem coding_projective (s : CompSort ι κ) : RegularProjective ((coding M L).names s) :=
  codeNames_projective M L s

/-- **Theorem 39.1, independence of the selected representatives.** Let `J` be another implemented
presentation of the same signature, on any covers. On common projective refinements of the covers,
the implementations of each total operation have the same denotation, and those of each partial
operation have the same classified domain and the same denotation. -/
theorem coding_independent
    (J : ImplementedPresentation rosoliniDominance.{u, v} L (M.model L)) :
    ∃ (R : CompSort ι κ → RealizabilityObject.{u, max u v} p)
      (a : ∀ s, R s ⟶ (coding M L).names s) (b : ∀ s, R s ⟶ J.names s),
      (∀ s, RegularProjective (R s) ∧ IsRegularEpi (a s) ∧ IsRegularEpi (b s) ∧
        a s ≫ (coding M L).cover s = b s ≫ J.cover s) ∧
      (∀ ω, (ctxMap a _ ≫ (coding M L).total ω) ≫ (coding M L).cover _ =
        (ctxMap b _ ≫ J.total ω) ≫ J.cover _) ∧
      ∀ ω, (ctxMap a _ ≫ (coding M L).partialOp ω) ≫
          (PartialMapClassifier.liftingFunctor rosoliniDominance.{u, v} L).map
            ((coding M L).cover _) =
        (ctxMap b _ ≫ J.partialOp ω) ≫
          (PartialMapClassifier.liftingFunctor rosoliniDominance.{u, v} L).map (J.cover _) := by
  have h : ∀ s : CompSort ι κ, ∃ (R : RealizabilityObject.{u, max u v} p)
      (a : R ⟶ (coding M L).names s) (b : R ⟶ J.names s), RegularProjective R ∧ IsRegularEpi a ∧
        IsRegularEpi b ∧ a ≫ (coding M L).cover s = b ≫ J.cover s := fun s => by
    have := (coding M L).regular s
    have := J.regular s
    obtain ⟨R, a, b, hR, ha, hb⟩ := PresAt.exists_projective_refinement enoughRegularProjectives
      (PresAt.mk ((coding M L).cover s)) (PresAt.mk (J.cover s))
    exact ⟨R.obj.left, a.hom.left, b.hom.left, hR, ha, hb,
      (Over.w a.hom).trans (Over.w b.hom).symm⟩
  choose R a b hR using h
  exact ⟨R, a, b, hR, (coding M L).total_agree J a b fun s => (hR s).2.2.2,
    (coding M L).partial_agree J a b fun s => (hR s).2.2.2⟩

end Coding

/-! ### Parameter families -/

section Parameters

variable (L : ∀ Y : RealizabilityObject.{u, max u v} p,
  PartialMapClassifier truthRepresentation (sigmaTruth.{u, v} p) Y)
variable {Γ Δ X Y NΓ NΔ N D : RealizabilityObject.{u, max u v} p}

/-- **Theorem 39.1(2) for parameter families**: a partial operation `Γ × X ⇀ Y` has an
implementation on names of its parameters and arguments. -/
theorem exists_parametrized_code (hΓ : RegularProjective NΓ) (hN : RegularProjective N)
    (qΓ : NΓ ⟶ Γ) (q : N ⟶ X) (r : D ⟶ Y) [IsRegularEpi r] (U : Γ ⊗ X ⟶ (L Y).obj) :
    ∃ u : NΓ ⊗ N ⟶ (L D).obj, Adequate rosoliniDominance.{u, v} L (qΓ ⊗ₘ q) r U u :=
  exists_adequate L (regularProjective_tensor hΓ hN) _ r U

/-- **Stability under parameter substitution.** A substitution `t : Δ → Γ` lifts to names of the
parameters, and substitution in the implementation implements the substituted operation. -/
theorem exists_substituted_code (hΔ : RegularProjective NΔ) {qΓ : NΓ ⟶ Γ} [IsRegularEpi qΓ]
    {q : N ⟶ X} {r : D ⟶ Y} {U : Γ ⊗ X ⟶ (L Y).obj} {u : NΓ ⊗ N ⟶ (L D).obj}
    (h : Adequate rosoliniDominance.{u, v} L (qΓ ⊗ₘ q) r U u) (qΔ : NΔ ⟶ Δ) (t : Δ ⟶ Γ) :
    ∃ t' : NΔ ⟶ NΓ, t' ≫ qΓ = qΔ ≫ t ∧
      Adequate rosoliniDominance.{u, v} L (qΔ ⊗ₘ q) r (t ▷ X ≫ U) (t' ▷ N ≫ u) := by
  obtain ⟨t', ht⟩ := exists_total_implementation hΔ qΔ qΓ t
  exact ⟨t', ht, h.compiler_program t' t ht⟩

end Parameters

/-! ## Proposition 29.3 in `RT(B, A)` -/

section Change

variable {X Y : TrackedApprox.{u, v} p} (f : TrackedApproximableRel X Y)
    (g : TrackedApproximableRel Y X)
  (h₁ : f.interpret ≫ g.interpret = @CategoryStruct.id (ApTrk.{u, v} p) _ X)
  (h₂ : g.interpret ≫ f.interpret = @CategoryStruct.id (ApTrk.{u, v} p) _ Y)

/-- The isomorphism of characterized domains induced by inverse tracked approximable relations. -/
def changeIso : (canonicalCover X).base ≅ (canonicalCover Y).base :=
  (trackedSemanticEquiv.{u, v} p).functor.mapIso ⟨f.interpret, g.interpret, h₁, h₂⟩

/-- **Proposition 29.3**, last clause, in `RT(B, A)`: inverse tracked approximable relations induce
equivalent fibres of the presentation fibration over `C_ad`. -/
def changeFibres :
    Functor.Fiber (PresOver.proj (adPoints.{u, v} p)) (canonicalCover X).base ≌
      Functor.Fiber (PresOver.proj (adPoints.{u, v} p)) (canonicalCover Y).base :=
  (Functor.Fiber.inducedFunctor (PresAt.incl_proj _)).asEquivalence.symm.trans
    ((PresAt.congr ((adPoints.{u, v} p).mapIso (changeIso f g h₁ h₂))).trans
      (Functor.Fiber.inducedFunctor (PresAt.incl_proj _)).asEquivalence)

/-- **Proposition 29.3**, common refinements: the canonical covers of two inverse presentations have
a common projective refinement, whose comparisons interpret the identity and the induced
isomorphism. -/
theorem exists_change_refinement :
    ∃ (R : PresOver.Proj (adPoints.{u, v} p)) (h : R.obj.base = (canonicalCover X).base)
      (a : R.obj ⟶ canonicalCover X) (b : R.obj ⟶ canonicalCover Y), a.base = eqToHom h ∧
        b.base = eqToHom h ≫ (changeIso f g h₁ h₂).hom ∧ IsRegularEpi a.names ∧
          IsRegularEpi b.names :=
  PresOver.exists_common_refinement enoughRegularProjectives _ _ _

/-- The change of presentation depends only on the interpreted relations, not on their trackers. -/
theorem changeIso_congr {f' : TrackedApproximableRel X Y} {g' : TrackedApproximableRel Y X}
    (h₁' : f'.interpret ≫ g'.interpret = @CategoryStruct.id (ApTrk.{u, v} p) _ X)
    (h₂' : g'.interpret ≫ f'.interpret = @CategoryStruct.id (ApTrk.{u, v} p) _ Y)
    (hf : f.interpret = f'.interpret) : changeIso f g h₁ h₂ = changeIso f' g' h₁' h₂' :=
  Iso.ext (congrArg (trackedSemanticEquiv.{u, v} p).functor.map hf)

end Change

/-! ## Theorem 39.2 in `RT(B, A)` -/

section Iteration

open PresentedComputation

variable (L : ∀ Y : RealizabilityObject.{u, max u v} p,
  PartialMapClassifier truthRepresentation (sigmaTruth.{u, v} p) Y)

instance liftsPartial : LiftsPartial L rosoliniDominance.{u, v} :=
  ⟨fun _ _ _ _ hN q r _ U => exists_adequate L hN q r U⟩

variable (X Y U : (submonad (truthRepresentation.{u, v} (p := p)) (sigmaTruth.{u, v} p)).Algebra)
variable {N D : RealizabilityObject.{u, max u v} p}

/-- **Theorem 39.2**, the code of iteration, for arbitrary covers with projective source. Its
values, extents, parametrized form and finite executions are in `PresentedIteration`. -/
theorem exists_iterCode (hN : RegularProjective N)
    (q : N ⟶ (AlgebraIteration.equations L rosoliniDominance.{u, v} X Y).A.carrier)
    (r : D ⟶ (AlgebraIteration.solutions L rosoliniDominance.{u, v} X Y).A.carrier)
    [IsRegularEpi r] : ∃ c : N ⟶ D, Denotes q r c (AlgebraIteration.iterationMap L
      rosoliniDominance.{u, v} X Y bot_mem_sigma modelNumerals_overt.{u, v}).f.arrow :=
  exists_total_implementation hN q r _

/-- **Theorem 39.2**, the code of feedback. -/
theorem exists_feedbackCode (hN : RegularProjective N)
    (q : N ⟶ (AlgebraTrace.entries L rosoliniDominance.{u, v} (X ⨿ U) Y U).A.carrier)
    (r : D ⟶ (AlgebraIteration.solutions L rosoliniDominance.{u, v} X Y).A.carrier)
    [IsRegularEpi r] : ∃ c : N ⟶ D, Denotes q r c (AlgebraTrace.traceMorphism L
      rosoliniDominance.{u, v} bot_mem_sigma modelNumerals_overt.{u, v} X Y U).f.arrow :=
  exists_total_implementation hN q r _

/-- **Theorem 39.2**: presented partial computations, modulo equality of denotation, are equivalent
to the Kleisli category of `L_Σ` on domains. -/
def presentedEquivalence : Presented L rosoliniDominance.{u, v} ≌
    Kleisli (algebraMonad rosoliniDominance.{u, v} L) :=
  have := isEquivalence_interpretation (L := L) (hD := rosoliniDominance.{u, v} (p := p))
    enoughRegularProjectives
  (interpretation L rosoliniDominance.{u, v}).asEquivalence

/-- **Theorem 39.2**: the interpretation equivalence preserves the coproduct trace. -/
theorem presentedEquivalence_tr {X Y U : Presented L rosoliniDominance.{u, v}}
    (f : (sums bot_mem_sigma L rosoliniDominance.{u, v}).sum X U ⟶
      (sums bot_mem_sigma L rosoliniDominance.{u, v}).sum Y U) :
    (presentedEquivalence L).functor.map
        ((iteration bot_mem_sigma L rosoliniDominance.{u, v} modelNumerals_overt.{u, v}).tr U f) =
      (AlgebraInteraction.iteration L rosoliniDominance.{u, v} bot_mem_sigma
        modelNumerals_overt.{u, v}).tr ((presentedEquivalence L).functor.obj U)
          ((sumComparison bot_mem_sigma L rosoliniDominance.{u, v}).conj f) :=
  interpretation_tr bot_mem_sigma modelNumerals_overt.{u, v} f

/-- **Theorem 39.2, last clause**: the induced equivalence of `Int` interaction categories. -/
def interactionEquivalence :
    PresentedInteraction bot_mem_sigma L rosoliniDominance.{u, v} modelNumerals_overt.{u, v} ≌
      AlgebraInteraction.InteractionAlgebra L rosoliniDominance.{u, v} bot_mem_sigma
        modelNumerals_overt.{u, v} :=
  have := isEquivalence_interactionFunctor bot_mem_sigma L rosoliniDominance.{u, v}
    modelNumerals_overt.{u, v} enoughRegularProjectives
  (interactionFunctor bot_mem_sigma L rosoliniDominance.{u, v}
    modelNumerals_overt.{u, v}).asEquivalence

end Iteration

end Relative

end EffectiveDomainTheory
