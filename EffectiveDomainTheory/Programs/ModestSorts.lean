import EffectiveDomainTheory.Programs.RelativeCoding
import EffectiveDomainTheory.Realizers.ModestBasedDcpos
import EffectiveDomainTheory.Realizers.ModestPartialElements
import EffectiveDomainTheory.Realizers.ModestPartialMaps
import EffectiveDomainTheory.Realizers.RelativeLifting

/-!
# The sorts over domains with modest bases are modest (Theorems 39.1 and 39.2, Theorem C(3))

The proof of Theorem 39.1 chooses names for the sorts of the computational signature:

> For the iteration and feedback parameters […] start with the modest point objects of
> Theorem 24.2. Tags give modest sums and [§27] gives modest lifts. As the hom-objects of `AΣ` are
> subobjects of exponentials, Lemma 4.9 gives modesty of these parameters.

This file proves these statements in `RT(B, A)` and draws the consequence for Theorem C(3): over
domains with modest bases every operation of the signature has an implementation on the given names,
without refining them.

* `IsModestObject.disjointUnion`, `IsModestObject.coproduct`: tags give modest sums.
* `IsModestObject.lifted`: the object of partial elements of a modest object is modest.
* `IsModestObject.functionAlgebra`: a hom-object is a subobject of the exponential.
* `modest_carrier`: **every sort is modest** when the domains and the parameter objects
  are.
* `BasedDcpo.algebra` is the algebra of effective points of a dcpo with an effective basis, and
  `BasedDcpo.signatureData` interprets the domain sorts by such dcpos.
  `NumericalBasis.pointCover` covers the points by the valid names of rounded ideals, and
  `modest_points` proves that they are modest when the basis is (Theorem 24.2).
* `exists_modest_names`: a modest object is covered by a partitioned assembly which is modest.
* `exists_modest_implementation`: the signature has an implemented presentation whose names are
  partitioned modest assemblies.
* `exists_total_code`, `exists_partial_code`: on every partitioned assembly of names for the
  arguments, a total operation has a tracked implementation with values in a modest assembly of
  results, and a partial operation has an implementation with the same domain. Both come from
  `ChoiceFree`, where no external choice is used.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality FiniteSums
open ApproximationTheory CoherentSignature EffectiveBasis
open Admitted IdealSubmonad
open Partial (algebraMonad)

namespace BasedDcpo

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}
variable (hD : IsDominance ρ σ)

/-- The algebra of effective points `K D` of a dcpo with an effective basis. -/
abbrev algebra (X : BasedDcpo ρ σ) : (submonad ρ σ).Algebra :=
  (pointComparison hD).obj (X.effective hD)

/-- The carrier of the algebra `K D` is the object of effective points of `D`. -/
def pointsCarrier (D : EffectiveDcpo ρ σ) :
    (EffectiveDcpo.pointsFunctor : EffectiveDcpo ρ σ ⥤ C).obj D ≅
      ((pointComparison hD).obj D).A.carrier := Iso.refl _

/-- Data for the computational signature whose domain sorts are dcpos with effective bases. -/
def signatureData {ι κ : Type} {base : ι → Prop} (X : ι → BasedDcpo ρ σ)
    (bottom : ∀ i, base i → AlgebraRecursion.LeastPoint ((X i).algebra hD)) (param : κ → C) :
    CompModel.Data ρ σ κ base where
  domain i := (X i).algebra hD
  bottom := bottom
  param := param

end BasedDcpo

namespace Relative

open EffectiveTopos EffectiveTopos.Computability EffectiveTopos.Realizability
open EffectiveTopos.RealizabilityObject

variable {A : Type u} {p : RelativePCA A}

set_option hygiene false in
local notation "ρᵣ" => truthRepresentation.{u, v} (p := p)
set_option hygiene false in
local notation "σᵣ" => sigmaTruth.{u, v} p
set_option hygiene false in
local notation "hDᵣ" => rosoliniDominance.{u, v} (p := p)

/-! ## Closure of modest objects -/

/-- **Tags give modest sums**: a disjoint union of modest objects is modest. It embeds in
`(1 + Y) × (1 + Z)`, by `y ↦ (y, *)` and `z ↦ (*, z)`. -/
theorem IsModestObject.disjointUnion [Nontrivial A] {Y Z U : RealizabilityObject.{u, max u v} p}
    {i : Y ⟶ U} {j : Z ⟶ U} (h : IsDisjointUnion ρᵣ i j) (hY : IsModestObject Y)
    (hZ : IsModestObject Z) : IsModestObject U := by
  obtain ⟨V, _, ⟨e⟩⟩ := hY
  obtain ⟨W, _, ⟨f⟩⟩ := hZ
  have mono_some (X : Assembly.{u, max u v} p) : Mono (Assembly.quotientMap (taggedSome X)) := by
    change Mono (Assembly.embedding.map (taggedSome X))
    infer_instance
  have := mono_some V
  have := mono_some W
  let a : Y ⟶ Assembly.quotientObject (tagged V) := e.inv ≫ Assembly.quotientMap (taggedSome V)
  let b : Z ⟶ Assembly.quotientObject (tagged W) := f.inv ≫ Assembly.quotientMap (taggedSome W)
  have ha : Mono a := inferInstance
  have hb : Mono b := inferInstance
  obtain ⟨k, h₁, h₂⟩ := h.exists_desc (lift a (toUnit Y ≫ taggedPoint.{u, v} W))
    (lift (toUnit Z ≫ taggedPoint.{u, v} V) b)
  have m₁ : Mono (i ≫ k) := by
    rw [h₁]
    exact mono_of_mono_fac (lift_fst a (toUnit Y ≫ taggedPoint.{u, v} W))
  have m₂ : Mono (j ≫ k) := by
    rw [h₂]
    exact mono_of_mono_fac (lift_snd (toUnit Z ≫ taggedPoint.{u, v} V) b)
  have : Mono k := h.mono_of_disjoint m₁ m₂ fun T x y hxy => by
    rw [h₁, h₂] at hxy
    have q := congrArg (fun t => t ≫ fst _ _) hxy
    simp only [Category.assoc, lift_fst] at q
    refine degenerate_of_taggedPoint.{u, v} (X := V) (g := y ≫ toUnit Z) (h := x ≫ e.inv) ?_
    rw [Category.assoc, Category.assoc]
    exact q.symm
  exact IsModestObject.of_mono k
    (IsModestObject.prod ⟨tagged V, inferInstance, ⟨Iso.refl _⟩⟩
      ⟨tagged W, inferInstance, ⟨Iso.refl _⟩⟩)

/-- The object of partial elements of a modest object is modest (§27). -/
theorem IsModestObject.lifted [Nontrivial A] (L : ∀ Y : RealizabilityObject.{u, max u v} p,
    PartialMapClassifier ρᵣ σᵣ Y) {Y : RealizabilityObject.{u, max u v} p}
    (hY : IsModestObject Y) : IsModestObject (L Y).obj := by
  obtain ⟨X, _, ⟨e⟩⟩ := hY
  let e' : Assembly.quotientObject (perAssembly.{u, v} (p := p) (kernelPER X)) ≅ Y :=
    (Assembly.embedding.mapIso (ChoiceFree.modest_iso_perAssembly X)).symm ≪≫ e
  exact (partialElements_modest _ (L _)).of_iso
    ((PartialMapClassifier.liftingFunctor hDᵣ L).mapIso e')

/-- The object of algebra maps between modest algebras is modest: it is a subobject of the
exponential. -/
theorem IsModestObject.functionAlgebra {X Y : (submonad ρᵣ σᵣ).Algebra}
    (hX : IsModestObject X.A.carrier) (hY : IsModestObject Y.A.carrier) :
    IsModestObject ((submonad ρᵣ σᵣ).functionAlgebra X Y).A.carrier :=
  IsModestObject.of_mono ((submonad ρᵣ σᵣ).functionCode X Y) (hX.exponential hY)

/-- The coproduct of modest algebras is modest. -/
theorem IsModestObject.coproduct [Nontrivial A] {X Y : (submonad ρᵣ σᵣ).Algebra}
    (hX : IsModestObject X.A.carrier) (hY : IsModestObject Y.A.carrier) :
    IsModestObject (X ⨿ Y).A.carrier :=
  IsModestObject.disjointUnion
    (isDisjointSum_of_isColimit bot_mem_sigma _ _ (coprodIsCoprod X Y)).union hX hY

/-! ## The sorts of the signature -/

variable {ι κ : Type} {base : ι → Prop} {M : CompModel.Data ρᵣ σᵣ κ base}
variable (L : ∀ Y : RealizabilityObject.{u, max u v} p, PartialMapClassifier ρᵣ σᵣ Y)

/-- **Theorem 39.1, the names of the sorts**: over modest domains and modest parameter objects every
sort of the computational signature is modest. -/
theorem modest_carrier [Nontrivial A] (hM : ∀ i, IsModestObject (M.domain i).A.carrier)
    (hP : ∀ k, IsModestObject (M.param k)) :
    ∀ s : CompSort ι κ, IsModestObject (CompModel.carrier M L hDᵣ s)
  | .dom i => hM i
  | .par k => hP k
  | .one => IsModestObject.tensorUnit p
  | .sig => sigma_modest
  | .prod a b => (modest_carrier hM hP a).prod (modest_carrier hM hP b)
  | .sum a b => (modest_carrier hM hP a).coproduct (modest_carrier hM hP b)
  | .lift a => (modest_carrier hM hP a).lifted L
  | .fn a b => (modest_carrier hM hP a).functionAlgebra (modest_carrier hM hP b)

/-! ## Names of points -/

section Points

variable {X : BasedDcpo ρᵣ σᵣ}

/-- The effective points of the completion of an effective basis are the effective rounded
ideals. -/
def roundedPointsIso (P : EffectiveBasis hDᵣ) : roundedPoints.{u, v} P.pres ≅
    (EffectiveDcpo.pointsFunctor : EffectiveDcpo ρᵣ σᵣ ⥤ _).obj ((toEffective hDᵣ).obj P) :=
  Iso.refl _

/-- The effective points of the presented completion are those of the dcpo. -/
def NumericalBasis.pointsIso (N : NumericalBasis X) :
    idealPoints.{u, v} N.names ≅ (X.algebra hDᵣ).A.carrier :=
  roundedPointsIso (interpretAp p N.names) ≪≫
    (EffectiveDcpo.pointsFunctor : EffectiveDcpo ρᵣ σᵣ ⥤ _).mapIso N.effectiveIso ≪≫
      BasedDcpo.pointsCarrier hDᵣ (X.effective hDᵣ)

/-- **Theorem 39.1(1)** for a dcpo with a modest basis: its effective points are covered by the
valid names of their rounded ideals. -/
def NumericalBasis.pointCover (N : NumericalBasis X) :
    Assembly.quotientObject (idealNames.{u, v} N.names) ⟶ (X.algebra hDᵣ).A.carrier :=
  idealPoint N.names ≫ N.pointsIso.hom

instance (N : NumericalBasis X) : IsRegularEpi N.pointCover :=
  have := idealPoint_regularEpi N.names
  isRegularEpi_comp_iso (idealPoint N.names) N.pointsIso.hom

/-- The effective points of `D` are the effective rounded ideals of its basis. -/
def basisPointsIso (X : BasedDcpo ρᵣ σᵣ) :
    roundedPoints.{u, v} (X.toBasis hDᵣ).pres ≅ (X.algebra hDᵣ).A.carrier :=
  roundedPointsIso (X.toBasis hDᵣ) ≪≫
    (EffectiveDcpo.pointsFunctor : EffectiveDcpo ρᵣ σᵣ ⥤ _).mapIso (X.basisIso hDᵣ).symm ≪≫
      BasedDcpo.pointsCarrier hDᵣ (X.effective hDᵣ)

/-- **Theorem 24.2**: the effective points of a dcpo with a modest basis form a modest object. The
proof embeds them in the exponential `B ⇒ Σ`, without a choice of names for the basis. -/
theorem modest_points [Nontrivial A] (X : BasedDcpo ρᵣ σᵣ) (hX : IsModestObject X.basis) :
    IsModestObject (X.algebra hDᵣ).A.carrier :=
  (points_modest (X.toBasis hDᵣ).pres hX X.isEffective).of_iso (basisPointsIso X)

end Points

/-! ## Implementations -/

/-- A modest object is covered by a partitioned assembly which is modest: the valid names of its
partial equivalence relation. -/
theorem exists_modest_names {Y : RealizabilityObject.{u, max u v} p} (hY : IsModestObject Y) :
    ∃ (V : Assembly.{u, max u v} p) (q : Assembly.quotientObject V ⟶ Y),
      V.IsPartitioned ∧ V.IsModest ∧ IsRegularEpi q := by
  obtain ⟨X, _, ⟨e⟩⟩ := hY
  let e' : Assembly.quotientObject (perAssembly.{u, v} (p := p) (kernelPER X)) ≅ Y :=
    (Assembly.embedding.mapIso (ChoiceFree.modest_iso_perAssembly X)).symm ≪≫ e
  exact ⟨perCover (kernelPER X), Assembly.quotientMap (perQuotient (kernelPER X)) ≫ e'.hom,
    inferInstance, inferInstance, isRegularEpi_comp_iso _ _⟩

variable (M) in
/-- The interpretation of the computational signature by the given domains and parameter objects. -/
abbrev signatureModel : SemanticModel L (compSignature (κ := κ) base) :=
  compModel M L hDᵣ bot_mem_sigma.{u, v} modelNumerals_overt.{u, v}

/-- **Theorem 39.1(2) over modest domains**: the operations of the signature are implemented on
names which form partitioned modest assemblies. -/
theorem exists_modest_implementation [Nontrivial A]
    (hM : ∀ i, IsModestObject (M.domain i).A.carrier) (hP : ∀ k, IsModestObject (M.param k)) :
    ∃ I : ImplementedPresentation hDᵣ L (signatureModel M L), ∀ s,
      ∃ V : Assembly.{u, max u v} p, V.IsPartitioned ∧ V.IsModest ∧
        I.names s = Assembly.quotientObject V := by
  choose V q hV hV' hq using fun s => exists_modest_names (modest_carrier L hM hP s)
  obtain ⟨I, h, -⟩ := exists_implementedPresentation L (signatureModel M L)
    (fun s => Assembly.quotientObject (V s)) q
    (fun s => have := hV s; regularProjective_quotientObject _) hq
  exact ⟨I, fun s => ⟨V s, hV s, hV' s, congrFun h s⟩⟩

/-- **Theorem C(3), total operations**: on every partitioned assembly of names for the arguments, a
total operation has a tracked implementation. Its values are names in a modest assembly which
presents the results. -/
theorem exists_total_code [Nontrivial A] (hM : ∀ i, IsModestObject (M.domain i).A.carrier)
    (hP : ∀ k, IsModestObject (M.param k)) (ω : (compSignature (κ := κ) base).Total) :
    ∃ D : Assembly.{u, max u v} p, D.IsModest ∧
      ∃ r : Assembly.quotientObject D ≅
          (signatureModel M L).carrier ((compSignature (κ := κ) base).totalRes ω),
        ∀ {V : Assembly.{u, max u v} p} [V.IsPartitioned]
          (q : Assembly.quotientObject V ⟶
            ctx (signatureModel M L).carrier ((compSignature (κ := κ) base).totalArgs ω)),
          ∃ c : V ⟶ D, Assembly.quotientMap c ≫ r.hom = q ≫ (signatureModel M L).total ω := by
  obtain ⟨D, hD, ⟨r⟩⟩ := modest_carrier L hM hP ((compSignature (κ := κ) base).totalRes ω)
  exact ⟨D, hD, r, fun q => ChoiceFree.exists_total_implementation r.hom q _⟩

/-- **Theorem C(3), partial operations**: on every partitioned assembly of names for the arguments,
a partial operation has an implementation with the same domain and the same values, which are names
in a modest assembly presenting the results. -/
theorem exists_partial_code [Nontrivial A] (hM : ∀ i, IsModestObject (M.domain i).A.carrier)
    (hP : ∀ k, IsModestObject (M.param k)) (ω : (compSignature (κ := κ) base).Partial) :
    ∃ D : Assembly.{u, max u v} p, D.IsModest ∧
      ∃ r : Assembly.quotientObject D ≅
          (signatureModel M L).carrier ((compSignature (κ := κ) base).partialRes ω),
        ∀ {V : Assembly.{u, max u v} p} [V.IsPartitioned]
          (q : Assembly.quotientObject V ⟶
            ctx (signatureModel M L).carrier ((compSignature (κ := κ) base).partialArgs ω)),
          ∃ c : Assembly.quotientObject V ⟶ (L (Assembly.quotientObject D)).obj,
            c ≫ (PartialMapClassifier.liftingFunctor hDᵣ L).map r.hom =
                q ≫ (signatureModel M L).partialOp ω ∧
              domainOf L c =
                (Subobject.pullback q).obj (domainOf L ((signatureModel M L).partialOp ω)) := by
  obtain ⟨D, hD, ⟨r⟩⟩ := modest_carrier L hM hP ((compSignature (κ := κ) base).partialRes ω)
  refine ⟨D, hD, r, fun q => ?_⟩
  obtain ⟨c, hc⟩ := ChoiceFree.exists_adequate r.hom L q ((signatureModel M L).partialOp ω)
  exact ⟨c, hc, (adequate_iff.mp hc).1⟩

end Relative

end EffectiveDomainTheory
