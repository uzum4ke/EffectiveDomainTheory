import EffectiveDomainTheory.Realizers.RelativeSearch
import EffectiveDomainTheory.DomainTheory.RoundedPoints

/-!
# Modesty and covers of effective rounded ideals (Theorem 24.2)

Let `(B, r)` be an effective basis in `RT(B, A)` with a modest basis. By
Theorem 19.10, `PtΣ(D_r) = D_r ×_{Ω^B} Σ^B`. This exhibits the point object as a subobject of
`Σ^B`, cut out by inhabitedness, lower closure, directedness and rounding. In the nondegenerate
case `Σ^B` is modest (Lemmas 4.9 and 24.1), so `PtΣ(D_r)` is modest.

* `points_mono_sigmaPower`: the mono `PtΣ(D_r) ↪ Σ^B`.
* `points_modest`: **Theorem 24.2**, nondegenerate case. `PtΣ(D_r)` is modest.
* `points_perPresentation`: the canonical PER of `PtΣ(D_r)` and its regular-epimorphic support
  cover. The cover is regular epic, hence locally surjective in every parameter context.
* `points_modest_of_subsingleton`: **Theorem 24.2**, degenerate case of the one-element PCA. A
  modest basis is subterminal, so the inhabited rounded ideals form a subterminal object.
* `roundedPoints_modest`: **Theorem 24.2**, both cases.

Here the PER is given abstractly, as the kernel PER of a modest presentation. The explicit
description, by stream names for membership with evidence for ideality and rounding, is in
`RelativeIdealNames` (`idealPER`, `idealPoint_regularEpi`, `idealNamesIso`).
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v

namespace EffectiveDomainTheory.Relative

open EffectiveTopos EffectiveTopos.Computability EffectiveTopos.Realizability
open EffectiveTopos.RealizabilityObject
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open IndexedLogic

variable {A : Type u} {p : RelativePCA A}

/-- The effective-point object `PtΣ(D_r)` of a rounded presentation in `RT(B, A)`. -/
abbrev roundedPoints (R : AbstractBasis (truthRepresentation (p := p))) :
    RealizabilityObject.{u, max u v} p :=
  (Points.points (sigmaTruth.{u, v} p) R.rounded (R.obs (sigmaTruth p)) : _)

/-- Theorem 19.10 exhibits `PtΣ(D_r)` as a subobject of `Σ^B`. -/
theorem points_mono_sigmaPower (R : AbstractBasis (truthRepresentation (p := p)))
    (hR : R.IsEffective (sigmaTruth.{u, v} p)) :
    ∃ m : roundedPoints.{u, v} R ⟶ (ihom R.B.carrier).obj (sigmaObject.{u, v} p), Mono m := by
  have e : roundedPoints R ≅ (R.sigmaRounded (sigmaTruth p) : RealizabilityObject p) :=
    Subobject.isoOfEq _ _ (AbstractBasis.points_eq rosoliniDominance hR)
  let S := sigmaPower (Ω := truthValues.{u, v} p) (sigmaTruth.{u, v} p) R.B.carrier
  have hsq := Subobject.isPullback R.membership S
  have : Mono (Subobject.pullbackπ R.membership S) := hsq.mono_fst_of_mono
  refine ⟨e.hom ≫ Subobject.pullbackπ R.membership S ≫
    (Subobject.underlyingIso ((ihom R.B.carrier).map (sigmaTruth.{u, v} p).arrow)).hom, ?_⟩
  infer_instance

/-- **Theorem 24.2** (Modesty of effective rounded ideals), nondegenerate case. If `(B, r)` is an
effective basis with modest basis, then `PtΣ(D_r)` is modest. -/
theorem points_modest [Nontrivial A]
    (R : AbstractBasis (truthRepresentation (p := p)))
    (hB : IsModestObject R.B.carrier) (hR : R.IsEffective (sigmaTruth.{u, v} p)) :
    IsModestObject (roundedPoints.{u, v} R) := by
  obtain ⟨m, _⟩ := points_mono_sigmaPower R hR
  exact IsModestObject.of_mono m (IsModestObject.exponential hB sigma_modest)

/-- Theorem 24.2: the canonical PER of `PtΣ(D_r)` and its support cover. The quotient of the
support cover is regular epic onto `PtΣ(D_r)`. So every family of points, over any parameter,
lifts locally to names. -/
theorem points_perPresentation [Nontrivial A]
    (R : AbstractBasis (truthRepresentation (p := p)))
    (hB : IsModestObject R.B.carrier) (hR : R.IsEffective (sigmaTruth.{u, v} p)) :
    ∃ (ρ : PER A) (q : Assembly.quotientObject (perCover.{u, v} (p := p) ρ) ⟶
      roundedPoints.{u, v} R), IsRegularEpi q := by
  obtain ⟨X, _, ⟨e⟩⟩ := points_modest R hB hR
  refine ⟨kernelPER X, Assembly.quotientMap (perQuotient (kernelPER X)) ≫
    Assembly.embedding.map (modest_iso_perAssembly X).inv ≫ e.hom, ?_⟩
  have : IsRegularEpi (Assembly.embedding.map (modest_iso_perAssembly X).inv ≫ e.hom) := by
    infer_instance
  exact isRegularEpi_comp _ _

/-! ### The degenerate case -/

/-- A modest assembly over a one-element algebra has at most one element. -/
theorem subsingleton_of_modest [Subsingleton A] (X : Assembly.{u, v} p) [X.IsModest] :
    Subsingleton X := by
  constructor
  intro x y
  obtain ⟨a, ha⟩ := X.inhabited x
  obtain ⟨b, hb⟩ := X.inhabited y
  rw [Subsingleton.elim a b] at ha
  exact Assembly.IsModest.eq_of_realizes _ _ _ ha hb

/-- Over a one-element algebra modest objects are subterminal. -/
theorem IsModestObject.subterminal [Subsingleton A] {Y : RealizabilityObject.{u, max u v} p}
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

/-- Over a subterminal basis there is only one ideal: every basis element is a member of every
ideal, by inhabitedness. -/
theorem ideal_eq_of_subterminal {P : OmegaCat (truthRepresentation (p := p))}
    (hP : ∀ ⦃T : RealizabilityObject.{u, max u v} p⦄ (f g : T ⟶ P.carrier), f = g)
    {Γ : RealizabilityObject.{u, max u v} p} (I K : Γ ⟶ (Ideal.obj P).carrier) : I = K := by
  have mem_all (J : Γ ⟶ (Ideal.obj P).carrier) ⦃T : RealizabilityObject.{u, max u v} p⦄
      (e : T ⟶ Γ) (a : T ⟶ P.carrier) : Ideal.Mem P a (e ≫ J) := by
    obtain ⟨S, d, hd, b, hb⟩ := Ideal.inhabited P (e ≫ J)
    rw [hP b (d ≫ a)] at hb
    exact Ideal.mem_reflect P d hb
  exact Ideal.ext P fun _ e a => ⟨fun _ => mem_all K e a, fun _ => mem_all I e a⟩

/-- Over a subterminal basis the effective-point object is subterminal. -/
theorem roundedPoints_subterminal (R : AbstractBasis (truthRepresentation (p := p)))
    (hB : ∀ ⦃T : RealizabilityObject.{u, max u v} p⦄ (f g : T ⟶ R.B.carrier), f = g)
    {T : RealizabilityObject.{u, max u v} p} (x y : T ⟶ roundedPoints.{u, v} R) : x = y := by
  apply (cancel_mono (Points.points (sigmaTruth.{u, v} p) R.rounded
    (R.obs (sigmaTruth p))).arrow).mp
  apply (cancel_mono R.locus.arrow).mp
  simp only [Category.assoc]
  exact ideal_eq_of_subterminal hB _ _

/-- In the one-element PCA a subterminal object is modest: it is presented by an assembly with
at most one element. -/
theorem isModestObject_of_subterminal [Subsingleton A] {Y : RealizabilityObject.{u, max u v} p}
    (h : ∀ ⦃T : RealizabilityObject.{u, max u v} p⦄ (f g : T ⟶ Y), f = g) :
    IsModestObject Y := by
  let t : Y ⟶ globalOne.{u, v} p := globalOneIsTerminal.from Y
  have : Mono t := ⟨fun f g _ => h f g⟩
  obtain ⟨Z, i, m, -⟩ := exists_assembly_subobject t
  let pt (w : Z) : Z.Point :=
    ⟨w, (Z.inhabited w).choose, Subsingleton.elim p.k (Z.inhabited w).choose ▸ p.k_mem,
      (Z.inhabited w).choose_spec⟩
  have hZ (z z' : Z) : z = z' := by
    have e := h (Assembly.quotientMap
        (Assembly.constPoint (Assembly.partitionedUnit.{u, max u v} p) (pt z)) ≫ i.hom)
      (Assembly.quotientMap
        (Assembly.constPoint (Assembly.partitionedUnit.{u, max u v} p) (pt z')) ≫ i.hom)
    rw [cancel_mono] at e
    exact congrArg (fun k => Assembly.Hom.toFun k PUnit.unit)
      (Assembly.embedding.map_injective e)
  exact ⟨Z, ⟨fun _ x y _ _ => hZ x y⟩, ⟨i⟩⟩

/-- **Theorem 24.2**, degenerate case of the one-element PCA. A modest basis is subterminal, so
its inhabited rounded ideals form a subterminal, hence modest, object. -/
theorem points_modest_of_subsingleton [Subsingleton A]
    (R : AbstractBasis (truthRepresentation (p := p)))
    (hB : IsModestObject R.B.carrier) : IsModestObject (roundedPoints.{u, v} R) :=
  isModestObject_of_subterminal fun _ x y =>
    roundedPoints_subterminal R (fun _ f g => hB.subterminal f g) x y

/-- **Theorem 24.2** (Modesty of effective rounded ideals). If `(B, r)` is an effective modest
abstract basis, then `PtΣ(D_r)` is modest. -/
theorem roundedPoints_modest (R : AbstractBasis (truthRepresentation (p := p)))
    (hB : IsModestObject R.B.carrier) (hR : R.IsEffective (sigmaTruth.{u, v} p)) :
    IsModestObject (roundedPoints.{u, v} R) := by
  rcases subsingleton_or_nontrivial A with _ | _
  · exact points_modest_of_subsingleton R hB
  · exact points_modest R hB hR

end EffectiveDomainTheory.Relative
