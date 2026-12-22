import EffectiveDomainTheory.RoundedMaps

/-!
# The morphisms in the comparison (Proposition 20.2)

*Proposition 20.2.* For searchable `(B, r)` and `(C, s)`:
- The rounded `JΣ`-Kleisli arrows `m : B → JΣ C` are exactly the rounded ideal-valued
  relations whose membership matrix `m(b, c)` is `Σ`-classified (`roundedKleisliEquiv`).
- Their extensions are exactly the algebra maps between the corresponding fixed algebras
  (`karoubiHomEquiv`, with the splitting of Proposition 12.2).
- They are exactly the effective Scott maps `D_r → D_s` under passage to effective points
  (`fixedEquiv`, `fixedEquiv_comm`).

The proof applies Lemma 19.10 to the rows of `m`, uses that `JΣ`-Kleisli equations are
ordinary equations because `JΣ C ↪ Idl(C)` reflects equality, and then applies
Theorem 20.1 to the same positive matrix. The result is fullness and faithfulness of
`PtΣ` on actual morphisms between searchable completions
(`pointComparison_map_bijective`).
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits CategoryTheory.Idempotents
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality IndexedLogic InternalLogic

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω Γ : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}

namespace IdealDoctrine

variable (D : IdealDoctrine ρ)

/-- Arrows of split algebras are arrows of algebras. -/
def splitHomEquiv {X Y : D.SplitCategory} : (X ⟶ Y) ≃ (X.obj ⟶ Y.obj) where
  toFun g := g.hom
  invFun f := ObjectProperty.homMk f
  left_inv _ := ObjectProperty.hom_ext _ rfl
  right_inv _ := rfl

end IdealDoctrine

namespace ApproximationPresentation

variable {R S : ApproximationPresentation ρ}

/-! ## Rounded `JΣ`-Kleisli arrows -/

/-- (20.1) for `JΣ`-Kleisli arrows: `m = s_J ⋆ m ⋆ r_J`. -/
def IsRoundedJ (hD : IsDominance ρ σ) (hR : R.IsSearchable σ) (hS : S.IsSearchable σ)
    (m : R.B ⟶ (Admitted.doctrine ρ σ).obj S.B) : Prop :=
  rJ hD hR ≫ (Admitted.doctrine ρ σ).extend m ≫ (Admitted.doctrine ρ σ).extend (rJ hD hS) = m

theorem roundedJ_incl (hD : IsDominance ρ σ) (hR : R.IsSearchable σ) (hS : S.IsSearchable σ)
    (m : R.B ⟶ (Admitted.doctrine ρ σ).obj S.B) :
    (rJ hD hR ≫ (Admitted.doctrine ρ σ).extend m ≫ (Admitted.doctrine ρ σ).extend (rJ hD hS)) ≫
        (Admitted.doctrine ρ σ).incl S.B =
      R.r ≫ Ideal.extend (m ≫ (Admitted.doctrine ρ σ).incl S.B) ≫ Ideal.extend S.r := by
  have e₁ := extend_rJ_incl hD hS
  have e₂ := (Admitted.doctrine ρ σ).extend_incl m
  simp only [Category.assoc, e₁, reassoc_of% e₂, rJ_incl_assoc, ext]

/-- `JΣ`-Kleisli roundedness is ordinary roundedness, since the inclusion
`JΣ C ↪ Idl(C)` reflects equality. -/
theorem isRoundedJ_iff (hD : IsDominance ρ σ) (hR : R.IsSearchable σ) (hS : S.IsSearchable σ)
    (m : R.B ⟶ (Admitted.doctrine ρ σ).obj S.B) :
    IsRoundedJ hD hR hS m ↔ R.IsRoundedArrow S (m ≫ (Admitted.doctrine ρ σ).incl S.B) := by
  unfold IsRoundedJ IsRoundedArrow
  rw [← roundedJ_incl hD hR hS]
  exact ⟨fun h => by rw [h], fun h => (Admitted.doctrine ρ σ).hom_ext h⟩

/-- **Proposition 20.2**, rows: a rounded ideal-valued relation is `JΣ`-valued iff its
membership matrix is `Σ`-classified (Lemma 19.10 in the context `b : B`). -/
theorem admitted_iff_classified (hD : IsDominance ρ σ) (hS : S.IsSearchable σ)
    {m : R.B ⟶ Ideal.obj S.B} (hm : R.IsRoundedArrow S m) :
    (Admitted.locus σ S.B).Factors m.arrow ↔ Admissible ρ σ (Ideal.kleisliMatrix m).relation := by
  have hrow : S.locus.Factors m.arrow :=
    (S.factors_locus _).mpr (congrArg OmegaFunctor.arrow ((isRoundedArrow_iff m).mp hm).1)
  have e : m.arrow = S.locus.factorThru m.arrow hrow ≫ S.locus.arrow :=
    (Subobject.factorThru_arrow _ _ _).symm
  have hmat : S.memberFamily (S.locus.factorThru m.arrow hrow) =
      (Ideal.kleisliMatrix m).relation := by
    change Family.changeParam (Ideal.family S.B) _ = Family.changeParam (Ideal.family S.B) _
    rw [Subobject.factorThru_arrow]
  rw [e, admitted_iff hD hS, hmat]

variable (R S) in
/-- **Proposition 20.2.** The rounded `JΣ`-Kleisli arrows `B → JΣ C` are exactly the rounded
ideal-valued relations whose membership matrix is `Σ`-classified. -/
def roundedKleisliEquiv (hD : IsDominance ρ σ) (hR : R.IsSearchable σ) (hS : S.IsSearchable σ) :
    {m : R.B ⟶ (Admitted.doctrine ρ σ).obj S.B // IsRoundedJ hD hR hS m} ≃
      {m : R.B ⟶ Ideal.obj S.B //
        R.IsRoundedArrow S m ∧ Admissible ρ σ (Ideal.kleisliMatrix m).relation} where
  toFun m := ⟨m.1 ≫ (Admitted.doctrine ρ σ).incl S.B, (isRoundedJ_iff hD hR hS m.1).mp m.2,
    (admitted_iff_classified hD hS ((isRoundedJ_iff hD hR hS m.1).mp m.2)).mp
      (Subobject.factors_comp_arrow m.1.arrow)⟩
  invFun m := ⟨(Admitted.doctrine ρ σ).corestrict m.1 ((admitted_iff_classified hD hS m.2.1).mpr m.2.2),
    (isRoundedJ_iff hD hR hS _).mpr (by rw [IdealDoctrine.corestrict_incl]; exact m.2.1)⟩
  left_inv m := Subtype.ext ((Admitted.doctrine ρ σ).hom_ext (IdealDoctrine.corestrict_incl _ _ _))
  right_inv m := Subtype.ext (IdealDoctrine.corestrict_incl _ _ _)

/-! ## The fixed algebras as split idempotents of `Kl(JΣ)` -/

/-- `(B, r_J)` as an object of `Kar Kl(JΣ)`. -/
def karoubi (hD : IsDominance ρ σ) (hR : R.IsSearchable σ) :
    (Admitted.doctrine ρ σ).KaroubiKleisli where
  X := Kleisli.mk (Admitted.doctrine ρ σ).monad R.B
  p := ⟨rJ hD hR⟩
  idem := Kleisli.hom_ext (rJ_idempotent hD hR)

/-- Rounded `JΣ`-Kleisli arrows are the arrows of `Kar Kl(JΣ)`. -/
def karoubiHomEquiv (hD : IsDominance ρ σ) (hR : R.IsSearchable σ) (hS : S.IsSearchable σ) :
    {m : R.B ⟶ (Admitted.doctrine ρ σ).obj S.B // IsRoundedJ hD hR hS m} ≃
      (karoubi hD hR ⟶ karoubi hD hS) where
  toFun m := ⟨⟨m.1⟩, Kleisli.hom_ext (by
    change rJ hD hR ≫ (Admitted.doctrine ρ σ).extend
      (m.1 ≫ (Admitted.doctrine ρ σ).extend (rJ hD hS)) = m.1
    rw [IdealDoctrine.extend_assoc]
    exact m.2)⟩
  invFun k := ⟨k.f.of, by
    have h := congrArg Kleisli.Hom.of k.comm
    change rJ hD hR ≫ (Admitted.doctrine ρ σ).extend
      (k.f.of ≫ (Admitted.doctrine ρ σ).extend (rJ hD hS)) = k.f.of at h
    unfold IsRoundedJ
    rw [← IdealDoctrine.extend_assoc]
    exact h⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem karoubiToSplit_obj (hD : IsDominance ρ σ) (hR : R.IsSearchable σ) :
    ((Admitted.doctrine ρ σ).karoubiToSplit.obj (karoubi hD hR)).obj = (fixedSplitting hD hR).obj :=
  rfl

theorem fixedSplitting_inclusion_arrow (hD : IsDominance ρ σ) (hR : R.IsSearchable σ) :
    (fixedSplitting hD hR).inclusion.f.arrow = (fixedLocus hD hR).arrow :=
  rfl

variable (R S) in
/-- **Proposition 20.2.** Effective maps `D_r → D_s`, rounded `Σ`-classified matrices,
rounded `JΣ`-Kleisli arrows, and algebra maps between the fixed algebras of `r♯` and `s♯`
are in bijection. -/
def fixedEquiv (hD : IsDominance ρ σ) (hR : R.IsSearchable σ) (hS : S.IsSearchable σ) :
    (R.effective hD ⟶ S.effective hD) ≃
      ((fixedSplitting hD hR).obj ⟶ (fixedSplitting hD hS).obj) :=
  (R.effectiveEquiv S hD hR hS).trans <| (roundedKleisliEquiv R S hD hR hS).symm.trans <|
    (karoubiHomEquiv hD hR hS).trans <|
      ((Admitted.doctrine ρ σ).karoubiToSplit_fullyFaithful.homEquiv).trans
        (Admitted.doctrine ρ σ).splitHomEquiv

/-- Proposition 20.2: the algebra map attached to an effective map is the extension of its
`JΣ`-Kleisli arrow, transported between the splittings. -/
theorem fixedEquiv_apply (hD : IsDominance ρ σ) (hR : R.IsSearchable σ) (hS : S.IsSearchable σ)
    (f : R.effective hD ⟶ S.effective hD) :
    R.fixedEquiv S hD hR hS f = (fixedSplitting hD hR).inclusion ≫
      (Admitted.doctrine ρ σ).extendFree
        ((roundedKleisliEquiv R S hD hR hS).symm (R.effectiveEquiv S hD hR hS f)).1 ≫
      (fixedSplitting hD hS).project :=
  rfl

/-- **Proposition 20.2**, under passage to effective points: through the identification of
Lemma 19.10, the algebra map attached to `F` is `PtΣ(F)`. -/
theorem fixedEquiv_comm (hD : IsDominance ρ σ) (hR : R.IsSearchable σ) (hS : S.IsSearchable σ)
    (f : R.effective hD ⟶ S.effective hD) :
    R.fixedEquiv S hD hR hS f ≫ (fixedAlgebraIso hD hS).hom =
      (fixedAlgebraIso hD hR).hom ≫ (pointComparison hD).map f := by
  set m := R.mapKleisli S f.f.map with hm_def
  have hm : R.IsRoundedArrow S m := mapKleisli_rounded (scottMap f)
  set mJ := ((roundedKleisliEquiv R S hD hR hS).symm (R.effectiveEquiv S hD hR hS f)).1
  have hmJ : mJ ≫ (Admitted.doctrine ρ σ).incl S.B = m := IdealDoctrine.corestrict_incl _ _ _
  -- the fixed side, read in `Idl(C)`
  have hext : (Admitted.doctrine ρ σ).extend mJ ≫ (Admitted.doctrine ρ σ).extend (rJ hD hS) ≫
      (Admitted.doctrine ρ σ).incl S.B = (Admitted.doctrine ρ σ).incl R.B ≫ Ideal.extend m := by
    rw [extend_rJ_incl, ← Category.assoc, IdealDoctrine.extend_incl, Category.assoc, hmJ, ext,
      Ideal.extend_assoc, ((isRoundedArrow_iff m).mp hm).1]
  have hA : R.fixedEquiv S hD hR hS f ≫ (fixedSplitting hD hS).inclusion =
      (fixedSplitting hD hR).inclusion ≫ (Admitted.doctrine ρ σ).extendFree mJ ≫
        (Admitted.doctrine ρ σ).extendFree (rJ hD hS) := by
    rw [fixedEquiv_apply, Category.assoc, Category.assoc, (fixedSplitting hD hS).idempotent]
  have hL : (R.fixedEquiv S hD hR hS f).f ≫ (fixedSplitting hD hS).inclusion.f ≫
      (Admitted.doctrine ρ σ).incl S.B =
      (fixedSplitting hD hR).inclusion.f ≫ (Admitted.doctrine ρ σ).incl R.B ≫ Ideal.extend m := by
    have h := congrArg (fun g => g.f ≫ (Admitted.doctrine ρ σ).incl S.B) hA
    rw [Monad.Algebra.comp_f, Monad.Algebra.comp_f, Monad.Algebra.comp_f,
      IdealDoctrine.extendFree_f, IdealDoctrine.extendFree_f] at h
    rw [Category.assoc (R.fixedEquiv S hD hR hS f).f, Category.assoc
      (fixedSplitting hD hR).inclusion.f, Category.assoc ((Admitted.doctrine ρ σ).extend mJ),
      hext] at h
    exact h
  have hL' : (R.fixedEquiv S hD hR hS f).f.arrow ≫ (fixedLocus hD hS).arrow ≫
      (Admitted.locus σ S.B).arrow =
      (fixedLocus hD hR).arrow ≫ (Admitted.locus σ R.B).arrow ≫ (Ideal.extend m).arrow :=
    congrArg OmegaFunctor.arrow hL
  -- the point side, read in `Idl(C)`
  have hF : f.f.map.arrow ≫ S.locus.arrow = R.locus.arrow ≫ (Ideal.extend m).arrow :=
    (congrArg OmegaFunctor.arrow (incl_extend_mapKleisli (scottMap f))).symm
  have hR' : ((pointComparison hD).map f).f.arrow ≫
      (Points.points σ S.rounded (S.obs σ)).arrow =
      (Points.points σ R.rounded (R.obs σ)).arrow ≫ f.f.map.arrow :=
    ObservedPreorder.pointsFunctor_map_arrow f.f
  apply Monad.Algebra.Hom.ext
  apply OmegaFunctor.ext
  apply (cancel_mono ((Points.points σ S.rounded (S.obs σ)).arrow ≫ S.locus.arrow)).mp
  simp only [Monad.Algebra.comp_f, OmegaFunctor.arrow_comp, Category.assoc]
  rw [fixedAlgebraIso_hom_arrow hD hS, hL', reassoc_of% hR', hF,
    reassoc_of% (fixedAlgebraIso_hom_arrow hD hR)]

/-- **Proposition 20.2**, fullness and faithfulness on actual morphisms: `PtΣ` is a bijection
on effective maps between searchable completions. -/
theorem pointComparison_map_bijective (hD : IsDominance ρ σ) (hR : R.IsSearchable σ)
    (hS : S.IsSearchable σ) :
    Function.Bijective
      (fun f : R.effective hD ⟶ S.effective hD => (pointComparison hD).map f) := by
  have e : (fun f : R.effective hD ⟶ S.effective hD => (pointComparison hD).map f) =
      ((R.fixedEquiv S hD hR hS).trans
        ((fixedAlgebraIso hD hR).homCongr (fixedAlgebraIso hD hS))) := by
    funext f
    rw [Equiv.trans_apply, Iso.homCongr_apply, fixedEquiv_comm, ← Category.assoc,
      Iso.inv_hom_id, Category.id_comp]
  rw [e]
  exact Equiv.bijective _

end ApproximationPresentation

end EffectiveDomainTheory
