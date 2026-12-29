import EffectiveDomainTheory.DomainTheory.PointMonad
import EffectiveDomainTheory.DomainTheory.ObservedContinuous
import EffectiveDomainTheory.DomainTheory.SplitKaroubi

/-!
# The continuous comparison (Theorem 18.2)

Write `CΣ` for the full subcategory of `EDcpoΣ` on the retracts of canonical completions
`FΣ P`. The comparison functor `K : EDcpoΣ → Alg(JΣ)` of Theorem 18.1 restricts to an
equivalence

  `CΣ ≃ Spl(Alg(JΣ)) ≃ Kar Kl(JΣ)`,

of locally ordered categories.

*Free objects.* For any adjunction `L ⊣ R` the comparison functor is fully faithful on the
objects `L P`: an algebra map `h : (RLP, Rε) → (RLQ, Rε)` is `R` of the transpose of
`h ∘ η_P`, and `R f` determines `f` through its transpose. So
`EDcpoΣ(FΣ P, FΣ Q) ≅ Pos(P, JΣ Q) ≅ Alg(JΣ)(JΣ P, JΣ Q)`, where
`K(FΣ P) ≅ JΣ P` is the free algebra by Theorem 18.1.

*Retracts.* Full faithfulness passes from objects to their retracts. A retract of `FΣ P`
goes to a retract of `JΣ P`, which is split (Proposition 11.2). Conversely, a split algebra
`X` is a retract `s, q` of a free algebra `JΣ B ≅ K(FΣ B)`. The idempotent `q s` is `K e`
for a unique idempotent `e` on `FΣ B`. Its splitting through an equalizer
(Proposition 14.5) lies in `CΣ`, and `K` carries it to a splitting of `q s`, so to `X`.
The second equivalence is Proposition 11.2.

*Order.* `K` acts on maps by `PtΣ`, which is monotone. On a retract `D` of `FΣ P` an
effective map is determined, with its order, by its restriction along `P → PtΣ(FΣ P)`
(the order isomorphism of Theorem 18.1). So `K` also reflects the order.

The corollary is the last statement of Theorem 18.2. For `D, E ∈ CΣ` a monotone map
`PtΣ D → PtΣ E` extends to an effective map `D → E` exactly when it preserves the admitted
suprema, and then the extension is unique.
-/

noncomputable section

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits CategoryTheory.Idempotents
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality IndexedLogic InternalLogic Points ObservedPreorder

/-! ## Two facts about functors -/

section General

variable {𝒞 𝒟 : Type*} [Category 𝒞] [Category 𝒟]

private theorem transpose_free {L : 𝒞 ⥤ 𝒟} {R : 𝒟 ⥤ 𝒞} (adj : L ⊣ R) {P Q : 𝒞}
    (h : R.obj (L.obj P) ⟶ R.obj (L.obj Q))
    (hh : R.map (L.map h) ≫ R.map (adj.counit.app (L.obj Q)) =
      R.map (adj.counit.app (L.obj P)) ≫ h) :
    R.map ((adj.homEquiv P (L.obj Q)).symm (adj.unit.app P ≫ h)) = h := by
  rw [Adjunction.homEquiv_counit, R.map_comp, L.map_comp, R.map_comp, Category.assoc, hh,
    ← Category.assoc, ← R.map_comp, adj.left_triangle_components, R.map_id, Category.id_comp]

/-- The comparison functor of an adjunction is fully faithful on the free objects `L P`. -/
theorem comparison_map_bijective {L : 𝒞 ⥤ 𝒟} {R : 𝒟 ⥤ 𝒞} (adj : L ⊣ R) (P Q : 𝒞) :
    Function.Bijective fun f : L.obj P ⟶ L.obj Q => (Monad.comparison adj).map f := by
  refine ⟨fun f g h => ?_, fun h => ?_⟩
  · have hf : R.map f = R.map g := congrArg Monad.Algebra.Hom.f h
    apply (adj.homEquiv P (L.obj Q)).injective
    rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, hf]
  · refine ⟨(adj.homEquiv P (L.obj Q)).symm (adj.unit.app P ≫ h.f), ?_⟩
    apply Monad.Algebra.Hom.ext
    exact transpose_free adj h.f h.h

/-- Full faithfulness passes to retracts: if `K` is bijective on `A ⟶ B`, it is bijective
on `X ⟶ Y` for retracts `X` of `A` and `Y` of `B`. -/
theorem map_bijective_of_retract (K : 𝒞 ⥤ 𝒟) {A B X Y : 𝒞}
    {sX : X ⟶ A} {rX : A ⟶ X} (hX : sX ≫ rX = 𝟙 X) {sY : Y ⟶ B} {rY : B ⟶ Y}
    (hY : sY ≫ rY = 𝟙 Y) (h : Function.Bijective fun f : A ⟶ B => K.map f) :
    Function.Bijective fun f : X ⟶ Y => K.map f := by
  have back (f : X ⟶ Y) : sX ≫ (rX ≫ f ≫ sY) ≫ rY = f := by
    simp only [Category.assoc, hY, Category.comp_id, reassoc_of% hX]
  refine ⟨fun f g hfg => ?_, fun g => ?_⟩
  · have hm : K.map (rX ≫ f ≫ sY) = K.map (rX ≫ g ≫ sY) := by
      have hfg' : K.map f = K.map g := hfg
      simp only [K.map_comp, hfg']
    rw [← back f, ← back g, h.1 hm]
  · obtain ⟨k, hk⟩ := h.2 (K.map rX ≫ g ≫ K.map sY)
    have hk' : K.map k = K.map rX ≫ g ≫ K.map sY := hk
    refine ⟨sX ≫ k ≫ rY, ?_⟩
    change K.map (sX ≫ k ≫ rY) = g
    rw [K.map_comp, K.map_comp, hk']
    calc
      _ = (K.map sX ≫ K.map rX) ≫ g ≫ (K.map sY ≫ K.map rY) := by
        simp only [Category.assoc]
      _ = g := by
        rw [← K.map_comp, ← K.map_comp, hX, hY, K.map_id, K.map_id, Category.id_comp,
          Category.comp_id]

/-- An isomorphism of monads carries free algebras to free algebras. -/
theorem free_iso_compat {M N : Monad 𝒞} (φ : M ≅ N) (P : 𝒞) :
    N.map (φ.hom.app P) ≫ N.μ.app P = (φ.inv.app (M.obj P) ≫ M.μ.app P) ≫ φ.hom.app P := by
  have hinv : φ.inv.app (M.obj P) ≫ φ.hom.app (M.obj P) = 𝟙 _ := by
    have h := congrArg (fun t : N ⟶ N => t.app (M.obj P)) φ.inv_hom_id
    simpa only [MonadHom.comp_toNatTrans, MonadHom.id_toNatTrans, NatTrans.comp_app,
      NatTrans.id_app] using h
  rw [Category.assoc, φ.hom.app_μ]
  simp only [Category.assoc]
  rw [φ.hom.naturality_assoc, reassoc_of% hinv]

end General

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω Γ : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}

/-! ## `K` on canonical completions -/

/-- `K` is fully faithful on canonical completions:
`EDcpoΣ(FΣ P, FΣ Q) ≅ Alg(JΣ)(JΣ P, JΣ Q)`. -/
theorem pointComparison_map_bijective (hD : IsDominance ρ σ) (P Q : OmegaCat ρ) :
    Function.Bijective fun f : (semanticFree ρ σ).obj P ⟶ (semanticFree ρ σ).obj Q =>
      (pointComparison hD).map f :=
  ((Monad.algebraEquivOfIsoMonads (pointMonadIso hD)).fullyFaithfulFunctor.map_bijective _
    _).comp (comparison_map_bijective (effectivePointAdj hD) P Q)

/-- `K(FΣ P) ≅ JΣ P`: the comparison sends a canonical completion to the free algebra. -/
def pointComparisonFreeIso (hD : IsDominance ρ σ) (P : OmegaCat ρ) :
    (pointComparison hD).obj ((semanticFree ρ σ).obj P) ≅ (Admitted.monad ρ σ).free.obj P :=
  Monad.Algebra.isoMk (pointFreeIso hD P) (free_iso_compat (pointMonadIso hD) P)

@[simp] theorem pointComparisonFreeIso_hom_f (hD : IsDominance ρ σ) (P : OmegaCat ρ) :
    (pointComparisonFreeIso hD P).hom.f = (pointFreeIso hD P).hom := rfl

/-- `PtΣ` is monotone on effective maps. -/
theorem effectivePoints_monotone {D E : EffectiveDcpo ρ σ} {f g : D ⟶ E} (h : f ≤ g) :
    (effectivePoints ρ σ).map f ≤ (effectivePoints ρ σ).map g := by
  intro T x
  have hf := congrArg OmegaFunctor.arrow (ptFunctor_map_ptIncl f.f)
  have hg := congrArg OmegaFunctor.arrow (ptFunctor_map_ptIncl g.f)
  simp only [OmegaFunctor.arrow_comp] at hf hg
  apply (OmegaCat.induced_relates _ _ _ _).mpr
  -- `x` lives on `ptCat D.A`, the maps on `ptFunctor.obj D.A`; glue by terms, not `rw`.
  have e₁ := (Category.assoc _ _ _).trans ((congrArg (x ≫ ·) hf).trans (Category.assoc _ _ _).symm)
  have e₂ := (Category.assoc _ _ _).trans ((congrArg (x ≫ ·) hg).trans (Category.assoc _ _ _).symm)
  exact (congrArg₂ E.A.carrier.relates e₁ e₂).mpr (h (x ≫ (ptIncl D.A).arrow))

/-- On maps out of a canonical completion, `PtΣ` reflects the order. -/
theorem le_of_effectivePoints_le (hD : IsDominance ρ σ) {P : OmegaCat ρ}
    {E : EffectiveDcpo ρ σ} {f g : (semanticFree ρ σ).obj P ⟶ E}
    (h : (effectivePoints ρ σ).map f ≤ (effectivePoints ρ σ).map g) : f ≤ g := by
  have hom (k : (semanticFree ρ σ).obj P ⟶ E) : effectivePointHomIso hD P E k =
      (effectivePointAdj hD).unit.app P ≫ (effectivePoints ρ σ).map k := by
    have h := (effectivePointAdj hD).homEquiv_unit P E k
    rw [effectivePointAdj_homEquiv] at h
    exact h
  apply (effectivePointHomIso hD P E).le_iff_le.mp
  rw [hom, hom]
  exact OmegaFunctor.comp_mono (le_refl _) h

/-! ## The category `CΣ` -/

variable (ρ σ) in
/-- `D` is a retract of a canonical completion `FΣ P`. -/
def IsCanonicalRetract (D : EffectiveDcpo ρ σ) : Prop :=
  ∃ (P : OmegaCat ρ) (s : D ⟶ (semanticFree ρ σ).obj P) (q : (semanticFree ρ σ).obj P ⟶ D),
    s ≫ q = 𝟙 D

variable (ρ σ) in
/-- `CΣ`: the full subcategory of `EDcpoΣ` on retracts of canonical completions. -/
abbrev CanonicalRetract :=
  ObjectProperty.FullSubcategory (IsCanonicalRetract ρ σ)

instance {A B : CanonicalRetract ρ σ} : Preorder (A ⟶ B) where
  le f g := f.hom ≤ g.hom
  le_refl f := le_refl f.hom
  le_trans _ _ _ h k := le_trans h k

/-- Canonical completions lie in `CΣ`. -/
theorem isCanonicalRetract_semanticFree (P : OmegaCat ρ) :
    IsCanonicalRetract ρ σ ((semanticFree ρ σ).obj P) :=
  ⟨P, 𝟙 _, 𝟙 _, Category.comp_id _⟩

/-- A retract of a canonical completion is continuous. -/
theorem IsCanonicalRetract.continuous {D : EffectiveDcpo ρ σ} (h : IsCanonicalRetract ρ σ D) :
    Ideal.IsContinuous (EffectiveDcpo.dcpo D) := by
  obtain ⟨_, _, _, hsq⟩ := h
  exact EffectiveDcpo.continuous_of_retract D hsq

/-- `K` is fully faithful on `CΣ`. -/
theorem pointComparison_map_bijective_of_retract (hD : IsDominance ρ σ)
    {D E : EffectiveDcpo ρ σ} (hDr : IsCanonicalRetract ρ σ D)
    (hEr : IsCanonicalRetract ρ σ E) :
    Function.Bijective fun f : D ⟶ E => (pointComparison hD).map f := by
  obtain ⟨P, sD, qD, hD'⟩ := hDr
  obtain ⟨Q, sE, qE, hE'⟩ := hEr
  exact map_bijective_of_retract _ hD' hE' (pointComparison_map_bijective hD P Q)

/-- `K` carries `CΣ` into the split algebras. -/
theorem isSplit_pointComparison (hD : IsDominance ρ σ) {D : EffectiveDcpo ρ σ}
    (h : IsCanonicalRetract ρ σ D) :
    (Admitted.submonad ρ σ).IsSplit ((pointComparison hD).obj D) := by
  obtain ⟨P, s, q, hsq⟩ := h
  let i := pointComparisonFreeIso hD P
  refine (Admitted.submonad ρ σ).isSplit_of_free_retract _ ((pointComparison hD).map s ≫ i.hom)
    (i.inv ≫ (pointComparison hD).map q) ?_
  rw [Category.assoc, i.hom_inv_id_assoc, ← (pointComparison hD).map_comp, hsq,
    (pointComparison hD).map_id]

/-! ## Theorem 18.2 -/

/-- The comparison restricted to `CΣ`, landing in the split algebras. -/
abbrev canonicalComparison (hD : IsDominance ρ σ) :
    CanonicalRetract ρ σ ⥤ (Admitted.submonad ρ σ).SplitCategory where
  obj D := ⟨(pointComparison hD).obj D.obj, isSplit_pointComparison hD D.property⟩
  map f := ObjectProperty.homMk ((pointComparison hD).map f.hom)
  map_id D := by
    apply ObjectProperty.hom_ext
    exact (pointComparison hD).map_id D.obj
  map_comp f g := by
    apply ObjectProperty.hom_ext
    exact (pointComparison hD).map_comp f.hom g.hom

/-- Theorem 18.2: the restricted comparison is fully faithful. -/
def canonicalComparisonFullyFaithful (hD : IsDominance ρ σ) :
    (canonicalComparison hD).FullyFaithful :=
  haveI : (canonicalComparison hD).Faithful :=
    ⟨fun {D E} f g h => by
      apply ObjectProperty.hom_ext
      exact (pointComparison_map_bijective_of_retract hD D.property E.property).1
        (congrArg (fun k : (canonicalComparison hD).obj D ⟶ (canonicalComparison hD).obj E =>
          k.hom) h)⟩
  haveI : (canonicalComparison hD).Full :=
    ⟨fun {D E} g => by
      obtain ⟨f, hf⟩ :=
        (pointComparison_map_bijective_of_retract hD D.property E.property).2 g.hom
      exact ⟨ObjectProperty.homMk f, ObjectProperty.hom_ext _ hf⟩⟩
  .ofFullyFaithful _

/-- Theorem 18.2: every split algebra is `K` of a retract of a canonical completion. -/
theorem canonicalComparison_essSurj (hD : IsDominance ρ σ) :
    (canonicalComparison hD).EssSurj where
  mem_essImage X := by
    obtain ⟨B, s, q, hsq⟩ :=
      ((Admitted.submonad ρ σ).isSplit_iff_free_retract X.obj).mp X.property
    let K := pointComparison hD
    let i := pointComparisonFreeIso hD B
    let s' := s ≫ i.inv
    let q' := i.hom ≫ q
    have hsq' : s' ≫ q' = 𝟙 X.obj := by
      simp only [s', q', Category.assoc, i.inv_hom_id_assoc, hsq]
    have bij := pointComparison_map_bijective hD B B
    obtain ⟨e, he⟩ := bij.2 (q' ≫ s')
    have he' : K.map e = q' ≫ s' := he
    have hee : e ≫ e = e := bij.1 (by
      change K.map (e ≫ e) = K.map e
      rw [K.map_comp, he', Category.assoc, ← Category.assoc s', hsq', Category.id_comp])
    let S := equalizerSplitting e hee
    let Y : CanonicalRetract ρ σ := ⟨S.obj, ⟨B, S.inclusion, S.project, S.split⟩⟩
    let iso : K.obj S.obj ≅ X.obj :=
      { hom := K.map S.inclusion ≫ q'
        inv := s' ≫ K.map S.project
        hom_inv_id := by
          calc
            _ = K.map S.inclusion ≫ (q' ≫ s') ≫ K.map S.project := by
              simp only [Category.assoc]
            _ = K.map (S.inclusion ≫ e ≫ S.project) := by
              rw [K.map_comp, K.map_comp, he']
            _ = _ := by rw [S.split_id, K.map_id]
        inv_hom_id := by
          calc
            _ = s' ≫ K.map (S.project ≫ S.inclusion) ≫ q' := by
              simp only [K.map_comp, Category.assoc]
            _ = s' ≫ (q' ≫ s') ≫ q' := by rw [S.idempotent, he']
            _ = (s' ≫ q') ≫ (s' ≫ q') := by simp only [Category.assoc]
            _ = _ := by rw [hsq', Category.id_comp] }
    exact ⟨Y, ⟨ObjectProperty.isoMk _ (X := (canonicalComparison hD).obj Y) (Y := X) iso⟩⟩

/-- **Theorem 18.2 (continuous comparison):** `CΣ ≃ Spl(Alg(JΣ))`. -/
def canonicalEquiv (hD : IsDominance ρ σ) :
    CanonicalRetract ρ σ ≌ (Admitted.submonad ρ σ).SplitCategory := by
  letI : (canonicalComparison hD).IsEquivalence :=
    ⟨(canonicalComparisonFullyFaithful hD).faithful, (canonicalComparisonFullyFaithful hD).full,
      canonicalComparison_essSurj hD⟩
  exact (canonicalComparison hD).asEquivalence

@[simp] theorem canonicalEquiv_functor (hD : IsDominance ρ σ) :
    (canonicalEquiv hD).functor = canonicalComparison hD := rfl

/-- **Theorem 18.2:** `CΣ ≃ Kar Kl(JΣ)`. -/
def canonicalKaroubiEquiv (hD : IsDominance ρ σ) :
    CanonicalRetract ρ σ ≌ (Admitted.submonad ρ σ).KaroubiKleisli :=
  (canonicalEquiv hD).trans (Admitted.submonad ρ σ).splitCompletionEquiv.symm

/-- Theorem 18.2: the equivalence is locally ordered. -/
theorem canonicalComparison_order (hD : IsDominance ρ σ) {D E : CanonicalRetract ρ σ}
    (f g : D ⟶ E) : (canonicalComparison hD).map f ≤ (canonicalComparison hD).map g ↔ f ≤ g := by
  change (effectivePoints ρ σ).map f.hom ≤ (effectivePoints ρ σ).map g.hom ↔ f.hom ≤ g.hom
  refine ⟨fun h => ?_, effectivePoints_monotone⟩
  obtain ⟨P, s, q, hsq⟩ := D.property
  have hq : q ≫ f.hom ≤ q ≫ g.hom := le_of_effectivePoints_le hD (by
    rw [(effectivePoints ρ σ).map_comp, (effectivePoints ρ σ).map_comp]
    exact OmegaFunctor.comp_mono (le_refl _) h)
  have hh := effective_comp_mono (le_refl s) hq
  rwa [← Category.assoc, ← Category.assoc, hsq, Category.id_comp, Category.id_comp] at hh

/-- **Theorem 18.2, extension:** for `D, E ∈ CΣ`, a monotone map `PtΣ D → PtΣ E` extends to
an effective map `D → E` exactly when it is a `JΣ`-algebra morphism, and the extension is
unique. -/
theorem existsUnique_extension_iff (hD : IsDominance ρ σ) {D E : CanonicalRetract ρ σ}
    (f : (effectivePoints ρ σ).obj D.obj ⟶ (effectivePoints ρ σ).obj E.obj) :
    (∃! g : D.obj ⟶ E.obj, (effectivePoints ρ σ).map g = f) ↔
      (Admitted.submonad ρ σ).PreservesSup (X := (pointComparison hD).obj D.obj)
        (Y := (pointComparison hD).obj E.obj) f := by
  have bij := pointComparison_map_bijective_of_retract hD D.property E.property
  constructor
  · rintro ⟨g, rfl, -⟩
    exact ((pointComparison hD).map g).h
  · intro hf
    let a : (pointComparison hD).obj D.obj ⟶ (pointComparison hD).obj E.obj := ⟨f, hf⟩
    obtain ⟨g, hg⟩ := bij.2 a
    refine ⟨g, congrArg Monad.Algebra.Hom.f hg, fun g' hg' => bij.1 ?_⟩
    change (pointComparison hD).map g' = (pointComparison hD).map g
    rw [show (pointComparison hD).map g = a from hg]
    exact Monad.Algebra.Hom.ext hg'

end EffectiveDomainTheory
