/-
Copyright (c) 2026 Conor Sheridan. All rights reserved.
-/
import EffectiveDomainTheory.RoundedSeparation
import EffectiveDomainTheory.PositiveSpectra

/-!
# Products of searchable presentations (Appendix C.4)

Let `(B, r)` and `(C, s)` be searchable presentations. On the product preorder `B × C` put

  `(ρ × σ)((b, c), (b', c')) = ρ(b, b') ∧ σ(c, c')`,

whose rows are the products `r(b) × s(c)` (`prod`, `prod_approx`). The carrier is overt.
Each row is a product of ideals, hence an ideal. Interpolation follows by pairing the two
intermediate witnesses (`prodR_idempotent`). This gives a searchable presentation
(`IsSearchable.prod`).

*Proposition C.4.1* (`prodIso`, `prodIsLimit`, `effectiveProdIsLimit`): the effective
dcpo of `r × s` is canonically the categorical product of `(D_r, O_r)` and `(D_s, O_s)`.

* The projections are the effective maps of the matrices `(b, c) ↦ r(b)` and
  `(b, c) ↦ s(c)` (Theorem 4.46). On a rounded ideal `K` of `B × C` they take the two
  lower projections (`mem_fstHom`, `mem_sndHom`).
* An ideal `K` equals the product of its two lower projections, by directedness and lower
  closure. Inhabitedness makes the projections of `I × J` recover `I` and `J`. Hence
  `D_{r×s} ≅ D_r × D_s` with coordinatewise directed suprema (`completionProdIso`).
* A coordinate observation of `r × s` is the conjunction of a coordinate observation of
  each factor (`coordinate_comap_pair`). The open of a general `Σ`-valued rounded trace
  `S : B × C → Σ` is `(I, J) ↦ ∃(b, c) [I(b) ∧ J(c) ∧ S(b, c)]` (`mem_extension_pair`).
  This is an overt union of rectangle observations, the union being over the
  `Σ`-subfamily `{(b, c) | S(b, c)}` of the overt basis. Conversely the rectangles pull
  back to observations of `r × s`. So the observation structure of `r × s` is exactly
  the one of Proposition 4.19 (`obs_iff`).
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality IndexedLogic InternalLogic

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω Γ Δ : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}

namespace ApproximationPresentation

/-! ## The product presentation -/

section Presentation

variable (R S : ApproximationPresentation ρ)

/-- The rows `(b, c) ↦ r(b) × s(c)`. -/
def prodRows : (R.B.product S.B).carrier ⟶ (Ideal.obj (R.B.product S.B)).carrier :=
  lift (fst R.B.carrier S.B.carrier ≫ R.r.arrow) (snd R.B.carrier S.B.carrier ≫ S.r.arrow) ≫
    Ideal.productIdeal R.B S.B

theorem mem_prodRows (p x : Γ ⟶ (R.B.product S.B).carrier) :
    Ideal.Mem (R.B.product S.B) p (x ≫ R.prodRows S) ↔
      R.Approx (p ≫ fst R.B.carrier S.B.carrier) (x ≫ fst R.B.carrier S.B.carrier) ∧
        S.Approx (p ≫ snd R.B.carrier S.B.carrier) (x ≫ snd R.B.carrier S.B.carrier) := by
  rw [prodRows, ← Category.assoc, comp_lift, Ideal.mem_productIdeal]
  simp only [Approx, Category.assoc]

/-- `ρ × σ` as an ideal-valued arrow on the product preorder. -/
def prodR : R.B.product S.B ⟶ Ideal.obj (R.B.product S.B) :=
  OmegaFunctor.ofArrow (R.prodRows S) (by
    intro T x y h
    have h' := (OmegaCat.product_relates ..).mp h
    apply (Ideal.relates_iff ..).mpr
    intro V e p hp
    have hp' := (R.mem_prodRows S p (e ≫ x)).mp (by simpa only [Category.assoc] using hp)
    have hy := (R.mem_prodRows S p (e ≫ y)).mpr
      ⟨hp'.1.upper (by simpa only [Category.assoc] using R.B.reindex e h'.1),
        hp'.2.upper (by simpa only [Category.assoc] using S.B.reindex e h'.2)⟩
    simpa only [Category.assoc] using hy)

@[simp] theorem prodR_arrow : (R.prodR S).arrow = R.prodRows S := rfl

theorem mem_prodR (p x : Γ ⟶ (R.B.product S.B).carrier) :
    Ideal.Mem (R.B.product S.B) p (x ≫ (R.prodR S).arrow) ↔
      R.Approx (p ≫ fst R.B.carrier S.B.carrier) (x ≫ fst R.B.carrier S.B.carrier) ∧
        S.Approx (p ≫ snd R.B.carrier S.B.carrier) (x ≫ snd R.B.carrier S.B.carrier) :=
  R.mem_prodRows S p x

/-- Each row `r(b) × s(c)` lies below the principal ideal of `(b, c)`. -/
theorem prodR_le_yoneda : R.prodR S ≤ Ideal.yoneda (R.B.product S.B) := by
  intro T x
  apply (Ideal.relates_iff ..).mpr
  intro V e p hp
  rw [← Category.assoc, mem_prodR] at hp
  rw [← Category.assoc, Ideal.mem_yoneda, OmegaCat.product_relates]
  exact ⟨hp.1.le, hp.2.le⟩

/-- Interpolation for `ρ × σ`, by pairing the two intermediate witnesses. -/
theorem prodR_idempotent : R.prodR S ≫ Ideal.extend (R.prodR S) = R.prodR S := by
  apply OmegaFunctor.ext
  apply Ideal.ext
  intro T e p
  rw [OmegaFunctor.arrow_comp, ← Category.assoc, Ideal.mem_extend, mem_prodR]
  constructor
  · rintro ⟨V, d, hd, q, hq, hpq⟩
    rw [← Category.assoc, mem_prodR] at hq
    rw [mem_prodR] at hpq
    exact ⟨Approx.reflect d (by simpa only [Category.assoc] using hpq.1.trans hq.1),
      Approx.reflect d (by simpa only [Category.assoc] using hpq.2.trans hq.2)⟩
  · rintro ⟨h₁, h₂⟩
    refine h₁.interpolate.bind fun V d ⟨c₁, hpc, hce⟩ => ?_
    refine (h₂.reindex d).interpolate.map fun W d' ⟨c₂, hpc', hce'⟩ => ?_
    refine ⟨lift (d' ≫ c₁) c₂, ?_, ?_⟩
    · have h := (R.mem_prodR S (lift (d' ≫ c₁) c₂) ((d' ≫ d) ≫ e)).mpr
        ⟨by simpa only [lift_fst, Category.assoc] using hce.reindex d',
          by simpa only [lift_snd, Category.assoc] using hce'⟩
      simpa only [Category.assoc] using h
    · have h := (R.mem_prodR S ((d' ≫ d) ≫ p) (lift (d' ≫ c₁) c₂)).mpr
        ⟨by simpa only [lift_fst, Category.assoc] using hpc.reindex d',
          by simpa only [lift_snd, Category.assoc] using hpc'⟩
      exact h

/-- The product presentation `(B × C, ρ × σ)`. -/
abbrev prod : ApproximationPresentation ρ where
  B := R.B.product S.B
  r := R.prodR S
  le_yoneda := R.prodR_le_yoneda S
  idempotent := R.prodR_idempotent S

/-- `(ρ × σ)((b, c), (b', c')) = ρ(b, b') ∧ σ(c, c')`. -/
theorem prod_approx (p x : Γ ⟶ (R.prod S).B.carrier) :
    (R.prod S).Approx p x ↔
      R.Approx (p ≫ fst R.B.carrier S.B.carrier) (x ≫ fst R.B.carrier S.B.carrier) ∧
        S.Approx (p ≫ snd R.B.carrier S.B.carrier) (x ≫ snd R.B.carrier S.B.carrier) :=
  R.mem_prodR S p x

variable {R S}

/-- Appendix C.4: the product of searchable presentations is searchable. The carrier is
overt, and `ρ × σ` is a conjunction of two `Σ`-valued relations. -/
theorem IsSearchable.prod (hD : IsDominance ρ σ) (hR : R.IsSearchable σ)
    (hS : S.IsSearchable σ) : (R.prod S).IsSearchable σ where
  overt := hR.overt.product hS.overt
  classified := by
    have e : (R.prod S).relation =
        pull (lift (fst _ _ ≫ fst R.B.carrier S.B.carrier)
          (snd _ _ ≫ fst R.B.carrier S.B.carrier)) R.relation ⊓
        pull (lift (fst _ _ ≫ snd R.B.carrier S.B.carrier)
          (snd _ _ ≫ snd R.B.carrier S.B.carrier)) S.relation := by
      apply Matrix.eq_of_pairs
      intro T p x
      rw [relation_holds, prod_approx, holds_inf, holds_pull, holds_pull, comp_lift, comp_lift,
        lift_fst_assoc, lift_snd_assoc, lift_fst_assoc, lift_snd_assoc, relation_holds,
        relation_holds]
    rw [e]
    exact admissible_inf hD (admissible_pullback ρ σ _ hR.classified)
      (admissible_pullback ρ σ _ hS.classified)

end Presentation

/-! ## The two projections -/

section Projections

variable {R S : ApproximationPresentation ρ}

variable (R S) in
/-- The first projection matrix `(b, c) ↦ r(b)`. -/
def fstMatrix : (R.prod S).B ⟶ Ideal.obj R.B := R.B.first S.B ≫ R.r

variable (R S) in
/-- The second projection matrix `(b, c) ↦ s(c)`. -/
def sndMatrix : (R.prod S).B ⟶ Ideal.obj S.B := R.B.second S.B ≫ S.r

theorem mem_fstMatrix (a : Γ ⟶ R.B.carrier) (x : Γ ⟶ (R.prod S).B.carrier) :
    Ideal.Mem R.B a (x ≫ (R.fstMatrix S).arrow) ↔ R.Approx a (x ≫ fst R.B.carrier S.B.carrier) :=
  by rw [fstMatrix, OmegaFunctor.arrow_comp, ← Category.assoc]; rfl

theorem mem_sndMatrix (c : Γ ⟶ S.B.carrier) (x : Γ ⟶ (R.prod S).B.carrier) :
    Ideal.Mem S.B c (x ≫ (R.sndMatrix S).arrow) ↔ S.Approx c (x ≫ snd R.B.carrier S.B.carrier) :=
  by rw [sndMatrix, OmegaFunctor.arrow_comp, ← Category.assoc]; rfl

/-- `(b, c) ↦ r(b)` is rounded: `r ⋆ r = r`, and every row `s(c)` is inhabited. -/
theorem fstMatrix_isRoundedArrow : (R.prod S).IsRoundedArrow R (R.fstMatrix S) := by
  rw [isRoundedArrow_iff]
  constructor
  · rw [fstMatrix, Category.assoc, R.idempotent]
  · apply OmegaFunctor.ext
    apply Ideal.ext
    intro T e a
    rw [OmegaFunctor.arrow_comp, ← Category.assoc, Ideal.mem_extend, mem_fstMatrix]
    constructor
    · rintro ⟨V, d, hd, q, hq, haq⟩
      rw [← Category.assoc] at hq
      change (R.prod S).Approx q (d ≫ e) at hq
      rw [mem_fstMatrix] at haq
      exact Approx.reflect d (by
        simpa only [Category.assoc] using haq.trans ((R.prod_approx S q (d ≫ e)).mp hq).1)
    · intro ha
      refine ha.interpolate.bind fun V d ⟨c, hac, hce⟩ => ?_
      refine (S.row_inhabited (d ≫ e ≫ snd R.B.carrier S.B.carrier)).map
        fun W d' ⟨c₂, hc₂⟩ => ⟨lift (d' ≫ c) c₂, ?_, ?_⟩
      · have h := (R.prod_approx S (lift (d' ≫ c) c₂) ((d' ≫ d) ≫ e)).mpr
          ⟨by simpa only [lift_fst, Category.assoc] using hce.reindex d',
            by simpa only [lift_snd, Category.assoc] using hc₂⟩
        simpa only [Approx, Category.assoc] using h
      · rw [mem_fstMatrix, lift_fst]
        simpa only [Category.assoc] using hac.reindex d'

/-- `(b, c) ↦ s(c)` is rounded. -/
theorem sndMatrix_isRoundedArrow : (R.prod S).IsRoundedArrow S (R.sndMatrix S) := by
  rw [isRoundedArrow_iff]
  constructor
  · rw [sndMatrix, Category.assoc, S.idempotent]
  · apply OmegaFunctor.ext
    apply Ideal.ext
    intro T e c
    rw [OmegaFunctor.arrow_comp, ← Category.assoc, Ideal.mem_extend, mem_sndMatrix]
    constructor
    · rintro ⟨V, d, hd, q, hq, hcq⟩
      rw [← Category.assoc] at hq
      change (R.prod S).Approx q (d ≫ e) at hq
      rw [mem_sndMatrix] at hcq
      exact Approx.reflect d (by
        simpa only [Category.assoc] using hcq.trans ((R.prod_approx S q (d ≫ e)).mp hq).2)
    · intro hc
      refine hc.interpolate.bind fun V d ⟨b, hcb, hbe⟩ => ?_
      refine (R.row_inhabited (d ≫ e ≫ fst R.B.carrier S.B.carrier)).map
        fun W d' ⟨a, ha⟩ => ⟨lift a (d' ≫ b), ?_, ?_⟩
      · have h := (R.prod_approx S (lift a (d' ≫ b)) ((d' ≫ d) ≫ e)).mpr
          ⟨by simpa only [lift_fst, Category.assoc] using ha,
            by simpa only [lift_snd, Category.assoc] using hbe.reindex d'⟩
        simpa only [Approx, Category.assoc] using h
      · rw [mem_sndMatrix, lift_snd]
        simpa only [Category.assoc] using hcb.reindex d'

theorem fstMatrix_admissible (hR : R.IsSearchable σ) :
    Admissible ρ σ (Ideal.kleisliMatrix (R.fstMatrix S)).relation := by
  have e : (Ideal.kleisliMatrix (R.fstMatrix S)).relation =
      pull (lift (fst _ _) (snd _ _ ≫ fst R.B.carrier S.B.carrier)) R.relation := by
    apply Matrix.eq_of_pairs
    intro T a x
    refine (Ideal.kleisliMatrix_holds _ a x).trans ?_
    rw [mem_fstMatrix, holds_pull, comp_lift, lift_fst, lift_snd_assoc, relation_holds]
  rw [e]
  exact admissible_pullback ρ σ _ hR.classified

theorem sndMatrix_admissible (hS : S.IsSearchable σ) :
    Admissible ρ σ (Ideal.kleisliMatrix (R.sndMatrix S)).relation := by
  have e : (Ideal.kleisliMatrix (R.sndMatrix S)).relation =
      pull (lift (fst _ _) (snd _ _ ≫ snd R.B.carrier S.B.carrier)) S.relation := by
    apply Matrix.eq_of_pairs
    intro T c x
    refine (Ideal.kleisliMatrix_holds _ c x).trans ?_
    rw [mem_sndMatrix, holds_pull, comp_lift, lift_fst, lift_snd_assoc, relation_holds]
  rw [e]
  exact admissible_pullback ρ σ _ hS.classified

variable (hD : IsDominance ρ σ)

/-- The first projection `D_{r×s} → D_r`, the effective map of `(b, c) ↦ r(b)`
(Theorem 4.46). -/
def fstHom (hR : R.IsSearchable σ) : (R.prod S).observed hD ⟶ R.observed hD :=
  ⟨(R.prod S).mapOf R (R.fstMatrix S),
    isEffectiveMap_mapOf hD hR fstMatrix_isRoundedArrow (fstMatrix_admissible hR)⟩

/-- The second projection `D_{r×s} → D_s`, the effective map of `(b, c) ↦ s(c)`. -/
def sndHom (hS : S.IsSearchable σ) : (R.prod S).observed hD ⟶ S.observed hD :=
  ⟨(R.prod S).mapOf S (R.sndMatrix S),
    isEffectiveMap_mapOf hD hS sndMatrix_isRoundedArrow (sndMatrix_admissible hS)⟩

/-- The underlying arrow of the first projection. -/
def fstArrow (hR : R.IsSearchable σ) : (R.prod S).rounded.carrier ⟶ R.rounded.carrier :=
  (fstHom hD hR).map.f.arrow

/-- The underlying arrow of the second projection. -/
def sndArrow (hS : S.IsSearchable σ) : (R.prod S).rounded.carrier ⟶ S.rounded.carrier :=
  (sndHom hD hS).map.f.arrow

/-- The first projection is the lower projection: `π₁(K)(b) ⇔ ∃c K(b, c)`. -/
theorem mem_fstHom (hR : R.IsSearchable σ) (K : Γ ⟶ (R.prod S).rounded.carrier)
    (a : Γ ⟶ R.B.carrier) :
    R.Mem a (K ≫ fstArrow hD hR) ↔ Locally Γ (fun _ e =>
      ∃ c : _ ⟶ S.B.carrier, (R.prod S).Mem (lift (e ≫ a) c) (e ≫ K)) := by
  have h := congrArg OmegaFunctor.arrow (mapOf_incl (fstMatrix_isRoundedArrow (R := R) (S := S)))
  simp only [OmegaFunctor.arrow_comp, incl_arrow] at h
  change Ideal.Mem R.B a ((K ≫ ((R.prod S).mapOf R (R.fstMatrix S)).f.arrow) ≫
    R.locus.arrow) ↔ _
  rw [Category.assoc, h, ← Category.assoc, Ideal.mem_extend]
  constructor
  · refine fun h' => h'.map fun _ e ⟨q, hq, haq⟩ => ⟨q ≫ snd R.B.carrier S.B.carrier, ?_⟩
    rw [mem_fstMatrix] at haq
    refine Ideal.lower _ ((OmegaCat.product_relates ..).mpr ⟨?_, ?_⟩) (by
      simpa only [Category.assoc] using hq)
    · simpa only [lift_fst] using haq.le
    · simpa only [lift_snd] using S.B.refl (q ≫ snd R.B.carrier S.B.carrier)
  · refine fun h' => h'.bind fun _ e ⟨c, hc⟩ => ?_
    refine ((R.prod S).mem_iff_rounded _ _).mp hc |>.map fun _ d ⟨q, hq, hpq⟩ => ⟨q, ?_, ?_⟩
    · simpa only [Mem, Category.assoc] using hq
    · rw [mem_fstMatrix]
      have := ((R.prod_approx S _ q).mp hpq).1
      simpa only [comp_lift_assoc, lift_fst, Category.assoc] using this

/-- The second projection is the lower projection: `π₂(K)(c) ⇔ ∃b K(b, c)`. -/
theorem mem_sndHom (hS : S.IsSearchable σ) (K : Γ ⟶ (R.prod S).rounded.carrier)
    (c : Γ ⟶ S.B.carrier) :
    S.Mem c (K ≫ sndArrow hD hS) ↔ Locally Γ (fun _ e =>
      ∃ b : _ ⟶ R.B.carrier, (R.prod S).Mem (lift b (e ≫ c)) (e ≫ K)) := by
  have h := congrArg OmegaFunctor.arrow (mapOf_incl (sndMatrix_isRoundedArrow (R := R) (S := S)))
  simp only [OmegaFunctor.arrow_comp, incl_arrow] at h
  change Ideal.Mem S.B c ((K ≫ ((R.prod S).mapOf S (R.sndMatrix S)).f.arrow) ≫
    S.locus.arrow) ↔ _
  rw [Category.assoc, h, ← Category.assoc, Ideal.mem_extend]
  constructor
  · refine fun h' => h'.map fun _ e ⟨q, hq, hcq⟩ => ⟨q ≫ fst R.B.carrier S.B.carrier, ?_⟩
    rw [mem_sndMatrix] at hcq
    refine Ideal.lower _ ((OmegaCat.product_relates ..).mpr ⟨?_, ?_⟩) (by
      simpa only [Category.assoc] using hq)
    · simpa only [lift_fst] using R.B.refl (q ≫ fst R.B.carrier S.B.carrier)
    · simpa only [lift_snd] using hcq.le
  · refine fun h' => h'.bind fun _ e ⟨b, hb⟩ => ?_
    refine ((R.prod S).mem_iff_rounded _ _).mp hb |>.map fun _ d ⟨q, hq, hpq⟩ => ⟨q, ?_, ?_⟩
    · simpa only [Mem, Category.assoc] using hq
    · rw [mem_sndMatrix]
      have := ((R.prod_approx S _ q).mp hpq).2
      simpa only [comp_lift_assoc, lift_snd, Category.assoc] using this

end Projections

/-! ## Proposition C.4.1 -/

section Product

variable {R S : ApproximationPresentation ρ}

omit [Regular C] [MonoidalClosed C] in
theorem lift_comp_fst_snd {X Y : C} (x : Γ ⟶ X ⊗ Y) : lift (x ≫ fst X Y) (x ≫ snd X Y) = x :=
  CartesianMonoidalCategory.hom_ext _ _ (by rw [lift_fst]) (by rw [lift_snd])

theorem Mem.of_locally {b : Γ ⟶ R.B.carrier} {I : Γ ⟶ R.rounded.carrier}
    (h : Locally Γ (fun _ d => R.Mem (d ≫ b) (d ≫ I))) : R.Mem b I := by
  obtain ⟨_, d, hd, h⟩ := h
  exact Mem.reflect d h

variable (R S) in
/-- The product `I × J` of two rounded ideals, as an ideal of `B × C`. -/
def pairIdeal : R.rounded.carrier ⊗ S.rounded.carrier ⟶ (Ideal.obj (R.B.product S.B)).carrier :=
  lift (fst _ _ ≫ R.locus.arrow) (snd _ _ ≫ S.locus.arrow) ≫ Ideal.productIdeal R.B S.B

theorem mem_pairIdeal (x : Γ ⟶ (R.B.product S.B).carrier)
    (p : Γ ⟶ R.rounded.carrier ⊗ S.rounded.carrier) :
    Ideal.Mem (R.B.product S.B) x (p ≫ R.pairIdeal S) ↔
      R.Mem (x ≫ fst R.B.carrier S.B.carrier) (p ≫ fst _ _) ∧
        S.Mem (x ≫ snd R.B.carrier S.B.carrier) (p ≫ snd _ _) := by
  rw [pairIdeal, ← Category.assoc, comp_lift, Ideal.mem_productIdeal]
  simp only [Mem, Category.assoc]

/-- The product of rounded ideals is rounded for `ρ × σ`. -/
theorem pairIdeal_rounded : (R.prod S).locus.Factors (R.pairIdeal S) := by
  rw [factors_locus_iff_rounded]
  intro T e x hx
  rw [mem_pairIdeal] at hx
  refine ((R.mem_iff_rounded _ _).mp hx.1).bind fun V d ⟨a, ha, hxa⟩ => ?_
  refine ((S.mem_iff_rounded _ _).mp (hx.2.reindex d)).map fun W d' ⟨b, hb, hxb⟩ =>
    ⟨lift (d' ≫ a) b, ?_, ?_⟩
  · have h := (mem_pairIdeal (R := R) (S := S) (lift (d' ≫ a) b) ((d' ≫ d) ≫ e)).mpr
      ⟨by simpa only [lift_fst, Category.assoc] using ha.reindex d',
        by simpa only [lift_snd, Category.assoc] using hb⟩
    simpa only [Category.assoc] using h
  · refine (R.prod_approx S _ _).mpr ⟨?_, ?_⟩
    · simpa only [lift_fst, Category.assoc] using hxa.reindex d'
    · simpa only [lift_snd, Category.assoc] using hxb

variable (R S) in
/-- `(I, J) ↦ I × J : D_r × D_s → D_{r×s}`. -/
def pairArrow : R.rounded.carrier ⊗ S.rounded.carrier ⟶ (R.prod S).rounded.carrier :=
  (R.prod S).locus.factorThru (R.pairIdeal S) pairIdeal_rounded

theorem mem_pairArrow (x : Γ ⟶ (R.prod S).B.carrier)
    (p : Γ ⟶ R.rounded.carrier ⊗ S.rounded.carrier) :
    (R.prod S).Mem x (p ≫ R.pairArrow S) ↔
      R.Mem (x ≫ fst R.B.carrier S.B.carrier) (p ≫ fst _ _) ∧
        S.Mem (x ≫ snd R.B.carrier S.B.carrier) (p ≫ snd _ _) := by
  change Ideal.Mem _ x ((p ≫ R.pairArrow S) ≫ (R.prod S).locus.arrow) ↔ _
  rw [Category.assoc, pairArrow, Subobject.factorThru_arrow, mem_pairIdeal]

variable (R S) in
/-- `(I, J) ↦ I × J` is monotone. -/
def pairMap : R.rounded.product S.rounded ⟶ (R.prod S).rounded :=
  OmegaFunctor.ofArrow (R.pairArrow S) (by
    intro T p p' h
    have h' := (OmegaCat.product_relates ..).mp h
    apply ((R.prod S).rounded_relates _ _).mpr
    intro V e x hx
    rw [← Category.assoc, mem_pairArrow] at hx ⊢
    have k₁ := (R.rounded_relates _ _).mp h'.1 e (x ≫ fst R.B.carrier S.B.carrier)
      (by simpa only [Category.assoc] using hx.1)
    have k₂ := (S.rounded_relates _ _).mp h'.2 e (x ≫ snd R.B.carrier S.B.carrier)
      (by simpa only [Category.assoc] using hx.2)
    exact ⟨by simpa only [Category.assoc] using k₁, by simpa only [Category.assoc] using k₂⟩)

@[simp] theorem pairMap_arrow : (R.pairMap S).arrow = R.pairArrow S := rfl

variable (hD : IsDominance ρ σ) (hR : R.IsSearchable σ) (hS : S.IsSearchable σ)

/-- `K ↦ (π₁ K, π₂ K)`, the pairing of the two projections. -/
abbrev projPair : (R.prod S).observed hD ⟶ ObservedDcpo.prod (R.observed hD) (S.observed hD) :=
  ObservedDcpo.prodLift (fstHom hD hR) (sndHom hD hS)

theorem projPair_arrow : (projPair hD hR hS).map.f.arrow =
    lift (fstArrow hD hR) (sndArrow hD hS) := rfl

/-- An ideal of `B × C` is the product of its two lower projections: witnesses for `b` and
`c` lie in two pairs of `K`, directedness gives a pair above both, and lower closure gives
`(b, c) ∈ K`. -/
theorem projPair_pairArrow :
    lift (fstArrow hD hR) (sndArrow hD hS) ≫ R.pairArrow S = 𝟙 _ := by
  apply (R.prod S).rounded_ext
  intro T e x
  rw [Category.comp_id, ← Category.assoc, mem_pairArrow]
  simp only [Category.assoc, lift_fst, lift_snd]
  constructor
  · rintro ⟨hA, hB⟩
    apply Mem.of_locally
    refine ((mem_fstHom hD hR _ _).mp hA).bind fun V d ⟨c, hc⟩ => ?_
    have hB' := (mem_sndHom hD hS (d ≫ e) (d ≫ x ≫ snd R.B.carrier S.B.carrier)).mp
      (by simpa only [Category.assoc] using hB.reindex d)
    refine hB'.bind fun W d' ⟨b, hb⟩ => ?_
    refine (rounded_directed (hc.reindex d') hb).map fun U d'' ⟨z, hz, h₁, h₂⟩ => ?_
    have k₁ := ((OmegaCat.product_relates ..).mp h₁).1
    have k₂ := ((OmegaCat.product_relates ..).mp h₂).2
    have hx' : (R.prod S).Mem (d'' ≫ d' ≫ d ≫ x) (d'' ≫ d' ≫ d ≫ e) :=
      Ideal.lower _ ((OmegaCat.product_relates ..).mpr
        ⟨by simpa only [Category.assoc, lift_fst] using k₁,
          by simpa only [Category.assoc, lift_snd] using k₂⟩) hz
    simpa only [Category.assoc] using hx'
  · intro hx
    refine ⟨(mem_fstHom hD hR _ _).mpr (Locally.here ⟨x ≫ snd R.B.carrier S.B.carrier, ?_⟩),
      (mem_sndHom hD hS _ _).mpr (Locally.here ⟨x ≫ fst R.B.carrier S.B.carrier, ?_⟩)⟩
    · simpa only [Category.id_comp, lift_comp_fst_snd] using hx
    · simpa only [Category.id_comp, lift_comp_fst_snd] using hx

/-- Inhabitedness of `J` makes the first projection of `I × J` recover `I`. -/
theorem pairArrow_fst :
    R.pairArrow S ≫ fstArrow hD hR = fst R.rounded.carrier S.rounded.carrier := by
  apply R.rounded_ext
  intro T e a
  rw [← Category.assoc, mem_fstHom]
  constructor
  · rintro ⟨V, d, hd, c, hc⟩
    rw [← Category.assoc, mem_pairArrow, lift_fst] at hc
    exact Mem.reflect d (by simpa only [Category.assoc] using hc.1)
  · intro ha
    refine (rounded_inhabited (e ≫ snd R.rounded.carrier S.rounded.carrier)).map
      fun V d ⟨c, hc⟩ => ⟨c, ?_⟩
    rw [← Category.assoc, mem_pairArrow, lift_fst, lift_snd]
    exact ⟨by simpa only [Category.assoc] using ha.reindex d,
      by simpa only [Category.assoc] using hc⟩

/-- Inhabitedness of `I` makes the second projection of `I × J` recover `J`. -/
theorem pairArrow_snd :
    R.pairArrow S ≫ sndArrow hD hS = snd R.rounded.carrier S.rounded.carrier := by
  apply S.rounded_ext
  intro T e c
  rw [← Category.assoc, mem_sndHom]
  constructor
  · rintro ⟨V, d, hd, b, hb⟩
    rw [← Category.assoc, mem_pairArrow, lift_snd] at hb
    exact Mem.reflect d (by simpa only [Category.assoc] using hb.2)
  · intro hc
    refine (rounded_inhabited (e ≫ fst R.rounded.carrier S.rounded.carrier)).map
      fun V d ⟨b, hb⟩ => ⟨b, ?_⟩
    rw [← Category.assoc, mem_pairArrow, lift_fst, lift_snd]
    exact ⟨by simpa only [Category.assoc] using hb,
      by simpa only [Category.assoc] using hc.reindex d⟩

theorem pairArrow_projPair :
    R.pairArrow S ≫ lift (fstArrow hD hR) (sndArrow hD hS) = 𝟙 _ := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, lift_fst, pairArrow_fst, Category.id_comp]
  · rw [Category.assoc, lift_snd, pairArrow_snd, Category.id_comp]

/-- `D_{r×s} ≅ D_r × D_s` as Ω-categories: `K ↦ (π₁ K, π₂ K)` and `(I, J) ↦ I × J`. -/
def roundedProdIso : (R.prod S).rounded ≅ R.rounded.product S.rounded where
  hom := (projPair hD hR hS).map.f
  inv := R.pairMap S
  hom_inv_id := OmegaFunctor.ext (projPair_pairArrow hD hR hS)
  inv_hom_id := OmegaFunctor.ext (pairArrow_projPair hD hR hS)

/-- Proposition C.4.1: `D_{r×s} ≅ D_r × D_s` as internal dcpos, with coordinatewise directed
suprema. -/
def completionProdIso : (R.prod S).completion ≅ Ideal.productDcpo R.completion S.completion :=
  Monad.Algebra.isoMk (roundedProdIso hD hR hS) (projPair hD hR hS).map.h

/-! ### Observations -/

variable (R S) in
/-- `(b, c) ↦ π₁*↑b ∧ π₂*↑c`, the rectangle of two coordinate observations. -/
def rectMap : R.B.carrier ⊗ S.B.carrier ⟶ (Upper.obj (R.rounded.product S.rounded)).carrier :=
  lift (fst _ _ ≫ R.coordinate ≫ Upper.comap (R.rounded.first S.rounded))
    (snd _ _ ≫ S.coordinate ≫ Upper.comap (R.rounded.second S.rounded)) ≫
      Upper.meet (R.rounded.product S.rounded)

theorem mem_rectMap (x : Γ ⟶ R.B.carrier ⊗ S.B.carrier)
    (p : Γ ⟶ R.rounded.carrier ⊗ S.rounded.carrier) :
    Upper.Mem (R.rounded.product S.rounded) p (x ≫ R.rectMap S) ↔
      R.Mem (x ≫ fst _ _) (p ≫ fst _ _) ∧ S.Mem (x ≫ snd _ _) (p ≫ snd _ _) := by
  rw [rectMap, ← Category.assoc, comp_lift, Upper.mem_meet]
  simp only [← Category.assoc, Upper.mem_comap, mem_coordinate]
  exact Iff.rfl

/-- A coordinate observation of `r × s` is the conjunction of a coordinate observation of
each factor: `↑(b, c) = π₁*↑b ∧ π₂*↑c` under `(I, J) ↦ I × J`. -/
theorem coordinate_comap_pair :
    (R.prod S).coordinate ≫ Upper.comap (R.pairMap S) = R.rectMap S := by
  apply Upper.ext (R.rounded.product S.rounded)
  intro T e p
  rw [← Category.assoc, Upper.mem_comap, mem_coordinate, pairMap_arrow, mem_pairArrow,
    mem_rectMap]

include hR hS in
/-- The rectangles of coordinate observations are among the generators of the product
observation structure of Proposition 4.19. -/
theorem rectMap_mem (x : Γ ⟶ R.B.carrier ⊗ S.B.carrier) :
    (ObservedDcpo.prod (R.observed hD) (S.observed hD)).obs.Factors (x ≫ R.rectMap S) := by
  have e : x ≫ R.rectMap S = (x ≫ lift (fst _ _ ≫
      (R.observed hD).obs.factorThru R.coordinate (R.coordinate_mem_obs hR))
      (snd _ _ ≫ (S.observed hD).obs.factorThru S.coordinate (S.coordinate_mem_obs hS))) ≫
        ObservedDcpo.rectangle (R.observed hD) (S.observed hD) := by
    simp only [rectMap, ObservedDcpo.rectangle, comp_lift_assoc, lift_fst_assoc, lift_snd_assoc,
      Category.assoc, Subobject.factorThru_arrow_assoc]
    rfl
  rw [e]
  apply ObservedDcpo.generator_mem
  exact (holds_exists ..).mpr (Locally.here ⟨_, by rw [Category.id_comp], holds_top _⟩)

/-- The open of a `Σ`-valued rounded trace `S : B × C → Σ`, read on `D_r × D_s`, is
`(I, J) ↦ ∃(b, c) [I(b) ∧ J(c) ∧ S(b, c)]`: the union of the rectangles `↑b × ↑c` over the
subfamily `{(b, c) | S(b, c)}`. -/
theorem comap_pair_extension {T : C} (t : T ⟶ (Upper.obj (R.prod S).B).carrier) :
    (t ≫ (R.prod S).extensionMap.arrow) ≫ Upper.comap (R.pairMap S) =
      Upper.union (R.rounded.product S.rounded)
        (Family.image (R.rectMap S) ((R.prod S).familyOf t)) := by
  apply Upper.ext (R.rounded.product S.rounded)
  intro T' e p
  rw [Upper.mem_union_image, ← Category.assoc, Upper.mem_comap, ← Category.assoc,
    mem_extensionMap]
  simp only [familyOf, Family.holds_changeParam, pairMap_arrow]
  constructor
  · refine fun h => h.map fun _ d ⟨b, hb, hbt⟩ => ⟨b, ?_, ?_⟩
    · simpa only [Category.assoc] using hbt
    · rw [mem_rectMap]
      rw [← Category.assoc, mem_pairArrow] at hb
      exact hb
  · refine fun h => h.map fun _ d ⟨b, hbt, hb⟩ => ⟨b, ?_, ?_⟩
    · rw [← Category.assoc, mem_pairArrow]
      rwa [mem_rectMap] at hb
    · simpa only [Category.assoc] using hbt

/-- The open of a `Σ`-valued rounded trace, pointwise:
`(I × J) ∈ ⟨S⟩ ⇔ ∃(b, c) [I(b) ∧ J(c) ∧ S(b, c)]`. -/
theorem mem_extension_pair {T : C} (t : T ⟶ (Upper.obj (R.prod S).B).carrier)
    (p : T ⟶ R.rounded.carrier ⊗ S.rounded.carrier) :
    Upper.Mem (R.prod S).rounded (p ≫ R.pairArrow S) (t ≫ (R.prod S).extensionMap.arrow) ↔
      Locally T (fun _ d => ∃ x : _ ⟶ R.B.carrier ⊗ S.B.carrier,
        R.Mem (x ≫ fst _ _) (d ≫ p ≫ fst _ _) ∧ S.Mem (x ≫ snd _ _) (d ≫ p ≫ snd _ _) ∧
          Upper.Mem (R.prod S).B x (d ≫ t)) := by
  rw [mem_extensionMap]
  constructor
  · refine fun h => h.map fun _ d ⟨x, hx, hxt⟩ => ⟨x, ?_⟩
    rw [← Category.assoc, mem_pairArrow] at hx
    exact ⟨by simpa only [Category.assoc] using hx.1, by simpa only [Category.assoc] using hx.2,
      hxt⟩
  · refine fun h => h.map fun _ d ⟨x, hx₁, hx₂, hxt⟩ => ⟨x, ?_, hxt⟩
    rw [← Category.assoc, mem_pairArrow]
    exact ⟨by simpa only [Category.assoc] using hx₁, by simpa only [Category.assoc] using hx₂⟩

include hR hS in
/-- Every observation of `r × s` pulls back along `(I, J) ↦ I × J` to an observation of the
product of Proposition 4.19. Its trace `S` is `Σ`-valued, so `{(b, c) | S(b, c)}` is an overt
subfamily of the overt basis. The pulled-back open is the union of rectangles over it. -/
theorem pairMap_preserves {T : C} (V : T ⟶ (Upper.obj (R.prod S).rounded).carrier)
    (hV : ((R.prod S).obs σ).Factors V) :
    (ObservedDcpo.prod (R.observed hD) (S.observed hD)).obs.Factors
      (V ≫ Upper.comap (R.pairMap S)) := by
  obtain ⟨hVs, hVt⟩ := ((R.prod S).factors_obs_iff V).mp hV
  have hVe : (V ≫ (R.prod S).traceMap.arrow) ≫ (R.prod S).extensionMap.arrow = V := by
    simpa only [Category.assoc] using
      (R.prod S).traceMap_extensionMap ((Upper.factors_scottLocus _).mpr hVs)
  have hF : Admissible ρ σ ((R.prod S).familyOf (V ≫ (R.prod S).traceMap.arrow)) :=
    (Positive.admissible_changeParam_iff _).mpr hVt
  have hFo := OvertFamily.of_admissible hD (IsSearchable.prod hD hR hS).overt hF
  have e : V ≫ Upper.comap (R.pairMap S) = Upper.union (R.rounded.product S.rounded)
      (Family.image (R.rectMap S) ((R.prod S).familyOf (V ≫ (R.prod S).traceMap.arrow))) := by
    conv_lhs => rw [← hVe]
    exact comap_pair_extension _
  have hg : (ObservedDcpo.prod (R.observed hD) (S.observed hD)).obs.Factors (R.rectMap S) := by
    simpa only [Category.id_comp] using rectMap_mem hD hR hS (𝟙 _)
  have hu := ObservationAlgebra.union_arrow
    (ObservedDcpo.prod (R.observed hD) (S.observed hD)).isObservation
    (Family.image (Subobject.factorThru _ _ hg)
      ((R.prod S).familyOf (V ≫ (R.prod S).traceMap.arrow))) (hFo.image _)
  rw [← Family.image_comp, Subobject.factorThru_arrow] at hu
  have h := Subobject.factors_comp_arrow
    (P := (ObservedDcpo.prod (R.observed hD) (S.observed hD)).obs)
    (ObservationAlgebra.union (ObservedDcpo.prod (R.observed hD) (S.observed hD)).isObservation
      (Family.image (Subobject.factorThru _ _ hg)
        ((R.prod S).familyOf (V ≫ (R.prod S).traceMap.arrow))) (hFo.image _))
  rw [hu] at h
  rw [e]
  exact h

include hR hS in
/-- Proposition C.4.1: the observation structure of `r × s` is exactly the one of
Proposition 4.19, read through `(I, J) ↦ I × J`. -/
theorem obs_iff {T : C} (V : T ⟶ (Upper.obj (R.prod S).rounded).carrier) :
    ((R.prod S).obs σ).Factors V ↔
      (ObservedDcpo.prod (R.observed hD) (S.observed hD)).obs.Factors
        (V ≫ Upper.comap (R.pairMap S)) := by
  refine ⟨pairMap_preserves hD hR hS V, fun h => ?_⟩
  have h' := (projPair hD hR hS).preserves _ h
  have e : (V ≫ Upper.comap (R.pairMap S)) ≫ Upper.comap (projPair hD hR hS).map.f = V := by
    rw [Category.assoc, ← Upper.comap_comp,
      show (projPair hD hR hS).map.f ≫ R.pairMap S = 𝟙 (R.prod S).rounded from
        (roundedProdIso hD hR hS).hom_inv_id, Upper.comap_id, Category.comp_id]
  rw [e] at h'
  exact h'

/-! ### The product -/

include hR hS in
/-- **Proposition C.4.1.** The effective dcpo of `r × s` is canonically the product of
`(D_r, O_r)` and `(D_s, O_s)` (Proposition 4.19). The isomorphism is `K ↦ (π₁ K, π₂ K)`,
with inverse `(I, J) ↦ I × J`. -/
def prodIso : (R.prod S).observed hD ≅ ObservedDcpo.prod (R.observed hD) (S.observed hD) where
  hom := projPair hD hR hS
  inv := ⟨(completionProdIso hD hR hS).inv, fun _ V hV => pairMap_preserves hD hR hS V hV⟩
  hom_inv_id := ObservedDcpo.Hom.ext (completionProdIso hD hR hS).hom_inv_id
  inv_hom_id := ObservedDcpo.Hom.ext (completionProdIso hD hR hS).inv_hom_id

@[reassoc (attr := simp)] theorem prodIso_hom_fst :
    (prodIso hD hR hS).hom ≫ ObservedDcpo.prodFst _ _ = fstHom hD hR :=
  ObservedDcpo.Hom.ext (Ideal.productLift_first _ _)

@[reassoc (attr := simp)] theorem prodIso_hom_snd :
    (prodIso hD hR hS).hom ≫ ObservedDcpo.prodSnd _ _ = sndHom hD hS :=
  ObservedDcpo.Hom.ext (Ideal.productLift_second _ _)

/-- **Proposition C.4.1.** `D_{r×s}` with its two projections is a product of `D_r` and `D_s`
in effective dcpos with specified observations. -/
def prodIsLimit : IsLimit (BinaryFan.mk (fstHom hD hR) (sndHom hD hS)) :=
  (ObservedDcpo.prodIsLimit (R.observed hD) (S.observed hD)).ofIsoLimit
    (BinaryFan.ext (prodIso hD hR hS).symm
      (by rw [BinaryFan.mk_fst, BinaryFan.mk_fst, Iso.symm_hom, ← prodIso_hom_fst hD hR hS,
        Iso.inv_hom_id_assoc])
      (by rw [BinaryFan.mk_snd, BinaryFan.mk_snd, Iso.symm_hom, ← prodIso_hom_snd hD hR hS,
        Iso.inv_hom_id_assoc]))

/-- **Proposition C.4.1**, for effective dcpos (Theorem 4.14): `D_{r×s}` with its two
projections is a product of `D_r` and `D_s`. -/
def effectiveProdIsLimit :
    IsLimit (BinaryFan.mk (EffectiveDcpo.ofObservedDcpo.map (fstHom hD hR))
      (EffectiveDcpo.ofObservedDcpo.map (sndHom hD hS))) :=
  haveI : (EffectiveDcpo.ofObservedDcpo (ρ := ρ) (σ := σ)).IsEquivalence :=
    EffectiveDcpo.equivObservedDcpo.isEquivalence_inverse
  mapIsLimitOfPreservesOfIsLimit _ _ _ (prodIsLimit hD hR hS)

end Product

end ApproximationPresentation

end EffectiveDomainTheory
