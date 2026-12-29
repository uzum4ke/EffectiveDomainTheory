import EffectiveDomainTheory.DomainTheory.DirectedCovers
import EffectiveDomainTheory.DomainTheory.EffectiveDcpos

/-!
# The universal property of the directed-cover completion (Lemma 16.2, (16.2))

For a dcpo `D`, `Γ_D` is the object of Scott-closed lower subsets: lower subsets closed under
directed suprema. A cover-respecting monotone `f : P → D` pulls Scott-closed subsets back to
cover-closed ones. Hence `ĝ(K) = ⋂{F ∈ Γ_D | f[K] ⊆ F}`, the join-preserving extension of
`j f`, satisfies `ĝ(η_C p) = ↓f(p)`. The inverse image of the principal subsets `j D` under
`ĝ` contains the generators and is closed under directed joins, so it contains `D_C(P)`.
Restriction of `ĝ` therefore factors through `j` as a Scott map `f̄` with `f̄ η_C = f`. Order
loci of Scott maps are closed under directed suprema, which gives order reflection and
uniqueness.
-/

noncomputable section

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open IndexedLogic InternalLogic

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω Γ Δ : C} {ρ : SubobjectRepresentableBy Ω}

omit [MonoidalClosed C] in
theorem OmegaCat.relates_of_locally (P : OmegaCat ρ) {x y : Γ ⟶ P.carrier}
    (h : Locally Γ (fun _ e => P.relates (e ≫ x) (e ≫ y))) : P.relates x y := by
  obtain ⟨_, e, he, h⟩ := h
  have := he
  exact P.reflect e h

namespace Lower

variable {P Q : OmegaCat ρ}

/-- Inverse image of lower subsets along a monotone map. -/
def comap (f : P ⟶ Q) : (obj Q).carrier ⟶ (obj P).carrier :=
  encode P (pull (lift (fst _ _ ≫ f.arrow) (snd _ _)) (Presheaf.lowerFamily Q)) (by
    intro T j a b hab hb
    change (pull _ _).Factors (lift a j)
    change (pull _ _).Factors (lift b j) at hb
    simp only [holds_pull, comp_lift, lift_fst_assoc, lift_snd] at hb ⊢
    exact lower (f.map_rel hab) hb)

@[simp] theorem mem_comap (f : P ⟶ Q) (F : Γ ⟶ (obj Q).carrier) (p : Γ ⟶ P.carrier) :
    Mem P p (F ≫ comap f) ↔ Mem Q (p ≫ f.arrow) F := by
  rw [comap, mem_encode]
  change (pull _ _).Factors (lift p F) ↔ _
  simp only [holds_pull, comp_lift, lift_fst_assoc, lift_snd]

theorem comap_mono (f : P ⟶ Q) {F F' : Γ ⟶ (obj Q).carrier} (h : (obj Q).relates F F') :
    (obj P).relates (F ≫ comap f) (F' ≫ comap f) := by
  apply (relates_iff ..).mpr
  intro T e p hp
  rw [← Category.assoc, mem_comap] at hp ⊢
  exact mem_of_relates ((obj Q).reindex e h) hp

end Lower

/-! ## Scott-closed lower subsets -/

namespace ScottClosed

variable (D : Ideal.Algebra ρ)

/-- `Γ_D`: the lower subsets of `D` closed under directed suprema. -/
def locus : Subobject (Lower.obj D.A).carrier :=
  includesOn ρ (Ideal.obj D.A).carrier
    (includesOn ρ D.A.carrier
      (pull (lift (fst _ _) (snd _ _ ≫ fst _ _)) (Ideal.family D.A))
      (pull (lift (fst _ _) (snd _ _ ≫ snd _ _)) (Presheaf.lowerFamily D.A)))
    (pull (lift (fst _ _ ≫ D.a.arrow) (snd _ _)) (Presheaf.lowerFamily D.A))

theorem factors_locus (F : Γ ⟶ (Lower.obj D.A).carrier) :
    (locus D).Factors F ↔ ∀ ⦃T : C⦄ (e : T ⟶ Γ) (𝔛 : T ⟶ (Ideal.obj D.A).carrier),
      (∀ ⦃S : C⦄ (d : S ⟶ T) (y : S ⟶ D.A.carrier), Ideal.Mem D.A y (d ≫ 𝔛) →
        Lower.Mem D.A y (d ≫ e ≫ F)) → Lower.Mem D.A (𝔛 ≫ D.a.arrow) (e ≫ F) := by
  rw [locus, holds_includesOn]
  simp only [holds_includesOn, holds_pull, comp_lift, lift_fst, lift_snd, lift_fst_assoc,
    lift_snd_assoc]

/-- Principal lower subsets are Scott closed: `j : D → Γ_D`. -/
theorem principal_mem (z : Γ ⟶ D.A.carrier) :
    (locus D).Factors (z ≫ Lower.principal D.A) := by
  apply (factors_locus D _).mpr
  intro T e 𝔛 h
  rw [← Category.assoc, Lower.mem_principal]
  apply (Ideal.algebra_sup_le D 𝔛 (e ≫ z)).mpr
  intro S d y hy
  have hy' := h d y hy
  rw [← Category.assoc, ← Category.assoc, Lower.mem_principal] at hy'
  simpa only [Category.assoc] using hy'

/-- The principal lower subsets `j D ⊆ Γ_D`. -/
def principalImage : Subobject (Lower.obj D.A).carrier :=
  @Subobject.mk _ _ _ _ (Lower.principal D.A)
    (Lower.principal_mono D.A (Ideal.algebra_separated D))

theorem factors_principalImage (M : Γ ⟶ (Lower.obj D.A).carrier) :
    (principalImage D).Factors M ↔ ∃ x : Γ ⟶ D.A.carrier, x ≫ Lower.principal D.A = M :=
  Iff.rfl

variable {D} {P : OmegaCat ρ} (f : P ⟶ D.A)

/-- The Scott-closed `F` with `f[K] ⊆ F`, as a family indexed by `K`. -/
def above : Subobject ((Lower.obj D.A).carrier ⊗ (Lower.obj P).carrier) :=
  pull (fst _ _) (locus D) ⊓
    pull (lift (snd _ _) (fst _ _ ≫ Lower.comap f)) (Lower.obj P).matrix

theorem holds_above (F : Γ ⟶ (Lower.obj D.A).carrier) (K : Γ ⟶ (Lower.obj P).carrier) :
    Family.Holds (above f) F K ↔
      (locus D).Factors F ∧ (Lower.obj P).relates K (F ≫ Lower.comap f) := by
  change (above f).Factors (lift F K) ↔ _
  simp only [above, holds_inf, holds_pull, lift_fst, comp_lift, lift_snd, lift_fst_assoc]

/-- `ĝ(K)`: the least Scott-closed lower subset containing `f[K]`. -/
def hull : (Lower.obj P).carrier ⟶ (Lower.obj D.A).carrier :=
  Lower.inter D.A (above f)

theorem mem_hull (K : Γ ⟶ (Lower.obj P).carrier) (y : Γ ⟶ D.A.carrier) :
    Lower.Mem D.A y (K ≫ hull f) ↔ ∀ ⦃T : C⦄ (e : T ⟶ Γ) (F : T ⟶ (Lower.obj D.A).carrier),
      (locus D).Factors F → (Lower.obj P).relates (e ≫ K) (F ≫ Lower.comap f) →
        Lower.Mem D.A (e ≫ y) F := by
  rw [hull, Lower.mem_inter]
  simp only [holds_above, and_imp]

/-- `f[K] ⊆ ĝ(K)`. -/
theorem le_hull (K : Γ ⟶ (Lower.obj P).carrier) :
    (Lower.obj P).relates K ((K ≫ hull f) ≫ Lower.comap f) := by
  apply (Lower.relates_iff ..).mpr
  intro T e q hq
  rw [← Category.assoc, Lower.mem_comap, ← Category.assoc, mem_hull]
  intro S d F _ hKF
  have hdq := Lower.mem_of_relates hKF (Lower.mem_reindex hq d)
  rw [Lower.mem_comap] at hdq
  simpa only [Category.assoc] using hdq

theorem hull_le {K : Γ ⟶ (Lower.obj P).carrier} {F : Γ ⟶ (Lower.obj D.A).carrier}
    (hF : (locus D).Factors F) (h : (Lower.obj P).relates K (F ≫ Lower.comap f)) :
    (Lower.obj D.A).relates (K ≫ hull f) F := by
  apply (Lower.relates_iff ..).mpr
  intro T e y hy
  rw [← Category.assoc, mem_hull] at hy
  have h' : (Lower.obj P).relates (𝟙 T ≫ e ≫ K) ((e ≫ F) ≫ Lower.comap f) := by
    simpa only [Category.id_comp, Category.assoc] using (Lower.obj P).reindex e h
  simpa only [Category.id_comp] using hy (𝟙 T) (e ≫ F) (holds_precomp hF e) h'

theorem hull_mono {K K' : Γ ⟶ (Lower.obj P).carrier} (h : (Lower.obj P).relates K K') :
    (Lower.obj D.A).relates (K ≫ hull f) (K' ≫ hull f) := by
  apply (Lower.relates_iff ..).mpr
  intro T e y hy
  rw [← Category.assoc, mem_hull] at hy ⊢
  intro S d F hF hK'F
  have h' : (Lower.obj P).relates (d ≫ e ≫ K) (d ≫ e ≫ K') := by
    simpa only [Category.assoc] using (Lower.obj P).reindex (d ≫ e) h
  exact hy d F hF ((Lower.obj P).trans h' hK'F)

theorem relates_of_hull {K K' : Γ ⟶ (Lower.obj P).carrier} {x y : Γ ⟶ D.A.carrier}
    (hx : x ≫ Lower.principal D.A = K' ≫ hull f) (hK : (Lower.obj P).relates K K')
    (hy : Lower.Mem D.A y (K ≫ hull f)) : D.A.relates y x := by
  have h := Lower.mem_of_relates (hull_mono f hK) hy
  rwa [← hx, Lower.mem_principal] at h

/-- The lower subsets on which `ĝ` is principal: the inverse image of `j D`. -/
def principalLocus : Subobject (Lower.obj P).carrier :=
  pull (hull f) (principalImage D)

theorem factors_principalLocus (K : Γ ⟶ (Lower.obj P).carrier) :
    (principalLocus f).Factors K ↔
      ∃ x : Γ ⟶ D.A.carrier, x ≫ Lower.principal D.A = K ≫ hull f := by
  rw [principalLocus, holds_pull, factors_principalImage]

/-- `⋃_{K ∈ 𝒥} ĝ(K)`, as a family of elements of `D`. -/
def hullUnion (𝒥 : Γ ⟶ (Ideal.obj (Lower.obj P)).carrier) : Subobject (D.A.carrier ⊗ Γ) :=
  existsOn (Lower.obj P).carrier
    (pull (lift (fst _ _) (snd _ _ ≫ snd _ _ ≫ 𝒥)) (Ideal.family (Lower.obj P)) ⊓
      pull (lift (snd _ _ ≫ fst _ _) (fst _ _ ≫ hull f)) (Presheaf.lowerFamily D.A))

theorem holds_hullUnion (𝒥 : Γ ⟶ (Ideal.obj (Lower.obj P)).carrier) (y : Δ ⟶ D.A.carrier)
    (j : Δ ⟶ Γ) :
    Family.Holds (hullUnion f 𝒥) y j ↔ Locally Δ (fun T e =>
      ∃ K : T ⟶ (Lower.obj P).carrier, Ideal.Mem (Lower.obj P) K (e ≫ j ≫ 𝒥) ∧
        Lower.Mem D.A (e ≫ y) (K ≫ hull f)) := by
  change (hullUnion f 𝒥).Factors (lift y j) ↔ _
  rw [hullUnion, holds_existsOn]
  simp only [holds_inf, holds_pull, comp_lift, lift_fst, lift_snd_assoc, lift_fst_assoc,
    Category.assoc]

end ScottClosed

/-! ## Extension along `η_C` -/

namespace CoverPresentation

variable (X : CoverPresentation ρ) {D : Ideal.Algebra ρ} (f : X.base ⟶ D.A)

/-- `f⁻¹(F)` is cover closed for Scott-closed `F` when `f` respects the covers. -/
theorem comap_coverClosed (hf : X.Respects f) {F : Γ ⟶ (Lower.obj D.A).carrier}
    (hF : (ScottClosed.locus D).Factors F) : X.coverClosed.Factors (F ≫ Lower.comap f) := by
  apply (X.factors_coverClosed _).mpr
  intro T e c hc
  rw [← Category.assoc, Lower.mem_comap]
  have hsup := (ScottClosed.factors_locus D F).mp hF e
    (c ≫ X.cover ≫ (Ideal.completionFunctor.map f).arrow) (by
      intro S d y hy
      rw [← Category.assoc, ← Category.assoc, Ideal.mem_lowerImage] at hy
      apply Lower.mem_of_locally
      refine hy.map fun V b ⟨p, hp, hle⟩ => Lower.lower hle ?_
      have hp' := hc (b ≫ d) p (by simpa only [Category.assoc] using hp)
      simp only [← Category.assoc, Lower.mem_comap] at hp'
      simpa only [Category.assoc] using hp')
  have hr := hf c
  rw [Category.assoc]
  apply Lower.lower hr
  simpa only [OmegaFunctor.arrow_comp, Category.assoc] using hsup

/-- `ĝ(η_C p) = ↓f(p)`. -/
theorem unitMap_hull (hf : X.Respects f) :
    X.unitMap ≫ ScottClosed.hull f = f.arrow ≫ Lower.principal D.A := by
  apply Lower.ext
  intro T e y
  rw [← Category.assoc, ← Category.assoc, Lower.mem_principal]
  constructor
  · intro hy
    have hM := X.comap_coverClosed f hf (ScottClosed.principal_mem D (e ≫ f.arrow))
    have hle := ScottClosed.hull_le f (ScottClosed.principal_mem D (e ≫ f.arrow))
      ((X.unitMap_le_iff e hM).mpr (by
        rw [Lower.mem_comap, Lower.mem_principal]
        exact D.A.refl _))
    exact (Lower.mem_principal ..).mp (Lower.mem_of_relates hle hy)
  · intro hy
    apply Lower.lower hy
    have h2 := Lower.mem_of_relates (ScottClosed.le_hull f (e ≫ X.unitMap)) (X.mem_unitMap e)
    rwa [Lower.mem_comap] at h2

/-- If `𝒥` is cofinal in the principal locus, `⋃_{K ∈ 𝒥} ĝ(K)` is an ideal of `D`. -/
theorem hullUnion_isIdeal {𝒥 : Γ ⟶ (Ideal.obj (Lower.obj X.base)).carrier}
    (h : X.IsCofinal 𝒥 (fun _ _ K => (ScottClosed.principalLocus f).Factors K)) :
    Ideal.IsIdeal D.A (ScottClosed.hullUnion f 𝒥) where
  lower := by
    intro T j a b hab hb
    rw [ScottClosed.holds_hullUnion] at hb ⊢
    exact hb.map fun S e ⟨K, hK, hbK⟩ => ⟨K, hK, Lower.lower (D.A.reindex e hab) hbK⟩
  inhabited := by
    intro T j
    refine (Ideal.inhabited _ (j ≫ 𝒥)).bind fun S e ⟨K, hK⟩ => ?_
    refine (h (e ≫ j) K (by simpa only [Category.assoc] using hK)).map
      fun V d ⟨K', hK', hP, _⟩ => ?_
    obtain ⟨x, hx⟩ := (ScottClosed.factors_principalLocus f K').mp hP
    refine ⟨x, (ScottClosed.holds_hullUnion ..).mpr (Locally.here ⟨K', ?_, ?_⟩)⟩
    · simpa only [Category.id_comp, Category.assoc] using hK'
    · rw [Category.id_comp, ← hx, Lower.mem_principal]
      exact D.A.refl x
  directed := by
    intro T j a b ha hb
    refine ((ScottClosed.holds_hullUnion ..).mp ha).bind fun S1 e1 ⟨K1, hK1, haK1⟩ => ?_
    have hb1 := (ScottClosed.holds_hullUnion ..).mp (Family.reindex e1 hb)
    refine hb1.bind fun S2 e2 ⟨K2, hK2, hbK2⟩ => ?_
    have hK1' := Ideal.mem_reindex _ hK1 e2
    have hK2' : Ideal.Mem (Lower.obj X.base) K2 (e2 ≫ e1 ≫ j ≫ 𝒥) := by
      simpa only [Category.assoc] using hK2
    refine (Ideal.directed _ hK1' hK2').bind
      fun S3 e3 ⟨K, hK, h1, h2⟩ => ?_
    refine (h (e3 ≫ e2 ≫ e1 ≫ j) K (by simpa only [Category.assoc] using hK)).map
      fun S4 e4 ⟨K', hK', hP, hKK'⟩ => ?_
    obtain ⟨x, hx⟩ := (ScottClosed.factors_principalLocus f K').mp hP
    refine ⟨x, ?_, ?_, ?_⟩
    · refine (ScottClosed.holds_hullUnion ..).mpr (Locally.here ⟨K', ?_, ?_⟩)
      · simpa only [Category.id_comp, Category.assoc] using hK'
      · rw [Category.id_comp, ← hx, Lower.mem_principal]
        exact D.A.refl x
    · have hle : (Lower.obj X.base).relates (e4 ≫ e3 ≫ e2 ≫ K1) K' :=
        (Lower.obj X.base).trans ((Lower.obj X.base).reindex e4 h1) hKK'
      have hm := Lower.mem_reindex haK1 (e4 ≫ e3 ≫ e2)
      simp only [Category.assoc] at hm
      simpa only [Category.assoc] using
        ScottClosed.relates_of_hull f hx hle (by simpa only [Category.assoc] using hm)
    · have hle : (Lower.obj X.base).relates (e4 ≫ e3 ≫ K2) K' :=
        (Lower.obj X.base).trans ((Lower.obj X.base).reindex e4 h2) hKK'
      have hm := Lower.mem_reindex hbK2 (e4 ≫ e3)
      simp only [Category.assoc] at hm
      simpa only [Category.assoc] using
        ScottClosed.relates_of_hull f hx hle (by simpa only [Category.assoc] using hm)

/-- The principal locus is closed under directed joins of ideals cofinal in it. -/
theorem join_principalLocus (hf : X.Respects f)
    {𝒥 : Γ ⟶ (Ideal.obj (Lower.obj X.base)).carrier}
    (h : X.IsCofinal 𝒥 (fun _ _ K => (ScottClosed.principalLocus f).Factors K)) :
    (ScottClosed.principalLocus f).Factors (𝒥 ≫ X.joinMap) := by
  let 𝔛 := Ideal.encode D.A (ScottClosed.hullUnion f 𝒥) (X.hullUnion_isIdeal f h)
  have mem𝔛 {T : C} (e : T ⟶ Γ) (y : T ⟶ D.A.carrier) :
      Ideal.Mem D.A y (e ≫ 𝔛) ↔ Family.Holds (ScottClosed.hullUnion f 𝒥) y e :=
    Ideal.mem_encode ..
  have hP := ScottClosed.principal_mem D (𝔛 ≫ D.a.arrow)
  refine (ScottClosed.factors_principalLocus f _).mpr ⟨𝔛 ≫ D.a.arrow, ?_⟩
  apply Lower.separated D.A
  · -- `↓ sup ⊆ ĝ(cl ⋃ 𝒥)`
    apply (Lower.relates_iff ..).mpr
    intro T e y hy
    rw [← Category.assoc, Lower.mem_principal] at hy
    apply Lower.lower hy
    rw [← Category.assoc e (𝒥 ≫ X.joinMap) (ScottClosed.hull f), ScottClosed.mem_hull]
    intro S d F hF hJF
    have hs := (ScottClosed.factors_locus D F).mp hF (𝟙 S) (d ≫ e ≫ 𝔛) (by
      intro V b y' hy'
      have hy'' : Family.Holds (ScottClosed.hullUnion f 𝒥) y' (b ≫ d ≫ e) := by
        rw [← mem𝔛]
        simpa only [Category.assoc] using hy'
      rw [ScottClosed.holds_hullUnion] at hy''
      apply Lower.mem_of_locally
      refine hy''.map fun W a ⟨K, hK, hyK⟩ => ?_
      have hKJ : (Lower.obj X.base).relates K (((a ≫ b) ≫ F) ≫ Lower.comap f) := by
        have h1 := X.le_joinMap hK
        have h2 := (Lower.obj X.base).reindex (a ≫ b) hJF
        simp only [Category.assoc] at h1 h2 ⊢
        exact (Lower.obj X.base).trans h1 h2
      have hKF := ScottClosed.hull_le f (holds_precomp hF (a ≫ b)) hKJ
      have hm := Lower.mem_of_relates hKF hyK
      simpa only [Category.assoc, Category.id_comp] using hm)
    simpa only [Category.assoc, Category.id_comp] using hs
  · -- `ĝ(cl ⋃ 𝒥) ⊆ ↓ sup`
    apply ScottClosed.hull_le f hP
    apply X.joinMap_le (X.comap_coverClosed f hf hP)
    intro T e K hK
    apply (Lower.relates_iff ..).mpr
    intro S d q hq
    simp only [← Category.assoc, Lower.mem_comap, Lower.mem_principal]
    have hmem : Ideal.Mem D.A (q ≫ f.arrow) (d ≫ e ≫ 𝔛) := by
      rw [← Category.assoc, mem𝔛, ScottClosed.holds_hullUnion]
      refine Locally.here ⟨d ≫ K, ?_, ?_⟩
      · simpa only [Category.id_comp, Category.assoc] using Ideal.mem_reindex _ hK d
      · have h2 := Lower.mem_of_relates (ScottClosed.le_hull f (d ≫ K)) hq
        rw [Lower.mem_comap] at h2
        simpa only [Category.id_comp] using h2
    simpa only [Category.assoc] using Ideal.le_sup D hmem

/-- `D_C(P)` lies in the principal locus of `ĝ`. -/
theorem dc_principalLocus (hf : X.Respects f) {K : Γ ⟶ (Lower.obj X.base).carrier}
    (hK : X.dc.Factors K) : (ScottClosed.principalLocus f).Factors K :=
  X.induction' _
    (fun _ p => (ScottClosed.factors_principalLocus f _).mpr ⟨p ≫ f.arrow, by
      simp only [Category.assoc, X.unitMap_hull f hf]⟩)
    (fun _ 𝒥 h𝒥 => X.join_principalLocus f hf fun _ e K hK =>
      (h𝒥 e K hK).map fun _ _ ⟨K', hK', hP, hle⟩ => ⟨K', hK', hP.2, hle⟩)
    hK

/-- The underlying arrow of the Scott extension `f̄`. -/
def extendArrow (hf : X.Respects f) : X.dcCat.carrier ⟶ D.A.carrier :=
  Classical.choose ((ScottClosed.factors_principalLocus f _).mp
    (X.dc_principalLocus f hf (Subobject.factors_self _)))

theorem extendArrow_spec (hf : X.Respects f) :
    X.extendArrow f hf ≫ Lower.principal D.A = X.dc.arrow ≫ ScottClosed.hull f :=
  Classical.choose_spec ((ScottClosed.factors_principalLocus f _).mp
    (X.dc_principalLocus f hf (Subobject.factors_self _)))

theorem mem_hull_dc (hf : X.Respects f) (k : Γ ⟶ X.dcCat.carrier) (y : Γ ⟶ D.A.carrier) :
    Lower.Mem D.A y ((k ≫ X.dc.arrow) ≫ ScottClosed.hull f) ↔
      D.A.relates y (k ≫ X.extendArrow f hf) := by
  rw [Category.assoc, ← X.extendArrow_spec f hf, ← Category.assoc, Lower.mem_principal]

/-- `f̄` is monotone. -/
def extendMap (hf : X.Respects f) : X.dcCat ⟶ D.A :=
  OmegaFunctor.ofArrow (X.extendArrow f hf) (by
    intro T k k' h
    have h' := ScottClosed.hull_mono f ((OmegaCat.induced_relates ..).mp h)
    simp only [Category.assoc, ← X.extendArrow_spec f hf] at h'
    simp only [← Category.assoc] at h'
    exact (Lower.principal_relates_iff D.A _ _).mp h')

theorem extendMap_arrow (hf : X.Respects f) : (X.extendMap f hf).arrow = X.extendArrow f hf :=
  rfl

/-- `f̄` preserves directed suprema. -/
theorem extend_preservesSup (hf : X.Respects f) :
    Ideal.completionFunctor.map (X.extendMap f hf) ≫ D.a = X.dcSup ≫ X.extendMap f hf := by
  apply OmegaFunctor.eq_of_le_of_le (Ideal.algebra_separated D)
  · intro T 𝒦
    change D.A.relates (𝒦 ≫ (Ideal.completionFunctor.map (X.extendMap f hf)).arrow ≫ D.a.arrow)
      (𝒦 ≫ X.dcSup.arrow ≫ X.extendArrow f hf)
    rw [← Category.assoc 𝒦]
    apply (Ideal.algebra_sup_le D _ _).mpr
    intro S e y hy
    rw [← Category.assoc, Ideal.mem_lowerImage] at hy
    apply D.A.relates_of_locally
    refine hy.map fun V d ⟨k, hk, hle⟩ => D.A.trans hle ?_
    have hk' : X.dcCat.relates k ((d ≫ e ≫ 𝒦) ≫ X.dcSup.arrow) := Ideal.le_sup X.dcpo hk
    have hk'' := (X.extendMap f hf).map_rel hk'
    simpa only [Category.assoc, extendMap_arrow] using hk''
  · intro T 𝒦
    change D.A.relates (𝒦 ≫ X.dcSup.arrow ≫ X.extendArrow f hf)
      (𝒦 ≫ (Ideal.completionFunctor.map (X.extendMap f hf)).arrow ≫ D.a.arrow)
    let z := 𝒦 ≫ (Ideal.completionFunctor.map (X.extendMap f hf)).arrow ≫ D.a.arrow
    have hz := ScottClosed.principal_mem D z
    have hself := (X.mem_hull_dc f hf (𝒦 ≫ X.dcSup.arrow) _).mpr
      (D.A.refl ((𝒦 ≫ X.dcSup.arrow) ≫ X.extendArrow f hf))
    have hK : (Lower.obj X.base).relates ((𝒦 ≫ X.dcSup.arrow) ≫ X.dc.arrow)
        ((z ≫ Lower.principal D.A) ≫ Lower.comap f) := by
      rw [Category.assoc, X.dcSup_arrow, ← Category.assoc]
      apply X.joinMap_le (X.comap_coverClosed f hf hz)
      intro S e K hK
      rw [← Category.assoc, Ideal.mem_lowerImage] at hK
      apply (Lower.obj X.base).relates_of_locally
      refine hK.map fun V d ⟨k, hk, hle⟩ => (Lower.obj X.base).trans hle ?_
      have h1 := ScottClosed.le_hull f (k ≫ X.dc.arrow)
      rw [Category.assoc k X.dc.arrow (ScottClosed.hull f), ← X.extendArrow_spec f hf,
        ← Category.assoc k] at h1
      have hkz : D.A.relates (k ≫ X.extendArrow f hf) (d ≫ e ≫ z) := by
        have := Ideal.le_sup D (Ideal.mem_lowerImage_of_mem (X.extendMap f hf) hk)
        simpa only [z, Category.assoc, extendMap_arrow] using this
      have h2 := Lower.comap_mono f ((Lower.principal_relates_iff D.A _ _).mpr hkz)
      have h3 := (Lower.obj X.base).trans h1 h2
      simpa only [Category.assoc, dcIncl_arrow] using h3
    have hm := Lower.mem_of_relates (ScottClosed.hull_le f hz hK) hself
    rw [Lower.mem_principal] at hm
    simpa only [Category.assoc] using hm

/-- The Scott extension `f̄ : D_C(P) → D`. -/
def extension (hf : X.Respects f) : X.dcpo ⟶ D where
  f := X.extendMap f hf
  h := X.extend_preservesSup f hf

/-- `f̄ η_C = f`. -/
theorem unit_extension (hf : X.Respects f) : X.unitHom ≫ (X.extension f hf).f = f := by
  have := Lower.principal_mono D.A (Ideal.algebra_separated D)
  apply OmegaFunctor.ext
  apply (cancel_mono (Lower.principal D.A)).mp
  change (X.unitHom.arrow ≫ X.extendArrow f hf) ≫ Lower.principal D.A = _
  rw [Category.assoc, X.extendArrow_spec f hf, unitHom_arrow_assoc, X.unitMap_hull f hf]

/-! ## Uniqueness and order reflection -/

variable {X} in
/-- The order locus of two Scott maps is closed under directed suprema and contains the
generators, hence is all of `D_C(P)`. -/
theorem le_of_unit_le {g h : X.dcpo ⟶ D} (hle : X.unitHom ≫ g.f ≤ X.unitHom ≫ h.f) :
    g ≤ h := by
  let E : Subobject X.dcCat.carrier := pull (lift g.f.arrow h.f.arrow) D.A.matrix
  have hE {T : C} (k : T ⟶ X.dcCat.carrier) :
      E.Factors k ↔ D.A.relates (k ≫ g.f.arrow) (k ≫ h.f.arrow) := by
    simp only [E, holds_pull, comp_lift]
  let S := (Subobject.exists X.dc.arrow).obj E
  have hS {T : C} (K : T ⟶ (Lower.obj X.base).carrier) : S.Factors K ↔
      Locally T (fun _ e => ∃ k, k ≫ X.dc.arrow = e ≫ K ∧ E.Factors k) :=
    holds_exists ..
  have key {T : C} (K : T ⟶ (Lower.obj X.base).carrier) (hK : X.dc.Factors K) :
      S.Factors K := by
    apply X.induction' S _ _ hK
    · intro T' p
      rw [hS]
      refine Locally.here ⟨p ≫ X.unitHom.arrow, by
        rw [Category.id_comp, Category.assoc, unitHom_arrow], ?_⟩
      rw [hE]
      simpa only [OmegaFunctor.arrow_comp, Category.assoc] using hle p
    · intro T' 𝒥 h𝒥
      have hdc : X.IsCofinal 𝒥 (fun _ _ K => X.dc.Factors K) := fun _ e K hK =>
        (h𝒥 e K hK).map fun _ _ ⟨K', hK', hP, hle⟩ => ⟨K', hK', hP.1, hle⟩
      have hg : X.dcSup.arrow ≫ g.f.arrow =
          (Ideal.completionFunctor.map g.f).arrow ≫ D.a.arrow :=
        (congrArg OmegaFunctor.arrow g.h).symm
      rw [hS]
      refine Locally.here ⟨X.dcIdeal hdc ≫ X.dcSup.arrow, ?_, ?_⟩
      · rw [Category.id_comp, X.joinMap_dcIdeal hdc, Category.assoc]
      rw [hE, Category.assoc, hg, ← Category.assoc]
      apply (Ideal.algebra_sup_le D _ _).mpr
      intro S' e y hy
      rw [← Category.assoc, Ideal.mem_lowerImage] at hy
      apply D.A.relates_of_locally
      refine hy.bind fun V d ⟨k, hk, hyk⟩ => ?_
      have hk' : Ideal.Mem (Lower.obj X.base) (k ≫ X.dc.arrow) ((d ≫ e) ≫ 𝒥) := by
        rw [← X.mem_dcIdeal hdc]
        simpa only [Category.assoc] using hk
      refine (h𝒥 (d ≫ e) _ hk').bind fun W b ⟨K', hK', ⟨_, hSK'⟩, hle'⟩ => ?_
      rw [hS] at hSK'
      refine hSK'.map fun U a ⟨k', hk'eq, hEk'⟩ => ?_
      have s1 : D.A.relates (a ≫ b ≫ d ≫ y) ((a ≫ b ≫ k) ≫ g.f.arrow) := by
        simpa only [Category.assoc] using D.A.reindex (a ≫ b) hyk
      have s2 : X.dcCat.relates (a ≫ b ≫ k) k' := by
        apply (OmegaCat.induced_relates ..).mpr
        rw [hk'eq]
        simpa only [Category.assoc] using (Lower.obj X.base).reindex a hle'
      have s3 := g.f.map_rel s2
      have s4 := (hE k').mp hEk'
      have s5 : Ideal.Mem X.dcCat k' ((a ≫ b ≫ d ≫ e) ≫ X.dcIdeal hdc) := by
        rw [X.mem_dcIdeal hdc, hk'eq]
        simpa only [Category.assoc] using Ideal.mem_reindex _ hK' a
      have s6 : X.dcCat.relates k' (((a ≫ b ≫ d ≫ e) ≫ X.dcIdeal hdc) ≫ X.dcSup.arrow) :=
        Ideal.le_sup X.dcpo s5
      have s7 := h.f.map_rel s6
      have s := D.A.trans s1 (D.A.trans s3 (D.A.trans s4 s7))
      simpa only [Category.assoc] using s
  intro T k
  have hk := (hS _).mp (key (k ≫ X.dc.arrow) (Subobject.factors_comp_arrow k))
  apply D.A.relates_of_locally
  refine hk.map fun S e ⟨k', hk'eq, hEk'⟩ => ?_
  have hk'' : k' = e ≫ k := (cancel_mono X.dc.arrow).mp (by rw [hk'eq, Category.assoc])
  have := (hE k').mp hEk'
  rw [hk''] at this
  simpa only [Category.assoc] using this

variable {X} in
/-- Scott maps out of `D_C(P)` are determined by their restriction to the generators. -/
theorem hom_ext_unit {g h : X.dcpo ⟶ D} (e : X.unitHom ≫ g.f = X.unitHom ≫ h.f) : g = h :=
  Monad.Algebra.Hom.ext (OmegaFunctor.eq_of_le_of_le (Ideal.algebra_separated D)
    (le_of_unit_le (le_of_eq e)) (le_of_unit_le (le_of_eq e.symm)))

/-- The restriction of a Scott map along `η_C` respects the covers. -/
theorem respects_comp (g : X.dcpo ⟶ D) : X.Respects (X.unitHom ≫ g.f) := by
  intro T c
  have h := g.f.map_rel (X.respects_unitHom c)
  have hg : Ideal.completionFunctor.map g.f ≫ D.a = X.dcpo.a ≫ g.f := g.h
  have e1 : Ideal.completionFunctor.map (X.unitHom ≫ g.f) ≫ D.a =
      Ideal.completionFunctor.map X.unitHom ≫ X.dcpo.a ≫ g.f := by
    rw [Functor.map_comp, Category.assoc, hg]
  rw [e1]
  simpa only [OmegaFunctor.arrow_comp, Category.assoc] using h

variable (D) in
/-- **Lemma 16.2.** Restriction along `η_C` is an order isomorphism between Scott maps
`D_C(P) → D` and monotone maps `P → D` respecting the covers. -/
def restrictIso : (X.dcpo ⟶ D) ≃o {f : X.base ⟶ D.A // X.Respects f} where
  toFun g := ⟨X.unitHom ≫ g.f, X.respects_comp g⟩
  invFun f := X.extension f.val f.property
  left_inv g := hom_ext_unit (X.unit_extension _ _)
  right_inv f := Subtype.ext (X.unit_extension f.val f.property)
  map_rel_iff' := by
    intro g h
    constructor
    · intro hle
      exact le_of_unit_le hle
    · intro hle
      exact OmegaFunctor.comp_mono (le_refl X.unitHom) hle

@[simp] theorem restrictIso_apply (g : X.dcpo ⟶ D) :
    (X.restrictIso D g).val = X.unitHom ≫ g.f := rfl

@[simp] theorem restrictIso_symm_apply (f : {f : X.base ⟶ D.A // X.Respects f}) :
    (X.restrictIso D).symm f = X.extension f.val f.property := rfl

end CoverPresentation

end EffectiveDomainTheory
