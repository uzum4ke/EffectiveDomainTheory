import EffectiveDomainTheory.DomainTheory.CoverExtension

/-!
# The trace isomorphism (16.2)

A Scott-open upper predicate `V` on `D_C(P)` is determined by its trace `V η_C` on the
generators: `V(K) ⇔ ∃ q ∈ K. V(η_C q)`. Traces are compatible predicates (16.1),
`u(ℓ c) ⇒ ∃ p [I_c(p) ∧ u(p)]`, since `η_C` respects the covers. Conversely, for compatible `u`
the predicate `ū(K) = ∃ q ∈ K. u(q)` is Scott open with trace `u`. The lower subset
`{q | u(q) ⇒ ∃ q' ∈ K. u(q')}` is cover closed by (16.1), so `cl_C` adds no witnesses.

Hence `Sc(D_C(P)) ≅ {u ∈ Up(P) | u satisfies (16.1)}`. The extension is an internal map
`Up(P) → Up(D_C(P))`, so the isomorphism is uniform in parameters.
-/

noncomputable section

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open IndexedLogic InternalLogic

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω Γ Δ : C} {ρ : SubobjectRepresentableBy Ω}

theorem Upper.mem_of_locally {P : OmegaCat ρ} {p : Γ ⟶ P.carrier}
    {U : Γ ⟶ (Upper.obj P).carrier}
    (h : Locally Γ (fun _ e => Upper.Mem P (e ≫ p) (e ≫ U))) : Upper.Mem P p U := by
  obtain ⟨_, e, _, h⟩ := h
  exact Family.reflect e h

theorem Upper.comap_relates {P Q : OmegaCat ρ} (f : P ⟶ Q) {U V : Γ ⟶ (Upper.obj Q).carrier}
    (h : (Upper.obj Q).relates U V) :
    (Upper.obj P).relates (U ≫ Upper.comap f) (V ≫ Upper.comap f) := by
  apply (Upper.relates_iff ..).mpr
  intro T e p hp
  rw [← Category.assoc, Upper.mem_comap] at hp ⊢
  exact (Upper.relates_iff ..).mp h e _ hp

namespace CoverPresentation

variable (X : CoverPresentation ρ)

/-! ## Compatible predicates (16.1) -/

/-- (16.1): `u(ℓ c) ⇒ ∃ p [I_c(p) ∧ u(p)]`, as a subobject of `Up(P)`. -/
def compatible : Subobject (Upper.obj X.base).carrier :=
  includesOn ρ X.index
    (pull (lift (fst _ _ ≫ X.endpoint) (snd _ _)) (Upper.family X.base))
    (existsOn X.base.carrier
      (pull (lift (fst _ _) (snd _ _ ≫ fst _ _ ≫ X.cover)) (Ideal.family X.base) ⊓
        pull (lift (fst _ _) (snd _ _ ≫ snd _ _)) (Upper.family X.base)))

theorem factors_compatible (u : Γ ⟶ (Upper.obj X.base).carrier) :
    X.compatible.Factors u ↔ ∀ ⦃T : C⦄ (e : T ⟶ Γ) (c : T ⟶ X.index),
      Upper.Mem X.base (c ≫ X.endpoint) (e ≫ u) → Locally T (fun _ d =>
        ∃ p : _ ⟶ X.base.carrier, Ideal.Mem X.base p (d ≫ c ≫ X.cover) ∧
          Upper.Mem X.base p (d ≫ e ≫ u)) := by
  rw [compatible, holds_includesOn]
  simp only [holds_pull, holds_existsOn, holds_inf, comp_lift, lift_fst_assoc, lift_snd, lift_fst,
    lift_snd_assoc, Category.assoc]

/-! ## Residuals: `cl_C` adds no witnesses for compatible predicates -/

/-- `{q | v(q) ⇒ ∃ q' ∈ K. v(q')}`, as a family. -/
def residualFamily (K : Γ ⟶ (Lower.obj X.base).carrier) (v : Γ ⟶ (Upper.obj X.base).carrier) :
    Subobject (X.base.carrier ⊗ Γ) :=
  implies ρ (pull (lift (fst _ _) (snd _ _ ≫ v)) (Upper.family X.base))
    (pull (snd _ _) (existsOn X.base.carrier
      (pull (lift (fst _ _) (snd _ _ ≫ K)) (Presheaf.lowerFamily X.base) ⊓
        pull (lift (fst _ _) (snd _ _ ≫ v)) (Upper.family X.base))))

theorem holds_residualFamily (K : Γ ⟶ (Lower.obj X.base).carrier)
    (v : Γ ⟶ (Upper.obj X.base).carrier) (q : Δ ⟶ X.base.carrier) (j : Δ ⟶ Γ) :
    Family.Holds (X.residualFamily K v) q j ↔ ∀ ⦃S : C⦄ (d : S ⟶ Δ),
      Upper.Mem X.base (d ≫ q) (d ≫ j ≫ v) → Locally S (fun _ b =>
        ∃ q' : _ ⟶ X.base.carrier, Lower.Mem X.base q' (b ≫ d ≫ j ≫ K) ∧
          Upper.Mem X.base q' (b ≫ d ≫ j ≫ v)) := by
  change (X.residualFamily K v).Factors (lift q j) ↔ _
  rw [residualFamily, holds_implies]
  simp only [holds_pull, holds_existsOn, holds_inf, comp_lift, lift_fst, lift_snd_assoc, lift_snd,
    Category.assoc]

/-- The residual lower subset. -/
def residual (K : Γ ⟶ (Lower.obj X.base).carrier) (v : Γ ⟶ (Upper.obj X.base).carrier) :
    Γ ⟶ (Lower.obj X.base).carrier :=
  Lower.encode X.base (X.residualFamily K v) (by
    intro T j a b hab hb
    rw [holds_residualFamily] at hb ⊢
    intro S d hd
    exact hb d (Upper.upper X.base (X.base.reindex d hab) hd))

theorem mem_residual (K : Γ ⟶ (Lower.obj X.base).carrier) (v : Γ ⟶ (Upper.obj X.base).carrier)
    (q : Δ ⟶ X.base.carrier) (e : Δ ⟶ Γ) :
    Lower.Mem X.base q (e ≫ X.residual K v) ↔ Family.Holds (X.residualFamily K v) q e := by
  rw [residual, Lower.mem_encode]

theorem le_residual (K : Γ ⟶ (Lower.obj X.base).carrier) (v : Γ ⟶ (Upper.obj X.base).carrier) :
    (Lower.obj X.base).relates K (X.residual K v) := by
  apply (Lower.relates_iff ..).mpr
  intro T e q hq
  rw [mem_residual, holds_residualFamily]
  intro S d hd
  exact Locally.here ⟨d ≫ q, by simpa only [Category.id_comp] using Lower.mem_reindex hq d,
    by simpa only [Category.id_comp] using hd⟩

theorem residual_coverClosed {v : Γ ⟶ (Upper.obj X.base).carrier}
    (hv : X.compatible.Factors v) (K : Γ ⟶ (Lower.obj X.base).carrier) :
    X.coverClosed.Factors (X.residual K v) := by
  apply (X.factors_coverClosed _).mpr
  intro T e c hc
  rw [mem_residual, holds_residualFamily]
  intro S d hd
  have hcomp := (X.factors_compatible v).mp hv (d ≫ e) (d ≫ c)
    (by simpa only [Category.assoc] using hd)
  refine hcomp.bind fun V b ⟨p, hp, hvp⟩ => ?_
  have hres := hc (b ≫ d) p (by simpa only [Category.assoc] using hp)
  have hres' : Lower.Mem X.base p ((b ≫ d ≫ e) ≫ X.residual K v) := by
    simpa only [Category.assoc] using hres
  rw [mem_residual, holds_residualFamily] at hres'
  exact (hres' (𝟙 V) (by simpa only [Category.id_comp, Category.assoc] using hvp)).map
    fun W a ⟨q', h1, h2⟩ => ⟨q', by simpa only [Category.id_comp, Category.assoc] using h1,
      by simpa only [Category.id_comp, Category.assoc] using h2⟩

/-- For a compatible `v`, a `v`-witness in `cl_C(K)` yields a `v`-witness in `K`. -/
theorem witness_of_closure {v : Γ ⟶ (Upper.obj X.base).carrier} (hv : X.compatible.Factors v)
    {K : Γ ⟶ (Lower.obj X.base).carrier} {q : Γ ⟶ X.base.carrier}
    (hq : Lower.Mem X.base q (K ≫ X.closure)) (hvq : Upper.Mem X.base q v) :
    Locally Γ (fun _ d => ∃ q' : _ ⟶ X.base.carrier,
      Lower.Mem X.base q' (d ≫ K) ∧ Upper.Mem X.base q' (d ≫ v)) := by
  have h := Lower.mem_of_relates
    (X.closure_le (X.residual_coverClosed hv K) (X.le_residual K v)) hq
  have h' : Lower.Mem X.base q (𝟙 Γ ≫ X.residual K v) := by
    simpa only [Category.id_comp] using h
  rw [mem_residual, holds_residualFamily] at h'
  exact (h' (𝟙 Γ) (by simpa only [Category.id_comp] using hvq)).map fun _ b ⟨q', h1, h2⟩ =>
    ⟨q', by simpa only [Category.id_comp] using h1, by simpa only [Category.id_comp] using h2⟩

/-! ## The extension `ū` -/

/-- `(K, u) ↦ ∃ q ∈ K. u(q)` on `D_C(P) × Up(P)`. -/
def extFamily : Subobject (X.dcCat.carrier ⊗ (Upper.obj X.base).carrier) :=
  existsOn X.base.carrier
    (pull (lift (fst _ _) (snd _ _ ≫ fst _ _ ≫ X.dc.arrow)) (Presheaf.lowerFamily X.base) ⊓
      pull (lift (fst _ _) (snd _ _ ≫ snd _ _)) (Upper.family X.base))

theorem holds_extFamily (k : Δ ⟶ X.dcCat.carrier) (u : Δ ⟶ (Upper.obj X.base).carrier) :
    Family.Holds X.extFamily k u ↔ Locally Δ (fun _ e => ∃ q : _ ⟶ X.base.carrier,
      Lower.Mem X.base q (e ≫ k ≫ X.dc.arrow) ∧ Upper.Mem X.base q (e ≫ u)) := by
  change X.extFamily.Factors (lift k u) ↔ _
  rw [extFamily, holds_existsOn]
  simp only [holds_inf, holds_pull, comp_lift, lift_fst, lift_snd_assoc, lift_fst_assoc, lift_snd,
    Category.assoc]

/-- `ū(K) = ∃ q ∈ K. u(q)`: extension of upper predicates from `P` to `D_C(P)`. -/
def traceExt : (Upper.obj X.base).carrier ⟶ (Upper.obj X.dcCat).carrier :=
  Upper.encode X.dcCat X.extFamily (by
    intro T j k k' hkk' hk
    rw [holds_extFamily] at hk ⊢
    refine hk.map fun _ e ⟨q, hq, hu⟩ => ⟨q, Lower.mem_of_relates ?_ hq, hu⟩
    have h := (Lower.obj X.base).reindex e ((OmegaCat.induced_relates ..).mp hkk')
    simpa only [Category.assoc] using h)

theorem mem_traceExt (u : Γ ⟶ (Upper.obj X.base).carrier) (k : Δ ⟶ X.dcCat.carrier)
    (e : Δ ⟶ Γ) :
    Upper.Mem X.dcCat k (e ≫ u ≫ X.traceExt) ↔ Locally Δ (fun _ d => ∃ q : _ ⟶ X.base.carrier,
      Lower.Mem X.base q (d ≫ k ≫ X.dc.arrow) ∧ Upper.Mem X.base q (d ≫ e ≫ u)) := by
  rw [← Category.assoc, traceExt, Upper.mem_encode, holds_extFamily]

theorem traceExt_mono {u u' : Γ ⟶ (Upper.obj X.base).carrier}
    (h : (Upper.obj X.base).relates u u') :
    (Upper.obj X.dcCat).relates (u ≫ X.traceExt) (u' ≫ X.traceExt) := by
  apply (Upper.relates_iff ..).mpr
  intro T e k hk
  rw [mem_traceExt] at hk ⊢
  exact hk.map fun _ d ⟨q, hq, huq⟩ => ⟨q, hq, by
    have h' := (Upper.relates_iff ..).mp h (d ≫ e) q (by simpa only [Category.assoc] using huq)
    simpa only [Category.assoc] using h'⟩

/-- `q ∈ K ⇒ η_C(q) ≤ K` in `D_C(P)`. -/
theorem unit_le_of_mem {k : Γ ⟶ X.dcCat.carrier} {q : Γ ⟶ X.base.carrier}
    (hq : Lower.Mem X.base q (k ≫ X.dc.arrow)) : X.dcCat.relates (q ≫ X.unitHom.arrow) k := by
  apply (OmegaCat.induced_relates ..).mpr
  rw [Category.assoc, unitHom_arrow]
  exact (X.unitMap_le_iff q (X.dc_coverClosed (Subobject.factors_comp_arrow k))).mpr hq

/-- The image along `D_C(P) ⊆ Λ_C(P)` of a family on `D_C(P)`. -/
theorem holds_imageIncl (E : Subobject (X.dcCat.carrier ⊗ Γ))
    (K : Δ ⟶ (Lower.obj X.base).carrier) (j : Δ ⟶ Γ) :
    Family.Holds ((Subobject.exists (X.dc.arrow ▷ Γ)).obj E) K j ↔
      Locally Δ (fun _ e => ∃ k : _ ⟶ X.dcCat.carrier,
        k ≫ X.dc.arrow = e ≫ K ∧ Family.Holds E k (e ≫ j)) := by
  change ((Subobject.exists _).obj E).Factors (lift K j) ↔ _
  rw [holds_exists]
  constructor
  · intro h
    refine h.map fun _ e ⟨a, ha, hE⟩ => ⟨a ≫ fst _ _, ?_, ?_⟩
    · have h1 := congrArg (· ≫ fst _ _) ha
      simpa only [Category.assoc, whiskerRight_fst, comp_lift, lift_fst] using h1
    · have h2 := congrArg (· ≫ snd _ _) ha
      simp only [Category.assoc, whiskerRight_snd, lift_snd] at h2
      have ha' : a = lift (a ≫ fst _ _) (e ≫ j) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp only [lift_fst]
        · simp only [lift_snd, h2]
      rw [ha'] at hE
      exact hE
  · intro h
    refine h.map fun _ e ⟨k, hk, hE⟩ => ⟨lift k (e ≫ j), ?_, hE⟩
    rw [lift_whiskerRight, hk, comp_lift]

/-- Every upper predicate on `D_C(P)` contains the extension of its trace. -/
theorem traceExt_trace_le (V : Γ ⟶ (Upper.obj X.dcCat).carrier) :
    (Upper.obj X.dcCat).relates ((V ≫ Upper.comap X.unitHom) ≫ X.traceExt) V := by
  apply (Upper.relates_iff ..).mpr
  intro T e k hk
  rw [mem_traceExt] at hk
  apply Upper.mem_of_locally
  refine hk.map fun S d ⟨q, hq, hqV⟩ => ?_
  rw [← Category.assoc, ← Category.assoc, Upper.mem_comap] at hqV
  exact Upper.upper X.dcCat (X.unit_le_of_mem (k := d ≫ k)
    (by simpa only [Category.assoc] using hq)) (by simpa only [Category.assoc] using hqV)

/-- A Scott-open predicate is contained in the extension of its trace: induction over
`D_C(P)`, uniformly in the parameter. -/
theorem le_traceExt_trace {V : Γ ⟶ (Upper.obj X.dcCat).carrier}
    (hV : Upper.IsScott X.dcpo V) :
    (Upper.obj X.dcCat).relates V ((V ≫ Upper.comap X.unitHom) ≫ X.traceExt) := by
  have hopen := (Upper.isScott_iff_isOpen X.dcpo V).mp hV
  have memW {T : C} (k : T ⟶ X.dcCat.carrier) (e : T ⟶ Γ) :
      Upper.Mem X.dcCat k (e ≫ (V ≫ Upper.comap X.unitHom) ≫ X.traceExt) ↔
        Locally T (fun _ d => ∃ q : _ ⟶ X.base.carrier, Lower.Mem X.base q (d ≫ k ≫ X.dc.arrow) ∧
          Upper.Mem X.dcCat (q ≫ X.unitHom.arrow) ((d ≫ e) ≫ V)) := by
    rw [mem_traceExt]
    constructor
    · intro h
      exact h.map fun _ d ⟨q, hq, hqV⟩ => ⟨q, hq, by
        rw [← Category.assoc, ← Category.assoc, Upper.mem_comap] at hqV
        exact hqV⟩
    · intro h
      exact h.map fun _ d ⟨q, hq, hqV⟩ => ⟨q, hq, by
        rw [← Category.assoc, ← Category.assoc, Upper.mem_comap]
        exact hqV⟩
  let E : Subobject (X.dcCat.carrier ⊗ Γ) :=
    implies ρ (Family.changeParam (Upper.family X.dcCat) V)
      (Family.changeParam (Upper.family X.dcCat) ((V ≫ Upper.comap X.unitHom) ≫ X.traceExt))
  have hE {T : C} (k : T ⟶ X.dcCat.carrier) (j : T ⟶ Γ) :
      Family.Holds E k j ↔ ∀ ⦃S : C⦄ (d : S ⟶ T), Upper.Mem X.dcCat (d ≫ k) ((d ≫ j) ≫ V) →
        Upper.Mem X.dcCat (d ≫ k) ((d ≫ j) ≫ (V ≫ Upper.comap X.unitHom) ≫ X.traceExt) := by
    change E.Factors (lift k j) ↔ _
    simp only [E, holds_implies, comp_lift, holds_pull, lift_whiskerLeft]
  let S := (Subobject.exists (X.dc.arrow ▷ Γ)).obj E
  have key {T : C} (K : T ⟶ (Lower.obj X.base).carrier) (hK : X.dc.Factors K) (j : T ⟶ Γ) :
      Family.Holds S K j := by
    apply X.induction S _ _ hK j
    · intro T' j' p
      rw [X.holds_imageIncl]
      refine Locally.here ⟨p ≫ X.unitHom.arrow, by
        rw [Category.id_comp, Category.assoc, unitHom_arrow], ?_⟩
      rw [Category.id_comp, hE]
      intro S' d hVp
      rw [← Category.assoc, memW]
      refine Locally.here ⟨d ≫ p, ?_, ?_⟩
      · simpa only [Category.id_comp, Category.assoc, unitHom_arrow] using X.mem_unitMap (d ≫ p)
      · simpa only [Category.id_comp, Category.assoc] using hVp
    · intro T' j' 𝒥 h𝒥
      have hdc : X.IsCofinal 𝒥 (fun _ _ K => X.dc.Factors K) := fun _ e K hK =>
        (h𝒥 e K hK).map fun _ _ ⟨K', hK', hP, hle⟩ => ⟨K', hK', hP.1, hle⟩
      rw [X.holds_imageIncl]
      refine Locally.here ⟨X.dcIdeal hdc ≫ X.dcSup.arrow, by
        rw [Category.id_comp, X.joinMap_dcIdeal hdc, Category.assoc], ?_⟩
      rw [Category.id_comp, hE]
      intro S1 d hV1
      have hacc := hopen.inaccessible (d ≫ j') (d ≫ X.dcIdeal hdc) (by
        rw [Family.holds_changeParam]
        simpa only [Category.assoc] using hV1)
      rw [memW]
      refine hacc.bind fun S2 b ⟨k1, hk1, hVk1⟩ => ?_
      rw [Family.holds_changeParam] at hVk1
      have hk1' : Ideal.Mem (Lower.obj X.base) (k1 ≫ X.dc.arrow) ((b ≫ d) ≫ 𝒥) := by
        rw [← X.mem_dcIdeal hdc]
        simpa only [Category.assoc] using hk1
      refine (h𝒥 (b ≫ d) _ hk1').bind fun S3 b2 ⟨K', hK', ⟨_, hSK'⟩, hle'⟩ => ?_
      rw [X.holds_imageIncl] at hSK'
      refine hSK'.bind fun S4 b3 ⟨k', hk'eq, hEk'⟩ => ?_
      rw [hE] at hEk'
      have hk1k' : X.dcCat.relates (b3 ≫ b2 ≫ k1) k' := by
        apply (OmegaCat.induced_relates ..).mpr
        rw [hk'eq]
        simpa only [Category.assoc] using (Lower.obj X.base).reindex b3 hle'
      have hVk1' : Upper.Mem X.dcCat (b3 ≫ b2 ≫ k1) (b3 ≫ b2 ≫ b ≫ d ≫ j' ≫ V) := by
        simpa only [Category.assoc] using Family.reindex (b3 ≫ b2) hVk1
      have hVk' : Upper.Mem X.dcCat k' ((𝟙 S4 ≫ b3 ≫ (b2 ≫ b ≫ d) ≫ j') ≫ V) := by
        have h := Upper.upper X.dcCat hk1k' hVk1'
        simpa only [Category.id_comp, Category.assoc] using h
      have hWk' := hEk' (𝟙 S4) (by simpa only [Category.id_comp] using hVk')
      have hWk'' : Upper.Mem X.dcCat k'
          ((b3 ≫ b2 ≫ b ≫ d ≫ j') ≫ (V ≫ Upper.comap X.unitHom) ≫ X.traceExt) := by
        simpa only [Category.id_comp, Category.assoc] using hWk'
      rw [memW] at hWk''
      refine hWk''.map fun S5 b4 ⟨q, hq, hqV⟩ => ⟨q, ?_, ?_⟩
      · have s5 : Ideal.Mem X.dcCat k' ((b3 ≫ b2 ≫ b ≫ d) ≫ X.dcIdeal hdc) := by
          rw [X.mem_dcIdeal hdc, hk'eq]
          simpa only [Category.assoc] using Ideal.mem_reindex _ hK' b3
        have s6 := (OmegaCat.induced_relates ..).mp (Ideal.le_sup X.dcpo s5)
        have s7 := Lower.mem_of_relates ((Lower.obj X.base).reindex b4 s6)
          (by simpa only [Category.assoc] using hq)
        simpa only [Category.assoc] using s7
      · simpa only [Category.assoc] using hqV
  apply (Upper.relates_iff ..).mpr
  intro T e k hk
  have hSk := key (k ≫ X.dc.arrow) (Subobject.factors_comp_arrow k) e
  rw [X.holds_imageIncl] at hSk
  apply Upper.mem_of_locally
  refine hSk.map fun S d ⟨k', hk'eq, hEk'⟩ => ?_
  have hk'' : k' = d ≫ k := (cancel_mono X.dc.arrow).mp (by rw [hk'eq, Category.assoc])
  rw [hk'', hE] at hEk'
  have hdk : Upper.Mem X.dcCat (d ≫ k) (d ≫ e ≫ V) := Family.reindex d hk
  have h := hEk' (𝟙 S) (by simpa only [Category.id_comp, Category.assoc] using hdk)
  simpa only [Category.id_comp, Category.assoc] using h

/-- A Scott-open predicate on `D_C(P)` is the extension of its trace. -/
theorem scott_eq_traceExt {V : Γ ⟶ (Upper.obj X.dcCat).carrier}
    (hV : Upper.IsScott X.dcpo V) : (V ≫ Upper.comap X.unitHom) ≫ X.traceExt = V :=
  Upper.separated _ (X.traceExt_trace_le V) (X.le_traceExt_trace hV)

/-- Traces of Scott-open predicates satisfy (16.1). -/
theorem trace_compatible {V : Γ ⟶ (Upper.obj X.dcCat).carrier}
    (hV : Upper.IsScott X.dcpo V) : X.compatible.Factors (V ≫ Upper.comap X.unitHom) := by
  have hopen := (Upper.isScott_iff_isOpen X.dcpo V).mp hV
  apply (X.factors_compatible _).mpr
  intro T e c hc
  rw [← Category.assoc, Upper.mem_comap] at hc
  have hr := X.respects_unitHom c
  have hsup : Upper.Mem X.dcCat
      ((c ≫ X.cover ≫ (Ideal.completionFunctor.map X.unitHom).arrow) ≫ X.dcSup.arrow)
      (e ≫ V) := by
    have h := Upper.upper X.dcCat hr (by simpa only [Category.assoc] using hc)
    simpa only [OmegaFunctor.arrow_comp, Category.assoc] using h
  have hacc := hopen.inaccessible e (c ≫ X.cover ≫ (Ideal.completionFunctor.map X.unitHom).arrow)
    (by rw [Family.holds_changeParam]; exact hsup)
  refine hacc.bind fun S d ⟨k, hk, hVk⟩ => ?_
  rw [Family.holds_changeParam] at hVk
  rw [← Category.assoc, ← Category.assoc, Ideal.mem_lowerImage] at hk
  refine hk.map fun W b ⟨p, hp, hkp⟩ => ⟨p, by simpa only [Category.assoc] using hp, ?_⟩
  have h := Upper.upper X.dcCat hkp (Family.reindex b hVk)
  have key : Upper.Mem X.base p (((b ≫ d) ≫ e ≫ V) ≫ Upper.comap X.unitHom) :=
    (Upper.mem_comap ..).mpr (by simpa only [Category.assoc] using h)
  simpa only [Category.assoc] using key

/-- For compatible `u`, the extension `ū` is Scott open. -/
theorem traceExt_isScott {u : Γ ⟶ (Upper.obj X.base).carrier}
    (hu : X.compatible.Factors u) : Upper.IsScott X.dcpo (u ≫ X.traceExt) := by
  apply (Upper.isScott_iff_isOpen X.dcpo _).mpr
  refine ⟨fun T j k k' hkk' hk => ?_, fun {T} j 𝒦 h => ?_⟩
  · rw [Family.holds_changeParam] at hk ⊢
    exact Upper.upper X.dcCat hkk' hk
  · rw [Family.holds_changeParam] at h
    change Upper.Mem X.dcCat (𝒦 ≫ X.dcSup.arrow) (j ≫ u ≫ X.traceExt) at h
    rw [mem_traceExt] at h
    refine h.bind fun S d ⟨q, hq, huq⟩ => ?_
    have e1 : (𝒦 ≫ X.dcSup.arrow) ≫ X.dc.arrow =
        𝒦 ≫ (Ideal.completionFunctor.map X.dcIncl).arrow ≫ X.unionMap ≫ X.closure := by
      rw [Category.assoc, dcSup_arrow, joinMap]
    have hq' : Lower.Mem X.base q
        ((d ≫ 𝒦 ≫ (Ideal.completionFunctor.map X.dcIncl).arrow ≫ X.unionMap) ≫ X.closure) := by
      rw [e1] at hq
      simpa only [Category.assoc] using hq
    have hv : X.compatible.Factors (d ≫ j ≫ u) := by
      simpa only [Category.assoc] using holds_precomp hu (d ≫ j)
    refine (X.witness_of_closure hv hq' huq).bind fun S2 b ⟨q', hq'1, huq'⟩ => ?_
    have hq'2 : Lower.Mem X.base q'
        ((b ≫ d ≫ 𝒦 ≫ (Ideal.completionFunctor.map X.dcIncl).arrow) ≫ X.unionMap) := by
      simpa only [Category.assoc] using hq'1
    rw [mem_unionMap] at hq'2
    refine hq'2.bind fun S3 b2 ⟨K, hK, hqK⟩ => ?_
    have hK' : Ideal.Mem (Lower.obj X.base) K
        ((b2 ≫ b ≫ d ≫ 𝒦) ≫ (Ideal.completionFunctor.map X.dcIncl).arrow) := by
      simpa only [Category.assoc] using hK
    rw [Ideal.mem_lowerImage] at hK'
    refine hK'.map fun S4 b3 ⟨k, hk, hKk⟩ => ⟨k, ?_, ?_⟩
    · simpa only [Category.assoc] using hk
    · rw [Family.holds_changeParam]
      change Upper.Mem X.dcCat k (_ ≫ u ≫ X.traceExt)
      rw [mem_traceExt]
      refine Locally.here ⟨b3 ≫ b2 ≫ q', ?_, ?_⟩
      · have h1 := Lower.mem_of_relates hKk (Lower.mem_reindex hqK b3)
        simpa only [Category.id_comp, Category.assoc, dcIncl_arrow] using h1
      · simpa only [Category.id_comp, Category.assoc] using Family.reindex (b3 ≫ b2) huq'

/-- For compatible `u`, the trace of `ū` is `u`. -/
theorem trace_traceExt {u : Γ ⟶ (Upper.obj X.base).carrier} (hu : X.compatible.Factors u) :
    (u ≫ X.traceExt) ≫ Upper.comap X.unitHom = u := by
  apply Upper.ext
  intro T e p
  rw [← Category.assoc, Upper.mem_comap, mem_traceExt]
  constructor
  · intro h
    apply Upper.mem_of_locally
    refine h.bind fun S d ⟨q, hq, huq⟩ => ?_
    have hq' : Lower.Mem X.base q (((d ≫ p) ≫ Lower.principal X.base) ≫ X.closure) := by
      simpa only [Category.assoc, unitHom_arrow, unitMap] using hq
    have hv : X.compatible.Factors (d ≫ e ≫ u) := by
      simpa only [Category.assoc] using holds_precomp hu (d ≫ e)
    refine (X.witness_of_closure hv hq' huq).map fun S2 b ⟨q', hq'1, huq'⟩ => ?_
    rw [← Category.assoc, Lower.mem_principal] at hq'1
    have h' := Upper.upper X.base hq'1 huq'
    simpa only [Category.assoc] using h'
  · intro h
    exact Locally.here ⟨p, by
      simpa only [Category.id_comp, Category.assoc, unitHom_arrow] using X.mem_unitMap p,
      by simpa only [Category.id_comp] using h⟩

/-- **(16.2)** The trace isomorphism `Sc(D_C(P)) ≅ {u ∈ Up(P) | u satisfies (16.1)}` at every
context `Γ`. The trace is restriction along `η_C`; its inverse is `u ↦ ū`, an internal map
`Up(P) → Up(D_C(P))`, so the isomorphism commutes with substitution. -/
def traceEquiv (Γ : C) :
    {V : Γ ⟶ (Upper.obj X.dcCat).carrier // Upper.IsScott X.dcpo V} ≃
      {u : Γ ⟶ (Upper.obj X.base).carrier // X.compatible.Factors u} where
  toFun V := ⟨V.val ≫ Upper.comap X.unitHom, X.trace_compatible V.property⟩
  invFun u := ⟨u.val ≫ X.traceExt, X.traceExt_isScott u.property⟩
  left_inv V := Subtype.ext (X.scott_eq_traceExt V.property)
  right_inv u := Subtype.ext (X.trace_traceExt u.property)

/-- The trace isomorphism preserves and reflects the order. -/
theorem traceEquiv_relates {Γ : C}
    (V W : {V : Γ ⟶ (Upper.obj X.dcCat).carrier // Upper.IsScott X.dcpo V}) :
    (Upper.obj X.base).relates (X.traceEquiv Γ V).val (X.traceEquiv Γ W).val ↔
      (Upper.obj X.dcCat).relates V.val W.val := by
  constructor
  · intro h
    have h' := X.traceExt_mono h
    change (Upper.obj X.dcCat).relates ((V.val ≫ Upper.comap X.unitHom) ≫ X.traceExt)
      ((W.val ≫ Upper.comap X.unitHom) ≫ X.traceExt) at h'
    rwa [X.scott_eq_traceExt V.property, X.scott_eq_traceExt W.property] at h'
  · intro h
    exact Upper.comap_relates X.unitHom h

/-- The extension commutes with substitution in parameters. -/
theorem traceExt_substitute (e : Δ ⟶ Γ) (u : Γ ⟶ (Upper.obj X.base).carrier) :
    e ≫ (u ≫ X.traceExt) = (e ≫ u) ≫ X.traceExt :=
  (Category.assoc ..).symm

end CoverPresentation

end EffectiveDomainTheory
