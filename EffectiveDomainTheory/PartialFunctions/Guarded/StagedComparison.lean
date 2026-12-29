import EffectiveDomainTheory.PartialFunctions.Guarded.InternalAdmission

/-!
# The comparison `κ : J^st → J^int` (§34.6)

* **`κ`** sends an ideal at the stage `n` to the family of its restrictions,
  `(κ_A)ₙ(I) = (J(rᵢₙ)(I))_{i ≤ n}` (`InverseDiagram.kappa`, `InverseDiagram.mem_kappa_restrict`).
  All entries of its pairing are equal, so it is admitted.
* **`κ` is a monic morphism of monads** (`InverseDiagram.kappaHom`,
  `InverseDiagram.kappa_mono`): the last entry recovers the ideal, principal ideals go to principal
  ideals, and both paths of the square for the multiplication give the union of the lower images.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open IndexedLogic InternalLogic Slice EffectiveTopos.Partiality

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω : C} {ρ : SubobjectRepresentableBy Ω}
variable {S T X : C} {𝒩 : NumeralObject C}

namespace InverseDiagram

variable [MonoidalClosed (InverseDiagram 𝒩 X)] [∀ S : C, MonoidalClosed (Over S)]
variable {P Q : OmegaCat (truthRepresentation X 𝒩 ρ)} {Γ Δ : InverseDiagram 𝒩 X}

/-! ## The operations of ideals at elements -/

section Operations

/-- Existential statements about a generalized element, at elements of the total object. -/
theorem locally_at {A : InverseDiagram 𝒩 X} (R : Subobject (A ⊗ Γ)) (γ : T ⟶ Γ.total) :
    At (existsOn A R) γ ↔ Locally T (fun S e => ∃ a : S ⟶ A.total, Related R a (e ≫ γ)) :=
  at_existsOn R γ

/-- Members of a lower image: `b ∈ Idl(f)(I)` when `b ≤ f(a)` for some `a ∈ I`. -/
theorem memAt_map (f : P ⟶ Q) (I : Γ ⟶ (Ideal.obj P).carrier) (b : T ⟶ Q.carrier.total)
    (γ : T ⟶ Γ.total) : MemAt (I ≫ (Ideal.completionFunctor.map f).arrow) b γ ↔
      b ≫ Q.carrier.stage = γ ≫ Γ.stage ∧ b ≫ Q.carrier.base = γ ≫ Γ.base ∧
        Locally T (fun S e => ∃ a : S ⟶ P.carrier.total, MemAt I a (e ≫ γ) ∧
          Below Q (e ≫ b) (a ≫ f.arrow.arrow)) := by
  -- the generic pair of a possible member and a parameter
  let D := Q.carrier ⊗ Γ
  let R : Subobject (P.carrier ⊗ D) :=
    relPull (Family.changeParam (Ideal.family P) I) (𝟙 _) (snd Q.carrier Γ) ⊓
      (Subobject.pullback (lift (snd P.carrier D ≫ fst Q.carrier Γ)
        (fst P.carrier D ≫ f.arrow))).obj Q.matrix
  have hR : ∀ ⦃S : C⦄ (a : S ⟶ P.carrier.total) (d : S ⟶ D.total)
      (hs : a ≫ P.carrier.stage = d ≫ D.stage) (hb : a ≫ P.carrier.base = d ≫ D.base),
      Related R a d ↔ MemAt I a (d ≫ (snd Q.carrier Γ).arrow) ∧
        Below Q (d ≫ (fst Q.carrier Γ).arrow) (a ≫ f.arrow.arrow) := fun S a d hs hb => by
    rw [related_inf, related_pull, id_arrow, Category.comp_id]
    refine and_congr Iff.rfl ?_
    rw [related_iff_pair hs hb, at_pull, comp_lift_arrow, ← related_iff_pair]
    simp only [comp_arrow]
    rw [← Category.assoc, pair_snd, ← Category.assoc, pair_fst]
  have key : Family.changeParam (Ideal.family Q) (I ≫ (Ideal.completionFunctor.map f).arrow) =
      existsOn P.carrier R := by
    refine eq_of_holds fun E w => ?_
    have hw : w = lift (w ≫ fst _ _) (w ≫ snd _ _) := by
      rw [← comp_lift, lift_fst_snd, Category.comp_id]
    rw [holds_existsOn]
    conv_lhs => rw [hw]
    refine (Family.holds_changeParam _ _ _ _).trans ?_
    rw [← Category.assoc]
    refine (Ideal.mem_lowerImage f _ _).trans ?_
    have h₁ : ∀ ⦃E' : InverseDiagram 𝒩 X⦄ (e : E' ⟶ E) (a : E' ⟶ P.carrier),
        R.Factors (lift a (e ≫ w)) ↔ Ideal.Mem P a (e ≫ (w ≫ snd _ _) ≫ I) ∧
          Q.relates (e ≫ w ≫ fst _ _) (a ≫ f.arrow) := fun E' e a => by
      rw [holds_inf, factors_relPull, Category.comp_id]
      refine and_congr ((Family.holds_changeParam _ _ _ _).trans ?_)
        ((holds_pull _ _ _).trans ?_)
      · simp only [Category.assoc]
      · rw [comp_lift, lift_snd_assoc, lift_fst_assoc, Category.assoc]
    constructor
    · exact fun h => h.map fun E' e ⟨a, ha⟩ => ⟨a, (h₁ e a).mpr ha⟩
    · exact fun h => h.map fun E' e ⟨a, ha⟩ => ⟨a, (h₁ e a).mp ha⟩
  constructor
  · intro h
    refine ⟨h.stage, h.base, ?_⟩
    have k := (at_existsOn R _).mp ((iff_of_eq (congrArg (fun F => At F _) key)).mp
      ((related_iff_pair h.stage h.base).mp h))
    refine k.map fun S e ⟨a, ha⟩ => ⟨a, ?_⟩
    have k' := (hR a _ ha.stage ha.base).mp ha
    rwa [Category.assoc, pair_snd, Category.assoc, pair_fst] at k'
  · rintro ⟨hs, hb, h⟩
    rw [MemAt, related_iff_pair hs hb, key, at_existsOn]
    refine h.map fun S e ⟨a, ha, hab⟩ => ⟨a, ?_⟩
    have h₁ : a ≫ P.carrier.stage = (e ≫ pair b γ hs hb) ≫ D.stage := by
      rw [Category.assoc, pair_stage, ha.stage, Category.assoc, hs]
    have h₂ : a ≫ P.carrier.base = (e ≫ pair b γ hs hb) ≫ D.base := by
      rw [Category.assoc, pair_base, ha.base, Category.assoc, hb]
    rw [hR a _ h₁ h₂, Category.assoc, pair_snd, Category.assoc, pair_fst]
    exact ⟨ha, hab⟩

/-- Members of a principal ideal. -/
theorem memAt_yoneda (c : Γ ⟶ P.carrier) (a : T ⟶ P.carrier.total) (γ : T ⟶ Γ.total) :
    MemAt (c ≫ (Ideal.yoneda P).arrow) a γ ↔ Below P a (γ ≫ c.arrow) := by
  have key : Family.changeParam (Ideal.family P) (c ≫ (Ideal.yoneda P).arrow) =
      relPull P.matrix (𝟙 _) c := by
    refine eq_of_holds fun E w => ?_
    have hw : w = lift (w ≫ fst _ _) (w ≫ snd _ _) := by
      rw [← comp_lift, lift_fst_snd, Category.comp_id]
    rw [hw, factors_relPull, Category.comp_id]
    refine (Family.holds_changeParam _ _ _ _).trans ?_
    rw [← Category.assoc]
    exact Ideal.mem_yoneda P _ _
  rw [MemAt, key, related_pull, id_arrow, Category.comp_id]

/-- Members of a union: `a ∈ ⋃K` when `a ∈ I` for some `I ∈ K`. -/
theorem memAt_flatten (K : Γ ⟶ (Ideal.obj (Ideal.obj P)).carrier) (a : T ⟶ P.carrier.total)
    (γ : T ⟶ Γ.total) : MemAt (K ≫ (Ideal.flatten P).arrow) a γ ↔
      a ≫ P.carrier.stage = γ ≫ Γ.stage ∧ a ≫ P.carrier.base = γ ≫ Γ.base ∧
        Locally T (fun S e => ∃ I : S ⟶ (Ideal.obj P).carrier.total,
          MemAt K I (e ≫ γ) ∧ MemAt (𝟙 _) (e ≫ a) I) := by
  let D := P.carrier ⊗ Γ
  let R : Subobject ((Ideal.obj P).carrier ⊗ D) :=
    relPull (Family.changeParam (Ideal.family (Ideal.obj P)) K) (𝟙 _) (snd P.carrier Γ) ⊓
      (Subobject.pullback (lift (snd _ D ≫ fst P.carrier Γ) (fst _ D))).obj
        (Family.changeParam (Ideal.family P) (𝟙 _))
  have hR : ∀ ⦃S : C⦄ (I : S ⟶ (Ideal.obj P).carrier.total) (d : S ⟶ D.total)
      (hs : I ≫ (Ideal.obj P).carrier.stage = d ≫ D.stage)
      (hb : I ≫ (Ideal.obj P).carrier.base = d ≫ D.base),
      Related R I d ↔ MemAt K I (d ≫ (snd P.carrier Γ).arrow) ∧
        MemAt (𝟙 _) (d ≫ (fst P.carrier Γ).arrow) I := fun S I d hs hb => by
    rw [related_inf, related_pull, id_arrow, Category.comp_id]
    refine and_congr Iff.rfl ?_
    rw [related_iff_pair hs hb, at_pull, comp_lift_arrow, ← related_iff_pair]
    simp only [comp_arrow]
    rw [← Category.assoc, pair_snd, pair_fst]
  have key : Family.changeParam (Ideal.family P) (K ≫ (Ideal.flatten P).arrow) =
      existsOn (Ideal.obj P).carrier R := by
    refine eq_of_holds fun E w => ?_
    have hw : w = lift (w ≫ fst _ _) (w ≫ snd _ _) := by
      rw [← comp_lift, lift_fst_snd, Category.comp_id]
    rw [holds_existsOn]
    conv_lhs => rw [hw]
    refine (Family.holds_changeParam _ _ _ _).trans ?_
    rw [← Category.assoc]
    refine (Ideal.mem_flatten P _ _).trans ?_
    have h₁ : ∀ ⦃E' : InverseDiagram 𝒩 X⦄ (e : E' ⟶ E) (I : E' ⟶ (Ideal.obj P).carrier),
        R.Factors (lift I (e ≫ w)) ↔ Ideal.Mem (Ideal.obj P) I (e ≫ (w ≫ snd _ _) ≫ K) ∧
          Ideal.Mem P (e ≫ w ≫ fst _ _) I := fun E' e I => by
      rw [holds_inf, factors_relPull, Category.comp_id]
      refine and_congr ((Family.holds_changeParam _ _ _ _).trans ?_)
        ((holds_pull _ _ _).trans ?_)
      · simp only [Category.assoc]
      · rw [comp_lift, lift_snd_assoc, lift_fst, Category.assoc]
        refine (Family.holds_changeParam _ _ _ _).trans ?_
        rw [Category.comp_id]
    constructor
    · exact fun h => h.map fun E' e ⟨a, ha⟩ => ⟨a, (h₁ e a).mpr ha⟩
    · exact fun h => h.map fun E' e ⟨a, ha⟩ => ⟨a, (h₁ e a).mp ha⟩
  constructor
  · intro h
    refine ⟨h.stage, h.base, ?_⟩
    have k := (at_existsOn R _).mp ((iff_of_eq (congrArg (fun F => At F _) key)).mp
      ((related_iff_pair h.stage h.base).mp h))
    refine k.map fun S e ⟨I, hI⟩ => ⟨I, ?_⟩
    have k' := (hR I _ hI.stage hI.base).mp hI
    rwa [Category.assoc, pair_snd, Category.assoc, pair_fst] at k'
  · rintro ⟨hs, hb, h⟩
    rw [MemAt, related_iff_pair hs hb, key, at_existsOn]
    refine h.map fun S e ⟨I, hI, ha⟩ => ⟨I, ?_⟩
    have h₁ : I ≫ (Ideal.obj P).carrier.stage = (e ≫ pair a γ hs hb) ≫ D.stage := by
      rw [Category.assoc, pair_stage, hI.stage, Category.assoc, hs]
    have h₂ : I ≫ (Ideal.obj P).carrier.base = (e ≫ pair a γ hs hb) ≫ D.base := by
      rw [Category.assoc, pair_base, hI.base, Category.assoc, hb]
    rw [hR I _ h₁ h₂, Category.assoc, pair_snd, Category.assoc, pair_fst]
    exact ⟨hI, ha⟩

end Operations

/-! ## The comparison -/

section Kappa

variable (σ : Subobject Ω)

/-- The inclusions `J(Pₙ) ⊆ Idl(Pₙ)`. -/
def stagedInclusion (P : OmegaCat (truthRepresentation X 𝒩 ρ)) :
    family (stagedIdeals σ P).carrier ⟶ (Ideal.obj (fibres P)).carrier :=
  (idealDiagramIso σ P).inv ≫ ((JSigma ρ σ (𝒩.N ⊗ X)).locus (fibres P)).arrow

variable {σ}

theorem mem_stagedInclusion {W : Over (𝒩.N ⊗ X)} (a : W ⟶ family P.carrier)
    (I : W ⟶ family (stagedIdeals σ P).carrier) :
    Ideal.Mem (fibres P) a (I ≫ stagedInclusion σ P) ↔ InIdeal (σ := σ) a.left I.left := by
  have e : (I ≫ (idealDiagramIso σ P).inv).left = I.left := by
    rw [Over.comp_left, idealDiagramIso_inv_left]
    exact Category.comp_id _
  rw [← e, stagedInclusion, ← Category.assoc]
  exact (inIdeal_iff a (I ≫ (idealDiagramIso σ P).inv)).symm

/-- The restrictions of an ideal at the stage `n` satisfy `Idl(rⱼᵢ)(Iᵢ) ⊆ Iⱼ`. -/
theorem restrictsIdeals_staged (P : OmegaCat (truthRepresentation X 𝒩 ρ)) :
    RestrictsIdeals (stagedInclusion σ P) := by
  intro W W' c a I a' I' ha hI h
  have hm : ∀ {V : Over (𝒩.N ⊗ X)} (b : V ⟶ family P.carrier)
      (K : V ⟶ family (stagedIdeals σ P).carrier),
      (Family.changeParam (Ideal.family (fibres P)) (stagedInclusion σ P)).Factors (lift b K) ↔
        InIdeal (σ := σ) b.left K.left := fun b K =>
    (Family.holds_changeParam _ _ _ _).trans (mem_stagedInclusion b K)
  refine (hm a' I').mpr ?_
  have h' := (hm a I).mp h
  have hI' := (idealDiagram_res _ _ _).mp hI
  have k := hI'.sub (𝟙 _) (c ≫ a.left) a'.left (by
    rw [Category.id_comp]
    exact h'.comp c) (by rw [Category.id_comp]; exact ha)
  rwa [Category.id_comp] at k

/-- The ideals of the topos of trees given by ideals of the stages. -/
def kappaIdeal (σ : Subobject Ω) (P : OmegaCat (truthRepresentation X 𝒩 ρ)) :
    (stagedIdeals σ P).carrier ⟶ (Ideal.obj P).carrier :=
  (idealsEquiv P (stagedIdeals σ P).carrier).symm ⟨stagedInclusion σ P, restrictsIdeals_staged P⟩

theorem stageIdeals_kappa : stageIdeals (kappaIdeal σ P) = stagedInclusion σ P :=
  congrArg Subtype.val ((idealsEquiv P (stagedIdeals σ P).carrier).apply_symm_apply
    ⟨stagedInclusion σ P, restrictsIdeals_staged P⟩)

/-- **The last entry of `κ(I)` is `I`.** -/
theorem memAt_kappa (a : T ⟶ P.carrier.total) (I : T ⟶ (stagedIdeals σ P).carrier.total) :
    MemAt (kappaIdeal σ P) a I ↔ InIdeal (σ := σ) a I := by
  have key : ∀ (hs : a ≫ P.carrier.stage = I ≫ (stagedIdeals σ P).carrier.stage)
      (hb : a ≫ P.carrier.base = I ≫ (stagedIdeals σ P).carrier.base),
      MemAt (kappaIdeal σ P) a I ↔ InIdeal (σ := σ) a I := fun hs hb => by
    let I' := asFamily (A := (stagedIdeals σ P).carrier) I _ rfl
    obtain ⟨a', ha'⟩ := exists_family (A := P.carrier) a I' hs hb
    have k := mem_stageIdeals (kappaIdeal σ P) a' I'
    rw [stageIdeals_kappa, mem_stagedInclusion, ha'] at k
    exact k.symm
  exact ⟨fun h => (key h.stage h.base).mp h, fun h => (key h.stage h.base).mpr h⟩

/-- **`(κ_A)ₙ(I) = (J(rᵢₙ)(I))_{i ≤ n}`**: the entry at a stage `m` below that of `I` is the lower
image of `I` under restriction to `m`. -/
theorem mem_kappa_restrict {I I' : T ⟶ (stagedIdeals σ P).carrier.total} {m : T ⟶ 𝒩.N}
    (h : (stagedIdeals σ P).carrier.Res I m I') (b : T ⟶ P.carrier.total) :
    MemAt (kappaIdeal σ P) b I' ↔ Locally T (fun U d => ∃ a a' : U ⟶ P.carrier.total,
      InIdeal (σ := σ) a (d ≫ I) ∧ P.carrier.Res a (d ≫ m) a' ∧ Below P (d ≫ b) a') :=
  (memAt_kappa b I').trans (inIdeal_restriction σ P h b)

/-- **Every entry of the pairing of `κ(I)` is `χ_I(u r₀ₙ)`**, so `κ(I)` is admitted. -/
theorem kappa_admitted (P : OmegaCat (truthRepresentation X 𝒩 ρ)) :
    ((internalSubmonad X 𝒩 ρ σ).locus P).Factors (kappaIdeal σ P) := by
  refine (admitted_iff _).mpr ⟨?_, fun T I u => ⟨StagePairing.initial, fun h => ?_⟩⟩
  · rw [stageIdeals_kappa, stagedInclusion, ← Category.assoc]
    exact Subobject.factors_comp_arrow _
  · refine h.bind fun S e ⟨b, hb, hu⟩ => ?_
    have hr := (res_zeroPoint I).comp e
    refine ((mem_kappa_restrict hr b).mp hb).map fun U d ⟨a, a', ha, haa', hba⟩ => ⟨a, ?_, ?_⟩
    · rw [memAt_kappa, Category.assoc]
      exact ha
    · have ea : a' = a ≫ P.carrier.zeroPoint := by
        refine haa'.unique ?_
        rw [𝒩.comp_zeroAt, 𝒩.comp_zeroAt]
        exact res_zeroPoint a
      rw [← ea]
      exact (hu.comp d).upper hba

/-- **The comparison** `κ_P : J^st P → J^int P`. -/
def kappa (σ : Subobject Ω) (P : OmegaCat (truthRepresentation X 𝒩 ρ)) :
    stagedIdeals σ P ⟶ (internalSubmonad X 𝒩 ρ σ).obj P :=
  OmegaFunctor.ofArrow (P := stagedIdeals σ P) (Q := (internalSubmonad X 𝒩 ρ σ).obj P)
    ((internalSubmonad X 𝒩 ρ σ).restrict (kappaIdeal σ P) (kappa_admitted P))
    fun D I K h => by
      rw [OmegaCat.induced_relates, Category.assoc, Category.assoc, IdealSubmonad.restrict_arrow,
        Ideal.relates_iff]
      intro E e a ha
      rw [← Category.assoc, mem_iff_memAt, memAt_kappa] at ha ⊢
      have k := (below_stagedIdeals.mp ((below_iff I K).mp h)).2.2 e.arrow a.arrow
      exact k ha

@[reassoc] theorem kappa_incl : (kappa σ P).arrow ≫
    ((internalSubmonad X 𝒩 ρ σ).locus P).arrow = kappaIdeal σ P :=
  IdealSubmonad.restrict_arrow _ _ (kappa_admitted P)

instance kappa_mono : Mono (kappa σ P).arrow where
  right_cancellation {D} I K h := by
    have h' : I ≫ kappaIdeal σ P = K ≫ kappaIdeal σ P := by
      rw [← kappa_incl, ← Category.assoc, h, Category.assoc]
    refine InverseDiagram.hom_ext (ideal_ext (σ := σ) (P := P) ?_ ?_ fun S e a => ?_)
    · exact I.stage.trans K.stage.symm
    · exact I.base.trans K.base.symm
    · rw [← memAt_kappa, ← memAt_kappa, ← memAt_comp, ← memAt_comp, h']

/-! ## The morphism of monads -/

theorem internal_ext {D : InverseDiagram 𝒩 X} {I K : D ⟶ ((internalSubmonad X 𝒩 ρ σ).obj P).carrier}
    (h : ∀ ⦃T : C⦄ (a : T ⟶ P.carrier.total) (d : T ⟶ D.total),
      MemAt (I ≫ ((internalSubmonad X 𝒩 ρ σ).locus P).arrow) a d ↔
        MemAt (K ≫ ((internalSubmonad X 𝒩 ρ σ).locus P).arrow) a d) : I = K :=
  (cancel_mono ((internalSubmonad X 𝒩 ρ σ).locus P).arrow).mp (ideal_hom_ext h)

theorem internal_map_incl (f : P ⟶ Q) : ((internalSubmonad X 𝒩 ρ σ).map f).arrow ≫
    ((internalSubmonad X 𝒩 ρ σ).locus Q).arrow =
      ((internalSubmonad X 𝒩 ρ σ).locus P).arrow ≫ (Ideal.completionFunctor.map f).arrow :=
  congrArg OmegaFunctor.arrow ((internalSubmonad X 𝒩 ρ σ).map_incl f)

theorem kappa_natural (f : P ⟶ Q) : (stagedMonad ρ X 𝒩 σ).map f ≫ kappa σ Q =
    kappa σ P ≫ (internalSubmonad X 𝒩 ρ σ).map f := by
  refine OmegaFunctor.ext (internal_ext fun T b I => ?_)
  change MemAt ((((stagedMonad ρ X 𝒩 σ).map f).arrow ≫ (kappa σ Q).arrow) ≫ _) b I ↔
    MemAt (((kappa σ P).arrow ≫ ((internalSubmonad X 𝒩 ρ σ).map f).arrow) ≫ _) b I
  rw [Category.assoc, kappa_incl, Category.assoc, internal_map_incl, kappa_incl_assoc, memAt_comp,
    memAt_kappa, stagedMonad_map, inIdeal_map, memAt_map]
  simp only [memAt_kappa]
  constructor
  · intro h
    obtain ⟨S, e, he, a, ha, hab⟩ := id h
    refine ⟨?_, ?_, h⟩
    · rw [← cancel_epi e, ← Category.assoc, hab.stage, stage_comp, ha.stage, Category.assoc]
      rfl
    · rw [← cancel_epi e, ← Category.assoc, hab.base, base_comp, ha.base, Category.assoc]
      rfl
  · exact fun h => h.2.2

theorem kappa_unit : (stagedMonad ρ X 𝒩 σ).η.app P ≫ kappa σ P =
    (internalSubmonad X 𝒩 ρ σ).unit P := by
  refine OmegaFunctor.ext (internal_ext fun T b a => ?_)
  have e : ((internalSubmonad X 𝒩 ρ σ).unit P).arrow ≫ ((internalSubmonad X 𝒩 ρ σ).locus P).arrow =
      (Ideal.yoneda P).arrow := congrArg OmegaFunctor.arrow ((internalSubmonad X 𝒩 ρ σ).unit_incl P)
  change MemAt ((((stagedMonad ρ X 𝒩 σ).η.app P).arrow ≫ (kappa σ P).arrow) ≫ _) b a ↔ _
  rw [Category.assoc, kappa_incl, e, memAt_comp, memAt_kappa, stagedMonad_unit, inIdeal_unit]
  have k := memAt_yoneda (𝟙 P.carrier) b a
  rw [Category.id_comp, id_arrow, Category.comp_id] at k
  exact k.symm

/-- **Both paths give `⋃_{I ∈ K} J(rᵢₙ)(I)`.** -/
theorem kappa_mult : (stagedMonad ρ X 𝒩 σ).μ.app P ≫ kappa σ P =
    ((stagedMonad ρ X 𝒩 σ).map (kappa σ P) ≫ kappa σ ((internalSubmonad X 𝒩 ρ σ).obj P)) ≫
      (internalSubmonad X 𝒩 ρ σ).mult P := by
  rw [kappa_natural]
  refine OmegaFunctor.ext (internal_ext fun T b K => ?_)
  let D := internalSubmonad X 𝒩 ρ σ
  have e₁ : (D.mult P).arrow ≫ (D.locus P).arrow = (D.locus (D.obj P)).arrow ≫
      (Ideal.completionFunctor.map (D.incl P)).arrow ≫ (Ideal.flatten P).arrow :=
    congrArg OmegaFunctor.arrow (D.mult_incl P)
  change MemAt ((((stagedMonad ρ X 𝒩 σ).μ.app P).arrow ≫ (kappa σ P).arrow) ≫ _) b K ↔
    MemAt ((((kappa σ (stagedIdeals σ P)).arrow ≫ (D.map (kappa σ P)).arrow) ≫
      (D.mult P).arrow) ≫ (D.locus P).arrow) b K
  have e₂ : (((kappa σ (stagedIdeals σ P)).arrow ≫ (D.map (kappa σ P)).arrow) ≫
      (D.mult P).arrow) ≫ (D.locus P).arrow = (kappaIdeal σ (stagedIdeals σ P) ≫
        (Ideal.completionFunctor.map (kappa σ P ≫ D.incl P)).arrow) ≫ (Ideal.flatten P).arrow := by
    rw [Category.assoc, e₁, Category.assoc, ← Category.assoc (D.map (kappa σ P)).arrow,
      internal_map_incl, Category.assoc, kappa_incl_assoc, Functor.map_comp]
    simp only [OmegaFunctor.arrow_comp, Category.assoc]
  rw [Category.assoc, kappa_incl, e₂, memAt_comp, memAt_kappa, stagedMonad_mult, inIdeal_mult,
    memAt_flatten]
  have hm : ∀ ⦃S : C⦄ (I : S ⟶ (Ideal.obj P).carrier.total) (K : S ⟶ _),
      MemAt (kappaIdeal σ (stagedIdeals σ P) ≫
        (Ideal.completionFunctor.map (kappa σ P ≫ D.incl P)).arrow) I K ↔ _ :=
    fun S I K => memAt_map (kappa σ P ≫ D.incl P) (kappaIdeal σ (stagedIdeals σ P)) I K
  have hk : (kappa σ P ≫ D.incl P).arrow = kappaIdeal σ P := kappa_incl
  constructor
  · intro h
    obtain ⟨S, e, he, I, hI, hb⟩ := id h
    have hs : b ≫ P.carrier.stage = K ≫ (stagedIdeals σ (stagedIdeals σ P)).carrier.stage := by
      rw [← cancel_epi e, ← Category.assoc, hb.stage]
      exact hI.stage.trans (Category.assoc _ _ _)
    have hbs : b ≫ P.carrier.base = K ≫ (stagedIdeals σ (stagedIdeals σ P)).carrier.base := by
      rw [← cancel_epi e, ← Category.assoc, hb.base]
      exact hI.base.trans (Category.assoc _ _ _)
    refine ⟨hs, hbs, h.map fun S e ⟨I, hI, hb⟩ => ⟨I ≫ (kappaIdeal σ P).arrow, ?_, ?_⟩⟩
    · refine (hm _ _).mpr ⟨?_, ?_, Locally.here ⟨I, ?_, ?_⟩⟩
      · rw [stage_comp]; exact hI.stage
      · rw [base_comp]; exact hI.base
      · rw [Category.id_comp, memAt_kappa]; exact hI
      · rw [Category.id_comp, hk]; exact below_refl _ _
    · rw [← memAt_comp, Category.comp_id, memAt_kappa]
      exact hb
  · rintro ⟨-, -, h⟩
    refine h.bind fun S e ⟨J, hJ, hb⟩ => ?_
    refine ((hm _ _).mp hJ).2.2.map fun S' e' ⟨I, hI, hle⟩ => ⟨I, ?_, ?_⟩
    · rw [memAt_kappa] at hI
      simpa only [Category.assoc] using hI
    · rw [hk] at hle
      -- the inclusion order of ideals
      have k : MemAt (𝟙 _) (e' ≫ e ≫ b) (I ≫ (kappaIdeal σ P).arrow) := by
        let W : Over (𝒩.N ⊗ X) := Over.mk ((e' ≫ J) ≫ lift (Ideal.obj P).carrier.stage
          (Ideal.obj P).carrier.base)
        let j := asFamily (A := (Ideal.obj P).carrier) (e' ≫ J) _ rfl
        obtain ⟨i, hi⟩ := exists_family (A := (Ideal.obj P).carrier) (W := W)
          (I ≫ (kappaIdeal σ P).arrow) j hle.stage.symm hle.base.symm
        have hb' := hb.comp e'
        obtain ⟨c, hc⟩ := exists_family (A := P.carrier) (W := W) (e' ≫ e ≫ b) j hb'.stage hb'.base
        have h₁ : (Ideal.obj P).relates (extension j) (extension i) :=
          (related_extension _ j i).mpr (by rw [hi]; exact hle)
        have h₂ : Ideal.Mem P (extension c) (extension j) := by
          have := (related_extension (Family.changeParam (Ideal.family P) (𝟙 _)) c j).mpr (by
            rw [hc]; exact hb')
          have k := (Family.holds_changeParam _ _ _ _).mp this
          rwa [Category.comp_id] at k
        have h₃ := Ideal.mem_mono h₁ h₂
        have h₄ := (related_extension (Family.changeParam (Ideal.family P) (𝟙 _)) c i).mp
          ((Family.holds_changeParam _ _ _ _).mpr (by rw [Category.comp_id]; exact h₃))
        rwa [hc, hi] at h₄
      rw [← memAt_comp, Category.comp_id, memAt_kappa] at k
      simpa only [Category.assoc] using k

variable (ρ X 𝒩 σ) in
/-- **`κ : J^st → J^int` is a morphism of monads**, with monic components
(`InverseDiagram.kappa_mono`). -/
def kappaHom : MonadHom (stagedMonad ρ X 𝒩 σ) (internalSubmonad X 𝒩 ρ σ).monad where
  app P := kappa σ P
  naturality _ _ f := kappa_natural f
  app_η P := kappa_unit
  app_μ P := kappa_mult

end Kappa

end InverseDiagram

end EffectiveDomainTheory
