import EffectiveDomainTheory.DomainTheory.CompactAlgebras
import EffectiveDomainTheory.DomainTheory.RoundedPoints
import EffectiveDomainTheory.PartialFunctions.Guarded.AdmittedPrefixes

/-!
# The algebra of finite prefixes and its compact part (Lemma 36.8)

For an algebra `X` of a submonad of the ideal monad, a selected ideal of `Σ_n C_n X` lies in one
stage and has an entrywise supremum there. So `Σ_n C_n X` is an algebra
(`NumeralObject.prefixAlgebra`), whose structure map is the family of the suprema of the `C_n X`
(`NumeralObject.entry_prefixSup_le`).

Let `X` be an algebraic algebra of `J_Σ` whose compact part `K(X)` has an enumeration, decidable
order and a least element. The comparison `C_n (J K) ≅ J (C_n K)` is an order isomorphism between
algebras, so it preserves all admitted suprema. Consequently

  `K(C_n X) ≅ C_n K(X)`        (`NumeralObject.compactPrefixesIso`),

where a prefix of compact elements is sent to itself
(`NumeralObject.compactPrefixesIso_inclusion`).
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality IndexedLogic InternalLogic OmegaFunctor

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}
variable {S T Γ : C}

namespace NumeralObject

variable {𝒩 : NumeralObject C}

/-! ## `C_n` as a functor -/

section Functor

variable {P Q R : OmegaCat ρ}

theorem mapPrefixArrow_comp (f : P ⟶ Q) (g : Q ⟶ R) :
    𝒩.mapPrefixArrow (f ≫ g) = 𝒩.mapPrefixArrow f ≫ 𝒩.mapPrefixArrow g := by
  refine prefix_ext (by rw [Category.assoc, mapPrefixArrow_len, mapPrefixArrow_len,
    mapPrefixArrow_len]) fun S e i _ => ?_
  rw [← Category.assoc e, entry_mapPrefix, entry_mapPrefix, entry_mapPrefix, Category.assoc]
  rfl

theorem mapPrefixArrow_id : 𝒩.mapPrefixArrow (𝟙 P) = 𝟙 (𝒩.Prefix P) := by
  refine prefix_ext (by rw [mapPrefixArrow_len, Category.id_comp]) fun S e i _ => ?_
  rw [entry_mapPrefix, Category.comp_id]
  exact Category.comp_id _

theorem mapPrefix_comp (f : P ⟶ Q) (g : Q ⟶ R) :
    𝒩.mapPrefix (f ≫ g) = 𝒩.mapPrefix f ≫ 𝒩.mapPrefix g :=
  OmegaFunctor.ext (mapPrefixArrow_comp f g)

theorem mapPrefix_id : 𝒩.mapPrefix (𝟙 P) = 𝟙 (𝒩.prefixOrder P) :=
  OmegaFunctor.ext mapPrefixArrow_id

variable (𝒩) in
/-- `C_n` of an isomorphism. -/
@[simps] def mapPrefixIso (φ : P ≅ Q) : 𝒩.prefixOrder P ≅ 𝒩.prefixOrder Q where
  hom := 𝒩.mapPrefix φ.hom
  inv := 𝒩.mapPrefix φ.inv
  hom_inv_id := by rw [← mapPrefix_comp, φ.hom_inv_id, mapPrefix_id]
  inv_hom_id := by rw [← mapPrefix_comp, φ.inv_hom_id, mapPrefix_id]

end Functor

/-! ## Entrywise suprema -/

section Algebra

variable {D : IdealSubmonad ρ} (X : D.Algebra)

variable (𝒩) in
/-- The entry `w_i`, monotone in the prefix `w`. -/
def entryMap (P : OmegaCat ρ) : (𝒩.prefixOrder P).product (OmegaCat.discrete ρ 𝒩.N) ⟶ P :=
  OmegaFunctor.ofArrow (entry (fst (𝒩.Prefix P) 𝒩.N) (snd (𝒩.Prefix P) 𝒩.N)) fun T x y h => by
    obtain ⟨h₁, h₂⟩ := (OmegaCat.product_relates _ _).mp h
    rw [OmegaCat.discrete_relates] at h₂
    have k := ((𝒩.prefixOrder_relates P _ _).mp h₁).2 (𝟙 T) (x ≫ snd _ _)
    rw [Category.id_comp, Category.id_comp] at k
    rw [comp_entry, comp_entry]
    refine P.trans k ?_
    exact (iff_of_eq (congrArg (P.relates _) (congrArg (entry _) h₂))).mp (P.refl _)

/-- The supremum of the entries at `i` of a selected ideal of prefixes. -/
def entrySup : (D.obj (𝒩.prefixOrder X.A)).carrier ⊗ 𝒩.N ⟶ X.A.carrier :=
  D.sliceArrow (𝒩.prefixOrder X.A) 𝒩.N ≫ (D.map (𝒩.entryMap X.A)).arrow ≫ X.a.arrow

theorem entrySup_le (I : T ⟶ (D.obj (𝒩.prefixOrder X.A)).carrier) (i : T ⟶ 𝒩.N)
    (z : T ⟶ X.A.carrier) : X.A.relates (lift I i ≫ entrySup X) z ↔
      ∀ ⦃S : C⦄ (e : S ⟶ T) (w : S ⟶ 𝒩.Prefix X.A), D.Mem (𝒩.prefixOrder X.A) w (e ≫ I) →
        X.A.relates (entry w (e ≫ i)) (e ≫ z) := by
  have h := D.push_sup_le X (𝒩.entryMap X.A) (lift I i ≫ D.sliceArrow (𝒩.prefixOrder X.A) 𝒩.N) z
  have he : ∀ ⦃S : C⦄ (e : S ⟶ T), e ≫ lift I i ≫ D.sliceArrow (𝒩.prefixOrder X.A) 𝒩.N =
      lift (e ≫ I) (e ≫ i) ≫ D.sliceArrow (𝒩.prefixOrder X.A) 𝒩.N := fun S e => by
    rw [← Category.assoc, comp_lift]
  refine Iff.trans (iff_of_eq (congrArg (X.A.relates · z) (Category.assoc _ _ _).symm))
    (h.trans ⟨fun h S e w hw => ?_, fun h S e p hp => ?_⟩)
  · have k := h e (lift w (e ≫ i)) (by
      rw [he, D.mem_sliceArrow]
      exact ⟨(iff_of_eq (congrArg (D.Mem _ · _) (lift_fst w (e ≫ i)))).mpr hw, lift_snd _ _⟩)
    have k' : lift w (e ≫ i) ≫ (𝒩.entryMap X.A).arrow = entry w (e ≫ i) :=
      (comp_entry _ _ _).trans (congrArg₂ entry (lift_fst _ _) (lift_snd _ _))
    exact (iff_of_eq (congrArg (X.A.relates · _) k')).mp k
  · rw [he, D.mem_sliceArrow] at hp
    have k := h e _ hp.1
    have k' : p ≫ (𝒩.entryMap X.A).arrow = entry (p ≫ fst (𝒩.Prefix X.A) 𝒩.N) (e ≫ i) :=
      (comp_entry _ _ _).trans (congrArg (entry _) hp.2)
    exact (iff_of_eq (congrArg (X.A.relates · _) k')).mpr k

/-- The entrywise suprema of a selected ideal of prefixes form a prefix of the same length. -/
theorem exists_prefixSup : ∃ a : (D.obj (𝒩.prefixOrder X.A)).carrier ⟶ 𝒩.Prefix X.A,
    a ≫ 𝒩.len X.A = (D.locus (𝒩.prefixOrder X.A)).arrow ≫ idealLen 𝒩 X.A ∧
      ∀ ⦃T : C⦄ (I : T ⟶ (D.obj (𝒩.prefixOrder X.A)).carrier) (i : T ⟶ 𝒩.N) (z : T ⟶ X.A.carrier),
        X.A.relates (entry (I ≫ a) i) z ↔
          ∀ ⦃S : C⦄ (e : S ⟶ T) (w : S ⟶ 𝒩.Prefix X.A), D.Mem (𝒩.prefixOrder X.A) w (e ≫ I) →
            X.A.relates (entry w (e ≫ i)) (e ≫ z) := by
  have hf : ∀ {T : C} (I : T ⟶ (D.obj (𝒩.prefixOrder X.A)).carrier) (i : T ⟶ 𝒩.N),
      lift i I ≫ lift (snd _ _) (fst _ _) ≫ entrySup X = lift I i ≫ entrySup X := fun I i => by
    rw [← Category.assoc, comp_lift, lift_fst, lift_snd]
  obtain ⟨a, hl, he⟩ := exists_prefix ((D.locus (𝒩.prefixOrder X.A)).arrow ≫ idealLen 𝒩 X.A)
    (lift (snd _ _) (fst _ _) ≫ entrySup X) (fun T I i j hij _ => by
      rw [hf, hf, entrySup_le]
      intro S e w hw
      refine X.A.trans (entry_mono w (𝒩.le_precomp hij e)) ?_
      exact (entrySup_le X I j _).mp (X.A.refl _) e w hw)
  refine ⟨a, hl, fun T I i z => ?_⟩
  have k := entry_min (I ≫ a) i
  rw [Category.assoc, hl] at k
  rw [← k, he I _ (𝒩.min_le_right ρ _ _), hf, entrySup_le]
  refine forall_congr' fun S => forall_congr' fun e => forall_congr' fun w =>
    imp_congr_right fun hw => iff_of_eq (congrArg (X.A.relates · _) ?_)
  have hl' : w ≫ 𝒩.len X.A = e ≫ I ≫ (D.locus (𝒩.prefixOrder X.A)).arrow ≫ idealLen 𝒩 X.A := by
    have k := len_of_mem (J := (e ≫ I) ≫ (D.locus (𝒩.prefixOrder X.A)).arrow) hw
    simpa only [Category.assoc] using k
  have k' := entry_min w (e ≫ i)
  rw [hl', ← comp_lift, Category.assoc] at k'
  exact k'

/-- **The supremum of a selected ideal of prefixes**, computed entrywise. -/
def prefixSupArrow : (D.obj (𝒩.prefixOrder X.A)).carrier ⟶ 𝒩.Prefix X.A :=
  (exists_prefixSup X).choose

theorem prefixSup_len : prefixSupArrow (𝒩 := 𝒩) X ≫ 𝒩.len X.A =
    (D.locus (𝒩.prefixOrder X.A)).arrow ≫ idealLen 𝒩 X.A := (exists_prefixSup X).choose_spec.1

/-- **`(⋁ I)_i = ⋁ {w_i | w ∈ I}`.** -/
theorem entry_prefixSup_le (I : T ⟶ (D.obj (𝒩.prefixOrder X.A)).carrier) (i : T ⟶ 𝒩.N)
    (z : T ⟶ X.A.carrier) : X.A.relates (entry (I ≫ prefixSupArrow X) i) z ↔
      ∀ ⦃S : C⦄ (e : S ⟶ T) (w : S ⟶ 𝒩.Prefix X.A), D.Mem (𝒩.prefixOrder X.A) w (e ≫ I) →
        X.A.relates (entry w (e ≫ i)) (e ≫ z) := (exists_prefixSup X).choose_spec.2 I i z

theorem prefixSup_le_iff (I : T ⟶ (D.obj (𝒩.prefixOrder X.A)).carrier) (z : T ⟶ 𝒩.Prefix X.A) :
    (𝒩.prefixOrder X.A).relates (I ≫ prefixSupArrow X) z ↔
      ∀ ⦃S : C⦄ (e : S ⟶ T) (w : S ⟶ 𝒩.Prefix X.A), D.Mem (𝒩.prefixOrder X.A) w (e ≫ I) →
        (𝒩.prefixOrder X.A).relates w (e ≫ z) := by
  have hlen : ∀ ⦃S : C⦄ (e : S ⟶ T) (w : S ⟶ 𝒩.Prefix X.A), D.Mem (𝒩.prefixOrder X.A) w (e ≫ I) →
      w ≫ 𝒩.len X.A = e ≫ (I ≫ prefixSupArrow X) ≫ 𝒩.len X.A := fun S e w hw => by
    have k := len_of_mem (J := (e ≫ I) ≫ (D.locus (𝒩.prefixOrder X.A)).arrow) hw
    rw [k, Category.assoc I, prefixSup_len]
    simp only [Category.assoc]
  constructor
  · intro h S e w hw
    have h := (𝒩.prefixOrder_relates _ _ _).mp h
    refine (𝒩.prefixOrder_relates _ _ _).mpr ⟨(hlen e w hw).trans (by rw [h.1, Category.assoc]),
      fun V d i => ?_⟩
    have k := (entry_prefixSup_le X ((d ≫ e) ≫ I) i (entry ((d ≫ e) ≫ z) i)).mp (by
      have k := h.2 (d ≫ e) i
      rwa [← Category.assoc] at k) (𝟙 V) (d ≫ w) (by
        have k := D.mem_reindex hw d
        rwa [Category.id_comp, Category.assoc])
    rwa [Category.id_comp, Category.id_comp, Category.assoc] at k
  · intro h
    refine (𝒩.prefixOrder_relates _ _ _).mpr ⟨?_, fun S e i => ?_⟩
    · obtain ⟨S, e, he, w, hw⟩ := Ideal.inhabited _ (I ≫ (D.locus (𝒩.prefixOrder X.A)).arrow)
      have := he
      have hw : D.Mem (𝒩.prefixOrder X.A) w (e ≫ I) :=
        (iff_of_eq (congrArg (Ideal.Mem _ w) (Category.assoc _ _ _))).mpr hw
      refine (cancel_epi e).mp ?_
      rw [← hlen e w hw, ((𝒩.prefixOrder_relates _ _ _).mp (h e w hw)).1, Category.assoc]
    · rw [← Category.assoc, entry_prefixSup_le]
      intro V d w hw
      have k := ((𝒩.prefixOrder_relates _ _ _).mp (h (d ≫ e) w (by rwa [Category.assoc]))).2
        (𝟙 V) (d ≫ i)
      rwa [Category.id_comp, Category.id_comp, Category.assoc, ← comp_entry] at k

variable (𝒩) in
/-- The supremum as a monotone map. -/
def prefixSup : D.obj (𝒩.prefixOrder X.A) ⟶ 𝒩.prefixOrder X.A :=
  OmegaFunctor.ofArrow (prefixSupArrow X) fun _ I J h => (prefixSup_le_iff X I _).mpr
    fun _ e w hw => ((prefixSup_le_iff X J _).mp ((𝒩.prefixOrder X.A).refl _)) e w
      (D.mem_mono ((D.obj _).reindex e h) hw)

variable (𝒩) in
/-- **The algebra `Σ_n C_n X`** with the entrywise suprema of the stages. -/
def prefixAlgebra : D.Algebra :=
  D.algebraOfSup (𝒩.prefixSup X) (prefixOrder_separated (D.algebra_separated X))
    ((isAdjoint_iff ..).mpr fun T I z => (prefixSup_le_iff X I z).trans (by
      rw [D.relates_iff]
      refine forall_congr' fun S => forall_congr' fun e => forall_congr' fun w =>
        imp_congr_right fun _ => ?_
      rw [← Category.assoc, D.mem_unit]))

@[simp] theorem prefixAlgebra_A : (𝒩.prefixAlgebra X).A = 𝒩.prefixOrder X.A := rfl

end Algebra

/-! ## The compact part -/

section Compacts

variable (hM : ModelPrinciples ρ σ 𝒩)

/-- `Φ(↓x₀, …, ↓x_n) = ↓(x₀, …, x_n)`. -/
theorem mapPrefix_unit_admittedPrefix {K : OmegaCat ρ} (hK : 𝒩.IsFiniteData K)
    {b : 𝟙_ C ⟶ K.carrier} (hb : ∀ ⦃T : C⦄ (a : T ⟶ K.carrier), K.relates (toUnit T ≫ b) a) :
    𝒩.mapPrefix ((Admitted.submonad ρ σ).unit K) ≫ 𝒩.admittedPrefix hM hK hb =
      (Admitted.submonad ρ σ).unit (𝒩.prefixOrder K) := by
  refine OmegaFunctor.ext ((Admitted.submonad ρ σ).ext fun T x g => ?_)
  refine Iff.trans ?_ ((Admitted.submonad ρ σ).mem_unit (𝒩.prefixOrder K) g x).symm
  refine Iff.trans (iff_of_eq (congrArg ((Admitted.submonad ρ σ).Mem _ g)
    (Category.assoc _ _ _).symm)) ((mem_admittedPrefix hM hK hb g _).trans ?_)
  refine Iff.trans ?_ (𝒩.prefixOrder_relates K g x).symm
  refine and_congr (iff_of_eq (congrArg (_ = ·) ?_))
    (forall_congr' fun S => forall_congr' fun e => forall_congr' fun i => ?_)
  · exact (Category.assoc _ _ _).trans (congrArg (x ≫ ·) (mapPrefixArrow_len _))
  · refine Iff.trans (iff_of_eq (congrArg ((Admitted.submonad ρ σ).Mem K _) ?_))
      ((Admitted.submonad ρ σ).mem_unit K (entry (e ≫ g) i) (entry (e ≫ x) i))
    exact (congrArg (entry · i) (Category.assoc _ _ _).symm).trans (entry_mapPrefix _ (e ≫ x) i)

variable {X : (Admitted.submonad ρ σ).Algebra} {t : X.A ⟶ (Admitted.submonad ρ σ).obj X.A}
  (ht : IsAdjoint t X.a) (hX : (Admitted.submonad ρ σ).IsAlgebraic X)
  (hK : 𝒩.IsFiniteData ((Admitted.submonad ρ σ).compacts X t))

/-- The canonical comparison `J K(X) ≅ X`. -/
def comparisonIso : (Admitted.submonad ρ σ).obj ((Admitted.submonad ρ σ).compacts X t) ≅ X.A :=
  have := ((Admitted.submonad ρ σ).isAlgebraic_iff_isIso X ht).mp hX
  asIso ((Admitted.submonad ρ σ).compactJoin X t)

theorem comparisonIso_hom :
    (comparisonIso ht hX).hom = (Admitted.submonad ρ σ).compactJoin X t := rfl

/-- **`J (C_n K(X)) ≅ C_n X`, an isomorphism of algebras**: an order isomorphism between algebras
preserves all admitted suprema. -/
def freePrefixesIso : (Admitted.submonad ρ σ).monad.free.obj
      (𝒩.prefixOrder ((Admitted.submonad ρ σ).compacts X t)) ≅ 𝒩.prefixAlgebra X :=
  (Admitted.submonad ρ σ).algebraIsoOfIso
    (Y := 𝒩.prefixAlgebra X) ((admittedPrefixesIso hM hK hK.pointed.choose_spec).symm ≪≫
      𝒩.mapPrefixIso (comparisonIso ht hX))

/-- On principal ideals the comparison is the inclusion of the prefixes of compact elements. -/
theorem unit_freePrefixesIso :
    (Admitted.submonad ρ σ).unit (𝒩.prefixOrder ((Admitted.submonad ρ σ).compacts X t)) ≫
      (freePrefixesIso hM ht hX hK).hom.f =
        𝒩.mapPrefix ((Admitted.submonad ρ σ).compactInclusion X t) := by
  have hu := mapPrefix_unit_admittedPrefix hM hK hK.pointed.choose_spec
  have hi : 𝒩.admittedPrefix hM hK hK.pointed.choose_spec ≫
      (admittedPrefixesIso hM hK hK.pointed.choose_spec).inv = 𝟙 _ :=
    (admittedPrefixesIso hM hK hK.pointed.choose_spec).hom_inv_id
  have hj : (Admitted.submonad ρ σ).unit _ ≫ (Admitted.submonad ρ σ).compactJoin X t =
      (Admitted.submonad ρ σ).compactInclusion X t := by
    rw [IdealSubmonad.compactJoin, ← Category.assoc]
    refine (congrArg (· ≫ X.a) ((Admitted.submonad ρ σ).monad.η.naturality
      ((Admitted.submonad ρ σ).compactInclusion X t)).symm).trans ?_
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) X.unit).trans ?_)
    exact Category.comp_id _
  have h : (freePrefixesIso hM ht hX hK).hom.f =
      (admittedPrefixesIso hM hK hK.pointed.choose_spec).inv ≫
        𝒩.mapPrefix ((Admitted.submonad ρ σ).compactJoin X t) := rfl
  rw [h, ← hu, Category.assoc, ← Category.assoc (𝒩.admittedPrefix hM hK _), hi, Category.id_comp,
    ← mapPrefix_comp, hj]

include hM ht hX hK in
/-- `Σ_n C_n X` is an algebraic algebra. -/
theorem prefixAlgebra_isAlgebraic : (Admitted.submonad ρ σ).IsAlgebraic (𝒩.prefixAlgebra X) :=
  ⟨_, prefixOrder_separated hK.separated, ⟨freePrefixesIso hM ht hX hK⟩⟩

include hM ht hX hK in
/-- Its approximation map exists. -/
theorem exists_prefixApproximation : ∃ s : 𝒩.prefixOrder X.A ⟶
    (Admitted.submonad ρ σ).obj (𝒩.prefixOrder X.A), IsAdjoint s (𝒩.prefixAlgebra X).a := by
  let D := Admitted.submonad ρ σ
  let φ := freePrefixesIso hM ht hX hK
  let ψ : D.obj (𝒩.prefixOrder (D.compacts X t)) ≅ 𝒩.prefixOrder X.A := D.monad.forget.mapIso φ
  have h := Ideal.adjoint_comp (OmegaFunctor.isAdjoint_of_iso ψ.symm)
    (Ideal.adjoint_comp (D.free_adjoint (𝒩.prefixOrder (D.compacts X t)))
      (D.adjoint_map (OmegaFunctor.isAdjoint_of_iso ψ)))
  have e : (D.map ψ.inv ≫ (D.monad.free.obj _).a) ≫ ψ.symm.inv = (𝒩.prefixAlgebra X).a := by
    have k : D.map ψ.hom ≫ (𝒩.prefixAlgebra X).a = (D.monad.free.obj _).a ≫ ψ.hom := φ.hom.h
    have k' : D.map ψ.inv ≫ D.map ψ.hom = 𝟙 _ :=
      (D.functor.map_comp ψ.inv ψ.hom).symm.trans
        ((congrArg D.functor.map ψ.inv_hom_id).trans (D.functor.map_id _))
    rw [Iso.symm_inv, Category.assoc, ← k, ← Category.assoc, k', Category.id_comp]
  exact ⟨_, e ▸ h⟩

variable {s : 𝒩.prefixOrder X.A ⟶ (Admitted.submonad ρ σ).obj (𝒩.prefixOrder X.A)}
  (hs : IsAdjoint s (𝒩.prefixAlgebra X).a)

/-- **`K(C_n X) ≅ C_n K(X)`**, uniformly in `n` (Lemma 36.8). -/
def compactPrefixesIso : 𝒩.prefixOrder ((Admitted.submonad ρ σ).compacts X t) ≅
    (Admitted.submonad ρ σ).compacts (𝒩.prefixAlgebra X) s :=
  (Admitted.submonad ρ σ).freeCompactsIso (prefixOrder_separated hK.separated) ≪≫
    (Admitted.submonad ρ σ).compactIso ((Admitted.submonad ρ σ).free_adjoint _) hs
      (freePrefixesIso hM ht hX hK)

/-- **The compact elements of `C_n X` are the prefixes of compact elements of `X`.** -/
theorem compactPrefixesIso_inclusion : (compactPrefixesIso hM ht hX hK hs).hom ≫
    (Admitted.submonad ρ σ).compactInclusion (𝒩.prefixAlgebra X) s =
      𝒩.mapPrefix ((Admitted.submonad ρ σ).compactInclusion X t) := by
  rw [compactPrefixesIso, Iso.trans_hom, Category.assoc, IdealSubmonad.compactIso_hom_inclusion]
  refine Eq.trans ?_ (unit_freePrefixesIso hM ht hX hK)
  rw [← Category.assoc]
  exact congrArg (· ≫ (freePrefixesIso hM ht hX hK).hom.f)
    ((Admitted.submonad ρ σ).freeCompactsHom_inclusion _)

end Compacts

end NumeralObject

end EffectiveDomainTheory
