import EffectiveDomainTheory.PartialFunctions.Guarded.PrefixIdeals

/-!
# Admitted ideals of finite prefixes (Lemma 36.8)

Let `K` be a pointed poset with an enumeration and decidable order, and `J = J_Σ` the submonad of
admitted ideals. The isomorphism `C_n (Idl K) ≅ Idl (C_n K)` restricts to admitted ideals:

  `C_n (J K) ≅ J (C_n K)`        (`NumeralObject.admittedPrefixesIso`),

uniformly in `n`. For `Φ` preserves semidecidable membership by finite conjunction and `Ψ` by
evaluation at `e_i b`. Truncation corresponds to the lower image along truncation of prefixes
(`NumeralObject.mem_admittedPrefix_takes`).
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality IndexedLogic InternalLogic Admitted

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}
variable {S T Γ : C}

namespace NumeralObject

variable {𝒩 : NumeralObject C} {K : OmegaCat ρ} {b : 𝟙_ C ⟶ K.carrier}

/-! ## Images of prefixes under monotone maps -/

section Map

variable {P Q : OmegaCat ρ} (f : P ⟶ Q)

variable (𝒩) in
theorem exists_mapPrefix : ∃ w : 𝒩.Prefix P ⟶ 𝒩.Prefix Q, w ≫ 𝒩.len Q = 𝒩.len P ∧
    ∀ ⦃T : C⦄ (x : T ⟶ 𝒩.Prefix P) (i : T ⟶ 𝒩.N), entry (x ≫ w) i = entry x i ≫ f.arrow := by
  have ha : ∀ {T : C} (x : T ⟶ 𝒩.Prefix P) (i : T ⟶ 𝒩.N),
      lift i x ≫ entry (snd 𝒩.N (𝒩.Prefix P)) (fst _ _) ≫ f.arrow = entry x i ≫ f.arrow := by
    intro T x i
    rw [← Category.assoc, comp_entry, lift_snd, lift_fst]
  obtain ⟨w, hl, he⟩ := exists_prefix (𝒩.len P)
    (entry (snd 𝒩.N (𝒩.Prefix P)) (fst _ _) ≫ f.arrow) (fun T x i j hij _ => by
      rw [ha, ha]
      exact f.map_rel (entry_mono x hij))
  refine ⟨w, hl, fun T x i => ?_⟩
  have k := entry_min (x ≫ w) i
  rw [Category.assoc, hl] at k
  rw [← k, he x _ (𝒩.min_le_right ρ _ _), ha, entry_min]

variable (𝒩) in
/-- The image `(f(x₀), …, f(x_n))` of a prefix. -/
def mapPrefixArrow : 𝒩.Prefix P ⟶ 𝒩.Prefix Q := (𝒩.exists_mapPrefix f).choose

@[reassoc (attr := simp)] theorem mapPrefixArrow_len : 𝒩.mapPrefixArrow f ≫ 𝒩.len Q = 𝒩.len P :=
  (𝒩.exists_mapPrefix f).choose_spec.1

theorem entry_mapPrefix (x : T ⟶ 𝒩.Prefix P) (i : T ⟶ 𝒩.N) :
    entry (x ≫ 𝒩.mapPrefixArrow f) i = entry x i ≫ f.arrow :=
  (𝒩.exists_mapPrefix f).choose_spec.2 x i

theorem mapPrefix_relates {x y : T ⟶ 𝒩.Prefix P} (h : (𝒩.prefixOrder P).relates x y) :
    (𝒩.prefixOrder Q).relates (x ≫ 𝒩.mapPrefixArrow f) (y ≫ 𝒩.mapPrefixArrow f) := by
  have h := (𝒩.prefixOrder_relates _ _ _).mp h
  refine (𝒩.prefixOrder_relates _ _ _).mpr ⟨?_, fun S e i => ?_⟩
  · rw [Category.assoc, mapPrefixArrow_len, Category.assoc, mapPrefixArrow_len, h.1]
  · rw [← Category.assoc, ← Category.assoc, entry_mapPrefix, entry_mapPrefix]
    exact f.map_rel (h.2 e i)

/-- The image of a truncation is the truncation of the image. -/
theorem _root_.EffectiveDomainTheory.NumeralObject.Takes.map {w w' : T ⟶ 𝒩.Prefix P}
    {m : T ⟶ 𝒩.N} (h : Takes w m w') :
    Takes (w ≫ 𝒩.mapPrefixArrow f) m (w' ≫ 𝒩.mapPrefixArrow f) where
  le := by
    rw [Category.assoc, mapPrefixArrow_len]
    exact h.le
  len := by rw [Category.assoc, mapPrefixArrow_len, h.len]
  entry S e i hi := by
    rw [← Category.assoc, ← Category.assoc, entry_mapPrefix, entry_mapPrefix, h.entry e i hi]

variable (𝒩) in
/-- The monotone map `C_n f`, uniformly in `n`. -/
def mapPrefix : 𝒩.prefixOrder P ⟶ 𝒩.prefixOrder Q :=
  OmegaFunctor.ofArrow (𝒩.mapPrefixArrow f) fun _ _ _ h => mapPrefix_relates f h

/-- A map which reflects the order does so on prefixes. -/
theorem mapPrefix_reflects (hf : ∀ ⦃T : C⦄ (x y : T ⟶ P.carrier),
      Q.relates (x ≫ f.arrow) (y ≫ f.arrow) → P.relates x y) {x y : T ⟶ 𝒩.Prefix P}
    (h : (𝒩.prefixOrder Q).relates (x ≫ 𝒩.mapPrefixArrow f) (y ≫ 𝒩.mapPrefixArrow f)) :
    (𝒩.prefixOrder P).relates x y := by
  have h := (𝒩.prefixOrder_relates _ _ _).mp h
  rw [Category.assoc, mapPrefixArrow_len, Category.assoc, mapPrefixArrow_len] at h
  refine (𝒩.prefixOrder_relates _ _ _).mpr ⟨h.1, fun S e i => hf _ _ ?_⟩
  have k := h.2 e i
  rwa [← Category.assoc, ← Category.assoc, entry_mapPrefix, entry_mapPrefix] at k

end Map

/-! ## Admission -/

section Admission

omit [CartesianMonoidalCategory C] [MonoidalClosed C] in
theorem admissible_of_holds_iff {P Q : Subobject Γ} (h : Admissible ρ σ P)
    (e : ∀ ⦃T : C⦄ (x : T ⟶ Γ), P.Factors x ↔ Q.Factors x) : Admissible ρ σ Q := by
  rwa [← eq_of_holds e]

variable (hM : ModelPrinciples ρ σ 𝒩) (hK : 𝒩.IsFiniteData K)

include hM hK in
/-- **The basic prefixes have a uniform enumeration and decidable order**, so they form a
semidecidable basis. -/
theorem isSemidecidableBasis_prefixOrder : IsSemidecidableBasis σ (𝒩.prefixOrder K) := by
  obtain ⟨ν, hν⟩ := hK.enumerated
  obtain ⟨b, hb⟩ := hK.pointed
  exact hM.isSemidecidableBasis (P := 𝒩.prefixOrder K) (enumeratePrefix hK.decidable hb ν)
    (𝒩.isDecidable_prefixOrder hK.decidable)

variable (σ K) in
/-- The membership relation `{(a, I) | a ∈ I}` of admitted ideals. -/
def membership : Subobject (K.carrier ⊗ ((Admitted.submonad ρ σ).obj K).carrier) :=
  Family.changeParam (Ideal.family K) (locus σ K).arrow

theorem holds_membership (a : T ⟶ K.carrier) (I : T ⟶ ((Admitted.submonad ρ σ).obj K).carrier) :
    (membership σ K).Factors (lift a I) ↔ (Admitted.submonad ρ σ).Mem K a I :=
  Family.holds_changeParam ..

theorem membership_admissible (hD : IsDominance ρ σ) (hB : IsSemidecidableBasis σ K) :
    Admissible ρ σ (membership σ K) :=
  (factors_locus_iff hD hB (locus σ K).arrow).mp (Subobject.factors_self _)

variable (hb : ∀ ⦃T : C⦄ (a : T ⟶ K.carrier), K.relates (toUnit T ≫ b) a)

include hM hK in
/-- `Φ` of a tuple of admitted ideals is admitted: a finite conjunction of semidecidable
predicates is semidecidable. -/
theorem prefixIdeal_admitted (I : T ⟶ 𝒩.Prefix ((Admitted.submonad ρ σ).obj K)) :
    (locus σ (𝒩.prefixOrder K)).Factors
      ((I ≫ 𝒩.mapPrefixArrow ((Admitted.submonad ρ σ).incl K)) ≫ prefixIdeal hb) := by
  refine (factors_locus_iff hM.dominance (isSemidecidableBasis_prefixOrder hM hK) _).mpr ?_
  let I' := I ≫ 𝒩.mapPrefixArrow ((Admitted.submonad ρ σ).incl K)
  let D : Subobject (𝒩.N ⊗ (𝒩.Prefix K ⊗ T)) :=
    pull (lift (entry (snd _ _ ≫ fst _ _) (fst _ _)) (entry (snd _ _ ≫ snd _ _ ≫ I) (fst _ _)))
      (membership σ K)
  have hD : ∀ {S : C} (i : S ⟶ 𝒩.N) (g : S ⟶ 𝒩.Prefix K) (e : S ⟶ T),
      D.Factors (lift i (lift g e)) ↔ Ideal.Mem K (entry g i) (entry (e ≫ I') i) := by
    intro S i g e
    rw [holds_pull, comp_lift, holds_membership, comp_entry, comp_entry, lift_fst, lift_snd_assoc,
      lift_fst, lift_snd_assoc, lift_snd_assoc]
    refine iff_of_eq (congrArg (Ideal.Mem K _) ?_)
    rw [← Category.assoc e I, entry_mapPrefix]
    rfl
  have hD' : Admissible ρ σ D := admissible_pullback ρ σ _
    (membership_admissible hM.dominance (hM.isSemidecidableBasis_of_data hK))
  have h := hM.rosolini.admissible_inf
    (hM.admissible_of_decidable ((𝒩.isDecidable_graph (ρ := ρ)).pull
      (lift (fst (𝒩.Prefix K) T ≫ 𝒩.len K) (snd _ _ ≫ I ≫ 𝒩.len _))))
    (admissible_pullback ρ σ (lift (fst (𝒩.Prefix K) T ≫ 𝒩.len K ≫ 𝒩.succ)
      (lift (fst (𝒩.Prefix K) T) (snd (𝒩.Prefix K) T)))
      (NumeralObject.admissible_boundedForall hM.rosolini hD'))
  refine admissible_of_holds_iff h fun S z => ?_
  obtain ⟨g, e, rfl⟩ : ∃ (g : S ⟶ 𝒩.Prefix K) (e : S ⟶ T), z = lift g e :=
    ⟨z ≫ fst (𝒩.Prefix K) T, z ≫ snd (𝒩.Prefix K) T, (lift_comp_fst_snd z).symm⟩
  have hl : e ≫ I' ≫ 𝒩.len _ = e ≫ I ≫ 𝒩.len _ := by
    rw [Category.assoc, mapPrefixArrow_len]
  refine Iff.trans ?_ (Family.holds_changeParam ..).symm
  refine Iff.trans ?_ (iff_of_eq (congrArg (Ideal.Mem (𝒩.prefixOrder K) g)
    (Category.assoc e I' (prefixIdeal hb))))
  rw [mem_prefixIdeal, holds_inf, holds_pull, holds_pull, comp_lift, comp_lift, comp_lift,
    lift_fst_assoc, lift_snd_assoc, lift_fst_assoc, lift_fst, lift_snd, holds_boundedForall,
    factors_graph_id, Category.assoc, hl]
  refine and_congr_right fun hg => ⟨fun h => ((holds_coordinatewise g (e ≫ I')).mp
    (holds_coordinatewise_of_le (by rw [hg, Category.assoc, hl]) fun V d i hi => ?_)).2,
    fun h V d i _ => ?_⟩
  · have k := h d i (by rwa [← Category.assoc, ← Category.assoc, ← 𝒩.factors_le_iff_lt,
      Category.assoc])
    rwa [comp_lift, hD, Category.assoc] at k
  · rw [comp_lift, hD, Category.assoc]
    exact h d i

include hM hK in
/-- The entries of `Ψ(J)` are admitted: they are obtained by evaluation at `e_i b`. -/
theorem entry_idealPrefix_admitted (i : T ⟶ 𝒩.N)
    (J : T ⟶ ((Admitted.submonad ρ σ).obj (𝒩.prefixOrder K)).carrier) :
    (locus σ K).Factors (entry ((J ≫ (locus σ (𝒩.prefixOrder K)).arrow) ≫
      idealPrefix hK.separated hb) i) := by
  let J' := J ≫ (locus σ (𝒩.prefixOrder K)).arrow
  refine (factors_locus_iff hM.dominance (hM.isSemidecidableBasis_of_data hK) _).mpr ?_
  have h : Admissible ρ σ (pull (lift
      (fromAt hb (snd K.carrier T ≫ J' ≫ idealLen 𝒩 K) (snd _ _ ≫ i) (fst _ _)) (snd _ _ ≫ J))
        (membership σ (𝒩.prefixOrder K))) := admissible_pullback ρ σ _
    (membership_admissible hM.dominance (isSemidecidableBasis_prefixOrder hM hK))
  refine admissible_of_holds_iff h fun S z => ?_
  obtain ⟨a, e, rfl⟩ : ∃ a e, z = lift a e := ⟨z ≫ fst _ _, z ≫ snd _ _, by simp⟩
  refine Iff.trans ?_ (Family.holds_changeParam ..).symm
  rw [holds_pull, comp_lift, comp_fromAt hb hK.separated, holds_membership, comp_entry,
    ← Category.assoc e, ← Category.assoc e]
  refine Iff.trans ?_ (mem_idealPrefix hK.separated hb ((e ≫ J) ≫
    (locus σ (𝒩.prefixOrder K)).arrow) (e ≫ i) a).symm
  simp only [lift_snd_assoc, lift_fst, J', Category.assoc]
  exact iff_of_eq (congrArg (Ideal.Mem (𝒩.prefixOrder K) _) (Category.assoc _ _ _))

variable (𝒩) in
/-- `Φ` on tuples of admitted ideals. -/
def admittedPrefix : 𝒩.prefixOrder ((Admitted.submonad ρ σ).obj K) ⟶
    (Admitted.submonad ρ σ).obj (𝒩.prefixOrder K) :=
  (Admitted.submonad ρ σ).corestrict
    (𝒩.mapPrefix ((Admitted.submonad ρ σ).incl K) ≫ (prefixIdealsIso hK.separated hb).hom) (by
      have k := prefixIdeal_admitted hM hK hb (𝟙 _)
      rwa [Category.id_comp] at k)

theorem admittedPrefix_incl : 𝒩.admittedPrefix hM hK hb ≫
    (Admitted.submonad ρ σ).incl (𝒩.prefixOrder K) =
      𝒩.mapPrefix ((Admitted.submonad ρ σ).incl K) ≫ (prefixIdealsIso hK.separated hb).hom :=
  (Admitted.submonad ρ σ).corestrict_incl _ _

/-- **`Φ(I) = {g | ∀ i. I_i(g_i)}`**, for a tuple `I` of admitted ideals. -/
theorem mem_admittedPrefix (g : T ⟶ 𝒩.Prefix K)
    (I : T ⟶ 𝒩.Prefix ((Admitted.submonad ρ σ).obj K)) :
    (Admitted.submonad ρ σ).Mem (𝒩.prefixOrder K) g (I ≫ (𝒩.admittedPrefix hM hK hb).arrow) ↔
      g ≫ 𝒩.len K = I ≫ 𝒩.len _ ∧ ∀ ⦃S : C⦄ (e : S ⟶ T) (i : S ⟶ 𝒩.N),
        (Admitted.submonad ρ σ).Mem K (entry (e ≫ g) i) (entry (e ≫ I) i) := by
  have e : (I ≫ (𝒩.admittedPrefix hM hK hb).arrow) ≫ (locus σ (𝒩.prefixOrder K)).arrow =
      (I ≫ 𝒩.mapPrefixArrow ((Admitted.submonad ρ σ).incl K)) ≫ prefixIdeal hb :=
    (Category.assoc _ _ _).trans ((congrArg (I ≫ ·) (congrArg OmegaFunctor.arrow
      (admittedPrefix_incl hM hK hb))).trans (Category.assoc _ _ _).symm)
  refine (iff_of_eq (congrArg (Ideal.Mem (𝒩.prefixOrder K) g) e)).trans
    ((mem_prefixIdeal hb g _).trans ?_)
  rw [Category.assoc, mapPrefixArrow_len]
  refine and_congr_right fun _ => forall_congr' fun S => forall_congr' fun d =>
    forall_congr' fun i => iff_of_eq (congrArg (Ideal.Mem K _) ?_)
  rw [← Category.assoc, entry_mapPrefix]
  rfl

include hM in
/-- `Ψ` on admitted ideals of prefixes. -/
theorem exists_prefixAdmitted : ∃ w : ((Admitted.submonad ρ σ).obj (𝒩.prefixOrder K)).carrier ⟶
      𝒩.Prefix ((Admitted.submonad ρ σ).obj K),
    w ≫ 𝒩.mapPrefixArrow ((Admitted.submonad ρ σ).incl K) =
      (locus σ (𝒩.prefixOrder K)).arrow ≫ idealPrefix hK.separated hb := by
  let D := Admitted.submonad ρ σ
  let Ψ : (D.obj (𝒩.prefixOrder K)).carrier ⟶ 𝒩.Prefix (Ideal.obj K) :=
    (locus σ (𝒩.prefixOrder K)).arrow ≫ idealPrefix hK.separated hb
  have hadm : (locus σ K).Factors (entry (snd 𝒩.N (D.obj (𝒩.prefixOrder K)).carrier ≫ Ψ)
      (fst _ _)) := by
    have k := entry_idealPrefix_admitted hM hK hb (fst 𝒩.N _) (snd 𝒩.N _)
    rwa [Category.assoc] at k
  let s : 𝒩.N ⊗ (D.obj (𝒩.prefixOrder K)).carrier ⟶ (D.obj K).carrier := D.restrict _ hadm
  have hs : ∀ {S : C} (i : S ⟶ 𝒩.N) (J : S ⟶ (D.obj (𝒩.prefixOrder K)).carrier),
      (lift i J ≫ s) ≫ (locus σ K).arrow = entry (J ≫ Ψ) i := by
    intro S i J
    refine (Category.assoc _ _ _).trans
      ((congrArg (lift i J ≫ ·) (D.restrict_arrow _ hadm)).trans ?_)
    rw [comp_entry, lift_snd_assoc, lift_fst]
  obtain ⟨w, hl, he⟩ := exists_prefix (Ψ ≫ 𝒩.len _) s (fun S J i j hij _ =>
    (OmegaCat.induced_relates ..).mpr
      ((iff_of_eq (congrArg₂ (Ideal.obj K).relates (hs i J) (hs j J))).mpr (entry_mono _ hij)))
  refine ⟨w, prefix_ext (by rw [Category.assoc, mapPrefixArrow_len, hl]) fun S J i hi => ?_⟩
  rw [Category.assoc, mapPrefixArrow_len, hl] at hi
  rw [← Category.assoc, entry_mapPrefix, he J i hi]
  exact hs i J

/-- **`C_n (J K) ≅ J (C_n K)`**, uniformly in `n` (Lemma 36.8). -/
def admittedPrefixesIso : 𝒩.prefixOrder ((Admitted.submonad ρ σ).obj K) ≅
    (Admitted.submonad ρ σ).obj (𝒩.prefixOrder K) :=
  OmegaCat.isoOfSection (𝒩.admittedPrefix hM hK hb)
    (prefixOrder_separated ((Admitted.submonad ρ σ).separated K))
    (exists_prefixAdmitted hM hK hb).choose
    (by
      have hw := (exists_prefixAdmitted hM hK hb).choose_spec
      refine (cancel_mono (locus σ (𝒩.prefixOrder K)).arrow).mp ?_
      refine (Category.assoc _ _ _).trans ((congrArg ((exists_prefixAdmitted hM hK hb).choose ≫ ·)
        (congrArg OmegaFunctor.arrow (admittedPrefix_incl hM hK hb))).trans ?_)
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ prefixIdeal hb) hw).trans ?_)
      rw [Category.assoc, idealPrefix_prefixIdeal, Category.comp_id, Category.id_comp])
    fun T x y h => by
      refine mapPrefix_reflects ((Admitted.submonad ρ σ).incl K)
        (fun _ _ _ h => (OmegaCat.induced_relates ..).mpr h) ?_
      refine (prefixIdeal_relates hb _ _).mp ?_
      have k := (OmegaCat.induced_relates ..).mp h
      have e : ∀ z : T ⟶ 𝒩.Prefix ((Admitted.submonad ρ σ).obj K),
          (z ≫ (𝒩.admittedPrefix hM hK hb).arrow) ≫ (locus σ (𝒩.prefixOrder K)).arrow =
            (z ≫ 𝒩.mapPrefixArrow ((Admitted.submonad ρ σ).incl K)) ≫ prefixIdeal hb := fun z =>
        (Category.assoc _ _ _).trans ((congrArg (z ≫ ·) (congrArg OmegaFunctor.arrow
          (admittedPrefix_incl hM hK hb))).trans (Category.assoc _ _ _).symm)
      exact (iff_of_eq (congrArg₂ (Ideal.obj (𝒩.prefixOrder K)).relates (e x) (e y))).mp k

@[simp] theorem admittedPrefixesIso_hom :
    (admittedPrefixesIso hM hK hb).hom = 𝒩.admittedPrefix hM hK hb := rfl

/-- **The second comparison respects truncation**: the ideal of the truncation of `I` to length `m`
is the lower image of the ideal of `I` along truncation of prefixes. -/
theorem mem_admittedPrefix_takes {I I' : T ⟶ 𝒩.Prefix ((Admitted.submonad ρ σ).obj K)}
    {m : T ⟶ 𝒩.N} (h : Takes I m I') (g : T ⟶ 𝒩.Prefix K) :
    (Admitted.submonad ρ σ).Mem (𝒩.prefixOrder K) g (I' ≫ (𝒩.admittedPrefix hM hK hb).arrow) ↔
      Locally T fun S e => ∃ w w' : S ⟶ 𝒩.Prefix K,
        (Admitted.submonad ρ σ).Mem (𝒩.prefixOrder K) w
          (e ≫ I ≫ (𝒩.admittedPrefix hM hK hb).arrow) ∧ Takes w (e ≫ m) w' ∧
            (𝒩.prefixOrder K).relates (e ≫ g) w' := by
  have key : ∀ {S : C} (w : S ⟶ 𝒩.Prefix K) (J : S ⟶ 𝒩.Prefix ((Admitted.submonad ρ σ).obj K)),
      (Admitted.submonad ρ σ).Mem (𝒩.prefixOrder K) w (J ≫ (𝒩.admittedPrefix hM hK hb).arrow) ↔
        Ideal.Mem (𝒩.prefixOrder K) w
          ((J ≫ 𝒩.mapPrefixArrow ((Admitted.submonad ρ σ).incl K)) ≫ prefixIdeal hb) := by
    intro S w J
    refine iff_of_eq (congrArg (Ideal.Mem (𝒩.prefixOrder K) w) ?_)
    exact (Category.assoc _ _ _).trans ((congrArg (J ≫ ·) (congrArg OmegaFunctor.arrow
      (admittedPrefix_incl hM hK hb))).trans (Category.assoc _ _ _).symm)
  rw [key]
  refine (mem_prefixIdeal_takes hb (h.map ((Admitted.submonad ρ σ).incl K)) g).trans
    (iff_of_eq (congrArg (Locally T) ?_))
  funext S e
  refine propext (exists_congr fun w => exists_congr fun w' => and_congr_left' ?_)
  rw [← Category.assoc e I, key, Category.assoc e I, Category.assoc e]

end Admission

end NumeralObject

end EffectiveDomainTheory
