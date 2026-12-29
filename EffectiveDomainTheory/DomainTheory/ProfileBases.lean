import EffectiveDomainTheory.DomainTheory.ApproximableMaps
import EffectiveDomainTheory.DomainTheory.RoundedPoints
import EffectiveDomainTheory.OrderTheory.CharacterDuality

/-!
# Replacing an effective basis by its object of profiles

*§29, "Replacing an effective basis by a modest one".* For an effective basis `(B, r)` write
`L_b = ρ(-, b)` and `R_b = ρ(b, -)`. The regular image

  `B --q--> M ↪ Σ^B × Σ^B`,   `q b = (L_b, R_b)`,

is ordered by `(L, R) ≤ (L', R') ⇔ L ⊆ L' ∧ R' ⊆ R`.

* `profileMap`: `q` is monotone, by the two variances of `ρ`.
* `profileRelation`, `profileRelation_holds`: `ρ̄(q a, q b) = ρ(a, b)` defines a `Σ`-valued relation
  on `M` by descent along `q × q`.
* `profileBasis`, `profileBasis_isEffective`: the rows of `ρ̄` are ideals and define an effective
  basis `(M, r̄)`.
* `toProfile`, `ofProfile`: the matrices `m(b, q c) = ρ(c, b)` and `n(q b, c) = ρ(c, b)`, with
  `n ⋆ m = r` and `m ⋆ n = r̄` (`toProfile_ofProfile`, `ofProfile_toProfile`).
* `EffectiveBasis.profileIso`: they are inverse arrows in `Ap_Σ`, so both completions agree up to
  isomorphism (`EffectiveBasis.profileCompletionIso`).

Quantifiers over `M` are removed by lifting a generalized element of `M` locally along the regular
epimorphism `q`; no section of `q` is involved.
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

namespace AbstractBasis

variable {R : AbstractBasis ρ} (hR : R.IsEffective σ)

/-! ## The object of profiles -/

/-- The order `(L, R) ≤ (L', R') ⇔ L ⊆ L' ∧ R' ⊆ R` on `Σ^X × Σ^X`. -/
abbrev profileOrder (ρ : SubobjectRepresentableBy Ω) (σ : Subobject Ω) (X : C) : OmegaCat ρ :=
  (Family.inclusionCategory ρ (Family.restrict ρ (sigmaPower σ X))).product
    (Family.inclusionCategory ρ (Family.restrict ρ (sigmaPower σ X))).opposite

theorem profileOrder_separated (X : C) : (profileOrder ρ σ X).IsSeparated :=
  OmegaCat.product_separated (Family.restrict_separated _) fun _ _ _ h k =>
    Family.restrict_separated _ ((OmegaCat.opposite_relates ..).mp k)
      ((OmegaCat.opposite_relates ..).mp h)

private theorem encodable {X : C} {F : Subobject (X ⊗ Γ)} (hF : Admissible ρ σ F) :
    (sigmaPower σ X).Factors (classify ρ F) :=
  (factors_sigmaPower_iff _).mpr (by
    have e : family ρ (classify ρ F) = F := (powerEquiv ρ X Γ).apply_symm_apply F
    rwa [e])

include hR in
private theorem transpose_classified : Admissible ρ σ (Family.transpose R.relation) :=
  admissible_pullback ρ σ _ hR.classified

/-- `b ↦ L_b = ρ(-, b)`. -/
def lowerProfile : R.B.carrier ⟶ (sigmaPower σ R.B.carrier : C) :=
  Family.encode _ R.relation (encodable hR.classified)

/-- `b ↦ R_b = ρ(b, -)`. -/
def upperProfile : R.B.carrier ⟶ (sigmaPower σ R.B.carrier : C) :=
  Family.encode _ (Family.transpose R.relation) (encodable (transpose_classified hR))

theorem mem_lowerProfile (c b : Γ ⟶ R.B.carrier) :
    Family.Holds (Family.restrict ρ (sigmaPower σ R.B.carrier)) c (b ≫ lowerProfile hR) ↔
      R.Approx c b := by
  rw [← Family.holds_changeParam, lowerProfile, Family.restrict_encode]
  exact R.relation_holds c b

theorem mem_upperProfile (c b : Γ ⟶ R.B.carrier) :
    Family.Holds (Family.restrict ρ (sigmaPower σ R.B.carrier)) c (b ≫ upperProfile hR) ↔
      R.Approx b c := by
  rw [← Family.holds_changeParam, upperProfile, Family.restrict_encode, Family.holds_transpose]
  exact R.relation_holds b c

/-- The profile `b ↦ (L_b, R_b)`. -/
def profile : R.B.carrier ⟶ (profileOrder ρ σ R.B.carrier).carrier :=
  lift (lowerProfile hR) (upperProfile hR)

/-- `L_a ⊆ L_b` and `R_b ⊆ R_a`. -/
def ProfileLE (R : AbstractBasis ρ) (a b : Γ ⟶ R.B.carrier) : Prop :=
  (∀ ⦃T : C⦄ (e : T ⟶ Γ) (c : T ⟶ R.B.carrier), R.Approx c (e ≫ a) → R.Approx c (e ≫ b)) ∧
    ∀ ⦃T : C⦄ (e : T ⟶ Γ) (c : T ⟶ R.B.carrier), R.Approx (e ≫ b) c → R.Approx (e ≫ a) c

theorem profile_relates (a b : Γ ⟶ R.B.carrier) :
    (profileOrder ρ σ R.B.carrier).relates (a ≫ profile hR) (b ≫ profile hR) ↔
      ProfileLE R a b := by
  rw [OmegaCat.product_relates, OmegaCat.opposite_relates]
  have h1 (x : Γ ⟶ R.B.carrier) : (x ≫ profile hR) ≫ fst _ _ = x ≫ lowerProfile hR := by
    rw [profile, Category.assoc, lift_fst]
  have h2 (x : Γ ⟶ R.B.carrier) : (x ≫ profile hR) ≫ snd _ _ = x ≫ upperProfile hR := by
    rw [profile, Category.assoc, lift_snd]
  refine and_congr ?_ ?_
  · refine (iff_of_eq (congrArg₂ _ (h1 a) (h1 b))).trans ?_
    rw [Family.inclusion_relates]
    simp only [← Category.assoc, mem_lowerProfile]
  · refine (iff_of_eq (congrArg₂ _ (h2 b) (h2 a))).trans ?_
    rw [Family.inclusion_relates]
    simp only [← Category.assoc, mem_upperProfile]

/-- The object `M` of profiles, the regular image of `b ↦ (L_b, R_b)`. -/
abbrev profileImage : Subobject (profileOrder ρ σ R.B.carrier).carrier :=
  imageSubobject (profile hR)

/-- `M` with the order inherited from `Σ^B × Σ^B`. -/
abbrev profiles : OmegaCat ρ := (profileOrder ρ σ R.B.carrier).induced (profileImage hR).arrow

theorem profiles_separated : (profiles hR).IsSeparated :=
  OmegaCat.induced_separated (profileOrder_separated _) _

/-- The cover `q : B ↠ M`. -/
def profileCover : R.B.carrier ⟶ (profiles hR).carrier := factorThruImageSubobject (profile hR)

instance : IsRegularEpi (profileCover hR) := by
  unfold profileCover factorThruImageSubobject
  infer_instance

theorem profileCover_arrow : profileCover hR ≫ (profileImage hR).arrow = profile hR :=
  imageSubobject_arrow_comp _

theorem profiles_relates (a b : Γ ⟶ R.B.carrier) :
    (profiles hR).relates (a ≫ profileCover hR) (b ≫ profileCover hR) ↔ ProfileLE R a b := by
  rw [OmegaCat.induced_relates, Category.assoc, Category.assoc, profileCover_arrow]
  exact profile_relates hR a b

/-- Two points of `B` have the same image in `M` exactly when their profiles agree. -/
theorem profileCover_eq_iff (a b : Γ ⟶ R.B.carrier) :
    a ≫ profileCover hR = b ≫ profileCover hR ↔ ProfileLE R a b ∧ ProfileLE R b a := by
  rw [← profiles_relates hR, ← profiles_relates hR]
  exact ⟨fun h => by rw [h]; exact ⟨(profiles hR).refl _, (profiles hR).refl _⟩,
    fun h => profiles_separated hR h.1 h.2⟩

/-- The two variances of `ρ`: `a ≤ b` gives `L_a ⊆ L_b` and `R_b ⊆ R_a`. -/
theorem profileLE_of_relates {a b : Γ ⟶ R.B.carrier} (h : R.B.relates a b) : ProfileLE R a b :=
  ⟨fun _ e _ hc => hc.upper (R.B.reindex e h), fun _ e _ hc => hc.lower (R.B.reindex e h)⟩

/-- `q : B → M` is monotone. -/
def profileMap : R.B ⟶ profiles hR :=
  OmegaFunctor.ofArrow (profileCover hR) fun _ a b h =>
    (profiles_relates hR a b).mpr (profileLE_of_relates h)

/-- Every generalized element of `M` lifts locally to `B`. -/
theorem exists_profile_lift (x : Γ ⟶ (profiles hR).carrier) :
    Locally Γ (fun T e => ∃ a : T ⟶ R.B.carrier, a ≫ profileCover hR = e ≫ x) :=
  ⟨_, pullback.fst x (profileCover hR), inferInstance, pullback.snd _ _, pullback.condition.symm⟩

/-! ## The descended relation -/

/-- `ρ̄`, the image of `ρ` along `q × q`. -/
def profileRelation : Subobject ((profiles hR).carrier ⊗ (profiles hR).carrier) :=
  (Subobject.«exists» (profileCover hR ⊗ₘ profileCover hR)).obj R.relation

/-- `ρ̄(q a, q b) = ρ(a, b)`: equality of the two profiles allows substitution in either
argument. -/
theorem profileRelation_holds (a b : Γ ⟶ R.B.carrier) :
    Family.Holds (profileRelation hR) (a ≫ profileCover hR) (b ≫ profileCover hR) ↔
      R.Approx a b := by
  change (profileRelation hR).Factors _ ↔ _
  rw [profileRelation, holds_exists]
  constructor
  · rintro ⟨T, e, he, x, hx, hr⟩
    have := he
    have hx1 : (x ≫ fst _ _) ≫ profileCover hR = (e ≫ a) ≫ profileCover hR := by
      have := congrArg (· ≫ fst _ _) hx
      simpa only [Category.assoc, tensorHom_fst, comp_lift, lift_fst] using this
    have hx2 : (x ≫ snd _ _) ≫ profileCover hR = (e ≫ b) ≫ profileCover hR := by
      have := congrArg (· ≫ snd _ _) hx
      simpa only [Category.assoc, tensorHom_snd, comp_lift, lift_snd] using this
    have hr' : R.Approx (x ≫ fst _ _) (x ≫ snd _ _) := by
      rw [← R.relation_holds, lift_comp_fst_snd]
      exact hr
    have h1 := ((profileCover_eq_iff hR _ _).mp hx1).2.2 (𝟙 T) (x ≫ snd _ _)
      (by simpa only [Category.id_comp] using hr')
    have h2 := ((profileCover_eq_iff hR _ _).mp hx2).1.1 (𝟙 T) (e ≫ a)
      (by simpa only [Category.id_comp] using h1)
    exact Approx.reflect e (by simpa only [Category.id_comp] using h2)
  · intro h
    refine Locally.here ⟨lift a b, ?_, (R.relation_holds a b).mpr h⟩
    rw [Category.id_comp, lift_map]

/-- `ρ̄` is `Σ`-valued, by descent along `q × q`. -/
theorem profileRelation_classified : Admissible ρ σ (profileRelation hR) := by
  have h1 : IsRegularEpi (profileCover hR ▷ R.B.carrier) :=
    Regular.regularEpiIsStableUnderBaseChange.of_isPullback
      (firstProjection_pullback R.B.carrier (profileCover hR)).flip
      (show IsRegularEpi (profileCover hR) from inferInstance)
  have h2 : IsRegularEpi ((profiles hR).carrier ◁ profileCover hR) :=
    Regular.regularEpiIsStableUnderBaseChange.of_isPullback
      (projection_pullback (profiles hR).carrier (profileCover hR)).flip
      (show IsRegularEpi (profileCover hR) from inferInstance)
  have h : IsRegularEpi (profileCover hR ⊗ₘ profileCover hR) := by
    rw [tensorHom_def]
    infer_instance
  refine admissible_of_cover (profileCover hR ⊗ₘ profileCover hR) _ ?_
  have e : (Subobject.pullback (profileCover hR ⊗ₘ profileCover hR)).obj (profileRelation hR) =
      R.relation := eq_of_holds fun T x => by
    have hx : x ≫ (profileCover hR ⊗ₘ profileCover hR) =
        lift ((x ≫ fst _ _) ≫ profileCover hR) ((x ≫ snd _ _) ≫ profileCover hR) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    have h := profileRelation_holds hR (x ≫ fst _ _) (x ≫ snd _ _)
    rw [← R.relation_holds, lift_comp_fst_snd] at h
    refine (holds_pull ..).trans ?_
    rw [hx]
    exact h
  rw [e]
  exact hR.classified

/-! ## The basis on `M` -/

/-- Each row of `ρ̄` is an ideal of `M`: the row at `q b` is the image of `r(b)`. -/
theorem profileRelation_isIdeal : Ideal.IsIdeal (profiles hR) (profileRelation hR) where
  lower {T} j {x y} hxy hy := by
    obtain ⟨V, d, hd, a, ha⟩ := exists_profile_lift hR x
    have := hd
    obtain ⟨V', d', hd', b, hb⟩ := exists_profile_lift hR (d ≫ y)
    have := hd'
    obtain ⟨V'', d'', hd'', c, hc⟩ := exists_profile_lift hR (d' ≫ d ≫ j)
    have := hd''
    have hx : (d'' ≫ d' ≫ a) ≫ profileCover hR = d'' ≫ d' ≫ d ≫ x := by
      simp only [Category.assoc, ha]
    have hy' : (d'' ≫ b) ≫ profileCover hR = d'' ≫ d' ≫ d ≫ y := by
      simp only [Category.assoc, hb]
    have h1 : (profiles hR).relates (d'' ≫ d' ≫ d ≫ x) (d'' ≫ d' ≫ d ≫ y) :=
      (profiles hR).reindex d'' ((profiles hR).reindex d' ((profiles hR).reindex d hxy))
    have h2 : Family.Holds (profileRelation hR) (d'' ≫ d' ≫ d ≫ y) (d'' ≫ d' ≫ d ≫ j) :=
      Family.reindex d'' (Family.reindex d' (Family.reindex d hy))
    rw [← hx, ← hy', profiles_relates] at h1
    rw [← hy', ← hc, profileRelation_holds] at h2
    have h3 := h1.2 (𝟙 _) c (by simpa only [Category.id_comp] using h2)
    rw [Category.id_comp, ← profileRelation_holds hR, hx, hc] at h3
    exact Family.reflect d (Family.reflect d' (Family.reflect d'' h3))
  inhabited {T} j := by
    refine (exists_profile_lift hR j).bind fun V d ⟨b, hb⟩ => ?_
    refine (row_inhabited b).map fun S e ⟨a, ha⟩ => ⟨a ≫ profileCover hR, ?_⟩
    rw [Category.assoc, ← hb, ← Category.assoc]
    exact (profileRelation_holds hR _ _).mpr ha
  directed {T} j {x y} hx hy := by
    refine (exists_profile_lift hR x).bind fun V d ⟨a, ha⟩ => ?_
    refine (exists_profile_lift hR (d ≫ y)).bind fun V' d' ⟨a', ha'⟩ => ?_
    refine (exists_profile_lift hR (d' ≫ d ≫ j)).bind fun V'' d'' ⟨b, hb⟩ => ?_
    have hx' : (d'' ≫ d' ≫ a) ≫ profileCover hR = d'' ≫ d' ≫ d ≫ x := by
      simp only [Category.assoc, ha]
    have hy' : (d'' ≫ a') ≫ profileCover hR = d'' ≫ d' ≫ d ≫ y := by
      simp only [Category.assoc, ha']
    have h1 : Family.Holds (profileRelation hR) (d'' ≫ d' ≫ d ≫ x) (d'' ≫ d' ≫ d ≫ j) :=
      Family.reindex d'' (Family.reindex d' (Family.reindex d hx))
    have h2 : Family.Holds (profileRelation hR) (d'' ≫ d' ≫ d ≫ y) (d'' ≫ d' ≫ d ≫ j) :=
      Family.reindex d'' (Family.reindex d' (Family.reindex d hy))
    rw [← hx', ← hb, profileRelation_holds] at h1
    rw [← hy', ← hb, profileRelation_holds] at h2
    refine (row_directed h1 h2).map fun S e ⟨c, hc, hac, hac'⟩ => ⟨c ≫ profileCover hR, ?_, ?_, ?_⟩
    · have := (profileRelation_holds hR _ _).mpr hc
      simpa only [Category.assoc, hb] using this
    · have := (profileMap hR).map_rel hac
      change (profiles hR).relates ((e ≫ d'' ≫ d' ≫ a) ≫ profileCover hR) (c ≫ profileCover hR)
        at this
      simpa only [Category.assoc, ha] using this
    · have := (profileMap hR).map_rel hac'
      change (profiles hR).relates ((e ≫ d'' ≫ a') ≫ profileCover hR) (c ≫ profileCover hR)
        at this
      simpa only [Category.assoc, ha'] using this

/-- The rows `r̄ : M → Idl M`. They are monotone in the row index, since `q b ≤ q b'` contains
`L_b ⊆ L_{b'}`. -/
def profileRow : profiles hR ⟶ Ideal.obj (profiles hR) :=
  OmegaFunctor.ofArrow (Ideal.encode _ _ (profileRelation_isIdeal hR)) (by
    intro T x y hxy
    refine (Ideal.relates_iff ..).mpr fun V e z hz => ?_
    rw [← Category.assoc, Ideal.mem_encode] at hz ⊢
    obtain ⟨V1, d1, hd1, c, hc⟩ := exists_profile_lift hR z
    have := hd1
    obtain ⟨V2, d2, hd2, a, ha⟩ := exists_profile_lift hR (d1 ≫ e ≫ x)
    have := hd2
    obtain ⟨V3, d3, hd3, b, hb⟩ := exists_profile_lift hR (d2 ≫ d1 ≫ e ≫ y)
    have := hd3
    have hz' : (d3 ≫ d2 ≫ c) ≫ profileCover hR = d3 ≫ d2 ≫ d1 ≫ z := by
      simp only [Category.assoc, hc]
    have hx' : (d3 ≫ a) ≫ profileCover hR = d3 ≫ d2 ≫ d1 ≫ e ≫ x := by
      simp only [Category.assoc, ha]
    have h1 : (profiles hR).relates (d3 ≫ d2 ≫ d1 ≫ e ≫ x) (d3 ≫ d2 ≫ d1 ≫ e ≫ y) :=
      (profiles hR).reindex d3 ((profiles hR).reindex d2 ((profiles hR).reindex d1
        ((profiles hR).reindex e hxy)))
    have h2 : Family.Holds (profileRelation hR) (d3 ≫ d2 ≫ d1 ≫ z) (d3 ≫ d2 ≫ d1 ≫ e ≫ x) :=
      Family.reindex d3 (Family.reindex d2 (Family.reindex d1 hz))
    rw [← hx', ← hb, profiles_relates] at h1
    rw [← hz', ← hx', profileRelation_holds] at h2
    have h3 := h1.1 (𝟙 _) (d3 ≫ d2 ≫ c) (by simpa only [Category.id_comp] using h2)
    rw [Category.id_comp, ← profileRelation_holds hR, hz', hb] at h3
    exact Family.reflect d1 (Family.reflect d2 (Family.reflect d3 h3)))

theorem mem_profileRow (x y : Γ ⟶ (profiles hR).carrier) :
    Ideal.Mem (profiles hR) x (y ≫ (profileRow hR).arrow) ↔
      Family.Holds (profileRelation hR) x y :=
  Ideal.mem_encode _ _ (profileRelation_isIdeal hR) x y

theorem mem_profileRow_cover (a b : Γ ⟶ R.B.carrier) :
    Ideal.Mem (profiles hR) (a ≫ profileCover hR)
      ((b ≫ profileCover hR) ≫ (profileRow hR).arrow) ↔ R.Approx a b :=
  (mem_profileRow ..).trans (profileRelation_holds hR a b)

/-- Two ideal-valued maps on `M` agree when they agree after `q`. -/
theorem profile_hom_ext {Q : OmegaCat ρ} {f g : profiles hR ⟶ Q}
    (h : profileMap hR ≫ f = profileMap hR ≫ g) : f = g := by
  apply OmegaFunctor.ext
  apply (cancel_epi (profileCover hR)).mp
  exact congrArg OmegaFunctor.arrow h

/-- Two ideals of `M` agree when they have the same members `q a`. -/
theorem profile_ideal_ext {I K : Γ ⟶ (Ideal.obj (profiles hR)).carrier}
    (h : ∀ ⦃T : C⦄ (e : T ⟶ Γ) (a : T ⟶ R.B.carrier),
      Ideal.Mem (profiles hR) (a ≫ profileCover hR) (e ≫ I) ↔
        Ideal.Mem (profiles hR) (a ≫ profileCover hR) (e ≫ K)) : I = K := by
  have key : ∀ {I K : Γ ⟶ (Ideal.obj (profiles hR)).carrier},
      (∀ ⦃T : C⦄ (e : T ⟶ Γ) (a : T ⟶ R.B.carrier),
        Ideal.Mem (profiles hR) (a ≫ profileCover hR) (e ≫ I) →
          Ideal.Mem (profiles hR) (a ≫ profileCover hR) (e ≫ K)) →
      ∀ ⦃T : C⦄ (e : T ⟶ Γ) (x : T ⟶ (profiles hR).carrier),
        Ideal.Mem (profiles hR) x (e ≫ I) → Ideal.Mem (profiles hR) x (e ≫ K) := by
    intro I K h T e x hx
    obtain ⟨V, d, hd, a, ha⟩ := exists_profile_lift hR x
    have := hd
    have h1 := Ideal.mem_reindex _ hx d
    rw [← ha, ← Category.assoc] at h1
    have h2 := h (d ≫ e) a h1
    rw [ha, Category.assoc] at h2
    exact Ideal.mem_reflect _ d h2
  exact Ideal.ext _ fun T e x =>
    ⟨key (fun S d a => (h d a).mp) e x, key (fun S d a => (h d a).mpr) e x⟩

/-- **§29.** The rows of `ρ̄` define an abstract basis `(M, r̄)`. -/
def profileBasis : AbstractBasis ρ where
  B := profiles hR
  r := profileRow hR
  le_yoneda := by
    intro T y
    refine (Ideal.relates_iff ..).mpr fun V e x hx => ?_
    rw [← Category.assoc, mem_profileRow] at hx
    rw [← Category.assoc, Ideal.mem_yoneda]
    obtain ⟨V1, d1, hd1, a, ha⟩ := exists_profile_lift hR x
    have := hd1
    obtain ⟨V2, d2, hd2, b, hb⟩ := exists_profile_lift hR (d1 ≫ e ≫ y)
    have := hd2
    have hx' : (d2 ≫ a) ≫ profileCover hR = d2 ≫ d1 ≫ x := by
      simp only [Category.assoc, ha]
    have h2 : Family.Holds (profileRelation hR) (d2 ≫ d1 ≫ x) (d2 ≫ d1 ≫ e ≫ y) :=
      Family.reindex d2 (Family.reindex d1 hx)
    rw [← hx', ← hb, profileRelation_holds] at h2
    have h3 := (profiles_relates hR _ _).mpr (profileLE_of_relates h2.le)
    rw [hx', hb] at h3
    exact (profiles hR).reflect d1 ((profiles hR).reflect d2 h3)
  idempotent := by
    apply profile_hom_ext hR
    apply OmegaFunctor.ext
    apply profile_ideal_ext hR
    intro T e a
    have e1 : e ≫ (profileMap hR ≫ profileRow hR ≫ Ideal.extend (profileRow hR)).arrow =
        ((e ≫ profileCover hR) ≫ (profileRow hR).arrow) ≫ (Ideal.extend (profileRow hR)).arrow := by
      simp only [OmegaFunctor.arrow_comp, Category.assoc]; rfl
    have e2 : e ≫ (profileMap hR ≫ profileRow hR).arrow =
        (e ≫ profileCover hR) ≫ (profileRow hR).arrow := by
      simp only [OmegaFunctor.arrow_comp, Category.assoc]; rfl
    rw [e1, e2, Ideal.mem_extend, mem_profileRow_cover, approx_iff_interpolate]
    constructor
    · rintro h
      refine h.bind fun V d ⟨x, hx, hax⟩ => ?_
      refine (exists_profile_lift hR x).map fun S d' ⟨c, hc⟩ => ⟨c, ?_, ?_⟩
      · rw [← mem_profileRow_cover hR, hc]
        simpa only [Category.assoc] using Ideal.mem_reindex _ hax d'
      · rw [← mem_profileRow_cover hR, hc]
        simpa only [Category.assoc] using Ideal.mem_reindex _ hx d'
    · refine fun h => h.map fun V d ⟨c, hac, hcb⟩ => ⟨c ≫ profileCover hR, ?_, ?_⟩
      · rw [← mem_profileRow_cover hR] at hcb
        simpa only [Category.assoc] using hcb
      · rw [← mem_profileRow_cover hR] at hac
        simpa only [Category.assoc] using hac

theorem profileBasis_approx (a b : Γ ⟶ R.B.carrier) :
    (profileBasis hR).Approx (a ≫ profileCover hR) (b ≫ profileCover hR) ↔ R.Approx a b :=
  mem_profileRow_cover hR a b

/-- **§29.** `(M, r̄)` is effective: `M` is overt as a regular image of `B`, and `ρ̄` is
`Σ`-valued. -/
theorem profileBasis_isEffective : (profileBasis hR).IsEffective σ where
  overt := Overt.of_cover (profileCover hR) hR.overt
  classified := by
    have e : (profileBasis hR).relation = profileRelation hR := eq_of_holds fun T x => by
      have h := (profileBasis hR).relation_holds (x ≫ fst _ _) (x ≫ snd _ _)
      rw [lift_comp_fst_snd] at h
      exact h.trans ((mem_profileRow hR _ _).trans
        (iff_of_eq (congrArg (profileRelation hR).Factors (lift_comp_fst_snd x))))
    rw [e]
    exact profileRelation_classified hR

/-! ## The inverse matrices -/

/-- `m(b, q c) = ρ(c, b)`: the row at `b` is `r̄(q b)`. -/
def toProfile : R.B ⟶ Ideal.obj (profiles hR) := profileMap hR ≫ profileRow hR

theorem mem_toProfile (c b : Γ ⟶ R.B.carrier) :
    Ideal.Mem (profiles hR) (c ≫ profileCover hR) (b ≫ (toProfile hR).arrow) ↔ R.Approx c b := by
  have e : b ≫ (toProfile hR).arrow = (b ≫ profileCover hR) ≫ (profileRow hR).arrow := by
    rw [toProfile, OmegaFunctor.arrow_comp, Category.assoc]; rfl
  rw [e]
  exact mem_profileRow_cover hR c b

/-- The family `{(c, y) | ρ̄(q c, y)}`. -/
def ofProfileFamily : Subobject (R.B.carrier ⊗ (profiles hR).carrier) :=
  pull (profileCover hR ▷ (profiles hR).carrier) (profileRelation hR)

theorem holds_ofProfileFamily (c : Γ ⟶ R.B.carrier) (y : Γ ⟶ (profiles hR).carrier) :
    Family.Holds (ofProfileFamily hR) c y ↔
      Family.Holds (profileRelation hR) (c ≫ profileCover hR) y := by
  change (pull _ _).Factors _ ↔ (profileRelation hR).Factors _
  rw [holds_pull, lift_whiskerRight]

theorem ofProfileFamily_isIdeal : Ideal.IsIdeal R.B (ofProfileFamily hR) where
  lower {T} j {a b} hab hb := by
    rw [holds_ofProfileFamily] at hb ⊢
    exact (profileRelation_isIdeal hR).lower j ((profileMap hR).map_rel hab) hb
  inhabited {T} j := by
    refine (exists_profile_lift hR j).bind fun V d ⟨b, hb⟩ => ?_
    refine (row_inhabited b).map fun S e ⟨a, ha⟩ => ⟨a, ?_⟩
    rw [holds_ofProfileFamily, Category.assoc, ← hb, ← Category.assoc]
    exact (profileRelation_holds hR _ _).mpr ha
  directed {T} j {a a'} ha ha' := by
    rw [holds_ofProfileFamily] at ha ha'
    refine (exists_profile_lift hR j).bind fun V d ⟨b, hb⟩ => ?_
    have h1 := Family.reindex d ha
    have h2 := Family.reindex d ha'
    rw [← hb, ← Category.assoc, profileRelation_holds] at h1 h2
    refine (row_directed h1 h2).map fun S e ⟨c, hc, hac, hac'⟩ => ⟨c, ?_, ?_, ?_⟩
    · rw [holds_ofProfileFamily, Category.assoc, ← hb, ← Category.assoc]
      exact (profileRelation_holds hR _ _).mpr hc
    · simpa only [Category.assoc] using hac
    · simpa only [Category.assoc] using hac'

/-- `n(q b, c) = ρ(c, b)`: the row at `q b` is `r(b)`. It depends only on `q b` and is monotone
by the first component of the order on `M`. -/
def ofProfile : profiles hR ⟶ Ideal.obj R.B :=
  OmegaFunctor.ofArrow (Ideal.encode _ _ (ofProfileFamily_isIdeal hR)) (by
    intro T x y hxy
    refine (Ideal.relates_iff ..).mpr fun V e c hc => ?_
    rw [← Category.assoc, Ideal.mem_encode, holds_ofProfileFamily, ← mem_profileRow] at hc ⊢
    exact Ideal.mem_mono ((profileRow hR).map_rel ((profiles hR).reindex e hxy)) hc)

theorem mem_ofProfile (c : Γ ⟶ R.B.carrier) (y : Γ ⟶ (profiles hR).carrier) :
    Ideal.Mem R.B c (y ≫ (ofProfile hR).arrow) ↔
      Ideal.Mem (profiles hR) (c ≫ profileCover hR) (y ≫ (profileRow hR).arrow) :=
  (Ideal.mem_encode _ _ (ofProfileFamily_isIdeal hR) c y).trans
    ((holds_ofProfileFamily hR c y).trans (mem_profileRow hR _ _).symm)

/-- The rows of `n` at `q b` are those of `r`. -/
theorem profileMap_ofProfile : profileMap hR ≫ ofProfile hR = R.r := by
  apply OmegaFunctor.ext
  apply Ideal.ext
  intro T e a
  have e1 : e ≫ (profileMap hR ≫ ofProfile hR).arrow =
      (e ≫ profileCover hR) ≫ (ofProfile hR).arrow := by
    rw [OmegaFunctor.arrow_comp, Category.assoc]; rfl
  rw [e1, mem_ofProfile, mem_profileRow_cover]

/-- `r̄ ; n♯ = n`. -/
theorem profileRow_ofProfile : profileRow hR ≫ Ideal.extend (ofProfile hR) = ofProfile hR := by
  apply profile_hom_ext hR
  rw [profileMap_ofProfile]
  apply OmegaFunctor.ext
  apply Ideal.ext
  intro T e a
  have e1 : e ≫ (profileMap hR ≫ profileRow hR ≫ Ideal.extend (ofProfile hR)).arrow =
      ((e ≫ profileCover hR) ≫ (profileRow hR).arrow) ≫ (Ideal.extend (ofProfile hR)).arrow := by
    simp only [OmegaFunctor.arrow_comp, Category.assoc]; rfl
  rw [e1, Ideal.mem_extend]
  refine Iff.trans ⟨fun h => ?_, fun h => ?_⟩ (approx_iff_interpolate a e).symm
  · refine h.bind fun V d ⟨x, hx, hax⟩ => ?_
    refine (exists_profile_lift hR x).map fun S d' ⟨c, hc⟩ => ⟨c, ?_, ?_⟩
    · rw [mem_ofProfile] at hax
      rw [← mem_profileRow_cover hR, hc]
      simpa only [Category.assoc] using Ideal.mem_reindex _ hax d'
    · rw [← mem_profileRow_cover hR, hc]
      simpa only [Category.assoc] using Ideal.mem_reindex _ hx d'
  · refine h.map fun V d ⟨c, hac, hcb⟩ => ⟨c ≫ profileCover hR, ?_, ?_⟩
    · rw [← mem_profileRow_cover hR] at hcb
      simpa only [Category.assoc] using hcb
    · rw [mem_ofProfile, mem_profileRow_cover]
      exact hac

/-- `m ⋆ n = r̄`, the Kleisli composite `n ; m♯`. -/
theorem ofProfile_toProfile : ofProfile hR ≫ Ideal.extend (toProfile hR) = profileRow hR := by
  apply profile_hom_ext hR
  rw [← Category.assoc, profileMap_ofProfile]
  apply OmegaFunctor.ext
  apply profile_ideal_ext hR
  intro T e a
  have e1 : e ≫ (R.r ≫ Ideal.extend (toProfile hR)).arrow =
      (e ≫ R.r.arrow) ≫ (Ideal.extend (toProfile hR)).arrow := by
    rw [OmegaFunctor.arrow_comp, Category.assoc]
  have e2 : e ≫ (profileMap hR ≫ profileRow hR).arrow =
      (e ≫ profileCover hR) ≫ (profileRow hR).arrow := by
    rw [OmegaFunctor.arrow_comp, Category.assoc]; rfl
  rw [e1, e2, Ideal.mem_extend, mem_profileRow_cover, approx_iff_interpolate]
  refine ⟨fun h => h.map fun V d ⟨c, hc, hac⟩ => ⟨c, ?_, ?_⟩,
    fun h => h.map fun V d ⟨c, hac, hcb⟩ => ⟨c, ?_, ?_⟩⟩
  · rw [← Category.assoc, mem_toProfile] at hac
    exact hac
  · simpa only [Approx, Category.assoc] using hc
  · simpa only [Approx, Category.assoc] using hcb
  · rw [← Category.assoc, mem_toProfile]
    exact hac

/-- `n ⋆ m = r`, the Kleisli composite `m ; n♯`. -/
theorem toProfile_ofProfile : toProfile hR ≫ Ideal.extend (ofProfile hR) = R.r := by
  rw [toProfile, Category.assoc, profileRow_ofProfile, profileMap_ofProfile]

theorem toProfile_isApproximable : R.IsApproximable (profileBasis hR) (toProfile hR) := by
  refine (isApproximable_iff _).mpr ⟨?_, ?_⟩
  · rw [toProfile, Category.assoc]
    exact congrArg (profileMap hR ≫ ·) (profileBasis hR).idempotent
  · rw [← profileMap_ofProfile hR, Category.assoc, ofProfile_toProfile, toProfile]

theorem ofProfile_isApproximable : (profileBasis hR).IsApproximable R (ofProfile hR) := by
  refine (isApproximable_iff _).mpr ⟨?_, profileRow_ofProfile hR⟩
  rw [← toProfile_ofProfile hR, ← Ideal.extend_assoc, ← Category.assoc, ofProfile_toProfile,
    profileRow_ofProfile]

theorem toProfile_classified : Admissible ρ σ (Ideal.kleisliMatrix (toProfile hR)).relation := by
  have e : (Ideal.kleisliMatrix (toProfile hR)).relation =
      pull ((profiles hR).carrier ◁ profileCover hR) (profileRelation hR) :=
    eq_of_holds fun T x => by
      have h := Ideal.kleisliMatrix_holds (toProfile hR) (x ≫ fst _ _) (x ≫ snd _ _)
      have e1 : (x ≫ snd _ _) ≫ (toProfile hR).arrow =
          ((x ≫ snd _ _) ≫ profileCover hR) ≫ (profileRow hR).arrow := by
        rw [toProfile, OmegaFunctor.arrow_comp, Category.assoc, Category.assoc, Category.assoc]; rfl
      rw [e1, mem_profileRow] at h
      have h' : (Ideal.kleisliMatrix (toProfile hR)).relation.Factors x ↔ _ :=
        (iff_of_eq (congrArg _ (lift_comp_fst_snd x).symm)).trans h
      refine h'.trans ((iff_of_eq (congrArg (profileRelation hR).Factors ?_)).trans
        (holds_pull ..).symm)
      apply CartesianMonoidalCategory.hom_ext <;> simp
  rw [e]
  exact admissible_pullback ρ σ _ (profileRelation_classified hR)

theorem ofProfile_classified : Admissible ρ σ (Ideal.kleisliMatrix (ofProfile hR)).relation := by
  have e : (Ideal.kleisliMatrix (ofProfile hR)).relation = ofProfileFamily hR :=
    eq_of_holds fun T x => by
      have h := (Ideal.kleisliMatrix_holds (ofProfile hR) (x ≫ fst _ _) (x ≫ snd _ _)).trans
        (Ideal.mem_encode _ _ (ofProfileFamily_isIdeal hR) _ _)
      have hx := lift_comp_fst_snd x
      exact (iff_of_eq (congrArg _ hx.symm)).trans (h.trans (iff_of_eq (congrArg _ hx)))
  rw [e]
  exact admissible_pullback ρ σ _ (profileRelation_classified hR)

end AbstractBasis

namespace EffectiveBasis

variable {hD : IsDominance ρ σ}

/-- The effective basis `(M, r̄)` of profiles. -/
def profile (P : EffectiveBasis hD) : EffectiveBasis hD :=
  ⟨AbstractBasis.profileBasis P.isEffective, AbstractBasis.profileBasis_isEffective P.isEffective⟩

/-- **§29, "Replacing an effective basis by a modest one".** The matrices `m(b, q c) = ρ(c, b)`
and `n(q b, c) = ρ(c, b)` are inverse arrows of `Ap_Σ`. -/
def profileIso (P : EffectiveBasis hD) : P ≅ P.profile where
  hom := ⟨AbstractBasis.toProfile P.isEffective,
    AbstractBasis.toProfile_isApproximable P.isEffective,
    AbstractBasis.toProfile_classified P.isEffective⟩
  inv := ⟨AbstractBasis.ofProfile P.isEffective,
    AbstractBasis.ofProfile_isApproximable P.isEffective,
    AbstractBasis.ofProfile_classified P.isEffective⟩
  hom_inv_id := Subtype.ext (AbstractBasis.toProfile_ofProfile P.isEffective)
  inv_hom_id := Subtype.ext (AbstractBasis.ofProfile_toProfile P.isEffective)

/-- The effective completions of `(B, r)` and `(M, r̄)` are isomorphic. -/
def profileCompletionIso (P : EffectiveBasis hD) :
    P.pres.effective hD ≅ P.profile.pres.effective hD :=
  (toEffective hD).mapIso P.profileIso

end EffectiveBasis

end EffectiveDomainTheory
