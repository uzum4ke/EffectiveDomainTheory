import EffectiveDomainTheory.PartialFunctions.Guarded.StagedOrders

/-!
# Admissible ideals at the stages (Lemma 34.20)

For a diagram `P` of internal posets put `(J^st P)ₙ = J(Pₙ)` and `r_{mn} = J(r_{mn})`.

* `InverseDiagram.InIdeal a I` is membership of an element of `Pₙ` in an admissible ideal of `Pₙ`.
* **Restriction** (`InverseDiagram.IdealRes`). The restriction of `I ∈ J(Pₙ)` to `m ≤ n` is the
  lower image `J(r_{mn})(I)`: it consists of the elements below a restriction `a|ₘ` with `a ∈ I`
  (`InverseDiagram.inIdeal_restriction`). It exists by functoriality of `J` in the slices
  (`InverseDiagram.exists_idealRes`), and satisfies the identity and composition equations
  (`InverseDiagram.isRestriction_ideals`).
* **The diagram `J^st P`** (`InverseDiagram.stagedIdeals`), whose family of posets over `N × X` is
  `J` of the family of posets of `P` (`InverseDiagram.stagedIdealsIso`).
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open IndexedLogic InternalLogic Slice

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]

omit [CartesianMonoidalCategory C] in
/-- Local truth over an object of a slice is local truth over the underlying object. -/
theorem Slice.locally_left {S : C} {W : Over S} {Φ : ∀ ⦃T : C⦄, (T ⟶ W.left) → Prop} :
    Locally W (fun (V : Over S) (e : V ⟶ W) => Φ e.left) ↔ Locally W.left Φ := by
  constructor
  · rintro ⟨V, e, he, h⟩
    exact ⟨V.left, e.left, (isRegularEpi_iff_left e).mp he, h⟩
  · rintro ⟨T, e, he, h⟩
    exact ⟨Over.mk (e ≫ W.hom), Over.homMk e, (isRegularEpi_iff_left _).mpr he, h⟩

/-- **Images of admissible ideals between two reindexings.** For `f : p* Q → q* Q` over `T` and an
admissible ideal `I` of `Q` over `p`, the lower image `J(f)(I)` is an admissible ideal of `Q` over
`q`. -/
theorem Slice.exists_pushIdeal [∀ S : C, MonoidalClosed (Over S)] {Ω : C}
    {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω} {S T : C} {p q : T ⟶ S}
    (Q : OmegaCat (rho ρ S)) (f : omegaObj p Q ⟶ omegaObj q Q)
    (I : (push p).obj (Over.mk (𝟙 T)) ⟶ ((JSigma ρ σ S).obj Q).carrier) :
    ∃ J : (push q).obj (Over.mk (𝟙 T)) ⟶ ((JSigma ρ σ S).obj Q).carrier,
      ∀ ⦃V : Over T⦄ (e : V ⟶ Over.mk (𝟙 T)) (b : (push q).obj V ⟶ Q.carrier),
        (JSigma ρ σ S).Mem Q b ((push q).map e ≫ J) ↔
          Locally V (fun (U : Over T) (d : U ⟶ V) => ∃ a : U ⟶ (reindex p).obj Q.carrier,
            (JSigma ρ σ S).Mem Q (toS a) ((push p).map (d ≫ e) ≫ I) ∧
              Q.relates ((push q).map d ≫ b)
                (toS (a ≫ (f.arrow : (reindex p).obj Q.carrier ⟶ (reindex q).obj Q.carrier)))) := by
  obtain ⟨I₁, hI₁⟩ : ∃ I₁ : Over.mk (𝟙 T) ⟶ ((JSigma ρ σ T).obj (omegaObj p Q)).carrier,
      I₁ = ofS I ≫ (admittedOmegaIso σ p Q).hom.arrow := ⟨_, rfl⟩
  obtain ⟨J₁, hJ₁⟩ : ∃ J₁ : Over.mk (𝟙 T) ⟶ ((JSigma ρ σ T).obj (omegaObj q Q)).carrier,
      J₁ = I₁ ≫ ((JSigma ρ σ T).map f).arrow := ⟨_, rfl⟩
  obtain ⟨J₀, hJ₀⟩ : ∃ J₀ : Over.mk (𝟙 T) ⟶ (reindex q).obj ((JSigma ρ σ S).obj Q).carrier,
      J₀ ≫ (admittedOmegaIso σ q Q).hom.arrow = J₁ := by
    refine ⟨J₁ ≫ (admittedOmegaIso σ q Q).inv.arrow, ?_⟩
    have e₀ : (admittedOmegaIso σ q Q).inv.arrow ≫ (admittedOmegaIso σ q Q).hom.arrow = 𝟙 _ := by
      rw [← OmegaFunctor.arrow_comp, Iso.inv_hom_id, OmegaFunctor.arrow_id]
    exact (Category.assoc _ _ _).trans ((congrArg (J₁ ≫ ·) e₀).trans (Category.comp_id J₁))
  refine ⟨toS J₀, fun V e b => ?_⟩
  have h₁ := mem_admittedOmegaIso (σ := σ) Q (ofS b) (e ≫ J₀)
  rw [toS_ofS, toS_comp, Category.assoc, hJ₀, hJ₁, ← Category.assoc] at h₁
  rw [← h₁, (JSigma ρ σ T).mem_map]
  have h₂ : ∀ ⦃U : Over T⦄ (d : U ⟶ V) (a : U ⟶ (reindex p).obj Q.carrier),
      (JSigma ρ σ T).Mem (omegaObj p Q) a (d ≫ e ≫ I₁) ↔
        (JSigma ρ σ S).Mem Q (toS a) ((push p).map (d ≫ e) ≫ I) := by
    intro U d a
    have k := mem_admittedOmegaIso (σ := σ) Q a ((d ≫ e) ≫ ofS I)
    rw [toS_comp, toS_ofS, Category.assoc (d ≫ e), ← hI₁, Category.assoc d] at k
    exact k
  have h₃ : ∀ ⦃U : Over T⦄ (d : U ⟶ V) (a : U ⟶ (reindex p).obj Q.carrier),
      (omegaObj q Q).relates (d ≫ ofS b) (a ≫ f.arrow) ↔ Q.relates ((push q).map d ≫ b)
        (toS (a ≫ (f.arrow : (reindex p).obj Q.carrier ⟶ (reindex q).obj Q.carrier))) := by
    intro U d a
    refine (relates_omegaObj Q _ _).trans ?_
    rw [toS_comp, toS_ofS]
  exact ⟨fun h => h.map fun U d ⟨a, ha, hb⟩ => ⟨a, (h₂ d a).mp ha, (h₃ d a).mp hb⟩,
    fun h => h.map fun U d ⟨a, ha, hb⟩ => ⟨a, (h₂ d a).mpr ha, (h₃ d a).mpr hb⟩⟩

variable [MonoidalClosed C] [∀ S : C, MonoidalClosed (Over S)]
variable {Ω : C} {ρ : SubobjectRepresentableBy Ω} (σ : Subobject Ω)
variable {S T X : C} {𝒩 : NumeralObject C}

namespace InverseDiagram

variable (P Q : OmegaCat (truthRepresentation X 𝒩 ρ))

/-! ## Membership at elements -/

/-- The family `J(Pₙ)` over `N × X`. -/
abbrev idealFamily : Over (𝒩.N ⊗ X) := ((JSigma ρ σ (𝒩.N ⊗ X)).obj (fibres P)).carrier

/-- The stage of an ideal. -/
abbrev idealStage : (idealFamily σ P).left ⟶ 𝒩.N := (idealFamily σ P).hom ≫ fst _ _

/-- The base point of an ideal. -/
abbrev idealBase : (idealFamily σ P).left ⟶ X := (idealFamily σ P).hom ≫ snd _ _

variable {σ P Q}

/-- `a ∈ I`, for an element `a ∈ Pₙ` and an ideal `I ∈ J(Pₙ)`. -/
def InIdeal (a : T ⟶ P.carrier.total) (I : T ⟶ (idealFamily σ P).left) : Prop :=
  ∃ h : a ≫ lift P.carrier.stage P.carrier.base = I ≫ (idealFamily σ P).hom,
    (JSigma ρ σ (𝒩.N ⊗ X)).Mem (fibres P) (asFamily (A := P.carrier) a _ h) (Slice.over I)

/-- Membership of families of elements. -/
theorem inIdeal_iff {W : Over (𝒩.N ⊗ X)} (a : W ⟶ family P.carrier) (I : W ⟶ idealFamily σ P) :
    InIdeal a.left I.left ↔ (JSigma ρ σ (𝒩.N ⊗ X)).Mem (fibres P) a I := by
  let j : Over.mk (I.left ≫ (idealFamily σ P).hom) ⟶ W :=
    Over.homMk (𝟙 W.left) ((Category.id_comp _).trans (Over.w I).symm)
  have hj : IsRegularEpi j := (isRegularEpi_iff_left j).mpr
    (inferInstanceAs (IsRegularEpi (𝟙 W.left)))
  have hI : j ≫ I = Slice.over I.left := Over.OverMorphism.ext (Category.id_comp _)
  have h : a.left ≫ lift P.carrier.stage P.carrier.base = I.left ≫ (idealFamily σ P).hom :=
    (Over.w a).trans (Over.w I).symm
  have ha : j ≫ a = asFamily (A := P.carrier) a.left _ h :=
    Over.OverMorphism.ext (Category.id_comp _)
  constructor
  · rintro ⟨_, hm⟩
    refine (JSigma ρ σ _).mem_reflect j ?_
    rw [hI, ha]
    exact hm
  · intro hm
    refine ⟨h, ?_⟩
    have k := (JSigma ρ σ _).mem_reindex hm j
    rwa [hI, ha] at k

variable {a b : T ⟶ P.carrier.total} {I I' I'' : T ⟶ (idealFamily σ P).left}

theorem InIdeal.stage (h : InIdeal a I) : a ≫ P.carrier.stage = I ≫ idealStage σ P := by
  rw [← Category.assoc, ← h.1, Category.assoc, lift_fst]

theorem InIdeal.base (h : InIdeal a I) : a ≫ P.carrier.base = I ≫ idealBase σ P := by
  rw [← Category.assoc, ← h.1, Category.assoc, lift_snd]

theorem over_ideal (hs : a ≫ P.carrier.stage = I ≫ idealStage σ P)
    (hb : a ≫ P.carrier.base = I ≫ idealBase σ P) :
    a ≫ lift P.carrier.stage P.carrier.base = I ≫ (idealFamily σ P).hom := by
  rw [comp_lift, hs, hb, ← comp_lift, ← comp_lift, lift_fst_snd, Category.comp_id]

theorem InIdeal.comp (h : InIdeal a I) (e : S ⟶ T) : InIdeal (e ≫ a) (e ≫ I) := by
  obtain ⟨w, h⟩ := h
  let j : Over.mk ((e ≫ I) ≫ (idealFamily σ P).hom) ⟶ Over.mk (I ≫ (idealFamily σ P).hom) :=
    Over.homMk e (Category.assoc _ _ _).symm
  exact (inIdeal_iff (j ≫ asFamily (A := P.carrier) a _ w) (j ≫ Slice.over I)).mpr
    ((JSigma ρ σ _).mem_reindex h j)

theorem inIdeal_of_cover (e : S ⟶ T) [he : IsRegularEpi e] (h : InIdeal (e ≫ a) (e ≫ I)) :
    InIdeal a I := by
  have w : a ≫ lift P.carrier.stage P.carrier.base = I ≫ (idealFamily σ P).hom := by
    rw [← cancel_epi e, ← Category.assoc, ← Category.assoc]
    exact h.1
  let j : Over.mk ((e ≫ I) ≫ (idealFamily σ P).hom) ⟶ Over.mk (I ≫ (idealFamily σ P).hom) :=
    Over.homMk e (Category.assoc _ _ _).symm
  have hj : IsRegularEpi j := (isRegularEpi_iff_left j).mpr he
  exact ⟨w, (JSigma ρ σ _).mem_reflect j
    ((inIdeal_iff (j ≫ asFamily (A := P.carrier) a _ w) (j ≫ Slice.over I)).mp h)⟩

theorem inIdeal_of_locally (h : Locally T fun _ e => InIdeal (e ≫ a) (e ≫ I)) : InIdeal a I := by
  obtain ⟨S, e, he, h⟩ := h
  exact inIdeal_of_cover e h

theorem InIdeal.lower (h : InIdeal a I) (hb : Below P b a) : InIdeal b I := by
  have w : b ≫ lift P.carrier.stage P.carrier.base = I ≫ (idealFamily σ P).hom :=
    (family_eq hb.stage.symm hb.base.symm).trans h.1
  exact ⟨w, (JSigma ρ σ _).lower ((fibres_relates P (asFamily (A := P.carrier) b _ w)
    (asFamily (A := P.carrier) a _ h.1)).mpr hb) h.2⟩

/-- An ideal is inhabited. -/
theorem exists_inIdeal (I : T ⟶ (idealFamily σ P).left) :
    Locally T (fun S e => ∃ a : S ⟶ P.carrier.total, InIdeal a (e ≫ I)) := by
  refine Slice.locally_left (W := Over.mk (I ≫ (idealFamily σ P).hom)).mp ?_
  refine (Ideal.inhabited (fibres P)
    (Slice.over I ≫ ((JSigma ρ σ _).locus (fibres P)).arrow)).map fun V e ⟨a, ha⟩ => ?_
  exact ⟨a.left, (inIdeal_iff a (e ≫ Slice.over I)).mpr (by
    unfold IdealSubmonad.Mem
    rwa [Category.assoc])⟩

/-- An ideal is directed. -/
theorem InIdeal.directed (ha : InIdeal a I) (hb : InIdeal b I) :
    Locally T (fun S e => ∃ c : S ⟶ P.carrier.total, InIdeal c (e ≫ I) ∧
      Below P (e ≫ a) c ∧ Below P (e ≫ b) c) := by
  obtain ⟨w, ha⟩ := ha
  obtain ⟨w', hb⟩ := hb
  refine Slice.locally_left (W := Over.mk (I ≫ (idealFamily σ P).hom)).mp ?_
  refine (Ideal.directed (fibres P) ha hb).map fun V e ⟨c, hc, h₁, h₂⟩ => ?_
  exact ⟨c.left, (inIdeal_iff c (e ≫ Slice.over I)).mpr (by
    unfold IdealSubmonad.Mem
    rwa [Category.assoc]), (fibres_relates P _ _).mp h₁, (fibres_relates P _ _).mp h₂⟩

/-- Ideals at the same stage with the same elements are equal. -/
theorem ideal_ext (hs : I ≫ idealStage σ P = I' ≫ idealStage σ P)
    (hb : I ≫ idealBase σ P = I' ≫ idealBase σ P)
    (h : ∀ ⦃S : C⦄ (e : S ⟶ T) (a : S ⟶ P.carrier.total),
      InIdeal a (e ≫ I) ↔ InIdeal a (e ≫ I')) : I = I' := by
  have w : I' ≫ (idealFamily σ P).hom = I ≫ (idealFamily σ P).hom := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, Category.assoc, hs]
    · rw [Category.assoc, Category.assoc, hb]
  let K : Over.mk (I ≫ (idealFamily σ P).hom) ⟶ idealFamily σ P := Slice.over I
  let K' : Over.mk (I ≫ (idealFamily σ P).hom) ⟶ idealFamily σ P := Over.homMk I' w
  have e : K = K' := (JSigma ρ σ _).ext fun V e a => by
    rw [← inIdeal_iff, ← inIdeal_iff]
    exact h e.left a.left
  exact congrArg CommaMorphism.left e

/-! ## Restriction of ideals -/

/-- **The restriction `J(r_{mn})(I)`** of an ideal `I ∈ J(Pₙ)` to the stage `m`: it contains the
restrictions of the elements of `I`, and each of its elements is below one of those. -/
structure IdealRes (I : T ⟶ (idealFamily σ P).left) (m : T ⟶ 𝒩.N)
    (I' : T ⟶ (idealFamily σ P).left) : Prop where
  le : 𝒩.le.Factors (lift m (I ≫ idealStage σ P))
  stage : I' ≫ idealStage σ P = m
  base : I' ≫ idealBase σ P = I ≫ idealBase σ P
  sub : ∀ ⦃S : C⦄ (e : S ⟶ T) (a a' : S ⟶ P.carrier.total), InIdeal a (e ≫ I) →
    P.carrier.Res a (e ≫ m) a' → InIdeal a' (e ≫ I')
  dense : ∀ ⦃S : C⦄ (e : S ⟶ T) (b : S ⟶ P.carrier.total), InIdeal b (e ≫ I') →
    Locally S (fun U d => ∃ a a' : U ⟶ P.carrier.total, InIdeal a (d ≫ e ≫ I) ∧
      P.carrier.Res a (d ≫ e ≫ m) a' ∧ Below P (d ≫ b) a')

/-- **The elements of the restricted ideal** are those below a restriction of an element. -/
theorem IdealRes.inIdeal_iff {m : T ⟶ 𝒩.N} (h : IdealRes I m I') :
    InIdeal b I' ↔ Locally T (fun U d => ∃ a a' : U ⟶ P.carrier.total, InIdeal a (d ≫ I) ∧
      P.carrier.Res a (d ≫ m) a' ∧ Below P (d ≫ b) a') := by
  constructor
  · intro hb
    have k := h.dense (𝟙 T) b (by rwa [Category.id_comp])
    simpa only [Category.id_comp] using k
  · rintro ⟨U, d, hd, a, a', ha, hr, hb⟩
    exact inIdeal_of_cover d ((h.sub d a a' ha hr).lower hb)

omit [∀ S : C, MonoidalClosed (Over S)] in
/-- The restriction `Pₙ → Pₘ` of a diagram of posets, over the base point `x`, as a monotone map of
families. -/
theorem exists_resFunctor (P : OmegaCat (truthRepresentation X 𝒩 ρ)) (m n : T ⟶ 𝒩.N) (x : T ⟶ X)
    (hle : 𝒩.le.Factors (lift m n)) :
    ∃ f : omegaObj (lift n x) (fibres P) ⟶ omegaObj (lift m x) (fibres P),
      ∀ ⦃W : Over T⦄ (a : W ⟶ (reindex (lift n x)).obj (family P.carrier)),
        P.carrier.Res (toS a).left (W.hom ≫ m)
          (toS (a ≫ (f.arrow : (reindex (lift n x)).obj (family P.carrier) ⟶
            (reindex (lift m x)).obj (family P.carrier)))).left := by
  obtain ⟨r, hr⟩ := StagedAlgebra.exists_restrictArrow (A := P.carrier)
    (Iso.refl (family P.carrier)) m n x hle
  have hr' : ∀ ⦃W : Over T⦄ (a : W ⟶ (reindex (lift n x)).obj (family P.carrier)),
      P.carrier.Res (toS a).left (W.hom ≫ m) (toS (a ≫ r)).left := by
    intro W a
    have k := hr a
    unfold Restr at k
    have e : ((push (lift m x)).obj W).hom ≫ fst _ _ = W.hom ≫ m := by
      change (W.hom ≫ lift m x) ≫ fst _ _ = _
      rw [Category.assoc, lift_fst]
    have e₁ : 𝟙 W.left ≫ (toS a ≫ (Iso.refl (family P.carrier)).hom).left = (toS a).left :=
      (Category.id_comp _).trans (congrArg CommaMorphism.left (Category.comp_id (toS a)))
    have e₂ : (toS (a ≫ r) ≫ (Iso.refl (family P.carrier)).hom).left = (toS (a ≫ r)).left :=
      congrArg CommaMorphism.left (Category.comp_id (toS (a ≫ r)))
    rw [e, e₂] at k
    exact e₁ ▸ k
  exact ⟨OmegaFunctor.ofArrow (P := omegaObj (lift n x) (fibres P))
    (Q := omegaObj (lift m x) (fibres P)) r fun W a b h =>
      (relates_omegaObj (fibres P) _ _).mpr ((fibres_relates P _ _).mpr
        (((fibres_relates P _ _).mp ((relates_omegaObj (fibres P) a b).mp h)).res
          (hr' a) (hr' b))), hr'⟩

/-- **Restrictions of ideals exist**: `J` of the restriction `r_{mn} : Pₙ → Pₘ`. -/
theorem exists_idealRes (I : T ⟶ (idealFamily σ P).left) (m : T ⟶ 𝒩.N)
    (hle : 𝒩.le.Factors (lift m (I ≫ idealStage σ P))) : ∃ I', IdealRes I m I' := by
  obtain ⟨n, hn⟩ : ∃ n, n = I ≫ idealStage σ P := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x, x = I ≫ idealBase σ P := ⟨_, rfl⟩
  have hI : I ≫ (idealFamily σ P).hom = 𝟙 T ≫ lift n x := by
    rw [Category.id_comp, hn, hx, ← comp_lift, ← comp_lift, lift_fst_snd, Category.comp_id]
  obtain ⟨f, hf⟩ := exists_resFunctor P m n x (by rwa [hn])
  obtain ⟨J, hJ⟩ := Slice.exists_pushIdeal (σ := σ) (fibres P) f
    (Over.homMk I hI : (push (lift n x)).obj (Over.mk (𝟙 T)) ⟶ idealFamily σ P)
  have hI' : J.left ≫ (idealFamily σ P).hom = lift m x :=
    (Over.w J).trans (Category.id_comp (lift m x))
  refine ⟨J.left, hle, ?_, ?_, fun S e a a' ha hra => ?_, fun S e b hb => ?_⟩
  · rw [← Category.assoc, hI', lift_fst]
  · rw [← Category.assoc, hI', lift_snd, hx]
  · have wa : a ≫ lift P.carrier.stage P.carrier.base = e ≫ lift n x := by
      rw [ha.1, Category.assoc, hI, Category.id_comp]
    have wb : a' ≫ lift P.carrier.stage P.carrier.base = e ≫ lift m x := by
      rw [comp_lift, comp_lift, hra.stage, hra.base, ha.base, hx, Category.assoc]
    have k := (hJ (V := Over.mk e) (Over.homMk e (Category.comp_id e)) (Over.homMk a' wb)).mpr
      (Locally.here ⟨ofS (Over.homMk a wa), ?_, ?_⟩)
    · exact (inIdeal_iff _ _).mpr k
    · rw [toS_ofS, Category.id_comp]
      exact (inIdeal_iff _ _).mp ha
    · have k := hf (ofS (Over.homMk a wa :
        (push (lift n x)).obj (Over.mk e) ⟶ family P.carrier))
      rw [toS_ofS] at k
      refine (fibres_relates P _ _).mpr ?_
      have e₁ := k.unique hra
      refine (congrArg₂ (Below P) (Category.id_comp a') e₁).mpr (below_refl P a')
  · have wb : b ≫ lift P.carrier.stage P.carrier.base = e ≫ lift m x := by
      rw [hb.1, Category.assoc, hI']
    obtain ⟨U, d, hd, a, ha, hab⟩ :=
      (hJ (V := Over.mk e) (Over.homMk e (Category.comp_id e)) (Over.homMk b wb)).mp
        ((inIdeal_iff _ _).mp hb)
    refine ⟨U.left, d.left, (isRegularEpi_iff_left d).mp hd, (toS a).left, _, ?_, ?_,
      (fibres_relates P _ _).mp hab⟩
    · have k := (inIdeal_iff _ _).mpr ha
      exact (Category.assoc d.left e I) ▸ k
    · have k := hf a
      have e₁ : U.hom = d.left ≫ e := (Over.w d).symm
      rwa [e₁, Category.assoc] at k

variable (σ P) in
/-- The restrictions `J(r_{mn})` satisfy the identity and composition equations. -/
theorem isRestriction_ideals : IsRestriction (idealFamily σ P).left (idealStage σ P)
    (idealBase σ P) (fun _ I m I' => IdealRes I m I') where
  comp S T e I I' m h := by
    refine ⟨?_, ?_, ?_, fun U d a a' ha hr => ?_, fun U d b hb => ?_⟩
    · rw [Category.assoc]
      exact 𝒩.le_precomp h.le e
    · rw [Category.assoc, h.stage]
    · rw [Category.assoc, Category.assoc, h.base]
    · rw [← Category.assoc] at ha hr ⊢
      exact h.sub (d ≫ e) a a' ha hr
    · rw [← Category.assoc] at hb
      have k := h.dense (d ≫ e) b hb
      simpa only [Category.assoc] using k
  ex T I m h := exists_idealRes I m h
  unique T I I' I'' m h h' := by
    have key : ∀ {I' I'' : T ⟶ (idealFamily σ P).left}, IdealRes I m I' → IdealRes I m I'' →
        ∀ ⦃S : C⦄ (e : S ⟶ T) (b : S ⟶ P.carrier.total), InIdeal b (e ≫ I') →
          InIdeal b (e ≫ I'') := by
      intro I' I'' h h' S e b hb
      obtain ⟨U, d, hd, a, a', ha, hr, hba⟩ := h.dense e b hb
      refine inIdeal_of_cover d ?_
      have k := h'.sub (d ≫ e) a a' (by rwa [Category.assoc]) (by rwa [Category.assoc])
      rw [Category.assoc] at k
      exact k.lower hba
    exact ideal_ext (h.stage.trans h'.stage.symm) (h.base.trans h'.base.symm)
      fun S e b => ⟨key h h' e b, key h' h e b⟩
  le T I I' m h := h.le
  stage T I I' m h := h.stage
  base T I I' m h := h.base
  refl T I := by
    refine ⟨𝒩.le_refl _, rfl, rfl, fun S e a a' ha hr => ?_, fun S e b hb =>
      Locally.here ⟨b, b, ?_, ?_, ?_⟩⟩
    · rwa [hr.eq_self (by rw [ha.stage, Category.assoc])]
    · rwa [Category.id_comp]
    · rw [Category.id_comp, ← Category.assoc, ← hb.stage]
      exact Res.refl b
    · rw [Category.id_comp]
      exact below_refl P b
  trans T I I' I'' m k h h' := by
    have hkm : 𝒩.le.Factors (lift k m) := by
      have := h'.le
      rwa [h.stage] at this
    refine ⟨𝒩.le_trans hkm h.le, h'.stage, h'.base.trans h.base, fun S e a a'' ha hr => ?_,
      fun S e b hb => ?_⟩
    · obtain ⟨a', hr'⟩ := exists_res (A := P.carrier) (a := a) (m := e ≫ m) (by
        rw [ha.stage, Category.assoc]
        exact 𝒩.le_precomp h.le e)
      exact h'.sub e a' a'' (h.sub e a a' ha hr') (hr'.through (𝒩.le_precomp hkm e) hr)
    · refine (h'.dense e b hb).bind fun U d ⟨a', c, ha', hc, hbc⟩ => ?_
      rw [← Category.assoc] at ha'
      refine (h.dense (d ≫ e) a' ha').map fun V d' ⟨a, a₁, ha, hr, haa⟩ => ?_
      have hle : 𝒩.le.Factors (lift (d' ≫ d ≫ e ≫ k) (a₁ ≫ P.carrier.stage)) := by
        rw [hr.stage]
        have := 𝒩.le_precomp hkm (d' ≫ d ≫ e)
        simpa only [Category.assoc] using this
      obtain ⟨c₁, hc₁⟩ := exists_res hle
      refine ⟨a, c₁, by simpa only [Category.assoc] using ha, ?_, ?_⟩
      · have := hr.trans hc₁
        simpa only [Category.assoc] using this
      · rw [Category.assoc]
        exact below_trans (hbc.comp d') (haa.res (hc.comp d') hc₁)

/-! ## The diagram `J^st P` -/

variable (σ P)

/-- The diagram of the objects `J(Pₙ)` with the restrictions `J(r_{mn})`. -/
def idealDiagram : InverseDiagram 𝒩 X := ofRelation (isRestriction_ideals σ P)

variable {σ P} in
theorem idealDiagram_res (I : T ⟶ (idealDiagram σ P).total) (m : T ⟶ 𝒩.N)
    (I' : T ⟶ (idealDiagram σ P).total) : (idealDiagram σ P).Res I m I' ↔ IdealRes I m I' :=
  ofRelation_res (isRestriction_ideals σ P) I m I'

/-- The stages of the diagram are the objects `J(Pₙ)`. -/
def idealDiagramIso : idealFamily σ P ≅ family (idealDiagram σ P) :=
  Over.isoMk (Iso.refl _) (by
    change 𝟙 _ ≫ lift (idealStage σ P) (idealBase σ P) = _
    rw [Category.id_comp, ← comp_lift, lift_fst_snd, Category.comp_id])

theorem idealDiagramIso_hom_left : (idealDiagramIso σ P).hom.left = 𝟙 _ := rfl

theorem idealDiagramIso_inv_left : (idealDiagramIso σ P).inv.left = 𝟙 _ := rfl

variable {σ P} in
/-- The inclusion of ideals, at elements. -/
theorem ideal_relates {W : Over (𝒩.N ⊗ X)} (I K : W ⟶ idealFamily σ P) :
    ((JSigma ρ σ (𝒩.N ⊗ X)).obj (fibres P)).relates I K ↔
      ∀ ⦃S : C⦄ (e : S ⟶ W.left) (a : S ⟶ P.carrier.total),
        InIdeal a (e ≫ I.left) → InIdeal a (e ≫ K.left) := by
  rw [(JSigma ρ σ _).relates_iff]
  constructor
  · intro h S e a ha
    let j : Over.mk (e ≫ W.hom) ⟶ W := Over.homMk e
    have w : a ≫ lift P.carrier.stage P.carrier.base = e ≫ W.hom := by
      rw [ha.1, Category.assoc, Over.w I]
    exact (inIdeal_iff (asFamily (A := P.carrier) a _ w) (j ≫ K)).mpr
      (h j _ ((inIdeal_iff (asFamily (A := P.carrier) a _ w) (j ≫ I)).mp ha))
  · intro h V e a ha
    exact (inIdeal_iff a (e ≫ K)).mp (h e.left a.left ((inIdeal_iff a (e ≫ I)).mpr ha))

theorem monotoneRes_ideals : MonotoneRes (Q := (JSigma ρ σ (𝒩.N ⊗ X)).obj (fibres P))
    (idealDiagramIso σ P) := by
  intro W₁ W₂ c I K I' K' h h' hIK
  have e : ∀ {W : Over (𝒩.N ⊗ X)} (J : W ⟶ idealFamily σ P),
      (J ≫ (idealDiagramIso σ P).hom).left = J.left := fun J => Category.comp_id _
  unfold Restr at h h'
  rw [e, e, idealDiagram_res] at h h'
  rw [ideal_relates] at hIK ⊢
  intro S d b hb
  obtain ⟨U, t, ht, a, a', ha, hr, hba⟩ := h.dense d b hb
  refine inIdeal_of_cover t ?_
  have k := hIK ((t ≫ d) ≫ c) a (by simpa only [Category.assoc] using ha)
  have k' := h'.sub (t ≫ d) a a' (by simpa only [Category.assoc] using k)
    (by simpa only [Category.assoc] using hr)
  rw [Category.assoc] at k'
  exact k'.lower hba

/-- **The diagram `J^st P`** of Lemma 34.20: `(J^st P)ₙ = J(Pₙ)` with the restrictions
`J(r_{mn})`. -/
def stagedIdeals : OmegaCat (truthRepresentation X 𝒩 ρ) := ofFibres (monotoneRes_ideals σ P)

/-- **`(J^st P)ₙ = J(Pₙ)`**, as posets, uniformly in `n` and the base point. -/
def stagedIdealsIso : fibres (stagedIdeals σ P) ≅ (JSigma ρ σ (𝒩.N ⊗ X)).obj (fibres P) :=
  fibresOfFibres (monotoneRes_ideals σ P)

theorem stagedIdealsIso_hom_left : (stagedIdealsIso σ P).hom.arrow.left = 𝟙 _ := rfl

theorem stagedIdealsIso_inv_left : (stagedIdealsIso σ P).inv.arrow.left = 𝟙 _ := rfl

/-- **`r_{mn}` is `J(r_{mn})`** on `J^st P`: the elements of the restricted ideal are those below
the restriction of an element of the ideal. -/
theorem inIdeal_restriction {I I' : T ⟶ (stagedIdeals σ P).carrier.total} {m : T ⟶ 𝒩.N}
    (h : (stagedIdeals σ P).carrier.Res I m I') (b : T ⟶ P.carrier.total) :
    InIdeal (σ := σ) b I' ↔ Locally T (fun U d => ∃ a a' : U ⟶ P.carrier.total,
      InIdeal (σ := σ) a (d ≫ I) ∧ P.carrier.Res a (d ≫ m) a' ∧ Below P (d ≫ b) a') :=
  ((idealDiagram_res I m I').mp h).inIdeal_iff

variable {σ P} in
/-- The order of `J^st P` is inclusion. -/
theorem below_stagedIdeals {I K : T ⟶ (stagedIdeals σ P).carrier.total} :
    Below (stagedIdeals σ P) I K ↔ I ≫ idealStage σ P = K ≫ idealStage σ P ∧
      I ≫ idealBase σ P = K ≫ idealBase σ P ∧ ∀ ⦃S : C⦄ (e : S ⟶ T)
        (a : S ⟶ P.carrier.total), InIdeal (σ := σ) a (e ≫ I) → InIdeal (σ := σ) a (e ≫ K) := by
  have key : ∀ (hs : I ≫ idealStage σ P = K ≫ idealStage σ P)
      (hb : I ≫ idealBase σ P = K ≫ idealBase σ P), Below (stagedIdeals σ P) I K ↔
        ∀ ⦃S : C⦄ (e : S ⟶ T) (a : S ⟶ P.carrier.total),
          InIdeal (σ := σ) a (e ≫ I) → InIdeal (σ := σ) a (e ≫ K) := by
    intro hs hb
    let w : T ⟶ 𝒩.N ⊗ X := I ≫ lift (idealStage σ P) (idealBase σ P)
    let I₀ := asFamily (A := idealDiagram σ P) I w rfl
    let K₀ := asFamily (A := idealDiagram σ P) K w
      ((comp_lift (K : T ⟶ (idealFamily σ P).left) (idealStage σ P) (idealBase σ P)).trans
        (by rw [← hs, ← hb]; exact (comp_lift _ _ _).symm))
    refine (below_ofFibres (monotoneRes_ideals σ P) I₀ K₀).trans ?_
    rw [ideal_relates]
    have e₁ : (I₀ ≫ (idealDiagramIso σ P).inv).left = I := Category.comp_id _
    have e₂ : (K₀ ≫ (idealDiagramIso σ P).inv).left = K := Category.comp_id _
    rw [e₁, e₂]
    exact Iff.rfl
  constructor
  · intro h
    exact ⟨h.stage, h.base, (key h.stage h.base).mp h⟩
  · rintro ⟨hs, hb, h⟩
    exact (key hs hb).mpr h

theorem separated_stagedIdeals : (stagedIdeals σ P).IsSeparated := by
  intro T I K h h'
  have k := (below_iff I K).mp h
  have k' := (below_iff K I).mp h'
  obtain ⟨hs, hb, h₁⟩ := below_stagedIdeals.mp k
  obtain ⟨-, -, h₂⟩ := below_stagedIdeals.mp k'
  exact hom_ext (ideal_ext hs hb fun S e a => ⟨h₁ e a, h₂ e a⟩)

end InverseDiagram

end EffectiveDomainTheory
