import EffectiveDomainTheory.DomainTheory.EffectivePoints
import EffectiveDomainTheory.DomainTheory.AdmittedIdeals

/-!
# The effective-point adjunction (Theorem 18.1, the adjunction)

The semidecidable upper predicates `UΣ P = Pos(P, Σ)` embed in `Up(P)`; a `Σ`-valued upper
predicate is semidecidable. The canonical observed preorder of a poset is `(P, clΣ(UΣ P))`, and
`FΣ P = T̂(P, clΣ(UΣ P)) = (Idl P, {u† | u ∈ clΣ(UΣ P)})` is the lifted free completion
applied to it: the family is determined before taking the ideal completion.

`PtΣ D` is the object of effective points with the order of `D` (Definition 14.1,
Proposition 14.2). When `Σ` is a dominance, every element of `P` is an effective point of
`(P, clΣ(UΣ P))` (Lemma 14.3), so a map of observed preorders `(P, clΣ(UΣ P)) → Y` factors
through `PtΣ Y`. Conversely `V f` is `Σ`-valued for a monotone `f : P → PtΣ Y` and an
observation `V`, hence semidecidable. This is an order isomorphism

  `OPreΣ((P, clΣ(UΣ P)), Y) ≅ Pos(P, PtΣ Y)`,

natural in both variables. Composing with the free extension of Proposition 13.6 gives the
internally enriched, locally ordered adjunction `FΣ ⊣ PtΣ` of Theorem 18.1: an effective Scott
map `FΣ P → D` restricts on principal ideals to a monotone `P → PtΣ D`, and a monotone map
into `PtΣ D` has a unique effective Scott extension.
-/

noncomputable section

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality IndexedLogic InternalLogic Points

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω Γ Δ : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}

/-! ## Semidecidable upper predicates inside `Up(P)` -/

namespace SemidecidableUpper

variable (σ)

/-- Semidecidable upper predicates are determined by their upper presheaves. -/
instance toUpper_mono (P : OmegaCat ρ) : Mono (toUpper σ P) where
  right_cancellation g h e := SemidecidableUpper.ext σ fun _ k p => Truth.ext fun _ d => by
    rw [comp_value, comp_value, ← mem_toUpper, ← mem_toUpper]
    simp only [Category.assoc, e]

/-- `UΣ P ⊆ Up(P)`. -/
def uppers (P : OmegaCat ρ) : Subobject (Upper.obj P).carrier := Subobject.mk (toUpper σ P)

variable {σ}

theorem factors_uppers {P : OmegaCat ρ} (U : Γ ⟶ (Upper.obj P).carrier) :
    (uppers σ P).Factors U ↔ ∃ u, u ≫ toUpper σ P = U := by
  rw [uppers, Subobject.mk_factors_iff]
  rfl

/-- `⟦p ∈ ↑u⟧ = i(u(p))`. -/
theorem value_toUpper {P : OmegaCat ρ} (u : Γ ⟶ (obj σ P).carrier) (p : Γ ⟶ P.carrier) :
    Points.value P p (u ≫ toUpper σ P) = ρ.homEquiv (value σ u p) :=
  eq_of_holds fun _ k => by
    rw [factors_value, ← Category.assoc, mem_toUpper, ← Truth.holds_comp, comp_value]

omit [CartesianMonoidalCategory C] [MonoidalClosed C] in
theorem admissible_homEquiv_iff (t : Γ ⟶ Ω) : Admissible ρ σ (ρ.homEquiv t) ↔ σ.Factors t := by
  refine (admissible_iff_factor (ρ := ρ) (S := σ) (ρ.homEquiv t)).trans ?_
  rw [Equiv.symm_apply_apply, factors_iff_arrow]

/-- Semidecidable upper predicates are `Σ`-valued. -/
theorem admissible_value_toUpper {P : OmegaCat ρ} (u : Γ ⟶ (obj σ P).carrier)
    (p : Γ ⟶ P.carrier) : Admissible ρ σ (Points.value P p (u ≫ toUpper σ P)) := by
  rw [value_toUpper, admissible_homEquiv_iff]
  exact Subobject.factors_comp_arrow _

/-- A `Σ`-valued upper predicate is semidecidable. -/
theorem factors_uppers_of_admissible {P : OmegaCat ρ} (U : Γ ⟶ (Upper.obj P).carrier)
    (h : Admissible ρ σ (Points.value P (fst P.carrier Γ) (snd P.carrier Γ ≫ U))) :
    (uppers σ P).Factors U := by
  obtain ⟨g, hg⟩ := (admissible_iff_factor ..).mp h
  have key : ∀ ⦃T : C⦄ (p : T ⟶ P.carrier) (e : T ⟶ Γ),
      Truth.Holds ρ (lift p e ≫ g ≫ σ.arrow) ↔ Upper.Mem P p (e ≫ U) := by
    intro T p e
    rw [hg, Truth.holds_name, factors_value, lift_fst, lift_snd_assoc]
  have hmono : IsMonotoneFamily σ P g := by
    intro T e p q hpq
    apply (Truth.relates_iff ρ _ _).mpr
    intro T' d hd
    rw [← Category.assoc, comp_lift, key] at hd ⊢
    exact Upper.upper P (P.reindex d hpq) hd
  refine (factors_uppers U).mpr ⟨encode σ P g hmono, ?_⟩
  apply Upper.ext P
  intro T e p
  rw [← Category.assoc, mem_toUpper, value_encode, key]

/-- `(↑v) f = ↑(v f)`. -/
theorem toUpper_comap {P Q : OmegaCat ρ} (f : P ⟶ Q) (v : Γ ⟶ (obj σ Q).carrier) :
    (v ≫ toUpper σ Q) ≫ Upper.comap f = comap σ f v ≫ toUpper σ P :=
  Upper.ext P fun _ e p => by
    rw [← Category.assoc e (v ≫ toUpper σ Q), Upper.mem_comap, ← Category.assoc e v,
      mem_toUpper, ← Category.assoc e (comap σ f v), mem_toUpper, value_comap]

theorem comap_uppers {P Q : OmegaCat ρ} (f : P ⟶ Q) {V : Γ ⟶ (Upper.obj Q).carrier}
    (hV : (uppers σ Q).Factors V) : (uppers σ P).Factors (V ≫ Upper.comap f) := by
  obtain ⟨v, rfl⟩ := (factors_uppers V).mp hV
  rw [toUpper_comap]
  exact (factors_uppers _).mpr ⟨_, rfl⟩

end SemidecidableUpper

namespace ObservedPreorder

/-! ## The canonical observed preorder `(P, clΣ(UΣ P))` -/

/-- The canonical observed preorder of a poset, observed by its semidecidable upper predicates. -/
abbrev canonical (P : OmegaCat ρ) : ObservedPreorder ρ σ where
  carrier := P
  obs := generated σ P (SemidecidableUpper.uppers σ P)
  isObservation := generated_isObservation _

/-- Every monotone map preserves semidecidable upper predicates by inverse image. -/
abbrev canonicalFunctor : OmegaCat ρ ⥤ ObservedPreorder ρ σ where
  obj P := canonical P
  map {P Q} f := homOfGenerators (canonical P) (SemidecidableUpper.uppers σ Q) f fun _ _ hV =>
    Subobject.factors_of_le _ (le_generated _) (SemidecidableUpper.comap_uppers f hV)
  map_id _ := hom_ext rfl
  map_comp _ _ := hom_ext rfl

@[simp] theorem canonicalFunctor_map {P Q : OmegaCat ρ} (f : P ⟶ Q) :
    (canonicalFunctor (σ := σ) |>.map f).map = f := rfl

/-! ## Effective points as a poset -/

/-- `PtΣ Y` with the order of `Y`. -/
abbrev ptCat (Y : ObservedPreorder ρ σ) : OmegaCat ρ := Y.carrier.induced Y.points.arrow

/-- The inclusion `j : PtΣ Y ↪ Y`. -/
abbrev ptIncl (Y : ObservedPreorder ρ σ) : ptCat Y ⟶ Y.carrier :=
  Y.carrier.inductionMap Y.points.arrow

/-- Proposition 14.2 with the induced orders: `PtΣ : OPreΣ ⥤ Pos`. -/
def ptFunctor : ObservedPreorder ρ σ ⥤ OmegaCat ρ where
  obj := ptCat
  map f := OmegaFunctor.ofArrow (pointsFunctor.map f) (by
    intro T x y h
    rw [OmegaCat.induced_relates] at h ⊢
    simpa only [Category.assoc, pointsFunctor_map_arrow, Subobject.factorThru_arrow] using
      f.map.map_rel h)
  map_id X := OmegaFunctor.ext (pointsFunctor.map_id X)
  map_comp f g := OmegaFunctor.ext (pointsFunctor.map_comp f g)

@[simp] theorem ptFunctor_map_arrow {X Y : ObservedPreorder ρ σ} (f : X ⟶ Y) :
    (ptFunctor.map f).arrow = pointsFunctor.map f := rfl

/-- Lemma 14.3: if `Σ` is a dominance, every element of `P` is an effective point of
`(P, clΣ(UΣ P))`. -/
theorem canonical_points (hD : IsDominance ρ σ) (P : OmegaCat ρ) :
    (canonical (σ := σ) P).points.Factors (𝟙 P.carrier) := by
  apply (factors_points_generated_iff hD (𝟙 P.carrier)).mpr
  intro T e U hU
  obtain ⟨u, rfl⟩ := (SemidecidableUpper.factors_uppers U).mp hU
  exact SemidecidableUpper.admissible_value_toUpper u _

/-- A map of observed preorders out of `(P, clΣ(UΣ P))` lands in effective points. -/
theorem factors_points_of_hom (hD : IsDominance ρ σ) {P : OmegaCat ρ}
    {Y : ObservedPreorder ρ σ} (f : canonical P ⟶ Y) : Y.points.Factors f.map.arrow := by
  obtain ⟨a, ha⟩ := (factors_iff_arrow _ _).mp (canonical_points hD P)
  obtain ⟨b, hb⟩ := (factors_iff_arrow _ _).mp (points_map_factors f)
  refine (factors_iff_arrow _ _).mpr ⟨a ≫ b, ?_⟩
  rw [Category.assoc, hb, ← Category.assoc, ha]
  exact Category.id_comp _

/-- A monotone map into effective points pulls observations back to `Σ`-valued, hence
semidecidable, upper predicates. -/
theorem obs_of_points {P : OmegaCat ρ} {Y : ObservedPreorder ρ σ} (g : P ⟶ ptCat Y)
    ⦃T : C⦄ (V : T ⟶ (Upper.obj Y.carrier).carrier) (hV : Y.obs.Factors V) :
    (canonical (σ := σ) P).obs.Factors (V ≫ Upper.comap (g ≫ ptIncl Y)) := by
  have h := (factors_points_iff (σ := σ) (P := Y.carrier) (O := Y.obs)
    ((fst P.carrier T ≫ g.arrow) ≫ Y.points.arrow)).mp (Subobject.factors_comp_arrow _) (𝟙 _)
    (snd P.carrier T ≫ V) (holds_precomp hV _)
  rw [Category.id_comp, Category.assoc] at h
  apply Subobject.factors_of_le _ (le_generated _)
  apply SemidecidableUpper.factors_uppers_of_admissible
  rw [← Category.assoc, ← value_comap]
  exact h

/-- The corestriction to effective points of a map out of `(P, clΣ(UΣ P))`. -/
def pointsLift (hD : IsDominance ρ σ) {P : OmegaCat ρ} {Y : ObservedPreorder ρ σ}
    (f : canonical P ⟶ Y) : P ⟶ ptCat Y :=
  OmegaFunctor.ofArrow (Y.points.factorThru f.map.arrow (factors_points_of_hom hD f)) (by
    intro T x y h
    apply (OmegaCat.induced_relates ..).mpr
    simp only [Category.assoc, Subobject.factorThru_arrow]
    exact f.map.map_rel h)

@[reassoc (attr := simp)] theorem pointsLift_arrow (hD : IsDominance ρ σ) {P : OmegaCat ρ}
    {Y : ObservedPreorder ρ σ} (f : canonical P ⟶ Y) :
    (pointsLift hD f).arrow ≫ Y.points.arrow = f.map.arrow :=
  Subobject.factorThru_arrow _ _ (factors_points_of_hom hD f)

/-- The map of observed preorders induced by a monotone map into effective points. -/
def pointsExt {P : OmegaCat ρ} {Y : ObservedPreorder ρ σ} (g : P ⟶ ptCat Y) :
    canonical P ⟶ Y :=
  ⟨g ≫ ptIncl Y, obs_of_points g⟩

@[simp] theorem pointsExt_map {P : OmegaCat ρ} {Y : ObservedPreorder ρ σ} (g : P ⟶ ptCat Y) :
    (pointsExt g).map = g ≫ ptIncl Y := rfl

/-- Theorem 18.1, first step: maps of observed preorders `(P, clΣ(UΣ P)) → Y` are exactly
the monotone maps `P → PtΣ Y`, as an order isomorphism. -/
def pointsEquiv (hD : IsDominance ρ σ) (P : OmegaCat ρ) (Y : ObservedPreorder ρ σ) :
    (canonical (σ := σ) P ⟶ Y) ≃o (P ⟶ ptCat Y) where
  toFun := pointsLift hD
  invFun := pointsExt
  left_inv f := hom_ext (OmegaFunctor.ext (pointsLift_arrow hD f))
  right_inv g := OmegaFunctor.ext ((cancel_mono Y.points.arrow).mp (pointsLift_arrow hD _))
  map_rel_iff' {f f'} := by
    change pointsLift hD f ≤ pointsLift hD f' ↔ f.map ≤ f'.map
    constructor
    · intro h T x
      have hx := (OmegaCat.induced_relates ..).mp (h x)
      simpa only [Category.assoc, pointsLift_arrow] using hx
    · intro h T x
      apply (OmegaCat.induced_relates ..).mpr
      simpa only [Category.assoc, pointsLift_arrow] using h x

@[simp] theorem pointsEquiv_apply (hD : IsDominance ρ σ) {P : OmegaCat ρ}
    {Y : ObservedPreorder ρ σ} (f : canonical P ⟶ Y) :
    pointsEquiv hD P Y f = pointsLift hD f := rfl

@[simp] theorem pointsEquiv_symm_apply (hD : IsDominance ρ σ) {P : OmegaCat ρ}
    {Y : ObservedPreorder ρ σ} (g : P ⟶ ptCat Y) :
    (pointsEquiv hD P Y).symm g = pointsExt g := rfl

/-- The adjunction `(P ↦ (P, clΣ(UΣ P))) ⊣ PtΣ` between posets and observed preorders. -/
def canonicalAdj (hD : IsDominance ρ σ) : canonicalFunctor (σ := σ) ⊣ ptFunctor (ρ := ρ) :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun P Y => (pointsEquiv hD P Y).toEquiv
      homEquiv_naturality_left_symm := fun {_ _ Y} f g => hom_ext (by
        change (f ≫ g) ≫ ptIncl Y = f ≫ g ≫ ptIncl Y
        exact Category.assoc _ _ _)
      homEquiv_naturality_right := fun {_ _ Y'} f g => OmegaFunctor.ext
        ((cancel_mono Y'.points.arrow).mp (by
          change (pointsLift hD (f ≫ g)).arrow ≫ Y'.points.arrow =
            ((pointsLift hD f).arrow ≫ pointsFunctor.map g) ≫ Y'.points.arrow
          rw [pointsLift_arrow, Category.assoc, pointsFunctor_map_arrow, pointsLift_arrow_assoc]
          rfl)) }

theorem canonicalAdj_homEquiv (hD : IsDominance ρ σ) (P : OmegaCat ρ)
    (Y : ObservedPreorder ρ σ) :
    (canonicalAdj hD).homEquiv P Y = (pointsEquiv hD P Y).toEquiv := by
  rw [canonicalAdj, Adjunction.mkOfHomEquiv_homEquiv]

end ObservedPreorder

open ObservedPreorder

/-! ## `FΣ ⊣ PtΣ` -/

variable (ρ σ) in
/-- `FΣ P = T̂(P, clΣ(UΣ P)) = (Idl P, {u† | u ∈ clΣ(UΣ P)})`, the semantic lifted free
completion of the canonical semidecidable upper predicates. -/
abbrev semanticFree : OmegaCat ρ ⥤ EffectiveDcpo ρ σ :=
  canonicalFunctor ⋙ ObservedPreorder.completionMonad.free

variable (ρ σ) in
/-- `PtΣ D`, the effective points of an effective dcpo, ordered as a subobject of `D`. -/
abbrev effectivePoints : EffectiveDcpo ρ σ ⥤ OmegaCat ρ :=
  ObservedPreorder.completionMonad.forget ⋙ ptFunctor

/-- **Theorem 18.1 (effective-point adjunction).** `FΣ ⊣ PtΣ`. -/
def effectivePointAdj (hD : IsDominance ρ σ) : semanticFree ρ σ ⊣ effectivePoints ρ σ :=
  (canonicalAdj hD).comp ObservedPreorder.completionMonad.adj

/-- Theorem 18.1: the hom-isomorphism of `FΣ ⊣ PtΣ`, restriction to principal ideals followed
by corestriction to effective points, is an order isomorphism. -/
def effectivePointHomIso (hD : IsDominance ρ σ) (P : OmegaCat ρ) (D : EffectiveDcpo ρ σ) :
    ((semanticFree ρ σ).obj P ⟶ D) ≃o (P ⟶ (effectivePoints ρ σ).obj D) :=
  (EffectiveDcpo.freeExtension (canonical P) D).trans (pointsEquiv hD P D.A)

theorem effectivePointAdj_homEquiv (hD : IsDominance ρ σ) (P : OmegaCat ρ)
    (D : EffectiveDcpo ρ σ) :
    (effectivePointAdj hD).homEquiv P D = (effectivePointHomIso hD P D).toEquiv := by
  rw [effectivePointAdj, Adjunction.comp_homEquiv]
  dsimp only
  rw [canonicalAdj_homEquiv]
  rfl

end EffectiveDomainTheory
