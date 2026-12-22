import EffectiveDomainTheory.FiniteInformation
import EffectiveDomainTheory.LiftedObservations
import EffectiveDomainTheory.RoundedSeparation

/-!
# Partial computation and positive predicate transformers (§33, Proposition 33.2)

Write `L D = D⊥` (`Partial.observedMonad`). A partial computation `D ⇀ E` is a Kleisli arrow
`f : D → L E`. For an observation `U` of `E`, its positive extension `U⁺` observes termination
together with the value (`Partial.positive`), and

  `f⋄ : O_E → O_D`,  `f⋄(U) = f*(U⁺)`  (`Partial.diamond`).

On upper predicates the same formula is `Partial.diamondUp`, and `f⋄(U)(x) ⇔ ∃y [f(x) = η y ∧
U(y)]` (`Partial.mem_diamondUp`).

*Proposition 33.2.*
* `(g ⋆ f)⋄ = f⋄ ∘ g⋄` and `(η_D)⋄ = id` (`Partial.diamond_kleisli`, `Partial.diamond_eta`;
  for the monad `Partial.observedMonad`, `Partial.diamond_kleisli'`, `Partial.diamond_eta'`),
  from `μ*(U⁺) = (U⁺)⁺`, `(L g)*(V⁺) = (g*V)⁺` and `η*(U⁺) = U`.
* `f⋄` preserves binary meets (`Partial.diamondUp_meet`) and joins of families,
  `f⋄(⋁ S) = ⋁ f⋄[S]` (`Partial.union_diamondUp`), in particular the overt-indexed joins of
  observations, which are computed in `Up`. The proof is existential interchange
  (`Partial.mem_union_diamondUp`).
* `f⋄(⊤)` is the domain observation `def f` (`Partial.mem_diamondUp_top`), so `f⋄` preserves
  the top observation exactly when `f` has everywhere true extent (`Partial.diamond_top_iff`,
  `Partial.diamond_top_iff_extent`).
* If `E` is searchable, `f ↦ f⋄` is faithful (`Partial.diamond_injective`): observations of a
  searchable `E` recover its order (`ObservedDcpo.relates_iff_obs_of_iso`, Proposition 20.5),
  so the positive observations separate `L E`. Searchability of `D` is not needed.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality IndexedLogic InternalLogic

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω Γ Δ T : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}

/-! ## Order recovery on a searchable domain -/

namespace ObservedDcpo

open ObservedPreorder (underlying)

/-- **Proposition 20.5** for a searchable `D ≅ D_r`: `x ≤ y ⇔ ∀U ∈ O_D [U(x) ⇒ U(y)]`. -/
theorem relates_iff_obs_of_iso {hD : IsDominance ρ σ} {R : ApproximationPresentation ρ}
    (hR : R.IsSearchable σ) {D : ObservedDcpo ρ σ} (iD : D ≅ R.observedCompletion hD)
    (x y : Γ ⟶ D.dcpo.A.carrier) :
    D.dcpo.A.relates x y ↔ ∀ ⦃T : C⦄ (e : T ⟶ Γ) (U : T ⟶ (Upper.obj D.dcpo.A).carrier),
      D.obs.Factors U → Upper.Mem D.dcpo.A (e ≫ x) U → Upper.Mem D.dcpo.A (e ≫ y) U := by
  constructor
  · intro h T e U _ hU
    exact Upper.upper D.dcpo.A (D.dcpo.A.reindex e h) hU
  · intro h
    have k : R.rounded.relates (x ≫ iD.hom.map.f.arrow) (y ≫ iD.hom.map.f.arrow) := by
      apply (R.relates_iff_obs hR _ _).mpr
      intro T e U hU hx
      have hU' : D.obs.Factors (U ≫ Upper.comap iD.hom.map.f) := iD.hom.preserves U hU
      have h' := h e _ hU'
      rw [Upper.mem_comap, Upper.mem_comap] at h'
      simpa only [Category.assoc] using h' (by simpa only [Category.assoc] using hx)
    have k' := iD.inv.map.f.map_rel k
    simpa only [Category.assoc, iso_hom_inv_arrow, Category.comp_id] using k'

end ObservedDcpo

namespace Partial

open PartialMapClassifier ObservedDcpo

variable {D E F : ObservedDcpo ρ σ}

/-! ## Positive extension on values -/

/-- `U⁺(s) ⇔ ∃y [s = η y ∧ U(y)]`, with a global witness: definedness descends along
covers. -/
theorem mem_positive_iff {P : OmegaCat ρ} (s : Γ ⟶ (omegaLift ρ P.carrier).obj)
    (U : Γ ⟶ (Upper.obj P).carrier) :
    Upper.Mem (obj (omegaLift ρ) P) s (U ≫ positive P) ↔
      ∃ y : Γ ⟶ P.carrier, s = y ≫ (omegaLift ρ P.carrier).defined ∧ Upper.Mem P y U := by
  constructor
  · intro h
    obtain ⟨y, hy⟩ := exists_value_of_locally
      (((mem_positive s U).mp h).map fun _ _ ⟨x, hx, _⟩ => ⟨x, hx⟩)
    refine ⟨y, hy, ?_⟩
    rw [hy, eta_mem_positive] at h
    exact h
  · rintro ⟨y, rfl, hy⟩
    exact (eta_mem_positive y U).mpr hy

/-! ## The positive predicate transformer -/

variable (E) in
/-- `U ↦ U⁺ : O_E → O_{LE}`. -/
def positiveObsMap : (E.obs : C) ⟶ ((observed E).obs : C) :=
  (observed E).obs.factorThru (E.obs.arrow ≫ positive E.dcpo.A)
    (positive_mem_observed E (Subobject.factors_self _ : E.obs.Factors E.obs.arrow))

@[reassoc (attr := simp)] theorem positiveObsMap_arrow :
    positiveObsMap E ≫ (observed E).obs.arrow = E.obs.arrow ≫ positive E.dcpo.A :=
  Subobject.factorThru_arrow _ _ _

/-- A Kleisli arrow `f : D → L E` as a map into the carrier of the lift. -/
def partialArrow (f : D ⟶ observed E) :
    D.dcpo.A.carrier ⟶ (omegaLift ρ E.dcpo.A.carrier).obj :=
  f.map.f.arrow

theorem partialArrow_def (f : D ⟶ observed E) : partialArrow f = f.map.f.arrow := rfl

/-- `f⋄ = f* ∘ (-)⁺` on upper predicates. -/
def diamondUp (f : D ⟶ observed E) :
    (Upper.obj E.dcpo.A).carrier ⟶ (Upper.obj D.dcpo.A).carrier :=
  positive E.dcpo.A ≫ Upper.comap f.map.f

/-- **The positive predicate transformer** `f⋄ : O_E → O_D`, `f⋄(U) = f*(U⁺)`. -/
def diamond (f : D ⟶ observed E) : (E.obs : C) ⟶ (D.obs : C) :=
  positiveObsMap E ≫ obsMap f

@[reassoc (attr := simp)] theorem diamond_arrow (f : D ⟶ observed E) :
    diamond f ≫ D.obs.arrow = E.obs.arrow ≫ diamondUp f := by
  rw [diamond, Category.assoc, obsMap_arrow, ← Category.assoc, positiveObsMap_arrow,
    Category.assoc, diamondUp]

/-- `f⋄(U)(x) ⇔ ∃y [f(x) = η y ∧ U(y)]`. -/
theorem mem_diamondUp (f : D ⟶ observed E) (x : Γ ⟶ D.dcpo.A.carrier)
    (U : Γ ⟶ (Upper.obj E.dcpo.A).carrier) :
    Upper.Mem D.dcpo.A x (U ≫ diamondUp f) ↔ ∃ y : Γ ⟶ E.dcpo.A.carrier,
      x ≫ partialArrow f = y ≫ (omegaLift ρ E.dcpo.A.carrier).defined ∧
        Upper.Mem E.dcpo.A y U := by
  rw [diamondUp, ← Category.assoc, Upper.mem_comap]
  exact mem_positive_iff (x ≫ partialArrow f) U

/-! ## The composition laws -/

theorem positiveObsMap_mult :
    positiveObsMap F ≫ obsMap (multObs F) =
      positiveObsMap F ≫ positiveObsMap (observed F) := by
  apply (cancel_mono (observed (observed F)).obs.arrow).mp
  rw [Category.assoc, obsMap_arrow, positiveObsMap_arrow_assoc, Category.assoc,
    positiveObsMap_arrow, positiveObsMap_arrow_assoc]
  change F.obs.arrow ≫ positive F.dcpo.A ≫ Upper.comap (mult isDominance_top (omegaLift ρ) F.dcpo.A)
    = F.obs.arrow ≫ positive F.dcpo.A ≫ positive (obj (omegaLift ρ) F.dcpo.A)
  rw [positive_comap_mult]

theorem positiveObsMap_map (g : E ⟶ observed F) :
    positiveObsMap (observed F) ≫ obsMap (mapObs g) =
      obsMap g ≫ positiveObsMap E := by
  apply (cancel_mono (observed E).obs.arrow).mp
  rw [Category.assoc, obsMap_arrow, positiveObsMap_arrow_assoc, Category.assoc,
    positiveObsMap_arrow, ← Category.assoc (obsMap g), obsMap_arrow, Category.assoc]
  change (observed F).obs.arrow ≫ positive (obj (omegaLift ρ) F.dcpo.A) ≫
      Upper.comap (map isDominance_top (omegaLift ρ) g.map.f) =
    (observed F).obs.arrow ≫ Upper.comap g.map.f ≫ positive E.dcpo.A
  rw [positive_comap_map]

/-- **Proposition 33.2**: `(g ⋆ f)⋄ = f⋄ ∘ g⋄`, where `g ⋆ f = μ ∘ L g ∘ f`. -/
theorem diamond_kleisli (f : D ⟶ observed E) (g : E ⟶ observed F) :
    diamond (f ≫ mapObs g ≫ multObs F) = diamond g ≫ diamond f := by
  rw [diamond, obsMap_comp, obsMap_comp]
  simp only [Category.assoc]
  rw [← Category.assoc (positiveObsMap F), positiveObsMap_mult, Category.assoc,
    ← Category.assoc (positiveObsMap (observed F)), positiveObsMap_map]
  simp only [diamond, Category.assoc]

/-- **Proposition 33.2**: `(η_D)⋄ = id_{O_D}`. -/
theorem diamond_eta : diamond (etaObs D) = 𝟙 _ := by
  apply (cancel_mono D.obs.arrow).mp
  rw [diamond_arrow, Category.id_comp, diamondUp]
  change D.obs.arrow ≫ positive D.dcpo.A ≫ Upper.comap (eta (omegaLift ρ) D.dcpo.A) = _
  rw [positive_comap_eta, Category.comp_id]

/-- The same laws for the monad structure `Partial.observedMonad`. -/
theorem diamond_kleisli' (f : D ⟶ (observedMonad ρ σ).obj E)
    (g : E ⟶ (observedMonad ρ σ).obj F) :
    diamond (f ≫ (observedMonad ρ σ).map g ≫ (observedMonad ρ σ).μ.app F) =
      diamond g ≫ diamond f :=
  diamond_kleisli f g

theorem diamond_eta' : diamond ((observedMonad ρ σ).η.app D) = 𝟙 _ :=
  diamond_eta

/-! ## Meets, joins and the top observation -/

/-- **Proposition 33.2**: `f⋄` preserves binary meets. -/
theorem diamondUp_meet (f : D ⟶ observed E) (U V : Γ ⟶ (Upper.obj E.dcpo.A).carrier) :
    (lift U V ≫ Upper.meet E.dcpo.A) ≫ diamondUp f =
      lift (U ≫ diamondUp f) (V ≫ diamondUp f) ≫ Upper.meet D.dcpo.A := by
  apply Upper.ext
  intro T e x
  have l : Upper.Mem D.dcpo.A x (e ≫ (lift U V ≫ Upper.meet E.dcpo.A) ≫ diamondUp f) ↔
      ∃ y : T ⟶ E.dcpo.A.carrier,
        x ≫ partialArrow f = y ≫ (omegaLift ρ E.dcpo.A.carrier).defined ∧
          (Upper.Mem E.dcpo.A y (e ≫ U) ∧ Upper.Mem E.dcpo.A y (e ≫ V)) := by
    rw [← Category.assoc, mem_diamondUp]
    refine exists_congr fun y => and_congr Iff.rfl ?_
    rw [← Category.assoc, comp_lift, Upper.mem_meet]
  have r : Upper.Mem D.dcpo.A x (e ≫ lift (U ≫ diamondUp f) (V ≫ diamondUp f) ≫
      Upper.meet D.dcpo.A) ↔
      Upper.Mem D.dcpo.A x ((e ≫ U) ≫ diamondUp f) ∧
        Upper.Mem D.dcpo.A x ((e ≫ V) ≫ diamondUp f) := by
    rw [← Category.assoc, comp_lift, Upper.mem_meet, Category.assoc, Category.assoc]
  rw [l, r, mem_diamondUp, mem_diamondUp]
  constructor
  · rintro ⟨y, hy, hU, hV⟩
    exact ⟨⟨y, hy, hU⟩, ⟨y, hy, hV⟩⟩
  · rintro ⟨⟨y, hy, hU⟩, ⟨y', hy', hV⟩⟩
    have hyy : y' = y := (cancel_mono _).mp (hy'.symm.trans hy)
    subst hyy
    exact ⟨y', hy, hU, hV⟩

/-- **Proposition 33.2**: `f⋄` preserves joins, `f⋄(⋁_{U ∈ S} U) = ⋁_{U ∈ S} f⋄(U)`; for an
overt family `S` of observations the join is an observation. -/
theorem mem_union_diamondUp (f : D ⟶ observed E)
    (S : Subobject ((Upper.obj E.dcpo.A).carrier ⊗ Γ)) (e : T ⟶ Γ) (x : T ⟶ D.dcpo.A.carrier) :
    Upper.Mem D.dcpo.A x (e ≫ Upper.union E.dcpo.A S ≫ diamondUp f) ↔
      Locally T (fun _ d => ∃ U, Family.Holds S U (d ≫ e) ∧
        Upper.Mem D.dcpo.A (d ≫ x) (U ≫ diamondUp f)) := by
  rw [← Category.assoc, mem_diamondUp]
  constructor
  · rintro ⟨y, hy, hm⟩
    rw [Upper.mem_union] at hm
    refine hm.map fun T' d ⟨U, hU, hyU⟩ => ⟨U, hU, ?_⟩
    rw [mem_diamondUp]
    exact ⟨d ≫ y, by rw [Category.assoc, hy, Category.assoc], hyU⟩
  · intro h
    obtain ⟨y, hy⟩ := exists_value_of_locally (a := x ≫ partialArrow f)
      (h.map fun T' d ⟨U, _, hx⟩ => by
        obtain ⟨y', hy', _⟩ := (mem_diamondUp f _ U).mp hx
        exact ⟨y', by rw [← Category.assoc, hy']⟩)
    refine ⟨y, hy, ?_⟩
    rw [Upper.mem_union]
    refine h.map fun T' d ⟨U, hU, hx⟩ => ⟨U, hU, ?_⟩
    obtain ⟨y', hy', hyU⟩ := (mem_diamondUp f _ U).mp hx
    have hyy : y' = d ≫ y := (cancel_mono _).mp (hy'.symm.trans (by
      rw [Category.assoc, hy, Category.assoc]))
    rw [← hyy]
    exact hyU

/-- **Proposition 33.2**: `f⋄(⋁ S) = ⋁ f⋄[S]`, the join of the image family. -/
theorem union_diamondUp (f : D ⟶ observed E) (S : Subobject ((Upper.obj E.dcpo.A).carrier ⊗ Γ)) :
    Upper.union E.dcpo.A S ≫ diamondUp f =
      Upper.union D.dcpo.A (Family.image (diamondUp f) S) :=
  Upper.ext _ fun _ e x =>
    (mem_union_diamondUp f S e x).trans (Upper.mem_union_image _ _ _ _ _).symm

/-- `f⋄(⊤)` is the domain observation `def f`. -/
theorem mem_diamondUp_top (f : D ⟶ observed E) (x : T ⟶ D.dcpo.A.carrier) :
    Upper.Mem D.dcpo.A x ((toUnit T ≫ Upper.top E.dcpo.A) ≫ diamondUp f) ↔
      ∃ y : T ⟶ E.dcpo.A.carrier,
        x ≫ partialArrow f = y ≫ (omegaLift ρ E.dcpo.A.carrier).defined := by
  rw [mem_diamondUp]
  exact ⟨fun ⟨y, hy, _⟩ => ⟨y, hy⟩, fun ⟨y, hy⟩ => ⟨y, hy, Upper.mem_top _ y _⟩⟩

/-- **Proposition 33.2**: `f⋄` preserves the top observation exactly when `f` has everywhere
true extent. -/
theorem diamond_top_iff (f : D ⟶ observed E) :
    Upper.top E.dcpo.A ≫ diamondUp f = Upper.top D.dcpo.A ↔
      ∀ ⦃T : C⦄ (x : T ⟶ D.dcpo.A.carrier), ∃ y : T ⟶ E.dcpo.A.carrier,
        x ≫ partialArrow f = y ≫ (omegaLift ρ E.dcpo.A.carrier).defined := by
  constructor
  · intro h T x
    have hx := Upper.mem_top D.dcpo.A x (toUnit T)
    rw [← h, ← Category.assoc] at hx
    exact (mem_diamondUp_top f x).mp hx
  · intro h
    apply Upper.ext
    intro T e x
    obtain rfl : e = toUnit T := toUnit_unique _ _
    rw [← Category.assoc, mem_diamondUp_top]
    exact ⟨fun _ => Upper.mem_top _ x _, fun _ => h x⟩

/-- The same, with the extent: `f⋄(⊤) = ⊤ ⇔ def f = ⊤`. -/
theorem diamond_top_iff_extent (f : D ⟶ observed E) :
    Upper.top E.dcpo.A ≫ diamondUp f = Upper.top D.dcpo.A ↔ extent (partialArrow f) = ⊤ := by
  rw [diamond_top_iff]
  constructor
  · intro h
    apply eq_of_holds
    intro T x
    simp only [holds_top, iff_true, factors_extent]
    exact h x
  · intro h T x
    exact (factors_extent _ x).mp (by rw [h]; exact Subobject.top_factors x)

/-! ## Faithfulness -/

/-- If `f⋄ = g⋄` then `f⋄(U)` and `g⋄(U)` agree on every observation `U`. -/
theorem mem_diamondUp_of_diamond_eq {f g : D ⟶ observed E} (h : diamond f = diamond g)
    (x : T ⟶ D.dcpo.A.carrier) (U : T ⟶ (Upper.obj E.dcpo.A).carrier) (hU : E.obs.Factors U) :
    Upper.Mem D.dcpo.A x (U ≫ diamondUp f) ↔ Upper.Mem D.dcpo.A x (U ≫ diamondUp g) := by
  have e : U ≫ diamondUp f = U ≫ diamondUp g := by
    rw [← Subobject.factorThru_arrow _ _ hU, Category.assoc, Category.assoc, ← diamond_arrow,
      ← diamond_arrow, h]
  rw [e]

/-- **Proposition 33.2**: for searchable `E`, `f ↦ f⋄` is faithful. -/
theorem diamond_injective {hD : IsDominance ρ σ} {R : ApproximationPresentation ρ}
    (hR : R.IsSearchable σ) (iE : E ≅ R.observedCompletion hD) {f g : D ⟶ observed E}
    (h : diamond f = diamond g) : f = g := by
  have half : ∀ {f g : D ⟶ observed E}, diamond f = diamond g →
      (obj (omegaLift ρ) E.dcpo.A).relates (partialArrow f) (partialArrow g) := by
    intro f g h
    apply (Partial.relates_iff _ _).mpr
    intro T e x hx
    have hdef := (mem_diamondUp_of_diamond_eq h e _ (obs_top E T)).mp
      ((mem_diamondUp_top f e).mpr ⟨x, hx⟩)
    obtain ⟨y, hy⟩ := (mem_diamondUp_top g e).mp hdef
    refine ⟨y, hy, (relates_iff_obs_of_iso hR iE x y).mpr fun T' d U hU hxU => ?_⟩
    have k := (mem_diamondUp_of_diamond_eq h (d ≫ e) U hU).mp
      ((mem_diamondUp f _ U).mpr ⟨d ≫ x, by rw [Category.assoc, hx, Category.assoc], hxU⟩)
    obtain ⟨y', hy', hyU⟩ := (mem_diamondUp g _ U).mp k
    have hyy : y' = d ≫ y := (cancel_mono _).mp (hy'.symm.trans (by
      rw [Category.assoc, hy, Category.assoc]))
    rw [← hyy]
    exact hyU
  have hsep : (observed E).dcpo.A.IsSeparated := Ideal.algebra_separated (observed E).dcpo
  have k : partialArrow f = partialArrow g := hsep (half h) (half h.symm)
  exact ObservedDcpo.hom_ext (OmegaFunctor.ext k)

end Partial

end EffectiveDomainTheory
