import EffectiveDomainTheory.PartialFunctions.PointsObservations
import EffectiveDomainTheory.Realizers.EffectiveBasisHomObjects
import EffectiveDomainTheory.DomainTheory.ObservationComparison
import EffectiveDomainTheory.PartialFunctions.AbstractRice

/-!
# Separation and the Chu representation (§31.2, Theorem 31.3)

**`Chu(E, Σ)`.** An object is a pairing `e : P × O → Σ`; a morphism
`(P, O, e) → (Q, V, d)` is a pair `f : P → Q`, `g : V → O` with `d(f(p), v) = e(p, g(v))`, that
is, the square `d ∘ (f × id) = e ∘ (id × g)` commutes (`ChuSpace`). The hom-object is the
subobject of `Q^P × O^V` on the pairs satisfying the equation (`ChuSpace.homLocus`); composition
of families (`ChuSpace.compPairs`, `ChuSpace.homComp`) makes `Chu(E, Σ)` an `E`-enriched category.

**The representation.** `D ↦ (P_D, O_D, Obs_D)` is a functor from observed dcpos to
`Chu(E, Σ)`, sending `F` to `(PF, F*)` (`chuFunctor`); the Chu condition is Proposition 14.2. On
hom-objects it is `chuHom : EDcpoΣ(D, E) → Chu(E, Σ)(D, E)`, built from the families
`F ↦ (PF, F*)`; it preserves enriched composition and identities (`homComp_chuHom`,
`homName_id_chuHom`).

**Separation.** For an effective basis `(B, r)` the basic points `β_D(b) = r(b)` are
effective, observations of `D_r` are determined by their traces on them (Proposition 19.6), so
`R_D : O_D → Σ^{P_D}` is monic (`AbstractBasis.restrictObs_mono`). This uses
generalized effective points only, never global points of `E`.

**Theorem 31.3.** Let `SearchΣ(E)` be the full subcategory of observed dcpos isomorphic to rounded
completions of effective bases (`ObservedDcpo.HasEffectiveBasis`, `ObservedDcpo.Bas`).
* Sufficiency: from a family of Chu morphisms `(f, g)` the matrix
  `m(b, c) = Obs_E(f β_D(b), δ_c)` (`rowFamily`) is rounded in its source variable
  (`rowFamily_rounded`), because by the Chu condition it is the trace of `g(δ_c)`; Theorem 20.1
  turns it into a family of effective maps (`chuExtension`) whose restriction to effective points
  is `f` (`valueAt_chuExtension`). Isomorphisms `D ≅ D_r`, `E ≅ E_s` are handled by Chu pre- and
  postcomposition (`ChuSpace.prePost`, `chuExtend`).
* Uniqueness of `F`: families agreeing on effective points agree on basic points, hence are equal
  (`family_ext_basic`, `family_ext_points`, `eq_of_ptMap_eq`).
* `g = F*`: since `R_D` is monic (`gval_eq_comapAt`, `eq_obsMap_of_square`).
* The square (31.2) is the Chu condition (`square_iff`); the extension criterion is
  `extends_iff`.
* Enriched full faithfulness: `chuHom D E` is an isomorphism (`isIso_chuHom`), and the ordinary
  functor `SearchΣ(E) → Chu(E, Σ)` is fully faithful (`basChuFullyFaithful`).

All constructions are carried out for families in an arbitrary parameter context `Γ`, which is
what identifies the internal hom-objects.
-/
noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality IndexedLogic OmegaCat

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω Γ Δ T : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}

/-! ## `Chu(E, Σ)` -/

variable (C) in
/-- An object of `Chu(E, Σ)`: a pairing `e : P × O → Σ`. -/
structure ChuSpace (σ : Subobject Ω) where
  /-- The points. -/
  P : C
  /-- The observations. -/
  O : C
  /-- The pairing `e : P × O → Σ`. -/
  pair : P ⊗ O ⟶ (σ : C)

namespace ChuSpace

/-- A morphism `(f, g) : (P, O, e) → (Q, V, d)`: `f : P → Q` and `g : V → O` with
`d ∘ (f × id) = e ∘ (id × g)`. -/
@[ext] structure Hom (X Y : ChuSpace C σ) where
  /-- The map of points. -/
  f : X.P ⟶ Y.P
  /-- The map of observations, in the opposite direction. -/
  g : Y.O ⟶ X.O
  w : lift (fst _ _ ≫ f) (snd _ _) ≫ Y.pair = lift (fst _ _) (snd _ _ ≫ g) ≫ X.pair

variable {X Y Z : ChuSpace C σ}

omit [Regular C] [MonoidalClosed C] in
/-- The Chu condition at generalized elements: `d(f(p), v) = e(p, g(v))`. -/
theorem Hom.w_apply (h : Hom X Y) (p : T ⟶ X.P) (v : T ⟶ Y.O) :
    lift (p ≫ h.f) v ≫ Y.pair = lift p (v ≫ h.g) ≫ X.pair := by
  have e := congrArg (lift p v ≫ ·) h.w
  simpa only [comp_lift_assoc, lift_fst_assoc, lift_snd_assoc, lift_fst, lift_snd] using e

/-- A Chu morphism from the condition at generalized elements. -/
def Hom.mk' (f : X.P ⟶ Y.P) (g : Y.O ⟶ X.O)
    (w : ∀ ⦃T : C⦄ (p : T ⟶ X.P) (v : T ⟶ Y.O),
      lift (p ≫ f) v ≫ Y.pair = lift p (v ≫ g) ≫ X.pair) : Hom X Y :=
  ⟨f, g, w (fst _ _) (snd _ _)⟩

instance : Category (ChuSpace C σ) where
  Hom := Hom
  id X := Hom.mk' (𝟙 _) (𝟙 _) fun _ p v => by rw [Category.comp_id, Category.comp_id]
  comp a b := Hom.mk' (a.f ≫ b.f) (b.g ≫ a.g) fun _ p v => by
    rw [← Category.assoc, b.w_apply, ← Category.assoc, a.w_apply]
  id_comp a := Hom.ext (Category.id_comp a.f) (Category.comp_id a.g)
  comp_id a := Hom.ext (Category.comp_id a.f) (Category.id_comp a.g)
  assoc a b c := Hom.ext (Category.assoc a.f b.f c.f) (Category.assoc c.g b.g a.g).symm

omit [Regular C] [MonoidalClosed C] in
@[ext] theorem hom_ext {a b : X ⟶ Y} (hf : a.f = b.f) (hg : a.g = b.g) : a = b :=
  Hom.ext hf hg

omit [Regular C] [MonoidalClosed C] in
@[simp] theorem id_f (X : ChuSpace C σ) : (𝟙 X : X ⟶ X).f = 𝟙 X.P := rfl

omit [Regular C] [MonoidalClosed C] in
@[simp] theorem id_g (X : ChuSpace C σ) : (𝟙 X : X ⟶ X).g = 𝟙 X.O := rfl

omit [Regular C] [MonoidalClosed C] in
@[simp] theorem comp_f (a : X ⟶ Y) (b : Y ⟶ Z) : (a ≫ b).f = a.f ≫ b.f := rfl

omit [Regular C] [MonoidalClosed C] in
@[simp] theorem comp_g (a : X ⟶ Y) (b : Y ⟶ Z) : (a ≫ b).g = b.g ≫ a.g := rfl

/-! ### The hom-object -/

/-- The object `Q^P × O^V` of candidate pairs. -/
abbrev Pairs (X Y : ChuSpace C σ) : C := (ihom X.P).obj Y.P ⊗ (ihom Y.O).obj X.O

/-- `((p, v), (f, g)) ↦ d(f(p), v)`. -/
private abbrev leftPairing (X Y : ChuSpace C σ) : (X.P ⊗ Y.O) ⊗ Pairs X Y ⟶ (σ : C) :=
  lift (lift (fst _ _ ≫ fst _ _) (snd _ _ ≫ fst _ _) ≫ (ihom.ev X.P).app Y.P)
    (fst _ _ ≫ snd _ _) ≫ Y.pair

/-- `((p, v), (f, g)) ↦ e(p, g(v))`. -/
private abbrev rightPairing (X Y : ChuSpace C σ) : (X.P ⊗ Y.O) ⊗ Pairs X Y ⟶ (σ : C) :=
  lift (fst _ _ ≫ fst _ _)
    (lift (fst _ _ ≫ snd _ _) (snd _ _ ≫ snd _ _) ≫ (ihom.ev Y.O).app X.O) ≫ X.pair

/-- **The hom-object of `Chu(E, Σ)`**: the pairs `(f, g)` with `d(f(p), v) = e(p, g(v))`. -/
def homLocus (X Y : ChuSpace C σ) : Subobject (Pairs X Y) :=
  equalizerSubobject (MonoidalClosed.curry (leftPairing X Y))
    (MonoidalClosed.curry (rightPairing X Y))

theorem factors_homLocus_iff (h : Γ ⟶ Pairs X Y) :
    (homLocus X Y).Factors h ↔ ∀ ⦃T : C⦄ (e : T ⟶ Γ) (p : T ⟶ X.P) (v : T ⟶ Y.O),
      lift (lift p (e ≫ h ≫ fst _ _) ≫ (ihom.ev X.P).app Y.P) v ≫ Y.pair =
        lift p (lift v (e ≫ h ≫ snd _ _) ≫ (ihom.ev Y.O).app X.O) ≫ X.pair := by
  have key : ∀ ⦃T : C⦄ (e : T ⟶ Γ) (q : T ⟶ X.P ⊗ Y.O),
      (lift q (e ≫ h ≫ MonoidalClosed.curry (leftPairing X Y)) ≫ (ihom.ev _).app _ =
        lift q (e ≫ h ≫ MonoidalClosed.curry (rightPairing X Y)) ≫ (ihom.ev _).app _) ↔
      lift (lift (q ≫ fst _ _) (e ≫ h ≫ fst _ _) ≫ (ihom.ev X.P).app Y.P) (q ≫ snd _ _) ≫
          Y.pair =
        lift (q ≫ fst _ _) (lift (q ≫ snd _ _) (e ≫ h ≫ snd _ _) ≫ (ihom.ev Y.O).app X.O) ≫
          X.pair := by
    intro T e q
    rw [← Category.assoc e h, Code.curry_ev, ← Category.assoc e h, Code.curry_ev]
    simp only [comp_lift_assoc, lift_fst_assoc, lift_snd_assoc, Category.assoc]
  rw [homLocus, equalizerSubobject_factors_iff]
  constructor
  · intro hh T e p v
    have := (key e (lift p v)).mp (by rw [hh])
    simpa only [lift_fst, lift_snd] using this
  · intro hh
    apply Code.ext
    intro T e q
    rw [← Category.assoc e h, ← Category.assoc e h]
    have := (key e q)
    simp only [Category.assoc] at this ⊢
    exact this.mpr (hh e _ _)

/-- The point part `p ↦ f_γ(p)` of a family `h` of candidate pairs. -/
abbrev fval (h : Γ ⟶ Pairs X Y) (γ : T ⟶ Γ) (p : T ⟶ X.P) : T ⟶ Y.P :=
  lift p (γ ≫ h ≫ fst _ _) ≫ (ihom.ev X.P).app Y.P

/-- The observation part `v ↦ g_γ(v)` of a family `h` of candidate pairs. -/
abbrev gval (h : Γ ⟶ Pairs X Y) (γ : T ⟶ Γ) (v : T ⟶ Y.O) : T ⟶ X.O :=
  lift v (γ ≫ h ≫ snd _ _) ≫ (ihom.ev Y.O).app X.O

omit [Regular C] in
theorem comp_fval (h : Γ ⟶ Pairs X Y) (γ : T ⟶ Γ) (p : T ⟶ X.P) (d : Δ ⟶ T) :
    d ≫ fval h γ p = fval h (d ≫ γ) (d ≫ p) := by
  simp only [fval, ← Category.assoc, comp_lift]

omit [Regular C] in
theorem comp_gval (h : Γ ⟶ Pairs X Y) (γ : T ⟶ Γ) (v : T ⟶ Y.O) (d : Δ ⟶ T) :
    d ≫ gval h γ v = gval h (d ≫ γ) (d ≫ v) := by
  simp only [gval, ← Category.assoc, comp_lift]

/-- The Chu condition for a family in the hom-object: `d(f_γ(p), v) = e(p, g_γ(v))`. -/
theorem fval_pair {h : Γ ⟶ Pairs X Y} (hh : (homLocus X Y).Factors h) (γ : T ⟶ Γ)
    (p : T ⟶ X.P) (v : T ⟶ Y.O) :
    lift (fval h γ p) v ≫ Y.pair = lift p (gval h γ v) ≫ X.pair :=
  (factors_homLocus_iff h).mp hh γ p v

omit [Regular C] in
theorem fval_comp (k : Γ ⟶ Δ) (h : Δ ⟶ Pairs X Y) (γ : T ⟶ Γ) (p : T ⟶ X.P) :
    fval (k ≫ h) γ p = fval h (γ ≫ k) p := by
  simp only [fval, Category.assoc]

omit [Regular C] in
theorem gval_comp (k : Γ ⟶ Δ) (h : Δ ⟶ Pairs X Y) (γ : T ⟶ Γ) (v : T ⟶ Y.O) :
    gval (k ≫ h) γ v = gval h (γ ≫ k) v := by
  simp only [gval, Category.assoc]

omit [Regular C] in
/-- Families of candidate pairs are determined by their point and observation parts. -/
theorem pairs_ext {h h' : Γ ⟶ Pairs X Y}
    (hf : ∀ ⦃T : C⦄ (γ : T ⟶ Γ) (p : T ⟶ X.P), fval h γ p = fval h' γ p)
    (hg : ∀ ⦃T : C⦄ (γ : T ⟶ Γ) (v : T ⟶ Y.O), gval h γ v = gval h' γ v) : h = h' := by
  apply CartesianMonoidalCategory.hom_ext
  · exact Code.ext fun T e p => by simpa only [Category.assoc] using hf e p
  · exact Code.ext fun T e v => by simpa only [Category.assoc] using hg e v

variable {X' Y' : ChuSpace C σ}

/-- Pre- and postcomposition on candidate pairs, `(f, g) ↦ (b.f ∘ f ∘ a.f, a.g ∘ g ∘ b.g)`. -/
def prePost (a : X' ⟶ X) (b : Y ⟶ Y') : Pairs X Y ⟶ Pairs X' Y' :=
  lift (fst _ _ ≫ Code.pre a.f ≫ Code.post b.f) (snd _ _ ≫ Code.pre b.g ≫ Code.post a.g)

omit [Regular C] in
theorem fval_prePost (a : X' ⟶ X) (b : Y ⟶ Y') (h : Γ ⟶ Pairs X Y) (γ : T ⟶ Γ) (p : T ⟶ X'.P) :
    fval (h ≫ prePost a b) γ p = fval h γ (p ≫ a.f) ≫ b.f := by
  change lift p (γ ≫ (h ≫ lift (fst _ _ ≫ Code.pre a.f ≫ Code.post b.f) _) ≫ fst _ _) ≫ _ = _
  rw [Category.assoc h, lift_fst, ← Category.assoc h, ← Category.assoc γ, ← Category.assoc,
    Code.post_ev, ← Category.assoc γ, Code.pre_ev, Category.assoc γ]

omit [Regular C] in
theorem gval_prePost (a : X' ⟶ X) (b : Y ⟶ Y') (h : Γ ⟶ Pairs X Y) (γ : T ⟶ Γ) (v : T ⟶ Y'.O) :
    gval (h ≫ prePost a b) γ v = gval h γ (v ≫ b.g) ≫ a.g := by
  change lift v (γ ≫ (h ≫ lift _ (snd _ _ ≫ Code.pre b.g ≫ Code.post a.g)) ≫ snd _ _) ≫ _ = _
  rw [Category.assoc h, lift_snd, ← Category.assoc h, ← Category.assoc γ, ← Category.assoc,
    Code.post_ev, ← Category.assoc γ, Code.pre_ev, Category.assoc γ]

/-- Pre- and postcomposition preserve the Chu condition. -/
theorem prePost_factors (a : X' ⟶ X) (b : Y ⟶ Y') {h : Γ ⟶ Pairs X Y}
    (hh : (homLocus X Y).Factors h) : (homLocus X' Y').Factors (h ≫ prePost a b) := by
  refine (factors_homLocus_iff _).mpr fun T e p v => ?_
  change lift (fval (h ≫ prePost a b) e p) v ≫ Y'.pair =
    lift p (gval (h ≫ prePost a b) e v) ≫ X'.pair
  rw [fval_prePost, gval_prePost, Hom.w_apply b, fval_pair hh, ← Hom.w_apply a]

end ChuSpace

/-! ## The Chu representation of observed dcpos -/

namespace ObservedDcpo

open Points ObservedPreorder

/-- `(P_D, O_D, Obs_D)`. -/
@[simps] def toChu (D : ObservedDcpo ρ σ) : ChuSpace C σ where
  P := (underlying D).points
  O := D.obs
  pair := lift (snd _ _) (fst _ _) ≫ observe σ D.dcpo.A D.obs

theorem toChu_pair_apply (D : ObservedDcpo ρ σ) (x : T ⟶ ((underlying D).points : C))
    (U : T ⟶ (D.obs : C)) : lift x U ≫ (toChu D).pair = lift U x ≫ observe σ D.dcpo.A D.obs := by
  rw [toChu_pair, ← Category.assoc, comp_lift, lift_fst, lift_snd]

/-- Inverse image of observations `F* : O_E → O_D` along an effective map. -/
abbrev obsMap {D E : ObservedDcpo ρ σ} (F : D ⟶ E) : (E.obs : C) ⟶ (D.obs : C) :=
  obsComap (X := toObservedPreorder.obj D) (Y := toObservedPreorder.obj E)
    (toObservedPreorder.map F)

theorem obsMap_arrow {D E : ObservedDcpo ρ σ} (F : D ⟶ E) :
    obsMap F ≫ D.obs.arrow = E.obs.arrow ≫ Upper.comap F.map.f :=
  obsComap_arrow _

theorem obsMap_id (D : ObservedDcpo ρ σ) : obsMap (𝟙 D) = 𝟙 _ :=
  obsComap_id (toObservedPreorder.obj D)

theorem obsMap_comp {D E K : ObservedDcpo ρ σ} (F : D ⟶ E) (G : E ⟶ K) :
    obsMap (F ≫ G) = obsMap G ≫ obsMap F :=
  obsComap_comp (X := toObservedPreorder.obj D) (Y := toObservedPreorder.obj E)
    (Z := toObservedPreorder.obj K) (toObservedPreorder.map F) (toObservedPreorder.map G)

/-- The restriction of an effective map to effective points, `PF : P_D → P_E`. -/
abbrev ptMap' {D E : ObservedDcpo ρ σ} (F : D ⟶ E) :
    ((underlying D).points : C) ⟶ ((underlying E).points : C) :=
  pointsFunctor.map F

/-- Proposition 14.2 for observed dcpos. -/
theorem observe_ptMap {D E : ObservedDcpo ρ σ} (F : D ⟶ E) (V : T ⟶ (E.obs : C))
    (x : T ⟶ ((underlying D).points : C)) :
    lift V (x ≫ ptMap' F) ≫ observe σ E.dcpo.A E.obs =
      lift (V ≫ obsMap F) x ≫ observe σ D.dcpo.A D.obs :=
  observe_map (X := toObservedPreorder.obj D) (Y := toObservedPreorder.obj E)
    (toObservedPreorder.map F) V x

variable (ρ σ) in
/-- **The Chu representation** `D ↦ (P_D, O_D, Obs_D)`, `F ↦ (PF, F*)`. The Chu condition is
Proposition 14.2: `Obs_E(PF(x), V) = Obs_D(x, F*V)`. -/
@[simps] def chuFunctor : ObservedDcpo ρ σ ⥤ ChuSpace C σ where
  obj := toChu
  map {D E} F := ChuSpace.Hom.mk' (ptMap' F) (obsMap F) fun _ x V => by
    rw [toChu_pair_apply, toChu_pair_apply]
    exact observe_ptMap F V x
  map_id D := by
    ext
    · exact CategoryTheory.Functor.map_id pointsFunctor D
    · exact obsMap_id D
  map_comp F G := by
    ext
    · exact CategoryTheory.Functor.map_comp pointsFunctor F G
    · exact obsMap_comp F G

end ObservedDcpo

/-! ## Comparing pairings -/

namespace Points

variable {P P' : OmegaCat ρ} {O : Subobject (Upper.obj P).carrier}
  {O' : Subobject (Upper.obj P').carrier}

/-- Two values of pairings agree exactly when the two memberships agree in every context. -/
theorem observe_eq_iff (U : Γ ⟶ (O : C)) (x : Γ ⟶ (points σ P O : C)) (U' : Γ ⟶ (O' : C))
    (x' : Γ ⟶ (points σ P' O' : C)) :
    lift U x ≫ observe σ P O = lift U' x' ≫ observe σ P' O' ↔
      ∀ ⦃T : C⦄ (k : T ⟶ Γ), Upper.Mem P (k ≫ x ≫ (points σ P O).arrow) (k ≫ U ≫ O.arrow) ↔
        Upper.Mem P' (k ≫ x' ≫ (points σ P' O').arrow) (k ≫ U' ≫ O'.arrow) := by
  rw [← cancel_mono σ.arrow, Category.assoc, Category.assoc, observe_value, observe_value,
    Equiv.apply_eq_iff_eq]
  constructor
  · intro h T k
    rw [← factors_value, ← factors_value, h]
  · intro h
    exact eq_of_holds fun T k => by
      rw [factors_value, factors_value]
      exact h k

end Points

/-! ## Separation (§31.2) -/

namespace AbstractBasis

open Points ObservedDcpo ObservedPreorder

variable {hD : IsDominance ρ σ} {R : AbstractBasis ρ}

/-- **Proposition 19.6**, pointwise: an observation of `D_r` holds at `I` exactly when it holds
at some basic point `r(b)` with `b ∈ I`. -/
theorem mem_obs_iff_basic {U : Γ ⟶ (Upper.obj R.rounded).carrier} (hU : (R.obs σ).Factors U)
    (I : Γ ⟶ R.rounded.carrier) :
    Upper.Mem R.rounded I U ↔ Locally Γ (fun T e => ∃ b : T ⟶ R.B.carrier,
      R.Mem b (e ≫ I) ∧ Upper.Mem R.rounded (b ≫ R.basic.arrow) (e ≫ U)) := by
  have hs : R.scottLocus.Factors U :=
    (Upper.factors_scottLocus (D := R.completion) U).mpr ((R.factors_obs_iff U).mp hU).1
  have hU' : Upper.Mem R.rounded I U ↔
      Upper.Mem R.rounded I ((U ≫ R.traceMap.arrow) ≫ R.extensionMap.arrow) := by
    rw [Category.assoc, R.traceMap_extensionMap hs]
  rw [hU', mem_extensionMap]
  constructor
  · exact fun h => h.map fun T e ⟨b, hb, hm⟩ => ⟨b, hb,
      (R.mem_traceMap b (e ≫ U)).mp (by simpa only [Category.assoc] using hm)⟩
  · exact fun h => h.map fun T e ⟨b, hb, hm⟩ => ⟨b, hb, by
      simpa only [Category.assoc] using (R.mem_traceMap b (e ≫ U)).mpr hm⟩

/-- An upper predicate holding at `r(b)` holds at every `I ∋ b`. -/
theorem mem_of_basic {U : Γ ⟶ (Upper.obj R.rounded).carrier} {b : Γ ⟶ R.B.carrier}
    {I : Γ ⟶ R.rounded.carrier} (hb : R.Mem b I)
    (h : Upper.Mem R.rounded (b ≫ R.basic.arrow) U) : Upper.Mem R.rounded I U :=
  Upper.upper R.rounded (R.basic_le hb) h

/-- Observations of `D_r` are determined by their traces on basic points
(Proposition 19.6). -/
theorem obs_ext {U U' : Γ ⟶ (R.obs σ : C)}
    (h : ∀ ⦃T : C⦄ (e : T ⟶ Γ) (b : T ⟶ R.B.carrier),
      Upper.Mem R.rounded (b ≫ R.basic.arrow) (e ≫ U ≫ (R.obs σ).arrow) ↔
        Upper.Mem R.rounded (b ≫ R.basic.arrow) (e ≫ U' ≫ (R.obs σ).arrow)) : U = U' := by
  apply (cancel_mono (R.obs σ).arrow).mp
  apply Upper.ext
  intro T e I
  have hU : (R.obs σ).Factors (e ≫ U ≫ (R.obs σ).arrow) := by
    rw [← Category.assoc]
    exact Subobject.factors_comp_arrow _
  have hU' : (R.obs σ).Factors (e ≫ U' ≫ (R.obs σ).arrow) := by
    rw [← Category.assoc]
    exact Subobject.factors_comp_arrow _
  rw [mem_obs_iff_basic hU, mem_obs_iff_basic hU']
  constructor
  · exact fun k => k.map fun S d ⟨b, hb, hm⟩ => ⟨b, hb, by
      simpa only [Category.assoc] using (h (d ≫ e) b).mp (by simpa only [Category.assoc] using hm)⟩
  · exact fun k => k.map fun S d ⟨b, hb, hm⟩ => ⟨b, hb, by
      simpa only [Category.assoc] using (h (d ≫ e) b).mpr (by simpa only [Category.assoc] using hm)⟩

/-- The basic-point map `β_D : B → P_D`, `b ↦ r(b)` (`basicPoint`), on underlying objects. It
is defined because the approximation relation is `Σ`-valued. -/
@[reassoc (attr := simp)] theorem basicPoint_arrow_points (hR : R.IsEffective σ) :
    (R.basicPoint hD hR).arrow ≫ (underlying (R.observedCompletion hD)).points.arrow =
      R.basic.arrow :=
  congrArg OmegaFunctor.arrow (R.basicPoint_ptIncl hD hR)

/-- **`R_D` is monic** when `D` has an effective basis: an observation is determined by its
composite with `β_D` (Proposition 19.6). This is separation by a family of generalized effective
points; it does not use global points. -/
theorem restrictObs_mono (hR : R.IsEffective σ) :
    Mono (restrictObs (underlying (R.observedCompletion hD))) := by
  constructor
  intro T U U' hUU
  apply obs_ext
  intro S e b
  let X := underlying (R.observedCompletion hD)
  let x : S ⟶ (X.points : C) := b ≫ (R.basicPoint hD hR).arrow
  have h : lift (e ≫ U) x ≫ observe σ X.carrier X.obs =
      lift (e ≫ U') x ≫ observe σ X.carrier X.obs := by
    rw [← restrictObs_ev X (e ≫ U) x, ← restrictObs_ev X (e ≫ U') x, Category.assoc,
      Category.assoc, hUU]
  have h' := (observe_eq_iff _ _ _ _).mp h (𝟙 S)
  simp only [Category.id_comp, Category.assoc, x] at h'
  rw [← basicPoint_arrow_points hR]
  exact h'

/-- Effective points of `D_r` are separated by the coordinate observations. -/
theorem points_ext {x y : Γ ⟶ ((underlying (R.observedCompletion hD)).points : C)}
    (h : ∀ ⦃T : C⦄ (e : T ⟶ Γ) (c : T ⟶ R.B.carrier),
      R.Mem c (e ≫ x ≫ (underlying (R.observedCompletion hD)).points.arrow) ↔
        R.Mem c (e ≫ y ≫ (underlying (R.observedCompletion hD)).points.arrow)) : x = y :=
  (cancel_mono _).mp (R.rounded_ext h)

/-- The coordinate observation `δ_c(I) = I(c)` as a generalized element of `O_r`. -/
def coordObs (hR : R.IsEffective σ) (c : Γ ⟶ R.B.carrier) : Γ ⟶ (R.obs σ : C) :=
  (R.obs σ).factorThru (c ≫ R.coordinate) (R.coordinate_mem_obs_at hR c)

@[reassoc (attr := simp)] theorem coordObs_arrow (hR : R.IsEffective σ) (c : Γ ⟶ R.B.carrier) :
    coordObs hR c ≫ (R.obs σ).arrow = c ≫ R.coordinate :=
  Subobject.factorThru_arrow _ _ _

theorem comp_coordObs (hR : R.IsEffective σ) (c : Γ ⟶ R.B.carrier) (d : Δ ⟶ Γ) :
    d ≫ coordObs hR c = coordObs hR (d ≫ c) := by
  apply (cancel_mono (R.obs σ).arrow).mp
  rw [Category.assoc, coordObs_arrow, coordObs_arrow, Category.assoc]

theorem mem_coordObs (hR : R.IsEffective σ) (c : Γ ⟶ R.B.carrier) (I : Γ ⟶ R.rounded.carrier) :
    Upper.Mem R.rounded I (coordObs hR c ≫ (R.obs σ).arrow) ↔ R.Mem c I := by
  rw [coordObs_arrow, mem_coordinate]

end AbstractBasis

/-! ## The extension of a Chu morphism (proof of Theorem 31.3) -/

namespace AbstractBasis

open Points ObservedDcpo ObservedPreorder ChuSpace

variable {hD : IsDominance ρ σ} {R S : AbstractBasis ρ}

section Extension

variable (hR : R.IsEffective σ) (hS : S.IsEffective σ)
  {h : Γ ⟶ Pairs (toChu (R.observedCompletion hD)) (toChu (S.observedCompletion hD))}
  (hh : (homLocus (toChu (R.observedCompletion hD)) (toChu (S.observedCompletion hD))).Factors h)

include hh in
/-- The Chu condition as an equation of pairings: `Obs_E(f_γ(x), V) = Obs_D(x, g_γ(V))`. -/
theorem chu_observe (γ : T ⟶ Γ)
    (x : T ⟶ ((underlying (R.observedCompletion hD)).points : C))
    (V : T ⟶ ((S.observedCompletion hD).obs : C)) :
    lift V (fval h γ x) ≫ observe σ (S.observedCompletion hD).dcpo.A (S.observedCompletion hD).obs =
      lift (gval h γ V) x ≫
        observe σ (R.observedCompletion hD).dcpo.A (R.observedCompletion hD).obs := by
  rw [← toChu_pair_apply (S.observedCompletion hD), ← toChu_pair_apply (R.observedCompletion hD)]
  exact fval_pair hh γ x V

include hh in
/-- Membership form of the Chu condition: `V(f_γ(x)) ⇔ (g_γ V)(x)`. -/
theorem mem_fval_obs_iff (γ : T ⟶ Γ)
    (x : T ⟶ ((underlying (R.observedCompletion hD)).points : C))
    (V : T ⟶ ((S.observedCompletion hD).obs : C)) :
    Upper.Mem S.rounded (fval h γ x ≫ (underlying (S.observedCompletion hD)).points.arrow)
        (V ≫ (S.obs σ).arrow) ↔
      Upper.Mem R.rounded (x ≫ (underlying (R.observedCompletion hD)).points.arrow)
        (gval h γ V ≫ (R.obs σ).arrow) := by
  have k := (observe_eq_iff _ _ _ _).mp (chu_observe hh γ x V) (𝟙 T)
  simp only [Category.id_comp] at k
  exact k

include hh in
/-- **The transfer**: `c ∈ f_γ(x) ⇔ x ∈ g_γ(δ_c)`. -/
theorem mem_fval_iff (γ : T ⟶ Γ) (x : T ⟶ ((underlying (R.observedCompletion hD)).points : C))
    (c : T ⟶ S.B.carrier) :
    S.Mem c (fval h γ x ≫ (underlying (S.observedCompletion hD)).points.arrow) ↔
      Upper.Mem R.rounded (x ≫ (underlying (R.observedCompletion hD)).points.arrow)
        (gval h γ (coordObs hS c) ≫ (R.obs σ).arrow) :=
  (mem_coordObs hS c _).symm.trans (mem_fval_obs_iff hh γ x (coordObs hS c))

include hS hh in
/-- Rows of the matrix `m(b, c) = Obs_E(f β_D(b), δ_c)` are rounded:
`m(b, c) ⇔ ∃a [ρ(a, b) ∧ m(a, c)]`, because `g(δ_c)` is a Scott open of `D_r`. -/
theorem mem_row_iff (γ : T ⟶ Γ) (b : T ⟶ R.B.carrier) (c : T ⟶ S.B.carrier) :
    S.Mem c (fval h γ (b ≫ (R.basicPoint hD hR).arrow) ≫
        (underlying (S.observedCompletion hD)).points.arrow) ↔
      Locally T (fun T' d => ∃ a : T' ⟶ R.B.carrier, R.Approx a (d ≫ b) ∧
        S.Mem (d ≫ c) (fval h (d ≫ γ) (a ≫ (R.basicPoint hD hR).arrow) ≫
          (underlying (S.observedCompletion hD)).points.arrow)) := by
  have hW : (R.obs σ).Factors (gval h γ (coordObs hS c) ≫ (R.obs σ).arrow) :=
    Subobject.factors_comp_arrow _
  rw [mem_fval_iff hS hh, Category.assoc, basicPoint_arrow_points, mem_obs_iff_basic hW]
  constructor
  · refine fun k => k.map fun T' d ⟨a, ha, hm⟩ => ⟨a, ?_, ?_⟩
    · rwa [← Category.assoc, mem_basic] at ha
    · rw [mem_fval_iff hS hh, Category.assoc, basicPoint_arrow_points]
      rw [← Category.assoc, comp_gval, comp_coordObs] at hm
      exact hm
  · refine fun k => k.map fun T' d ⟨a, ha, hm⟩ => ⟨a, ?_, ?_⟩
    · rwa [← Category.assoc, mem_basic]
    · rw [mem_fval_iff hS hh, Category.assoc, basicPoint_arrow_points] at hm
      rw [← Category.assoc, comp_gval, comp_coordObs]
      exact hm

variable (h) in
/-- The rows `m_γ(b) = f_γ(β_D(b))` of the matrix (31.3), as rounded ideals of `C`. -/
abbrev row (γ : T ⟶ Γ) (b : T ⟶ R.B.carrier) : T ⟶ S.rounded.carrier :=
  fval h γ (b ≫ (R.basicPoint hD hR).arrow) ≫ (underlying (S.observedCompletion hD)).points.arrow

theorem comp_row (γ : T ⟶ Γ) (b : T ⟶ R.B.carrier) (d : Δ ⟶ T) :
    d ≫ row hR h γ b = row hR h (d ≫ γ) (d ≫ b) := by
  rw [row, row, ← Category.assoc, comp_fval, Category.assoc d b]

include hS hh in
/-- `c ∈ m_γ(b) ⇔ r(b) ∈ g_γ(δ_c)`. -/
theorem mem_row_basic (γ : T ⟶ Γ) (b : T ⟶ R.B.carrier) (c : T ⟶ S.B.carrier) :
    S.Mem c (row hR h γ b) ↔
      Upper.Mem R.rounded (b ≫ R.basic.arrow) (gval h γ (coordObs hS c) ≫ (R.obs σ).arrow) := by
  rw [row, mem_fval_iff hS hh, Category.assoc, basicPoint_arrow_points]

include hS hh in
/-- Rows are rounded, in the form `m(b) ⊆ z ⇔ ∀a [ρ(a, b) ⇒ m(a) ⊆ z]`. -/
theorem row_le_iff (γ : T ⟶ Γ) (b : T ⟶ R.B.carrier) (z : T ⟶ S.rounded.carrier) :
    S.rounded.relates (row hR h γ b) z ↔ ∀ ⦃T' : C⦄ (d : T' ⟶ T) (a : T' ⟶ R.B.carrier),
      R.Approx a (d ≫ b) → S.rounded.relates (row hR h (d ≫ γ) a) (d ≫ z) := by
  constructor
  · intro hz T' d a ha
    refine (S.rounded_relates _ _).mpr fun T'' d' c hc => ?_
    have hc' : S.Mem c ((d' ≫ d) ≫ row hR h γ b) := by
      rw [comp_row, mem_row_iff hR hS hh]
      refine Locally.here ⟨d' ≫ a, ?_, ?_⟩
      · rw [Category.id_comp, Category.assoc]
        exact ha.reindex d'
      · rw [comp_row] at hc
        simpa only [Category.id_comp, Category.assoc] using hc
    simpa only [Category.assoc] using (S.rounded_relates _ _).mp hz (d' ≫ d) c hc'
  · intro hz
    refine (S.rounded_relates _ _).mpr fun T' d c hc => ?_
    rw [comp_row, mem_row_iff hR hS hh] at hc
    obtain ⟨T'', d', hd', a, ha, hm⟩ := hc
    have := hd'
    apply AbstractBasis.Mem.reflect d'
    have k := (S.rounded_relates _ _).mp (hz (d' ≫ d) a (by simpa only [Category.assoc] using ha))
      (𝟙 _) (d' ≫ c) (by simpa only [Category.id_comp, Category.assoc] using hm)
    simpa only [Category.id_comp, Category.assoc] using k

variable (h) in
/-- The code of the family `b ↦ f_γ(β_D(b))`. -/
def rowCode : Γ ⟶ FunctionSpace R.B (ptCat (underlying (S.observedCompletion hD))) :=
  MonoidalClosed.curry (lift (fst _ _ ≫ (R.basicPoint hD hR).arrow :
      R.B.carrier ⊗ Γ ⟶ (toChu (R.observedCompletion hD)).P) (snd _ _ ≫ h ≫ fst _ _) ≫
    (ihom.ev (toChu (R.observedCompletion hD)).P).app (toChu (S.observedCompletion hD)).P)

theorem evalAt_rowCode (γ : T ⟶ Γ) (b : T ⟶ R.B.carrier) :
    evalAt b (γ ≫ rowCode hR h) = fval h γ (b ≫ (R.basicPoint hD hR).arrow) := by
  refine (Code.curry_ev _ b γ).trans ?_
  rw [comp_lift_assoc, lift_fst_assoc, lift_snd_assoc]

include hS hh in
theorem rowCode_monotone :
    (functorLocus R.B (ptCat (underlying (S.observedCompletion hD)))).Factors (rowCode hR h) := by
  apply (functorLocus_holds _).mpr
  intro T e b b' hb
  rw [evalAt_rowCode, evalAt_rowCode, induced_relates]
  refine (S.rounded_relates _ _).mpr fun T' d c hc => ?_
  change S.Mem c (d ≫ row hR h e b) at hc
  change S.Mem c (d ≫ row hR h e b')
  rw [comp_row, mem_row_basic hR hS hh] at hc ⊢
  exact Upper.upper R.rounded (R.basic.map_rel (R.B.reindex d hb)) hc

include hS hh in
/-- The matrix (31.3) as a family of monotone maps `m_γ : B → PtΣ E`, `b ↦ f_γ(β_D(b))`. -/
def rowFamily : Γ ⟶ (functorObject R.B (ptCat (underlying (S.observedCompletion hD)))).carrier :=
  (functorLocus _ _).factorThru (rowCode hR h) (rowCode_monotone hR hS hh)

theorem functorValue_rowFamily (γ : T ⟶ Γ) (b : T ⟶ R.B.carrier) :
    functorValue (γ ≫ rowFamily hR hS hh) b = fval h γ (b ≫ (R.basicPoint hD hR).arrow) := by
  rw [← evalAt_rowCode hR γ b]
  change evalAt b ((γ ≫ rowFamily hR hS hh) ≫ (functorLocus _ _).arrow) = _
  rw [Category.assoc, rowFamily, Subobject.factorThru_arrow]

/-- The matrix is rounded in its source variable: `m(b) = ⊔ {m(a) | ρ(a, b)}`, so it is the
rounded distributor required by Theorem 20.1. -/
theorem rowFamily_rounded :
    (R.approximableMapLocus hD hR (S.observedCompletion hD)).Factors (rowFamily hR hS hh) := by
  refine (factors_approximableMapLocus_iff _).mpr fun T e b z => ?_
  rw [functorValue_rowFamily]
  refine (row_le_iff hR hS hh e b z).trans ?_
  refine forall_congr' fun T' => forall_congr' fun d => forall_congr' fun a =>
    imp_congr_right fun _ => ?_
  rw [← Category.assoc d e, functorValue_rowFamily]
  exact Iff.rfl

/-- **The extension** `F = m♯ ∘ j_r` of a family of Chu morphisms (Theorem 20.1 applied to the
matrix (31.3)): `F(I)(c) ⇔ ∃b [I(b) ∧ m(b, c)]`. -/
def chuExtension : Γ ⟶ (homObject (R.observedCompletion hD) (S.observedCompletion hD)).carrier :=
  rowFamily hR hS hh ≫ (R.mapOfMatrix hD hR (S.observedCompletion hD)).arrow

/-- `m_F = m`: the matrix of the extension is the given one. -/
theorem chuExtension_matrixOf :
    chuExtension hR hS hh ≫ (R.matrixOf hD (S.observedCompletion hD)).arrow =
      rowFamily hR hS hh := by
  have k := rowFamily_rounded hR hS hh
  rw [approximableMapLocus, equalizerSubobject_factors_iff, Category.comp_id, roundIdem,
    OmegaFunctor.arrow_comp] at k
  rw [chuExtension, Category.assoc]
  exact k.symm

/-- `F(r(b)) = f_γ(β_D(b))`. -/
theorem valueAt_chuExtension_basic (γ : T ⟶ Γ) (b : T ⟶ R.B.carrier) :
    ObservedDcpo.valueAt _ _ (γ ≫ chuExtension hR hS hh) (b ≫ R.basic.arrow) = row hR h γ b := by
  refine (functorValue_matrixOf (γ ≫ chuExtension hR hS hh) b).symm.trans ?_
  rw [Category.assoc γ, chuExtension_matrixOf, functorValue_rowFamily]

/-- **`PF = f`**: `F(I) = f(I)` for every effective point `I`. Below: `F(I) = ⊔_{b ∈ I} m(b)`
and `m(b) ⊆ f(I)` by monotonicity of the trace of `g(δ_c)`; above: `c ∈ f(I)` means
`I ∈ g(δ_c)`, a Scott open, so some `b ∈ I` has `r(b) ∈ g(δ_c)`, i.e. `c ∈ m(b) ⊆ F(I)`. -/
theorem valueAt_chuExtension (γ : T ⟶ Γ)
    (x : T ⟶ ((underlying (R.observedCompletion hD)).points : C)) :
    ObservedDcpo.valueAt _ _ (γ ≫ chuExtension hR hS hh)
        (x ≫ (underlying (R.observedCompletion hD)).points.arrow) =
      fval h γ x ≫ (underlying (S.observedCompletion hD)).points.arrow := by
  apply S.rounded_separated
  · have k := (valueAt_mapOfMatrix_le (hD := hD) (hR := hR) (γ ≫ rowFamily hR hS hh)
      (x ≫ (underlying (R.observedCompletion hD)).points.arrow)
      (fval h γ x ≫ (underlying (S.observedCompletion hD)).points.arrow)).mpr ?_
    · rw [Category.assoc] at k
      exact k
    intro T' e b hb
    rw [← Category.assoc e γ, functorValue_rowFamily]
    refine (S.rounded_relates _ _).mpr fun T'' d c hc => ?_
    change S.Mem c (d ≫ row hR h (e ≫ γ) b) at hc
    rw [comp_row, mem_row_basic hR hS hh] at hc
    have hm := mem_of_basic (hb.reindex d) hc
    have k := (mem_fval_iff hS hh (d ≫ e ≫ γ) (d ≫ e ≫ x) c).mpr
      (by simpa only [Category.assoc] using hm)
    rw [← Category.assoc e, comp_fval, ← Category.assoc d, comp_fval]
    exact k
  · refine (S.rounded_relates _ _).mpr fun T' d c hc => ?_
    rw [← Category.assoc, comp_fval, mem_fval_iff hS hh] at hc
    have hW : (R.obs σ).Factors (gval h (d ≫ γ) (coordObs hS c) ≫ (R.obs σ).arrow) :=
      Subobject.factors_comp_arrow _
    rw [mem_obs_iff_basic hW] at hc
    obtain ⟨T'', e, he, b, hb, hm⟩ := hc
    have := he
    apply AbstractBasis.Mem.reflect e
    rw [← Category.assoc e (gval h (d ≫ γ) (coordObs hS c)), comp_gval, comp_coordObs,
      ← mem_row_basic hR hS hh, ← valueAt_chuExtension_basic hR hS hh] at hm
    have hle := ObservedDcpo.valueAt_monotone ((e ≫ d ≫ γ) ≫ chuExtension hR hS hh)
      (R.basic_le hb)
    have k := (S.rounded_relates _ _).mp hle (𝟙 _) (e ≫ c)
      (by simpa only [Category.id_comp] using hm)
    simpa only [Category.id_comp, ObservedDcpo.comp_valueAt, Category.assoc] using k

end Extension

/-- **Uniqueness.** Two families of effective maps out of the completion `D_r` of an effective
basis that agree on the
basic points `r(b)` are equal: both are `m♯ ∘ j_r` for the same matrix (Theorem 20.1). -/
theorem family_ext_basic (hR : R.IsEffective σ) {E : ObservedDcpo ρ σ}
    {F F' : Γ ⟶ (homObject (R.observedCompletion hD) E).carrier}
    (h : ∀ ⦃T : C⦄ (e : T ⟶ Γ) (b : T ⟶ R.B.carrier),
      ObservedDcpo.valueAt _ E (e ≫ F) (b ≫ R.basic.arrow) =
        ObservedDcpo.valueAt _ E (e ≫ F') (b ≫ R.basic.arrow)) : F = F' := by
  have k : F ≫ (R.matrixOf hD E).arrow = F' ≫ (R.matrixOf hD E).arrow := by
    refine functorObject_ext fun T e b => (cancel_mono (underlying E).points.arrow).mp ?_
    rw [← Category.assoc, ← Category.assoc, functorValue_matrixOf, functorValue_matrixOf]
    exact h e b
  have hm : (R.matrixOf hD E).arrow ≫ (R.mapOfMatrix hD hR E).arrow = 𝟙 _ := by
    rw [← OmegaFunctor.arrow_comp, matrixOf_mapOfMatrix, OmegaFunctor.arrow_id]
  calc F = F ≫ (R.matrixOf hD E).arrow ≫ (R.mapOfMatrix hD hR E).arrow := by
          rw [hm, Category.comp_id]
    _ = F' ≫ (R.matrixOf hD E).arrow ≫ (R.mapOfMatrix hD hR E).arrow := by
          rw [← Category.assoc, k, Category.assoc]
    _ = F' := by rw [hm, Category.comp_id]

end AbstractBasis

/-! ## The representation on hom-objects -/

namespace ChuSpace

variable {X Y : ChuSpace C σ}

/-- The candidate pair `(f, g)` of a Chu morphism, as a global element. -/
abbrev pairCode (a : X ⟶ Y) : 𝟙_ C ⟶ Pairs X Y :=
  lift (MonoidalClosed.curry (fst _ _ ≫ a.f)) (MonoidalClosed.curry (fst _ _ ≫ a.g))

omit [Regular C] in
theorem fval_pairCode (a : X ⟶ Y) (t : T ⟶ 𝟙_ C) (p : T ⟶ X.P) :
    fval (pairCode a) t p = p ≫ a.f := by
  change lift p (t ≫ lift (MonoidalClosed.curry (fst _ _ ≫ a.f))
    (MonoidalClosed.curry (fst _ _ ≫ a.g)) ≫ fst _ _) ≫ _ = _
  rw [lift_fst, Code.curry_ev, lift_fst_assoc]

omit [Regular C] in
theorem gval_pairCode (a : X ⟶ Y) (t : T ⟶ 𝟙_ C) (v : T ⟶ Y.O) :
    gval (pairCode a) t v = v ≫ a.g := by
  change lift v (t ≫ lift (MonoidalClosed.curry (fst _ _ ≫ a.f))
    (MonoidalClosed.curry (fst _ _ ≫ a.g)) ≫ snd _ _) ≫ _ = _
  rw [lift_snd, Code.curry_ev, lift_fst_assoc]

/-- The name `1 → Chu(X, Y)` of a Chu morphism: global elements of the hom-object are Chu
morphisms. -/
def name (a : X ⟶ Y) : 𝟙_ C ⟶ (homLocus X Y : C) :=
  (homLocus X Y).factorThru (pairCode a) ((factors_homLocus_iff _).mpr fun T e p v => by
    change lift (fval (pairCode a) e p) v ≫ Y.pair = lift p (gval (pairCode a) e v) ≫ X.pair
    rw [fval_pairCode, gval_pairCode]
    exact Hom.w_apply a p v)

@[simp] theorem name_arrow (a : X ⟶ Y) : name a ≫ (homLocus X Y).arrow = pairCode a :=
  Subobject.factorThru_arrow _ _ _

theorem name_injective : Function.Injective (name : (X ⟶ Y) → (𝟙_ C ⟶ (homLocus X Y : C))) := by
  intro a b hab
  have k : pairCode a = pairCode b := by rw [← name_arrow, hab, name_arrow]
  ext
  · have k' := congrArg (fun h => fval h (toUnit X.P) (𝟙 X.P)) k
    simpa only [fval_pairCode, Category.id_comp] using k'
  · have k' := congrArg (fun h => gval h (toUnit Y.O) (𝟙 Y.O)) k
    simpa only [gval_pairCode, Category.id_comp] using k'

/-! ### The `E`-enrichment of `Chu(E, Σ)` -/

variable {Z W : ChuSpace C σ}

/-- Composition of families of candidate pairs, `((f, g), (f', g')) ↦ (f' ∘ f, g ∘ g')`. -/
def compPairs (h₁ : Γ ⟶ Pairs X Y) (h₂ : Γ ⟶ Pairs Y Z) : Γ ⟶ Pairs X Z :=
  lift (MonoidalClosed.curry (lift (lift (fst _ _) (snd _ _ ≫ h₁ ≫ fst _ _) ≫
      (ihom.ev X.P).app Y.P) (snd _ _ ≫ h₂ ≫ fst _ _) ≫ (ihom.ev Y.P).app Z.P))
    (MonoidalClosed.curry (lift (lift (fst _ _) (snd _ _ ≫ h₂ ≫ snd _ _) ≫
      (ihom.ev Z.O).app Y.O) (snd _ _ ≫ h₁ ≫ snd _ _) ≫ (ihom.ev Y.O).app X.O))

omit [Regular C] in
theorem fval_compPairs (h₁ : Γ ⟶ Pairs X Y) (h₂ : Γ ⟶ Pairs Y Z) (γ : T ⟶ Γ) (p : T ⟶ X.P) :
    fval (compPairs h₁ h₂) γ p = fval h₂ γ (fval h₁ γ p) := by
  simp only [fval, compPairs, comp_lift_assoc, lift_fst, Code.curry_ev, lift_snd_assoc]

omit [Regular C] in
theorem gval_compPairs (h₁ : Γ ⟶ Pairs X Y) (h₂ : Γ ⟶ Pairs Y Z) (γ : T ⟶ Γ) (v : T ⟶ Z.O) :
    gval (compPairs h₁ h₂) γ v = gval h₁ γ (gval h₂ γ v) := by
  simp only [gval, compPairs, comp_lift_assoc, lift_snd, lift_fst, Code.curry_ev,
    lift_snd_assoc]

omit [Regular C] in
theorem comp_compPairs (d : Δ ⟶ Γ) (h₁ : Γ ⟶ Pairs X Y) (h₂ : Γ ⟶ Pairs Y Z) :
    d ≫ compPairs h₁ h₂ = compPairs (d ≫ h₁) (d ≫ h₂) :=
  pairs_ext (fun _ γ p => by rw [fval_comp, fval_compPairs, fval_compPairs, fval_comp, fval_comp])
    (fun _ γ v => by rw [gval_comp, gval_compPairs, gval_compPairs, gval_comp, gval_comp])

/-- Composition preserves the Chu condition. -/
theorem compPairs_factors {h₁ : Γ ⟶ Pairs X Y} {h₂ : Γ ⟶ Pairs Y Z}
    (hh₁ : (homLocus X Y).Factors h₁) (hh₂ : (homLocus Y Z).Factors h₂) :
    (homLocus X Z).Factors (compPairs h₁ h₂) := by
  refine (factors_homLocus_iff _).mpr fun T e p v => ?_
  change lift (fval (compPairs h₁ h₂) e p) v ≫ Z.pair =
    lift p (gval (compPairs h₁ h₂) e v) ≫ X.pair
  rw [fval_compPairs, gval_compPairs, fval_pair hh₂, fval_pair hh₁]

omit [Regular C] in
theorem compPairs_assoc (h₁ : Γ ⟶ Pairs X Y) (h₂ : Γ ⟶ Pairs Y Z) (h₃ : Γ ⟶ Pairs Z W) :
    compPairs (compPairs h₁ h₂) h₃ = compPairs h₁ (compPairs h₂ h₃) :=
  pairs_ext (fun _ γ p => by simp only [fval_compPairs])
    (fun _ γ v => by simp only [gval_compPairs])

omit [Regular C] in
theorem compPairs_id_left (h : Γ ⟶ Pairs X Y) : compPairs (toUnit Γ ≫ pairCode (𝟙 X)) h = h :=
  pairs_ext (fun _ γ p => by rw [fval_compPairs, fval_comp, fval_pairCode, id_f, Category.comp_id])
    (fun _ γ v => by rw [gval_compPairs, gval_comp, gval_pairCode, id_g, Category.comp_id])

omit [Regular C] in
theorem compPairs_id_right (h : Γ ⟶ Pairs X Y) : compPairs h (toUnit Γ ≫ pairCode (𝟙 Y)) = h :=
  pairs_ext (fun _ γ p => by rw [fval_compPairs, fval_comp, fval_pairCode, id_f, Category.comp_id])
    (fun _ γ v => by rw [gval_compPairs, gval_comp, gval_pairCode, id_g, Category.comp_id])

variable (X Y Z) in
/-- Enriched composition `Chu(X, Y) × Chu(Y, Z) → Chu(X, Z)` on hom-objects. -/
def homComp : (homLocus X Y : C) ⊗ (homLocus Y Z : C) ⟶ (homLocus X Z : C) :=
  (homLocus X Z).factorThru (compPairs (fst _ _ ≫ (homLocus X Y).arrow)
    (snd _ _ ≫ (homLocus Y Z).arrow))
    (compPairs_factors (Subobject.factors_comp_arrow _) (Subobject.factors_comp_arrow _))

@[reassoc (attr := simp)] theorem homComp_arrow :
    homComp X Y Z ≫ (homLocus X Z).arrow =
      compPairs (fst _ _ ≫ (homLocus X Y).arrow) (snd _ _ ≫ (homLocus Y Z).arrow) :=
  Subobject.factorThru_arrow _ _ _

end ChuSpace

namespace ObservedDcpo

open Points ChuSpace
open ObservedPreorder (underlying)

variable {D E K : ObservedDcpo ρ σ}

/-- `value(F(x), U) = value(x, F⁻¹U)` for a family of effective maps. -/
theorem value_valueAt (F : Γ ⟶ (homObject D E).carrier) (x : Γ ⟶ D.dcpo.A.carrier)
    (U : Γ ⟶ (Upper.obj E.dcpo.A).carrier) :
    value E.dcpo.A (valueAt D E F x) U = value D.dcpo.A x (comapAt F U) :=
  eq_of_holds fun _ k => by
    rw [factors_value, factors_value, comp_valueAt, comp_comapAt, mem_comapAt]

/-- The values of a family of effective maps at effective points are effective points. -/
theorem valueAt_factors_points (F : Γ ⟶ (homObject D E).carrier)
    (x : Γ ⟶ ((underlying D).points : C)) :
    (underlying E).points.Factors (valueAt D E F (x ≫ (underlying D).points.arrow)) := by
  refine (factors_points_iff (P := E.dcpo.A) (O := E.obs) _).mpr fun T e U hU => ?_
  rw [comp_valueAt, value_valueAt]
  exact (factors_points_iff (P := D.dcpo.A) (O := D.obs) _).mp (Subobject.factors_comp_arrow x) e
    _ (comapAt_mem (e ≫ F) hU)

variable (D E) in
/-- The point part `F ↦ PF` of the representation, as a code `C(D, E) → P_E^{P_D}`. -/
def ptCode :
    (homObject D E).carrier ⟶ (ihom ((underlying D).points : C)).obj ((underlying E).points : C) :=
  MonoidalClosed.curry ((underlying E).points.factorThru
    (valueAt D E (snd _ _) (fst _ _ ≫ (underlying D).points.arrow)) (valueAt_factors_points _ _))

variable (D E) in
/-- The observation part `F ↦ F*` of the representation, as a code `C(D, E) → O_D^{O_E}`. -/
def obsCode : (homObject D E).carrier ⟶ (ihom (E.obs : C)).obj (D.obs : C) :=
  MonoidalClosed.curry (D.obs.factorThru (comapAt (snd _ _) (fst _ _ ≫ E.obs.arrow))
    (comapAt_mem _ (Subobject.factors_comp_arrow _)))

variable (D E) in
/-- `F ↦ (PF, F*)`, into the candidate pairs. -/
def chuCode : (homObject D E).carrier ⟶ Pairs (toChu D) (toChu E) :=
  lift (ptCode D E) (obsCode D E)

theorem fval_chuCode (γ : T ⟶ (homObject D E).carrier) (x : T ⟶ ((underlying D).points : C)) :
    fval (chuCode D E) γ x ≫ (underlying E).points.arrow =
      valueAt D E γ (x ≫ (underlying D).points.arrow) := by
  change (lift x (γ ≫ lift (ptCode D E) (obsCode D E) ≫ fst _ _) ≫
    (ihom.ev ((underlying D).points : C)).app ((underlying E).points : C)) ≫ _ = _
  rw [lift_fst, ptCode, Code.curry_ev, Category.assoc (lift x γ), Subobject.factorThru_arrow,
    comp_valueAt, lift_snd, lift_fst_assoc]

theorem gval_chuCode (γ : T ⟶ (homObject D E).carrier) (V : T ⟶ (E.obs : C)) :
    gval (chuCode D E) γ V ≫ D.obs.arrow = comapAt γ (V ≫ E.obs.arrow) := by
  change (lift V (γ ≫ lift (ptCode D E) (obsCode D E) ≫ snd _ _) ≫
    (ihom.ev (E.obs : C)).app (D.obs : C)) ≫ _ = _
  rw [lift_snd, obsCode, Code.curry_ev, Category.assoc (lift V γ), Subobject.factorThru_arrow,
    comp_comapAt, lift_snd, lift_fst_assoc]

/-- `(PF, F*)` satisfies the Chu condition (Proposition 14.2, for families). -/
theorem chuCode_factors : (ChuSpace.homLocus (toChu D) (toChu E)).Factors (chuCode D E) := by
  refine (factors_homLocus_iff _).mpr fun T e p v => ?_
  change lift (fval (chuCode D E) e p) v ≫ (toChu E).pair =
    lift p (gval (chuCode D E) e v) ≫ (toChu D).pair
  refine (toChu_pair_apply E _ _).trans (Eq.trans ?_ (toChu_pair_apply D _ _).symm)
  refine (observe_eq_iff _ _ _ _).mpr fun T' k => ?_
  have h1 : k ≫ fval (chuCode D E) e p ≫ (underlying E).points.arrow =
      valueAt D E (k ≫ e) ((k ≫ p) ≫ (underlying D).points.arrow) := by
    rw [← Category.assoc, comp_fval, fval_chuCode]
  have h2 : k ≫ gval (chuCode D E) e v ≫ D.obs.arrow =
      comapAt (k ≫ e) ((k ≫ v) ≫ E.obs.arrow) := by
    rw [← Category.assoc, comp_gval, gval_chuCode]
  have h3 := mem_comapAt (k ≫ e) ((k ≫ v) ≫ E.obs.arrow) ((k ≫ p) ≫ (underlying D).points.arrow)
  rw [← h1, ← h2, Category.assoc k p, Category.assoc k v] at h3
  exact h3.symm

variable (D E) in
/-- **The Chu representation on hom-objects**, `F ↦ (PF, F*)`, a map of objects of `E`
`EDcpoΣ(D, E) → Chu(E, Σ)((P_D, O_D, Obs_D), (P_E, O_E, Obs_E))`. -/
def chuHom : (homObject D E).carrier ⟶ (ChuSpace.homLocus (toChu D) (toChu E) : C) :=
  (ChuSpace.homLocus _ _).factorThru (chuCode D E) chuCode_factors

@[reassoc (attr := simp)] theorem chuHom_arrow :
    chuHom D E ≫ (ChuSpace.homLocus (toChu D) (toChu E)).arrow = chuCode D E :=
  Subobject.factorThru_arrow _ _ _

/-- When `R_D` is monic, observations of `D` are determined by their values at effective
points. -/
theorem obs_ext_points (hm : Mono (ObservedPreorder.restrictObs (underlying D)))
    {U U' : Γ ⟶ (D.obs : C)}
    (h : ∀ ⦃T : C⦄ (e : T ⟶ Γ) (x : T ⟶ ((underlying D).points : C)),
      Upper.Mem D.dcpo.A (x ≫ (underlying D).points.arrow) (e ≫ U ≫ D.obs.arrow) ↔
        Upper.Mem D.dcpo.A (x ≫ (underlying D).points.arrow) (e ≫ U' ≫ D.obs.arrow)) :
    U = U' := by
  apply (cancel_mono (ObservedPreorder.restrictObs (underlying D))).mp
  refine Code.ext fun T e x => ?_
  rw [← Category.assoc e U, ← Category.assoc e U']
  refine (ObservedPreorder.restrictObs_ev (underlying D) (e ≫ U) x).trans
    (Eq.trans ?_ (ObservedPreorder.restrictObs_ev (underlying D) (e ≫ U') x).symm)
  refine (observe_eq_iff _ _ _ _).mpr fun T' k => ?_
  simpa only [Category.assoc] using h (k ≫ e) (k ≫ x)

/-- **`g = F*`.** When `R_D` is monic, the observation part of a family of Chu morphisms is
inverse image along any family of effective maps restricting to its point part. -/
theorem gval_eq_comapAt (hm : Mono (ObservedPreorder.restrictObs (underlying D)))
    {h : Γ ⟶ Pairs (toChu D) (toChu E)} (hh : (ChuSpace.homLocus (toChu D) (toChu E)).Factors h)
    (F : Γ ⟶ (homObject D E).carrier)
    (hF : ∀ ⦃T : C⦄ (γ : T ⟶ Γ) (x : T ⟶ ((underlying D).points : C)),
      fval h γ x ≫ (underlying E).points.arrow =
        valueAt D E (γ ≫ F) (x ≫ (underlying D).points.arrow))
    (γ : T ⟶ Γ) (V : T ⟶ (E.obs : C)) :
    gval h γ V ≫ D.obs.arrow = comapAt (γ ≫ F) (V ≫ E.obs.arrow) := by
  have hV : D.obs.Factors (comapAt (γ ≫ F) (V ≫ E.obs.arrow)) :=
    comapAt_mem _ (Subobject.factors_comp_arrow V)
  rw [← Subobject.factorThru_arrow _ _ hV]
  congr 1
  refine obs_ext_points hm fun T' e x => ?_
  rw [Subobject.factorThru_arrow, comp_comapAt, mem_comapAt, ← Category.assoc e (gval h γ V),
    comp_gval, ← Category.assoc e γ, ← hF (e ≫ γ) x]
  have k := (observe_eq_iff _ _ _ _).mp ((toChu_pair_apply E _ _).symm.trans
    ((fval_pair hh (e ≫ γ) x (e ≫ V)).trans (toChu_pair_apply D _ _))) (𝟙 _)
  simpa only [Category.id_comp, Category.assoc] using k.symm

/-- `PF` and `F*` as a Chu morphism. -/
abbrev chuMap (F : D ⟶ E) : toChu D ⟶ toChu E := (chuFunctor ρ σ).map F

theorem chuMap_f (F : D ⟶ E) : (chuMap F).f = ptMap' F := rfl

theorem chuMap_g (F : D ⟶ E) : (chuMap F).g = obsMap F := rfl

theorem ptMap'_arrow (F : D ⟶ E) :
    ptMap' F ≫ (underlying E).points.arrow = (underlying D).points.arrow ≫ F.map.f.arrow :=
  pointsFunctor_map_arrow F

theorem ptMap'_id (D : ObservedDcpo ρ σ) : ptMap' (𝟙 D) = 𝟙 _ :=
  CategoryTheory.Functor.map_id pointsFunctor D

theorem ptMap'_comp (F : D ⟶ E) (G : E ⟶ K) : ptMap' (F ≫ G) = ptMap' F ≫ ptMap' G :=
  CategoryTheory.Functor.map_comp pointsFunctor F G

/-- `R_D` is monic as soon as it is for an isomorphic domain. -/
theorem restrictObs_mono_of_iso (i : D ≅ E)
    (hm : Mono (ObservedPreorder.restrictObs (underlying E))) :
    Mono (ObservedPreorder.restrictObs (underlying D)) := by
  constructor
  intro T U U' hU
  have n := ObservedPreorder.restrictObs_naturality (toObservedPreorder.map i.inv)
  have k : U ≫ obsMap i.inv = U' ≫ obsMap i.inv := by
    apply (cancel_mono (ObservedPreorder.restrictObs (underlying E))).mp
    rw [Category.assoc, Category.assoc, n, ← Category.assoc, hU, Category.assoc]
  have hi : obsMap i.inv ≫ obsMap i.hom = 𝟙 _ := by
    rw [← obsMap_comp, i.hom_inv_id, obsMap_id]
  calc U = U ≫ obsMap i.inv ≫ obsMap i.hom := by rw [hi, Category.comp_id]
    _ = U' ≫ obsMap i.inv ≫ obsMap i.hom := by rw [← Category.assoc, k, Category.assoc]
    _ = U' := by rw [hi, Category.comp_id]

/-- `F* (V) = V ∘ F` for the name of an effective map. -/
theorem comapAt_homName (F : D ⟶ E) (t : Γ ⟶ 𝟙_ C) (V : Γ ⟶ (Upper.obj E.dcpo.A).carrier) :
    comapAt (t ≫ homName F) V = V ≫ Upper.comap F.map.f :=
  Upper.ext _ fun S d x => by
    rw [comp_comapAt, mem_comapAt, ← Category.assoc d t, valueAt_homName, ← Category.assoc d V,
      Upper.mem_comap]

/-- On global elements, the representation on hom-objects is `F ↦ (PF, F*)`. -/
theorem name_chuMap (F : D ⟶ E) : ChuSpace.name (chuMap F) = homName F ≫ chuHom D E := by
  apply (cancel_mono (ChuSpace.homLocus (toChu D) (toChu E)).arrow).mp
  rw [ChuSpace.name_arrow, Category.assoc, chuHom_arrow]
  refine pairs_ext (fun T γ p => ?_) (fun T γ v => ?_)
  · apply (cancel_mono (underlying E).points.arrow).mp
    rw [fval_pairCode, fval_comp, fval_chuCode, valueAt_homName, chuMap_f, Category.assoc,
      ptMap'_arrow, Category.assoc]
  · apply (cancel_mono D.obs.arrow).mp
    rw [gval_pairCode, gval_comp, gval_chuCode, comapAt_homName, chuMap_g, Category.assoc,
      obsMap_arrow, Category.assoc]

/-- `F ↦ (PF, F*)` preserves composition of families. -/
theorem comapAt_compFamily (F : Γ ⟶ (homObject D E).carrier) (G : Γ ⟶ (homObject E K).carrier)
    (V : Γ ⟶ (Upper.obj K.dcpo.A).carrier) :
    comapAt (compFamily F G) V = comapAt F (comapAt G V) :=
  Upper.ext _ fun S d x => by
    rw [comp_comapAt, comp_comapAt, comp_comapAt, mem_comapAt, mem_comapAt, mem_comapAt,
      comp_compFamily, valueAt_compFamily]

/-- **The representation is an `E`-enriched functor: composition.** For families,
`(P(G ∘ F), (G ∘ F)*) = (PG, G*) ∘ (PF, F*)`. -/
theorem chuCode_compFamily (F : Γ ⟶ (homObject D E).carrier)
    (G : Γ ⟶ (homObject E K).carrier) :
    compFamily F G ≫ chuCode D K = compPairs (F ≫ chuCode D E) (G ≫ chuCode E K) := by
  refine pairs_ext (fun T γ p => ?_) (fun T γ v => ?_)
  · apply (cancel_mono (underlying K).points.arrow).mp
    rw [fval_compPairs, fval_comp, fval_chuCode, fval_comp, fval_chuCode, fval_comp,
      fval_chuCode, comp_compFamily, valueAt_compFamily]
  · apply (cancel_mono D.obs.arrow).mp
    rw [gval_compPairs, gval_comp, gval_chuCode, gval_comp, gval_chuCode, gval_comp,
      gval_chuCode, comp_compFamily, comapAt_compFamily]

variable (D E K) in
/-- **The representation is an `E`-enriched functor: composition**, on hom-objects. -/
theorem homComp_chuHom :
    (homComp D E K).arrow ≫ chuHom D K =
      (chuHom D E ⊗ₘ chuHom E K) ≫ ChuSpace.homComp (toChu D) (toChu E) (toChu K) := by
  apply (cancel_mono (ChuSpace.homLocus (toChu D) (toChu K)).arrow).mp
  rw [Category.assoc, chuHom_arrow, Category.assoc, ChuSpace.homComp_arrow, comp_compPairs,
    tensorHom_fst_assoc, tensorHom_snd_assoc, chuHom_arrow, chuHom_arrow, ← chuCode_compFamily]
  rfl

variable (D) in
/-- **The representation is an `E`-enriched functor: identities.** -/
theorem homName_id_chuHom : homName (𝟙 D) ≫ chuHom D D = ChuSpace.name (𝟙 (toChu D)) := by
  rw [← name_chuMap]
  exact congrArg ChuSpace.name ((chuFunctor ρ σ).map_id D)

/-! ### `SearchΣ(E)` -/

/-- **`SearchΣ(E)`** (Part V): an observed dcpo has an effective basis when it is isomorphic to the
rounded completion `D_r` of an effective basis. -/
def HasEffectiveBasis (hD : IsDominance ρ σ) : ObjectProperty (ObservedDcpo ρ σ) :=
  fun D => ∃ (R : AbstractBasis ρ) (_ : R.IsEffective σ),
    Nonempty (D ≅ R.observedCompletion hD)

/-- The full subcategory `SearchΣ(E)` of `EDcpoΣ`. -/
abbrev Bas (hD : IsDominance ρ σ) := (HasEffectiveBasis hD).FullSubcategory

theorem HasEffectiveBasis.completion (hD : IsDominance ρ σ) {R : AbstractBasis ρ}
    (hR : R.IsEffective σ) : HasEffectiveBasis hD (R.observedCompletion hD) :=
  ⟨R, hR, ⟨Iso.refl _⟩⟩

section Effective

variable {hD : IsDominance ρ σ} {R S : AbstractBasis ρ}

/-- **Uniqueness of `F`** (Theorem 31.3): families of effective maps out of a domain isomorphic to
the completion `D_r` of an effective basis that agree on effective points are equal. They agree on
the basic points, which determine them (Theorem 20.1). -/
theorem family_ext_points (hR : R.IsEffective σ) (i : D ≅ R.observedCompletion hD)
    {F F' : Γ ⟶ (homObject D E).carrier}
    (h : ∀ ⦃T : C⦄ (e : T ⟶ Γ) (x : T ⟶ ((underlying D).points : C)),
      valueAt D E (e ≫ F) (x ≫ (underlying D).points.arrow) =
        valueAt D E (e ≫ F') (x ≫ (underlying D).points.arrow)) : F = F' := by
  have hb : ∀ ⦃T : C⦄ (b : T ⟶ R.B.carrier), (b ≫ R.basic.arrow) ≫ i.inv.map.f.arrow =
      (b ≫ (R.basicPoint hD hR).arrow ≫ ptMap' i.inv) ≫ (underlying D).points.arrow := by
    intro T b
    simp only [Category.assoc]
    congr 1
    rw [ptMap'_arrow, ← Category.assoc]
    exact congrArg (· ≫ i.inv.map.f.arrow)
      (AbstractBasis.basicPoint_arrow_points (hD := hD) hR).symm
  have k : F ≫ (homPre E i.inv).arrow = F' ≫ (homPre E i.inv).arrow := by
    refine AbstractBasis.family_ext_basic hR fun T e b => ?_
    rw [← Category.assoc, ← Category.assoc, valueAt_homPre, valueAt_homPre, hb]
    exact h e _
  have hr : (homPre E i.inv).arrow ≫ (homPre E i.hom).arrow = 𝟙 _ := by
    rw [← OmegaFunctor.arrow_comp, homPre_retract i.hom_inv_id, OmegaFunctor.arrow_id]
  calc F = F ≫ (homPre E i.inv).arrow ≫ (homPre E i.hom).arrow := by rw [hr, Category.comp_id]
    _ = F' ≫ (homPre E i.inv).arrow ≫ (homPre E i.hom).arrow := by
        rw [← Category.assoc, k, Category.assoc]
    _ = F' := by rw [hr, Category.comp_id]

/-- **Existence** (Theorem 31.3): for `D ≅ D_r` and `E ≅ E_s` with effective bases, a family of Chu
morphisms is transported to `D_r`, `E_s`, extended there (`chuExtension`), and transported
back. -/
def chuExtend (hR : R.IsEffective σ) (hS : S.IsEffective σ) (iD : D ≅ R.observedCompletion hD)
    (iE : E ≅ S.observedCompletion hD) {h : Γ ⟶ Pairs (toChu D) (toChu E)}
    (hh : (ChuSpace.homLocus (toChu D) (toChu E)).Factors h) : Γ ⟶ (homObject D E).carrier :=
  AbstractBasis.chuExtension hR hS
      (prePost_factors (chuMap iD.inv) (chuMap iE.hom) hh) ≫
    (homPre _ iD.hom).arrow ≫ (homPost _ iE.inv).arrow

/-- The extension restricts to the given point part: `PF = f`. -/
theorem valueAt_chuExtend (hR : R.IsEffective σ) (hS : S.IsEffective σ)
    (iD : D ≅ R.observedCompletion hD) (iE : E ≅ S.observedCompletion hD)
    {h : Γ ⟶ Pairs (toChu D) (toChu E)} (hh : (ChuSpace.homLocus (toChu D) (toChu E)).Factors h)
    (γ : T ⟶ Γ) (x : T ⟶ ((underlying D).points : C)) :
    valueAt D E (γ ≫ chuExtend hR hS iD iE hh) (x ≫ (underlying D).points.arrow) =
      fval h γ x ≫ (underlying E).points.arrow := by
  have h1 : (x ≫ (underlying D).points.arrow) ≫ iD.hom.map.f.arrow =
      (x ≫ ptMap' iD.hom) ≫ (underlying (R.observedCompletion hD)).points.arrow := by
    rw [Category.assoc, Category.assoc, ptMap'_arrow]
  rw [chuExtend, ← Category.assoc, ← Category.assoc, valueAt_homPost, valueAt_homPre, h1,
    AbstractBasis.valueAt_chuExtension, fval_prePost, chuMap_f, chuMap_f,
    Category.assoc x, ← ptMap'_comp, iD.hom_inv_id, ptMap'_id, Category.comp_id,
    Category.assoc, Category.assoc, ← ptMap'_arrow, ← Category.assoc (ptMap' iE.hom),
    ← ptMap'_comp, iE.hom_inv_id, ptMap'_id, Category.id_comp]

/-- **Theorem 31.3, enriched full faithfulness.** For `D` and `E` isomorphic to effective
rounded completions, `F ↦ (PF, F*)` is an isomorphism of hom-objects of `E`,
`EDcpoΣ(D, E) ≅ Chu(E, Σ)((P_D, O_D, Obs_D), (P_E, O_E, Obs_E))`. -/
theorem isIso_chuHom (hR : R.IsEffective σ) (hS : S.IsEffective σ)
    (iD : D ≅ R.observedCompletion hD) (iE : E ≅ S.observedCompletion hD) :
    IsIso (chuHom D E) := by
  have hm := restrictObs_mono_of_iso iD
    (AbstractBasis.restrictObs_mono (hD := hD) hR)
  have hl := Subobject.factors_self (ChuSpace.homLocus (toChu D) (toChu E))
  have hψ : ∀ ⦃T : C⦄ (γ : T ⟶ _) (x : T ⟶ ((underlying D).points : C)),
      fval (ChuSpace.homLocus (toChu D) (toChu E)).arrow γ x ≫ (underlying E).points.arrow =
        valueAt D E (γ ≫ chuExtend hR hS iD iE hl) (x ≫ (underlying D).points.arrow) :=
    fun T γ x => (valueAt_chuExtend hR hS iD iE hl γ x).symm
  refine ⟨⟨chuExtend hR hS iD iE hl, ?_, ?_⟩⟩
  · refine family_ext_points hR iD fun T e x => ?_
    rw [← Category.assoc e, ← hψ, ← fval_comp, chuHom_arrow, fval_chuCode, Category.comp_id]
  · apply (cancel_mono (ChuSpace.homLocus (toChu D) (toChu E)).arrow).mp
    rw [Category.assoc, chuHom_arrow, Category.id_comp]
    refine pairs_ext (fun T γ p => ?_) (fun T γ v => ?_)
    · apply (cancel_mono (underlying E).points.arrow).mp
      rw [fval_comp, fval_chuCode, hψ]
    · apply (cancel_mono D.obs.arrow).mp
      rw [gval_comp, gval_chuCode, gval_eq_comapAt hm hl _ hψ]

end Effective

variable {hD : IsDominance ρ σ}

theorem isIso_chuHom_of_hasEffectiveBasis (hDs : HasEffectiveBasis hD D)
    (hEs : HasEffectiveBasis hD E) :
    IsIso (chuHom D E) := by
  obtain ⟨R, hR, ⟨iD⟩⟩ := hDs
  obtain ⟨S, hS, ⟨iE⟩⟩ := hEs
  exact isIso_chuHom hR hS iD iE

/-- **(31.2) is the Chu condition**: `R_D ∘ g = Σ^f ∘ R_E` exactly when
`Obs_E(f(p), v) = Obs_D(p, g(v))`. -/
theorem square_iff (f : ((underlying D).points : C) ⟶ ((underlying E).points : C))
    (g : (E.obs : C) ⟶ (D.obs : C)) :
    g ≫ ObservedPreorder.restrictObs (underlying D) =
        ObservedPreorder.restrictObs (underlying E) ≫ Code.pre f ↔
      ∀ ⦃T : C⦄ (p : T ⟶ (toChu D).P) (v : T ⟶ (toChu E).O),
        lift (p ≫ f) v ≫ (toChu E).pair = lift p (v ≫ g) ≫ (toChu D).pair := by
  constructor
  · intro hsq T p v
    refine (toChu_pair_apply E _ _).trans (Eq.trans ?_ (toChu_pair_apply D _ _).symm)
    have e1 := ObservedPreorder.restrictObs_ev (underlying E) v (p ≫ f)
    have e2 := Code.pre_ev f p (v ≫ ObservedPreorder.restrictObs (underlying E))
    have e3 := ObservedPreorder.restrictObs_ev (underlying D) (v ≫ g) p
    rw [Category.assoc, ← hsq, ← Category.assoc] at e2
    exact e1.symm.trans (e2.symm.trans e3)
  · intro hc
    refine Code.ext fun T e p => ?_
    have e1 := ObservedPreorder.restrictObs_ev (underlying E) e (p ≫ f)
    have e2 := Code.pre_ev f p (e ≫ ObservedPreorder.restrictObs (underlying E))
    have e3 := ObservedPreorder.restrictObs_ev (underlying D) (e ≫ g) p
    have e4 := (toChu_pair_apply E (p ≫ f) e).symm.trans
      ((hc p e).trans (toChu_pair_apply D p (e ≫ g)))
    rw [← Category.assoc e g, ← Category.assoc e (ObservedPreorder.restrictObs (underlying E))]
    exact e3.trans (e4.symm.trans (e1.symm.trans e2.symm))

/-- **Theorem 31.3: `F` is unique.** An effective map out of a domain with an effective basis is
determined by its restriction to effective points. -/
theorem eq_of_ptMap_eq (hDs : HasEffectiveBasis hD D) {F F' : D ⟶ E} (h : ptMap' F = ptMap' F') :
    F = F' := by
  obtain ⟨R, hR, ⟨iD⟩⟩ := hDs
  rw [← homOfName_homName F, ← homOfName_homName F']
  congr 1
  refine family_ext_points hR iD fun T e x => ?_
  rw [valueAt_homName, valueAt_homName, Category.assoc, Category.assoc, ← ptMap'_arrow,
    ← ptMap'_arrow, h]

/-- **Theorem 31.3: `g` is unique, and `g = F*`.** -/
theorem eq_obsMap_of_square (hDs : HasEffectiveBasis hD D) (F : D ⟶ E)
    {g : (E.obs : C) ⟶ (D.obs : C)}
    (hsq : g ≫ ObservedPreorder.restrictObs (underlying D) =
      ObservedPreorder.restrictObs (underlying E) ≫ Code.pre (ptMap' F)) :
    g = obsMap F := by
  obtain ⟨R, hR, ⟨iD⟩⟩ := hDs
  have hm := restrictObs_mono_of_iso iD
    (AbstractBasis.restrictObs_mono (hD := hD) hR)
  exact (cancel_mono _).mp
    (hsq.trans (ObservedPreorder.restrictObs_naturality (toObservedPreorder.map F)).symm)

/-- Every Chu morphism between domains with an effective basis is `(PF, F*)`. -/
theorem chuMap_surjective (hDs : HasEffectiveBasis hD D) (hEs : HasEffectiveBasis hD E)
    (φ : toChu D ⟶ toChu E) : ∃ F : D ⟶ E, chuMap F = φ := by
  have := isIso_chuHom_of_hasEffectiveBasis hDs hEs
  refine ⟨homOfName (ChuSpace.name φ ≫ inv (chuHom D E)), ChuSpace.name_injective ?_⟩
  rw [name_chuMap, homName_homOfName, Category.assoc, IsIso.inv_hom_id, Category.comp_id]

/-- **Theorem 31.3 (intrinsic extension criterion).** For `D` and `E` with effective bases, a
morphism `f : P_D → P_E` extends to an effective Scott-continuous map `F : D → E` if and only if
some `g : O_E → O_D` makes (31.2) commute. -/
theorem extends_iff (hDs : HasEffectiveBasis hD D) (hEs : HasEffectiveBasis hD E)
    (f : ((underlying D).points : C) ⟶ ((underlying E).points : C)) :
    (∃ F : D ⟶ E, ptMap' F = f) ↔ ∃ g : (E.obs : C) ⟶ (D.obs : C),
      g ≫ ObservedPreorder.restrictObs (underlying D) =
        ObservedPreorder.restrictObs (underlying E) ≫ Code.pre f := by
  constructor
  · rintro ⟨F, rfl⟩
    exact ⟨obsMap F, ObservedPreorder.restrictObs_naturality (toObservedPreorder.map F)⟩
  · rintro ⟨g, hsq⟩
    obtain ⟨F, hF⟩ := chuMap_surjective hDs hEs (ChuSpace.Hom.mk' f g ((square_iff f g).mp hsq))
    exact ⟨F, congrArg ChuSpace.Hom.f hF⟩

variable (hD) in
/-- The Chu representation `SearchΣ(E) → Chu(E, Σ)`, `D ↦ (P_D, O_D, Obs_D)`. -/
abbrev basChuFunctor : Bas hD ⥤ ChuSpace C σ := (HasEffectiveBasis hD).ι ⋙ chuFunctor ρ σ

instance : (basChuFunctor hD).Full where
  map_surjective {X Y} φ := by
    obtain ⟨F, hF⟩ := chuMap_surjective X.property Y.property φ
    exact ⟨ObjectProperty.homMk F, hF⟩

instance : (basChuFunctor hD).Faithful where
  map_injective {X _} {_ _} h :=
    ObjectProperty.hom_ext _ (eq_of_ptMap_eq X.property (congrArg ChuSpace.Hom.f h))

variable (hD) in
/-- **Theorem 31.3: `D ↦ (P_D, O_D, Obs_D)` is fully faithful** from `SearchΣ(E)` to
`Chu(E, Σ)`; on hom-objects it is the isomorphism `isIso_chuHom`. -/
def basChuFullyFaithful : (basChuFunctor hD).FullyFaithful :=
  .ofFullyFaithful _

end ObservedDcpo

/-! ## Membership and the restriction map -/

namespace Points

variable {P : OmegaCat ρ} {O : Subobject (Upper.obj P).carrier}

/-- A value of the pairing holds exactly when the point lies in the observation. -/
theorem holds_observe (U : Γ ⟶ (O : C)) (x : Γ ⟶ (points σ P O : C)) :
    Truth.Holds ρ (lift U x ≫ observe σ P O ≫ σ.arrow) ↔
      Upper.Mem P (x ≫ (points σ P O).arrow) (U ≫ O.arrow) := by
  have h := Truth.holds_name (ρ := ρ) (value P (x ≫ (points σ P O).arrow) (U ≫ O.arrow)) (𝟙 Γ)
  rw [Category.id_comp, factors_value, Category.id_comp, Category.id_comp] at h
  rw [observe_value]
  exact h

end Points

namespace ObservedPreorder

/-- If `R_X(u)` is the name of `χ : P_X → Σ`, then `x ∈ u ⇔ χ(x)` for every effective point. -/
theorem mem_iff_of_restrictObs_eq {X : ObservedPreorder ρ σ} {u : 𝟙_ C ⟶ (X.obs : C)}
    {χ : (X.points : C) ⟶ (σ : C)}
    (hu : u ≫ restrictObs X = MonoidalClosed.curry (fst _ _ ≫ χ)) (x : T ⟶ (X.points : C)) :
    Upper.Mem X.carrier (x ≫ X.points.arrow) ((toUnit T ≫ u) ≫ X.obs.arrow) ↔
      Truth.Holds ρ (x ≫ χ ≫ σ.arrow) := by
  have e := restrictObs_ev X (toUnit T ≫ u) x
  rw [Category.assoc, hu, Code.curry_ev, lift_fst_assoc] at e
  rw [← Points.holds_observe, ← Category.assoc x χ, e, Category.assoc]

end ObservedPreorder

end EffectiveDomainTheory
