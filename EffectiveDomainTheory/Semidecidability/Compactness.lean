import EffectiveDomainTheory.Semidecidability.RosoliniLattice
import EffectiveDomainTheory.DomainTheory.OvertFamilies
import EffectiveDomainTheory.DomainTheory.SierpinskiDomain

/-!
# Semidecidable universal quantification and finite quantifiers (§6)

*§6.2.* "A map is relatively `Σ`-compact when its dependent universal quantifier restricts to
semidecidable predicates in every slice."

*Lemma 6.3*, last sentence. When the quantifiers restrict to the semidecidable fragment, their
restricted maps satisfy the same equations.

*Proposition 6.5.* "Relatively overt maps are closed under composition and pullback. The same is
true for relatively compact maps. A regular epimorphism with overt domain has overt codomain. A
regular epimorphism with compact domain has compact codomain, with the given compact quantifier
structure. These assertions hold relatively over a parameter base."

*Lemma 6.6.* "For the family `Fin(n) → 1`, and uniformly for `n` varying in any context,
universal quantification restricts to `Σ`. Finite decidable families are consequently
`Σ`-compact."

*Proposition 6.7.* "For a displayed finite decidable family, both existential and universal
quantification are semidecidable, uniformly in its finite length. Finite products of overt objects
are overt, and finite iterated dependent sums of relatively overt families are overt, by successive
existential projection."

The overt half of 6.5 is `RelativelyOvert.comp`, `Overt.of_cover` (Overtness),
`RelativelyOvert.of_isPullback` and `RelativelyOvert.of_cover` (OvertFamilies). This file gives
the compact half and the finite quantifiers.

* `forallAlong_id`, `forallAlong_comp`, `forallAlong_iso`, `pull_forallAlong_mono`,
  `forallAlong_pullback_cover`: `∀_𝟙 = id`, `∀_{qp} = ∀_q ∀_p`, and `∀_q q* = id` for a regular
  epimorphism `q`.
* `PreservesSemidecidableForall`, `semidecidableForall`: the restricted universal quantifier;
  `semidecidableForall_substitute`: its Beck–Chevalley equation (Lemma 6.3);
  `semidecidableForall_fubini`.
* `RelativelyCompact`: relative `Σ`-compactness. `RelativelyCompact.comp`,
  `RelativelyCompact.of_isPullback`, `RelativelyCompact.of_cover`: composition, pullback and
  covers, relatively over a base.
* `Compact`: `Σ`-compact objects. `compact_unit`, `Compact.product`, `Compact.dependent_sum`,
  `Compact.of_cover`, with the quantifier of the codomain computed on the domain
  (`Compact.forallOn_cover`).
* `NumeralObject.boundedForall`: `∀ i < k. D(i, γ)`; `NumeralObject.admissible_boundedForall`:
  it is `Σ`-valued for `Σ`-valued `D`, uniformly in `k` and the parameters (Lemma 6.6);
  `NumeralObject.admissible_boundedExists`: the same for `∃ i < k` (Proposition 6.7).
* `NumeralObject.isDecidable_lt`: `i < k` is decidable; `NumeralObject.finFamily`: the family
  `Fin(n) → N`.
* `NumeralObject.relativelyCompact_finite`, `NumeralObject.relativelyOvert_finite`: a displayed
  finite decidable family (a decidable `D ⊆ N × Γ` whose members lie below a length
  `n : Γ → N`) is relatively `Σ`-compact and relatively overt; `NumeralObject.relativelyCompact_fin`
  for `Fin(n)` itself.
* `Overt.listProduct`, `Compact.listProduct`: finite products. `Overt.tower`, `Compact.tower`,
  `RelativelyOvert.tower`, `RelativelyCompact.tower`: finite iterated dependent sums.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality InternalLogic IndexedLogic

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}
variable {R S T U V W X Y Z Γ Δ : C}

/-! ## The universal quantifier along a map -/

theorem forallAlong_id (P : Subobject X) : forallAlong ρ (𝟙 X) P = P := by
  apply eq_of_forall_le_iff
  intro Q
  rw [← forallAlong_adj, Subobject.pullback_id]

theorem forallAlong_comp (f : X ⟶ Y) (g : Y ⟶ Z) (P : Subobject X) :
    forallAlong ρ (f ≫ g) P = forallAlong ρ g (forallAlong ρ f P) := by
  apply eq_of_forall_le_iff
  intro Q
  rw [← forallAlong_adj, ← forallAlong_adj, ← forallAlong_adj, Subobject.pullback_comp]

theorem forallAlong_iso (f : X ⟶ Y) [IsIso f] (P : Subobject X) :
    forallAlong ρ f P = (Subobject.pullback (inv f)).obj P := by
  apply eq_of_forall_le_iff
  intro Q
  rw [← forallAlong_adj]
  constructor
  · intro h
    have k := (Subobject.pullback (inv f)).monotone h
    rwa [← Subobject.pullback_comp, IsIso.inv_hom_id, Subobject.pullback_id] at k
  · intro h
    have k := (Subobject.pullback f).monotone h
    rwa [← Subobject.pullback_comp, IsIso.hom_inv_id, Subobject.pullback_id] at k

/-- Along a mono, `m* ∀_m P = P`. -/
theorem pull_forallAlong_mono (m : X ⟶ Y) [Mono m] (P : Subobject X) :
    (Subobject.pullback m).obj (forallAlong ρ m P) = P := by
  rw [forallAlong_substitute ρ (IsKernelPair.id_of_mono m) P, Subobject.pullback_id,
    forallAlong_id]

/-- Along a regular epimorphism `q`, `∀b R(b) ⇔ ∀a R(qa)`: `∀_q q* = id`. -/
theorem forallAlong_pullback_cover (q : X ⟶ Y) [IsRegularEpi q] (P : Subobject Y) :
    forallAlong ρ q ((Subobject.pullback q).obj P) = P := by
  apply eq_of_forall_le_iff
  intro Q
  rw [← forallAlong_adj]
  constructor
  · intro h
    have k := (Subobject.«exists» q).monotone h
    rwa [exists_pullback_cover, exists_pullback_cover] at k
  · intro h
    exact (Subobject.pullback q).monotone h

theorem forallAlong_cover (q : X ⟶ Y) [IsRegularEpi q] (f : Y ⟶ Z) (P : Subobject Y) :
    forallAlong ρ (q ≫ f) ((Subobject.pullback q).obj P) = forallAlong ρ f P := by
  rw [forallAlong_comp, forallAlong_pullback_cover]

/-! ## Restricted universal quantification -/

variable (ρ σ) in
/-- `∀_f` restricts to semidecidable predicates. -/
def PreservesSemidecidableForall (f : X ⟶ Y) : Prop :=
  ∀ P : Subobject X, Admissible ρ σ P → Admissible ρ σ (forallAlong ρ f P)

variable (ρ σ) in
/-- **Relative `Σ`-compactness**: the dependent universal quantifier restricts to semidecidable
predicates in every slice, that is after every base change. -/
def RelativelyCompact (f : X ⟶ Y) : Prop :=
  ∀ ⦃U V : C⦄ ⦃a : U ⟶ X⦄ ⦃b : U ⟶ V⦄ ⦃g : V ⟶ Y⦄,
    IsPullback a b f g → PreservesSemidecidableForall ρ σ b

/-- The restricted universal quantifier. -/
def semidecidableForall (f : X ⟶ Y) (h : PreservesSemidecidableForall ρ σ f)
    (P : SemidecidablePredicate ρ σ X) : SemidecidablePredicate ρ σ Y :=
  ⟨forallAlong ρ f P.val, h P.val P.property⟩

/-- **Lemma 6.3 for `∀`**: Beck–Chevalley for the restricted universal quantifier. -/
theorem semidecidableForall_substitute {a : U ⟶ X} {b : U ⟶ V} {f : X ⟶ Y} {g : V ⟶ Y}
    (sq : IsPullback a b f g) (hf : PreservesSemidecidableForall ρ σ f)
    (hb : PreservesSemidecidableForall ρ σ b) (P : SemidecidablePredicate ρ σ X) :
    semidecidablePullback g (semidecidableForall f hf P) =
      semidecidableForall b hb (semidecidablePullback a P) :=
  Subtype.ext (forallAlong_substitute ρ sq P.val)

theorem PreservesSemidecidableForall.comp {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : PreservesSemidecidableForall ρ σ f) (hg : PreservesSemidecidableForall ρ σ g) :
    PreservesSemidecidableForall ρ σ (f ≫ g) := by
  intro P hP
  rw [forallAlong_comp]
  exact hg _ (hf P hP)

/-- Fubini for the restricted universal quantifier. -/
theorem semidecidableForall_fubini (f : X ⟶ Y) (g : Y ⟶ Z) (hf : PreservesSemidecidableForall ρ σ f)
    (hg : PreservesSemidecidableForall ρ σ g) (P : SemidecidablePredicate ρ σ X) :
    semidecidableForall (f ≫ g) (hf.comp hg) P =
      semidecidableForall g hg (semidecidableForall f hf P) :=
  Subtype.ext (forallAlong_comp f g P.val)

theorem preservesSemidecidableForall_iso (f : X ⟶ Y) [IsIso f] :
    PreservesSemidecidableForall ρ σ f :=
  fun P hP => by
    rw [forallAlong_iso]
    exact admissible_pullback ρ σ (inv f) hP

theorem RelativelyCompact.of_isPullback {P : C} {a : P ⟶ X} {b : P ⟶ Y} {f : X ⟶ Z}
    {g : Y ⟶ Z} (sq : IsPullback a b f g) (hf : RelativelyCompact ρ σ f) :
    RelativelyCompact ρ σ b := by
  intro _ _ _ _ _ sq'
  exact hf (sq'.paste_horiz sq)

theorem RelativelyCompact.preservesSemidecidableForall {f : X ⟶ Y} (h : RelativelyCompact ρ σ f) :
    PreservesSemidecidableForall ρ σ f :=
  h IsPullback.of_id_fst

/-- **Proposition 6.5**: relatively compact maps are closed under composition. -/
theorem RelativelyCompact.comp {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : RelativelyCompact ρ σ f) (hg : RelativelyCompact ρ σ g) :
    RelativelyCompact ρ σ (f ≫ g) := by
  intro U V a b k sq
  let bottom := IsPullback.of_hasPullback g k
  let top := IsPullback.of_hasPullback f (pullback.fst g k)
  let pasted := top.paste_vert bottom
  let comparison := sq.isoIsPullback _ _ pasted
  have h : comparison.hom ≫ pullback.snd f (pullback.fst g k) ≫ pullback.snd g k = b :=
    IsPullback.isoIsPullback_hom_snd _ _ sq pasted
  rw [← h, ← Category.assoc]
  exact ((preservesSemidecidableForall_iso comparison.hom).comp (hf top)).comp (hg bottom)

/-- **Proposition 6.5**: relative compactness descends along a regular epimorphism over the
base. -/
theorem RelativelyCompact.of_cover (q : X ⟶ Y) [IsRegularEpi q] {f : Y ⟶ Z}
    (h : RelativelyCompact ρ σ (q ≫ f)) : RelativelyCompact ρ σ f := by
  intro _ _ a b _ sq P hP
  have top := IsPullback.of_hasPullback q a
  have : IsRegularEpi (pullback.snd q a) :=
    Regular.regularEpiIsStableUnderBaseChange.of_isPullback top
      (show IsRegularEpi q from inferInstance)
  have hb := h (top.paste_vert sq) _ (admissible_pullback ρ σ (pullback.snd q a) hP)
  rwa [forallAlong_cover] at hb

/-! ## Compact objects -/

variable (ρ σ) in
/-- Every parameterized semidecidable predicate on `X` can be universally quantified. -/
def Compact (X : C) : Prop :=
  ∀ T : C, PreservesSemidecidableForall ρ σ (snd X T)

theorem Compact.projection {X : C} (h : Compact ρ σ X) (T : C) :
    RelativelyCompact ρ σ (snd X T) := by
  intro U V a b g sq
  let canonical := projection_pullback X g
  let comparison := sq.isoIsPullback _ _ canonical
  have he : comparison.hom ≫ snd X V = b := IsPullback.isoIsPullback_hom_snd _ _ sq canonical
  rw [← he]
  exact (preservesSemidecidableForall_iso comparison.hom).comp (h V)

theorem compact_unit : Compact ρ σ (𝟙_ C) := by
  intro T
  rw [← leftUnitor_hom]
  exact preservesSemidecidableForall_iso (λ_ T).hom

theorem Compact.product (hX : Compact ρ σ X) (hY : Compact ρ σ Y) : Compact ρ σ (X ⊗ Y) := by
  intro T
  have h : (α_ X Y T).hom ≫ snd X (Y ⊗ T) ≫ snd Y T = snd (X ⊗ Y) T := by simp
  rw [← h, ← Category.assoc]
  exact ((preservesSemidecidableForall_iso (α_ X Y T).hom).comp (hX (Y ⊗ T))).comp (hY T)

/-- **Proposition 6.5**: the compact quantifier of the codomain of a regular epimorphism is
computed on its domain: `∀b R(b) ⇔ ∀a R(qa)`. -/
theorem Compact.forallOn_cover (q : X ⟶ Y) [IsRegularEpi q] (P : Subobject (Y ⊗ T)) :
    forallOn ρ Y P = forallOn ρ X ((Subobject.pullback (q ▷ T)).obj P) := by
  let : IsRegularEpi (q ▷ T) :=
    Regular.regularEpiIsStableUnderBaseChange.of_isPullback (firstProjection_pullback T q).flip
      (show IsRegularEpi q from inferInstance)
  rw [forallOn, forallOn, ← whiskerRight_snd q T, forallAlong_cover]

/-- **Proposition 6.5**: a regular epimorphism with compact domain has compact codomain. -/
theorem Compact.of_cover (q : X ⟶ Y) [IsRegularEpi q] (hX : Compact ρ σ X) : Compact ρ σ Y := by
  intro T P hP
  have e := Compact.forallOn_cover (ρ := ρ) q P
  rw [forallOn, forallOn] at e
  rw [e]
  exact hX T _ (admissible_pullback ρ σ _ hP)

theorem Compact.dependent_sum {f : X ⟶ Y} (hY : Compact ρ σ Y) (hf : RelativelyCompact ρ σ f) :
    Compact ρ σ X := by
  intro T
  rw [← whiskerRight_snd f T]
  exact (hf (firstProjection_pullback T f).flip).comp (hY T)

/-! ## Finite products and iterated dependent sums (Proposition 6.7) -/

/-- The product `X₁ ⊗ (X₂ ⊗ (… ⊗ 1))` of a finite list of objects. -/
def listProduct : List C → C
  | [] => 𝟙_ C
  | X :: L => X ⊗ listProduct L

omit [MonoidalClosed C] in
/-- **Proposition 6.7**: finite products of overt objects are overt. -/
theorem Overt.listProduct : ∀ L : List C, (∀ X ∈ L, Overt ρ σ X) → Overt ρ σ (listProduct L)
  | [], _ => overt_unit
  | X :: L, h => (h X List.mem_cons_self).product
      (Overt.listProduct L fun Y hY => h Y (List.mem_cons_of_mem X hY))

/-- Finite products of compact objects are compact. -/
theorem Compact.listProduct : ∀ L : List C, (∀ X ∈ L, Compact ρ σ X) →
    Compact ρ σ (EffectiveDomainTheory.listProduct L)
  | [], _ => compact_unit
  | X :: L, h => (h X List.mem_cons_self).product
      (Compact.listProduct L fun Y hY => h Y (List.mem_cons_of_mem X hY))

/-- The composite `X n → X 0` of a tower `X (i + 1) → X i`. -/
def towerMap (X : ℕ → C) (f : ∀ i, X (i + 1) ⟶ X i) : ∀ n, X n ⟶ X 0
  | 0 => 𝟙 (X 0)
  | n + 1 => f n ≫ towerMap X f n

omit [CartesianMonoidalCategory C] [MonoidalClosed C] in
/-- **Proposition 6.7**: finite iterated dependent sums of relatively overt families are
relatively overt over the base. -/
theorem RelativelyOvert.tower (X : ℕ → C) (f : ∀ i, X (i + 1) ⟶ X i)
    (hf : ∀ i, RelativelyOvert ρ σ (f i)) : ∀ n, RelativelyOvert ρ σ (towerMap X f n)
  | 0 => fun _ _ _ _ _ sq => by
      have : IsIso _ := sq.isIso_snd_of_isIso (by dsimp [towerMap]; infer_instance)
      exact preservesSemidecidable_iso _
  | n + 1 => (hf n).comp (RelativelyOvert.tower X f hf n)

omit [MonoidalClosed C] in
/-- **Proposition 6.7**: finite iterated dependent sums of relatively overt families over an
overt object are overt, by successive existential projection. -/
theorem Overt.tower (X : ℕ → C) (f : ∀ i, X (i + 1) ⟶ X i) (h0 : Overt ρ σ (X 0))
    (hf : ∀ i, RelativelyOvert ρ σ (f i)) (n : ℕ) : Overt ρ σ (X n) :=
  h0.dependent_sum (RelativelyOvert.tower X f hf n)

theorem RelativelyCompact.tower (X : ℕ → C) (f : ∀ i, X (i + 1) ⟶ X i)
    (hf : ∀ i, RelativelyCompact ρ σ (f i)) : ∀ n, RelativelyCompact ρ σ (towerMap X f n)
  | 0 => fun _ _ _ _ _ sq => by
      have : IsIso _ := sq.isIso_snd_of_isIso (by dsimp [towerMap]; infer_instance)
      exact preservesSemidecidableForall_iso _
  | n + 1 => (hf n).comp (RelativelyCompact.tower X f hf n)

theorem Compact.tower (X : ℕ → C) (f : ∀ i, X (i + 1) ⟶ X i) (h0 : Compact ρ σ (X 0))
    (hf : ∀ i, RelativelyCompact ρ σ (f i)) (n : ℕ) : Compact ρ σ (X n) :=
  h0.dependent_sum (RelativelyCompact.tower X f hf n)

/-! ## Bounded quantifiers on the numerals (Lemma 6.6, Proposition 6.7) -/

namespace NumeralObject

variable (𝒩 : NumeralObject C)

variable (ρ) in
/-- `∀ i < k. D(i, γ)`, in the variables `(k, γ)`. -/
def boundedForall (D : Subobject (𝒩.N ⊗ Γ)) : Subobject (𝒩.N ⊗ Γ) :=
  forallOn ρ 𝒩.N (implies ρ (pull (lift (fst _ _) (snd _ _ ≫ fst _ _)) 𝒩.lt)
    (pull (lift (fst _ _) (snd _ _ ≫ snd _ _)) D))

theorem holds_boundedForall (D : Subobject (𝒩.N ⊗ Γ)) (k : T ⟶ 𝒩.N) (γ : T ⟶ Γ) :
    (𝒩.boundedForall ρ D).Factors (lift k γ) ↔ ∀ ⦃S : C⦄ (e : S ⟶ T) (i : S ⟶ 𝒩.N),
      𝒩.lt.Factors (lift i (e ≫ k)) → D.Factors (lift i (e ≫ γ)) := by
  rw [boundedForall, holds_forallOn]
  simp only [holds_implies, holds_pull, comp_lift, lift_fst, lift_snd_assoc, lift_snd]
  constructor
  · intro h S e i hi
    simpa only [Category.id_comp] using h e i (𝟙 S) (by simpa only [Category.id_comp] using hi)
  · intro h S e a S' e' hi
    simpa only [Category.assoc] using h (e' ≫ e) (e' ≫ a) (by simpa only [Category.assoc] using hi)

/-- `∀ i < 0` holds. -/
theorem boundedForall_zero (D : Subobject (𝒩.N ⊗ Γ)) (γ : T ⟶ Γ) :
    pull (lift (𝒩.zeroAt T) γ) (𝒩.boundedForall ρ D) = ⊤ := by
  refine top_unique (le_iff_holds.mpr fun S x _ => ?_)
  rw [holds_pull, comp_lift, comp_zeroAt, holds_boundedForall]
  intro S' e i hi
  rw [comp_zeroAt] at hi
  exact (𝒩.degenerate_of_lt_zero ρ hi).factors _ _

/-- `∀ i < k + 1. D(i)` is `(∀ i < k. D(i)) ∧ D(k)`. -/
theorem boundedForall_succ (D : Subobject (𝒩.N ⊗ Γ)) (n : T ⟶ 𝒩.N) (γ : T ⟶ Γ) :
    pull (lift (n ≫ 𝒩.succ) γ) (𝒩.boundedForall ρ D) =
      pull (lift n γ) (𝒩.boundedForall ρ D) ⊓ pull (lift n γ) D := by
  refine eq_of_holds fun S x => ⟨fun hx => ?_, fun hx => ?_⟩
  · rw [holds_pull, comp_lift, holds_boundedForall] at hx
    rw [holds_inf, holds_pull, holds_pull, comp_lift, holds_boundedForall]
    refine ⟨fun S' e i hi => hx e i ?_, ?_⟩
    · simpa only [Category.assoc] using 𝒩.lt_succ_of_lt hi
    · have hlt := 𝒩.lt_succ_self (x ≫ n)
      have k := hx (𝟙 S) (x ≫ n) (by simpa only [Category.id_comp, Category.assoc] using hlt)
      simpa only [Category.id_comp, Category.assoc] using k
  · rw [holds_inf, holds_pull, holds_pull, comp_lift, holds_boundedForall] at hx
    rw [holds_pull, comp_lift, holds_boundedForall]
    intro S' e i hi
    refine 𝒩.lt_succ_cases ρ (i := i) (k := e ≫ x ≫ n)
      (by simpa only [Category.assoc] using hi) (fun S'' d hd => ?_) (fun S'' d hd => ?_)
    · simpa only [comp_lift, Category.assoc] using hx.1 (d ≫ e) (d ≫ i)
        (by simpa only [Category.assoc] using hd)
    · rw [comp_lift, hd]
      simpa only [comp_lift, Category.assoc] using holds_precomp hx.2 (d ≫ e)

variable {𝒩} {𝒩' : NumeralObject C} (h : IsRosolini ρ σ 𝒩')
include h

/-- **Lemma 6.6**: `∀ i < k` of a `Σ`-valued family is `Σ`-valued, uniformly in `k` and in the
parameters. The recursion is `all(0) = ⊤`, `all(k + 1) = all(k) ∧ D(k)`. -/
theorem admissible_boundedForall {D : Subobject (𝒩.N ⊗ Γ)} (hD : Admissible ρ σ D) :
    Admissible ρ σ (𝒩.boundedForall ρ D) := by
  let A := inSigma ρ σ (𝒩.boundedForall ρ D)
  have hA : ∀ {T : C} (x : T ⟶ 𝒩.N ⊗ Γ),
      A.Factors x ↔ Admissible ρ σ (pull x (𝒩.boundedForall ρ D)) := fun x => inSigma_factors _ x
  have k := 𝒩.induction A
    (fun T γ => (hA _).mpr (by rw [boundedForall_zero]; exact h.admissible_top))
    (fun T n γ hn => (hA _).mpr (by
      rw [boundedForall_succ]
      exact h.admissible_inf ((hA _).mp hn) (admissible_pullback ρ σ _ hD)))
    (fst _ _) (snd _ _)
  rw [lift_fst_snd, hA, pull, Subobject.pullback_id] at k
  exact k

/-- **Proposition 6.7**: `∃ i < k` of a `Σ`-valued family is `Σ`-valued, uniformly in `k` and in
the parameters, by recursion from `⊥` with binary joins. -/
theorem admissible_boundedExists {D : Subobject (𝒩.N ⊗ Γ)} (hD : Admissible ρ σ D) :
    Admissible ρ σ (𝒩.boundedExists D) := by
  let A := inSigma ρ σ (𝒩.boundedExists D)
  have hA : ∀ {T : C} (x : T ⟶ 𝒩.N ⊗ Γ),
      A.Factors x ↔ Admissible ρ σ (pull x (𝒩.boundedExists D)) := fun x => inSigma_factors _ x
  have k := 𝒩.induction A
    (fun T γ => (hA _).mpr (by rw [← 𝒩.boundedExists_zero (ρ := ρ)]; exact h.admissible_falsum))
    (fun T n γ hn => (hA _).mpr (by
      rw [𝒩.boundedExists_succ (ρ := ρ)]
      exact h.admissible_disj ((hA _).mp hn) (admissible_pullback ρ σ _ hD)))
    (fst _ _) (snd _ _)
  rw [lift_fst_snd, hA, pull, Subobject.pullback_id] at k
  exact k

/-! ### Finite decidable families -/

/-- Along a decidable mono, `∀` of a `Σ`-valued predicate is `Σ`-valued: it is the predicate on
the subobject, extended by `⊤` outside it. -/
theorem admissible_forallAlong_decidable {D : Subobject Y} (hdec : Truth.IsDecidable ρ D)
    {P : Subobject (D : C)} (hP : Admissible ρ σ P) :
    Admissible ρ σ (forallAlong ρ D.arrow P) := by
  have key := hdec.by_cases (𝟙 Y) (R := inSigma ρ σ (forallAlong ρ D.arrow P)) (w := 𝟙 Y)
    (fun S e he => by
      rw [inSigma_factors]
      obtain ⟨c, hc⟩ := (factors_iff_arrow D _).mp he
      rw [← hc, pull, Subobject.pullback_comp, pull_forallAlong_mono]
      exact admissible_pullback ρ σ c hP)
    (fun S e he => by
      rw [inSigma_factors]
      have htop : pull (e ≫ 𝟙 Y) (forallAlong ρ D.arrow P) = ⊤ := by
        refine top_unique (le_iff_holds.mpr fun S' x _ => ?_)
        rw [holds_pull, holds_forall]
        intro S'' e' b hb
        have hDb : D.Factors (e' ≫ x ≫ e ≫ 𝟙 Y) := hb ▸ Subobject.factors_comp_arrow b
        exact (Truth.degenerate_of_neg (holds_precomp he (e' ≫ x))
          (by simpa only [Category.assoc] using hDb)).factors _ _
      rw [htop]
      exact h.admissible_top)
  rwa [inSigma_factors, pull, Subobject.pullback_id] at key

/-- Along a decidable mono, `∃` of a `Σ`-valued predicate is `Σ`-valued: it is the predicate on
the subobject, extended by `⊥` outside it. -/
theorem admissible_existsAlong_decidable {D : Subobject Y} (hdec : Truth.IsDecidable ρ D)
    {P : Subobject (D : C)} (hP : Admissible ρ σ P) :
    Admissible ρ σ ((Subobject.«exists» D.arrow).obj P) := by
  have key := hdec.by_cases (𝟙 Y) (R := inSigma ρ σ ((Subobject.«exists» D.arrow).obj P))
    (w := 𝟙 Y)
    (fun S e he => by
      rw [inSigma_factors]
      obtain ⟨c, hc⟩ := (factors_iff_arrow D _).mp he
      rw [← hc, pull, Subobject.pullback_comp, Subobject.pullback_exists_eq_self_of_mono]
      exact admissible_pullback ρ σ c hP)
    (fun S e he => by
      rw [inSigma_factors]
      have hbot : pull (e ≫ 𝟙 Y) ((Subobject.«exists» D.arrow).obj P) = Truth.falsum ρ S := by
        refine eq_of_holds fun S' x => ⟨fun hx => (Truth.holds_falsum ρ x).mpr ?_,
          fun hx => ((Truth.holds_falsum ρ x).mp hx).factors _ _⟩
        rw [holds_pull, holds_exists] at hx
        exact Truth.Degenerate.of_locally (hx.map fun S'' e' ⟨b, hb, _⟩ =>
          Truth.degenerate_of_neg (holds_precomp he (e' ≫ x))
            (by simpa only [Category.assoc, ← hb] using Subobject.factors_comp_arrow b))
      rw [hbot]
      exact h.admissible_falsum)
  rwa [inSigma_factors, pull, Subobject.pullback_id] at key

omit h

variable (𝒩) in
/-- A **displayed finite family**: `D ⊆ N × Γ` has its members below the length `n : Γ → N`. -/
def IsBounded (D : Subobject (𝒩.N ⊗ Γ)) (n : Γ ⟶ 𝒩.N) : Prop :=
  ∀ ⦃T : C⦄ (i : T ⟶ 𝒩.N) (γ : T ⟶ Γ), D.Factors (lift i γ) → 𝒩.lt.Factors (lift i (γ ≫ n))

/-- `∀` over a bounded family is `∀` below its length. -/
theorem forallAlong_bounded_eq {D : Subobject (𝒩.N ⊗ Γ)} {n : Γ ⟶ 𝒩.N} (hb : 𝒩.IsBounded D n)
    (P : Subobject (D : C)) :
    forallAlong ρ (D.arrow ≫ snd 𝒩.N Γ) P =
      pull (lift n (𝟙 Γ)) (𝒩.boundedForall ρ (forallAlong ρ D.arrow P)) := by
  rw [forallAlong_comp]
  refine eq_of_holds fun T x => ?_
  rw [holds_pull, comp_lift, Category.comp_id, holds_boundedForall]
  change (forallOn ρ 𝒩.N _).Factors x ↔ _
  rw [holds_forallOn]
  refine ⟨fun hx S e i _ => hx e i, fun hx S e a => ?_⟩
  rw [holds_forall]
  intro S' e' b hbe
  have hDb : D.Factors (lift (e' ≫ a) (e' ≫ e ≫ x)) := by
    rw [← comp_lift, ← hbe]
    exact Subobject.factors_comp_arrow b
  have hQ := hx (e' ≫ e) (e' ≫ a) (by simpa only [Category.assoc] using hb _ _ hDb)
  rw [holds_forall] at hQ
  exact hQ (𝟙 S') b (by rw [hbe, Category.id_comp, comp_lift, Category.assoc])

/-- `∃` over a bounded family is `∃` below its length. -/
theorem existsAlong_bounded_eq {D : Subobject (𝒩.N ⊗ Γ)} {n : Γ ⟶ 𝒩.N} (hb : 𝒩.IsBounded D n)
    (P : Subobject (D : C)) :
    (Subobject.«exists» (D.arrow ≫ snd 𝒩.N Γ)).obj P =
      pull (lift n (𝟙 Γ)) (𝒩.boundedExists ((Subobject.«exists» D.arrow).obj P)) := by
  refine eq_of_holds fun T x => ?_
  rw [holds_pull, comp_lift, Category.comp_id, holds_boundedExists, holds_exists]
  constructor
  · intro hx
    refine hx.map fun S e ⟨a, ha, hPa⟩ => ⟨a ≫ D.arrow ≫ fst _ _, ?_, ?_⟩
    · have hDa : D.Factors (lift (a ≫ D.arrow ≫ fst _ _) (e ≫ x)) := by
        have hl : lift (a ≫ D.arrow ≫ fst _ _) (a ≫ D.arrow ≫ snd _ _) = a ≫ D.arrow :=
          CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
        rw [← ha, hl]
        exact Subobject.factors_comp_arrow a
      simpa only [Category.assoc] using hb _ _ hDa
    · rw [holds_exists]
      refine Locally.here ⟨a, ?_, hPa⟩
      rw [Category.id_comp]
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · simpa only [lift_snd, Category.assoc] using ha
  · intro hx
    refine hx.bind fun S e ⟨i, _, hi⟩ => ?_
    rw [holds_exists] at hi
    refine hi.map fun S' e' ⟨a, ha, hPa⟩ => ⟨a, ?_, hPa⟩
    rw [← Category.assoc, ha]
    simp only [Category.assoc, lift_snd]

/-! ### Lemma 6.6 and Proposition 6.7 for displayed finite families -/

variable {D : Subobject (𝒩'.N ⊗ Γ)} {n : Γ ⟶ 𝒩'.N}
include h

/-- **Lemma 6.6**: a displayed finite decidable family preserves semidecidable predicates under `∀`.
-/
theorem preservesSemidecidableForall_finite (hdec : Truth.IsDecidable ρ D) (hb : 𝒩'.IsBounded D n) :
    PreservesSemidecidableForall ρ σ (D.arrow ≫ snd 𝒩'.N Γ) := fun P hP => by
  rw [forallAlong_bounded_eq hb]
  exact admissible_pullback ρ σ _
    (admissible_boundedForall h (admissible_forallAlong_decidable h hdec hP))

/-- **Proposition 6.7**: a displayed finite decidable family preserves semidecidable predicates
under `∃`. -/
theorem preservesSemidecidable_finite (hdec : Truth.IsDecidable ρ D) (hb : 𝒩'.IsBounded D n) :
    PreservesSemidecidable ρ σ (D.arrow ≫ snd 𝒩'.N Γ) := fun P hP => by
  rw [existsAlong_bounded_eq hb]
  exact admissible_pullback ρ σ _
    (admissible_boundedExists h (admissible_existsAlong_decidable h hdec hP))

omit h in
/-- Reindexing a displayed finite family along `g : Δ → Γ` gives the displayed finite family
`D(i, g δ)` of length `g ≫ n`, with the base change of `D → Γ` as its projection. -/
theorem IsBounded.changeParam (hb : 𝒩'.IsBounded D n) (g : Δ ⟶ Γ) :
    𝒩'.IsBounded (Family.changeParam D g) (g ≫ n) := fun T i γ hi => by
  rw [Family.changeParam, holds_pull, lift_whiskerLeft] at hi
  simpa only [Category.assoc] using hb i (γ ≫ g) hi

/-- **Lemma 6.6**: finite decidable families are relatively `Σ`-compact: the semidecidable universal
quantifier exists after every parameter substitution. -/
theorem relativelyCompact_finite (hdec : Truth.IsDecidable ρ D) (hb : 𝒩'.IsBounded D n) :
    RelativelyCompact ρ σ (D.arrow ≫ snd 𝒩'.N Γ) := by
  intro U V a b g sq
  let canonical := changeParam_isPullback D g
  let comparison := sq.isoIsPullback _ _ canonical
  have he : comparison.hom ≫ (Family.changeParam D g).arrow ≫ snd 𝒩'.N V = b :=
    IsPullback.isoIsPullback_hom_snd _ _ sq canonical
  rw [← he]
  exact (preservesSemidecidableForall_iso comparison.hom).comp
    (preservesSemidecidableForall_finite h (hdec.pull _) (hb.changeParam g))

/-- **Proposition 6.7**: finite decidable families are relatively overt, uniformly in their
finite length. -/
theorem relativelyOvert_finite (hdec : Truth.IsDecidable ρ D) (hb : 𝒩'.IsBounded D n) :
    RelativelyOvert ρ σ (D.arrow ≫ snd 𝒩'.N Γ) := by
  intro U V a b g sq
  let canonical := changeParam_isPullback D g
  let comparison := sq.isoIsPullback _ _ canonical
  have he : comparison.hom ≫ (Family.changeParam D g).arrow ≫ snd 𝒩'.N V = b :=
    IsPullback.isoIsPullback_hom_snd _ _ sq canonical
  rw [← he]
  exact (preservesSemidecidable_iso comparison.hom).comp
    (preservesSemidecidable_finite h (hdec.pull _) (hb.changeParam g))

omit h

/-! ### The family `Fin(n)` -/

variable (𝒩)

variable (ρ) in
/-- Equality of numerals is decidable, as a predicate. -/
theorem isDecidable_graph : Truth.IsDecidable ρ (graph (𝟙 𝒩.N)) := by
  have k := 𝒩.decidable_eq (ρ := ρ) (fst 𝒩.N 𝒩.N) (snd 𝒩.N 𝒩.N)
  rwa [lift_fst_snd, Category.id_comp] at k

/-- `i < k ⇔ ∃ d < k. d + (i + 1) = k`, in the variables `(i, k)`. -/
theorem lt_eq_boundedExists :
    𝒩.lt = pull (lift (snd _ _) (𝟙 _)) (𝒩.boundedExists (Γ := 𝒩.N ⊗ 𝒩.N)
      (pull (lift (lift (fst _ _) (snd _ _ ≫ fst _ _ ≫ 𝒩.succ) ≫ 𝒩.add) (snd _ _ ≫ snd _ _))
        (graph (𝟙 𝒩.N)))) := by
  refine eq_of_holds fun T x => ?_
  obtain ⟨i, k, rfl⟩ : ∃ i k : T ⟶ 𝒩.N, x = lift i k :=
    ⟨x ≫ fst _ _, x ≫ snd _ _, CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)⟩
  rw [holds_pull, comp_lift, lift_snd, Category.comp_id, holds_boundedExists, factors_lt]
  simp only [holds_pull, comp_lift, comp_lift_assoc, lift_fst, lift_snd, lift_fst_assoc,
    lift_snd_assoc, factors_graph_id, Category.assoc]
  constructor
  · intro hx
    refine hx.map fun S e ⟨d, hd⟩ => ⟨d, ?_, hd⟩
    have k' := 𝒩.lt_succ_add d (e ≫ i)
    rwa [succ_add, ← add_succ, Category.assoc, hd] at k'
  · exact fun hx => hx.map fun S e ⟨d, _, hd⟩ => ⟨d, hd⟩

variable (ρ) in
/-- `i < k` is decidable. -/
theorem isDecidable_lt : Truth.IsDecidable ρ 𝒩.lt := by
  rw [lt_eq_boundedExists]
  exact (𝒩.isDecidable_boundedExists ((𝒩.isDecidable_graph ρ).pull _)).pull _

/-- `Fin(k) = {i | i < k}` is displayed with length `k`. -/
theorem isBounded_lt : 𝒩.IsBounded 𝒩.lt (𝟙 𝒩.N) := fun T i γ hi => by
  rwa [Category.comp_id]

/-- The family `Fin(n) → N`, the subobject `i < n` projected to `n`. -/
abbrev finFamily : (𝒩.lt : C) ⟶ 𝒩.N := 𝒩.lt.arrow ≫ snd 𝒩.N 𝒩.N

variable {𝒩}
include h

/-- **Lemma 6.6**: for the family `Fin(n) → 1`, uniformly for `n` varying in any context (every
base change of `Fin(n) → N`), universal quantification restricts to `Σ`. -/
theorem relativelyCompact_fin : RelativelyCompact ρ σ 𝒩'.finFamily :=
  relativelyCompact_finite h (𝒩'.isDecidable_lt ρ) 𝒩'.isBounded_lt

/-- **Proposition 6.7**: the family `Fin(n) → N` is relatively overt. -/
theorem relativelyOvert_fin : RelativelyOvert ρ σ 𝒩'.finFamily :=
  relativelyOvert_finite h (𝒩'.isDecidable_lt ρ) 𝒩'.isBounded_lt

end NumeralObject

end EffectiveDomainTheory
