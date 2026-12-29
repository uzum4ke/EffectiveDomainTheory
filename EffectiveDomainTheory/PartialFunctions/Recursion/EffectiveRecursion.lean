import EffectiveDomainTheory.PartialFunctions.Recursion.LeastSolutions
import EffectiveDomainTheory.DomainTheory.HomPairing
import EffectiveDomainTheory.PartialFunctions.AbstractRice

/-!
# Least fixed points of effective maps (§34, Theorem 34.2, Propositions 34.3 and 34.6)

Let `N` be overt, `D` an effective dcpo with an effective least element `⊥`, and
`F : X × D → D` effective. Put `a₀(x) = ⊥`, `aₙ₊₁(x) = F(x, aₙ(x))` and `F†(x) = ⋁ₙ aₙ(x)`.

* **The iterates are effective uniformly in `n`**: internal recursion in the hom-object
  `C(X, D)`, with step `G ↦ F ∘ ⟨id, G⟩`, gives `N → C(X, D)` (`ObservedDcpo.iterates`), whose
  value at `(n, x)` is `aₙ(x)` (`ObservedDcpo.valueAt_iterates`).
* **Theorem 34.2.** `F† : X → D` is an effective map, in particular Scott-continuous
  (`ObservedDcpo.dagger`); `F†(x)` is the least fixed point of `F(x, -)` at every generalized `x`,
  and lies below every pre-fixed point (`ObservedDcpo.dagger_isLeast`); and
  `U(F†(x)) ⇔ ∃n. U(aₙ(x))` for `U ∈ O_D` (34.1) (`ObservedDcpo.mem_dagger_iff`).
* **Proposition 34.3.** `(F ∘ (h × id))† = F† ∘ h` (`ObservedDcpo.dagger_param`), and `F ≤ G`
  implies `F† ≤ G†` (`ObservedDcpo.dagger_mono`). The realizability clause is in
  `RecursionWitnesses`.
* **Proposition 34.6.** A strict effective `k` with `k ∘ F = G ∘ (id × k)` satisfies
  `k ∘ F† = G†` (`ObservedDcpo.dagger_simulation`).
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality IndexedLogic InternalLogic

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}
variable {Γ Δ S T : C} {𝒩 : NumeralObject C}

/-- Scott-continuous maps preserve suprema of increasing sequences, with parameters. -/
theorem NumeralObject.preservesChainSup_of_scott {D E : Ideal.Algebra ρ} (f : D ⟶ E) :
    𝒩.PreservesChainSup f.f := fun Γ a s h hs => by
  rw [hs.unique (Ideal.algebra_separated D) (NumeralObject.dcpoSup_isChainSup h),
    NumeralObject.dcpoSup_map]
  exact NumeralObject.dcpoSup_isChainSup _

namespace ObservedDcpo

variable {X Y D E : ObservedDcpo ρ σ}

/-! ## The iterates in the hom-object -/

/-- The underlying arrow of an effective map. -/
abbrev arr (f : X ⟶ Y) : X.dcpo.A.carrier ⟶ Y.dcpo.A.carrier := f.map.f.arrow

/-- The least element as a global element of the carrier. -/
abbrev HasEffectiveBottom.point (hb : HasEffectiveBottom D) : 𝟙_ C ⟶ D.dcpo.A.carrier := arr hb.bot

/-- `G ↦ F ∘ ⟨id, G⟩`, on families of effective maps. -/
def recStep (F : prod X D ⟶ D) (G : Γ ⟶ (homObject X D).carrier) : Γ ⟶ (homObject X D).carrier :=
  compFamily (pairFamily (toUnit Γ ≫ homName (𝟙 X)) G) (toUnit Γ ≫ homName F)

theorem valueAt_recStep (F : prod X D ⟶ D) (G : Γ ⟶ (homObject X D).carrier)
    (x : Γ ⟶ X.dcpo.A.carrier) :
    valueAt X D (recStep F G) x = lift x (valueAt X D G x) ≫ arr F := by
  have h : valueAt X X (toUnit Γ ≫ homName (𝟙 X)) x = x :=
    (valueAt_homName (𝟙 X) _ x).trans (Category.comp_id x)
  rw [recStep, valueAt_compFamily, valueAt_homName, valueAt_pairFamily, h]

theorem comp_recStep (e : Δ ⟶ Γ) (F : prod X D ⟶ D) (G : Γ ⟶ (homObject X D).carrier) :
    e ≫ recStep F G = recStep F (e ≫ G) := by
  simp only [recStep, comp_compFamily, comp_pairFamily, ← Category.assoc, comp_toUnit]

variable (𝒩) in
/-- **The iterates as a sequence `N → C(X, D)` of effective maps**, by internal recursion from
the constant map `⊥` with step `G ↦ F ∘ ⟨id, G⟩`. -/
def iterates (F : prod X D ⟶ D) (hb : HasEffectiveBottom D) : 𝒩.N ⟶ (homObject X D).carrier :=
  lift (𝟙 _) (toUnit _) ≫ 𝒩.iter (homName (toTerminal X ≫ hb.bot)) (recStep F (𝟙 _))

theorem comp_iterates (F : prod X D ⟶ D) (hb : HasEffectiveBottom D) (n : T ⟶ 𝒩.N) :
    n ≫ iterates 𝒩 F hb =
      lift n (toUnit T) ≫ 𝒩.iter (homName (toTerminal X ≫ hb.bot)) (recStep F (𝟙 _)) := by
  rw [iterates, ← Category.assoc, comp_lift, Category.comp_id, comp_toUnit]

theorem iterates_zero (F : prod X D ⟶ D) (hb : HasEffectiveBottom D) :
    𝒩.zeroAt T ≫ iterates 𝒩 F hb = toUnit T ≫ homName (toTerminal X ≫ hb.bot) := by
  rw [comp_iterates, NumeralObject.iter_zero]

theorem iterates_succ (F : prod X D ⟶ D) (hb : HasEffectiveBottom D) (n : T ⟶ 𝒩.N) :
    (n ≫ 𝒩.succ) ≫ iterates 𝒩 F hb = recStep F (n ≫ iterates 𝒩 F hb) := by
  rw [comp_iterates, NumeralObject.iter_succ, ← Category.assoc, ← comp_iterates, comp_recStep,
    Category.comp_id]

/-- `aₙ(x)`, with the recursion clauses `a₀(x) = ⊥` and `aₙ₊₁(x) = F(x, aₙ(x))`. -/
abbrev iterate (F : prod X D ⟶ D) (hb : HasEffectiveBottom D) :
    𝒩.N ⊗ X.dcpo.A.carrier ⟶ D.dcpo.A.carrier :=
  𝒩.iterate (P := X.dcpo.A) (Q := D.dcpo.A) F.map.f hb.point

theorem toTerminal_arr (x : T ⟶ X.dcpo.A.carrier) : x ≫ arr (toTerminal X) = toUnit T :=
  Subsingleton.elim (α := T ⟶ 𝟙_ C) _ _

/-- **Each `aₙ` is effective, uniformly in `n`**: `aₙ` is the value of the sequence
`N → C(X, D)`. -/
theorem valueAt_iterates (F : prod X D ⟶ D) (hb : HasEffectiveBottom D) (n : T ⟶ 𝒩.N)
    (x : T ⟶ X.dcpo.A.carrier) :
    valueAt X D (n ≫ iterates 𝒩 F hb) x = lift n x ≫ iterate F hb := by
  have hv : ∀ {T : C} (n : T ⟶ 𝒩.N) (x : T ⟶ X.dcpo.A.carrier),
      lift n x ≫ valueAt X D (fst _ _ ≫ iterates 𝒩 F hb) (snd _ _) =
        valueAt X D (n ≫ iterates 𝒩 F hb) x := by
    intro T n x
    rw [comp_valueAt, lift_fst_assoc, lift_snd]
  rw [← hv]
  congr 1
  refine NumeralObject.iterate_unique (P := X.dcpo.A) (Q := D.dcpo.A) _ (fun T x => ?_)
    (fun T n x => ?_)
  · rw [hv, iterates_zero, valueAt_homName]
    change x ≫ arr (toTerminal X) ≫ hb.point = _
    rw [← Category.assoc, toTerminal_arr]
  · rw [hv, hv, iterates_succ, valueAt_recStep]

theorem iterate_increasing (F : prod X D ⟶ D) (hb : HasEffectiveBottom D) :
    𝒩.IsIncreasing D.dcpo.A (iterate F hb) :=
  NumeralObject.iterate_increasing hb.bot_le

/-! ## Theorem 34.2 -/

/-- `F†(x) = ⋁ₙ aₙ(x)`. -/
def daggerArrow (𝒩 : NumeralObject C) (F : prod X D ⟶ D) (hb : HasEffectiveBottom D) :
    X.dcpo.A.carrier ⟶ D.dcpo.A.carrier :=
  NumeralObject.dcpoSup (iterate_increasing (𝒩 := 𝒩) F hb)

theorem daggerArrow_isChainSup (F : prod X D ⟶ D) (hb : HasEffectiveBottom D) :
    𝒩.IsChainSup D.dcpo.A (iterate F hb) (daggerArrow 𝒩 F hb) :=
  NumeralObject.dcpoSup_isChainSup _

/-- **Theorem 34.2: `F†(x)` is the least fixed point of `F(x, -)`**, and lies below every
pre-fixed point, for every generalized element `x`. -/
theorem daggerArrow_isLeast (F : prod X D ⟶ D) (hb : HasEffectiveBottom D) :
    IsLeastSolution (P := X.dcpo.A) (Q := D.dcpo.A) F.map.f (daggerArrow 𝒩 F hb) :=
  NumeralObject.isLeastSolution_of_isChainSup (Ideal.algebra_separated D.dcpo) hb.bot_le
    (NumeralObject.preservesChainSup_of_scott F.map) (daggerArrow_isChainSup F hb)

/-- `F†` is Scott-continuous: directed suprema in `x` commute with the increasing supremum over
`n`. -/
def daggerScott (𝒩 : NumeralObject C) (F : prod X D ⟶ D) (hb : HasEffectiveBottom D) :
    X.dcpo ⟶ D.dcpo where
  f := (daggerArrow_isLeast (𝒩 := 𝒩) F hb).functor
  h := (Ideal.scott_iff_le (D := X.dcpo) (E := D.dcpo) _).mpr fun T I z => by
    rw [IsLeastSolution.functor_arrow, ← Category.assoc, daggerArrow_isChainSup F hb]
    -- `aₙ(sup I) ≤ z` exactly when `aₙ(p) ≤ z` for every `p ∈ I`, since `aₙ` is Scott.
    have hn : ∀ ⦃S : C⦄ (e : S ⟶ T) (n : S ⟶ 𝒩.N),
        D.dcpo.A.relates (lift n (e ≫ I ≫ X.dcpo.a.arrow) ≫ iterate F hb) (e ≫ z) ↔
          ∀ ⦃U : C⦄ (d : U ⟶ S) (p : U ⟶ X.dcpo.A.carrier),
            Ideal.Mem X.dcpo.A p (d ≫ e ≫ I) →
              D.dcpo.A.relates (lift (d ≫ n) p ≫ iterate F hb) (d ≫ e ≫ z) := by
      intro S e n
      rw [← valueAt_iterates, valueAt_eq, ← Category.assoc e, Scott.evaluate_sup_le]
      simp only [← valueAt_iterates, valueAt_eq, scottFamily, Category.assoc]
    constructor
    · intro k U e p hp
      rw [daggerArrow_isChainSup F hb]
      intro S d n
      have k' := (hn (d ≫ e) n).mp (by simpa only [Category.assoc] using k (d ≫ e) n)
        (𝟙 S) (d ≫ p) (by
          simpa only [Category.id_comp, Category.assoc] using Ideal.mem_reindex _ hp d)
      simpa only [Category.id_comp, Category.assoc] using k'
    · intro k S e n
      refine (hn e n).mpr fun U d p hp => ?_
      have k₁ := k (d ≫ e) p (by simpa only [Category.assoc] using hp)
      have k₂ := (daggerArrow_isChainSup F hb).le (d ≫ n) p
      simpa only [Category.assoc] using D.dcpo.A.trans k₂ k₁

/-- The observation preimages `aₙ*(U)`, uniformly in `n`. -/
def iteratePreimage (F : prod X D ⟶ D) (hb : HasEffectiveBottom D)
    (U : Γ ⟶ (Upper.obj D.dcpo.A).carrier) : 𝒩.N ⊗ Γ ⟶ (Upper.obj X.dcpo.A).carrier :=
  comapAt (fst _ _ ≫ iterates 𝒩 F hb) (snd _ _ ≫ U)

theorem mem_iteratePreimage (F : prod X D ⟶ D) (hb : HasEffectiveBottom D)
    (U : Γ ⟶ (Upper.obj D.dcpo.A).carrier) (n : T ⟶ 𝒩.N) (γ : T ⟶ Γ)
    (x : T ⟶ X.dcpo.A.carrier) :
    Upper.Mem X.dcpo.A x (lift n γ ≫ iteratePreimage F hb U) ↔
      Upper.Mem D.dcpo.A (lift n x ≫ iterate F hb) (γ ≫ U) := by
  rw [iteratePreimage, comp_comapAt, mem_comapAt, lift_fst_assoc, lift_snd_assoc,
    valueAt_iterates]

/-- **(34.1)** `U(F†(x)) ⇔ ∃n. U(aₙ(x))` for `U ∈ O_D`, at generalized elements. -/
theorem mem_daggerArrow_iff (F : prod X D ⟶ D) (hb : HasEffectiveBottom D)
    (x : T ⟶ X.dcpo.A.carrier) {U : T ⟶ (Upper.obj D.dcpo.A).carrier} (hU : D.obs.Factors U) :
    Upper.Mem D.dcpo.A (x ≫ daggerArrow 𝒩 F hb) U ↔ Locally T (fun S e =>
      ∃ n : S ⟶ 𝒩.N, Upper.Mem D.dcpo.A (lift n (e ≫ x) ≫ iterate F hb) (e ≫ U)) :=
  NumeralObject.mem_dcpoSup _ x (D.scott U hU)

/-- `F†*(U) = ⋃ₙ aₙ*(U)`. -/
theorem comap_daggerScott (F : prod X D ⟶ D) (hb : HasEffectiveBottom D)
    {U : Γ ⟶ (Upper.obj D.dcpo.A).carrier} (hU : D.obs.Factors U) :
    U ≫ Upper.comap (daggerScott 𝒩 F hb).f =
      indexedUnion X.dcpo.A (iteratePreimage (𝒩 := 𝒩) F hb U) :=
  Upper.ext _ fun T γ x => by
    rw [← Category.assoc, Upper.mem_comap, mem_indexedUnion]
    refine (mem_daggerArrow_iff F hb x (holds_precomp hU γ)).trans ?_
    simp only [mem_iteratePreimage, Category.assoc]

/-- **Theorem 34.2: `F† : X → D` is effective and Scott-continuous**, when `N` is overt. -/
def dagger (hN : Overt ρ σ 𝒩.N) (F : prod X D ⟶ D) (hb : HasEffectiveBottom D) : X ⟶ D :=
  ⟨daggerScott 𝒩 F hb, fun T U hU => by
    rw [comap_daggerScott F hb hU]
    exact obs_indexedUnion X hN (comapAt_mem _ (holds_precomp hU _))⟩

variable (hN : Overt ρ σ 𝒩.N)

@[simp] theorem dagger_arr (F : prod X D ⟶ D) (hb : HasEffectiveBottom D) :
    (dagger hN F hb).map.f.arrow = daggerArrow 𝒩 F hb := rfl

/-- **Theorem 34.2: `F†(x)` is the least fixed point of `F(x, -)`.** -/
theorem dagger_isLeast (F : prod X D ⟶ D) (hb : HasEffectiveBottom D) :
    IsLeastSolution (P := X.dcpo.A) (Q := D.dcpo.A) F.map.f (dagger hN F hb).map.f.arrow :=
  daggerArrow_isLeast F hb

/-- `F† = ⋁ₙ aₙ`. -/
theorem dagger_isChainSup (F : prod X D ⟶ D) (hb : HasEffectiveBottom D) :
    𝒩.IsChainSup D.dcpo.A (iterate F hb) (arr (dagger hN F hb)) :=
  daggerArrow_isChainSup F hb

/-- **(34.1)** `U(F†(x)) ⇔ ∃n. U(aₙ(x))`. -/
theorem mem_dagger_iff (F : prod X D ⟶ D) (hb : HasEffectiveBottom D)
    (x : T ⟶ X.dcpo.A.carrier) {U : T ⟶ (Upper.obj D.dcpo.A).carrier} (hU : D.obs.Factors U) :
    Upper.Mem D.dcpo.A (x ≫ arr (dagger hN F hb)) U ↔ Locally T (fun S e =>
      ∃ n : S ⟶ 𝒩.N, Upper.Mem D.dcpo.A (lift n (e ≫ x) ≫ iterate F hb) (e ≫ U)) :=
  mem_daggerArrow_iff F hb x hU

/-- An effective map is `F†` as soon as it is a least solution. -/
theorem eq_dagger (F : prod X D ⟶ D) (hb : HasEffectiveBottom D) {g : X ⟶ D}
    (hg : IsLeastSolution (P := X.dcpo.A) (Q := D.dcpo.A) F.map.f (arr g)) :
    g = dagger hN F hb :=
  hom_ext (OmegaFunctor.ext
    (hg.unique (Ideal.algebra_separated D.dcpo) (dagger_isLeast hN F hb)))

/-- The fixed-point equation as a commutative diagram of effective maps:
`F ∘ ⟨id, F†⟩ = F†`. -/
theorem dagger_fixed (F : prod X D ⟶ D) (hb : HasEffectiveBottom D) :
    prodLift (𝟙 X) (dagger hN F hb) ≫ F = dagger hN F hb :=
  hom_ext (OmegaFunctor.ext (by
    have h := (dagger_isLeast hN F hb).fixed (𝟙 _)
    rw [Category.id_comp] at h
    exact h))

/-! ## Proposition 34.3 -/

/-- `h × id_D`. -/
abbrev prodMapLeft (h : Y ⟶ X) (D : ObservedDcpo ρ σ) : prod Y D ⟶ prod X D :=
  prodLift (prodFst Y D ≫ h) (prodSnd Y D)

theorem lift_prodMapLeft (h : Y ⟶ X) (F : prod X D ⟶ E) (y : T ⟶ Y.dcpo.A.carrier)
    (d : T ⟶ D.dcpo.A.carrier) :
    lift y d ≫ (prodMapLeft h D ≫ F).map.f.arrow = lift (y ≫ arr h) d ≫ F.map.f.arrow := by
  change lift y d ≫ lift (fst _ _ ≫ arr h) (snd _ _) ≫ F.map.f.arrow = _
  rw [← Category.assoc, comp_lift, lift_fst_assoc, lift_snd]

/-- **Proposition 34.3 (parameters):** `(F ∘ (h × id_D))† = F† ∘ h`. -/
theorem dagger_param (h : Y ⟶ X) (F : prod X D ⟶ D) (hb : HasEffectiveBottom D) :
    dagger hN (prodMapLeft h D ≫ F) hb = h ≫ dagger hN F hb :=
  (eq_dagger hN _ hb ((dagger_isLeast hN F hb).param h.map.f
    fun _ x z => lift_prodMapLeft h F x z)).symm

/-- The iterates commute with substitution of the parameter: `aₙ^{F(h × id)}(y) = aₙ^F(h(y))`. -/
theorem iterate_param (h : Y ⟶ X) (F : prod X D ⟶ D) (hb : HasEffectiveBottom D) :
    𝒩.N ◁ arr h ≫ iterate F hb = iterate (prodMapLeft h D ≫ F) hb :=
  NumeralObject.iterate_param (P := X.dcpo.A) (P' := Y.dcpo.A) (Q := D.dcpo.A) h.map.f
    fun _ x z => lift_prodMapLeft h F x z

/-- The pointwise order of effective maps, at generalized elements. -/
theorem le_iff_relates {f g : X ⟶ Y} : f ≤ g ↔ ∀ ⦃T : C⦄ (x : T ⟶ X.dcpo.A.carrier),
    Y.dcpo.A.relates (x ≫ arr f) (x ≫ arr g) := Iff.rfl

/-- **Proposition 34.3 (monotonicity):** if `F ≤ G` pointwise then `F† ≤ G†`. -/
theorem dagger_mono {F G : prod X D ⟶ D} (hb : HasEffectiveBottom D) (h : F ≤ G) :
    dagger hN F hb ≤ dagger hN G hb :=
  le_iff_relates.mpr fun _ x => (dagger_isLeast hN F hb).mono (dagger_isLeast hN G hb) x
    fun z => le_iff_relates.mp h (lift x z)

/-- `aₙᶠ(x) ≤ aₙᴳ(x)` when `F ≤ G`. -/
theorem iterate_mono {F G : prod X D ⟶ D} (hb : HasEffectiveBottom D) (h : F ≤ G)
    (n : T ⟶ 𝒩.N) (x : T ⟶ X.dcpo.A.carrier) :
    D.dcpo.A.relates (lift n x ≫ iterate F hb) (lift n x ≫ iterate G hb) :=
  NumeralObject.iterate_mono (P := X.dcpo.A) (Q := D.dcpo.A)
    (fun _ p => le_iff_relates.mp h p) n x

/-- The operation does not depend on the chosen least element. -/
theorem dagger_congr_bot (F : prod X D ⟶ D) (hb hb' : HasEffectiveBottom D) :
    dagger hN F hb = dagger hN F hb' :=
  eq_dagger hN F hb' (dagger_isLeast hN F hb)

/-! ## Proposition 34.6 -/

/-- `id_X × k`. -/
abbrev prodMapRight (X : ObservedDcpo ρ σ) (k : D ⟶ E) : prod X D ⟶ prod X E :=
  prodLift (prodFst X D) (prodSnd X D ≫ k)

/-- **Proposition 34.6 (strict simulation).** If `k` is effective and strict and
`k ∘ F = G ∘ (id_X × k)`, then `k ∘ F† = G†`. -/
theorem dagger_simulation {F : prod X D ⟶ D} {G : prod X E ⟶ E} (hb : HasEffectiveBottom D)
    (hb' : HasEffectiveBottom E) (k : D ⟶ E) (hk : hb.bot ≫ k = hb'.bot)
    (h : F ≫ k = prodMapRight X k ≫ G) :
    dagger hN F hb ≫ k = dagger hN G hb' := by
  have hF : ∀ ⦃T : C⦄ (x : T ⟶ X.dcpo.A.carrier) (d : T ⟶ D.dcpo.A.carrier),
      (lift x d ≫ arr F) ≫ arr k = lift x (d ≫ arr k) ≫ arr G := by
    intro T x d
    have h' : arr F ≫ arr k = lift (fst _ _) (snd _ _ ≫ arr k) ≫ arr G :=
      congrArg (fun f => arr f) h
    rw [Category.assoc, h', ← Category.assoc, comp_lift, lift_fst, lift_snd_assoc]
  have hk' : hb.point ≫ arr k = hb'.point := congrArg (fun f => arr f) hk
  have hs := NumeralObject.isChainSup_simulation (P := X.dcpo.A) (Q := D.dcpo.A)
    (Q' := E.dcpo.A) (H := G.map.f) k.map.f hb.bot_le hk'
    (NumeralObject.preservesChainSup_of_scott k.map) hF (dagger_isChainSup hN F hb)
  exact hom_ext (OmegaFunctor.ext (hs.unique (Ideal.algebra_separated E.dcpo)
    (dagger_isChainSup hN G hb')))

end ObservedDcpo

end EffectiveDomainTheory
