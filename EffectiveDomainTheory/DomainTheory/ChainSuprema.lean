import EffectiveDomainTheory.PartialFunctions.TotalityExample
import EffectiveDomainTheory.DomainTheory.SubmonadProducts

/-!
# Suprema of increasing sequences (§23, Iteration; §34)

An increasing sequence in an internal preorder `P`, with parameters in `Γ`, is an arrow
`a : N × Γ → P` with `a(n, γ) ≤ a(n + 1, γ)` (`NumeralObject.IsIncreasing`).

* It is monotone along addition (`IsIncreasing.le_add`), so `{p | ∃n. p ≤ a(n, γ)}` is an ideal of
  `P` (`NumeralObject.chainIdeal`, `NumeralObject.mem_chainIdeal`), stable under substitution of
  the parameter (`NumeralObject.comp_chainIdeal`).
* **The ideal is `Σ`-admissible when `N` is overt** (`NumeralObject.chainIdeal_admitted`): pairing
  with a semidecidable upper predicate `u` is `∃n : N. u(a(n, γ))`
  (`NumeralObject.holds_pairing_chainIdeal`). This is the first assertion of the paragraph
  *Iteration* after Corollary 23.2.
* A supremum of the sequence is an arrow `s : Γ → P` with `s(γ) ≤ z ⇔ ∀n. a(n, γ) ≤ z`
  (`NumeralObject.IsChainSup`). Internal dcpos have these suprema (`NumeralObject.dcpoSup`,
  preserved by Scott maps) and, for overt `N`, so do the algebras of `JΣ`
  (`NumeralObject.algebraSup`, preserved by algebra maps).
* A Scott-open `U` satisfies `U(⋁ₙ aₙ) ⇔ ∃n. U(aₙ)` (`NumeralObject.mem_dcpoSup`).
* An `X`-indexed family of observations with `X` overt has its union among the observations
  (`ObservedDcpo.obs_indexedUnion`).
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
variable {Γ Δ S T X : C}

/-- A truth value lies in `Σ` when it classifies an admissible predicate. -/
theorem sigma_factors_of_holds {t : Γ ⟶ Ω} {P : Subobject Γ} (hP : Admissible ρ σ P)
    (h : ∀ ⦃T : C⦄ (x : T ⟶ Γ), Truth.Holds ρ (x ≫ t) ↔ P.Factors x) : σ.Factors t := by
  rw [← SemidecidableUpper.admissible_homEquiv_iff (ρ := ρ)]
  have e : ρ.homEquiv t = P := eq_of_holds fun T x => by rw [← Truth.holds_comp, h]
  rwa [e]

omit [MonoidalClosed C] in
/-- `Σ`-valued families are closed under quantification over an overt object. -/
theorem Overt.admissible_existsOn (hX : Overt ρ σ X) {P : Subobject (X ⊗ Γ)}
    (hP : Admissible ρ σ P) : Admissible ρ σ (existsOn X P) :=
  hX Γ P hP

namespace NumeralObject

variable (𝒩 : NumeralObject C)

/-! ## Increasing sequences -/

/-- `a(n, γ) ≤ a(n + 1, γ)` for every numeral `n` and parameter `γ`. -/
def IsIncreasing (P : OmegaCat ρ) (a : 𝒩.N ⊗ Γ ⟶ P.carrier) : Prop :=
  ∀ ⦃T : C⦄ (n : T ⟶ 𝒩.N) (γ : T ⟶ Γ), P.relates (lift n γ ≫ a) (lift (n ≫ 𝒩.succ) γ ≫ a)

variable {𝒩} {P Q : OmegaCat ρ} {a : 𝒩.N ⊗ Γ ⟶ P.carrier}

omit [MonoidalClosed C] in
/-- Increasing sequences are stable under substitution of the parameter. -/
theorem IsIncreasing.substitute (h : 𝒩.IsIncreasing P a) (e : Δ ⟶ Γ) :
    𝒩.IsIncreasing P (𝒩.N ◁ e ≫ a) := fun T n γ => by
  rw [← Category.assoc, ← Category.assoc, lift_whiskerLeft, lift_whiskerLeft]
  exact h n (γ ≫ e)

omit [MonoidalClosed C] in
/-- Increasing sequences are preserved by monotone maps. -/
theorem IsIncreasing.map (h : 𝒩.IsIncreasing P a) (f : P ⟶ Q) :
    𝒩.IsIncreasing Q (a ≫ f.arrow) := fun T n γ => by
  rw [← Category.assoc, ← Category.assoc]
  exact f.map_rel (h n γ)

/-- **An increasing sequence is monotone along addition**: `a(x) ≤ a(d + x)`. -/
theorem IsIncreasing.le_add (h : 𝒩.IsIncreasing P a) (d x : T ⟶ 𝒩.N) (γ : T ⟶ Γ) :
    P.relates (lift x γ ≫ a) (lift (lift d x ≫ 𝒩.add) γ ≫ a) := by
  let A : Subobject (𝒩.N ⊗ (𝒩.N ⊗ Γ)) :=
    pull (lift (snd _ _ ≫ a) (lift (lift (fst _ _) (snd _ _ ≫ fst _ _) ≫ 𝒩.add)
      (snd _ _ ≫ snd _ _) ≫ a)) P.matrix
  have hA : ∀ {T : C} (d x : T ⟶ 𝒩.N) (γ : T ⟶ Γ), A.Factors (lift d (lift x γ)) ↔
      P.relates (lift x γ ≫ a) (lift (lift d x ≫ 𝒩.add) γ ≫ a) := by
    intro T d x γ
    simp only [A, holds_pull, comp_lift, comp_lift_assoc, lift_fst, lift_snd_assoc, lift_snd]
  have hA' : ∀ {T : C} (d : T ⟶ 𝒩.N) (p : T ⟶ 𝒩.N ⊗ Γ), A.Factors (lift d p) ↔
      P.relates (p ≫ a) (lift (lift d (p ≫ fst _ _) ≫ 𝒩.add) (p ≫ snd _ _) ≫ a) := by
    intro T d p
    have k := hA d (p ≫ fst _ _) (p ≫ snd _ _)
    rwa [← comp_lift, lift_fst_snd, Category.comp_id] at k
  refine (hA d x γ).mp (𝒩.induction A (fun T p => (hA' _ p).mpr ?_)
    (fun T n p hn => (hA' _ p).mpr ?_) d (lift x γ))
  · rw [zero_add, ← comp_lift, lift_fst_snd, Category.comp_id]
    exact P.refl _
  · rw [succ_add]
    exact P.trans ((hA' n p).mp hn) (h _ _)

theorem IsIncreasing.le_add' (h : 𝒩.IsIncreasing P a) (d x : T ⟶ 𝒩.N) (γ : T ⟶ Γ) :
    P.relates (lift d γ ≫ a) (lift (lift d x ≫ 𝒩.add) γ ≫ a) := by
  rw [add_comm]
  exact h.le_add x d γ

/-! ## The ideal of an increasing sequence -/

variable (P a) in
/-- `{(p, γ) | ∃n. p ≤ a(n, γ)}`. -/
def chainFamily : Subobject (P.carrier ⊗ Γ) :=
  existsOn 𝒩.N (pull (lift (snd _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ a)) P.matrix)

omit [MonoidalClosed C] in
theorem holds_chainFamily (p : T ⟶ P.carrier) (γ : T ⟶ Γ) :
    Family.Holds (chainFamily P a) p γ ↔ Locally T (fun S e => ∃ n : S ⟶ 𝒩.N,
      P.relates (e ≫ p) (lift n (e ≫ γ) ≫ a)) := by
  rw [Family.Holds, chainFamily, holds_existsOn]
  simp only [holds_pull, comp_lift, comp_lift_assoc, lift_fst, lift_snd_assoc, lift_snd]

theorem chainFamily_isIdeal (h : 𝒩.IsIncreasing P a) : Ideal.IsIdeal P (chainFamily P a) where
  lower {T} j {p q} hpq hq := by
    rw [holds_chainFamily] at hq ⊢
    exact hq.map fun S e ⟨n, hn⟩ => ⟨n, P.trans (P.reindex e hpq) hn⟩
  inhabited {T} j := Locally.here ⟨lift (𝒩.zeroAt T) j ≫ a, by
    rw [holds_chainFamily]
    exact Locally.here ⟨𝒩.zeroAt T, by simpa only [Category.id_comp] using P.refl _⟩⟩
  directed {T} j {p q} hp hq := by
    rw [holds_chainFamily] at hp
    refine hp.bind fun S e ⟨n₁, h₁⟩ => ?_
    refine ((holds_chainFamily ..).mp (Family.reindex e hq)).map
      fun V d ⟨n₂, h₂⟩ => ⟨lift (lift (d ≫ n₁) n₂ ≫ 𝒩.add) (d ≫ e ≫ j) ≫ a, ?_, ?_, ?_⟩
    · rw [holds_chainFamily]
      exact Locally.here ⟨lift (d ≫ n₁) n₂ ≫ 𝒩.add, by
        simpa only [Category.id_comp, Category.assoc] using P.refl _⟩
    · have k := P.reindex d h₁
      rw [comp_lift_assoc] at k
      rw [Category.assoc]
      exact P.trans k (h.le_add' _ _ _)
    · rw [Category.assoc]
      exact P.trans h₂ (h.le_add _ _ _)

/-- **The ideal generated by an increasing sequence**, `{p | ∃n. p ≤ a(n, γ)}`. -/
def chainIdeal (h : 𝒩.IsIncreasing P a) : Γ ⟶ (Ideal.obj P).carrier :=
  Ideal.encode P (chainFamily P a) (chainFamily_isIdeal h)

theorem mem_chainIdeal (h : 𝒩.IsIncreasing P a) (p : T ⟶ P.carrier) (γ : T ⟶ Γ) :
    Ideal.Mem P p (γ ≫ chainIdeal h) ↔ Locally T (fun S e => ∃ n : S ⟶ 𝒩.N,
      P.relates (e ≫ p) (lift n (e ≫ γ) ≫ a)) := by
  rw [chainIdeal, Ideal.mem_encode, holds_chainFamily]

/-- Every term of the sequence belongs to its ideal. -/
theorem term_mem_chainIdeal (h : 𝒩.IsIncreasing P a) (n : T ⟶ 𝒩.N) (γ : T ⟶ Γ) :
    Ideal.Mem P (lift n γ ≫ a) (γ ≫ chainIdeal h) := by
  rw [mem_chainIdeal]
  exact Locally.here ⟨n, by simpa only [Category.id_comp] using P.refl _⟩

/-- The ideal of a sequence is formed uniformly in the parameter. -/
theorem comp_chainIdeal (h : 𝒩.IsIncreasing P a) (e : Δ ⟶ Γ) :
    e ≫ chainIdeal h = chainIdeal (h.substitute e) :=
  Ideal.ext P fun S d p => by
    rw [← Category.assoc, mem_chainIdeal, mem_chainIdeal]
    simp only [← Category.assoc, lift_whiskerLeft]

/-! ## Admissibility -/

/-- **The pairing of the ideal of a sequence with a semidecidable predicate** is `∃n. u(aₙ)`. -/
theorem holds_pairing_chainIdeal (h : 𝒩.IsIncreasing P a)
    (u : T ⟶ (SemidecidableUpper.obj σ P).carrier)
    (γ : T ⟶ Γ) :
    Truth.Holds ρ (lift u (γ ≫ chainIdeal h) ≫ SemidecidableUpper.pairing σ P) ↔
      Locally T (fun S e => ∃ n : S ⟶ 𝒩.N,
        Truth.Holds ρ (SemidecidableUpper.value σ (e ≫ u) (lift n (e ≫ γ) ≫ a))) := by
  rw [SemidecidableUpper.holds_pairing]
  constructor
  · refine fun hp => hp.bind fun S e ⟨p, hp, hu⟩ => ?_
    rw [← Category.assoc, mem_chainIdeal] at hp
    refine hp.map fun V d ⟨n, hn⟩ => ⟨n, ?_⟩
    have k := SemidecidableUpper.holds_value_reindex σ hu d
    simpa only [Category.assoc] using SemidecidableUpper.upper σ (d ≫ e ≫ u) hn k
  · refine fun hn => hn.map fun S e ⟨n, hu⟩ => ⟨lift n (e ≫ γ) ≫ a, ?_, hu⟩
    rw [← Category.assoc]
    exact term_mem_chainIdeal h n (e ≫ γ)

/-- **Iteration (after Corollary 23.2): the ideal generated by an increasing sequence is
`Σ`-admissible when `N` is overt.** -/
theorem chainIdeal_admitted (hN : Overt ρ σ 𝒩.N) (h : 𝒩.IsIncreasing P a) :
    (Admitted.locus σ P).Factors (chainIdeal h) := by
  rw [Admitted.factors_iff]
  intro T e u
  let v : 𝒩.N ⊗ T ⟶ Ω := SemidecidableUpper.value σ (snd _ _ ≫ u) (𝒩.N ◁ e ≫ a)
  have hv : Admissible ρ σ (ρ.homEquiv v) :=
    (SemidecidableUpper.admissible_homEquiv_iff _).mpr (Subobject.factors_comp_arrow _)
  refine sigma_factors_of_holds (hN.admissible_existsOn hv) fun S d => ?_
  have key : ∀ ⦃V : C⦄ (c : V ⟶ S) (n : V ⟶ 𝒩.N), (ρ.homEquiv v).Factors (lift n (c ≫ d)) ↔
      Truth.Holds ρ (SemidecidableUpper.value σ (c ≫ d ≫ u) (lift n (c ≫ d ≫ e) ≫ a)) := by
    intro V c n
    have hv' : lift n (c ≫ d) ≫ v =
        SemidecidableUpper.value σ (c ≫ d ≫ u) (lift n (c ≫ d ≫ e) ≫ a) := by
      rw [SemidecidableUpper.comp_value, lift_snd_assoc, ← Category.assoc, lift_whiskerLeft,
        Category.assoc, Category.assoc]
    rw [← Truth.holds_comp, hv']
  rw [SemidecidableUpper.comp_lift_pairing, ← Category.assoc, holds_pairing_chainIdeal,
    holds_existsOn]
  simp only [key]

/-! ## Suprema of sequences -/

variable (𝒩) in
/-- `s(γ)` is the supremum of the sequence `a(-, γ)`, in every context. -/
def IsChainSup (P : OmegaCat ρ) (a : 𝒩.N ⊗ Γ ⟶ P.carrier) (s : Γ ⟶ P.carrier) : Prop :=
  ∀ ⦃T : C⦄ (γ : T ⟶ Γ) (z : T ⟶ P.carrier), P.relates (γ ≫ s) z ↔
    ∀ ⦃S : C⦄ (e : S ⟶ T) (n : S ⟶ 𝒩.N), P.relates (lift n (e ≫ γ) ≫ a) (e ≫ z)

namespace IsChainSup

variable {s t : Γ ⟶ P.carrier}

omit [MonoidalClosed C] in
/-- Every term lies below the supremum. -/
theorem le (hs : 𝒩.IsChainSup P a s) (n : T ⟶ 𝒩.N) (γ : T ⟶ Γ) :
    P.relates (lift n γ ≫ a) (γ ≫ s) := by
  simpa only [Category.id_comp] using (hs γ (γ ≫ s)).mp (P.refl _) (𝟙 T) n

omit [MonoidalClosed C] in
theorem unique (sep : P.IsSeparated) (hs : 𝒩.IsChainSup P a s) (ht : 𝒩.IsChainSup P a t) :
    s = t := by
  apply sep
  · have k := (hs (𝟙 Γ) t).mpr fun S e n => by
      simpa only [Category.comp_id] using ht.le n (e ≫ 𝟙 Γ)
    rwa [Category.id_comp] at k
  · have k := (ht (𝟙 Γ) s).mpr fun S e n => by
      simpa only [Category.comp_id] using hs.le n (e ≫ 𝟙 Γ)
    rwa [Category.id_comp] at k

omit [MonoidalClosed C] in
theorem substitute (hs : 𝒩.IsChainSup P a s) (e : Δ ⟶ Γ) :
    𝒩.IsChainSup P (𝒩.N ◁ e ≫ a) (e ≫ s) := fun T γ z => by
  rw [← Category.assoc, hs]
  simp only [← Category.assoc, lift_whiskerLeft]

omit [MonoidalClosed C] in
/-- Termwise smaller sequences have smaller suprema. -/
theorem mono {b : 𝒩.N ⊗ Γ ⟶ P.carrier} (hs : 𝒩.IsChainSup P a s) (ht : 𝒩.IsChainSup P b t)
    (h : ∀ ⦃T : C⦄ (n : T ⟶ 𝒩.N) (γ : T ⟶ Γ), P.relates (lift n γ ≫ a) (lift n γ ≫ b)) :
    P.relates s t := by
  have k := (hs (𝟙 Γ) t).mpr fun S e n => by
    have k := P.trans (h n (e ≫ 𝟙 Γ)) (ht.le n (e ≫ 𝟙 Γ))
    simpa only [Category.comp_id] using k
  rwa [Category.id_comp] at k

omit [MonoidalClosed C] in
/-- **Dropping the first term** of an increasing sequence does not change its supremum. -/
theorem shift (h : 𝒩.IsIncreasing P a) (hs : 𝒩.IsChainSup P a s) :
    𝒩.IsChainSup P (𝒩.succ ▷ Γ ≫ a) s := fun T γ z => by
  rw [hs]
  simp only [← Category.assoc, lift_whiskerRight]
  exact ⟨fun k S e n => k e (n ≫ 𝒩.succ), fun k S e n => P.trans (h n (e ≫ γ)) (k e n)⟩

end IsChainSup

/-! ## Internal dcpos -/

section Dcpo

variable {D E : Ideal.Algebra ρ} {b : 𝒩.N ⊗ Γ ⟶ D.A.carrier}

/-- The supremum `⋁ₙ b(n, γ)` in an internal dcpo. -/
def dcpoSup (h : 𝒩.IsIncreasing D.A b) : Γ ⟶ D.A.carrier := chainIdeal h ≫ D.a.arrow

theorem dcpoSup_isChainSup (h : 𝒩.IsIncreasing D.A b) : 𝒩.IsChainSup D.A b (dcpoSup h) :=
  fun T γ z => by
    rw [dcpoSup, ← Category.assoc, Ideal.algebra_sup_le]
    constructor
    · intro k S e n
      refine k e _ ?_
      rw [← Category.assoc]
      exact term_mem_chainIdeal h n (e ≫ γ)
    · intro k S e p hp
      rw [← Category.assoc, mem_chainIdeal] at hp
      obtain ⟨V, d, hd, n, hn⟩ := hp
      refine D.A.reflect d (D.A.trans hn ?_)
      simpa only [Category.assoc] using k (d ≫ e) n

/-- Scott-continuous maps preserve the suprema of sequences. -/
theorem dcpoSup_map (f : D ⟶ E) (h : 𝒩.IsIncreasing D.A b) :
    dcpoSup h ≫ f.f.arrow = dcpoSup (h.map f.f) := by
  refine IsChainSup.unique (Ideal.algebra_separated E) (fun T γ z => ?_)
    (dcpoSup_isChainSup (h.map f.f))
  have hsq : D.a.arrow ≫ f.f.arrow = (Ideal.completionFunctor.map f.f).arrow ≫ E.a.arrow := by
    rw [← OmegaFunctor.arrow_comp, ← OmegaFunctor.arrow_comp]
    exact congrArg OmegaFunctor.arrow f.h.symm
  rw [dcpoSup, Category.assoc, hsq, ← Category.assoc, ← Category.assoc, Ideal.algebra_sup_le]
  constructor
  · intro k S e n
    rw [← Category.assoc]
    refine k e _ ?_
    rw [← Category.assoc, Ideal.mem_lowerImage]
    refine Locally.here ⟨lift n (e ≫ γ) ≫ b, ?_, ?_⟩
    · rw [Category.id_comp, ← Category.assoc]
      exact term_mem_chainIdeal h n (e ≫ γ)
    · rw [Category.id_comp]
      exact E.A.refl _
  · intro k S e p hp
    rw [← Category.assoc, Ideal.mem_lowerImage] at hp
    obtain ⟨V, d, hd, q, hq, hpq⟩ := hp
    simp only [← Category.assoc] at hq
    rw [mem_chainIdeal] at hq
    obtain ⟨W, c, hc, n, hn⟩ := hq
    refine E.A.reflect d (E.A.trans hpq (E.A.reflect c ?_))
    have k₁ := f.f.map_rel hn
    have k₂ := k (c ≫ d ≫ e) n
    simp only [Category.assoc] at k₁ k₂ ⊢
    exact E.A.trans k₁ k₂

/-- A Scott-open predicate holds at the supremum of a sequence exactly when it holds at some
term. -/
theorem mem_dcpoSup (h : 𝒩.IsIncreasing D.A b) (γ : T ⟶ Γ)
    {U : T ⟶ (Upper.obj D.A).carrier} (hU : Upper.IsScott D U) :
    Upper.Mem D.A (γ ≫ dcpoSup h) U ↔
      Locally T (fun S e => ∃ n : S ⟶ 𝒩.N, Upper.Mem D.A (lift n (e ≫ γ) ≫ b) (e ≫ U)) := by
  rw [dcpoSup, ← Category.assoc, ← Upper.mem_comap, hU, Upper.mem_dagger]
  constructor
  · refine fun hp => hp.bind fun S e ⟨p, hp, hu⟩ => ?_
    rw [← Category.assoc, mem_chainIdeal] at hp
    refine hp.map fun V d ⟨n, hn⟩ => ⟨n, ?_⟩
    have k := Family.reindex d hu
    simpa only [Category.assoc] using Upper.upper _ hn k
  · refine fun hn => hn.map fun S e ⟨n, hu⟩ => ⟨lift n (e ≫ γ) ≫ b, ?_, hu⟩
    rw [← Category.assoc]
    exact term_mem_chainIdeal h n (e ≫ γ)

end Dcpo

/-! ## Algebras of admitted ideals -/

section Algebra

variable {A B : (Admitted.submonad ρ σ).Algebra} {b : 𝒩.N ⊗ Γ ⟶ A.A.carrier}

/-- The admitted ideal of an increasing sequence. -/
def admittedChain (hN : Overt ρ σ 𝒩.N) (h : 𝒩.IsIncreasing P a) :
    Γ ⟶ ((Admitted.submonad ρ σ).obj P).carrier :=
  (Admitted.submonad ρ σ).restrict (chainIdeal h) (chainIdeal_admitted hN h)

theorem mem_admittedChain (hN : Overt ρ σ 𝒩.N) (h : 𝒩.IsIncreasing P a) (p : T ⟶ P.carrier)
    (γ : T ⟶ Γ) :
    (Admitted.submonad ρ σ).Mem P p (γ ≫ admittedChain hN h) ↔ Locally T (fun S e =>
      ∃ n : S ⟶ 𝒩.N, P.relates (e ≫ p) (lift n (e ≫ γ) ≫ a)) := by
  rw [← mem_chainIdeal h, IdealSubmonad.Mem, Category.assoc, admittedChain,
    IdealSubmonad.restrict, Subobject.factorThru_arrow]

/-- **The supremum `⋁ₙ b(n, γ)` in an algebra of `JΣ`**, for overt `N`. -/
def algebraSup (hN : Overt ρ σ 𝒩.N) (h : 𝒩.IsIncreasing A.A b) : Γ ⟶ A.A.carrier :=
  admittedChain hN h ≫ A.a.arrow

theorem algebraSup_isChainSup (hN : Overt ρ σ 𝒩.N) (h : 𝒩.IsIncreasing A.A b) :
    𝒩.IsChainSup A.A b (algebraSup hN h) := fun T γ z => by
  rw [algebraSup, ← Category.assoc, IdealSubmonad.algebra_sup_le]
  constructor
  · intro k S e n
    refine k e _ ?_
    rw [← Category.assoc, mem_admittedChain]
    exact Locally.here ⟨n, by simpa only [Category.id_comp] using A.A.refl _⟩
  · intro k S e p hp
    rw [← Category.assoc, mem_admittedChain] at hp
    obtain ⟨V, d, hd, n, hn⟩ := hp
    refine A.A.reflect d (A.A.trans hn ?_)
    simpa only [Category.assoc] using k (d ≫ e) n

/-- Algebra maps preserve the suprema of sequences. -/
theorem algebraSup_map (hN : Overt ρ σ 𝒩.N) (f : A ⟶ B) (h : 𝒩.IsIncreasing A.A b) :
    algebraSup hN h ≫ f.f.arrow = algebraSup hN (h.map f.f) := by
  refine IsChainSup.unique ((Admitted.submonad ρ σ).algebra_separated B) (fun T γ z => ?_)
    (algebraSup_isChainSup hN (h.map f.f))
  have hf := ((Admitted.submonad ρ σ).preservesSup_iff (X := A) (Y := B) f.f).mp f.h
  rw [algebraSup, Category.assoc, ← Category.assoc]
  refine (hf (γ ≫ admittedChain hN h) z).trans ?_
  constructor
  · intro k S e n
    rw [← Category.assoc]
    refine k e _ ?_
    rw [← Category.assoc, mem_admittedChain]
    exact Locally.here ⟨n, by simpa only [Category.id_comp] using A.A.refl _⟩
  · intro k S e p hp
    rw [← Category.assoc, mem_admittedChain] at hp
    obtain ⟨V, d, hd, n, hn⟩ := hp
    refine B.A.reflect d ?_
    have k₁ := f.f.map_rel hn
    have k₂ := k (d ≫ e) n
    simp only [Category.assoc] at k₁ k₂ ⊢
    exact B.A.trans k₁ k₂

end Algebra

end NumeralObject

/-! ## Observations indexed by an overt object -/

namespace ObservedDcpo

/-- The union of the family of upper sets `k(x, -)`, `x : X`. -/
abbrev indexedUnion (P : OmegaCat ρ) (k : X ⊗ Γ ⟶ (Upper.obj P).carrier) :
    Γ ⟶ (Upper.obj P).carrier :=
  Upper.union P (Family.imageOver k ⊤)

theorem mem_indexedUnion (P : OmegaCat ρ) (k : X ⊗ Γ ⟶ (Upper.obj P).carrier)
    (p : T ⟶ P.carrier) (γ : T ⟶ Γ) :
    Upper.Mem P p (γ ≫ indexedUnion P k) ↔ Locally T (fun S e => ∃ x : S ⟶ X,
      Upper.Mem P (e ≫ p) (lift x (e ≫ γ) ≫ k)) := by
  rw [Upper.mem_union_imageOver]
  simp only [Family.Holds, holds_top, true_and]

/-- A family of observations indexed by an overt object has its union among the
observations. -/
theorem obs_indexedUnion (D : ObservedDcpo ρ σ) (hX : Overt ρ σ X)
    {k : X ⊗ Γ ⟶ (Upper.obj D.dcpo.A).carrier} (hk : D.obs.Factors k) :
    D.obs.Factors (indexedUnion D.dcpo.A k) := by
  have ho : OvertFamily ρ σ (⊤ : Subobject (X ⊗ Γ)) := by
    have e : IsIso (⊤ : Subobject (X ⊗ Γ)).arrow := (Subobject.isIso_arrow_iff_eq_top _).mpr rfl
    have hi : RelativelyOvert ρ σ (⊤ : Subobject (X ⊗ Γ)).arrow := fun _ _ _ b _ sq => by
      have : IsIso b := sq.isIso_snd_of_isIso
      exact preservesSemidecidable_iso b
    exact hi.comp (hX.projection Γ)
  have h := D.isObservation.union (toUnit Γ) (Family.imageOver k ⊤) (fun T e U hU => by
    obtain ⟨S, d, hd, x, hx, -⟩ := (Family.holds_imageOver ..).mp hU
    rw [holds_globalFamily]
    refine holds_of_cover d ?_
    rw [← hx]
    exact holds_precomp hk _) (ho.imageOver k)
  rwa [holds_globalFamily] at h

end ObservedDcpo

end EffectiveDomainTheory
