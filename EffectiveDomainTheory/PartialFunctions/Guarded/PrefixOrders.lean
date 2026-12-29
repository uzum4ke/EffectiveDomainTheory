import EffectiveDomainTheory.PartialFunctions.Guarded.FirstEntry
import EffectiveDomainTheory.PartialFunctions.IntrinsicInformation

/-!
# The posets of finite prefixes (§36, before Lemma 36.8)

The family of posets `C_n K`, `n : N`, is represented by its total object `Prefix K` with the order
inside the stages (`NumeralObject.prefixOrder`): `x ≤ y` when `x` and `y` have the same length and
`x_i ≤ y_i` for all `i` (`NumeralObject.prefixOrder_relates`). An ideal of this poset is an ideal
of one `C_n K`, uniformly in `n`.

* **Finite dependent choice** (`NumeralObject.exists_choice`): a condition on entries which can be
  satisfied at `0`, and above every solution at `i` also at `i + 1`, is satisfied by a prefix of
  any length.
* **The order is decidable** when the order of `K` is
  (`NumeralObject.isDecidable_prefixOrder`).

The uniform enumeration of `C_n K` and the basic prefixes `e_i b` are in `PrefixEnumeration`.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality IndexedLogic InternalLogic

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω : C} {ρ : SubobjectRepresentableBy Ω}
variable {S T Γ : C}

namespace NumeralObject

open InverseDiagram

variable (𝒩 : NumeralObject C) (K : OmegaCat ρ)

/-! ## The order -/

/-- `len x = len y` and `x_i ≤ y_i` for all `i`. -/
def prefixMatrix : Subobject (𝒩.Prefix K ⊗ 𝒩.Prefix K) :=
  pull (lift (fst _ _ ≫ 𝒩.len K) (snd _ _ ≫ 𝒩.len K)) (graph (𝟙 𝒩.N)) ⊓
    forallOn ρ 𝒩.N (pull (lift (entry (snd _ _ ≫ fst _ _) (fst _ _))
      (entry (snd _ _ ≫ snd _ _) (fst _ _))) K.matrix)

theorem factors_prefixMatrix (x y : T ⟶ 𝒩.Prefix K) : (𝒩.prefixMatrix K).Factors (lift x y) ↔
    x ≫ 𝒩.len K = y ≫ 𝒩.len K ∧ ∀ ⦃S : C⦄ (e : S ⟶ T) (i : S ⟶ 𝒩.N),
      K.relates (entry (e ≫ x) i) (entry (e ≫ y) i) := by
  rw [prefixMatrix, holds_inf, holds_pull, holds_forallOn, comp_lift, lift_fst_assoc,
    lift_snd_assoc]
  refine and_congr ?_ (forall_congr' fun S => forall_congr' fun e => forall_congr' fun i => ?_)
  · exact factors_graph_id _ _
  · rw [holds_pull, comp_lift, comp_entry, comp_entry, lift_fst, lift_snd_assoc, lift_snd_assoc,
      Category.assoc, Category.assoc, lift_fst, lift_snd]

theorem prefixMatrix_refl ⦃T : C⦄ (x : T ⟶ 𝒩.Prefix K) : (𝒩.prefixMatrix K).Factors (lift x x) :=
  (factors_prefixMatrix 𝒩 K x x).mpr ⟨rfl, fun _ _ _ => K.refl _⟩

theorem prefixMatrix_trans ⦃T : C⦄ {x y z : T ⟶ 𝒩.Prefix K}
    (hxy : (𝒩.prefixMatrix K).Factors (lift x y)) (hyz : (𝒩.prefixMatrix K).Factors (lift y z)) :
    (𝒩.prefixMatrix K).Factors (lift x z) := by
  rw [factors_prefixMatrix] at hxy hyz ⊢
  exact ⟨hxy.1.trans hyz.1, fun S e i => K.trans (hxy.2 e i) (hyz.2 e i)⟩

/-- **The posets `C_n K`, uniformly in `n`.** -/
def prefixOrder : OmegaCat ρ := OmegaCat.ofMatrix (𝒩.prefixMatrix K) (𝒩.prefixMatrix_refl K)
  (𝒩.prefixMatrix_trans K)

theorem prefixOrder_relates (x y : T ⟶ 𝒩.Prefix K) : (𝒩.prefixOrder K).relates x y ↔
    x ≫ 𝒩.len K = y ≫ 𝒩.len K ∧ ∀ ⦃S : C⦄ (e : S ⟶ T) (i : S ⟶ 𝒩.N),
      K.relates (entry (e ≫ x) i) (entry (e ≫ y) i) := by
  refine Iff.trans (iff_of_eq (congrArg (fun M => Subobject.Factors M (lift x y)) ?_))
    (𝒩.factors_prefixMatrix K x y)
  exact OmegaCat.matrix_ofMatrix (𝒩.prefixMatrix K) (𝒩.prefixMatrix_refl K)
    (𝒩.prefixMatrix_trans K)

variable {𝒩 K}

/-- It suffices to compare the entries up to the length. -/
theorem prefix_le_of_le {x y : T ⟶ 𝒩.Prefix K} (hl : x ≫ 𝒩.len K = y ≫ 𝒩.len K)
    (h : ∀ ⦃S : C⦄ (e : S ⟶ T) (i : S ⟶ 𝒩.N), 𝒩.le.Factors (lift i (e ≫ x ≫ 𝒩.len K)) →
      K.relates (entry (e ≫ x) i) (entry (e ≫ y) i)) : (𝒩.prefixOrder K).relates x y := by
  refine (𝒩.prefixOrder_relates K x y).mpr ⟨hl, fun S e i => ?_⟩
  have k := h e (lift i (e ≫ x ≫ 𝒩.len K) ≫ 𝒩.min ρ) (𝒩.min_le_right ρ _ _)
  have h₁ := entry_min (e ≫ x) i
  have h₂ := entry_min (e ≫ y) i
  rw [Category.assoc] at h₁ h₂
  rw [← hl] at h₂
  rwa [h₁, h₂] at k

theorem prefixOrder_separated (hK : K.IsSeparated) : (𝒩.prefixOrder K).IsSeparated :=
  fun T x y h h' => by
    have k := (𝒩.prefixOrder_relates K x y).mp h
    have k' := (𝒩.prefixOrder_relates K y x).mp h'
    exact prefix_ext k.1 fun S e i _ => hK (k.2 e i) (k'.2 e i)

/-! ## Finite dependent choice -/

/-- A prefix extends by any element above its last entry. -/
theorem exists_snoc (w : T ⟶ 𝒩.Prefix K) (a : T ⟶ K.carrier) (h : K.relates (lastOf w) a) :
    ∃ w' : T ⟶ 𝒩.Prefix K, Takes w' (w ≫ 𝒩.len K) w ∧
      w' ≫ 𝒩.len K = (w ≫ 𝒩.len K) ≫ 𝒩.succ ∧ lastOf w' = a := by
  let hD := (𝒩.isDecidable_le ρ).pull (lift (fst 𝒩.N T) (snd _ _ ≫ w ≫ 𝒩.len K))
  let f : 𝒩.N ⊗ T ⟶ K.carrier := Truth.cond hD (entry (snd 𝒩.N T ≫ w) (fst _ _)) (snd _ _ ≫ a)
  have hpos : ∀ {S : C} (e : S ⟶ T) (i : S ⟶ 𝒩.N), 𝒩.le.Factors (lift i (e ≫ w ≫ 𝒩.len K)) →
      lift i e ≫ f = entry (e ≫ w) i := by
    intro S e i hi
    rw [Truth.cond_pos hD _ _ (by rwa [holds_pull, comp_lift, lift_fst, lift_snd_assoc]),
      comp_entry, lift_snd_assoc, lift_fst]
  have hneg : ∀ {S : C} (e : S ⟶ T) (i : S ⟶ 𝒩.N), 𝒩.lt.Factors (lift (e ≫ w ≫ 𝒩.len K) i) →
      lift i e ≫ f = e ≫ a := by
    intro S e i hi
    rw [Truth.cond_neg hD _ _ ((Truth.holds_neg _ _).mpr fun V d hd => ?_), lift_snd_assoc]
    rw [holds_pull, comp_lift, Category.assoc, Category.assoc, lift_fst, lift_snd_assoc] at hd
    have hi' := holds_precomp hi d
    rw [comp_lift] at hi'
    exact 𝒩.degenerate_of_lt_le ρ hi' hd
  obtain ⟨w', hl, he⟩ := exists_prefix ((w ≫ 𝒩.len K) ≫ 𝒩.succ) f (fun S e i j hij _ => by
    refine 𝒩.relates_of_le_cases K j (e ≫ w ≫ 𝒩.len K) (fun V d hd => ?_) (fun V d hd => ?_)
    · rw [← Category.assoc d, ← Category.assoc d, comp_lift, comp_lift]
      rw [← Category.assoc] at hd
      rw [hpos _ _ hd, hpos _ _ (𝒩.le_trans (𝒩.le_precomp hij d) hd)]
      exact entry_mono _ (𝒩.le_precomp hij d)
    · rw [← Category.assoc d, ← Category.assoc d, comp_lift, comp_lift]
      rw [← Category.assoc] at hd
      rw [hneg _ _ hd]
      refine 𝒩.relates_of_le_cases K (d ≫ i) ((d ≫ e) ≫ w ≫ 𝒩.len K)
        (fun U c hc => ?_) (fun U c hc => ?_)
      · rw [← Category.assoc c, comp_lift]
        rw [← Category.assoc c (d ≫ e)] at hc
        rw [hpos _ _ hc]
        refine K.trans (entry_le_last _ _) ?_
        have k := K.reindex (c ≫ d ≫ e) h
        rw [comp_lastOf] at k
        simpa only [Category.assoc] using k
      · rw [← Category.assoc c, comp_lift]
        rw [← Category.assoc] at hc
        rw [hneg _ _ hc, Category.assoc]
        exact K.refl _)
  refine ⟨w', ⟨?_, rfl, fun S e i hi => ?_⟩, hl, ?_⟩
  · rw [hl]
    exact 𝒩.le_of_lt (𝒩.lt_succ_self _)
  · rw [he e i (𝒩.le_trans hi (𝒩.le_precomp (𝒩.le_of_lt (𝒩.lt_succ_self _)) e)), hpos e i hi]
  · have k := he (𝟙 T) ((w ≫ 𝒩.len K) ≫ 𝒩.succ) (by rw [Category.id_comp]; exact 𝒩.le_refl _)
    rw [Category.id_comp, hneg _ _ (by rw [Category.id_comp]; exact 𝒩.lt_succ_self _),
      Category.id_comp] at k
    rw [lastOf, hl, k]

/-- **Finite dependent choice.** If some `y` satisfies `Q` at `0`, and above every `y` which
satisfies `Q` at `i` there is one which satisfies `Q` at `i + 1`, then for every `n` there is a
prefix `(w₀ ≤ ⋯ ≤ w_n)` such that `w_i` satisfies `Q` at `i`, for all `i ≤ n`. The existence is in
the given context, by induction on `n`. -/
theorem exists_choice (Q : Subobject (𝒩.N ⊗ (K.carrier ⊗ Γ)))
    (h0 : ∀ ⦃T : C⦄ (γ : T ⟶ Γ), Locally T fun S e => ∃ y : S ⟶ K.carrier,
      Q.Factors (lift (𝒩.zeroAt S) (lift y (e ≫ γ))))
    (hs : ∀ ⦃T : C⦄ (i : T ⟶ 𝒩.N) (y : T ⟶ K.carrier) (γ : T ⟶ Γ), Q.Factors (lift i (lift y γ)) →
      Locally T fun S e => ∃ y' : S ⟶ K.carrier, K.relates (e ≫ y) y' ∧
        Q.Factors (lift (e ≫ i ≫ 𝒩.succ) (lift y' (e ≫ γ))))
    (n : T ⟶ 𝒩.N) (γ : T ⟶ Γ) : Locally T fun S e => ∃ w : S ⟶ 𝒩.Prefix K, w ≫ 𝒩.len K = e ≫ n ∧
      ∀ ⦃V : C⦄ (d : V ⟶ S) (i : V ⟶ 𝒩.N), 𝒩.le.Factors (lift i (d ≫ e ≫ n)) →
        Q.Factors (lift i (lift (entry (d ≫ w) i) (d ≫ e ≫ γ))) := by
  let B : Subobject (𝒩.Prefix K ⊗ (𝒩.N ⊗ Γ)) :=
    pull (lift (fst _ _ ≫ 𝒩.len K) (snd _ _ ≫ fst _ _)) (graph (𝟙 𝒩.N)) ⊓
      forallOn ρ 𝒩.N (implies ρ (pull (lift (fst _ _) (snd _ _ ≫ snd _ _ ≫ fst _ _)) 𝒩.le)
        (pull (lift (fst _ _) (lift (entry (snd _ _ ≫ fst _ _) (fst _ _))
          (snd _ _ ≫ snd _ _ ≫ snd _ _))) Q))
  have hB : ∀ {S : C} (w : S ⟶ 𝒩.Prefix K) (m : S ⟶ 𝒩.N) (γ : S ⟶ Γ),
      B.Factors (lift w (lift m γ)) ↔ w ≫ 𝒩.len K = m ∧ ∀ ⦃V : C⦄ (d : V ⟶ S) (i : V ⟶ 𝒩.N),
        𝒩.le.Factors (lift i (d ≫ m)) → Q.Factors (lift i (lift (entry (d ≫ w) i) (d ≫ γ))) := by
    intro S w m γ
    rw [holds_inf, holds_pull, comp_lift, lift_fst_assoc, lift_snd_assoc, lift_fst, holds_forallOn]
    refine and_congr (factors_graph_id _ _) ⟨fun h V d i hi => ?_, fun h V d i => ?_⟩
    · have k := (holds_implies _ _ _ _).mp (h d i) (𝟙 V) (by
        rw [Category.id_comp, holds_pull]
        simpa only [comp_lift, lift_fst, lift_snd_assoc, Category.assoc, lift_snd] using hi)
      rw [Category.id_comp, holds_pull] at k
      simpa only [comp_lift, lift_fst, lift_snd_assoc, Category.assoc, lift_snd, comp_entry] using k
    · refine (holds_implies _ _ _ _).mpr fun U c hc => ?_
      rw [holds_pull] at hc ⊢
      simp only [comp_lift, lift_fst, lift_snd_assoc, Category.assoc, lift_snd, comp_entry] at hc ⊢
      have k := h (c ≫ d) (c ≫ i) (by rwa [Category.assoc])
      simpa only [Category.assoc] using k
  let A : Subobject (𝒩.N ⊗ Γ) := existsOn (𝒩.Prefix K) B
  have hA := 𝒩.induction A (fun S γ => ?_) (fun S m γ hm => ?_) n γ
  · refine ((holds_existsOn B _).mp hA).map fun S e ⟨w, hw⟩ => ⟨w, ?_⟩
    rw [comp_lift, hB] at hw
    exact hw
  · refine (holds_existsOn B _).mpr ((h0 γ).map fun V e ⟨y, hy⟩ => ⟨y ≫ single 𝒩 K, ?_⟩)
    rw [comp_lift, comp_zeroAt, hB]
    refine ⟨single_len y, fun U d i hi => ?_⟩
    rw [comp_zeroAt] at hi
    have e0 := 𝒩.le_antisymm ρ hi (𝒩.zero_le i)
    have k := holds_precomp hy d
    have k' : entry ((d ≫ y) ≫ single 𝒩 K) (𝒩.zeroAt U) = d ≫ y := single_head (d ≫ y)
    rw [e0, ← Category.assoc d y, k']
    simpa only [comp_lift, comp_zeroAt] using k
  · refine (holds_existsOn B _).mpr (((holds_existsOn B _).mp hm).bind fun V e ⟨w, hw⟩ => ?_)
    rw [comp_lift, hB] at hw
    obtain ⟨hl, hw⟩ := hw
    have k := hw (𝟙 V) (e ≫ m) (by rw [Category.id_comp]; exact 𝒩.le_refl _)
    rw [Category.id_comp, Category.id_comp, ← hl] at k
    refine (hs _ _ _ k).map fun U d ⟨y, hy, hQ⟩ => ?_
    obtain ⟨w', ht, hl', hy'⟩ := exists_snoc (d ≫ w) y (by rwa [← comp_lastOf])
    refine ⟨w', ?_⟩
    rw [comp_lift, hB]
    have hlen : (d ≫ w) ≫ 𝒩.len K = (d ≫ e) ≫ m := by rw [Category.assoc, hl, Category.assoc]
    rw [hlen] at ht hl'
    refine ⟨by rw [hl', Category.assoc], fun U' c i hi => ?_⟩
    rw [𝒩.factors_le_iff_lt] at hi
    have hc : ∀ {W : C} (b : W ⟶ U'), b ≫ lift i (lift (entry (c ≫ w') i) (c ≫ (d ≫ e) ≫ γ)) =
        lift (b ≫ i) (lift (entry ((b ≫ c) ≫ w') (b ≫ i)) ((b ≫ c ≫ d) ≫ e ≫ γ)) := by
      intro W b
      simp only [comp_lift, comp_entry, Category.assoc]
    refine 𝒩.lt_succ_cases ρ hi (fun W b hb => ?_) (fun W b hb => ?_)
    · replace hb : 𝒩.le.Factors (lift (b ≫ i) ((b ≫ c ≫ d ≫ e) ≫ m)) :=
        (𝒩.factors_le_iff_lt _ _).mpr (by simpa only [Category.assoc] using hb)
      rw [hc, ← ht.entry (b ≫ c) (b ≫ i) (by simpa only [Category.assoc] using hb)]
      have q := hw (b ≫ c ≫ d) (b ≫ i) (by simpa only [Category.assoc] using hb)
      simpa only [Category.assoc] using q
    · have q := holds_precomp hQ (b ≫ c)
      have hlast : entry ((b ≫ c) ≫ w') (b ≫ i) = (b ≫ c) ≫ y := by
        rw [← hy', comp_lastOf, lastOf, Category.assoc (b ≫ c) w', hl', hb]
        simp only [Category.assoc]
      rw [hc, hlast, hb]
      rw [comp_lift, comp_lift, hl] at q
      simpa only [Category.assoc] using q

/-! ## The decidable order -/

/-- The bounded universal quantifier of a decidable predicate is decidable. -/
theorem isDecidable_boundedForall {D : Subobject (𝒩.N ⊗ Γ)} (hD : Truth.IsDecidable ρ D) :
    Truth.IsDecidable ρ (𝒩.boundedForall ρ D) := by
  let A : Subobject (𝒩.N ⊗ Γ) := pull (Truth.name ρ (𝒩.boundedForall ρ D)) (Truth.decidable ρ)
  have hA : ∀ {T : C} (x : T ⟶ 𝒩.N ⊗ Γ),
      A.Factors x ↔ Truth.IsDecidable ρ (pull x (𝒩.boundedForall ρ D)) := by
    intro T x
    rw [holds_pull, Truth.IsDecidable, Truth.name_pull]
  have k := 𝒩.induction A
    (fun T γ => (hA _).mpr (Truth.isDecidable_top.of_eq (𝒩.boundedForall_zero D γ).symm))
    (fun T n γ hn => (hA _).mpr (by
      rw [𝒩.boundedForall_succ]
      exact ((hA _).mp hn).inf (hD.pull _)))
    (fst _ _) (snd _ _)
  rw [lift_fst_snd, hA] at k
  simpa only [Subobject.pullback_id] using k

/-- **The order of `C_n K` is decidable**, uniformly in `n`, by finite comparison. -/
theorem isDecidable_prefixOrder (hK : Truth.IsDecidable ρ K.matrix) :
    Truth.IsDecidable ρ (𝒩.prefixOrder K).matrix := by
  let D : Subobject (𝒩.N ⊗ (𝒩.Prefix K ⊗ 𝒩.Prefix K)) :=
    pull (lift (entry (snd _ _ ≫ fst _ _) (fst _ _)) (entry (snd _ _ ≫ snd _ _) (fst _ _))) K.matrix
  have hD : ∀ {S : C} (i : S ⟶ 𝒩.N) (x y : S ⟶ 𝒩.Prefix K),
      D.Factors (lift i (lift x y)) ↔ K.relates (entry x i) (entry y i) := by
    intro S i x y
    simp only [D, holds_pull, comp_lift, comp_entry, lift_fst, lift_snd_assoc, lift_snd]
  refine (((𝒩.isDecidable_graph (ρ := ρ)).pull
    (lift (fst (𝒩.Prefix K) (𝒩.Prefix K) ≫ 𝒩.len K) (snd _ _ ≫ 𝒩.len K))).inf
      ((𝒩.isDecidable_boundedForall (hK.pull _ : Truth.IsDecidable ρ D)).pull
        (lift (fst _ _ ≫ 𝒩.len K ≫ 𝒩.succ) (𝟙 _)))).of_eq (eq_of_holds fun S z => ?_)
  obtain ⟨x, y, rfl⟩ : ∃ x y, z = lift x y := ⟨z ≫ fst _ _, z ≫ snd _ _, by simp⟩
  refine Iff.trans ?_ (𝒩.prefixOrder_relates K x y).symm
  rw [holds_inf, holds_pull, holds_pull, comp_lift, comp_lift, lift_fst_assoc, lift_snd_assoc,
    lift_fst_assoc, Category.comp_id, holds_boundedForall]
  refine (and_congr_left' (factors_graph_id _ _)).trans (and_congr_right fun hl => ?_)
  refine ⟨fun h => ((𝒩.prefixOrder_relates K x y).mp (prefix_le_of_le hl fun V e i hi => ?_)).2,
    fun h V e i _ => ?_⟩
  · have k := h e i (by rwa [← Category.assoc, ← Category.assoc, ← 𝒩.factors_le_iff_lt,
      Category.assoc])
    rwa [comp_lift, hD] at k
  · rw [comp_lift, hD]
    exact h e i

end NumeralObject

end EffectiveDomainTheory
