import EffectiveDomainTheory.PartialFunctions.Guarded.PrefixEnumeration

/-!
# Ideals of finite prefixes (Lemma 36.8)

Let `K` be a poset with a least element. An ideal of `Σ_n C_n K` lies in one stage
(`NumeralObject.idealLen`). For an increasing tuple `I` of ideals of `K` and an ideal `J` of
prefixes, both of length `n`, define

  `Φ(I)(g) ⇔ ∀ i ≤ n. I_i(g_i)`   (`NumeralObject.prefixIdeal`, `NumeralObject.mem_prefixIdeal`),
  `Ψ(J)_i(b) ⇔ J(e_i b)`          (`NumeralObject.idealPrefix`, `NumeralObject.mem_idealPrefix`).

These are inverse order isomorphisms, uniformly in `n`:

  `C_n (Idl K) ≅ Idl (C_n K)`     (`NumeralObject.prefixIdealsIso`).

Truncation of tuples corresponds to the lower image along truncation of prefixes
(`NumeralObject.mem_prefixIdeal_takes`).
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

variable {𝒩 : NumeralObject C} {K : OmegaCat ρ} {b : 𝟙_ C ⟶ K.carrier}

variable (ρ) (𝒩) in
include ρ in
/-- `i ≤ n` or `n < i`. -/
theorem le_lt_cases (i n : T ⟶ 𝒩.N) {R : Subobject Γ} {w : T ⟶ Γ}
    (h₁ : ∀ ⦃S : C⦄ (e : S ⟶ T), 𝒩.le.Factors (lift (e ≫ i) (e ≫ n)) → R.Factors (e ≫ w))
    (h₂ : ∀ ⦃S : C⦄ (e : S ⟶ T), 𝒩.lt.Factors (lift (e ≫ n) (e ≫ i)) → R.Factors (e ≫ w)) :
    R.Factors w :=
  𝒩.trichotomy ρ i n (fun _ e h => h₁ e (𝒩.le_of_lt h))
    (fun _ e h => h₁ e (by rw [h]; exact 𝒩.le_refl _)) h₂

/-- Every ideal contains bottom. -/
theorem mem_bot (hb : ∀ ⦃T : C⦄ (a : T ⟶ K.carrier), K.relates (toUnit T ≫ b) a)
    (I : T ⟶ (Ideal.obj K).carrier) : Ideal.Mem K (toUnit T ≫ b) I := by
  obtain ⟨S, e, he, a, ha⟩ := Ideal.inhabited K I
  have := he
  refine Ideal.mem_reflect K e ?_
  rw [comp_toUnit_assoc]
  exact Ideal.lower K (hb a) ha

theorem mem_of_relates {I I' : T ⟶ (Ideal.obj K).carrier} (h : (Ideal.obj K).relates I I')
    {a : T ⟶ K.carrier} (ha : Ideal.Mem K a I) : Ideal.Mem K a I' := by
  have k := (Ideal.relates_iff K I I').mp h (𝟙 T) a (by rwa [Category.id_comp])
  rwa [Category.id_comp] at k

/-! ## `Φ` -/

section Phi

variable (𝒩 K) in
/-- `∀ i. I_i(g_i)`. -/
def coordinatewise : Subobject (𝒩.Prefix K ⊗ 𝒩.Prefix (Ideal.obj K)) :=
  pull (lift (fst _ _ ≫ 𝒩.len K) (snd _ _ ≫ 𝒩.len _)) (graph (𝟙 𝒩.N)) ⊓
    forallOn ρ 𝒩.N (pull (lift (entry (snd _ _ ≫ fst _ _) (fst _ _))
      (entry (snd _ _ ≫ snd _ _) (fst _ _))) (Ideal.family K))

theorem holds_coordinatewise (g : T ⟶ 𝒩.Prefix K) (I : T ⟶ 𝒩.Prefix (Ideal.obj K)) :
    Family.Holds (coordinatewise 𝒩 K) g I ↔ g ≫ 𝒩.len K = I ≫ 𝒩.len _ ∧
      ∀ ⦃S : C⦄ (e : S ⟶ T) (i : S ⟶ 𝒩.N), Ideal.Mem K (entry (e ≫ g) i) (entry (e ≫ I) i) := by
  rw [Family.Holds, coordinatewise, holds_inf, holds_pull, holds_forallOn, comp_lift,
    lift_fst_assoc, lift_snd_assoc]
  refine and_congr (factors_graph_id _ _)
    (forall_congr' fun S => forall_congr' fun e => forall_congr' fun i => ?_)
  rw [holds_pull, comp_lift, comp_entry, comp_entry, lift_fst, lift_snd_assoc, lift_snd_assoc,
    Category.assoc, Category.assoc, lift_fst, lift_snd]

/-- It suffices to consider the entries up to the length. -/
theorem holds_coordinatewise_of_le {g : T ⟶ 𝒩.Prefix K} {I : T ⟶ 𝒩.Prefix (Ideal.obj K)}
    (hl : g ≫ 𝒩.len K = I ≫ 𝒩.len _)
    (h : ∀ ⦃S : C⦄ (e : S ⟶ T) (i : S ⟶ 𝒩.N), 𝒩.le.Factors (lift i (e ≫ g ≫ 𝒩.len K)) →
      Ideal.Mem K (entry (e ≫ g) i) (entry (e ≫ I) i)) :
    Family.Holds (coordinatewise 𝒩 K) g I := by
  refine (holds_coordinatewise g I).mpr ⟨hl, fun S e i => ?_⟩
  have k := h e (lift i (e ≫ g ≫ 𝒩.len K) ≫ 𝒩.min ρ) (𝒩.min_le_right ρ _ _)
  have h₁ := entry_min (e ≫ g) i
  have h₂ := entry_min (e ≫ I) i
  rw [Category.assoc] at h₁ h₂
  rw [← hl] at h₂
  rwa [h₁, h₂] at k

variable (hb : ∀ ⦃T : C⦄ (a : T ⟶ K.carrier), K.relates (toUnit T ≫ b) a)
include hb

/-- **Common upper prefixes** are constructed by finite dependent choice. -/
theorem isIdeal_coordinatewise : Ideal.IsIdeal (𝒩.prefixOrder K) (coordinatewise 𝒩 K) where
  lower {T} I g g' h hg := by
    rw [holds_coordinatewise] at hg ⊢
    have h := (𝒩.prefixOrder_relates K _ _).mp h
    exact ⟨h.1.trans hg.1, fun S e i => Ideal.lower K (h.2 e i) (hg.2 e i)⟩
  inhabited {T} I := by
    refine Locally.here ⟨fromAt hb (I ≫ 𝒩.len _) (𝒩.zeroAt T) (toUnit T ≫ b), ?_⟩
    rw [Category.id_comp, holds_coordinatewise]
    refine ⟨fromAt_len hb _ _ _, fun S e i => ?_⟩
    rw [entry_fromAt_of_le hb _ _ _ e i (by
      rw [𝒩.min_of_le ρ (𝒩.zero_le _), comp_zeroAt]; exact 𝒩.zero_le i), comp_toUnit_assoc]
    exact mem_bot hb _
  directed {T} I g h hg hh := by
    rw [holds_coordinatewise] at hg hh
    let Q : Subobject (𝒩.N ⊗ (K.carrier ⊗ T)) :=
      pull (lift (snd _ _ ≫ fst _ _) (entry (snd _ _ ≫ snd _ _ ≫ I) (fst _ _))) (Ideal.family K) ⊓
        (pull (lift (entry (snd _ _ ≫ snd _ _ ≫ g) (fst _ _)) (snd _ _ ≫ fst _ _)) K.matrix ⊓
          pull (lift (entry (snd _ _ ≫ snd _ _ ≫ h) (fst _ _)) (snd _ _ ≫ fst _ _)) K.matrix)
    have hQ : ∀ {S : C} (i : S ⟶ 𝒩.N) (y : S ⟶ K.carrier) (e : S ⟶ T),
        Q.Factors (lift i (lift y e)) ↔ Ideal.Mem K y (entry (e ≫ I) i) ∧
          K.relates (entry (e ≫ g) i) y ∧ K.relates (entry (e ≫ h) i) y := by
      intro S i y e
      rw [holds_inf, holds_inf, holds_pull, holds_pull, holds_pull]
      simp only [comp_lift, comp_entry, lift_fst, lift_snd_assoc]
    refine (exists_choice Q (fun S e => ?_) (fun S i y e h' => ?_) (I ≫ 𝒩.len _) (𝟙 T)).map
      fun S e ⟨w, hl, hw⟩ => ⟨w, ?_, ?_, ?_⟩
    · refine (Ideal.directed K (hg.2 e (𝒩.zeroAt S)) (hh.2 e (𝒩.zeroAt S))).map
        fun V d ⟨z, hz, h₁, h₂⟩ => ⟨z, (hQ _ _ _).mpr ?_⟩
      rw [comp_entry, comp_zeroAt, ← Category.assoc] at hz h₁ h₂
      exact ⟨hz, h₁, h₂⟩
    · obtain ⟨hy, -, -⟩ := (hQ _ _ _).mp h'
      have hy' : Ideal.Mem K y (entry (e ≫ I) (i ≫ 𝒩.succ)) :=
        mem_of_relates (entry_mono _ (𝒩.le_of_lt (𝒩.lt_succ_self i))) hy
      refine (Ideal.directed K (hg.2 e (i ≫ 𝒩.succ)) (hh.2 e (i ≫ 𝒩.succ))).bind
        fun V d ⟨z, hz, h₁, h₂⟩ => ?_
      refine (Ideal.directed K hz (Ideal.mem_reindex K hy' d)).map
        fun U c ⟨z', hz', h₃, h₄⟩ => ⟨z', ?_, (hQ _ _ _).mpr ⟨?_, ?_, ?_⟩⟩
      · rwa [Category.assoc]
      · simpa only [comp_entry, Category.assoc] using hz'
      · have k := K.trans (K.reindex c h₁) h₃
        simpa only [comp_entry, Category.assoc] using k
      · have k := K.trans (K.reindex c h₂) h₃
        simpa only [comp_entry, Category.assoc] using k
    · refine holds_coordinatewise_of_le (by rw [hl, Category.assoc]) fun V d i hi => ?_
      rw [hl] at hi
      have k := ((hQ _ _ _).mp (hw d i hi)).1
      simpa only [Category.comp_id, Category.assoc] using k
    · refine prefix_le_of_le (by rw [hl, Category.assoc, hg.1]) fun V d i hi => ?_
      rw [Category.assoc, hg.1] at hi
      have k := ((hQ _ _ _).mp (hw d i hi)).2.1
      simpa only [Category.comp_id, Category.assoc] using k
    · refine prefix_le_of_le (by rw [hl, Category.assoc, hh.1]) fun V d i hi => ?_
      rw [Category.assoc, hh.1] at hi
      have k := ((hQ _ _ _).mp (hw d i hi)).2.2
      simpa only [Category.comp_id, Category.assoc] using k

/-- **`Φ(I) = {g | ∀ i. I_i(g_i)}`**, an ideal of prefixes. -/
def prefixIdeal : 𝒩.Prefix (Ideal.obj K) ⟶ (Ideal.obj (𝒩.prefixOrder K)).carrier :=
  Ideal.encode (𝒩.prefixOrder K) (coordinatewise 𝒩 K) (isIdeal_coordinatewise hb)

theorem mem_prefixIdeal (g : T ⟶ 𝒩.Prefix K) (I : T ⟶ 𝒩.Prefix (Ideal.obj K)) :
    Ideal.Mem (𝒩.prefixOrder K) g (I ≫ prefixIdeal hb) ↔ g ≫ 𝒩.len K = I ≫ 𝒩.len _ ∧
      ∀ ⦃S : C⦄ (e : S ⟶ T) (i : S ⟶ 𝒩.N), Ideal.Mem K (entry (e ≫ g) i) (entry (e ≫ I) i) :=
  (Ideal.mem_encode _ _ (isIdeal_coordinatewise hb) g I).trans (holds_coordinatewise g I)

/-- **`e_i b ∈ Φ(I)` if and only if `b ∈ I_i`.** -/
theorem fromAt_mem_prefixIdeal {I : T ⟶ 𝒩.Prefix (Ideal.obj K)} {n i : T ⟶ 𝒩.N}
    {a : T ⟶ K.carrier} (hn : I ≫ 𝒩.len _ = n) :
    Ideal.Mem (𝒩.prefixOrder K) (fromAt hb n i a) (I ≫ prefixIdeal hb) ↔
      Ideal.Mem K a (entry I i) := by
  rw [mem_prefixIdeal]
  refine ⟨fun h => ?_, fun h => ⟨(fromAt_len hb n i a).trans hn.symm, fun S e j => ?_⟩⟩
  · have k := h.2 (𝟙 T) i
    rwa [Category.id_comp, Category.id_comp, entry_fromAt] at k
  · refine 𝒩.le_lt_cases ρ (e ≫ lift i n ≫ 𝒩.min ρ) j (R := Ideal.family K)
      (w := lift (entry (e ≫ fromAt hb n i a) j) (entry (e ≫ I) j)) (fun V d hd => ?_)
      (fun V d hd => ?_)
    · rw [comp_lift, comp_entry, comp_entry, ← Category.assoc d, ← Category.assoc d e I,
        entry_fromAt_of_le hb n i a (d ≫ e) (d ≫ j) (by rwa [Category.assoc])]
      have k := entry_min I i
      rw [hn] at k
      rw [← k] at h
      have h' := Ideal.mem_reindex K h (d ≫ e)
      rw [comp_entry, Category.assoc d e (lift i n ≫ 𝒩.min ρ)] at h'
      exact mem_of_relates (entry_mono _ hd) h'
    · rw [comp_lift, comp_entry, comp_entry, ← Category.assoc d, ← Category.assoc d e I,
        entry_fromAt_of_lt hb n i a (d ≫ e) (d ≫ j) (by rwa [Category.assoc])]
      exact mem_bot hb _

/-- `Φ` preserves and reflects inclusion. -/
theorem prefixIdeal_relates (I I' : T ⟶ 𝒩.Prefix (Ideal.obj K)) :
    (Ideal.obj (𝒩.prefixOrder K)).relates (I ≫ prefixIdeal hb) (I' ≫ prefixIdeal hb) ↔
      (𝒩.prefixOrder (Ideal.obj K)).relates I I' := by
  refine ⟨fun h => (𝒩.prefixOrder_relates _ _ _).mpr ⟨?_, fun S e i => ?_⟩,
    fun h => (Ideal.relates_iff _ _ _).mpr fun S e g hg => ?_⟩
  · obtain ⟨S, e, he, g, hg⟩ := Ideal.inhabited _ (I ≫ prefixIdeal hb)
    have := he
    have hg' := (Ideal.relates_iff _ _ _).mp h e g hg
    rw [← Category.assoc, mem_prefixIdeal] at hg hg'
    refine (cancel_epi e).mp ?_
    rw [← Category.assoc, ← hg.1, hg'.1, Category.assoc]
  · refine (Ideal.relates_iff K _ _).mpr fun V d a ha => ?_
    rw [comp_entry, ← Category.assoc] at ha ⊢
    have k := (fromAt_mem_prefixIdeal hb rfl).mpr ha
    rw [Category.assoc (d ≫ e) I (prefixIdeal hb)] at k
    have k' := (Ideal.relates_iff _ _ _).mp h (d ≫ e) _ k
    rw [← Category.assoc, mem_prefixIdeal] at k'
    have k'' := k'.2 (𝟙 V) (d ≫ i)
    rwa [Category.id_comp, Category.id_comp, entry_fromAt] at k''
  · rw [← Category.assoc, mem_prefixIdeal] at hg ⊢
    have h := (𝒩.prefixOrder_relates _ _ _).mp h
    refine ⟨hg.1.trans (by rw [Category.assoc, h.1, Category.assoc]), fun V d i => ?_⟩
    have k := h.2 (d ≫ e) i
    rw [Category.assoc, Category.assoc] at k
    exact mem_of_relates k (hg.2 d i)

end Phi

/-! ## The stage of an ideal of prefixes -/

/-- An ideal of prefixes lies in one stage. -/
theorem exists_idealLen : ∃ l : (Ideal.obj (𝒩.prefixOrder K)).carrier ⟶ 𝒩.N,
    ∀ ⦃T : C⦄ (g : T ⟶ 𝒩.Prefix K) (J : T ⟶ (Ideal.obj (𝒩.prefixOrder K)).carrier),
      Ideal.Mem (𝒩.prefixOrder K) g J → g ≫ 𝒩.len K = J ≫ l := by
  let B := 𝒩.prefixOrder K
  let P : Subobject (𝒩.N ⊗ (Ideal.obj B).carrier) := existsOn (𝒩.Prefix K)
    (pull (lift (fst _ _) (snd _ _ ≫ snd _ _)) (Ideal.family B) ⊓
      pull (lift (fst _ _ ≫ 𝒩.len K) (snd _ _ ≫ fst _ _)) (graph (𝟙 𝒩.N)))
  have hP : ∀ {S : C} (n : S ⟶ 𝒩.N) (J : S ⟶ (Ideal.obj B).carrier), P.Factors (lift n J) ↔
      Locally S fun V e => ∃ g : V ⟶ 𝒩.Prefix K, Ideal.Mem B g (e ≫ J) ∧ g ≫ 𝒩.len K = e ≫ n := by
    intro S n J
    refine (holds_existsOn _ _).trans (iff_of_eq (congrArg (Locally S) ?_))
    funext V e
    refine propext (exists_congr fun g => ?_)
    rw [holds_inf, holds_pull, holds_pull, comp_lift, comp_lift, comp_lift, lift_fst,
      lift_snd_assoc, lift_snd, lift_fst_assoc, lift_snd_assoc, lift_fst]
    exact and_congr_right fun _ => factors_graph_id _ _
  have hu : ∀ {S : C} {J : S ⟶ (Ideal.obj B).carrier} {g g' : S ⟶ 𝒩.Prefix K},
      Ideal.Mem B g J → Ideal.Mem B g' J → g ≫ 𝒩.len K = g' ≫ 𝒩.len K := by
    intro S J g g' hg hg'
    obtain ⟨V, d, hd, z, -, h₁, h₂⟩ := Ideal.directed B hg hg'
    have := hd
    have h₁ := ((𝒩.prefixOrder_relates K _ _).mp h₁).1
    have h₂ := ((𝒩.prefixOrder_relates K _ _).mp h₂).1
    refine (cancel_epi d).mp ?_
    rw [← Category.assoc, ← Category.assoc, h₁, h₂]
  obtain ⟨l, hl⟩ := exists_of_locally_unique P (𝟙 (Ideal.obj B).carrier) (fun S e n n' h h' => by
      obtain ⟨V, d, hd, g, hg, hn⟩ := (hP _ _).mp h
      have := hd
      obtain ⟨V', d', hd', g', hg', hn'⟩ := (hP _ _).mp (holds_precomp h' d |> fun k => by
        rwa [comp_lift] at k)
      have := hd'
      refine (cancel_epi (d' ≫ d)).mp ?_
      have k := hu (Ideal.mem_reindex B hg d') hg'
      rw [Category.assoc, hn, hn'] at k
      simpa only [Category.assoc] using k)
    ((Ideal.inhabited B (𝟙 _)).map fun S e ⟨g, hg⟩ =>
      ⟨g ≫ 𝒩.len K, (hP _ _).mpr (Locally.here ⟨g, by rwa [Category.id_comp], by
        rw [Category.id_comp]⟩)⟩)
  refine ⟨l, fun T g J hg => ?_⟩
  have k := holds_precomp hl J
  rw [comp_lift, Category.comp_id] at k
  obtain ⟨V, d, hd, g', hg', hn⟩ := (hP _ _).mp k
  have := hd
  refine (cancel_epi d).mp ?_
  rw [← hn, ← Category.assoc]
  exact hu (Ideal.mem_reindex B hg d) hg'

variable (𝒩 K) in
/-- **The stage of an ideal of prefixes.** -/
def idealLen : (Ideal.obj (𝒩.prefixOrder K)).carrier ⟶ 𝒩.N := exists_idealLen.choose

theorem len_of_mem {g : T ⟶ 𝒩.Prefix K} {J : T ⟶ (Ideal.obj (𝒩.prefixOrder K)).carrier}
    (h : Ideal.Mem (𝒩.prefixOrder K) g J) : g ≫ 𝒩.len K = J ≫ idealLen 𝒩 K :=
  exists_idealLen.choose_spec g J h

/-! ## `Ψ` -/

section Psi

variable (sep : K.IsSeparated)
  (hb : ∀ ⦃T : C⦄ (a : T ⟶ K.carrier), K.relates (toUnit T ≫ b) a)

/-- `{b | e_i b ∈ J}`, in the variables `b` and `(i, J)`. -/
def coordinate : Subobject (K.carrier ⊗ (𝒩.N ⊗ (Ideal.obj (𝒩.prefixOrder K)).carrier)) :=
  pull (lift (fromAt hb (snd _ _ ≫ snd _ _ ≫ idealLen 𝒩 K) (snd _ _ ≫ fst _ _) (fst _ _))
    (snd _ _ ≫ snd _ _)) (Ideal.family (𝒩.prefixOrder K))

include sep in
theorem holds_coordinate (a : T ⟶ K.carrier) (i : T ⟶ 𝒩.N)
    (J : T ⟶ (Ideal.obj (𝒩.prefixOrder K)).carrier) :
    Family.Holds (coordinate hb) a (lift i J) ↔
      Ideal.Mem (𝒩.prefixOrder K) (fromAt hb (J ≫ idealLen 𝒩 K) i a) J := by
  rw [Family.Holds, coordinate, holds_pull, comp_lift, comp_fromAt hb sep, lift_snd_assoc,
    lift_snd_assoc, lift_snd_assoc, lift_snd_assoc, lift_fst, lift_fst]
  exact iff_of_eq (congrArg (fun J' => Ideal.Mem (𝒩.prefixOrder K) _ J') (lift_snd i J))

include sep in
theorem isIdeal_coordinate : Ideal.IsIdeal K (coordinate (𝒩 := 𝒩) hb) where
  lower {T} j a a' h ha := by
    obtain ⟨i, J, rfl⟩ : ∃ i J, j = lift i J := ⟨j ≫ fst _ _, j ≫ snd _ _, by simp⟩
    rw [holds_coordinate sep] at ha ⊢
    exact Ideal.lower _ (fromAt_mono hb _ _ h) ha
  inhabited {T} j := by
    obtain ⟨i, J, rfl⟩ : ∃ i J, j = lift i J := ⟨j ≫ fst _ _, j ≫ snd _ _, by simp⟩
    refine (Ideal.inhabited _ J).map fun S e ⟨g, hg⟩ => ⟨toUnit S ≫ b, ?_⟩
    rw [comp_lift, holds_coordinate sep]
    exact Ideal.lower _ (fromAt_bot_le hb _ (len_of_mem hg)) hg
  directed {T} j a a' ha ha' := by
    obtain ⟨i, J, rfl⟩ : ∃ i J, j = lift i J := ⟨j ≫ fst _ _, j ≫ snd _ _, by simp⟩
    rw [holds_coordinate sep] at ha ha'
    refine (Ideal.directed _ ha ha').map fun S e ⟨u, hu, h, h'⟩ => ⟨entry u (e ≫ i), ?_, ?_, ?_⟩
    · rw [comp_lift, holds_coordinate sep, ← len_of_mem hu]
      exact Ideal.lower _ (fromAt_entry_le hb u (e ≫ i)) hu
    · rw [comp_fromAt hb sep] at h
      exact (fromAt_le_iff hb (by rw [len_of_mem hu, Category.assoc])).mp h
    · rw [comp_fromAt hb sep] at h'
      exact (fromAt_le_iff hb (by rw [len_of_mem hu, Category.assoc])).mp h'

include sep in
theorem exists_idealPrefix : ∃ w : (Ideal.obj (𝒩.prefixOrder K)).carrier ⟶ 𝒩.Prefix (Ideal.obj K),
    w ≫ 𝒩.len _ = idealLen 𝒩 K ∧ ∀ ⦃T : C⦄ (J : T ⟶ (Ideal.obj (𝒩.prefixOrder K)).carrier)
      (i : T ⟶ 𝒩.N) (a : T ⟶ K.carrier), Ideal.Mem K a (entry (J ≫ w) i) ↔
        Ideal.Mem (𝒩.prefixOrder K) (fromAt hb (J ≫ idealLen 𝒩 K) i a) J := by
  have hf := isIdeal_coordinate (𝒩 := 𝒩) sep hb
  have hm : ∀ {T : C} (J : T ⟶ (Ideal.obj (𝒩.prefixOrder K)).carrier) (i : T ⟶ 𝒩.N)
      (a : T ⟶ K.carrier), Ideal.Mem K a (lift i J ≫ Ideal.encode K (coordinate hb) hf) ↔
        Ideal.Mem (𝒩.prefixOrder K) (fromAt hb (J ≫ idealLen 𝒩 K) i a) J := fun J i a =>
    (Ideal.mem_encode K _ hf a (lift i J)).trans (holds_coordinate sep hb a i J)
  obtain ⟨w, hl, he⟩ := exists_prefix (idealLen 𝒩 K) (Ideal.encode K (coordinate hb) hf)
    (fun S J i j hij _ => (Ideal.relates_iff K _ _).mpr fun V d a ha => by
      rw [← Category.assoc, comp_lift, hm] at ha ⊢
      exact Ideal.lower _ (fromAt_antitone hb _ (𝒩.le_precomp hij d) a) ha)
  refine ⟨w, hl, fun T J i a => ?_⟩
  have k := entry_min (J ≫ w) i
  rw [Category.assoc, hl] at k
  rw [← k, he J _ (𝒩.min_le_right ρ _ _), hm]
  have hx : ∀ {x : T ⟶ 𝒩.Prefix K}, x ≫ 𝒩.len K = J ≫ idealLen 𝒩 K →
      entry x (lift i (J ≫ idealLen 𝒩 K) ≫ 𝒩.min ρ) = entry x i := fun {x} h => by
    have k := entry_min x i
    rwa [h] at k
  refine ⟨Ideal.lower _ ((fromAt_le_iff hb (fromAt_len hb _ _ _)).mpr ?_),
    Ideal.lower _ ((fromAt_le_iff hb (fromAt_len hb _ _ _)).mpr ?_)⟩
  · rw [← hx (fromAt_len hb _ _ _), entry_fromAt]
    exact K.refl _
  · rw [hx (fromAt_len hb _ _ _), entry_fromAt]
    exact K.refl _

/-- **`Ψ(J)`**, the increasing tuple of the ideals `Ψ(J)_i = {b | J(e_i b)}`. -/
def idealPrefix : (Ideal.obj (𝒩.prefixOrder K)).carrier ⟶ 𝒩.Prefix (Ideal.obj K) :=
  (exists_idealPrefix sep hb).choose

theorem idealPrefix_len : idealPrefix sep hb ≫ 𝒩.len _ = idealLen 𝒩 K :=
  (exists_idealPrefix sep hb).choose_spec.1

/-- **`b ∈ Ψ(J)_i` if and only if `e_i b ∈ J`.** -/
theorem mem_idealPrefix (J : T ⟶ (Ideal.obj (𝒩.prefixOrder K)).carrier) (i : T ⟶ 𝒩.N)
    (a : T ⟶ K.carrier) : Ideal.Mem K a (entry (J ≫ idealPrefix sep hb) i) ↔
      Ideal.Mem (𝒩.prefixOrder K) (fromAt hb (J ≫ idealLen 𝒩 K) i a) J :=
  (exists_idealPrefix sep hb).choose_spec.2 J i a

/-- A prefix `g` belongs to an ideal of its stage as soon as all `e_i g_i` do. A common upper bound
of the finitely many `e_i g_i` is found by finite dependent choice. -/
theorem mem_of_fromAt_entry {g : T ⟶ 𝒩.Prefix K} {J : T ⟶ (Ideal.obj (𝒩.prefixOrder K)).carrier}
    (hl : g ≫ 𝒩.len K = J ≫ idealLen 𝒩 K)
    (h : ∀ ⦃S : C⦄ (e : S ⟶ T) (i : S ⟶ 𝒩.N), Ideal.Mem (𝒩.prefixOrder K)
      (fromAt hb ((e ≫ g) ≫ 𝒩.len K) i (entry (e ≫ g) i)) (e ≫ J)) :
    Ideal.Mem (𝒩.prefixOrder K) g J := by
  let B := 𝒩.prefixOrder K
  let Q : Subobject (𝒩.N ⊗ (B.carrier ⊗ T)) :=
    pull (lift (snd _ _ ≫ fst _ _) (snd _ _ ≫ snd _ _ ≫ J)) (Ideal.family B) ⊓
      pull (lift (entry (snd _ _ ≫ snd _ _ ≫ g) (fst _ _)) (entry (snd _ _ ≫ fst _ _) (fst _ _)))
        K.matrix
  have hQ : ∀ {S : C} (i : S ⟶ 𝒩.N) (u : S ⟶ 𝒩.Prefix K) (e : S ⟶ T),
      Q.Factors (lift i (lift u e)) ↔ Ideal.Mem B u (e ≫ J) ∧
        K.relates (entry (e ≫ g) i) (entry u i) := by
    intro S i u e
    rw [holds_inf, holds_pull, holds_pull]
    simp only [comp_lift, comp_entry, lift_fst, lift_snd_assoc]
    have k : lift u e ≫ fst B.carrier T = u := lift_fst _ _
    rw [k]
  have hc := exists_choice (K := B) Q (fun S γ => ?_) (fun S i u γ h' => ?_) (g ≫ 𝒩.len K) (𝟙 T)
  · obtain ⟨S, e, he, W, hW, hq⟩ := hc
    have := he
    have key : ∀ ⦃V : C⦄ (d : V ⟶ S) (i : V ⟶ 𝒩.N), 𝒩.le.Factors (lift i (d ≫ e ≫ g ≫ 𝒩.len K)) →
        Ideal.Mem B (entry (d ≫ W) i) (d ≫ e ≫ J) ∧
          K.relates (entry (d ≫ e ≫ g) i) (entry (𝒩 := 𝒩) (D := K) (entry (d ≫ W) i) i) := by
      intro V d i hi
      have k := (hQ _ _ _).mp (hq d i hi)
      simpa only [Category.comp_id, Category.assoc] using k
    have hu : Ideal.Mem B (lastOf W) (e ≫ J) := by
      have k := (key (𝟙 S) (W ≫ 𝒩.len B) (by
        rw [hW, Category.id_comp]; exact 𝒩.le_refl _)).1
      rwa [Category.id_comp, Category.id_comp] at k
    refine Ideal.mem_reflect B e (Ideal.lower B (prefix_le_of_le ?_ fun V d i hi => ?_) hu)
    · rw [len_of_mem hu, Category.assoc, hl, Category.assoc]
    · rw [Category.assoc] at hi
      refine K.trans (key d i hi).2 ?_
      have k := ((𝒩.prefixOrder_relates K _ _).mp (entry_le_last (d ≫ W) i)).2 (𝟙 V) i
      rwa [Category.id_comp, Category.id_comp, ← comp_lastOf] at k
  · refine Locally.here ⟨fromAt hb ((γ ≫ g) ≫ 𝒩.len K) (𝒩.zeroAt S) (entry (γ ≫ g) (𝒩.zeroAt S)),
      ?_⟩
    rw [Category.id_comp, hQ, entry_fromAt]
    exact ⟨h γ _, K.refl _⟩
  · refine (Ideal.directed B ((hQ _ _ _).mp h').1 (h γ (i ≫ 𝒩.succ))).map
      fun V d ⟨z, hz, h₁, h₂⟩ => ⟨z, h₁, ?_⟩
    rw [← Category.assoc] at hz
    refine (hQ _ _ _).mpr ⟨hz, ?_⟩
    have k := ((𝒩.prefixOrder_relates K _ _).mp h₂).2 (𝟙 V) (d ≫ i ≫ 𝒩.succ)
    rw [Category.id_comp, Category.id_comp, ← comp_entry, entry_fromAt, comp_entry,
      ← Category.assoc] at k
    exact k

/-- **`Φ(Ψ(J)) = J`.** -/
theorem idealPrefix_prefixIdeal : idealPrefix sep hb ≫ prefixIdeal hb =
    𝟙 (Ideal.obj (𝒩.prefixOrder K)).carrier := by
  refine Ideal.ext _ fun T J g => ?_
  rw [Category.comp_id, ← Category.assoc, mem_prefixIdeal, Category.assoc, idealPrefix_len]
  refine ⟨fun h => mem_of_fromAt_entry hb h.1 fun S e i => ?_, fun h => ⟨len_of_mem h,
    fun S e i => ?_⟩⟩
  · have k := h.2 e i
    rw [← Category.assoc, mem_idealPrefix] at k
    rwa [Category.assoc e g, h.1, ← Category.assoc]
  · rw [← Category.assoc, mem_idealPrefix]
    have k := Ideal.mem_reindex _ h e
    have hl := len_of_mem k
    rw [← hl]
    exact Ideal.lower _ (fromAt_entry_le hb (e ≫ g) i) k

/-- **`C_n (Idl K) ≅ Idl (C_n K)`**, uniformly in `n` (Lemma 36.8). -/
def prefixIdealsIso : 𝒩.prefixOrder (Ideal.obj K) ≅ Ideal.obj (𝒩.prefixOrder K) :=
  OmegaCat.isoOfSection (OmegaFunctor.ofArrow (prefixIdeal hb) fun _ I I' h =>
      (prefixIdeal_relates hb I I').mpr h) (prefixOrder_separated (Ideal.separated K))
    (idealPrefix sep hb) (idealPrefix_prefixIdeal sep hb)
    fun _ I I' h => (prefixIdeal_relates hb I I').mp h

@[simp] theorem prefixIdealsIso_hom :
    (prefixIdealsIso (𝒩 := 𝒩) sep hb).hom.arrow = prefixIdeal hb := rfl

/-- `Φ(I)` lies in the stage of `I`. -/
theorem prefixIdeal_len (I : T ⟶ 𝒩.Prefix (Ideal.obj K)) :
    (I ≫ prefixIdeal hb) ≫ idealLen 𝒩 K = I ≫ 𝒩.len _ := by
  obtain ⟨S, e, he, g, hg⟩ := Ideal.inhabited _ (I ≫ prefixIdeal hb)
  have := he
  have k := len_of_mem hg
  rw [← Category.assoc, mem_prefixIdeal] at hg
  refine (cancel_epi e).mp ?_
  rw [← Category.assoc, ← k, hg.1, Category.assoc]

/-- **`Ψ(Φ(I)) = I`.** -/
theorem prefixIdeal_idealPrefix : prefixIdeal hb ≫ idealPrefix sep hb =
    𝟙 (𝒩.Prefix (Ideal.obj K)) :=
  congrArg OmegaFunctor.arrow (prefixIdealsIso (𝒩 := 𝒩) sep hb).hom_inv_id

end Psi

/-! ## Truncation -/

/-- A prefix extends to any greater length by repeating its last entry. -/
theorem exists_extend (g : T ⟶ 𝒩.Prefix K) (n : T ⟶ 𝒩.N) (h : 𝒩.le.Factors (lift (g ≫ 𝒩.len K) n)) :
    ∃ g' : T ⟶ 𝒩.Prefix K, g' ≫ 𝒩.len K = n ∧ Takes g' (g ≫ 𝒩.len K) g ∧
      ∀ ⦃S : C⦄ (e : S ⟶ T) (i : S ⟶ 𝒩.N), entry (e ≫ g') i = entry (e ≫ g) i := by
  have ha : ∀ {S : C} (e : S ⟶ T) (i : S ⟶ 𝒩.N),
      lift i e ≫ entry (snd 𝒩.N T ≫ g) (fst _ _) = entry (e ≫ g) i := by
    intro S e i
    rw [comp_entry, lift_snd_assoc, lift_fst]
  obtain ⟨g', hl, he⟩ := exists_prefix n (entry (snd 𝒩.N T ≫ g) (fst _ _)) (fun S e i j hij _ => by
    rw [ha, ha]
    exact entry_mono _ hij)
  have hg : ∀ ⦃S : C⦄ (e : S ⟶ T) (i : S ⟶ 𝒩.N), entry (e ≫ g') i = entry (e ≫ g) i := by
    intro S e i
    refine 𝒩.hom_ext_le ρ i (e ≫ n) (fun V d hd => ?_) (fun V d hd => ?_)
    · rw [comp_entry, comp_entry, ← Category.assoc, he _ _ (by rwa [Category.assoc]), ha,
        Category.assoc]
    · have h₁ : 𝒩.le.Factors (lift ((d ≫ e ≫ g') ≫ 𝒩.len K) (d ≫ i)) := by
        simpa only [Category.assoc, hl] using hd
      have h₂ : 𝒩.le.Factors (lift ((d ≫ e ≫ g) ≫ 𝒩.len K) (d ≫ i)) := by
        have k := 𝒩.le_trans (𝒩.le_precomp (𝒩.le_precomp h e) d) hd
        simpa only [Category.assoc] using k
      have h₃ : 𝒩.le.Factors (lift ((d ≫ e ≫ g) ≫ 𝒩.len K) ((d ≫ e) ≫ n)) := by
        have k := 𝒩.le_precomp (𝒩.le_precomp h e) d
        simpa only [Category.assoc] using k
      have hl' : (d ≫ e ≫ g') ≫ 𝒩.len K = (d ≫ e) ≫ n := by simp only [Category.assoc, hl]
      rw [comp_entry, comp_entry, entry_of_ge _ h₁, entry_of_ge _ h₂, lastOf, hl',
        ← Category.assoc d e g', he _ _ (𝒩.le_refl _), ha, Category.assoc, entry_of_ge _ h₃]
  exact ⟨g', hl, ⟨by rwa [hl], rfl, fun S e i _ => (hg e i).symm⟩, hg⟩

/-- **The comparison respects truncation**: `Φ` of the truncation of `I` to length `m` is the lower
image of `Φ(I)` along truncation of prefixes. A shorter prefix extends by repeating its last
entry. -/
theorem mem_prefixIdeal_takes (hb : ∀ ⦃T : C⦄ (a : T ⟶ K.carrier), K.relates (toUnit T ≫ b) a)
    {I I' : T ⟶ 𝒩.Prefix (Ideal.obj K)} {m : T ⟶ 𝒩.N} (h : Takes I m I') (g : T ⟶ 𝒩.Prefix K) :
    Ideal.Mem (𝒩.prefixOrder K) g (I' ≫ prefixIdeal hb) ↔
      Locally T fun S e => ∃ w w' : S ⟶ 𝒩.Prefix K,
        Ideal.Mem (𝒩.prefixOrder K) w (e ≫ I ≫ prefixIdeal hb) ∧ Takes w (e ≫ m) w' ∧
          (𝒩.prefixOrder K).relates (e ≫ g) w' := by
  constructor
  · intro hg
    rw [mem_prefixIdeal, h.len] at hg
    obtain ⟨g', hl, ht, he⟩ := exists_extend g (I ≫ 𝒩.len _) (by rw [hg.1]; exact h.le)
    rw [hg.1] at ht
    refine Locally.here ⟨g', g, ?_, by rwa [Category.id_comp], by
      rw [Category.id_comp]; exact (𝒩.prefixOrder K).refl _⟩
    rw [Category.id_comp, mem_prefixIdeal]
    refine ⟨hl, fun S e i => ?_⟩
    rw [he e i]
    refine mem_of_relates ?_ (hg.2 e i)
    refine 𝒩.relates_of_le_cases _ i (e ≫ m) (fun V d hd => ?_) (fun V d hd => ?_)
    · rw [comp_entry, comp_entry, ← Category.assoc d e I', ← Category.assoc d e I,
        h.entry (d ≫ e) (d ≫ i) (by rwa [Category.assoc])]
      exact (Ideal.obj K).refl _
    · have hd := 𝒩.le_of_lt hd
      rw [← Category.assoc] at hd
      have hc := h.comp (d ≫ e)
      rw [comp_entry, comp_entry, ← Category.assoc d e I', ← Category.assoc d e I,
        entry_of_ge ((d ≫ e) ≫ I') (i := d ≫ i) (by rwa [hc.len]), hc.last]
      exact entry_mono _ hd
  · rintro ⟨S, e, he, w, w', hw, ht, hg⟩
    have := he
    refine Ideal.mem_reflect _ e (Ideal.lower _ hg ?_)
    rw [← Category.assoc, mem_prefixIdeal] at hw ⊢
    have hc := h.comp e
    refine (holds_coordinatewise _ _).mp (holds_coordinatewise_of_le (by rw [ht.len, hc.len])
      fun V d i hi => ?_)
    rw [ht.len] at hi
    rw [ht.entry d i hi, hc.entry d i hi]
    exact hw.2 d i

end NumeralObject

end EffectiveDomainTheory
