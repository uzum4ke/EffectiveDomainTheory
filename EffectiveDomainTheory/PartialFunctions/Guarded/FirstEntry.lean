import EffectiveDomainTheory.PartialFunctions.Guarded.Histories
import EffectiveDomainTheory.PartialFunctions.Guarded.InverseSums

/-!
# The guard read from the first entry (§36, after Definition 36.7)

Let `B(a)` consist of the prefixes which start above `a`, a diagram over the constant diagram of `D`
(`InverseDiagram.startAbove`). For the two projections `p, q : R → D` of `R = {(a, x) | a ≤ x}`
there is an isomorphism over `ΔD`

  `B ≅ Σ_{Δp} (Δq)* ▷ B`   (`InverseDiagram.firstEntryIso`),

that is `B(a) ≅ Σ_{x ≥ a} ▷B(x)`. At stage zero the head remains. At stage `n + 1` the remaining
`n + 1` entries form a stage `n` prefix above the head. The two halves are

* `▷B(x)` is the diagram of the prefixes with first entry `x` (`InverseDiagram.laterStartAbove`);
* a prefix which starts above `a` is a prefix together with `a ≤ x₀`
  (`InverseDiagram.startAboveIso`).

As isomorphisms of inverse diagrams they commute with truncation. For a least element `⊥` one
recovers `Hist D = B(⊥)` (`InverseDiagram.historiesIso`).
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open IndexedLogic InternalLogic NumeralObject

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω : C} {ρ : SubobjectRepresentableBy Ω}
variable {S T X : C} {𝒩 : NumeralObject C} {D : OmegaCat ρ}

namespace NumeralObject

/-! ## The first entry, and the remaining entries -/

/-- The first entry `x₀`. -/
abbrev headOf (w : T ⟶ 𝒩.Prefix D) : T ⟶ D.carrier := entry w (𝒩.zeroAt T)

theorem comp_headOf (e : S ⟶ T) (w : T ⟶ 𝒩.Prefix D) : e ≫ headOf w = headOf (e ≫ w) := by
  rw [headOf, comp_entry, comp_zeroAt]

theorem headOf_le (w : T ⟶ 𝒩.Prefix D) (i : T ⟶ 𝒩.N) : D.relates (headOf w) (entry w i) :=
  entry_mono w (𝒩.zero_le i)

theorem Takes.head {w w' : T ⟶ 𝒩.Prefix D} {m : T ⟶ 𝒩.N} (h : Takes w m w') :
    headOf w' = headOf w := by
  have k := h.entry (𝟙 T) (𝒩.zeroAt T) (𝒩.zero_le _)
  rwa [Category.id_comp, Category.id_comp] at k

/-- A prefix is determined by its length, its first entry and the remaining entries. -/
theorem prefix_ext_cons {w w' : T ⟶ 𝒩.Prefix D} (hl : w ≫ 𝒩.len D = w' ≫ 𝒩.len D)
    (h0 : headOf w = headOf w')
    (hs : ∀ ⦃S : C⦄ (e : S ⟶ T) (i : S ⟶ 𝒩.N), 𝒩.le.Factors (lift (i ≫ 𝒩.succ) (e ≫ w ≫ 𝒩.len D)) →
      entry (e ≫ w) (i ≫ 𝒩.succ) = entry (e ≫ w') (i ≫ 𝒩.succ)) : w = w' :=
  prefix_ext hl fun S e i hi => 𝒩.hom_ext_on ρ i
    (fun V d hd => by
      rw [comp_entry, comp_entry, hd, ← Category.assoc, ← Category.assoc]
      exact (comp_headOf (d ≫ e) w).symm.trans
        ((congrArg ((d ≫ e) ≫ ·) h0).trans (comp_headOf (d ≫ e) w')))
    (fun V d k hk => by
      have hi' := 𝒩.le_precomp hi d
      rw [hk, ← Category.assoc] at hi'
      rw [comp_entry, comp_entry, hk, ← Category.assoc, ← Category.assoc]
      exact hs _ k hi')

/-- **Prepending an entry** `x ≤ x₀`. -/
theorem exists_cons (x : T ⟶ D.carrier) (w : T ⟶ 𝒩.Prefix D) (h : D.relates x (headOf w)) :
    ∃ w' : T ⟶ 𝒩.Prefix D, w' ≫ 𝒩.len D = (w ≫ 𝒩.len D) ≫ 𝒩.succ ∧ headOf w' = x ∧
      ∀ ⦃S : C⦄ (e : S ⟶ T) (i : S ⟶ 𝒩.N), entry (e ≫ w') (i ≫ 𝒩.succ) = entry (e ≫ w) i := by
  let a : 𝒩.N ⊗ T ⟶ D.carrier := 𝒩.recP x (fst _ _ ≫ entry (snd 𝒩.N T ≫ w) (fst _ _))
  have a0 : ∀ {S : C} (e : S ⟶ T), lift (𝒩.zeroAt S) e ≫ a = e ≫ x := fun e => 𝒩.recP_zero _ _ e
  have as : ∀ {S : C} (e : S ⟶ T) (i : S ⟶ 𝒩.N), lift (i ≫ 𝒩.succ) e ≫ a = entry (e ≫ w) i := by
    intro S e i
    rw [𝒩.recP_succ, lift_fst_assoc, comp_entry, lift_snd_assoc, lift_fst]
  have ha : ∀ {S : C} (e : S ⟶ T) (i j : S ⟶ 𝒩.N), 𝒩.le.Factors (lift i j) →
      D.relates (lift i e ≫ a) (lift j e ≫ a) := by
    intro S e i j hij
    refine 𝒩.cases_on ρ i (R := D.matrix) (fun V d hd => ?_) fun V d k hk => ?_
    · rw [comp_lift, ← Category.assoc, ← Category.assoc, comp_lift, comp_lift, hd, a0]
      refine 𝒩.cases_on ρ (d ≫ j) (R := D.matrix) (fun W c hc => ?_) fun W c k hk => ?_
      · rw [comp_lift, ← Category.assoc c (lift _ _), comp_lift, hc, a0]
        simp only [Category.assoc]
        exact D.refl _
      · rw [comp_lift, ← Category.assoc c (lift _ _), comp_lift, hk, as]
        refine D.trans (D.reindex (c ≫ d ≫ e) h |> fun k' => ?_) (headOf_le _ k)
        rw [comp_headOf] at k'
        simpa only [Category.assoc] using k'
    · have hij' := 𝒩.le_precomp hij d
      rw [hk] at hij'
      obtain ⟨k', hk', hle⟩ := 𝒩.exists_pred_of_succ_le hij'
      rw [comp_lift, ← Category.assoc, ← Category.assoc, comp_lift, comp_lift, hk, hk', as, as]
      exact entry_mono _ hle
  obtain ⟨w', hl, he⟩ := exists_prefix ((w ≫ 𝒩.len D) ≫ 𝒩.succ) a fun S e i j hij _ => ha e i j hij
  refine ⟨w', hl, ?_, fun S e i => ?_⟩
  · have k := he (𝟙 T) (𝒩.zeroAt T) (𝒩.zero_le _)
    rwa [Category.id_comp, a0, Category.id_comp] at k
  · have hs : ∀ {V : C} (d : V ⟶ T) (i : V ⟶ 𝒩.N), 𝒩.le.Factors (lift i (d ≫ w ≫ 𝒩.len D)) →
        entry (d ≫ w') (i ≫ 𝒩.succ) = entry (d ≫ w) i := fun d i hi => by
      rw [he d (i ≫ 𝒩.succ) (by
        rw [← Category.assoc, 𝒩.succ_le_succ_iff]
        exact hi), as]
    refine 𝒩.hom_ext_le ρ i (e ≫ w ≫ 𝒩.len D) (fun V d hd => ?_) fun V d hd => ?_
    · rw [comp_entry, comp_entry, ← Category.assoc, ← Category.assoc, ← Category.assoc]
      exact hs _ _ (by rwa [Category.assoc])
    · have hd' : 𝒩.le.Factors (lift (((d ≫ e) ≫ w) ≫ 𝒩.len D) (d ≫ i)) := by
        simpa only [Category.assoc] using hd
      rw [comp_entry, comp_entry, ← Category.assoc, ← Category.assoc, ← Category.assoc,
        entry_of_ge ((d ≫ e) ≫ w) hd', entry_of_ge ((d ≫ e) ≫ w') (by
          rw [Category.assoc, hl, ← Category.assoc, 𝒩.succ_le_succ_iff, ← Category.assoc]
          exact hd')]
      rw [lastOf, lastOf, Category.assoc _ w', hl, ← Category.assoc]
      have k := hs (d ≫ e) ((d ≫ e) ≫ w ≫ 𝒩.len D) (𝒩.le_refl _)
      simpa only [Category.assoc] using k

/-- **Dropping the first entry** of a prefix of length `n + 1`. -/
theorem exists_tail (w : T ⟶ 𝒩.Prefix D) {n : T ⟶ 𝒩.N} (h : w ≫ 𝒩.len D = n ≫ 𝒩.succ) :
    ∃ w' : T ⟶ 𝒩.Prefix D, w' ≫ 𝒩.len D = n ∧ ∀ ⦃S : C⦄ (e : S ⟶ T) (i : S ⟶ 𝒩.N),
      𝒩.le.Factors (lift i (e ≫ n)) → entry (e ≫ w') i = entry (e ≫ w) (i ≫ 𝒩.succ) := by
  have ha : ∀ {S : C} (e : S ⟶ T) (i : S ⟶ 𝒩.N),
      lift i e ≫ entry (snd 𝒩.N T ≫ w) (fst _ _ ≫ 𝒩.succ) = entry (e ≫ w) (i ≫ 𝒩.succ) := by
    intro S e i
    rw [comp_entry, lift_snd_assoc, lift_fst_assoc]
  obtain ⟨w', hl, he⟩ := exists_prefix n (entry (snd 𝒩.N T ≫ w) (fst _ _ ≫ 𝒩.succ))
    (fun S e i j hij _ => by
      rw [ha, ha]
      exact entry_mono _ ((𝒩.succ_le_succ_iff _ _).mpr hij))
  exact ⟨w', hl, fun S e i hi => (he e i hi).trans (ha e i)⟩

end NumeralObject

namespace InverseDiagram

/-- A subobject of the total object which is closed under restriction is a diagram. -/
theorem IsRestriction.sub {A : C} {s : A ⟶ 𝒩.N} {p : A ⟶ X}
    {R : ∀ ⦃T : C⦄, (T ⟶ A) → (T ⟶ 𝒩.N) → (T ⟶ A) → Prop} (h : IsRestriction A s p R)
    (U : Subobject A) (hU : ∀ ⦃T : C⦄ {a b : T ⟶ A} {m : T ⟶ 𝒩.N}, R a m b → U.Factors a →
      U.Factors b) : IsRestriction (U : C) (U.arrow ≫ s) (U.arrow ≫ p)
        (fun _ a m b => R (a ≫ U.arrow) m (b ≫ U.arrow)) where
  comp S T e a b m k := by
    rw [Category.assoc, Category.assoc]
    exact h.comp e k
  ex T a m hm := by
    obtain ⟨b, hb⟩ := h.ex (a ≫ U.arrow) m (by rwa [Category.assoc])
    have hf := hU hb (Subobject.factors_comp_arrow a)
    exact ⟨U.factorThru b hf, by rwa [Subobject.factorThru_arrow _ _ hf]⟩
  unique T a b c m k k' := (cancel_mono U.arrow).mp (h.unique k k')
  le T a b m k := by
    rw [← Category.assoc]
    exact h.le k
  stage T a b m k := by
    rw [← Category.assoc]
    exact h.stage k
  base T a b m k := by
    rw [← Category.assoc, ← Category.assoc]
    exact h.base k
  refl T a := by
    rw [← Category.assoc]
    exact h.refl _
  trans T a b c m k h₁ h₂ := h.trans h₁ h₂

/-! ## The prefixes which start above a given element -/

variable (𝒩 D) in
/-- The pairs `(x₀ ≤ ⋯ ≤ x_n, a)` with `a ≤ x₀`. -/
def above : Subobject (𝒩.Prefix D ⊗ D.carrier) :=
  pull (lift (snd _ _) (headOf (fst (𝒩.Prefix D) D.carrier))) D.matrix

theorem factors_above (w : T ⟶ 𝒩.Prefix D) (a : T ⟶ D.carrier) :
    (above 𝒩 D).Factors (lift w a) ↔ D.relates a (headOf w) := by
  rw [above, holds_pull, comp_lift, lift_snd, comp_headOf, lift_fst]

variable (𝒩 D) in
/-- **`B(a)`**: the prefixes which start above `a`, over the constant diagram of `D`. -/
def startAbove : InverseDiagram 𝒩 D.carrier :=
  ofRelation ((isRestriction_history D.carrier 𝒩 D).sub (above 𝒩 D) fun T a b m h ha => by
    have ea : a = lift (a ≫ fst _ _) (a ≫ snd _ _) := by
      rw [← comp_lift, lift_fst_snd, Category.comp_id]
    have eb : b = lift (b ≫ fst _ _) (b ≫ snd _ _) := by
      rw [← comp_lift, lift_fst_snd, Category.comp_id]
    rw [ea, factors_above] at ha
    rw [eb, factors_above, h.1.head, h.2]
    exact ha)

/-- The element of `B(a)` given by a prefix. -/
def aboveAt (w : T ⟶ 𝒩.Prefix D) (a : T ⟶ D.carrier) (h : D.relates a (headOf w)) :
    T ⟶ (startAbove 𝒩 D).total :=
  ((above 𝒩 D).factorThru (lift w a) ((factors_above w a).mpr h) : T ⟶ (above 𝒩 D : C))

variable (𝒩 D) in
/-- The underlying prefix. -/
def abovePrefix : (startAbove 𝒩 D).total ⟶ 𝒩.Prefix D :=
  ((above 𝒩 D).arrow ≫ fst _ _ : (above 𝒩 D : C) ⟶ 𝒩.Prefix D)

theorem aboveAt_arrow (w : T ⟶ 𝒩.Prefix D) (a : T ⟶ D.carrier) (h : D.relates a (headOf w)) :
    (aboveAt w a h : T ⟶ (above 𝒩 D : C)) ≫ (above 𝒩 D).arrow = lift w a :=
  Subobject.factorThru_arrow _ _ _

@[reassoc (attr := simp)] theorem aboveAt_prefix (w : T ⟶ 𝒩.Prefix D) (a : T ⟶ D.carrier)
    (h : D.relates a (headOf w)) : aboveAt w a h ≫ abovePrefix 𝒩 D = w :=
  (Category.assoc _ _ _).symm.trans (by rw [aboveAt_arrow, lift_fst])

@[simp] theorem aboveAt_base (w : T ⟶ 𝒩.Prefix D) (a : T ⟶ D.carrier)
    (h : D.relates a (headOf w)) : aboveAt w a h ≫ (startAbove 𝒩 D).base = a :=
  (Category.assoc _ _ _).symm.trans (by rw [aboveAt_arrow, lift_snd])

theorem abovePrefix_len : abovePrefix 𝒩 D ≫ 𝒩.len D = (startAbove 𝒩 D).stage :=
  Category.assoc _ _ _

theorem above_ext {b b' : T ⟶ (startAbove 𝒩 D).total}
    (h₁ : b ≫ abovePrefix 𝒩 D = b' ≫ abovePrefix 𝒩 D)
    (h₂ : b ≫ (startAbove 𝒩 D).base = b' ≫ (startAbove 𝒩 D).base) : b = b' := by
  apply (cancel_mono (above 𝒩 D).arrow).mp
  exact CartesianMonoidalCategory.hom_ext _ _
    ((Category.assoc _ _ _).trans (h₁.trans (Category.assoc _ _ _).symm))
    ((Category.assoc _ _ _).trans (h₂.trans (Category.assoc _ _ _).symm))

theorem above_le (b : T ⟶ (startAbove 𝒩 D).total) :
    D.relates (b ≫ (startAbove 𝒩 D).base) (headOf (b ≫ abovePrefix 𝒩 D)) := by
  rw [← factors_above]
  have e : lift (b ≫ abovePrefix 𝒩 D) (b ≫ (startAbove 𝒩 D).base) =
      (b : T ⟶ (above 𝒩 D : C)) ≫ (above 𝒩 D).arrow :=
    CartesianMonoidalCategory.hom_ext _ _
      ((lift_fst _ _).trans (Category.assoc _ _ _).symm)
      ((lift_snd _ _).trans (Category.assoc _ _ _).symm)
  rw [e]
  exact Subobject.factors_comp_arrow _

theorem above_res (b : T ⟶ (startAbove 𝒩 D).total) (m : T ⟶ 𝒩.N)
    (b' : T ⟶ (startAbove 𝒩 D).total) : (startAbove 𝒩 D).Res b m b' ↔
      Takes (b ≫ abovePrefix 𝒩 D) m (b' ≫ abovePrefix 𝒩 D) ∧
        b' ≫ (startAbove 𝒩 D).base = b ≫ (startAbove 𝒩 D).base := by
  refine (ofRelation_res _ b m b').trans ?_
  have e₁ : ∀ c : T ⟶ (startAbove 𝒩 D).total,
      ((c : T ⟶ (above 𝒩 D : C)) ≫ (above 𝒩 D).arrow) ≫ fst _ _ = c ≫ abovePrefix 𝒩 D :=
    fun c => Category.assoc _ _ _
  have e₂ : ∀ c : T ⟶ (startAbove 𝒩 D).total,
      ((c : T ⟶ (above 𝒩 D : C)) ≫ (above 𝒩 D).arrow) ≫ snd _ _ = c ≫ (startAbove 𝒩 D).base :=
    fun c => Category.assoc _ _ _
  rw [HistRes, e₁, e₁, e₂, e₂]

/-! ## The prefixes with a given first entry -/

variable (𝒩 D) in
theorem isRestriction_headed : IsRestriction (𝒩.Prefix D) (𝒩.len D) (headOf (𝟙 (𝒩.Prefix D)))
    (fun _ w m w' => Takes w m w') where
  comp S T e a b m h := h.comp e
  ex T a m h := exists_takes a m h
  unique T a b c m h h' := h.unique h'
  le T a b m h := h.le
  stage T a b m h := h.len
  base T a b m h := by
    rw [comp_headOf, comp_headOf, Category.comp_id, Category.comp_id, h.head]
  refl T a := takes_self a
  trans T a b c m k h h' := h.trans h'

variable (𝒩 D) in
/-- The diagram of all prefixes, over their first entry. -/
def headed : InverseDiagram 𝒩 D.carrier := ofRelation (isRestriction_headed 𝒩 D)

theorem headed_res (w : T ⟶ (headed 𝒩 D).total) (m : T ⟶ 𝒩.N) (w' : T ⟶ (headed 𝒩 D).total) :
    (headed 𝒩 D).Res w m w' ↔
      Takes (w : T ⟶ 𝒩.Prefix D) m (w' : T ⟶ 𝒩.Prefix D) :=
  ofRelation_res (isRestriction_headed 𝒩 D) w m w'

theorem headed_base (w : T ⟶ 𝒩.Prefix D) :
    (w : T ⟶ (headed 𝒩 D).total) ≫ (headed 𝒩 D).base = headOf w := by
  change w ≫ headOf (𝟙 _) = _
  rw [comp_headOf, Category.comp_id]

/-! ### `▷B(x)` is the diagram of prefixes with first entry `x` -/

section Later

variable (𝒩 D) in
/-- The one-element prefix. -/
def single : D.carrier ⟶ 𝒩.Prefix D :=
  (exists_constPrefix 𝒩 (𝒩.zeroAt D.carrier) (𝟙 D.carrier)).choose

theorem single_len (x : T ⟶ D.carrier) : (x ≫ single 𝒩 D) ≫ 𝒩.len D = 𝒩.zeroAt T := by
  rw [Category.assoc, single,
    (exists_constPrefix 𝒩 (𝒩.zeroAt D.carrier) (𝟙 D.carrier)).choose_spec.1, comp_zeroAt]

theorem single_head (x : T ⟶ D.carrier) : headOf (x ≫ single 𝒩 D) = x := by
  rw [headOf, single, (exists_constPrefix 𝒩 (𝒩.zeroAt D.carrier) (𝟙 D.carrier)).choose_spec.2,
    Category.comp_id]

/-- A prefix of length zero is its head. -/
theorem eq_single {w : T ⟶ 𝒩.Prefix D} (h : w ≫ 𝒩.len D = 𝒩.zeroAt T) :
    w = headOf w ≫ single 𝒩 D :=
  prefix_ext_cons (by rw [h, single_len]) (by rw [single_head]) fun S e i hi => by
    rw [h, comp_zeroAt] at hi
    exact FiniteSums.eq_of_degenerate (𝒩.degenerate_of_succ_le_zero ρ hi) _ _

variable (𝒩 D) in
/-- The prefix `(a, x₀, …, x_n)` for a prefix `x₀ ≤ ⋯ ≤ x_n` above `a`. -/
def cons : (startAbove 𝒩 D).total ⟶ 𝒩.Prefix D :=
  (exists_cons ((𝟙 _) ≫ (startAbove 𝒩 D).base) ((𝟙 _) ≫ abovePrefix 𝒩 D) (above_le (𝟙 _))).choose

theorem cons_len (b : T ⟶ (startAbove 𝒩 D).total) :
    (b ≫ cons 𝒩 D) ≫ 𝒩.len D = (b ≫ (startAbove 𝒩 D).stage) ≫ 𝒩.succ := by
  rw [Category.assoc, cons, (exists_cons _ _ (above_le (𝟙 _))).choose_spec.1, Category.id_comp,
    abovePrefix_len, Category.assoc]

theorem cons_head (b : T ⟶ (startAbove 𝒩 D).total) :
    headOf (b ≫ cons 𝒩 D) = b ≫ (startAbove 𝒩 D).base := by
  rw [← comp_headOf, cons, (exists_cons _ _ (above_le (𝟙 _))).choose_spec.2.1, Category.id_comp]

theorem cons_succ (b : T ⟶ (startAbove 𝒩 D).total) (i : T ⟶ 𝒩.N) :
    entry (b ≫ cons 𝒩 D) (i ≫ 𝒩.succ) = entry (b ≫ abovePrefix 𝒩 D) i := by
  rw [cons, (exists_cons _ _ (above_le (𝟙 _))).choose_spec.2.2, Category.id_comp]

theorem cons_injective {b b' : T ⟶ (startAbove 𝒩 D).total} (h : b ≫ cons 𝒩 D = b' ≫ cons 𝒩 D) :
    b = b' := by
  refine above_ext (prefix_ext ?_ fun S e i _ => ?_) ?_
  · rw [Category.assoc, Category.assoc, abovePrefix_len]
    refine (cancel_mono 𝒩.succ).mp ?_
    rw [← cons_len, ← cons_len, h]
  · rw [← Category.assoc, ← Category.assoc, ← cons_succ, ← cons_succ, Category.assoc,
      Category.assoc, h]
  · rw [← cons_head, ← cons_head, h]

/-- Every prefix of length `n + 1` consists of its head and a prefix above it. -/
theorem exists_eq_cons {w : T ⟶ 𝒩.Prefix D} {n : T ⟶ 𝒩.N} (h : w ≫ 𝒩.len D = n ≫ 𝒩.succ) :
    ∃ b : T ⟶ (startAbove 𝒩 D).total, b ≫ cons 𝒩 D = w ∧ b ≫ (startAbove 𝒩 D).stage = n := by
  obtain ⟨w', hl, he⟩ := exists_tail w h
  have hh : headOf w' = entry w (𝒩.zeroAt T ≫ 𝒩.succ) := by
    have k := he (𝟙 T) (𝒩.zeroAt T) (𝒩.zero_le _)
    rwa [Category.id_comp, Category.id_comp] at k
  let b := aboveAt w' (headOf w) (by rw [hh]; exact headOf_le w _)
  have hs : b ≫ (startAbove 𝒩 D).stage = n := by
    rw [← abovePrefix_len, aboveAt_prefix_assoc, hl]
  refine ⟨b, prefix_ext_cons ?_ ?_ fun S e i hi => ?_, hs⟩
  · rw [cons_len, hs, h]
  · rw [cons_head, aboveAt_base]
  · rw [cons_len, hs, ← Category.assoc, 𝒩.succ_le_succ_iff] at hi
    rw [← Category.assoc, cons_succ, Category.assoc, aboveAt_prefix, he e i hi]

variable (𝒩 D) in
theorem single_isPullback : IsPullback (single 𝒩 D) (toUnit _) (𝒩.len D) 𝒩.zero :=
  isPullback_of_elements
    (by have k := single_len (𝒩 := 𝒩) (𝟙 D.carrier); rwa [Category.id_comp] at k)
    fun T w y h => ⟨headOf w, (eq_single (by rw [h, toUnit_unique y (toUnit T)])).symm,
      toUnit_unique _ _, fun t ht _ => by rw [← ht, single_head]⟩

variable (𝒩 D) in
theorem cons_isPullback :
    IsPullback (cons 𝒩 D) (startAbove 𝒩 D).stage (𝒩.len D) 𝒩.succ :=
  isPullback_of_elements
    (by have k := cons_len (𝟙 (startAbove 𝒩 D).total)
        rwa [Category.id_comp, Category.id_comp] at k)
    fun T w n h => by
      obtain ⟨b, h₁, h₂⟩ := exists_eq_cons h
      exact ⟨b, h₁, h₂, fun t ht _ => cons_injective (ht.trans h₁.symm)⟩

variable (𝒩 D) in
/-- **Every prefix is a single entry or a head with a prefix above it.** -/
theorem prefix_isDisjointUnion : FiniteSums.IsDisjointUnion ρ (single 𝒩 D) (cons 𝒩 D) :=
  (𝒩.isDisjointUnion ρ).of_isPullback (single_isPullback 𝒩 D) (cons_isPullback 𝒩 D)

/-- Prepending commutes with truncation. -/
theorem takes_cons {b b' : T ⟶ (startAbove 𝒩 D).total} {k : T ⟶ 𝒩.N}
    (h : (startAbove 𝒩 D).Res b k b') :
    Takes (b ≫ cons 𝒩 D) (k ≫ 𝒩.succ) (b' ≫ cons 𝒩 D) where
  le := by
    rw [cons_len, 𝒩.succ_le_succ_iff]
    exact h.le
  len := by rw [cons_len, h.stage]
  entry S e i hi := 𝒩.hom_ext_on ρ i
    (fun V d hd => by
      rw [comp_entry, comp_entry, hd]
      change headOf _ = headOf _
      rw [← Category.assoc, ← Category.assoc, ← Category.assoc, ← Category.assoc, cons_head,
        cons_head]
      simp only [Category.assoc]
      rw [h.base])
    (fun V d j hj => by
      have hi' := 𝒩.le_precomp hi d
      rw [hj, ← Category.assoc, ← Category.assoc, 𝒩.succ_le_succ_iff] at hi'
      rw [comp_entry, comp_entry, hj, ← Category.assoc, ← Category.assoc, ← Category.assoc,
        ← Category.assoc, cons_succ, cons_succ, Category.assoc (d ≫ e), Category.assoc (d ≫ e)]
      exact ((above_res _ _ _).mp h).1.entry _ j hi')

variable [HasFiniteCoproducts C]

variable (𝒩 D) in
private theorem exists_laterArrow : ∃ f : (later ρ (startAbove 𝒩 D)).total ⟶ 𝒩.Prefix D,
    laterZero ρ _ ≫ f = single 𝒩 D ∧ laterSucc ρ _ ≫ f = cons 𝒩 D :=
  (later_isDisjointUnion ρ (startAbove 𝒩 D)).exists_desc _ _

variable (𝒩 D) in
/-- `▷B(x)` at stage zero is the prefix `(x)`, and at stage `n + 1` it is `(x, x₀, …, x_n)`. -/
def laterStartAboveHom : later ρ (startAbove 𝒩 D) ⟶ headed 𝒩 D where
  arrow := (exists_laterArrow 𝒩 D).choose
  stage := by
    obtain ⟨h₁, h₂⟩ := (exists_laterArrow 𝒩 D).choose_spec
    refine (later_isDisjointUnion ρ (startAbove 𝒩 D)).hom_ext ?_ ?_
    · rw [← Category.assoc, h₁]
      have k₁ := single_len (𝒩 := 𝒩) (𝟙 D.carrier)
      have k₂ := laterZero_stage (A := startAbove 𝒩 D) ρ (𝟙 D.carrier)
      rw [Category.id_comp] at k₁ k₂
      exact k₁.trans k₂.symm
    · rw [← Category.assoc, h₂]
      have k₁ := cons_len (𝟙 (startAbove 𝒩 D).total)
      have k₂ := laterSucc_stage ρ (𝟙 (startAbove 𝒩 D).total)
      rw [Category.id_comp] at k₁ k₂
      exact k₁.trans k₂.symm
  base := by
    obtain ⟨h₁, h₂⟩ := (exists_laterArrow 𝒩 D).choose_spec
    refine (later_isDisjointUnion ρ (startAbove 𝒩 D)).hom_ext ?_ ?_
    · rw [← Category.assoc, h₁]
      have k₁ := single_head (𝒩 := 𝒩) (𝟙 D.carrier)
      have k₂ := laterZero_base (A := startAbove 𝒩 D) ρ (𝟙 D.carrier)
      rw [Category.id_comp] at k₁ k₂
      exact (headed_base _).trans (k₁.trans k₂.symm)
    · rw [← Category.assoc, h₂]
      have k₁ := cons_head (𝟙 (startAbove 𝒩 D).total)
      have k₂ := laterSucc_base ρ (𝟙 (startAbove 𝒩 D).total)
      rw [Category.id_comp] at k₁ k₂
      exact (headed_base _).trans (k₁.trans k₂.symm)
  natural T a b m h := by
    obtain ⟨h₁, h₂⟩ := (exists_laterArrow 𝒩 D).choose_spec
    set f := (exists_laterArrow 𝒩 D).choose with hf
    have fz : ∀ {S : C} (x : S ⟶ D.carrier), (x ≫ laterZero ρ _) ≫ f = x ≫ single 𝒩 D :=
      fun x => by rw [Category.assoc, h₁]
    have fs : ∀ {S : C} (x : S ⟶ (startAbove 𝒩 D).total), (x ≫ laterSucc ρ _) ≫ f = x ≫ cons 𝒩 D :=
      fun x => by rw [Category.assoc, h₂]
    -- the length and the head of the image
    have hl : ∀ {S : C} (a : S ⟶ (later ρ (startAbove 𝒩 D)).total),
        (a ≫ f) ≫ 𝒩.len D = a ≫ (later ρ (startAbove 𝒩 D)).stage := by
      intro S a
      refine (later_isDisjointUnion ρ (startAbove 𝒩 D)).hom_ext_cases a (fun V e x hx => ?_)
        fun V e x hx => ?_
      · rw [← Category.assoc, ← Category.assoc, ← Category.assoc, hx, fz, single_len,
          laterZero_stage]
      · rw [← Category.assoc, ← Category.assoc, ← Category.assoc, hx, fs, cons_len,
          laterSucc_stage]
    have hh : ∀ {S : C} (a : S ⟶ (later ρ (startAbove 𝒩 D)).total),
        headOf (a ≫ f) = a ≫ (later ρ (startAbove 𝒩 D)).base := by
      intro S a
      refine (later_isDisjointUnion ρ (startAbove 𝒩 D)).hom_ext_cases a (fun V e x hx => ?_)
        fun V e x hx => ?_
      · rw [comp_headOf, ← Category.assoc, ← Category.assoc, hx, fz, single_head, laterZero_base]
      · rw [comp_headOf, ← Category.assoc, ← Category.assoc, hx, fs, cons_head, laterSucc_base]
    refine (headed_res _ _ _).mpr ?_
    obtain ⟨w, hw⟩ := exists_takes (a ≫ f) m (by rw [hl]; exact h.le)
    suffices e : b ≫ f = w by rw [e]; exact hw
    refine 𝒩.hom_ext_on ρ m (fun S e he => ?_) fun S e k hk => ?_
    · have hb : (e ≫ b) ≫ f = headOf ((e ≫ b) ≫ f) ≫ single 𝒩 D :=
        eq_single (by rw [hl, Category.assoc, h.stage, he])
      have hw' : e ≫ w = headOf (e ≫ w) ≫ single 𝒩 D :=
        eq_single (by rw [Category.assoc, hw.len, he])
      rw [← Category.assoc, hb, hw', hh, ← comp_headOf, hw.head, hh, Category.assoc e b, h.base]
    · have hr := h.comp e
      rw [hk] at hr
      obtain ⟨j, hj, -⟩ := 𝒩.exists_pred_of_succ_le hr.le
      obtain ⟨a', ha', -⟩ := later_succ ρ hj
      rw [ha'] at hr
      obtain ⟨b', hb', hbb⟩ := later_res_succ ρ hr
      have k₁ := takes_cons hb'
      have k₂ := hw.comp e
      rw [hk, ← Category.assoc, ha', fs] at k₂
      rw [← Category.assoc, hbb, fs]
      exact k₁.unique k₂

variable (𝒩 D) in
/-- **`▷B(x)` is the diagram of the prefixes with first entry `x`.** -/
def laterStartAbove : later ρ (startAbove 𝒩 D) ≅ headed 𝒩 D :=
  have h := (prefix_isDisjointUnion 𝒩 D).exists_desc (laterZero ρ (startAbove 𝒩 D))
    (laterSucc ρ (startAbove 𝒩 D))
  isoOfArrow (laterStartAboveHom 𝒩 D) h.choose
    ((later_isDisjointUnion ρ (startAbove 𝒩 D)).hom_ext
      (by rw [← Category.assoc]
          refine (congrArg (· ≫ h.choose) (exists_laterArrow 𝒩 D).choose_spec.1).trans ?_
          exact h.choose_spec.1.trans (Category.comp_id _).symm)
      (by rw [← Category.assoc]
          refine (congrArg (· ≫ h.choose) (exists_laterArrow 𝒩 D).choose_spec.2).trans ?_
          exact h.choose_spec.2.trans (Category.comp_id _).symm))
    ((prefix_isDisjointUnion 𝒩 D).hom_ext
      (by rw [← Category.assoc, h.choose_spec.1]
          exact (exists_laterArrow 𝒩 D).choose_spec.1.trans (Category.comp_id _).symm)
      (by rw [← Category.assoc, h.choose_spec.2]
          exact (exists_laterArrow 𝒩 D).choose_spec.2.trans (Category.comp_id _).symm))

theorem laterStartAbove_zero (x : T ⟶ D.carrier) :
    (x ≫ laterZero ρ _) ≫ (laterStartAbove 𝒩 D).hom.arrow = x ≫ single 𝒩 D := by
  rw [Category.assoc]
  exact congrArg (x ≫ ·) (exists_laterArrow 𝒩 D).choose_spec.1

theorem laterStartAbove_succ (b : T ⟶ (startAbove 𝒩 D).total) :
    (b ≫ laterSucc ρ _) ≫ (laterStartAbove 𝒩 D).hom.arrow = b ≫ cons 𝒩 D := by
  rw [Category.assoc]
  exact congrArg (b ≫ ·) (exists_laterArrow 𝒩 D).choose_spec.2

end Later

/-! ## The decomposition -/

variable (D) in
/-- The lower element of a pair `a ≤ x`. -/
abbrev lowerOf : (D.matrix : C) ⟶ D.carrier := D.matrix.arrow ≫ fst _ _

variable (D) in
/-- The upper element of a pair `a ≤ x`. -/
abbrev upperOf : (D.matrix : C) ⟶ D.carrier := D.matrix.arrow ≫ snd _ _

omit [MonoidalClosed C] in
theorem pair_le (r : T ⟶ (D.matrix : C)) : D.relates (r ≫ lowerOf D) (r ≫ upperOf D) := by
  have e : lift (r ≫ lowerOf D) (r ≫ upperOf D) = r ≫ D.matrix.arrow := by
    rw [← Category.assoc, ← Category.assoc, ← comp_lift, lift_fst_snd, Category.comp_id]
  change D.matrix.Factors _
  rw [e]
  exact Subobject.factors_comp_arrow r

omit [MonoidalClosed C] in
theorem exists_pair {a x : T ⟶ D.carrier} (h : D.relates a x) :
    ∃ r : T ⟶ (D.matrix : C), r ≫ lowerOf D = a ∧ r ≫ upperOf D = x :=
  ⟨D.matrix.factorThru _ h,
    by rw [← Category.assoc, Subobject.factorThru_arrow _ _ h, lift_fst],
    by rw [← Category.assoc, Subobject.factorThru_arrow _ _ h, lift_snd]⟩

omit [MonoidalClosed C] in
theorem pair_ext {r r' : T ⟶ (D.matrix : C)} (h₁ : r ≫ lowerOf D = r' ≫ lowerOf D)
    (h₂ : r ≫ upperOf D = r' ≫ upperOf D) : r = r' :=
  (cancel_mono D.matrix.arrow).mp (CartesianMonoidalCategory.hom_ext _ _
    ((Category.assoc _ _ _).trans (h₁.trans (Category.assoc _ _ _).symm))
    ((Category.assoc _ _ _).trans (h₂.trans (Category.assoc _ _ _).symm)))

variable (𝒩 D) in
/-- The pair `a ≤ x₀` of a prefix which starts above `a`. -/
def abovePair : (startAbove 𝒩 D).total ⟶ (D.matrix : C) :=
  (exists_pair (above_le (𝟙 (startAbove 𝒩 D).total))).choose

theorem abovePair_lower (b : T ⟶ (startAbove 𝒩 D).total) :
    (b ≫ abovePair 𝒩 D) ≫ lowerOf D = b ≫ (startAbove 𝒩 D).base := by
  rw [Category.assoc, abovePair, (exists_pair (above_le (𝟙 _))).choose_spec.1, Category.id_comp]

theorem abovePair_upper (b : T ⟶ (startAbove 𝒩 D).total) :
    (b ≫ abovePair 𝒩 D) ≫ upperOf D = headOf (b ≫ abovePrefix 𝒩 D) := by
  rw [Category.assoc, abovePair, (exists_pair (above_le (𝟙 _))).choose_spec.2, Category.id_comp,
    comp_headOf]

variable (𝒩 D) in
private def abovePoint : (startAbove 𝒩 D).total ⟶ (baseChange (upperOf D) (headed 𝒩 D)).total :=
  baseLift (upperOf D) (A := headed 𝒩 D) (abovePrefix 𝒩 D) (abovePair 𝒩 D) (by
    have k := abovePair_upper (𝟙 (startAbove 𝒩 D).total)
    rw [Category.id_comp, Category.id_comp] at k
    exact (headed_base _).trans k.symm)

private theorem abovePoint_proj (b : T ⟶ (startAbove 𝒩 D).total) :
    (b ≫ abovePoint 𝒩 D) ≫ baseProj (upperOf D) (headed 𝒩 D) = b ≫ abovePrefix 𝒩 D :=
  (Category.assoc _ _ _).trans (congrArg (b ≫ ·) (baseLift_proj _ _ _ _))

private theorem abovePoint_base (b : T ⟶ (startAbove 𝒩 D).total) :
    (b ≫ abovePoint 𝒩 D) ≫ (baseChange (upperOf D) (headed 𝒩 D)).base = b ≫ abovePair 𝒩 D :=
  (Category.assoc _ _ _).trans (congrArg (b ≫ ·) (baseLift_base _ _ _ _))

private theorem basePoint_upper (r : T ⟶ (baseChange (upperOf D) (headed 𝒩 D)).total) :
    (r ≫ (baseChange (upperOf D) (headed 𝒩 D)).base) ≫ upperOf D =
      headOf (r ≫ baseProj (upperOf D) (headed 𝒩 D) : T ⟶ 𝒩.Prefix D) :=
  (Category.assoc _ _ _).trans ((congrArg (r ≫ ·) (baseProj_base (A := headed 𝒩 D) _).symm).trans
    ((Category.assoc _ _ _).symm.trans (headed_base _)))

private theorem basePoint_le (r : T ⟶ (baseChange (upperOf D) (headed 𝒩 D)).total) :
    D.relates ((r ≫ (baseChange (upperOf D) (headed 𝒩 D)).base) ≫ lowerOf D)
      (headOf (r ≫ baseProj (upperOf D) (headed 𝒩 D) : T ⟶ 𝒩.Prefix D)) := by
  have k := pair_le (r ≫ (baseChange (upperOf D) (headed 𝒩 D)).base)
  rwa [basePoint_upper] at k

variable (𝒩 D) in
private def startAboveHom : startAbove 𝒩 D ⟶
    dependentSum (lowerOf D) (baseChange (upperOf D) (headed 𝒩 D)) where
  arrow := abovePoint 𝒩 D
  stage := by
    have k := congrArg (· ≫ (headed 𝒩 D).stage) (abovePoint_proj (𝟙 (startAbove 𝒩 D).total))
    rw [Category.id_comp, Category.id_comp, Category.assoc, baseProj_stage] at k
    exact k.trans abovePrefix_len
  base := by
    have k := congrArg (· ≫ lowerOf D) (abovePoint_base (𝟙 (startAbove 𝒩 D).total))
    rw [abovePair_lower, Category.id_comp, Category.id_comp, Category.assoc] at k
    exact k
  natural := fun T a b m hr => by
    rw [dependentSum_res, baseChange_res, abovePoint_proj, abovePoint_proj, abovePoint_base,
      abovePoint_base, headed_res]
    have k := (above_res _ _ _).mp hr
    exact ⟨k.1, pair_ext (by rw [abovePair_lower, abovePair_lower, k.2])
      (by rw [abovePair_upper, abovePair_upper, k.1.head])⟩

variable (𝒩 D) in
/-- **A prefix which starts above `a` is a prefix with a pair `a ≤ x₀`**:
`B ≅ Σ_{Δp} (Δq)* H` for the diagram `H` of prefixes over their first entry. -/
def startAboveIso : startAbove 𝒩 D ≅
    dependentSum (lowerOf D) (baseChange (upperOf D) (headed 𝒩 D)) :=
  isoOfArrow (startAboveHom 𝒩 D) (aboveAt _ _ (basePoint_le (𝟙 _)))
    (above_ext
      (by
        rw [Category.assoc, aboveAt_prefix, Category.id_comp, Category.id_comp]
        exact baseLift_proj _ _ _ _)
      (by
        rw [Category.assoc, aboveAt_base, Category.id_comp, Category.id_comp]
        exact (startAboveHom 𝒩 D).base))
    (baseChange_hom_ext (upperOf D)
      ((abovePoint_proj _).trans (by rw [aboveAt_prefix]; rfl))
      ((abovePoint_base _).trans (pair_ext
        (by rw [abovePair_lower, aboveAt_base]; rfl)
        (by
          rw [abovePair_upper, aboveAt_prefix]
          exact (basePoint_upper _).symm))))

/-- The pair and the prefix of the image. -/
theorem startAboveIso_proj (b : T ⟶ (startAbove 𝒩 D).total) :
    (b ≫ (startAboveIso 𝒩 D).hom.arrow) ≫ baseProj (upperOf D) (headed 𝒩 D) =
      b ≫ abovePrefix 𝒩 D := abovePoint_proj b

theorem startAboveIso_base (b : T ⟶ (startAbove 𝒩 D).total) :
    (b ≫ (startAboveIso 𝒩 D).hom.arrow) ≫ (baseChange (upperOf D) (headed 𝒩 D)).base =
      b ≫ abovePair 𝒩 D := abovePoint_base b

section Decomposition

variable [HasFiniteCoproducts C]

variable (𝒩 D) in
/-- The functor `Z ↦ Σ_{Δp} (Δq)* ▷ Z` on diagrams over `ΔD`. -/
def firstEntryFunctor : InverseDiagram 𝒩 D.carrier ⥤ InverseDiagram 𝒩 D.carrier :=
  laterFunctor ρ D.carrier 𝒩 ⋙ baseChangeFunctor 𝒩 (upperOf D) ⋙ dependentSumFunctor 𝒩 (lowerOf D)

variable (𝒩 D) in
/-- **`B ≅ Σ_{Δp} (Δq)* ▷ B`**, that is `B(a) ≅ Σ_{x ≥ a} ▷B(x)`. -/
def firstEntryIso : startAbove 𝒩 D ≅ (firstEntryFunctor 𝒩 D).obj (startAbove 𝒩 D) :=
  startAboveIso 𝒩 D ≪≫ (dependentSumFunctor 𝒩 (lowerOf D)).mapIso
    ((baseChangeFunctor 𝒩 (upperOf D)).mapIso (laterStartAbove 𝒩 D).symm)

end Decomposition

end InverseDiagram

end EffectiveDomainTheory
