import EffectiveDomainTheory.PartialFunctions.Guarded.PrefixIdeals
import EffectiveDomainTheory.PartialFunctions.Guarded.PrefixAlgebras
import EffectiveDomainTheory.PartialFunctions.Guarded.CausalParameters
import EffectiveDomainTheory.PartialFunctions.Guarded.TimedObservations

/-!
# Causal maps with Scott-continuous prefix maps (§36.4, towards Theorem 36.11)

Let `K` and `L` be posets, `K` with a least element, and let `F K`, `F L` be their ideal
completions. For `g ∈ C_n K` write `ĝ ∈ C_n(F K)` for the prefix of principal ideals.

* `InverseDiagram.finitePrefix g = ĝ`; `ĝ ≤ w` is membership of `g` in the ideal of `w`
  (`InverseDiagram.finitePrefix_relates`), these `g` form an ideal
  (`InverseDiagram.exists_finitePrefix`, `InverseDiagram.finitePrefix_directed`) and determine the
  order (`InverseDiagram.prefix_relates_iff`).
* `InverseDiagram.HasScottPrefixes B`: the prefix maps `B_n : C_n(F K) → C_n(F L)` of a causal map
  preserve the suprema of ideals of prefixes, internally in `n` and in parameters.
* `InverseDiagram.IsFinitary B`: they are monotone, and `b ∈ B(w)_n` has a witness `ĝ ≤ w` with
  `b ∈ B(ĝ)_n`. `InverseDiagram.hasScottPrefixes_iff`: the two conditions are equivalent, by
  density and compactness of the finite prefixes.
* `InverseDiagram.IsPrefixRelation`: relations `m(b, g)` which are upper in `g`, have ideals as
  rows in `b` and persist under extension of `g` by one entry.
* `InverseDiagram.finitaryEquiv`: `B ↦ (b ∈ B(ĝ)_n)` is a bijection of the causal maps with
  Scott-continuous prefix maps with these relations, and the map of `m` satisfies
  `b ∈ B(w)_n ⇔ ∃ g. ĝ ≤ w ∧ m(b, g)` (`InverseDiagram.mem_ofPrefixRelation`).
* `InverseDiagram.HasScottPrefixes.finite_le_outputs`: the test for a whole output prefix,
  `ĥ ≤ B_n(w) ⇔ ∃ g. ĝ ≤ w ∧ ĥ ≤ B_n(ĝ)`.
* `InverseDiagram.HasScottPrefixes.outputs_isSup`: `B_n(w) = ⋁ {B_n(ĝ) | ĝ ≤ w}`.
* `InverseDiagram.HasScottPrefixes.id`, `InverseDiagram.HasScottPrefixes.comp`,
  `InverseDiagram.HasScottPrefixes.reparam`: closure under identities, composition and
  substitution.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality IndexedLogic InternalLogic NumeralObject

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω : C} {ρ : SubobjectRepresentableBy Ω}
variable {S T Z Z' : C} {𝒩 : NumeralObject C} {K L M : OmegaCat ρ} {b₀ : 𝟙_ C ⟶ K.carrier}

namespace InverseDiagram

/-! ## Finite prefixes -/

/-- The prefix `ĝ` of principal ideals. -/
abbrev finitePrefix (g : T ⟶ 𝒩.Prefix K) : T ⟶ 𝒩.Prefix (Ideal.obj K) :=
  g ≫ 𝒩.mapPrefixArrow (Ideal.yoneda K)

theorem finitePrefix_len (g : T ⟶ 𝒩.Prefix K) :
    finitePrefix g ≫ 𝒩.len (Ideal.obj K) = g ≫ 𝒩.len K := by
  rw [Category.assoc, mapPrefixArrow_len]

/-- `ĝ ≤ w` says that `g_i ∈ w_i` for all `i`. -/
theorem finitePrefix_relates (g : T ⟶ 𝒩.Prefix K) (w : T ⟶ 𝒩.Prefix (Ideal.obj K)) :
    (𝒩.prefixOrder (Ideal.obj K)).relates (finitePrefix g) w ↔
      g ≫ 𝒩.len K = w ≫ 𝒩.len _ ∧ ∀ ⦃S : C⦄ (e : S ⟶ T) (i : S ⟶ 𝒩.N),
        Ideal.Mem K (entry (e ≫ g) i) (entry (e ≫ w) i) := by
  rw [prefixOrder_relates, finitePrefix_len]
  refine and_congr_right fun _ => forall_congr' fun S => forall_congr' fun e =>
    forall_congr' fun i => ?_
  rw [← Category.assoc, entry_mapPrefix, Ideal.yoneda_relates]

theorem finitePrefix_fullyFaithful (g g' : T ⟶ 𝒩.Prefix K) :
    (𝒩.prefixOrder (Ideal.obj K)).relates (finitePrefix g) (finitePrefix g') ↔
      (𝒩.prefixOrder K).relates g g' :=
  ⟨mapPrefix_reflects (Ideal.yoneda K) fun _ x y => (Ideal.yoneda_fullyFaithful K x y).mp,
    mapPrefix_relates (Ideal.yoneda K)⟩

section Least

variable (hb : ∀ ⦃T : C⦄ (a : T ⟶ K.carrier), K.relates (toUnit T ≫ b₀) a)
include hb

theorem finitePrefix_iff_mem (g : T ⟶ 𝒩.Prefix K) (w : T ⟶ 𝒩.Prefix (Ideal.obj K)) :
    (𝒩.prefixOrder (Ideal.obj K)).relates (finitePrefix g) w ↔
      Ideal.Mem (𝒩.prefixOrder K) g (w ≫ prefixIdeal hb) := by
  rw [finitePrefix_relates, mem_prefixIdeal]

theorem exists_finitePrefix (w : T ⟶ 𝒩.Prefix (Ideal.obj K)) :
    Locally T fun S e => ∃ g : S ⟶ 𝒩.Prefix K,
      (𝒩.prefixOrder (Ideal.obj K)).relates (finitePrefix g) (e ≫ w) :=
  (Ideal.inhabited _ (w ≫ prefixIdeal hb)).map fun S e ⟨g, hg⟩ => ⟨g, by
    rw [finitePrefix_iff_mem hb, Category.assoc]
    exact hg⟩

theorem finitePrefix_directed {g g' : T ⟶ 𝒩.Prefix K} {w : T ⟶ 𝒩.Prefix (Ideal.obj K)}
    (h : (𝒩.prefixOrder (Ideal.obj K)).relates (finitePrefix g) w)
    (h' : (𝒩.prefixOrder (Ideal.obj K)).relates (finitePrefix g') w) :
    Locally T fun S e => ∃ z : S ⟶ 𝒩.Prefix K,
      (𝒩.prefixOrder (Ideal.obj K)).relates (finitePrefix z) (e ≫ w) ∧
        (𝒩.prefixOrder K).relates (e ≫ g) z ∧ (𝒩.prefixOrder K).relates (e ≫ g') z :=
  (Ideal.directed _ ((finitePrefix_iff_mem hb g w).mp h)
    ((finitePrefix_iff_mem hb g' w).mp h')).map fun S e ⟨z, hz, k⟩ => ⟨z, by
      rw [finitePrefix_iff_mem hb, Category.assoc]
      exact hz, k⟩

/-- **Density**: the finite prefixes below determine the order of prefixes. -/
theorem prefix_relates_iff (w w' : T ⟶ 𝒩.Prefix (Ideal.obj K)) :
    (𝒩.prefixOrder (Ideal.obj K)).relates w w' ↔ ∀ ⦃S : C⦄ (e : S ⟶ T) (g : S ⟶ 𝒩.Prefix K),
      (𝒩.prefixOrder (Ideal.obj K)).relates (finitePrefix g) (e ≫ w) →
        (𝒩.prefixOrder (Ideal.obj K)).relates (finitePrefix g) (e ≫ w') := by
  rw [← prefixIdeal_relates hb, Ideal.relates_iff]
  refine forall_congr' fun S => forall_congr' fun e => forall_congr' fun g => ?_
  rw [finitePrefix_iff_mem hb, finitePrefix_iff_mem hb, Category.assoc, Category.assoc]

omit hb in
/-- A finite prefix below a truncation extends to one below the whole prefix. -/
theorem exists_extend_below {w w' : T ⟶ 𝒩.Prefix (Ideal.obj K)} {m : T ⟶ 𝒩.N}
    (t : Takes w m w') {g : T ⟶ 𝒩.Prefix K}
    (h : (𝒩.prefixOrder (Ideal.obj K)).relates (finitePrefix g) w') :
    ∃ g' : T ⟶ 𝒩.Prefix K, Takes g' (g ≫ 𝒩.len K) g ∧ g ≫ 𝒩.len K = m ∧
      (𝒩.prefixOrder (Ideal.obj K)).relates (finitePrefix g') w := by
  rw [finitePrefix_relates, t.len] at h
  obtain ⟨g', hl, ht, he⟩ := exists_extend g (w ≫ 𝒩.len _) (by rw [h.1]; exact t.le)
  refine ⟨g', ht, h.1, (finitePrefix_relates _ _).mpr ⟨hl, fun V d i => ?_⟩⟩
  rw [he d i]
  refine mem_of_relates ?_ (h.2 d i)
  rw [(t.comp d).entry_eq i]
  exact entry_mono _ (𝒩.min_le_left ρ _ _)

end Least

/-! ## Suprema of ideals of prefixes -/

/-- `s` is the supremum of the ideal `I`, stably in the context. -/
def IsIdealSup (P : OmegaCat ρ) (I : T ⟶ (Ideal.obj P).carrier) (s : T ⟶ P.carrier) : Prop :=
  ∀ ⦃S : C⦄ (e : S ⟶ T) (v : S ⟶ P.carrier), P.relates (e ≫ s) v ↔
    ∀ ⦃V : C⦄ (d : V ⟶ S) (w : V ⟶ P.carrier), Ideal.Mem P w (d ≫ e ≫ I) → P.relates w (d ≫ v)

theorem IsIdealSup.le {P : OmegaCat ρ} {I : T ⟶ (Ideal.obj P).carrier} {s : T ⟶ P.carrier}
    (h : IsIdealSup P I s) (e : S ⟶ T) (w : S ⟶ P.carrier) (hw : Ideal.Mem P w (e ≫ I)) :
    P.relates w (e ≫ s) := by
  have k := (h e (e ≫ s)).mp (P.refl _) (𝟙 S) w (by rwa [Category.id_comp])
  rwa [Category.id_comp] at k

theorem isIdealSup_yoneda (P : OmegaCat ρ) (s : T ⟶ P.carrier) :
    IsIdealSup P (s ≫ (Ideal.yoneda P).arrow) s := fun S e v => by
  constructor
  · intro h V d w hw
    rw [← Category.assoc, ← Category.assoc, Ideal.mem_yoneda, Category.assoc] at hw
    exact P.trans hw (P.reindex d h)
  · intro h
    have k := h (𝟙 S) (e ≫ s) (by
      rw [Category.id_comp, ← Category.assoc, Ideal.mem_yoneda]
      exact P.refl _)
    rwa [Category.id_comp] at k

/-- **Compactness of the finite prefixes**: `ĝ ≤ ⋁ I` exactly when `ĝ ≤ w` for some `w ∈ I`. -/
theorem finitePrefix_le_sup (hb : ∀ ⦃T : C⦄ (a : T ⟶ K.carrier), K.relates (toUnit T ≫ b₀) a)
    (sep : K.IsSeparated)
    {I : T ⟶ (Ideal.obj (𝒩.prefixOrder (Ideal.obj K))).carrier} {s : T ⟶ 𝒩.Prefix (Ideal.obj K)}
    (h : IsIdealSup (𝒩.prefixOrder (Ideal.obj K)) I s) (g : T ⟶ 𝒩.Prefix K) :
    (𝒩.prefixOrder (Ideal.obj K)).relates (finitePrefix g) s ↔ Locally T fun S e =>
      ∃ w : S ⟶ 𝒩.Prefix (Ideal.obj K), Ideal.Mem (𝒩.prefixOrder (Ideal.obj K)) w (e ≫ I) ∧
        (𝒩.prefixOrder (Ideal.obj K)).relates (finitePrefix (e ≫ g)) w := by
  constructor
  · intro hg
    let J : T ⟶ (Ideal.obj (𝒩.prefixOrder K)).carrier :=
      I ≫ (Ideal.extend (prefixIdealsIso (𝒩 := 𝒩) sep hb).hom).arrow
    have hJ : ∀ {S : C} (e : S ⟶ T) (g : S ⟶ 𝒩.Prefix K),
        Ideal.Mem (𝒩.prefixOrder K) g (e ≫ J) ↔ Locally S fun V d =>
          ∃ w : V ⟶ 𝒩.Prefix (Ideal.obj K),
            Ideal.Mem (𝒩.prefixOrder (Ideal.obj K)) w (d ≫ e ≫ I) ∧
              (𝒩.prefixOrder (Ideal.obj K)).relates (finitePrefix (d ≫ g)) w := fun e g => by
      have k := Ideal.mem_extend (prefixIdealsIso (𝒩 := 𝒩) sep hb).hom (e ≫ I) g
      rw [Category.assoc] at k
      refine k.trans ⟨fun h => h.map fun V d ⟨w, hw, hg⟩ => ⟨w, hw, ?_⟩,
        fun h => h.map fun V d ⟨w, hw, hg⟩ => ⟨w, hw, ?_⟩⟩
      · exact (finitePrefix_iff_mem hb _ w).mpr hg
      · exact (finitePrefix_iff_mem hb _ w).mp hg
    have hs : (𝒩.prefixOrder (Ideal.obj K)).relates s (J ≫ idealPrefix sep hb) := by
      have k := (h (𝟙 T) (J ≫ idealPrefix sep hb)).mpr fun V d w hw => by
        rw [Category.id_comp] at hw
        rw [prefix_relates_iff hb]
        intro U c g' hg'
        have e : (c ≫ d ≫ J ≫ idealPrefix sep hb) ≫ prefixIdeal hb = (c ≫ d) ≫ J := by
          have k := idealPrefix_prefixIdeal (𝒩 := 𝒩) sep hb
          have k' := congrArg ((c ≫ d ≫ J) ≫ ·) k
          simp only [Category.assoc] at k' ⊢
          exact k'.trans (by rw [← Category.assoc d, ← Category.assoc c]; exact Category.comp_id _)
        rw [finitePrefix_iff_mem hb, e, hJ]
        refine Locally.here ⟨c ≫ w, ?_, ?_⟩
        · rw [Category.id_comp, Category.assoc]
          exact Ideal.mem_reindex _ hw c
        · rwa [Category.id_comp]
      rwa [Category.id_comp] at k
    have k := (𝒩.prefixOrder (Ideal.obj K)).trans hg hs
    have e : (J ≫ idealPrefix sep hb) ≫ prefixIdeal hb = J := by
      have k := congrArg (J ≫ ·) (idealPrefix_prefixIdeal (𝒩 := 𝒩) sep hb)
      exact (Category.assoc ..).trans (k.trans (Category.comp_id _))
    rw [finitePrefix_iff_mem hb, e] at k
    have k' := (hJ (𝟙 T) g).mp (by rwa [Category.id_comp])
    exact k'.map fun V d ⟨w, hw, hg⟩ => ⟨w, by rwa [Category.id_comp] at hw, hg⟩
  · rintro ⟨S, e, he, w, hw, hg⟩
    have := he
    refine (𝒩.prefixOrder (Ideal.obj K)).reflect e ?_
    rw [← Category.assoc]
    exact (𝒩.prefixOrder (Ideal.obj K)).trans hg (h.le e w hw)

/-! ## Monotonicity of truncation and of the last entry -/

theorem cutPrefix_relates {P : OmegaCat ρ} {w w' : T ⟶ 𝒩.Prefix P}
    (h : (𝒩.prefixOrder P).relates w w') (i : T ⟶ 𝒩.N) :
    (𝒩.prefixOrder P).relates (lift i w ≫ 𝒩.cutPrefix P) (lift i w' ≫ 𝒩.cutPrefix P) := by
  have h' := (𝒩.prefixOrder_relates _ _ _).mp h
  have t := takes_cutPrefix w i
  have t' := takes_cutPrefix w' i
  rw [← h'.1] at t'
  refine (𝒩.prefixOrder_relates _ _ _).mpr ⟨by rw [t.len, t'.len], fun S e j => ?_⟩
  rw [(t.comp e).entry_eq j, (t'.comp e).entry_eq j]
  exact h'.2 e _

theorem lastOf_relates {P : OmegaCat ρ} {w w' : T ⟶ 𝒩.Prefix P}
    (h : (𝒩.prefixOrder P).relates w w') : P.relates (lastOf w) (lastOf w') := by
  have h' := (𝒩.prefixOrder_relates _ _ _).mp h
  have k := h'.2 (𝟙 T) (w ≫ 𝒩.len P)
  rw [Category.id_comp, Category.id_comp] at k
  rwa [lastOf, lastOf, ← h'.1]

/-! ## Scott-continuous prefix maps -/

/-- **The prefix maps `B_n` are Scott continuous**: they preserve the suprema of ideals of
prefixes, internally in the length and in parameters. -/
def HasScottPrefixes (B : Causal Z 𝒩 (Ideal.obj K) (Ideal.obj L)) : Prop :=
  ∀ ⦃T : C⦄ (I : T ⟶ (Ideal.obj (𝒩.prefixOrder (Ideal.obj K))).carrier)
    (s : T ⟶ 𝒩.Prefix (Ideal.obj K)) (z : T ⟶ Z), IsIdealSup _ I s →
      ∀ ⦃S : C⦄ (e : S ⟶ T) (v : S ⟶ 𝒩.Prefix (Ideal.obj L)),
        (𝒩.prefixOrder (Ideal.obj L)).relates (outputs B (e ≫ s) (e ≫ z)) v ↔
          ∀ ⦃V : C⦄ (d : V ⟶ S) (w : V ⟶ 𝒩.Prefix (Ideal.obj K)),
            Ideal.Mem (𝒩.prefixOrder (Ideal.obj K)) w (d ≫ e ≫ I) →
              (𝒩.prefixOrder (Ideal.obj L)).relates (outputs B w (d ≫ e ≫ z)) (d ≫ v)

/-- **Finitary causal maps**: monotone, and every `b ∈ B(w)_n` has a finite witness `ĝ ≤ w`. -/
structure IsFinitary (B : Causal Z 𝒩 (Ideal.obj K) (Ideal.obj L)) : Prop where
  /-- The last output is monotone in the prefix. -/
  mono : ∀ ⦃T : C⦄ (w w' : T ⟶ 𝒩.Prefix (Ideal.obj K)) (z : T ⟶ Z),
    (𝒩.prefixOrder (Ideal.obj K)).relates w w' →
      (Ideal.obj L).relates (lastOutput B w z) (lastOutput B w' z)
  /-- Every element of the last output has a finite witness. -/
  witness : ∀ ⦃T : C⦄ (w : T ⟶ 𝒩.Prefix (Ideal.obj K)) (z : T ⟶ Z) (b : T ⟶ L.carrier),
    Ideal.Mem L b (lastOutput B w z) → Locally T fun S e => ∃ g : S ⟶ 𝒩.Prefix K,
      (𝒩.prefixOrder (Ideal.obj K)).relates (finitePrefix g) (e ≫ w) ∧
        Ideal.Mem L (e ≫ b) (lastOutput B (finitePrefix g) (e ≫ z))

/-- `(36.2)`: `b ∈ B(w)_n ⇔ ∃ g. ĝ ≤ w ∧ b ∈ B(ĝ)_n`. -/
theorem IsFinitary.mem_iff {B : Causal Z 𝒩 (Ideal.obj K) (Ideal.obj L)} (h : IsFinitary B)
    (w : T ⟶ 𝒩.Prefix (Ideal.obj K)) (z : T ⟶ Z) (b : T ⟶ L.carrier) :
    Ideal.Mem L b (lastOutput B w z) ↔ Locally T fun S e => ∃ g : S ⟶ 𝒩.Prefix K,
      (𝒩.prefixOrder (Ideal.obj K)).relates (finitePrefix g) (e ≫ w) ∧
        Ideal.Mem L (e ≫ b) (lastOutput B (finitePrefix g) (e ≫ z)) := by
  refine ⟨h.witness w z b, ?_⟩
  rintro ⟨S, e, he, g, hg, hb⟩
  have := he
  refine Ideal.mem_reflect L e (mem_of_relates ?_ hb)
  rw [comp_lastOutput]
  exact h.mono _ _ _ hg

/-- Monotone last outputs give monotone prefix maps. -/
theorem outputs_relates {P Q : OmegaCat ρ} {B : Causal Z 𝒩 P Q}
    (h : ∀ ⦃T : C⦄ (w w' : T ⟶ 𝒩.Prefix P) (z : T ⟶ Z), (𝒩.prefixOrder P).relates w w' →
      Q.relates (lastOutput B w z) (lastOutput B w' z)) {w w' : T ⟶ 𝒩.Prefix P}
    (hw : (𝒩.prefixOrder P).relates w w') (z : T ⟶ Z) :
    (𝒩.prefixOrder Q).relates (outputs B w z) (outputs B w' z) := by
  refine (𝒩.prefixOrder_relates _ _ _).mpr ⟨?_, fun S e i => ?_⟩
  · rw [outputs_len, outputs_len, ((𝒩.prefixOrder_relates _ _ _).mp hw).1]
  · rw [comp_outputs, comp_outputs, entry_outputs_cut, entry_outputs_cut]
    exact h _ _ _ (cutPrefix_relates ((𝒩.prefixOrder P).reindex e hw) i)

theorem HasScottPrefixes.mono {B : Causal Z 𝒩 (Ideal.obj K) (Ideal.obj L)}
    (h : HasScottPrefixes B) {w w' : T ⟶ 𝒩.Prefix (Ideal.obj K)} (z : T ⟶ Z)
    (hw : (𝒩.prefixOrder (Ideal.obj K)).relates w w') :
    (𝒩.prefixOrder (Ideal.obj L)).relates (outputs B w z) (outputs B w' z) := by
  have k := (h _ w' z (isIdealSup_yoneda (𝒩.prefixOrder (Ideal.obj K)) w') (𝟙 T)
      (outputs B w' z)).mp (by
    rw [Category.id_comp, Category.id_comp]
    exact (𝒩.prefixOrder _).refl _) (𝟙 T) w (by
      rw [Category.id_comp, Category.id_comp, Ideal.mem_yoneda]
      exact hw)
  rwa [Category.id_comp, Category.id_comp, Category.id_comp] at k

/-! ## Relations on finite prefixes -/

/-- **The relations of Theorem 36.11**: `m(b, g)` is upper in the finite prefix `g`, its rows are
ideals in `b`, and it persists under extension of `g` by one entry. -/
structure IsPrefixRelation (m : Subobject (L.carrier ⊗ (𝒩.Prefix K ⊗ Z))) : Prop where
  /-- Upper in the prefix. -/
  upper : ∀ ⦃T : C⦄ (b : T ⟶ L.carrier) (g g' : T ⟶ 𝒩.Prefix K) (z : T ⟶ Z),
    (𝒩.prefixOrder K).relates g g' → m.Factors (lift b (lift g z)) →
      m.Factors (lift b (lift g' z))
  /-- The rows are ideals. -/
  ideal : Ideal.IsIdeal L m
  /-- Persistence under extension by one entry. -/
  persistent : ∀ ⦃T : C⦄ (b : T ⟶ L.carrier) (g g' : T ⟶ 𝒩.Prefix K) (z : T ⟶ Z),
    Takes g' (g ≫ 𝒩.len K) g → g' ≫ 𝒩.len K = (g ≫ 𝒩.len K) ≫ 𝒩.succ →
      m.Factors (lift b (lift g z)) → m.Factors (lift b (lift g' z))

theorem IsPrefixRelation.takes {m : Subobject (L.carrier ⊗ (𝒩.Prefix K ⊗ Z))}
    (hm : IsPrefixRelation m) {b : T ⟶ L.carrier} {g g' : T ⟶ 𝒩.Prefix K} {z : T ⟶ Z}
    (t : Takes g' (g ≫ 𝒩.len K) g) (h : m.Factors (lift b (lift g z))) :
    m.Factors (lift b (lift g' z)) := by
  let R : Subobject (𝒩.Prefix K ⊗ (L.carrier ⊗ Z)) :=
    pull (lift (snd _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ snd _ _))) m
  have hR : ∀ {V : C} (g : V ⟶ 𝒩.Prefix K) (b : V ⟶ L.carrier) (z : V ⟶ Z),
      R.Factors (lift g (lift b z)) ↔ m.Factors (lift b (lift g z)) := fun g b z => by
    rw [holds_pull, comp_lift, comp_lift, lift_fst, lift_snd_assoc, lift_snd_assoc, lift_fst,
      lift_snd]
  refine (hR g' b z).mp (IsPersistent.takes (fun V g g' y t hl hg => ?_) t ((hR g b z).mpr h))
  obtain ⟨b, z, rfl⟩ : ∃ (b : V ⟶ L.carrier) (z : V ⟶ Z), y = lift b z :=
    ⟨y ≫ fst _ _, y ≫ snd _ _, by rw [← comp_lift, lift_fst_snd, Category.comp_id]⟩
  exact (hR g' b z).mpr (hm.persistent b g g' z t hl ((hR g b z).mp hg))

omit [Regular C] [MonoidalClosed C] in
theorem split_triple {A B D : C} (x : T ⟶ A ⊗ (B ⊗ D)) :
    ∃ (a : T ⟶ A) (b : T ⟶ B) (d : T ⟶ D), x = lift a (lift b d) :=
  ⟨x ≫ fst _ _, (x ≫ snd _ _) ≫ fst _ _, (x ≫ snd _ _) ≫ snd _ _, by
    rw [← comp_lift, lift_fst_snd, Category.comp_id, ← comp_lift, lift_fst_snd, Category.comp_id]⟩

/-- The relation `m_n(g, b) ⇔ b ∈ B(ĝ)_n` of a causal map. -/
def prefixRelation (B : Causal Z 𝒩 (Ideal.obj K) (Ideal.obj L)) :
    Subobject (L.carrier ⊗ (𝒩.Prefix K ⊗ Z)) :=
  Family.changeParam (Ideal.family L)
    (lastOutput B (finitePrefix (fst (𝒩.Prefix K) Z)) (snd _ _))

theorem holds_prefixRelation (B : Causal Z 𝒩 (Ideal.obj K) (Ideal.obj L)) (b : T ⟶ L.carrier)
    (g : T ⟶ 𝒩.Prefix K) (z : T ⟶ Z) : (prefixRelation B).Factors (lift b (lift g z)) ↔
      Ideal.Mem L b (lastOutput B (finitePrefix g) z) := by
  refine (Family.holds_changeParam (Ideal.family L) _ b (lift g z)).trans ?_
  rw [comp_lastOutput, lift_snd, finitePrefix, lift_fst_assoc]

theorem prefixRelation_isPrefixRelation {B : Causal Z 𝒩 (Ideal.obj K) (Ideal.obj L)}
    (h : ∀ ⦃T : C⦄ (w w' : T ⟶ 𝒩.Prefix (Ideal.obj K)) (z : T ⟶ Z),
      (𝒩.prefixOrder (Ideal.obj K)).relates w w' →
        (Ideal.obj L).relates (lastOutput B w z) (lastOutput B w' z)) :
    IsPrefixRelation (prefixRelation B) where
  upper T b g g' z hg hb := by
    rw [holds_prefixRelation] at hb ⊢
    exact mem_of_relates (h _ _ z ((finitePrefix_fullyFaithful g g').mpr hg)) hb
  ideal := Ideal.isIdeal L _
  persistent T b g g' z t _ hb := by
    rw [holds_prefixRelation] at hb ⊢
    exact mem_of_relates (lastOutput_mono (t.map (Ideal.yoneda K))) hb

section OfRelation

variable (hb : ∀ ⦃T : C⦄ (a : T ⟶ K.carrier), K.relates (toUnit T ≫ b₀) a)

/-- `∃ g. ĝ ≤ w ∧ m(b, g)`, in the variables `b`, `w` and the parameter. -/
def unionRelation (m : Subobject (L.carrier ⊗ (𝒩.Prefix K ⊗ Z))) :
    Subobject (L.carrier ⊗ (𝒩.Prefix (Ideal.obj K) ⊗ Z)) :=
  existsOn (𝒩.Prefix K) (pull (lift (finitePrefix (fst _ _)) (snd _ _ ≫ snd _ _ ≫ fst _ _))
      (𝒩.prefixOrder (Ideal.obj K)).matrix ⊓
    pull (lift (snd _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ snd _ _ ≫ snd _ _))) m)

theorem holds_unionRelation (m : Subobject (L.carrier ⊗ (𝒩.Prefix K ⊗ Z))) (b : T ⟶ L.carrier)
    (w : T ⟶ 𝒩.Prefix (Ideal.obj K)) (z : T ⟶ Z) :
    (unionRelation m).Factors (lift b (lift w z)) ↔ Locally T fun S e =>
      ∃ g : S ⟶ 𝒩.Prefix K, (𝒩.prefixOrder (Ideal.obj K)).relates (finitePrefix g) (e ≫ w) ∧
        m.Factors (lift (e ≫ b) (lift g (e ≫ z))) := by
  rw [unionRelation, holds_existsOn]
  have c : ∀ {S : C} (e : S ⟶ T) (g : S ⟶ 𝒩.Prefix K),
      (pull (lift (finitePrefix (fst _ _)) (snd _ _ ≫ snd _ _ ≫ fst _ _))
        (𝒩.prefixOrder (Ideal.obj K)).matrix ⊓ pull (lift (snd _ _ ≫ fst _ _)
          (lift (fst _ _) (snd _ _ ≫ snd _ _ ≫ snd _ _))) m).Factors
            (lift g (e ≫ lift b (lift w z))) ↔
      ((𝒩.prefixOrder (Ideal.obj K)).relates (finitePrefix g) (e ≫ w) ∧
        m.Factors (lift (e ≫ b) (lift g (e ≫ z)))) := fun e g => by
    rw [holds_inf, holds_pull, holds_pull]
    simp only [comp_lift, lift_fst, lift_snd_assoc, lift_fst_assoc, lift_snd]
  exact ⟨fun h => h.map fun S e ⟨g, k⟩ => ⟨g, (c e g).mp k⟩,
    fun h => h.map fun S e ⟨g, k⟩ => ⟨g, (c e g).mpr k⟩⟩

theorem split_param (j : T ⟶ 𝒩.Prefix (Ideal.obj K) ⊗ Z) :
    ∃ (w : T ⟶ 𝒩.Prefix (Ideal.obj K)) (z : T ⟶ Z), j = lift w z :=
  ⟨j ≫ fst _ _, j ≫ snd _ _, by rw [← comp_lift, lift_fst_snd, Category.comp_id]⟩

include hb in
/-- **The union of the rows over `ĝ ≤ w` is an ideal**, by directedness and upper closure in
`g`. -/
theorem unionRelation_isIdeal {m : Subobject (L.carrier ⊗ (𝒩.Prefix K ⊗ Z))}
    (hm : IsPrefixRelation m) : Ideal.IsIdeal L (unionRelation m) where
  lower {T} j a c hac h := by
    obtain ⟨w, z, rfl⟩ := split_param j
    refine (holds_unionRelation m a w z).mpr
      (((holds_unionRelation m c w z).mp h).map fun S e ⟨g, hg, k⟩ => ⟨g, hg, ?_⟩)
    exact hm.ideal.lower _ (L.reindex e hac) k
  inhabited {T} j := by
    obtain ⟨w, z, rfl⟩ := split_param j
    refine (exists_finitePrefix hb w).bind fun S e ⟨g, hg⟩ =>
      (hm.ideal.inhabited (lift g (e ≫ z))).map fun V d ⟨a, ha⟩ => ⟨a, ?_⟩
    rw [comp_lift]
    refine (holds_unionRelation m a _ _).mpr (Locally.here ⟨d ≫ g, ?_, ?_⟩)
    · rw [Category.id_comp, Category.assoc, finitePrefix, Category.assoc]
      exact (𝒩.prefixOrder (Ideal.obj K)).reindex d hg
    · rw [Category.id_comp, Category.id_comp, Category.assoc]
      rw [comp_lift] at ha
      exact ha
  directed {T} j a c ha hc := by
    obtain ⟨w, z, rfl⟩ := split_param j
    refine ((holds_unionRelation m a w z).mp ha).bind fun S e ⟨g, hg, k⟩ => ?_
    have hc' : Family.Holds (unionRelation m) (e ≫ c) (lift (e ≫ w) (e ≫ z)) := by
      have k := holds_precomp hc e
      rwa [comp_lift, comp_lift] at k
    refine ((holds_unionRelation m _ _ _).mp hc').bind fun S' e' ⟨g', hg', k'⟩ => ?_
    have hg₁ : (𝒩.prefixOrder (Ideal.obj K)).relates (finitePrefix (e' ≫ g)) (e' ≫ e ≫ w) := by
      rw [finitePrefix, Category.assoc]
      exact (𝒩.prefixOrder (Ideal.obj K)).reindex e' hg
    refine (finitePrefix_directed hb hg₁ hg').bind fun S'' d ⟨g'', hg'', l, l'⟩ => ?_
    have k₁ : Family.Holds m (d ≫ e' ≫ e ≫ a) (lift g'' (d ≫ e' ≫ e ≫ z)) := by
      refine hm.upper _ _ _ _ l ?_
      have := holds_precomp k (d ≫ e')
      simpa only [comp_lift, Category.assoc] using this
    have k₂ : Family.Holds m (d ≫ e' ≫ e ≫ c) (lift g'' (d ≫ e' ≫ e ≫ z)) := by
      refine hm.upper _ _ _ _ l' ?_
      have := holds_precomp k' d
      simpa only [comp_lift, Category.assoc] using this
    refine (hm.ideal.directed _ k₁ k₂).map fun U c' ⟨x, hx, l₁, l₂⟩ => ⟨x, ?_, ?_, ?_⟩
    · rw [comp_lift]
      refine (holds_unionRelation m x _ _).mpr (Locally.here ⟨c' ≫ g'', ?_, ?_⟩)
      · rw [Category.id_comp, finitePrefix, Category.assoc]
        simpa only [Category.assoc] using (𝒩.prefixOrder (Ideal.obj K)).reindex c' hg''
      · rw [Category.id_comp, Category.id_comp]
        rw [comp_lift] at hx
        simpa only [Category.assoc] using hx
    · simpa only [Category.assoc] using l₁
    · simpa only [Category.assoc] using l₂

/-- **The causal map of a relation**, `b ∈ B(w)_n ⇔ ∃ g. ĝ ≤ w ∧ m(b, g)`. -/
def ofPrefixRelation {m : Subobject (L.carrier ⊗ (𝒩.Prefix K ⊗ Z))} (hm : IsPrefixRelation m) :
    Causal Z 𝒩 (Ideal.obj K) (Ideal.obj L) :=
  causalOf (Ideal.encode L (unionRelation m) (unionRelation_isIdeal hb hm))
    fun T w w' n z t => (Ideal.relates_iff ..).mpr fun S e b h => by
      rw [← Category.assoc, comp_lift, Ideal.mem_encode] at h ⊢
      refine (holds_unionRelation m _ _ _).mpr
        (((holds_unionRelation m _ _ _).mp h).map fun V d ⟨g, hg, k⟩ => ?_)
      obtain ⟨g', t', _, hg'⟩ := exists_extend_below ((t.comp e).comp d) hg
      exact ⟨g', hg', hm.takes t' k⟩

theorem mem_ofPrefixRelation {m : Subobject (L.carrier ⊗ (𝒩.Prefix K ⊗ Z))}
    (hm : IsPrefixRelation m) (w : T ⟶ 𝒩.Prefix (Ideal.obj K)) (z : T ⟶ Z)
    (b : T ⟶ L.carrier) : Ideal.Mem L b (lastOutput (ofPrefixRelation hb hm) w z) ↔
      Locally T fun S e => ∃ g : S ⟶ 𝒩.Prefix K,
        (𝒩.prefixOrder (Ideal.obj K)).relates (finitePrefix g) (e ≫ w) ∧
          m.Factors (lift (e ≫ b) (lift g (e ≫ z))) := by
  rw [ofPrefixRelation, lastOutput_causalOf, Ideal.mem_encode]
  exact holds_unionRelation m b w z

/-- Evaluation at a finite prefix recovers the row. -/
theorem mem_ofPrefixRelation_finite {m : Subobject (L.carrier ⊗ (𝒩.Prefix K ⊗ Z))}
    (hm : IsPrefixRelation m) (g : T ⟶ 𝒩.Prefix K) (z : T ⟶ Z) (b : T ⟶ L.carrier) :
    Ideal.Mem L b (lastOutput (ofPrefixRelation hb hm) (finitePrefix g) z) ↔
      m.Factors (lift b (lift g z)) := by
  rw [mem_ofPrefixRelation]
  constructor
  · rintro ⟨S, e, he, g', hg', k⟩
    refine holds_of_cover e ?_
    rw [comp_lift, comp_lift]
    refine hm.upper _ _ _ _ ((finitePrefix_fullyFaithful g' (e ≫ g)).mp ?_) k
    rw [← Category.assoc] at hg'
    exact hg'
  · intro h
    refine Locally.here ⟨g, ?_, by rwa [Category.id_comp, Category.id_comp]⟩
    rw [Category.id_comp]
    exact (𝒩.prefixOrder _).refl _

theorem prefixRelation_ofPrefixRelation {m : Subobject (L.carrier ⊗ (𝒩.Prefix K ⊗ Z))}
    (hm : IsPrefixRelation m) : prefixRelation (ofPrefixRelation hb hm) = m :=
  eq_of_holds fun T x => by
    obtain ⟨b, g, z, rfl⟩ := split_triple x
    rw [holds_prefixRelation, mem_ofPrefixRelation_finite]

theorem ofPrefixRelation_isFinitary {m : Subobject (L.carrier ⊗ (𝒩.Prefix K ⊗ Z))}
    (hm : IsPrefixRelation m) : IsFinitary (ofPrefixRelation hb hm) where
  mono T w w' z h := (Ideal.relates_iff ..).mpr fun S e b hw => by
    rw [comp_lastOutput, mem_ofPrefixRelation] at hw ⊢
    refine hw.map fun V d ⟨g, hg, k⟩ => ⟨g, (𝒩.prefixOrder _).trans hg ?_, k⟩
    exact (𝒩.prefixOrder _).reindex d ((𝒩.prefixOrder _).reindex e h)
  witness T w z b h := ((mem_ofPrefixRelation hb hm w z b).mp h).map fun S e ⟨g, hg, k⟩ =>
    ⟨g, hg, (mem_ofPrefixRelation_finite hb hm g _ _).mpr k⟩

/-- A finitary map is the map of its relation. -/
theorem IsFinitary.eq_ofPrefixRelation {B : Causal Z 𝒩 (Ideal.obj K) (Ideal.obj L)}
    (h : IsFinitary B) : ofPrefixRelation hb (prefixRelation_isPrefixRelation h.mono) = B :=
  causal_ext fun T w z => Ideal.ext L fun S e b => by
    rw [comp_lastOutput, comp_lastOutput, mem_ofPrefixRelation, h.mem_iff]
    simp only [holds_prefixRelation]

end OfRelation

/-! ## Scott continuity and finite witnesses -/

/-- **The image of an ideal under a monotone family**: `{q | ∃ p ∈ I. q ≤ f(p, z)}`. -/
theorem exists_imageIdeal {P Q : OmegaCat ρ} (f : P.carrier ⊗ Z ⟶ Q.carrier)
    (hf : IsMonotoneOver f) (I : T ⟶ (Ideal.obj P).carrier) (z : T ⟶ Z) :
    ∃ J : T ⟶ (Ideal.obj Q).carrier, ∀ ⦃S : C⦄ (e : S ⟶ T) (q : S ⟶ Q.carrier),
      Ideal.Mem Q q (e ≫ J) ↔ Locally S fun V d => ∃ p : V ⟶ P.carrier,
        Ideal.Mem P p (d ≫ e ≫ I) ∧ Q.relates (d ≫ q) (lift p (d ≫ e ≫ z) ≫ f) := by
  let F : Subobject (Q.carrier ⊗ T) := existsOn P.carrier
    (pull (lift (fst _ _) (snd _ _ ≫ snd _ _ ≫ I)) (Ideal.family P) ⊓
      pull (lift (snd _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ snd _ _ ≫ z) ≫ f)) Q.matrix)
  have hF : ∀ {S : C} (e : S ⟶ T) (q : S ⟶ Q.carrier), Family.Holds F q e ↔
      Locally S fun V d => ∃ p : V ⟶ P.carrier,
        Ideal.Mem P p (d ≫ e ≫ I) ∧ Q.relates (d ≫ q) (lift p (d ≫ e ≫ z) ≫ f) := by
    intro S e q
    refine (holds_existsOn ..).trans ?_
    have c : ∀ {V : C} (d : V ⟶ S) (p : V ⟶ P.carrier),
        (pull (lift (fst _ _) (snd _ _ ≫ snd _ _ ≫ I)) (Ideal.family P) ⊓
          pull (lift (snd _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ snd _ _ ≫ z) ≫ f))
            Q.matrix).Factors (lift p (d ≫ lift q e)) ↔
        (Ideal.Mem P p (d ≫ e ≫ I) ∧ Q.relates (d ≫ q) (lift p (d ≫ e ≫ z) ≫ f)) :=
      fun d p => by
        rw [holds_inf, holds_pull, holds_pull]
        simp only [comp_lift, comp_lift_assoc, lift_fst, lift_snd_assoc, Category.assoc]
    exact ⟨fun h => h.map fun V d ⟨p, k⟩ => ⟨p, (c d p).mp k⟩,
      fun h => h.map fun V d ⟨p, k⟩ => ⟨p, (c d p).mpr k⟩⟩
  have hI : Ideal.IsIdeal Q F := by
    refine ⟨fun {S} e a c hac hc => ?_, fun {S} e => ?_, fun {S} e a c ha hc => ?_⟩
    · rw [hF] at hc ⊢
      exact hc.map fun V d ⟨p, hp, k⟩ => ⟨p, hp, Q.trans (Q.reindex d hac) k⟩
    · refine (Ideal.inhabited P (e ≫ I)).map fun V d ⟨p, hp⟩ =>
        ⟨lift p (d ≫ e ≫ z) ≫ f, (hF _ _).mpr (Locally.here ⟨p, ?_, ?_⟩)⟩
      · rwa [Category.id_comp, Category.assoc]
      · rw [Category.id_comp, Category.id_comp, Category.assoc]
        exact Q.refl _
    · refine ((hF _ _).mp ha).bind fun V d ⟨p, hp, k⟩ => ?_
      have hc' : Family.Holds F (d ≫ c) (d ≫ e) := by
        have := holds_precomp hc d
        rwa [comp_lift] at this
      refine ((hF _ _).mp hc').bind fun V' d' ⟨p', hp', k'⟩ => ?_
      have hp₁ : Ideal.Mem P (d' ≫ p) (d' ≫ (d ≫ e) ≫ I) := by
        rw [Category.assoc]
        exact Ideal.mem_reindex P hp d'
      refine (Ideal.directed P hp₁ hp').map fun U c' ⟨x, hx, l, l'⟩ =>
        ⟨lift x (c' ≫ d' ≫ d ≫ e ≫ z) ≫ f, (hF _ _).mpr (Locally.here ⟨x, ?_, ?_⟩), ?_, ?_⟩
      · simpa only [Category.id_comp, Category.assoc] using hx
      · simp only [Category.id_comp, Category.assoc]
        exact Q.refl _
      · have k₁ := Q.reindex (c' ≫ d') k
        rw [← Category.assoc _ _ f, comp_lift] at k₁
        simp only [Category.assoc] at k₁ ⊢
        exact Q.trans k₁ (hf _ _ _ l)
      · have k₁ := Q.reindex c' k'
        rw [← Category.assoc _ _ f, comp_lift] at k₁
        simp only [Category.assoc] at k₁ ⊢
        exact Q.trans k₁ (hf _ _ _ l')
  exact ⟨Ideal.encode Q F hI, fun S e q => (Ideal.mem_encode Q F hI q e).trans (hF e q)⟩

/-- The image of an ideal of prefixes under the prefix maps of a monotone causal map. -/
theorem exists_outputsIdeal {P Q : OmegaCat ρ} (B : Causal Z 𝒩 P Q)
    (h : ∀ ⦃T : C⦄ (w w' : T ⟶ 𝒩.Prefix P) (z : T ⟶ Z), (𝒩.prefixOrder P).relates w w' →
      (𝒩.prefixOrder Q).relates (outputs B w z) (outputs B w' z))
    (I : T ⟶ (Ideal.obj (𝒩.prefixOrder P)).carrier) (z : T ⟶ Z) :
    ∃ J : T ⟶ (Ideal.obj (𝒩.prefixOrder Q)).carrier, ∀ ⦃S : C⦄ (e : S ⟶ T) (q : S ⟶ 𝒩.Prefix Q),
      Ideal.Mem (𝒩.prefixOrder Q) q (e ≫ J) ↔ Locally S fun V d => ∃ w : V ⟶ 𝒩.Prefix P,
        Ideal.Mem (𝒩.prefixOrder P) w (d ≫ e ≫ I) ∧
          (𝒩.prefixOrder Q).relates (d ≫ q) (outputs B w (d ≫ e ≫ z)) := by
  have e₁ : ∀ {V : C} (w : V ⟶ 𝒩.Prefix P) (y : V ⟶ Z),
      lift w y ≫ outputs B (fst (𝒩.Prefix P) Z) (snd _ _) = outputs B w y := fun w y => by
    rw [comp_outputs, lift_fst, lift_snd]
  obtain ⟨J, hJ⟩ := exists_imageIdeal (P := 𝒩.prefixOrder P) (Q := 𝒩.prefixOrder Q)
    (outputs B (fst (𝒩.Prefix P) Z) (snd _ _)) (fun V w w' y hw =>
      (iff_of_eq (congrArg₂ (𝒩.prefixOrder Q).relates (e₁ w y) (e₁ w' y))).mpr (h w w' y hw)) I z
  refine ⟨J, fun S e q => (hJ e q).trans ⟨fun k => k.map fun V d ⟨w, hw, l⟩ => ⟨w, hw, ?_⟩,
    fun k => k.map fun V d ⟨w, hw, l⟩ => ⟨w, hw, ?_⟩⟩⟩
  · exact (iff_of_eq (congrArg ((𝒩.prefixOrder Q).relates _) (e₁ w _))).mp l
  · exact (iff_of_eq (congrArg ((𝒩.prefixOrder Q).relates _) (e₁ w _))).mpr l

/-- Scott continuity carries a supremum to the supremum of the image. -/
theorem HasScottPrefixes.isIdealSup {B : Causal Z 𝒩 (Ideal.obj K) (Ideal.obj L)}
    (h : HasScottPrefixes B) {I : T ⟶ (Ideal.obj (𝒩.prefixOrder (Ideal.obj K))).carrier}
    {s : T ⟶ 𝒩.Prefix (Ideal.obj K)} (hs : IsIdealSup _ I s) (z : T ⟶ Z)
    {J : T ⟶ (Ideal.obj (𝒩.prefixOrder (Ideal.obj L))).carrier}
    (hJ : ∀ ⦃S : C⦄ (e : S ⟶ T) (q : S ⟶ 𝒩.Prefix (Ideal.obj L)),
      Ideal.Mem (𝒩.prefixOrder (Ideal.obj L)) q (e ≫ J) ↔ Locally S fun V d =>
        ∃ w : V ⟶ 𝒩.Prefix (Ideal.obj K),
          Ideal.Mem (𝒩.prefixOrder (Ideal.obj K)) w (d ≫ e ≫ I) ∧
            (𝒩.prefixOrder (Ideal.obj L)).relates (d ≫ q) (outputs B w (d ≫ e ≫ z))) :
    IsIdealSup (𝒩.prefixOrder (Ideal.obj L)) J (outputs B s z) := fun S e v => by
  have k := h I s z hs e v
  rw [← comp_outputs] at k
  refine k.trans ⟨fun k V d q hq => ?_, fun k V d w hw => k d _ ?_⟩
  · rw [← Category.assoc, hJ] at hq
    obtain ⟨U, c, hc, w, hw, l⟩ := hq
    have := hc
    refine (𝒩.prefixOrder (Ideal.obj L)).reflect c ((𝒩.prefixOrder (Ideal.obj L)).trans l ?_)
    have k' := k (c ≫ d) w (by simpa only [Category.assoc] using hw)
    simpa only [Category.assoc] using k'
  · have k := (hJ (d ≫ e) (outputs B w (d ≫ e ≫ z))).mpr (Locally.here ⟨w, by
      simpa only [Category.id_comp, Category.assoc] using hw, by
      rw [Category.id_comp, Category.id_comp, Category.assoc]
      exact (𝒩.prefixOrder _).refl _⟩)
    rwa [Category.assoc] at k

section Scott

variable (hb : ∀ ⦃T : C⦄ (a : T ⟶ K.carrier), K.relates (toUnit T ≫ b₀) a)

/-- The ideal of the prefixes below some finite `ĝ ≤ w`. -/
def finiteIdeal (w : T ⟶ 𝒩.Prefix (Ideal.obj K)) :
    T ⟶ (Ideal.obj (𝒩.prefixOrder (Ideal.obj K))).carrier :=
  (w ≫ prefixIdeal hb) ≫ (Ideal.completionFunctor.map (𝒩.mapPrefix (Ideal.yoneda K))).arrow

theorem mem_finiteIdeal (w : T ⟶ 𝒩.Prefix (Ideal.obj K)) (e : S ⟶ T)
    (v : S ⟶ 𝒩.Prefix (Ideal.obj K)) :
    Ideal.Mem (𝒩.prefixOrder (Ideal.obj K)) v (e ≫ finiteIdeal hb w) ↔ Locally S fun V d =>
      ∃ g : V ⟶ 𝒩.Prefix K, (𝒩.prefixOrder (Ideal.obj K)).relates (finitePrefix g) (d ≫ e ≫ w) ∧
        (𝒩.prefixOrder (Ideal.obj K)).relates (d ≫ v) (finitePrefix g) := by
  rw [finiteIdeal, ← Category.assoc, Ideal.mem_lowerImage]
  refine ⟨fun h => h.map fun V d ⟨g, hg, k⟩ => ⟨g, ?_, k⟩,
    fun h => h.map fun V d ⟨g, hg, k⟩ => ⟨g, ?_, k⟩⟩
  · rw [finitePrefix_iff_mem hb]
    simpa only [Category.assoc] using hg
  · rw [finitePrefix_iff_mem hb] at hg
    simpa only [Category.assoc] using hg

/-- **Every prefix is the supremum of the finite prefixes below it.** -/
theorem isIdealSup_finiteIdeal (w : T ⟶ 𝒩.Prefix (Ideal.obj K)) :
    IsIdealSup (𝒩.prefixOrder (Ideal.obj K)) (finiteIdeal hb w) w := fun S e v => by
  constructor
  · intro h V d u hu
    rw [← Category.assoc, mem_finiteIdeal] at hu
    obtain ⟨U, c, hc, g, hg, k⟩ := hu
    have := hc
    refine (𝒩.prefixOrder (Ideal.obj K)).reflect c
      ((𝒩.prefixOrder (Ideal.obj K)).trans k ((𝒩.prefixOrder (Ideal.obj K)).trans hg ?_))
    have k' := (𝒩.prefixOrder (Ideal.obj K)).reindex (c ≫ d) h
    simpa only [Category.assoc] using k'
  · intro h
    rw [prefix_relates_iff hb]
    intro V d g hg
    refine h d (finitePrefix g) ?_
    rw [← Category.assoc, mem_finiteIdeal]
    refine Locally.here ⟨g, ?_, ?_⟩
    · rwa [Category.id_comp, Category.assoc]
    · rw [Category.id_comp]
      exact (𝒩.prefixOrder _).refl _

include hb in
/-- **Scott-continuous prefix maps are finitary.** The witnesses come from the causal map of the
relation `b ∈ B(ĝ)_n`, which bounds `B` on the finite prefixes and hence everywhere. -/
theorem HasScottPrefixes.isFinitary {B : Causal Z 𝒩 (Ideal.obj K) (Ideal.obj L)}
    (h : HasScottPrefixes B) : IsFinitary B := by
  have mono : ∀ ⦃T : C⦄ (w w' : T ⟶ 𝒩.Prefix (Ideal.obj K)) (z : T ⟶ Z),
      (𝒩.prefixOrder (Ideal.obj K)).relates w w' →
        (Ideal.obj L).relates (lastOutput B w z) (lastOutput B w' z) := fun T w w' z hw =>
    lastOf_relates (h.mono z hw)
  refine ⟨mono, fun T w z b hbw => ?_⟩
  let hm := prefixRelation_isPrefixRelation mono
  let B' := ofPrefixRelation hb hm
  have hB' := ofPrefixRelation_isFinitary hb hm
  have fin : ∀ {S : C} (g : S ⟶ 𝒩.Prefix K) (y : S ⟶ Z),
      lastOutput B (finitePrefix g) y = lastOutput B' (finitePrefix g) y := fun g y =>
    Ideal.ext L fun V e a => by
      rw [comp_lastOutput, comp_lastOutput, ← Category.assoc, mem_ofPrefixRelation_finite,
        holds_prefixRelation]
  have fin' : ∀ {S : C} (g : S ⟶ 𝒩.Prefix K) (y : S ⟶ Z),
      outputs B (finitePrefix g) y = outputs B' (finitePrefix g) y := fun g y => by
    refine prefix_ext (by rw [outputs_len, outputs_len]) fun V e i _ => ?_
    have t := (takes_cutPrefix (e ≫ g) i).map (Ideal.yoneda K)
    have t' := takes_cutPrefix ((e ≫ g) ≫ 𝒩.mapPrefixArrow (Ideal.yoneda K)) i
    rw [show ((e ≫ g) ≫ 𝒩.mapPrefixArrow (Ideal.yoneda K)) ≫ 𝒩.len (Ideal.obj K) =
      (e ≫ g) ≫ 𝒩.len K from finitePrefix_len _] at t'
    rw [comp_outputs, comp_outputs, entry_outputs_cut, entry_outputs_cut, finitePrefix,
      ← Category.assoc, t'.unique t]
    exact fin _ _
  have hle : (𝒩.prefixOrder (Ideal.obj L)).relates (outputs B w z) (outputs B' w z) := by
    have k := (h _ w z (isIdealSup_finiteIdeal hb w) (𝟙 T) (outputs B' w z)).mpr
      fun V d u hu => by
        rw [Category.id_comp] at hu ⊢
        rw [mem_finiteIdeal] at hu
        obtain ⟨U, c, hc, g, hg, k⟩ := hu
        have := hc
        refine (𝒩.prefixOrder (Ideal.obj L)).reflect c ?_
        rw [comp_outputs, comp_outputs, comp_outputs]
        refine (𝒩.prefixOrder (Ideal.obj L)).trans (h.mono _ k) ?_
        rw [fin']
        exact outputs_relates hB'.mono hg _
    rwa [Category.id_comp, Category.id_comp] at k
  refine (hB'.witness w z b (mem_of_relates (lastOf_relates hle) hbw)).map
    fun S e ⟨g, hg, k⟩ => ⟨g, hg, ?_⟩
  rwa [fin]

theorem IsIdealSup.comp {P : OmegaCat ρ} {I : T ⟶ (Ideal.obj P).carrier} {s : T ⟶ P.carrier}
    (h : IsIdealSup P I s) (e : S ⟶ T) : IsIdealSup P (e ≫ I) (e ≫ s) := fun V d v => by
  have k := h (d ≫ e) v
  simpa only [Category.assoc] using k

include hb in
private theorem IsFinitary.sup_le (sep : K.IsSeparated)
    {B : Causal Z 𝒩 (Ideal.obj K) (Ideal.obj L)} (h : IsFinitary B)
    {I : T ⟶ (Ideal.obj (𝒩.prefixOrder (Ideal.obj K))).carrier} {s : T ⟶ 𝒩.Prefix (Ideal.obj K)}
    (hs : IsIdealSup _ I s) (z : T ⟶ Z) (v : T ⟶ 𝒩.Prefix (Ideal.obj L))
    (k : ∀ ⦃V : C⦄ (d : V ⟶ T) (w : V ⟶ 𝒩.Prefix (Ideal.obj K)),
      Ideal.Mem (𝒩.prefixOrder (Ideal.obj K)) w (d ≫ I) →
        (𝒩.prefixOrder (Ideal.obj L)).relates (outputs B w (d ≫ z)) (d ≫ v)) :
    (𝒩.prefixOrder (Ideal.obj L)).relates (outputs B s z) v := by
  refine (𝒩.prefixOrder_relates _ _ _).mpr ⟨?_, fun V d i => ?_⟩
  · obtain ⟨S, e, he, w, hw⟩ := Ideal.inhabited _ I
    have := he
    refine (cancel_epi e).mp ?_
    have k₁ := ((𝒩.prefixOrder_relates _ _ _).mp (k e w hw)).1
    have k₂ := ((𝒩.prefixOrder_relates _ _ _).mp (hs.le e w hw)).1
    rw [outputs_len, k₂, Category.assoc, Category.assoc] at k₁
    rw [outputs_len, k₁]
  · rw [comp_outputs, entry_outputs_cut]
    refine (Ideal.relates_iff ..).mpr fun U c b hbU => ?_
    rw [comp_lastOutput] at hbU
    obtain ⟨U₁, x, hx, g, hg, hb₁⟩ := h.witness _ _ _ hbU
    have t := ((takes_cutPrefix (d ≫ s) i).comp c).comp x
    obtain ⟨g', tg, hl, hg'⟩ := exists_extend_below t hg
    have hs' := hs.comp (x ≫ c ≫ d)
    simp only [Category.assoc] at hs' hg'
    obtain ⟨U₂, y, hy, w, hw, hgw⟩ := (finitePrefix_le_sup hb sep hs' g').mp hg'
    have := hx
    have := hy
    refine Ideal.mem_reflect L x (Ideal.mem_reflect L y ?_)
    have k₁ := k (y ≫ x ≫ c ≫ d) w (by simpa only [Category.assoc] using hw)
    -- the chain of inequalities at the entry `len g`
    have h₁ : Ideal.Mem L (y ≫ x ≫ b) (entry (outputs B (finitePrefix (y ≫ g'))
        ((y ≫ x ≫ c ≫ d) ≫ z)) (y ≫ g ≫ 𝒩.len K)) := by
      have ty := (tg.comp y).map (Ideal.yoneda K)
      rw [entry_outputs ty]
      have k₂ := Ideal.mem_reindex L hb₁ y
      rw [comp_lastOutput] at k₂
      simpa only [Category.assoc] using k₂
    have h₂ := ((𝒩.prefixOrder_relates _ _ _).mp ((𝒩.prefixOrder _).trans
      (outputs_relates h.mono hgw ((y ≫ x ≫ c ≫ d) ≫ z)) k₁)).2 (𝟙 U₂) (y ≫ g ≫ 𝒩.len K)
    rw [Category.id_comp, Category.id_comp] at h₂
    have h₃ : (Ideal.obj L).relates (entry ((y ≫ x ≫ c ≫ d) ≫ v) (y ≫ g ≫ 𝒩.len K))
        (entry ((y ≫ x ≫ c ≫ d) ≫ v) (y ≫ x ≫ c ≫ i)) := by
      refine entry_mono _ (𝒩.le_precomp ?_ y)
      rw [hl]
      exact 𝒩.le_precomp (𝒩.le_precomp (𝒩.min_le_left ρ _ _) c) x
    have k₃ := mem_of_relates h₃ (mem_of_relates h₂ h₁)
    rw [comp_entry, comp_entry, comp_entry]
    simpa only [Category.assoc] using k₃

include hb in
/-- **Finitary causal maps have Scott-continuous prefix maps**: a finite witness for an entry of
the output extends below the supremum, hence lies below a member of the ideal. -/
theorem IsFinitary.hasScottPrefixes (sep : K.IsSeparated)
    {B : Causal Z 𝒩 (Ideal.obj K) (Ideal.obj L)} (h : IsFinitary B) : HasScottPrefixes B := by
  intro T I s z hs S e v
  constructor
  · intro k V d w hw
    have k' : (𝒩.prefixOrder (Ideal.obj L)).relates (outputs B (d ≫ e ≫ s) (d ≫ e ≫ z))
        (d ≫ v) := (iff_of_eq (congrArg ((𝒩.prefixOrder (Ideal.obj L)).relates · (d ≫ v))
          (comp_outputs d (e ≫ s) (e ≫ z)))).mp ((𝒩.prefixOrder (Ideal.obj L)).reindex d k)
    refine (𝒩.prefixOrder (Ideal.obj L)).trans (outputs_relates h.mono ?_ _) k'
    exact (hs.comp e).le d w hw
  · intro k
    exact h.sup_le hb sep (hs.comp e) (e ≫ z) v k

/-- **The two conditions are equivalent.** -/
theorem hasScottPrefixes_iff (hb : ∀ ⦃T : C⦄ (a : T ⟶ K.carrier), K.relates (toUnit T ≫ b₀) a)
    (sep : K.IsSeparated) {B : Causal Z 𝒩 (Ideal.obj K) (Ideal.obj L)} :
    HasScottPrefixes B ↔ IsFinitary B :=
  ⟨fun h => h.isFinitary hb, fun h => h.hasScottPrefixes hb sep⟩

variable (Z L) in
/-- **The causal maps with Scott-continuous prefix maps are the relations** which are upper in the
finite prefix, have ideals as rows and persist under extension. -/
def finitaryEquiv (hb : ∀ ⦃T : C⦄ (a : T ⟶ K.carrier), K.relates (toUnit T ≫ b₀) a)
    (sep : K.IsSeparated) :
    {B : Causal Z 𝒩 (Ideal.obj K) (Ideal.obj L) // HasScottPrefixes B} ≃
      {m : Subobject (L.carrier ⊗ (𝒩.Prefix K ⊗ Z)) // IsPrefixRelation m} where
  toFun B := ⟨prefixRelation B.val,
    prefixRelation_isPrefixRelation (B.property.isFinitary hb).mono⟩
  invFun m := ⟨ofPrefixRelation hb m.property,
    (ofPrefixRelation_isFinitary hb m.property).hasScottPrefixes hb sep⟩
  left_inv B := Subtype.ext ((B.property.isFinitary hb).eq_ofPrefixRelation hb)
  right_inv m := Subtype.ext (prefixRelation_ofPrefixRelation hb m.property)

/-- **Uniqueness**: Scott-continuous prefix maps are determined by the last outputs on finite
prefixes. -/
theorem HasScottPrefixes.ext {B B' : Causal Z 𝒩 (Ideal.obj K) (Ideal.obj L)}
    (hb : ∀ ⦃T : C⦄ (a : T ⟶ K.carrier), K.relates (toUnit T ≫ b₀) a) (h : HasScottPrefixes B)
    (h' : HasScottPrefixes B') (k : ∀ ⦃T : C⦄ (g : T ⟶ 𝒩.Prefix K) (z : T ⟶ Z),
      lastOutput B (finitePrefix g) z = lastOutput B' (finitePrefix g) z) : B = B' :=
  causal_ext fun T w z => Ideal.ext L fun S e b => by
    rw [comp_lastOutput, comp_lastOutput, (h.isFinitary hb).mem_iff, (h'.isFinitary hb).mem_iff]
    simp only [k]

/-! ### The test for a whole output prefix -/

include hb in
/-- **`B_n(w) = ⋁ {B_n(ĝ) | ĝ ≤ w}`.** -/
theorem HasScottPrefixes.outputs_isSup {B : Causal Z 𝒩 (Ideal.obj K) (Ideal.obj L)}
    (h : HasScottPrefixes B) (w : T ⟶ 𝒩.Prefix (Ideal.obj K)) (z : T ⟶ Z)
    (v : T ⟶ 𝒩.Prefix (Ideal.obj L)) :
    (𝒩.prefixOrder (Ideal.obj L)).relates (outputs B w z) v ↔
      ∀ ⦃S : C⦄ (e : S ⟶ T) (g : S ⟶ 𝒩.Prefix K),
        (𝒩.prefixOrder (Ideal.obj K)).relates (finitePrefix g) (e ≫ w) →
          (𝒩.prefixOrder (Ideal.obj L)).relates (outputs B (finitePrefix g) (e ≫ z)) (e ≫ v) := by
  have k := h _ w z (isIdealSup_finiteIdeal hb w) (𝟙 T) v
  rw [Category.id_comp, Category.id_comp] at k
  refine k.trans ⟨fun k S e g hg => k e _ ?_, fun k V d u hu => ?_⟩
  · rw [Category.id_comp, mem_finiteIdeal]
    refine Locally.here ⟨g, by rwa [Category.id_comp], ?_⟩
    rw [Category.id_comp]
    exact (𝒩.prefixOrder _).refl _
  · rw [Category.id_comp, mem_finiteIdeal] at hu
    obtain ⟨U, c, hc, g, hg, l⟩ := hu
    have := hc
    refine (𝒩.prefixOrder (Ideal.obj L)).reflect c ?_
    rw [comp_outputs, ← Category.assoc]
    refine (𝒩.prefixOrder (Ideal.obj L)).trans (h.mono _ l) ?_
    have k₁ := k (c ≫ d) g (by rwa [Category.assoc])
    rwa [Category.assoc c d v] at k₁

include hb in
/-- **The test for a whole output prefix**: `ĥ ≤ B_n(w) ⇔ ∃ g. ĝ ≤ w ∧ ĥ ≤ B_n(ĝ)`. -/
theorem HasScottPrefixes.finite_le_outputs {B : Causal Z 𝒩 (Ideal.obj K) (Ideal.obj L)}
    {c₀ : 𝟙_ C ⟶ L.carrier} (hc : ∀ ⦃T : C⦄ (a : T ⟶ L.carrier), L.relates (toUnit T ≫ c₀) a)
    (sepL : L.IsSeparated) (h : HasScottPrefixes B) (w : T ⟶ 𝒩.Prefix (Ideal.obj K))
    (z : T ⟶ Z) (q : T ⟶ 𝒩.Prefix L) :
    (𝒩.prefixOrder (Ideal.obj L)).relates (finitePrefix q) (outputs B w z) ↔
      Locally T fun S e => ∃ g : S ⟶ 𝒩.Prefix K,
        (𝒩.prefixOrder (Ideal.obj K)).relates (finitePrefix g) (e ≫ w) ∧
          (𝒩.prefixOrder (Ideal.obj L)).relates (finitePrefix (e ≫ q))
            (outputs B (finitePrefix g) (e ≫ z)) := by
  constructor
  · intro hq
    obtain ⟨J, hJ⟩ := exists_outputsIdeal B (fun _ _ _ z hw => h.mono z hw) (finiteIdeal hb w) z
    have hs := h.isIdealSup (isIdealSup_finiteIdeal hb w) z hJ
    refine ((finitePrefix_le_sup hc sepL hs q).mp hq).bind fun S e ⟨v, hv, hqv⟩ => ?_
    rw [hJ] at hv
    refine hv.bind fun V d ⟨u, hu, hvu⟩ => ?_
    rw [← Category.assoc, mem_finiteIdeal] at hu
    refine hu.map fun U c ⟨g, hg, hug⟩ => ⟨g, by simpa only [Category.assoc] using hg, ?_⟩
    have k₁ := (𝒩.prefixOrder (Ideal.obj L)).reindex (c ≫ d) hqv
    have k₂ := (𝒩.prefixOrder (Ideal.obj L)).reindex c hvu
    have k₃ := h.mono (((c ≫ d) ≫ e) ≫ z) hug
    have e₁ : c ≫ outputs B u (d ≫ e ≫ z) = outputs B (c ≫ u) (((c ≫ d) ≫ e) ≫ z) := by
      rw [comp_outputs]
      simp only [Category.assoc]
    have k₂' := (iff_of_eq (congrArg ((𝒩.prefixOrder (Ideal.obj L)).relates (c ≫ d ≫ v)) e₁)).mp k₂
    have e₂ : (c ≫ d) ≫ finitePrefix (e ≫ q) = finitePrefix (((c ≫ d) ≫ e) ≫ q) := by
      simp only [finitePrefix, Category.assoc]
    have k₁' := (iff_of_eq (congrArg₂ (𝒩.prefixOrder (Ideal.obj L)).relates e₂
      (Category.assoc c d v))).mp k₁
    exact (𝒩.prefixOrder (Ideal.obj L)).trans k₁' ((𝒩.prefixOrder (Ideal.obj L)).trans k₂' k₃)
  · rintro ⟨S, e, he, g, hg, k⟩
    have := he
    refine (𝒩.prefixOrder (Ideal.obj L)).reflect e ?_
    rw [comp_outputs, ← Category.assoc]
    exact (𝒩.prefixOrder (Ideal.obj L)).trans k (h.mono _ hg)

/-! ### Identities, composites and substitution -/

theorem HasScottPrefixes.id : HasScottPrefixes (𝟙 (historyDiagram Z 𝒩 (Ideal.obj K))) :=
  fun T I s z hs S e v => by
    rw [outputs_id]
    simp only [outputs_id]
    exact hs e v

theorem HasScottPrefixes.comp {A : Causal Z 𝒩 (Ideal.obj K) (Ideal.obj L)}
    {B : Causal Z 𝒩 (Ideal.obj L) (Ideal.obj M)} (hA : HasScottPrefixes A)
    (hB : HasScottPrefixes B) : HasScottPrefixes (A ≫ B) := fun T I s z hs S e v => by
  obtain ⟨J, hJ⟩ := exists_outputsIdeal A (fun _ _ _ z hw => hA.mono z hw) I z
  have k := hB J (outputs A s z) z (hA.isIdealSup hs z hJ) e v
  rw [comp_outputs] at k
  rw [outputs_comp]
  refine k.trans ⟨fun k V d w hw => ?_, fun k V d q hq => ?_⟩
  · rw [outputs_comp]
    refine k d _ ?_
    have k' := (hJ (d ≫ e) (outputs A w (d ≫ e ≫ z))).mpr (Locally.here ⟨w, by
      simpa only [Category.id_comp, Category.assoc] using hw, by
      rw [Category.id_comp, Category.id_comp, Category.assoc]
      exact (𝒩.prefixOrder _).refl _⟩)
    rwa [Category.assoc] at k'
  · have hq' : Ideal.Mem (𝒩.prefixOrder (Ideal.obj L)) q ((d ≫ e) ≫ J) := by
      rwa [Category.assoc]
    obtain ⟨U, c, hc, w, hw, l⟩ := (hJ _ _).mp hq'
    have := hc
    refine (𝒩.prefixOrder (Ideal.obj M)).reflect c ?_
    rw [comp_outputs]
    refine (𝒩.prefixOrder (Ideal.obj M)).trans (hB.mono _ l) ?_
    have k' := k (c ≫ d) w (by simpa only [Category.assoc] using hw)
    rw [outputs_comp] at k'
    simpa only [Category.assoc] using k'

theorem HasScottPrefixes.reparam {B : Causal Z 𝒩 (Ideal.obj K) (Ideal.obj L)}
    (h : HasScottPrefixes B) (f : Z' ⟶ Z) : HasScottPrefixes (InverseDiagram.reparam f B) :=
  fun T I s z hs S e v => by
    simp only [outputs_reparam, Category.assoc]
    exact h I s (z ≫ f) hs e v

end Scott

end InverseDiagram

end EffectiveDomainTheory
