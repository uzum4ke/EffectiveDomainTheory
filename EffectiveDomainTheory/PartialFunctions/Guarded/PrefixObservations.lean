import EffectiveDomainTheory.PartialFunctions.Guarded.AdmittedPrefixes
import EffectiveDomainTheory.PartialFunctions.Guarded.IdealObservations

/-!
# The observations of the semantic prefix domain (Lemma 36.8)

Let `K` be a pointed poset with an enumeration and decidable order, and `X = F K` the domain of all
ideals of `K`. The stage `C_n X` is the part of length `n` of the poset `Σ_n C_n (Idl K)`.

* `NumeralObject.prefixObservations`: the family over `N` of the observations carried over from
  `F (C_n K)` along `C_n (Idl K) ≅ Idl (C_n K)`. An upper predicate `U` belongs to it at `n` when
  its part of length `n` is an observation of the ideals of prefixes.
* `NumeralObject.coordinateObservations`: the family over `N` of the predicates which on `C_n X`
  are inverse images `x ↦ v(x_i)` of an observation `v` of `X` under a coordinate projection.

The first family is an observation structure (`prefixObservations_isObservation`), and it contains
every coordinate test (`coordinateTest_carried`): testing `b` at coordinate `i` is the principal
test at `e_i b`. That the coordinate tests generate it is
`NumeralObject.closure_coordinateObservations` in the module `CoordinateGeneration`.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality IndexedLogic InternalLogic AbstractBasis

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}
variable {S T Γ J : C}

namespace NumeralObject

variable {𝒩 : NumeralObject C}

/-! ## Parts of upper predicates -/

section Parts

variable (𝒩) (X : OmegaCat ρ)

/-- Upper predicates on the prefixes in `X`. -/
abbrev PrefixUpper : C := (Upper.obj (𝒩.prefixOrder X)).carrier

/-- `len w = n`, in the variables `w` and `(U, n)`. -/
def hasLength : Subobject (𝒩.Prefix X ⊗ (𝒩.PrefixUpper X ⊗ 𝒩.N)) :=
  pull (lift (fst _ _ ≫ 𝒩.len X) (snd _ _ ≫ snd _ _)) (graph (𝟙 𝒩.N))

variable {𝒩 X}

theorem holds_hasLength (w : T ⟶ 𝒩.Prefix X) (U : T ⟶ 𝒩.PrefixUpper X) (n : T ⟶ 𝒩.N) :
    (𝒩.hasLength X).Factors (lift w (lift U n)) ↔ w ≫ 𝒩.len X = n := by
  rw [hasLength, holds_pull, comp_lift, factors_graph_id, lift_fst_assoc, lift_snd_assoc, lift_snd]

theorem isDecidable_hasLength : Truth.IsDecidable ρ (𝒩.hasLength X) :=
  (𝒩.isDecidable_graph (ρ := ρ)).pull _

variable (𝒩 X) in
/-- `w ∈ U`, in the variables `w` and `(U, n)`. -/
def inUpper : Subobject (𝒩.Prefix X ⊗ (𝒩.PrefixUpper X ⊗ 𝒩.N)) :=
  pull (lift (fst _ _) (snd _ _ ≫ fst _ _)) (Upper.family (𝒩.prefixOrder X))

theorem holds_inUpper (w : T ⟶ 𝒩.Prefix X) (U : T ⟶ 𝒩.PrefixUpper X) (n : T ⟶ 𝒩.N) :
    (𝒩.inUpper X).Factors (lift w (lift U n)) ↔ Upper.Mem (𝒩.prefixOrder X) w U := by
  rw [inUpper, holds_pull, comp_lift, lift_fst, lift_snd_assoc, lift_fst]

theorem split (z : T ⟶ 𝒩.PrefixUpper X ⊗ 𝒩.N) :
    ∃ (U : T ⟶ 𝒩.PrefixUpper X) (n : T ⟶ 𝒩.N), z = lift U n :=
  ⟨z ≫ fst (𝒩.PrefixUpper X) 𝒩.N, z ≫ snd (𝒩.PrefixUpper X) 𝒩.N, 
    (CartesianMonoidalCategory.lift_comp_fst_snd z).symm⟩

theorem len_eq_of_le {w w' : T ⟶ 𝒩.Prefix X} (h : (𝒩.prefixOrder X).relates w w') :
    w ≫ 𝒩.len X = w' ≫ 𝒩.len X := ((𝒩.prefixOrder_relates X _ _).mp h).1

variable (𝒩 X) in
/-- The part `{w ∈ U | len w = n}` of length `n`. -/
def atLength : 𝒩.PrefixUpper X ⊗ 𝒩.N ⟶ 𝒩.PrefixUpper X :=
  Upper.encode (𝒩.prefixOrder X) (𝒩.hasLength X ⊓ 𝒩.inUpper X) (by
    intro T j a b h hb
    obtain ⟨U, n, rfl⟩ := split j
    refine (holds_inf ..).mpr ?_
    have hb := (holds_inf ..).mp hb
    refine ⟨(holds_hasLength ..).mpr ?_, (holds_inUpper ..).mpr ?_⟩
    · exact (len_eq_of_le h).symm.trans ((holds_hasLength ..).mp hb.1)
    · exact Upper.upper _ h ((holds_inUpper ..).mp hb.2))

theorem mem_atLength (w : S ⟶ 𝒩.Prefix X) (U : S ⟶ 𝒩.PrefixUpper X) (n : S ⟶ 𝒩.N) :
    Upper.Mem (𝒩.prefixOrder X) w (lift U n ≫ 𝒩.atLength X) ↔
      w ≫ 𝒩.len X = n ∧ Upper.Mem (𝒩.prefixOrder X) w U := by
  refine (Upper.mem_encode ..).trans ((holds_inf ..).trans ?_)
  exact and_congr (holds_hasLength ..) (holds_inUpper ..)

variable (𝒩 X) in
/-- The part `{w ∈ U | len w ≠ n}` of the other lengths. -/
def offLength : 𝒩.PrefixUpper X ⊗ 𝒩.N ⟶ 𝒩.PrefixUpper X :=
  Upper.encode (𝒩.prefixOrder X) (Truth.neg ρ (𝒩.hasLength X) ⊓ 𝒩.inUpper X) (by
    intro T j a b h hb
    obtain ⟨U, n, rfl⟩ := split j
    refine (holds_inf ..).mpr ?_
    have hb := (holds_inf ..).mp hb
    refine ⟨(Truth.holds_neg ..).mpr fun S e he => (Truth.holds_neg ..).mp hb.1 e ?_,
      (holds_inUpper ..).mpr (Upper.upper _ h ((holds_inUpper ..).mp hb.2))⟩
    rw [comp_lift, comp_lift] at he ⊢
    rw [holds_hasLength] at he ⊢
    exact (len_eq_of_le ((𝒩.prefixOrder X).reindex e h)).trans he)

theorem mem_offLength (w : S ⟶ 𝒩.Prefix X) (U : S ⟶ 𝒩.PrefixUpper X) (n : S ⟶ 𝒩.N) :
    Upper.Mem (𝒩.prefixOrder X) w (lift U n ≫ 𝒩.offLength X) ↔
      (∀ ⦃V : C⦄ (d : V ⟶ S), (d ≫ w) ≫ 𝒩.len X = d ≫ n → Truth.Degenerate ρ V) ∧
        Upper.Mem (𝒩.prefixOrder X) w U := by
  refine (Upper.mem_encode ..).trans ((holds_inf ..).trans (and_congr ?_ (holds_inUpper ..)))
  rw [Truth.holds_neg]
  refine forall_congr' fun V => forall_congr' fun d => imp_congr_left ?_
  rw [comp_lift, comp_lift, holds_hasLength]

variable (𝒩 X) in
/-- The predicate `{w | len w ≠ n ⇒ w ∈ U}`, which holds at length `n` and is `U` elsewhere. -/
def fillLength : 𝒩.PrefixUpper X ⊗ 𝒩.N ⟶ 𝒩.PrefixUpper X :=
  Upper.encode (𝒩.prefixOrder X)
    (implies ρ (Truth.neg ρ (𝒩.hasLength X)) (𝒩.inUpper X)) (by
    intro T j a b h hb
    obtain ⟨U, n, rfl⟩ := split j
    refine (holds_implies ..).mpr fun S e he => ?_
    have hb := (holds_implies ..).mp hb e (by
      refine (Truth.holds_neg ..).mpr fun V d hd => (Truth.holds_neg ..).mp he d ?_
      rw [← Category.assoc, comp_lift, comp_lift, holds_hasLength] at hd ⊢
      exact (len_eq_of_le ((𝒩.prefixOrder X).reindex (d ≫ e) h)).symm.trans hd)
    rw [comp_lift, comp_lift, holds_inUpper] at hb ⊢
    exact Upper.upper _ ((𝒩.prefixOrder X).reindex e h) hb)

theorem mem_fillLength (w : S ⟶ 𝒩.Prefix X) (U : S ⟶ 𝒩.PrefixUpper X) (n : S ⟶ 𝒩.N) :
    Upper.Mem (𝒩.prefixOrder X) w (lift U n ≫ 𝒩.fillLength X) ↔
      ∀ ⦃V : C⦄ (d : V ⟶ S),
        (∀ ⦃V' : C⦄ (c : V' ⟶ V), (c ≫ d ≫ w) ≫ 𝒩.len X = c ≫ d ≫ n → Truth.Degenerate ρ V') →
          Upper.Mem (𝒩.prefixOrder X) (d ≫ w) (d ≫ U) := by
  refine (Upper.mem_encode ..).trans ((holds_implies ..).trans ?_)
  refine forall_congr' fun V => forall_congr' fun d => ?_
  rw [comp_lift, comp_lift, holds_inUpper, Truth.holds_neg]
  refine imp_congr_left (forall_congr' fun V' => forall_congr' fun c => imp_congr_left ?_)
  rw [comp_lift, comp_lift, holds_hasLength]

variable (𝒩 X) in
/-- The inverse image `{w | w_i ∈ v}` under the coordinate projection at `i`. -/
def coordinateTest : 𝒩.N ⊗ (Upper.obj X).carrier ⟶ 𝒩.PrefixUpper X :=
  Upper.encode (𝒩.prefixOrder X)
    (pull (lift (entry (fst (𝒩.Prefix X) (𝒩.N ⊗ (Upper.obj X).carrier)) (snd _ _ ≫ fst _ _))
      (snd _ _ ≫ snd _ _)) (Upper.family X)) (by
    intro T j a b h hb
    rw [Family.Holds, holds_pull, comp_lift, comp_entry, lift_fst, lift_snd_assoc,
      lift_snd_assoc] at hb ⊢
    have k := ((𝒩.prefixOrder_relates X _ _).mp h).2 (𝟙 T) (j ≫ fst _ _)
    rw [Category.id_comp, Category.id_comp] at k
    exact Upper.upper X k hb)

/-- **`w` satisfies the test `v` at coordinate `i` when `w_i ∈ v`.** -/
theorem mem_coordinateTest (w : S ⟶ 𝒩.Prefix X) (i : S ⟶ 𝒩.N) (v : S ⟶ (Upper.obj X).carrier) :
    Upper.Mem (𝒩.prefixOrder X) w (lift i v ≫ 𝒩.coordinateTest X) ↔
      Upper.Mem X (entry w i) v := by
  refine (Upper.mem_encode ..).trans ?_
  rw [Family.Holds, holds_pull, comp_lift, comp_entry, lift_fst, lift_snd_assoc, lift_snd_assoc,
    lift_fst, lift_snd]

end Parts

/-- The test of an upper predicate on ideals at the principal ideals. -/
theorem factors_yonedaTest {B : OmegaCat ρ} (U : T ⟶ (Upper.obj (Ideal.obj B)).carrier)
    (g : S ⟶ B.carrier) (e : S ⟶ T) :
    (pull (lift (fst B.carrier T ≫ (Ideal.yoneda B).arrow) (snd _ _ ≫ U))
      (Upper.family (Ideal.obj B))).Factors (lift g e) ↔
        Upper.Mem (Ideal.obj B) (g ≫ (Ideal.yoneda B).arrow) (e ≫ U) := by
  rw [holds_pull, comp_lift, lift_fst_assoc, lift_snd_assoc]

/-! ## The two families of observations -/

section Families

variable {K : OmegaCat ρ} {b : 𝟙_ C ⟶ K.carrier}

variable (σ 𝒩 K) in
/-- **The coordinate observations.** At `n` they are the upper predicates `U` for which there are
`i` and an observation `v` of `F K` with `x ∈ U ⇔ x_i ∈ v`, for all `x` of length `n`. -/
def coordinateObservations : Subobject (𝒩.PrefixUpper (Ideal.obj K) ⊗ 𝒩.N) :=
  existsOn (𝒩.N ⊗ (Upper.obj (Ideal.obj K)).carrier)
    (pull (fst _ _ ≫ snd _ _) (idealObs σ K) ⊓
      pull (lift (snd _ _ ≫ 𝒩.atLength (Ideal.obj K))
        (lift (fst _ _ ≫ 𝒩.coordinateTest (Ideal.obj K)) (snd _ _ ≫ snd _ _) ≫
          𝒩.atLength (Ideal.obj K))) (graph (𝟙 _)))

theorem holds_coordinateObservations (U : T ⟶ 𝒩.PrefixUpper (Ideal.obj K)) (n : T ⟶ 𝒩.N) :
    Family.Holds (coordinateObservations σ 𝒩 K) U n ↔ Locally T fun S e =>
      ∃ (i : S ⟶ 𝒩.N) (v : S ⟶ (Upper.obj (Ideal.obj K)).carrier), (idealObs σ K).Factors v ∧
        lift (e ≫ U) (e ≫ n) ≫ 𝒩.atLength (Ideal.obj K) =
          lift (lift i v ≫ 𝒩.coordinateTest (Ideal.obj K)) (e ≫ n) ≫ 𝒩.atLength (Ideal.obj K) := by
  refine (holds_existsOn _ _).trans (iff_of_eq (congrArg (Locally T) ?_))
  funext S e
  refine propext ⟨fun ⟨z, hz⟩ => ⟨z ≫ fst _ _, z ≫ snd _ _, ?_⟩, fun ⟨i, v, hv, h⟩ =>
    ⟨lift i v, (holds_inf ..).mpr ⟨?_, ?_⟩⟩⟩
  · obtain ⟨h₁, h₂⟩ := (holds_inf ..).mp hz
    rw [holds_pull, lift_fst_assoc] at h₁
    rw [holds_pull, comp_lift, factors_graph_id, lift_snd_assoc, ← Category.assoc, comp_lift,
      comp_lift, lift_fst_assoc, lift_snd_assoc, lift_snd] at h₂
    refine ⟨h₁, h₂.trans ?_⟩
    rw [CartesianMonoidalCategory.lift_comp_fst_snd]
  · rwa [holds_pull, lift_fst_assoc, lift_snd]
  · rw [holds_pull, comp_lift, factors_graph_id, lift_snd_assoc, ← Category.assoc, comp_lift,
      comp_lift, lift_fst_assoc, lift_snd_assoc, lift_snd]
    exact h

variable (sep : K.IsSeparated)
  (hb : ∀ ⦃T : C⦄ (a : T ⟶ K.carrier), K.relates (toUnit T ≫ b) a)

/-- The part of length `n` of an upper predicate, read on the ideals of prefixes. -/
def carried : 𝒩.PrefixUpper (Ideal.obj K) ⊗ 𝒩.N ⟶
    (Upper.obj (Ideal.obj (𝒩.prefixOrder K))).carrier :=
  𝒩.atLength (Ideal.obj K) ≫ Upper.comap (prefixIdealsIso sep hb).inv

theorem mem_carried (I : S ⟶ (Ideal.obj (𝒩.prefixOrder K)).carrier)
    (U : S ⟶ 𝒩.PrefixUpper (Ideal.obj K)) (n : S ⟶ 𝒩.N) :
    Upper.Mem (Ideal.obj (𝒩.prefixOrder K)) I (lift U n ≫ carried sep hb) ↔
      I ≫ idealLen 𝒩 K = n ∧
        Upper.Mem (𝒩.prefixOrder (Ideal.obj K)) (I ≫ idealPrefix sep hb) U := by
  rw [carried, ← Category.assoc, Upper.mem_comap]
  refine (mem_atLength (I ≫ idealPrefix sep hb) U n).trans (and_congr_left' ?_)
  rw [Category.assoc, idealPrefix_len]

theorem mem_comp_carried (e : S ⟶ T) (I : S ⟶ (Ideal.obj (𝒩.prefixOrder K)).carrier)
    (U : T ⟶ 𝒩.PrefixUpper (Ideal.obj K)) (n : T ⟶ 𝒩.N) :
    Upper.Mem (Ideal.obj (𝒩.prefixOrder K)) I (e ≫ lift U n ≫ carried sep hb) ↔
      I ≫ idealLen 𝒩 K = e ≫ n ∧
        Upper.Mem (𝒩.prefixOrder (Ideal.obj K)) (I ≫ idealPrefix sep hb) (e ≫ U) := by
  rw [← Category.assoc, comp_lift, mem_carried]

variable (σ) in
/-- **The observations of `C_n X`, carried over from `F (C_n K)`**, uniformly in `n`. -/
def prefixObservations : Subobject (𝒩.PrefixUpper (Ideal.obj K) ⊗ 𝒩.N) :=
  pull (carried sep hb) (idealObs σ (𝒩.prefixOrder K))

theorem holds_prefixObservations (U : T ⟶ 𝒩.PrefixUpper (Ideal.obj K)) (n : T ⟶ 𝒩.N) :
    Family.Holds (prefixObservations σ sep hb) U n ↔
      (idealObs σ (𝒩.prefixOrder K)).Factors (lift U n ≫ carried sep hb) := holds_pull ..

theorem yoneda_idealLen (g : T ⟶ 𝒩.Prefix K) :
    (g ≫ (Ideal.yoneda (𝒩.prefixOrder K)).arrow) ≫ idealLen 𝒩 K = g ≫ 𝒩.len K :=
  (len_of_mem ((Ideal.mem_yoneda (𝒩.prefixOrder K) g g).mpr ((𝒩.prefixOrder K).refl g))).symm

include sep in
/-- The coordinates of a basic prefix, as a prefix of ideals, are the principal ideals of its
entries. -/
theorem entry_yoneda_idealPrefix (g : T ⟶ 𝒩.Prefix K) (i : T ⟶ 𝒩.N) :
    entry ((g ≫ (Ideal.yoneda (𝒩.prefixOrder K)).arrow) ≫ idealPrefix sep hb) i =
      entry g i ≫ (Ideal.yoneda K).arrow := by
  refine Ideal.ext K fun S e a => ?_
  rw [comp_entry, ← Category.assoc e, ← Category.assoc e, mem_idealPrefix, ← Category.assoc e,
    comp_entry, Ideal.mem_yoneda, yoneda_idealLen]
  exact (fromAt_le_iff hb rfl).trans (Ideal.mem_yoneda K _ _).symm

/-- An entry of a basic prefix in an ideal belongs to the coordinate of the ideal. -/
theorem entry_mem_idealPrefix {g : T ⟶ 𝒩.Prefix K}
    {J : T ⟶ (Ideal.obj (𝒩.prefixOrder K)).carrier} (h : Ideal.Mem (𝒩.prefixOrder K) g J)
    (i : T ⟶ 𝒩.N) : Ideal.Mem K (entry g i) (entry (J ≫ idealPrefix sep hb) i) := by
  rw [mem_idealPrefix, ← len_of_mem h]
  exact Ideal.lower _ (fromAt_entry_le hb g i) h

variable (hM : ModelPrinciples ρ σ 𝒩)
include hM

/-- **The inverse image of an observation under a coordinate projection is an observation** of the
ideals of prefixes, at every length. -/
theorem coordinateTest_carried (i n : T ⟶ 𝒩.N) {v : T ⟶ (Upper.obj (Ideal.obj K)).carrier}
    (hv : (idealObs σ K).Factors v) : (idealObs σ (𝒩.prefixOrder K)).Factors
      (lift (lift i v ≫ 𝒩.coordinateTest (Ideal.obj K)) n ≫ carried sep hb) := by
  obtain ⟨ha, hs⟩ := (factors_idealObs_iff v).mp hv
  have hmem : ∀ ⦃S : C⦄ (e : S ⟶ T) (I : S ⟶ (Ideal.obj (𝒩.prefixOrder K)).carrier),
      Upper.Mem (Ideal.obj (𝒩.prefixOrder K)) I
        (e ≫ lift (lift i v ≫ 𝒩.coordinateTest (Ideal.obj K)) n ≫ carried sep hb) ↔
      I ≫ idealLen 𝒩 K = e ≫ n ∧ Upper.Mem (Ideal.obj K)
        (entry (I ≫ idealPrefix sep hb) (e ≫ i)) (e ≫ v) := by
    intro S e I
    rw [mem_comp_carried, ← Category.assoc, comp_lift]
    exact and_congr_right' (mem_coordinateTest ..)
  have hprin : ∀ ⦃S : C⦄ (e : S ⟶ T) (g : S ⟶ 𝒩.Prefix K),
      Upper.Mem (Ideal.obj (𝒩.prefixOrder K)) (g ≫ (Ideal.yoneda (𝒩.prefixOrder K)).arrow)
        (e ≫ lift (lift i v ≫ 𝒩.coordinateTest (Ideal.obj K)) n ≫ carried sep hb) ↔
      g ≫ 𝒩.len K = e ≫ n ∧ Upper.Mem (Ideal.obj K)
        (entry g (e ≫ i) ≫ (Ideal.yoneda K).arrow) (e ≫ v) := by
    intro S e g
    rw [hmem, yoneda_idealLen, entry_yoneda_idealPrefix]
  refine (factors_idealObs_iff _).mpr ⟨?_, fun S e I => ?_⟩
  · have h₁ : Admissible ρ σ (pull (lift (fst (𝒩.Prefix K) T ≫ 𝒩.len K) (snd _ _ ≫ n))
        (graph (𝟙 𝒩.N))) := hM.admissible_of_decidable ((𝒩.isDecidable_graph (ρ := ρ)).pull _)
    have h₂ := admissible_pullback ρ σ
      (lift (entry (fst (𝒩.Prefix K) T) (snd _ _ ≫ i)) (snd _ _)) ha
    refine admissible_of_holds_iff (hM.rosolini.admissible_inf h₁ h₂) fun S z => ?_
    obtain ⟨g, e, rfl⟩ : ∃ (g : S ⟶ 𝒩.Prefix K) (e : S ⟶ T), z = lift g e :=
      ⟨z ≫ fst (𝒩.Prefix K) T, z ≫ snd (𝒩.Prefix K) T,
        (CartesianMonoidalCategory.lift_comp_fst_snd z).symm⟩
    refine Iff.trans ?_ ((factors_yonedaTest (B := 𝒩.prefixOrder K) _ g e).trans (hprin e g)).symm
    rw [holds_inf, holds_pull, holds_pull, comp_lift, factors_graph_id,
      lift_fst_assoc, lift_snd_assoc, comp_lift, comp_entry, lift_fst, lift_snd_assoc, lift_snd,
      factors_yonedaTest]
  · rw [hmem]
    constructor
    · rintro ⟨hl, hi⟩
      refine ((hs _ _).mp hi).map fun V d ⟨c, hc, hv⟩ => ?_
      rw [comp_entry, ← Category.assoc, mem_idealPrefix] at hc
      have k := (hprin (d ≫ e) (fromAt hb ((d ≫ I) ≫ idealLen 𝒩 K) (d ≫ e ≫ i) c)).mpr
        ⟨by rw [fromAt_len, Category.assoc, hl, Category.assoc], by
          rw [Category.assoc d e i, entry_fromAt, Category.assoc]; exact hv⟩
      rw [Category.assoc d e] at k
      exact ⟨_, hc, k⟩
    · intro h
      have key : (pull (lift (fst _ _ ≫ idealLen 𝒩 K) (snd (Ideal.obj (𝒩.prefixOrder K)).carrier T ≫
          n)) (graph (𝟙 𝒩.N))).Factors (lift I e) := by
        obtain ⟨V, d, hd, g, hg, hu⟩ := h
        have := hd
        rw [← Category.assoc d e, hprin] at hu
        refine holds_of_cover d ?_
        rw [comp_lift, holds_pull, comp_lift, factors_graph_id, lift_fst_assoc, lift_snd_assoc,
          ← len_of_mem hg]
        exact hu.1
      refine ⟨?_, ?_⟩
      · rwa [holds_pull, comp_lift, factors_graph_id, lift_fst_assoc, lift_snd_assoc] at key
      · refine (hs _ _).mpr (h.map fun V d ⟨g, hg, hu⟩ => ?_)
        rw [← Category.assoc d e, hprin] at hu
        refine ⟨entry g ((d ≫ e) ≫ i), ?_, ?_⟩
        · rw [comp_entry, ← Category.assoc d I, ← Category.assoc d e]
          exact entry_mem_idealPrefix sep hb hg _
        · rw [← Category.assoc d e]
          exact hu.2

/-- `{J | len J = n}` is an observation of the ideals of prefixes. -/
theorem top_carried (n : T ⟶ 𝒩.N) : (idealObs σ (𝒩.prefixOrder K)).Factors
    (lift (toUnit T ≫ Upper.top (𝒩.prefixOrder (Ideal.obj K))) n ≫ carried sep hb) := by
  have hv : (idealObs σ K).Factors (toUnit T ≫ Upper.top (Ideal.obj K)) :=
    (holds_globalFamily _ _ (toUnit T)).mp ((idealObs_isObservation (σ := σ) K hM.dominance).top _)
  have e : lift (toUnit T ≫ Upper.top (𝒩.prefixOrder (Ideal.obj K))) n ≫ carried sep hb =
      lift (lift (𝒩.zeroAt T) (toUnit T ≫ Upper.top (Ideal.obj K)) ≫
        𝒩.coordinateTest (Ideal.obj K)) n ≫ carried sep hb := by
    refine Upper.ext _ fun S e J => ?_
    rw [mem_comp_carried, mem_comp_carried, ← Category.assoc e (lift _ _), comp_lift]
    refine and_congr_right' (iff_of_true ?_ ((mem_coordinateTest ..).mpr ?_))
    · rw [← Category.assoc]
      exact Upper.mem_top (𝒩.prefixOrder (Ideal.obj K)) _ _
    · rw [← Category.assoc e (toUnit T) (Upper.top (Ideal.obj K))]
      exact Upper.mem_top (Ideal.obj K) _ _
  rw [e]
  exact coordinateTest_carried sep hb hM _ _ hv

/-- **The observations carried over from `F (C_n K)` form an observation structure**, uniformly in
`n`. -/
theorem prefixObservations_isObservation :
    IsObservation σ (𝒩.prefixOrder (Ideal.obj K)) (prefixObservations σ sep hb) := by
  have hO := idealObs_isObservation (σ := σ) (𝒩.prefixOrder K) hM.dominance
  refine ⟨fun {T} n s => ?_, fun {T} n => ?_, fun {T} n U V hU hV => ?_, fun {T} n F hF ho => ?_⟩
  · rw [holds_prefixObservations]
    have e : lift (s ≫ σ.arrow ≫ Upper.constant (𝒩.prefixOrder (Ideal.obj K))) n ≫
        carried sep hb = lift (s ≫ σ.arrow ≫ Upper.constant (Ideal.obj (𝒩.prefixOrder K)))
          (lift (toUnit T ≫ Upper.top (𝒩.prefixOrder (Ideal.obj K))) n ≫ carried sep hb) ≫
            Upper.meet _ := by
      refine Upper.ext _ fun S e J => ?_
      rw [mem_comp_carried, ← Category.assoc e (lift _ _), comp_lift, Upper.mem_meet,
        mem_comp_carried]
      have h₁ := Upper.mem_constant (P := 𝒩.prefixOrder (Ideal.obj K)) (J ≫ idealPrefix sep hb)
        (e ≫ s ≫ σ.arrow)
      have h₂ := Upper.mem_constant (P := Ideal.obj (𝒩.prefixOrder K)) J (e ≫ s ≫ σ.arrow)
      have h₃ := Upper.mem_top (P := 𝒩.prefixOrder (Ideal.obj K)) (J ≫ idealPrefix sep hb)
        (e ≫ toUnit T)
      simp only [Category.assoc] at h₁ h₂ h₃ ⊢
      exact ⟨fun h => ⟨h₂.mpr (h₁.mp h.2), h.1, h₃⟩, fun h => ⟨h.2.1, h₁.mpr (h₂.mp h.1)⟩⟩
    rw [e]
    exact (holds_globalFamily _ _ (toUnit T)).mp (hO.meet _ (hO.constant _ s)
      ((holds_globalFamily ..).mpr (top_carried sep hb hM n)))
  · rw [holds_prefixObservations]
    exact top_carried sep hb hM n
  · rw [holds_prefixObservations] at hU hV ⊢
    have e : lift (lift U V ≫ Upper.meet (𝒩.prefixOrder (Ideal.obj K))) n ≫ carried sep hb =
        lift (lift U n ≫ carried sep hb) (lift V n ≫ carried sep hb) ≫ Upper.meet _ := by
      refine Upper.ext _ fun S e J => ?_
      rw [mem_comp_carried, ← Category.assoc e (lift _ _), ← Category.assoc e (lift _ _),
        comp_lift, comp_lift, Upper.mem_meet, Upper.mem_meet, mem_comp_carried, mem_comp_carried]
      exact ⟨fun k => ⟨⟨k.1, k.2.1⟩, k.1, k.2.2⟩, fun k => ⟨k.1.1, k.1.2, k.2.2⟩⟩
    rw [e]
    exact (holds_globalFamily _ _ (toUnit T)).mp (hO.meet _ ((holds_globalFamily ..).mpr hU)
      ((holds_globalFamily ..).mpr hV))
  · rw [holds_prefixObservations]
    let k : 𝒩.PrefixUpper (Ideal.obj K) ⊗ T ⟶ (Upper.obj (Ideal.obj (𝒩.prefixOrder K))).carrier :=
      lift (fst _ _) (snd _ _ ≫ n) ≫ carried sep hb
    have hk : ∀ {S : C} (V : S ⟶ 𝒩.PrefixUpper (Ideal.obj K)) (e : S ⟶ T),
        lift V e ≫ k = lift V (e ≫ n) ≫ carried sep hb := by
      intro S V e
      rw [← Category.assoc, comp_lift, lift_fst, lift_snd_assoc]
    have e : lift (Upper.union (𝒩.prefixOrder (Ideal.obj K)) F) n ≫ carried sep hb =
        Upper.union _ (Family.imageOver k F) := by
      refine Upper.ext _ fun S e J => ?_
      rw [mem_comp_carried, Upper.mem_union, Upper.mem_union_imageOver]
      constructor
      · rintro ⟨hl, h⟩
        refine h.map fun V d ⟨U, hU, hJ⟩ => ⟨U, hU, ?_⟩
        rw [hk, mem_carried, Category.assoc, Category.assoc, hl, Category.assoc]
        exact ⟨rfl, hJ⟩
      · intro h
        refine ⟨?_, h.map fun V d ⟨U, hU, hJ⟩ => ⟨U, hU, ?_⟩⟩
        · obtain ⟨V, d, hd, U, hU, hJ⟩ := h
          have := hd
          rw [hk, mem_carried] at hJ
          rw [← cancel_epi d, ← Category.assoc, hJ.1, Category.assoc]
        · rw [hk, mem_carried] at hJ
          have h := hJ.2
          rwa [Category.assoc] at h
    rw [e]
    refine (holds_globalFamily _ _ (toUnit T)).mp
      (hO.union _ _ (fun S e X hX => ?_) (ho.imageOver k))
    obtain ⟨V, q, hq, U, hU, hS⟩ := (Family.holds_imageOver ..).mp hX
    have := hq
    refine (holds_globalFamily ..).mpr (holds_of_cover q ?_)
    rw [← hU, hk]
    have h := hF _ U hS
    rwa [holds_prefixObservations] at h

end Families

end NumeralObject

end EffectiveDomainTheory
