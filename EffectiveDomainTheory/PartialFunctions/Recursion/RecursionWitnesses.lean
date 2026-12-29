import EffectiveDomainTheory.PartialFunctions.Recursion.EffectiveRecursion
import EffectiveDomainTheory.Realizers.RelativeFlattening
import EffectiveDomainTheory.PartialFunctions.Slices.SliceNumerals

/-!
# Finite evidence for recursion (§34, Proposition 34.3, the realizability clause)

Proposition 34.3: "In `Eff`, under projective presentations of effective inputs and observations,
a semidecidable observation of `F†(x)` is represented by a finite iteration number and a proof of
the observation at that iterate". This file proves it in every relative realizability model
`RT(B, A)`. Here `x` ranges over `PtΣ(X)` and `U` over `O_D`.

In any setting where `N` is overt:

* `ObservedDcpo.iterateEval`: the family `{(n, x, U) | U(aₙ(x))}` on `N × (PtΣ(X) × O_D)`. It is
  Σ-classified (`iterateEval_admissible`): the iterates are effective uniformly in `n`, so
  `aₙ*(U) ∈ O_X`, and `x` is an effective point.
* `ObservedDcpo.daggerEval`: the relation `{(x, U) | U(F†(x))}` on `PtΣ(X) × O_D`. By (34.1) it is
  `∃n. U(aₙ(x))` (`daggerEval_eq_existsOn`), hence Σ-classified (`daggerEval_admissible`).

In `RT(B, A)`, let `q : P ↠ PtΣ(X) × O_D` be a cover by a partitioned assembly, hence projective:

* the evaluation at the iterates lifts to a stream `θ : P × N → 2ᴺ` on the product of the parameter
  cover with `N` (`Relative.exists_presentsIterates`);
* `Relative.dovetail θ : P → 2ᴺ` dovetails the stream index and `n`,
  `(dovetail θ)_p(⟨n, k⟩) = θ_(p,n)(k)`, and **classifies `U(F†(x))`**
  (`Relative.dovetail_presents`);
* **the split witness maps**: a hit of the dovetailed stream decodes to the selected iterate and a
  hit at that iterate (`Relative.decodeHit`), and a witness at any iterate encodes to a hit
  (`Relative.encodeHit`). Both are tracked, lie over the parameter names, and are mutually inverse
  (`Relative.dovetailIso`). `Relative.dagger_finite_evidence` collects the statement.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality IndexedLogic InternalLogic Points

namespace ObservedDcpo

section Evaluation

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}
variable {T : C} {𝒩 : NumeralObject C} {X D : ObservedDcpo ρ σ}

variable (𝒩) in
/-- `{(n, x, U) | U(aₙ(x))}` on `N × (PtΣ(X) × O_D)`. -/
def iterateEval (F : prod X D ⟶ D) (hb : HasEffectiveBottom D) :
    Subobject (𝒩.N ⊗ ((pts X : C) ⊗ (D.obs : C))) :=
  value D.dcpo.A (lift (fst _ _) ((snd _ _ ≫ fst _ _) ≫ (pts X).arrow) ≫ iterate F hb)
    ((snd _ _ ≫ snd _ _) ≫ D.obs.arrow)

theorem factors_iterateEval (F : prod X D ⟶ D) (hb : HasEffectiveBottom D) (n : T ⟶ 𝒩.N)
    (z : T ⟶ (pts X : C) ⊗ (D.obs : C)) :
    (iterateEval 𝒩 F hb).Factors (lift n z) ↔
      Upper.Mem D.dcpo.A (lift n ((z ≫ fst _ _) ≫ (pts X).arrow) ≫ iterate F hb)
        ((z ≫ snd _ _) ≫ D.obs.arrow) := by
  rw [iterateEval, factors_value]
  simp only [← Category.assoc, comp_lift, lift_fst, lift_snd]

/-- **The evaluation of `U(aₙ(x))` is `Σ`-valued, uniformly in `n`**, since the iterates preserve
effective points. -/
theorem iterateEval_admissible (F : prod X D ⟶ D) (hb : HasEffectiveBottom D) :
    Admissible ρ σ (iterateEval 𝒩 F hb) := by
  have hV : D.obs.Factors ((snd 𝒩.N ((pts X : C) ⊗ (D.obs : C)) ≫ snd _ _) ≫ D.obs.arrow) :=
    Subobject.factors_comp_arrow _
  have h := points_value (snd 𝒩.N ((pts X : C) ⊗ (D.obs : C)) ≫ fst _ _)
    (comapAt_mem (fst _ _ ≫ iterates 𝒩 F hb) hV)
  have e : value X.dcpo.A ((snd 𝒩.N ((pts X : C) ⊗ (D.obs : C)) ≫ fst _ _) ≫ (pts X).arrow)
      (comapAt (fst _ _ ≫ iterates 𝒩 F hb)
        ((snd 𝒩.N ((pts X : C) ⊗ (D.obs : C)) ≫ snd _ _) ≫ D.obs.arrow)) =
        iterateEval 𝒩 F hb :=
    eq_of_holds fun S k => by
      rw [iterateEval, factors_value, factors_value, comp_comapAt, mem_comapAt,
        ← Category.assoc k (fst _ _), valueAt_iterates, ← Category.assoc k (lift _ _), comp_lift]
  rwa [e] at h

/-- `{(x, U) | U(F†(x))}` on `PtΣ(X) × O_D`. -/
def daggerEval (hN : Overt ρ σ 𝒩.N) (F : prod X D ⟶ D) (hb : HasEffectiveBottom D) :
    Subobject ((pts X : C) ⊗ (D.obs : C)) :=
  value D.dcpo.A ((fst _ _ ≫ (pts X).arrow) ≫ arr (dagger hN F hb)) (snd _ _ ≫ D.obs.arrow)

/-- (34.1) on the parameter object: `U(F†(x)) ⇔ ∃n. U(aₙ(x))`. -/
theorem daggerEval_eq_existsOn (hN : Overt ρ σ 𝒩.N) (F : prod X D ⟶ D)
    (hb : HasEffectiveBottom D) :
    daggerEval hN F hb = existsOn 𝒩.N (iterateEval 𝒩 F hb) :=
  eq_of_holds fun S z => by
    rw [daggerEval, factors_value, holds_existsOn, ← Category.assoc z, ← Category.assoc z,
      ← Category.assoc z]
    refine (mem_dagger_iff hN F hb _ (Subobject.factors_comp_arrow _)).trans ?_
    have key : ∀ ⦃R : C⦄ (e : R ⟶ S) (n : R ⟶ 𝒩.N),
        (iterateEval 𝒩 F hb).Factors (lift n (e ≫ z)) ↔
          Upper.Mem D.dcpo.A (lift n (e ≫ (z ≫ fst _ _) ≫ (pts X).arrow) ≫ iterate F hb)
            (e ≫ (z ≫ snd _ _) ≫ D.obs.arrow) := fun R e n => by
      rw [factors_iterateEval]
      simp only [Category.assoc]
    exact ⟨fun h => h.map fun _ e ⟨n, hn⟩ => ⟨n, (key e n).mpr hn⟩,
      fun h => h.map fun _ e ⟨n, hn⟩ => ⟨n, (key e n).mp hn⟩⟩

/-- `U(F†(x))` is `Σ`-valued on effective points and observations. -/
theorem daggerEval_admissible (hN : Overt ρ σ 𝒩.N) (F : prod X D ⟶ D)
    (hb : HasEffectiveBottom D) : Admissible ρ σ (daggerEval hN F hb) := by
  rw [daggerEval_eq_existsOn]
  exact hN.admissible_existsOn (iterateEval_admissible F hb)

end Evaluation

end ObservedDcpo

namespace Relative

open EffectiveTopos EffectiveTopos.Computability EffectiveTopos.Realizability
open EffectiveTopos.RealizabilityObject
open Programs

variable {A : Type u} {p : RelativePCA A}

variable (p) in
/-- The natural numbers object `N` of `RT(B, A)`, with the numerals as names. -/
def modelNumerals : NumeralObject (RealizabilityObject.{u, max u v} p) where
  N := numeralObject p
  zero := globalOneIsTerminal.from _ ≫ numeralZero p
  succ := numeralSucc p
  isNNO := Slice.isNNO_ofIso (numeralObject_isNNO p) isTerminalTensorUnit (Iso.refl _) _ _
    (by rw [Iso.refl_hom, Category.comp_id])
    (by rw [Iso.refl_hom, Category.comp_id, Category.id_comp])

/-- **`N` is overt in `RT(B, A)`** (Theorem 4.15): the standing hypothesis of §34 holds in every
relative realizability model. -/
theorem modelNumerals_overt :
    Overt truthRepresentation (sigmaTruth.{u, v} p) (modelNumerals.{u, v} p).N :=
  numerals_overt

/-! ## Dovetailing -/

section Dovetail

variable {P : Assembly.{u, max u v} p}
  (θ : Assembly.product P (numerals.{u, v} p) ⟶ streams.{u, v} p)

/-- The bits of the dovetailed stream, `γ_x(⟨n, k⟩) = θ_(x,n)(k)`. -/
def dovetailBits (x : P) (m : ℕ) : Bool :=
  streamBits p (θ (x, ULift.up (Programs.diag m).1)) (Programs.diag m).2

theorem dovetail_spec {t : A} (ht : ∀ a y, (Assembly.product P (numerals.{u, v} p)).realizes a y →
      ∃ c, c ∈ p.app t a ∧ StreamName p c (streamBits p (θ y))) {a : A} {x : P}
    (ha : P.realizes a x) : StreamName p (existsAt p t a) (dovetailBits θ x) := by
  intro m
  obtain ⟨c, hc, hcs⟩ := ht (p.pair a (numeral p (Programs.diag m).1))
    (x, ULift.up (Programs.diag m).1) ⟨_, _, rfl, ha, rfl⟩
  rw [app_existsAt p m (Part.eq_some_iff.mpr hc), hcs]
  rfl

/-- **Dovetailing the stream index and `n`**: `γ_x(⟨n, k⟩) = θ_(x,n)(k)`. -/
def dovetail : P ⟶ streams.{u, v} p where
  toFun x := mkStream (dovetailBits θ x) (by
    obtain ⟨t, _, ht⟩ := stream_family_name θ
    obtain ⟨a, ha⟩ := P.inhabited x
    exact ⟨_, dovetail_spec θ ht ha⟩)
  tracked := by
    obtain ⟨t, htB, ht⟩ := stream_family_name θ
    exact ⟨existsCode p t, existsCode_mem p htB, fun a x ha =>
      ⟨_, by rw [app_existsCode]; exact Part.mem_some _,
        (streams_realizes_iff _ _).mpr (dovetail_spec θ ht ha)⟩⟩

theorem dovetail_bits (x : P) (m : ℕ) : streamBits p (dovetail θ x) m =
    streamBits p (θ (x, ULift.up (Programs.diag m).1)) (Programs.diag m).2 := rfl

theorem dovetail_diagIndex (x : P) (n k : ℕ) :
    streamBits p (dovetail θ x) (diagIndex (n, k)) =
      streamBits p (θ (x, ULift.up n)) k := by
  rw [dovetail_bits]
  have key : ∀ q : ℕ × ℕ, q = (n, k) → streamBits p (θ (x, ULift.up q.1)) q.2 =
      streamBits p (θ (x, ULift.up n)) k := by
    rintro _ rfl; rfl
  exact key _ (diag_diagIndex (n, k))

/-- The support of the dovetailed stream: the parameters with a hit at some iterate. -/
theorem mem_hit_dovetail (x : P) :
    x ∈ Hit (dovetail θ) ↔ ∃ n : ℕ, (x, ULift.up n) ∈ Hit θ :=
  ⟨fun ⟨m, hm⟩ => ⟨(Programs.diag m).1, (Programs.diag m).2, hm⟩,
    fun ⟨n, k, hk⟩ => ⟨diagIndex (n, k), (dovetail_diagIndex θ x n k).trans hk⟩⟩

/-- **A hit decodes to the selected iterate and a hit at that iterate**: the tracked map
`(x, ⟨n, k⟩) ↦ ((x, n), k)`. -/
def decodeHit : hitAssembly (dovetail θ) ⟶ hitAssembly θ where
  toFun h := ⟨((h.val.1, ULift.up (Programs.diag h.val.2.down).1),
    ULift.up (Programs.diag h.val.2.down).2), h.property⟩
  tracked := ⟨existsWitnessCode p p.identity, existsWitnessCode_mem p RelativePCA.identity_mem, by
    rintro _ h ⟨a, rfl, ha⟩
    refine ⟨_, ?_, _, rfl, a, _, rfl, ha, rfl⟩
    rw [app_existsWitnessCode, p.app_identity]
    exact Part.mem_some _⟩

/-- **A witness at any iterate encodes to a hit of the dovetailed stream**: the tracked map
`((x, n), k) ↦ (x, ⟨n, k⟩)`. -/
def encodeHit : hitAssembly θ ⟶ hitAssembly (dovetail θ) where
  toFun h := ⟨(h.val.1.1, ULift.up (diagIndex (h.val.1.2.down, h.val.2.down))),
    (dovetail_diagIndex θ _ _ _).trans h.property⟩
  tracked := ⟨unflattenCode p, unflattenCode_mem p, by
    rintro _ h ⟨_, rfl, a, b, rfl, ha, hb⟩
    obtain rfl : b = numeral p h.val.1.2.down := hb
    exact ⟨_, by rw [app_unflattenCode]; exact Part.mem_some _, a, rfl, ha⟩⟩

/-- **The split witness maps of `∃n`**: hits of the dovetailed stream are the pairs of an iteration
number and a hit at that iterate. -/
def dovetailIso : hitAssembly (dovetail θ) ≅ hitAssembly θ where
  hom := decodeHit θ
  inv := encodeHit θ
  hom_inv_id := Assembly.Hom.ext fun h => by
    obtain ⟨⟨x, ⟨m⟩⟩, hm⟩ := h
    apply Subtype.ext
    change (x, ULift.up (diagIndex ((Programs.diag m).1, (Programs.diag m).2))) = (x, ULift.up m)
    rw [Prod.mk.eta, diagIndex_diag]
  inv_hom_id := Assembly.Hom.ext fun h => by
    obtain ⟨⟨⟨x, ⟨n⟩⟩, ⟨k⟩⟩, hk⟩ := h
    have e := diag_diagIndex (n, k)
    apply Subtype.ext
    change ((x, ULift.up (Programs.diag (diagIndex (n, k))).1),
      ULift.up (Programs.diag (diagIndex (n, k))).2) =
      ((x, ULift.up n), ULift.up k)
    rw [e]

/-- Decoding lies over the parameter names. -/
theorem decodeHit_proj :
    decodeHit θ ≫ hitProj θ ≫ Assembly.fst P (numerals.{u, v} p) = hitProj (dovetail θ) :=
  Assembly.Hom.ext fun _ => rfl

/-- Encoding lies over the parameter names. -/
theorem encodeHit_proj :
    encodeHit θ ≫ hitProj (dovetail θ) = hitProj θ ≫ Assembly.fst P (numerals.{u, v} p) :=
  Assembly.Hom.ext fun _ => rfl

/-- The dovetailed stream classifies the existential image along `P × N → P`. -/
theorem streamClassifier_dovetail : streamClassifier (dovetail θ) =
    (Subobject.«exists» (Assembly.quotientMap (Assembly.fst P (numerals.{u, v} p)))).obj
      (streamClassifier θ) := by
  have hd : IsIso (Assembly.quotientMap (decodeHit θ)) :=
    inferInstanceAs (IsIso (Assembly.embedding.map (dovetailIso θ).hom))
  rw [← hitProj_image, ← hitProj_image, exists_imageSubobject, ← decodeHit_proj, quotientMap_comp,
    quotientMap_comp]
  exact le_antisymm (imageSubobject_comp_le _ _) (by
    conv_lhs => rw [← IsIso.inv_hom_id_assoc (Assembly.quotientMap (decodeHit θ))
      (Assembly.quotientMap (hitProj θ) ≫
        Assembly.quotientMap (Assembly.fst P (numerals.{u, v} p)))]
    exact imageSubobject_comp_le _ _)

end Dovetail

/-! ## Semidecidable observations of `F†` -/

section Dagger

open ObservedDcpo

variable {X D : ObservedDcpo truthRepresentation (sigmaTruth.{u, v} p)}
variable {P : Assembly.{u, max u v} p}

/-- The cover `P × N ↠ N × Z` of the product of `Z` with `N`, for a cover `q : P ↠ Z`. -/
def iterateCover {Z : RealizabilityObject.{u, max u v} p} (q : Assembly.quotientObject P ⟶ Z) :
    Assembly.quotientObject (Assembly.product P (numerals.{u, v} p)) ⟶
      (modelNumerals.{u, v} p).N ⊗ Z :=
  numeralCover q ≫ (β_ Z (numeralObject.{u, v} p)).hom

theorem iterateCover_pullback {Z : RealizabilityObject.{u, max u v} p}
    (q : Assembly.quotientObject P ⟶ Z) :
    IsPullback (iterateCover q) (Assembly.quotientMap (Assembly.fst P (numerals.{u, v} p)))
      (snd (modelNumerals.{u, v} p).N Z) q := by
  refine IsPullback.of_iso (numeralCover_pullback q) (Iso.refl _) (β_ Z (numeralObject.{u, v} p))
    (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · rw [Iso.refl_hom, Category.id_comp]; rfl
  · rw [Iso.refl_hom, Iso.refl_hom, Category.id_comp, Category.comp_id]
  · rw [Iso.refl_hom, Category.comp_id]
    exact (braiding_hom_snd Z (numeralObject.{u, v} p)).symm
  · rw [Iso.refl_hom, Iso.refl_hom, Category.id_comp, Category.comp_id]

variable (F : ObservedDcpo.prod X D ⟶ D) (hb : HasEffectiveBottom D)
  (q : Assembly.quotientObject P ⟶
    (pts X : RealizabilityObject.{u, max u v} p) ⊗ (D.obs : RealizabilityObject.{u, max u v} p))

/-- `θ` presents the evaluations `U(aₙ(x))` on the product of the parameter cover with `N`. -/
def PresentsIterates (θ : Assembly.product P (numerals.{u, v} p) ⟶ streams.{u, v} p) : Prop :=
  streamClassifier θ =
    (Subobject.pullback (iterateCover q)).obj (iterateEval (modelNumerals.{u, v} p) F hb)

/-- The evaluation at the iterates lifts to streams on `P × N`, for a projective `P`. -/
theorem exists_presentsIterates [Assembly.IsPartitioned P] :
    ∃ θ : Assembly.product P (numerals.{u, v} p) ⟶ streams.{u, v} p, PresentsIterates F hb q θ :=
  exists_stream_of_semidecidable _
    (semidecidable_pullback (iterateCover q) (iterateEval_admissible F hb))

variable {F hb q}

/-- **The dovetailed stream classifies `U(F†(x))`**, by (34.1). -/
theorem dovetail_presents {θ : Assembly.product P (numerals.{u, v} p) ⟶ streams.{u, v} p}
    (hθ : PresentsIterates F hb q θ) :
    streamClassifier (dovetail θ) =
      (Subobject.pullback q).obj (daggerEval modelNumerals_overt F hb) := by
  rw [streamClassifier_dovetail, hθ, daggerEval_eq_existsOn]
  exact (subobject_exists_beckChevalley (iterateCover_pullback q) _).symm

variable (F hb)

/-- **Proposition 34.3, realizability clause.** Effective inputs and observations have a projective
presentation `q : P ↠ PtΣ(X) × O_D`. For every such presentation there is a stream `θ` on `P × N`
presenting the observations `U(aₙ(x))`, whose dovetailing `γ` presents `U(F†(x))`; and the
names of semidecidable observations of `F†(x)`, the hits of `γ`, correspond over the parameter names
to pairs of an iteration number `n` and a hit of `θ` at `n`, by mutually inverse tracked maps. -/
theorem dagger_finite_evidence :
    (∃ (P : Assembly.{u, max u v} p) (q : Assembly.quotientObject P ⟶
        (pts X : RealizabilityObject.{u, max u v} p) ⊗
          (D.obs : RealizabilityObject.{u, max u v} p)),
      Assembly.IsPartitioned P ∧ IsRegularEpi q) ∧
    ∀ (P : Assembly.{u, max u v} p) [Assembly.IsPartitioned P] (q : Assembly.quotientObject P ⟶
        (pts X : RealizabilityObject.{u, max u v} p) ⊗
          (D.obs : RealizabilityObject.{u, max u v} p)) [IsRegularEpi q],
      ∃ θ : Assembly.product P (numerals.{u, v} p) ⟶ streams.{u, v} p,
        PresentsIterates F hb q θ ∧
        streamClassifier (dovetail θ) =
          (Subobject.pullback q).obj (daggerEval modelNumerals_overt F hb) ∧
        ∃ e : hitAssembly (dovetail θ) ≅ hitAssembly θ,
          e.hom ≫ hitProj θ ≫ Assembly.fst P (numerals.{u, v} p) = hitProj (dovetail θ) ∧
          e.inv ≫ hitProj (dovetail θ) = hitProj θ ≫ Assembly.fst P (numerals.{u, v} p) := by
  refine ⟨?_, fun P _ q _ => ?_⟩
  · obtain ⟨c⟩ := exists_partitionedPresentation
      ((pts X : RealizabilityObject.{u, max u v} p) ⊗ (D.obs : RealizabilityObject.{u, max u v} p))
    exact ⟨c.base, c.quotient, c.partitioned, c.regularEpi⟩
  · obtain ⟨θ, hθ⟩ := exists_presentsIterates F hb q
    exact ⟨θ, hθ, dovetail_presents hθ, dovetailIso θ, decodeHit_proj θ, encodeHit_proj θ⟩

end Dagger

end Relative

end EffectiveDomainTheory
