import EffectiveDomainTheory.PartialFunctions.Recursion.FeedbackTransformers
import EffectiveDomainTheory.PartialFunctions.Recursion.RecursionWitnesses

/-!
# Realized evidence for feedback (§34.5, Corollary 34.16, the realizability clause)

"In a realizability presentation, the witness translations of §25 retain the finite path
and the terminal observation witness."

In any setting, `TraceHistory.pathMap` is the partial map `(n, x) ↦ y` defined by the complete
histories with `n` interface states, and it classifies them (`pathMap_value`). So
`Tr^U(f)(x) = y` exactly when `pathMap(n, x) = y` for some `n` (`traceMap_iff_pathMap`).

In `RT(B, A)`, let `q : P → X × [Y, Σ]` present initial states and semidecidable observations, with
`P` partitioned, hence projective. `Relative.FeedbackEvidence f q` consists of

* a stream on `P × N` which presents the domain of `pathMap` (`path`), with the finite history over
  its hits (`history`), whose number of interface states is the given numeral;
* a stream over these hits which presents the observation of the final output (`terminal`).

It exists for every `f` and `q` (`Relative.exists_feedbackEvidence`). The witness translations of
§25 combine the two streams by guarded flattening, and dovetail the result with `N`
(`FeedbackEvidence.stream`). **This stream presents the semidecidable observation `(Tr^U(f))* u` at
`x`** (`FeedbackEvidence.stream_presents`), and **its hits correspond by mutually inverse tracked
maps to a finite path with a witness for the observation of its returned value**
(`FeedbackEvidence.witnessIso`, over the names of the parameters by
`FeedbackEvidence.witnessIso_proj`). `Relative.feedback_finite_evidence` collects the statement.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality hiding bind_value unit_bind bind_assoc bind_unit pairWith
  pairWith_value
open IndexedLogic InternalLogic

/-! ## Histories with a given number of interface states -/

namespace TraceHistory

open FiniteReturns

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}
variable {S T U X Y : C} [HasFiniteCoproducts C] {L : ∀ A : C, PartialMapClassifier ρ σ A}
variable {𝒩 : NumeralObject C} (hD : IsDominance ρ σ) (hb : σ.Factors (Truth.bot ρ))
variable (f : X ⨿ U ⟶ (L (Y ⨿ U)).obj)

variable (𝒩) in
/-- The partial maps `d` at `0` and `c bⁿ a` at `n + 1`, as one partial map on `N × X`. -/
def pathMap : 𝒩.N ⊗ X ⟶ (L Y).obj := 𝒩.natCases (branchD hD hb f) (loopMap 𝒩 hD hb f)

private theorem pathMap_of_nil {x : T ⟶ X} {y : T ⟶ Y}
    (h : Valid f (x ≫ coprod.inl) (toUnit T ≫ ListObject.nil ρ 𝒩 U) y) :
    lift (𝒩.zeroAt T) x ≫ pathMap 𝒩 hD hb f = y ≫ (L Y).defined := by
  rw [valid_nil, Exits, Category.assoc] at h
  rw [pathMap, 𝒩.natCases_zero]
  exact (exitMap_value hD hb _ _ _).mpr h

private theorem pathMap_of_cons {x : T ⟶ X} {u : T ⟶ U} {l : T ⟶ ListObject.obj ρ 𝒩 U}
    {y : T ⟶ Y} (h : Valid f (x ≫ coprod.inl) (lift u l ≫ ListObject.cons) y) :
    lift ((l ≫ ListObject.length) ≫ 𝒩.succ) x ≫ pathMap 𝒩 hD hb f = y ≫ (L Y).defined := by
  rw [valid_cons, Enters, Category.assoc] at h
  rw [pathMap, 𝒩.natCases_succ, loopMap_value]
  exact ⟨u, (nextMap_value hD hb _ _ _).mpr h.1, valid_returnsIn h.2⟩

/-- **`pathMap(n, x) = y` exactly when there is a complete history from `x` to `y` with `n`
interface states.** -/
theorem pathMap_value (n : T ⟶ 𝒩.N) (x : T ⟶ X) (y : T ⟶ Y) :
    lift n x ≫ pathMap 𝒩 hD hb f = y ≫ (L Y).defined ↔
      ∃ l : T ⟶ ListObject.obj ρ 𝒩 U, Valid f (x ≫ coprod.inl) l y ∧
        l ≫ ListObject.length = n := by
  constructor
  · intro h
    let P : Subobject (ListObject.obj ρ 𝒩 U ⊗ (𝒩.N ⊗ (X ⊗ Y))) :=
      validLocus f (snd _ _ ≫ snd _ _ ≫ fst _ _ ≫ coprod.inl) (fst _ _)
          (snd _ _ ≫ snd _ _ ≫ snd _ _) ⊓
        equalizerSubobject (fst _ _ ≫ ListObject.length) (snd _ _ ≫ fst _ _)
    have hP : ∀ {S : C} (l : S ⟶ ListObject.obj ρ 𝒩 U) (n : S ⟶ 𝒩.N) (x : S ⟶ X) (y : S ⟶ Y),
        P.Factors (lift l (lift n (lift x y))) ↔ Valid f (x ≫ coprod.inl) l y ∧
          l ≫ ListObject.length = n := by
      intro S l n x y
      refine (holds_inf ..).trans (and_congr ?_ ?_)
      · rw [factors_validLocus]
        simp only [lift_fst, lift_snd, lift_fst_assoc, lift_snd_assoc]
      · rw [equalizerSubobject_factors_iff]
        simp only [lift_fst, lift_fst_assoc, lift_snd_assoc]
    have hQ : ∀ {S : C} (n : S ⟶ 𝒩.N) (x : S ⟶ X) (y : S ⟶ Y),
        (existsOn _ P).Factors (lift n (lift x y)) ↔ ∃ l : S ⟶ ListObject.obj ρ 𝒩 U,
          Valid f (x ≫ coprod.inl) l y ∧ l ≫ ListObject.length = n := by
      intro S n x y
      rw [factors_existsOn_of_unique]
      · exact exists_congr fun l => hP l n x y
      · intro S z l₁ l₂ h₁ h₂
        obtain ⟨n, z, rfl⟩ := exists_eq_lift z
        obtain ⟨x, y, rfl⟩ := exists_eq_lift z
        exact (valid_unique ((hP ..).mp h₁).1 ((hP ..).mp h₂).1).1
    refine (hQ n x y).mp ((NumeralObject.isDisjointUnion ρ 𝒩).cases n
      (fun S e t ht => ?_) (fun S e m hm => ?_))
    · have k := congrArg (fun g => e ≫ g) h
      simp only [← Category.assoc, comp_lift] at k
      rw [ht, toUnit_unique t (toUnit S)] at k
      change lift (𝒩.zeroAt S) _ ≫ _ = _ at k
      rw [pathMap, 𝒩.natCases_zero, exitMap_value] at k
      rw [comp_lift, comp_lift, hQ, ht, toUnit_unique t (toUnit S)]
      refine ⟨_, (valid_nil f _ _).mpr ?_, ListObject.nil_length⟩
      rw [Exits, Category.assoc]
      exact k
    · have k := congrArg (fun g => e ≫ g) h
      simp only [← Category.assoc, comp_lift] at k
      rw [hm, pathMap, 𝒩.natCases_succ, loopMap_value] at k
      obtain ⟨u, hu, hr⟩ := k
      obtain ⟨l, hl⟩ := exists_valid_of_returnsIn hr
      rw [comp_lift, comp_lift, hQ, hm]
      refine ⟨_, (valid_cons f _ u l _).mpr ⟨?_, hl⟩, ?_⟩
      · rw [Enters, Category.assoc]
        exact (nextMap_value hD hb _ _ _).mp hu
      · rw [ListObject.cons_length, returnsIn_length_unique (valid_returnsIn hl) hr]
  · rintro ⟨l, h, rfl⟩
    have key : (equalizerSubobject (lift (l ≫ ListObject.length) x ≫ pathMap 𝒩 hD hb f)
        (y ≫ (L Y).defined)).Factors (𝟙 T) := by
      refine ListObject.cases_on l (fun S e he => ?_) (fun S e u l' he => ?_)
      · have k := h.comp e
        rw [he, ← Category.assoc] at k
        rw [Category.comp_id, equalizerSubobject_factors_iff, ← Category.assoc, comp_lift,
          ← Category.assoc e l, he, ListObject.nil_length, ← Category.assoc]
        exact pathMap_of_nil hD hb f k
      · have k := h.comp e
        rw [he, ← Category.assoc] at k
        rw [Category.comp_id, equalizerSubobject_factors_iff, ← Category.assoc, comp_lift,
          ← Category.assoc e l, he, ListObject.cons_length, ← Category.assoc e y]
        exact pathMap_of_cons hD hb f k
    rwa [equalizerSubobject_factors_iff, Category.id_comp, Category.id_comp] at key

/-- **`Tr^U(f)(x) = y` exactly when some finite path leads from `x` to `y`.** -/
theorem traceMap_iff_pathMap (hN : Overt ρ σ 𝒩.N) (x : T ⟶ X) (y : T ⟶ Y) :
    x ≫ traceMap hD hb hN f = y ≫ (L Y).defined ↔
      ∃ n : T ⟶ 𝒩.N, lift n x ≫ pathMap 𝒩 hD hb f = y ≫ (L Y).defined := by
  rw [traceMap_iff]
  constructor
  · rintro ⟨l, h⟩
    exact ⟨_, (pathMap_value hD hb f _ x y).mpr ⟨l, h, rfl⟩⟩
  · rintro ⟨n, h⟩
    obtain ⟨l, h, -⟩ := (pathMap_value hD hb f n x y).mp h
    exact ⟨l, h⟩

end TraceHistory

/-! ## The realizability clause -/

namespace Relative

open EffectiveTopos EffectiveTopos.Computability EffectiveTopos.Realizability
open EffectiveTopos.RealizabilityObject
open FiniteReturns TraceHistory Transformer

variable {A : Type u} {p : RelativePCA A}

section Hits

variable {P : Assembly.{u, max u v} p} (θ : P ⟶ streams.{u, v} p)
variable {T : RealizabilityObject.{u, max u v} p}

/-- The parameter of a hit is in the presented subobject. -/
theorem factors_of_hit (a : T ⟶ Assembly.quotientObject (hitAssembly θ)) :
    (streamClassifier θ).Factors (a ≫ Assembly.quotientMap (hitProj θ)) :=
  (factors_iff_arrow ..).mpr ⟨a ≫ hitCover θ, by rw [Category.assoc, hitCover_arrow]⟩

/-- An element of the presented subobject has a hit locally. -/
theorem locally_hit {x : T ⟶ Assembly.quotientObject P} (h : (streamClassifier θ).Factors x) :
    Locally T (fun S e => ∃ a : S ⟶ Assembly.quotientObject (hitAssembly θ),
      a ≫ Assembly.quotientMap (hitProj θ) = e ≫ x) := by
  obtain ⟨k, hk⟩ := (factors_iff_arrow ..).mp h
  refine ⟨pullback k (hitCover θ), pullback.fst _ _,
    Regular.regularEpiIsStableUnderBaseChange.of_isPullback
      (IsPullback.of_hasPullback k (hitCover θ)).flip
      (show IsRegularEpi (hitCover θ) from inferInstance), pullback.snd _ _, ?_⟩
  rw [← hitCover_arrow, ← Category.assoc, ← pullback.condition, Category.assoc, hk]

end Hits

variable [HasFiniteCoproducts (RealizabilityObject.{u, max u v} p)]
variable {L : ∀ A : RealizabilityObject.{u, max u v} p,
  PartialMapClassifier truthRepresentation (sigmaTruth.{u, v} p) A}
variable {X Y U : RealizabilityObject.{u, max u v} p} {P : Assembly.{u, max u v} p}
variable (hb : (sigmaTruth.{u, v} p).Factors (Truth.bot truthRepresentation))
variable (f : X ⨿ U ⟶ (L (Y ⨿ U)).obj)
variable (q : Assembly.quotientObject P ⟶ X ⊗ Obs (sigmaTruth.{u, v} p) Y)

/-- The evidence for a semidecidable observation of feedback at the parameters presented by `q`: a
stream for the successful finite path, with the history over its hits, and a stream over these hits
for the observation of the final output. -/
structure FeedbackEvidence where
  /-- The stream on `P × N` which presents the successful paths. -/
  path : Assembly.product P (numerals.{u, v} p) ⟶ streams.{u, v} p
  path_spec : streamClassifier path = (Subobject.pullback (iterateCover q ≫ (_ ◁ fst _ _))).obj
    (Partial.extent (pathMap (modelNumerals.{u, v} p) rosoliniDominance hb f))
  /-- The finite path over a hit. -/
  history : Assembly.quotientObject (hitAssembly path) ⟶
    historyObject (modelNumerals.{u, v} p) f
  history_initial : history ≫ initialState f =
    Assembly.quotientMap (hitProj path) ≫ iterateCover q ≫ snd _ _ ≫ fst _ _
  history_length : history ≫ states f ≫ ListObject.length =
    Assembly.quotientMap (hitProj path) ≫ iterateCover q ≫ fst _ _
  /-- The stream over the successful paths which presents the terminal observation. -/
  terminal : hitAssembly path ⟶ streams.{u, v} p
  terminal_spec : streamClassifier terminal = (Subobject.pullback (lift (history ≫ finalOutput f)
    (Assembly.quotientMap (hitProj path) ≫ iterateCover q ≫ snd _ _ ≫ snd _ _))).obj
      (holdsAt truthRepresentation (sigmaTruth.{u, v} p) Y)

/-- **The evidence exists** over every partitioned parameter assembly. -/
theorem exists_feedbackEvidence [Assembly.IsPartitioned P] :
    Nonempty (FeedbackEvidence hb f q) := by
  let g := pathMap (modelNumerals.{u, v} p) rosoliniDominance hb f
  let r := iterateCover q ≫ ((modelNumerals.{u, v} p).N ◁ fst X _)
  obtain ⟨α, hα⟩ := exists_stream_of_semidecidable _
    (semidecidable_pullback r (Partial.extent_admissible g))
  -- The history over a hit.
  have hit := factors_of_hit α (𝟙 _)
  rw [hα, Category.id_comp, pullback_factors_iff, Partial.factors_extent] at hit
  obtain ⟨y, hy⟩ := hit
  have e : Assembly.quotientMap (hitProj α) ≫ r =
      lift (Assembly.quotientMap (hitProj α) ≫ iterateCover q ≫ fst _ _)
        (Assembly.quotientMap (hitProj α) ≫ iterateCover q ≫ snd _ _ ≫ fst _ _) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp only [r, Category.assoc, whiskerLeft_fst, lift_fst]
    · simp only [r, Category.assoc, whiskerLeft_snd, lift_snd]
  rw [e] at hy
  obtain ⟨l, hl, hn⟩ := (pathMap_value _ hb f _ _ y).mp hy
  obtain ⟨β, hβ⟩ := exists_stream_of_semidecidable (V := hitAssembly α) _
    (semidecidable_pullback (lift (mkHistory hl ≫ finalOutput f)
      (Assembly.quotientMap (hitProj α) ≫ iterateCover q ≫ snd _ _ ≫ snd _ _))
      (holdsAt_admissible (ρ := truthRepresentation) (σ := sigmaTruth.{u, v} p) (Y := Y)))
  exact ⟨⟨α, hα, mkHistory hl, mkHistory_initial hl,
    by rw [← Category.assoc, mkHistory_states, hn], β, hβ⟩⟩

namespace FeedbackEvidence

variable {hb f q} (E : FeedbackEvidence hb f q)

/-- **The combined stream**: guarded flattening of the path and the terminal observation, dovetailed
with the number of interface states. -/
def stream : P ⟶ streams.{u, v} p := dovetail (guardedFlatten E.path E.terminal)

/-- **The witness translations of §25 retain the finite path and the terminal observation
witness**: the hits of the combined stream are the hits of the terminal stream over the successful
paths, by mutually inverse tracked maps. -/
def witnessIso : hitAssembly E.stream ≅ hitAssembly E.terminal :=
  dovetailIso (guardedFlatten E.path E.terminal) ≪≫ guardedIso E.path E.terminal

/-- The translation lies over the names of the parameters. -/
theorem witnessIso_proj : E.witnessIso.hom ≫ hitProj E.terminal ≫ hitProj E.path ≫
    Assembly.fst P (numerals.{u, v} p) = hitProj E.stream :=
  Assembly.Hom.ext fun _ => rfl

/-- **The combined stream presents the semidecidable observation `(Tr^U(f))* u` at `x`.** -/
theorem stream_presents : streamClassifier E.stream = (Subobject.pullback q).obj
    (truthSet truthRepresentation (transformer (σ := sigmaTruth.{u, v} p) rosoliniDominance
      (traceMap rosoliniDominance hb modelNumerals_overt f))) := by
  have hc : ∀ {T : RealizabilityObject.{u, max u v} p} (c : T ⟶ Assembly.quotientObject P),
      ((Subobject.pullback q).obj (truthSet truthRepresentation (transformer
        (σ := sigmaTruth.{u, v} p) rosoliniDominance
          (traceMap rosoliniDominance hb modelNumerals_overt f)))).Factors c ↔
      ∃ y : T ⟶ Y, ((c ≫ q) ≫ fst _ _) ≫
        traceMap rosoliniDominance hb modelNumerals_overt f = y ≫ (L Y).defined ∧
          Observes truthRepresentation y ((c ≫ q) ≫ snd _ _) := by
    intro T c
    rw [pullback_factors_iff, show c ≫ q = lift ((c ≫ q) ≫ fst _ _) ((c ≫ q) ≫ snd _ _) by
      rw [← comp_lift, lift_fst_snd, Category.comp_id], factors_truthSet, observes_transformer]
    simp only [lift_fst, lift_snd]
  have cover_fst : Assembly.quotientMap (Assembly.fst P (numerals.{u, v} p)) ≫ q =
      iterateCover q ≫ snd _ _ := (iterateCover_pullback q).w.symm
  have hproj : ∀ {Q R S : Assembly.{u, max u v} p} (g : Q ⟶ R) (h : R ⟶ S),
      Assembly.quotientMap (g ≫ h) = Assembly.quotientMap g ≫ Assembly.quotientMap h :=
    fun g h => Assembly.embedding.map_comp g h
  refine eq_of_holds fun T c => ?_
  rw [hc]
  constructor
  · intro h
    -- The path and the terminal witness of a hit.
    obtain ⟨S, e, he, a, ha⟩ := locally_hit E.stream h
    have := he
    refine (hc c).mp (holds_of_cover e ((hc _).mpr ?_))
    let b := a ≫ Assembly.quotientMap E.witnessIso.hom
    have hb' : b ≫ Assembly.quotientMap (hitProj E.terminal) ≫
        Assembly.quotientMap (hitProj E.path) ≫
          Assembly.quotientMap (Assembly.fst P (numerals.{u, v} p)) = e ≫ c := by
      rw [← ha, ← E.witnessIso_proj, hproj, hproj, hproj, Category.assoc]
    let d := b ≫ Assembly.quotientMap (hitProj E.terminal)
    have hq : (e ≫ c) ≫ q =
        d ≫ Assembly.quotientMap (hitProj E.path) ≫ iterateCover q ≫ snd _ _ := by
      rw [← hb', ← cover_fst]
      simp only [d, Category.assoc]
    have ht := factors_of_hit E.terminal b
    rw [E.terminal_spec, pullback_factors_iff, factors_comp] at ht
    refine ⟨(d ≫ E.history) ≫ finalOutput f, ?_, ?_⟩
    · have k := (valid_states f).comp (d ≫ E.history)
      rw [← Category.assoc] at k
      have i : ((e ≫ c) ≫ q) ≫ fst _ _ = (d ≫ E.history) ≫ initialState f := by
        rw [hq, Category.assoc d E.history, E.history_initial]
        simp only [Category.assoc]
      refine (traceMap_iff rosoliniDominance hb modelNumerals_overt f _ _).mpr
        ⟨(d ≫ E.history) ≫ states f, ?_⟩
      rw [i]
      exact k
    · rw [hq]
      simpa only [d, Category.assoc] using ht
  · rintro ⟨y, hy, ho⟩
    obtain ⟨n, hn⟩ := (traceMap_iff_pathMap rosoliniDominance hb f modelNumerals_overt _ _).mp hy
    -- The parameter with the number of interface states.
    let a := (iterateCover_pullback q).lift (lift n (c ≫ q)) c (lift_snd _ _)
    have ha₁ : a ≫ iterateCover q = lift n (c ≫ q) := (iterateCover_pullback q).lift_fst _ _ _
    have ha₂ : a ≫ Assembly.quotientMap (Assembly.fst P (numerals.{u, v} p)) = c :=
      (iterateCover_pullback q).lift_snd _ _ _
    have hp : (streamClassifier E.path).Factors a := by
      rw [E.path_spec, pullback_factors_iff, Partial.factors_extent]
      refine ⟨y, ?_⟩
      rw [← Category.assoc, ha₁, lift_whiskerLeft]
      exact hn
    obtain ⟨S, e, he, a', ha'⟩ := locally_hit E.path hp
    have := he
    -- The history over this hit has the output `y`.
    have hout : (a' ≫ E.history) ≫ finalOutput f = e ≫ y := by
      have k := (valid_states f).comp (a' ≫ E.history)
      have i : (a' ≫ E.history) ≫ initialState f = e ≫ (c ≫ q) ≫ fst _ _ := by
        rw [Category.assoc, E.history_initial, ← Category.assoc, ha', Category.assoc,
          ← Category.assoc a, ha₁, lift_snd_assoc]
      have k₁ := (traceMap_iff rosoliniDominance hb modelNumerals_overt f
        ((a' ≫ E.history) ≫ initialState f) _).mpr ⟨_, by rwa [← Category.assoc] at k⟩
      rw [i, Category.assoc, hy, ← Category.assoc] at k₁
      exact ((cancel_mono _).mp k₁).symm
    have ht : (streamClassifier E.terminal).Factors a' := by
      rw [E.terminal_spec, pullback_factors_iff, factors_comp, ← Category.assoc, hout,
        ← Category.assoc, ha', Category.assoc, ← Category.assoc a, ha₁, lift_snd_assoc]
      exact ho.comp e
    obtain ⟨S', e', he', b, hb'⟩ := locally_hit E.terminal ht
    have := he'
    refine holds_of_cover e (holds_of_cover e' ?_)
    have k := factors_of_hit E.stream (b ≫ Assembly.quotientMap E.witnessIso.inv)
    have i : E.witnessIso.inv ≫ hitProj E.stream =
        hitProj E.terminal ≫ hitProj E.path ≫ Assembly.fst P (numerals.{u, v} p) := by
      rw [← E.witnessIso_proj, Iso.inv_hom_id_assoc]
    rw [Category.assoc, ← hproj, i, hproj, hproj, ← Category.assoc, hb', Category.assoc,
      ← Category.assoc a', ha', Category.assoc, ha₂] at k
    exact k

end FeedbackEvidence

/-- **Corollary 34.16, realizability clause.** Initial states and semidecidable observations have a
projective presentation. Over every such presentation there is evidence, consisting of a stream for
the finite successful paths and a stream for the terminal observation, whose combined stream
presents the semidecidable observation of feedback; its hits are the pairs of a finite path and a
witness of the terminal observation, by mutually inverse tracked maps over the names of the
parameters. -/
theorem feedback_finite_evidence :
    (∃ (P : Assembly.{u, max u v} p)
      (q : Assembly.quotientObject P ⟶ X ⊗ Obs (sigmaTruth.{u, v} p) Y),
      Assembly.IsPartitioned P ∧ IsRegularEpi q) ∧
    ∀ (P : Assembly.{u, max u v} p) [Assembly.IsPartitioned P]
      (q : Assembly.quotientObject P ⟶ X ⊗ Obs (sigmaTruth.{u, v} p) Y),
      ∃ E : FeedbackEvidence hb f q,
        streamClassifier E.stream = (Subobject.pullback q).obj
          (truthSet truthRepresentation (transformer (σ := sigmaTruth.{u, v} p) rosoliniDominance
            (traceMap rosoliniDominance hb modelNumerals_overt f))) ∧
        ∃ e : hitAssembly E.stream ≅ hitAssembly E.terminal,
          e.hom ≫ hitProj E.terminal ≫ hitProj E.path ≫ Assembly.fst P (numerals.{u, v} p) =
            hitProj E.stream := by
  refine ⟨?_, fun P _ q => ?_⟩
  · obtain ⟨c⟩ := exists_partitionedPresentation (X ⊗ Obs (sigmaTruth.{u, v} p) Y)
    exact ⟨c.base, c.quotient, c.partitioned, c.regularEpi⟩
  · obtain ⟨E⟩ := exists_feedbackEvidence hb f q
    exact ⟨E, E.stream_presents, E.witnessIso, E.witnessIso_proj⟩

end Relative

end EffectiveDomainTheory
