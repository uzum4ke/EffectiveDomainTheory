import EffectiveDomainTheory.Semidecidability.ModestLift
import EffectiveDomainTheory.Semidecidability.RelativeHitNaturality

/-!
# Finite-hit classification and the Rosolini dominance without external choice (§4)

Theorems 4.14 and 4.15 lift through the modest stream object `2ᴺ ↠ Σ` by Lemma 4.6, and cover
arbitrary objects by the canonical covers `{(x, n) : n ∈ E(x, x)}` of Remark 4.5. Everything
here is stated for a nondegenerate relative algebra, so for `K₁`; the modules
`RelativeModest`, `RelativeHitNaturality` and `RelativeDominance` prove the same statements for
every relative algebra through upstream projectivity.

* **Theorem 4.14**. `ChoiceFree.exists_stream_of_map`: the stream presenting a map
  `X_ρ → Σ`. `ChoiceFree.finiteHitClassification`: the correspondence with invariant streams
  modulo support. It selects no stream: the class of presenting streams is unique
  (`existsUnique_streamClass`), and so is the map a stream presents (`existsUnique_map`).
  `ChoiceFree.finiteHitClassification_natural`: naturality in tracked maps.
* **Theorem 4.15**. `ChoiceFree.rosoliniDominance` and `ChoiceFree.numerals_overt`. The
  composite stream of `assembly_domain_comp` names the realizer and the element extracted from
  a hit by unique-value comprehension: application is deterministic and the mono is injective.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v

namespace EffectiveDomainTheory.Relative.ChoiceFree

open EffectiveTopos EffectiveTopos.Computability EffectiveTopos.Realizability
open EffectiveTopos.RealizabilityObject EffectiveTopos.Partiality
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory
open Programs

variable {A : Type u} {p : RelativePCA A} [Nontrivial A]

/-! ## Theorem 4.14 -/

section Classification

variable {ρ τ : PER A} {b : A}

/-- **Theorem 4.14**: every map `X_ρ → Σ` is presented by an invariant stream family on `P_ρ`,
lifted by Lemma 4.6 through the modest stream object. -/
theorem exists_stream_of_map (f : Assembly.quotientObject (perAssembly.{u, v} (p := p) ρ) ⟶
    sigmaObject.{u, v} p) :
    ∃ θ : perCover.{u, v} (p := p) ρ ⟶ streams.{u, v} p, SupportInvariant ρ θ ∧
      Assembly.quotientMap θ ≫ presentStream p = Assembly.quotientMap (perQuotient ρ) ≫ f := by
  obtain ⟨θ, hθ⟩ := exists_stream_lift (Assembly.quotientMap (perQuotient ρ) ≫ f)
  refine ⟨θ, ?_, hθ⟩
  obtain ⟨Q, hQ, hS⟩ := rawPresentation (classifiedSubobject (f ≫ (sigmaTruth p).arrow))
  have hcl : streamClassifier θ = denoteRaw (fun c a => Q c (perQuotient ρ a)) := by
    have hS' : denoteRaw Q = classifiedSubobject (f ≫ (sigmaTruth p).arrow) := hS
    rw [← denoteRaw_pullback, hS', ← classifiedSubobject_comp, streamClassifier,
      ← presentStream_arrow, ← Category.assoc, hθ, Category.assoc]
  intro a b hab ha
  have hq : perQuotient ρ a = perQuotient ρ b := (perQuotient_eq_iff ρ a b).mpr hab
  rw [streamClassifier_eq_pred θ Q hcl] at ha ⊢
  rwa [← hq]

variable (ρ) in
/-- The class of streams presenting a map is unique: presenting streams have the same support. -/
theorem existsUnique_streamClass
    (f : Assembly.quotientObject (perAssembly.{u, v} (p := p) ρ) ⟶ sigmaObject.{u, v} p) :
    ∃! c : Quotient (invariantStreamSetoid.{u, v} (p := p) ρ),
      ∃ (θ : perCover.{u, v} (p := p) ρ ⟶ streams.{u, v} p) (hθ : SupportInvariant ρ θ),
        c = Quotient.mk _ ⟨θ, hθ⟩ ∧
          Assembly.quotientMap θ ≫ presentStream p = Assembly.quotientMap (perQuotient ρ) ≫ f := by
  obtain ⟨θ, hθ, hpres⟩ := exists_stream_of_map f
  refine ⟨Quotient.mk _ ⟨θ, hθ⟩, ⟨θ, hθ, rfl, hpres⟩, ?_⟩
  rintro c ⟨η, hη, rfl, hηpres⟩
  exact Quotient.sound ((map_eq_iff_hit_eq hηpres.symm hpres.symm).mp rfl)

omit [Nontrivial A] in
/-- The map presented by an invariant stream is unique: the cover `P_ρ ↠ X_ρ` is epic. -/
theorem existsUnique_map (θ : {θ : perCover.{u, v} (p := p) ρ ⟶ streams.{u, v} p //
    SupportInvariant ρ θ}) :
    ∃! f : Assembly.quotientObject (perAssembly.{u, v} (p := p) ρ) ⟶ sigmaObject.{u, v} p,
      Assembly.quotientMap (perQuotient ρ) ≫ f =
        Assembly.quotientMap θ.val ≫ presentStream p := by
  obtain ⟨f, hf⟩ := exists_map_of_stream θ.property
  exact ⟨f, hf, fun g hg => (cancel_epi (Assembly.quotientMap (perQuotient ρ))).mp
    (hg.trans hf.symm)⟩

variable (ρ) in
/-- **Theorem 4.14** (finite-hit classification). Maps `X_ρ → Σ` correspond to tracked streams
on `P_ρ` with `ρ`-invariant hit support, modulo equality of supports. Both directions are
defined by unique-value comprehension; no stream is selected. -/
def finiteHitClassification :
    (Assembly.quotientObject (perAssembly.{u, v} (p := p) ρ) ⟶ sigmaObject.{u, v} p) ≃
      Quotient (invariantStreamSetoid.{u, v} (p := p) ρ) where
  toFun f := uniqueChoice (existsUnique_streamClass ρ f)
  invFun := Quotient.lift (fun θ => uniqueChoice (existsUnique_map θ)) (fun θ η h =>
    (map_eq_iff_hit_eq (uniqueChoice_spec (existsUnique_map θ))
      (uniqueChoice_spec (existsUnique_map η))).mpr h)
  left_inv f := by
    obtain ⟨θ, hθ, hc, hpres⟩ := uniqueChoice_spec (existsUnique_streamClass ρ f)
    change Quotient.lift _ _ (uniqueChoice (existsUnique_streamClass ρ f)) = f
    rw [hc]
    exact uniqueChoice_eq (existsUnique_map ⟨θ, hθ⟩) hpres.symm
  right_inv c := by
    induction c using Quotient.inductionOn with
    | h θ =>
      change uniqueChoice (existsUnique_streamClass ρ (uniqueChoice (existsUnique_map θ))) = _
      exact uniqueChoice_eq _
        ⟨θ.val, θ.property, rfl, (uniqueChoice_spec (existsUnique_map θ)).symm⟩

theorem finiteHitClassification_spec (f : Assembly.quotientObject
    (perAssembly.{u, v} (p := p) ρ) ⟶ sigmaObject.{u, v} p)
    (θ : perCover.{u, v} (p := p) ρ ⟶ streams.{u, v} p) (hθ : SupportInvariant ρ θ)
    (h : Assembly.quotientMap θ ≫ presentStream p = Assembly.quotientMap (perQuotient ρ) ≫ f) :
    finiteHitClassification ρ f = Quotient.mk _ ⟨θ, hθ⟩ :=
  uniqueChoice_eq (existsUnique_streamClass ρ f) ⟨θ, hθ, rfl, h⟩

/-- **Theorem 4.14**, naturality: the classification commutes with precomposition by a tracked
map `perMap b : X_ρ → X_τ`, acting on streams by substituting the output name. -/
theorem finiteHitClassification_natural (h : PER.Tracker p ρ τ b)
    (f : Assembly.quotientObject (perAssembly.{u, v} (p := p) τ) ⟶ sigmaObject.{u, v} p) :
    finiteHitClassification ρ (Assembly.quotientMap (perMap ρ τ b h) ≫ f) =
      precomposeStreams h (finiteHitClassification τ f) := by
  obtain ⟨θ, hθ, hc, hpres⟩ := uniqueChoice_spec (existsUnique_streamClass τ f)
  change _ = precomposeStreams h (uniqueChoice (existsUnique_streamClass τ f))
  rw [hc]
  exact (finiteHitClassification_spec _ _ (hθ.comp h) (presents_perMap h hpres)).trans rfl

end Classification

/-! ## Theorem 4.15 -/

/-- **Theorem 4.15**, choice-free, the assembly case of dependent composition. The stream for
`n` is `α`; the stream for `m`, lifted along the extracted witnesses of `α`-hits, is `β`. The
guarded composite `γ` presents the domain of `m ≫ n`. -/
theorem assembly_domain_comp {U V X : Assembly.{u, max u v} p} (m : U ⟶ V) (n : V ⟶ X)
    [Mono m] [Mono n] (hm : Semidecidable p (Subobject.mk (Assembly.quotientMap m)))
    (hn : Semidecidable p (Subobject.mk (Assembly.quotientMap n))) :
    Semidecidable p (Subobject.mk (Assembly.quotientMap (m ≫ n))) := by
  rw [mk_quotientMap_eq] at hm hn ⊢
  obtain ⟨θ, hθ⟩ := (ChoiceFree.semidecidable_denoteRaw_iff _).mp hm
  obtain ⟨η, hη⟩ := (ChoiceFree.semidecidable_denoteRaw_iff _).mp hn
  obtain ⟨tη, htηB, htη⟩ := stream_family_name η
  obtain ⟨rη, hrηB, hrη⟩ := hη.witness
  obtain ⟨tθ, htθB, htθ⟩ := stream_family_name θ
  obtain ⟨rθ, hrθB, hrθ⟩ := hθ.witness
  have ninj := (Assembly.mono_iff_injective n).mp inferInstance
  -- The extracted realizer and element are unique: application is deterministic and `n` is
  -- monic. Unique-value comprehension names them.
  have huniq : ∀ a x (h : X.realizes a x) i,
      streamBits p (η (coverPoint a x h)) i = true →
        ∃! cu : A × V, cu.1 ∈ p.app rη (p.pair a (numeral p i)) ∧ V.realizes cu.1 cu.2 ∧
          n cu.2 = x := by
    intro a x h i hi
    obtain ⟨c, hc, u, hu, hnu⟩ := hrη a x h i hi
    refine ⟨(c, u), ⟨hc, hu, hnu⟩, ?_⟩
    rintro ⟨c', u'⟩ ⟨hc', -, hnu'⟩
    obtain rfl := Part.mem_unique hc hc'
    exact Prod.ext rfl (ninj (hnu'.trans hnu.symm))
  obtain ⟨c, v, hc, hv, hnv⟩ : ∃ (c : ∀ a x (h : X.realizes a x) i,
        streamBits p (η (coverPoint a x h)) i = true → A)
      (v : ∀ a x (h : X.realizes a x) i, streamBits p (η (coverPoint a x h)) i = true → V),
      (∀ a x h i hi, c a x h i hi ∈ p.app rη (p.pair a (numeral p i))) ∧
      (∀ a x h i hi, V.realizes (c a x h i hi) (v a x h i hi)) ∧
      (∀ a x h i hi, n (v a x h i hi) = x) :=
    ⟨fun a x h i hi => (uniqueChoice (huniq a x h i hi)).1,
      fun a x h i hi => (uniqueChoice (huniq a x h i hi)).2,
      fun a x h i hi => (uniqueChoice_spec (huniq a x h i hi)).1,
      fun a x h i hi => (uniqueChoice_spec (huniq a x h i hi)).2.1,
      fun a x h i hi => (uniqueChoice_spec (huniq a x h i hi)).2.2⟩
  let γfun (y : Assembly.partitionedCover X) (k : ℕ) : Bool :=
    if hi : streamBits p (η y) (diag k).1 = true then
      streamBits p (θ (coverPoint (c _ _ y.property _ hi) (v _ _ y.property _ hi)
        (hv _ _ y.property _ hi))) (diag k).2
    else false
  have spec (y : Assembly.partitionedCover X) :
      StreamName p (compositeAt p tη rη tθ y.val.1) (γfun y) := by
    obtain ⟨cη, hcη, hcηs⟩ := htη y.val.1 y rfl
    intro k
    by_cases hi : streamBits p (η y) (diag k).1 = true
    · obtain ⟨e, he, hes⟩ := htθ (c _ _ y.property _ hi)
        (coverPoint _ _ (hv _ _ y.property _ hi)) rfl
      rw [app_compositeAt_true p k (Part.eq_some_iff.mpr hcη) (by rw [hcηs, hi])
        (Part.eq_some_iff.mpr (hc _ _ y.property _ hi)) (Part.eq_some_iff.mpr he), hes]
      simp only [γfun, hi, ↓reduceDIte]
    · have hf : streamBits p (η y) (diag k).1 = false := by simpa using hi
      rw [app_compositeAt_false p k (Part.eq_some_iff.mpr hcη) (by rw [hcηs, hf])]
      simp only [γfun, hf, Bool.false_eq_true, ↓reduceDIte]
  let γ : Assembly.partitionedCover X ⟶ streams.{u, v} p :=
    { toFun := fun y => mkStream (γfun y) ⟨_, spec y⟩
      tracked := ⟨compositeCode p tη rη tθ, compositeCode_mem p htηB hrηB htθB, by
        rintro a y rfl
        exact ⟨_, by rw [app_compositeCode]; exact Part.mem_some _,
          (streams_realizes_iff _ _).mpr (spec y)⟩⟩ }
  refine (ChoiceFree.semidecidable_denoteRaw_iff _).mpr ⟨γ, ⟨⟨compositeWitnessCode p rη rθ,
    compositeWitnessCode_mem p hrηB hrθB, ?_⟩, ?_⟩⟩
  · intro a x h k hk
    change γfun (coverPoint a x h) k = true at hk
    by_cases hi : streamBits p (η (coverPoint a x h)) (diag k).1 = true
    · simp only [γfun, hi, ↓reduceDIte] at hk
      obtain ⟨d, hd, u, hu, hmu⟩ := hrθ _ _ (hv a x h _ hi) _ hk
      refine ⟨d, ?_, u, hu, ?_⟩
      · rw [app_compositeWitnessCode p k (Part.eq_some_iff.mpr (hc a x h _ hi))]
        exact hd
      · change n (m u) = x
        rw [hmu]
        exact hnv a x h _ hi
    · have hf : streamBits p (η (coverPoint a x h)) (diag k).1 = false := by simpa using hi
      simp only [γfun, hf, Bool.false_eq_true, ↓reduceDIte] at hk
  · rintro a x h ⟨d, u, hu, hux⟩
    have hnx : ∃ c', fiberPred n c' x := by
      obtain ⟨c', hc'⟩ := V.inhabited (m u)
      exact ⟨c', m u, hc', hux⟩
    obtain ⟨i, hi⟩ := hη.support a x h hnx
    have hvm : v a x h i hi = m u := ninj ((hnv a x h i hi).trans hux.symm)
    obtain ⟨j, hj⟩ := hθ.support _ _ (hv a x h i hi) ⟨d, u, hu, hvm.symm⟩
    obtain ⟨k, hk⟩ := diag_surjective (i, j)
    refine ⟨k, ?_⟩
    change γfun (coverPoint a x h) k = true
    have key : ∀ q : ℕ × ℕ, q = (i, j) →
        ∀ hi' : streamBits p (η (coverPoint a x h)) q.1 = true,
          streamBits p (θ (coverPoint (c a x h q.1 hi') (v a x h q.1 hi')
            (hv a x h q.1 hi'))) q.2 = true := by
      rintro _ rfl _
      exact hj
    have hi' : streamBits p (η (coverPoint a x h)) (diag k).1 = true := by rw [hk]; exact hi
    simp only [γfun, hi', ↓reduceDIte]
    exact key _ hk hi'

/-- **Theorem 4.15**, choice-free: classified monos compose. Pull back along the canonical cover
`{(x, n) : n ∈ E(x, x)}` of Remark 4.5 and compose on assemblies. -/
theorem semidecidable_comp {U V X : RealizabilityObject.{u, max u v} p} (m : U ⟶ V) (n : V ⟶ X)
    [Mono m] [Mono n] (hm : Semidecidable p (Subobject.mk m))
    (hn : Semidecidable p (Subobject.mk n)) : Semidecidable p (Subobject.mk (m ≫ n)) := by
  obtain ⟨E⟩ := nonempty_equalityPrograms X
  have := isRegularEpi_equalityCoverMap X E
  obtain ⟨B, b, hb, k, outer⟩ := exists_assembly_baseChange n (equalityCoverMap X E)
  obtain ⟨D, a, ha, l, inner⟩ := exists_assembly_baseChange m k
  have localDomain {E Y Z W : RealizabilityObject.{u, max u v} p} {i : E ⟶ Y} {j : Z ⟶ W}
      [Mono i] [Mono j] {f : Z ⟶ E} {g : W ⟶ Y} (sq : IsPullback f j i g)
      (h : Semidecidable p (Subobject.mk i)) : Semidecidable p (Subobject.mk j) := by
    rw [← Subobject.pullback_obj_mk sq]
    exact semidecidable_pullback g h
  apply semidecidable_of_cover (equalityCoverMap X E)
  rw [Subobject.pullback_obj_mk (inner.paste_vert outer)]
  change Semidecidable p (Subobject.mk (Assembly.embedding.map a ≫ Assembly.embedding.map b))
  have he := Subobject.mk_eq_mk_of_comm (Assembly.embedding.map (a ≫ b))
    (Assembly.embedding.map a ≫ Assembly.embedding.map b) (Iso.refl _) (by simp)
  rw [← he]
  exact assembly_domain_comp a b (localDomain inner hm) (localDomain outer hn)

theorem assembly_top (X : Assembly.{u, max u v} p) :
    Semidecidable p (⊤ : Subobject (Assembly.quotientObject X)) := by
  rw [← contextDenote_top]
  change Semidecidable p (denoteRaw X.realizes)
  refine (ChoiceFree.semidecidable_denoteRaw_iff _).mpr
    ⟨Assembly.const _ (trueStream p) trueStream_permitted, ⟨⟨p.first, RelativePCA.first_mem,
      fun a x h _ _ => ⟨a, by simp, h⟩⟩, fun _ _ _ _ => ⟨0, rfl⟩⟩⟩

theorem semidecidable_top (X : RealizabilityObject.{u, max u v} p) :
    Semidecidable p (⊤ : Subobject X) := by
  obtain ⟨E⟩ := nonempty_equalityPrograms X
  have := isRegularEpi_equalityCoverMap X E
  apply semidecidable_of_cover (equalityCoverMap X E)
  rw [Subobject.pullback_top]
  exact assembly_top _


/-- **Theorem 4.15**, first part, without external choice: the canonical Rosolini object of
`RT(B, A)` is a dominance. -/
theorem rosoliniDominance : IsDominance truthRepresentation (sigmaTruth.{u, v} p) where
  total := semidecidable_top
  comp := semidecidable_comp

/-- Existential quantification along `N`, on an assembly: `γₚ(⟨n, k⟩) = α_(p,n)(k)`. -/
theorem assembly_exists_numerals {P : Assembly.{u, max u v} p}
    (S : Subobject (Assembly.quotientObject (Assembly.product P (numerals.{u, v} p))))
    (hS : Semidecidable p S) :
    Semidecidable p ((Subobject.«exists»
      (Assembly.quotientMap (Assembly.fst P (numerals.{u, v} p)))).obj S) := by
  obtain ⟨Q, hQ, rfl⟩ := rawPresentation S
  rw [← contextDenote_exists]
  change Semidecidable p (denoteRaw (existsAlong (Assembly.fst P (numerals p)) Q))
  change Semidecidable p (denoteRaw Q) at hS
  obtain ⟨θ, hθ⟩ := (ChoiceFree.semidecidable_denoteRaw_iff _).mp hS
  obtain ⟨tθ, htθB, htθ⟩ := stream_family_name θ
  obtain ⟨rθ, hrθB, hrθ⟩ := hθ.witness
  let lift (y : Assembly.partitionedCover P) (n : ℕ) :
      Assembly.partitionedCover (Assembly.product P (numerals.{u, v} p)) :=
    coverPoint (p.pair y.val.1 (numeral p n)) (y.val.2, ULift.up n)
      ⟨_, _, rfl, y.property, rfl⟩
  let γfun (y : Assembly.partitionedCover P) (k : ℕ) : Bool :=
    streamBits p (θ (lift y (diag k).1)) (diag k).2
  have spec (y : Assembly.partitionedCover P) : StreamName p (existsAt p tθ y.val.1) (γfun y) := by
    intro k
    obtain ⟨e, he, hes⟩ := htθ _ (lift y (diag k).1) rfl
    rw [app_existsAt p k (Part.eq_some_iff.mpr he), hes]
  let γ : Assembly.partitionedCover P ⟶ streams.{u, v} p :=
    { toFun := fun y => mkStream (γfun y) ⟨_, spec y⟩
      tracked := ⟨existsCode p tθ, existsCode_mem p htθB, by
        rintro a y rfl
        exact ⟨_, by rw [app_existsCode]; exact Part.mem_some _,
          (streams_realizes_iff _ _).mpr (spec y)⟩⟩ }
  refine (ChoiceFree.semidecidable_denoteRaw_iff _).mpr ⟨γ, ⟨⟨existsWitnessCode p rθ,
    existsWitnessCode_mem p hrθB, ?_⟩, ?_⟩⟩
  · intro a x h k hk
    obtain ⟨d, hd, hQd⟩ := hrθ _ _ _ _ hk
    exact ⟨d, by rw [app_existsWitnessCode]; exact hd, _, rfl, hQd⟩
  · rintro a x h ⟨d, ⟨x', n⟩, hx', hQ'⟩
    have hx : x' = x := hx'
    subst hx
    obtain ⟨j, hj⟩ := hθ.support _ _ (lift (coverPoint a x' h) n.down).property ⟨d, hQ'⟩
    obtain ⟨k, hk⟩ := diag_surjective (n.down, j)
    refine ⟨k, ?_⟩
    have key : ∀ q : ℕ × ℕ, q = (n.down, j) →
        streamBits p (θ (lift (coverPoint a x' h) q.1)) q.2 = true := by
      rintro _ rfl
      exact hj
    exact key _ hk


theorem semidecidable_exists_numerals {X : RealizabilityObject.{u, max u v} p}
    (S : Subobject (product X (numeralObject.{u, v} p))) (hS : Semidecidable p S) :
    Semidecidable p ((Subobject.«exists» (productFst X (numeralObject p))).obj S) := by
  obtain ⟨E⟩ := nonempty_equalityPrograms X
  have := isRegularEpi_equalityCoverMap X E
  let q := equalityCoverMap X E
  apply semidecidable_of_cover q
  rw [subobject_exists_beckChevalley (numeralCover_pullback q)]
  exact assembly_exists_numerals _ (semidecidable_pullback _ hS)

/-- **Theorem 4.15**, second part, without external choice: `N` is Σ-overt in `RT(B, A)`. -/
theorem numerals_overt :
    Overt truthRepresentation (sigmaTruth.{u, v} p) (numeralObject.{u, v} p) := by
  intro X
  rw [← braiding_hom_fst (numeralObject p) X]
  exact (preservesSemidecidable_iso (β_ (numeralObject p) X).hom).comp
    semidecidable_exists_numerals

end EffectiveDomainTheory.Relative.ChoiceFree
