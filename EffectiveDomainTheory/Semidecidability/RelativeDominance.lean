import EffectiveDomainTheory.Semidecidability.RelativeFiniteHits
import EffectiveTopos.Topos.QuantifierSubstitution
import EffectiveTopos.ExactCompletion.EmbeddingLimits

/-!
# The Rosolini dominance and overtness of `N` in `RT(B, A)` (Theorem 4.15)

* `Programs.guardTerm`: guarded evaluation. A branch is evaluated only when the Boolean guard
  selects it.
* `Programs.compositeCode`: the guarded composite of Theorem 4.15,
  `γₚ(⟨n, k⟩) = β_(p,n)(k)` if `αₚ(n) = 1` and `0` otherwise. Here `⟨n, k⟩` is decoded by the
  pair enumeration `diag`.
* `assembly_domain_comp`: on assemblies, the guarded composite presents the composite domain.
  Witnesses are extracted uniformly from a hit, and support follows from monicity.
* `rosoliniDominance`: Σ is a dominance in `RT(B, A)`. Projective covers and base change
  transport the assembly argument to arbitrary objects.
* `assembly_exists_numerals`: the stream `γₚ(⟨n, k⟩) = α_(p,n)(k)` presents existential
  quantification along `N`.
* `numerals_overt`: `N` is Σ-overt.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v

namespace EffectiveDomainTheory

open EffectiveTopos EffectiveTopos.Computability
open PartialCombinatoryAlgebra (Term)

namespace Programs

variable {A : Type u} (p : RelativePCA A)

/-! ## Guarded evaluation -/

/-- `c (λx. t) (λx. e) K`: both branches are delayed, and the guard `c` selects one. -/
def guardTerm {V : Type*} [DecidableEq V] (x : V) (c t e : Term A V) : Term A V :=
  .app (.app (.app c (p.abstractTerm x t)) (p.abstractTerm x e)) (.atom p.k)

theorem evaluate_guardTerm {V : Type*} [DecidableEq V] (x : V) (env : V → A) (c t e : Term A V)
    (b : Bool) (hc : p.evaluate env c = Part.some (bit p b)) :
    p.evaluate env (guardTerm p x c t e) =
      p.evaluate (Function.update env x p.k) (if b then t else e) := by
  cases b
  · simp [guardTerm, PartialCombinatoryAlgebra.evaluate, hc, p.app_abstract]
  · simp [guardTerm, PartialCombinatoryAlgebra.evaluate, hc, p.app_abstract, p.kApply_spec,
      p.app_kApply]

theorem atoms_guardTerm {V : Type*} [DecidableEq V] (x : V) {c t e : Term A V}
    (hc : RelativePCA.AtomsIn p.permitted c) (ht : RelativePCA.AtomsIn p.permitted t)
    (he : RelativePCA.AtomsIn p.permitted e) :
    RelativePCA.AtomsIn p.permitted (guardTerm p x c t e) :=
  ⟨⟨⟨hc, RelativePCA_abstractTerm_atoms p x ht⟩, RelativePCA_abstractTerm_atoms p x he⟩,
    p.k_mem⟩

/-! ## The guarded composite stream -/

/-- Decoding of the stage argument `var 1` into `⟨n, k⟩`. -/
def stageTerm : Term A (Fin 3) := .app (.atom (diagCode p)) (.var 1)

/-- `λ a m. (tα a n) (λ_. (tβ (rα ⟨a, n⟩)) k) (λ_. 0) K`, where `⟨n, k⟩ = diag m`. -/
def compositeTerm (tα rα tβ : A) : Term A (Fin 3) :=
  guardTerm p 2 (.app (.app (.atom tα) (.var 0)) (.app (.atom p.first) (stageTerm p)))
    (.app (.app (.atom tβ)
      (.app (.atom rα) (Term.pair p.toPartialCombinatoryAlgebra (.var 0)
        (.app (.atom p.first) (stageTerm p)))))
      (.app (.atom p.second) (stageTerm p)))
    (.atom (bit p false))

def compositeCode (tα rα tβ : A) : A :=
  p.abstract 0 (fun _ => p.k) (p.abstractTerm 1 (compositeTerm p tα rα tβ))

/-- The stream name produced by `compositeCode` at the name `a`. -/
def compositeAt (tα rα tβ a : A) : A :=
  p.abstract 1 (Function.update (fun _ => p.k) 0 a) (compositeTerm p tα rα tβ)

theorem app_compositeCode (tα rα tβ a : A) :
    p.app (compositeCode p tα rα tβ) a = Part.some (compositeAt p tα rα tβ a) := by
  simp [compositeCode, compositeAt, p.app_abstract]

theorem compositeCode_mem {tα rα tβ : A} (htα : tα ∈ p.permitted) (hrα : rα ∈ p.permitted)
    (htβ : tβ ∈ p.permitted) : compositeCode p tα rα tβ ∈ p.permitted :=
  RelativePCA.abstract_mem _ (fun _ => p.k_mem) (RelativePCA_abstractTerm_atoms p _
    (atoms_guardTerm p _ ⟨⟨htα, trivial⟩, RelativePCA.first_mem, diagCode_mem p, trivial⟩
      ⟨⟨htβ, hrα, RelativePCA.AtomsIn.pair trivial
        ⟨RelativePCA.first_mem, diagCode_mem p, trivial⟩⟩,
        RelativePCA.second_mem, diagCode_mem p, trivial⟩
      (bit_mem p false)))

theorem app_compositeAt_false {tα rα tβ a c : A} (m : ℕ) (hc : p.app tα a = Part.some c)
    (hα : p.app c (numeral p (diag m).1) = Part.some (bit p false)) :
    p.app (compositeAt p tα rα tβ a) (numeral p m) = Part.some (bit p false) := by
  rw [compositeAt, p.app_abstract, compositeTerm,
    evaluate_guardTerm p _ _ _ _ _ false (by
      simp [stageTerm, PartialCombinatoryAlgebra.evaluate, hc, app_diagCode, numeralPair, hα])]
  simp [PartialCombinatoryAlgebra.evaluate]

theorem app_compositeAt_true {tα rα tβ a c b e : A} (m : ℕ) (hc : p.app tα a = Part.some c)
    (hα : p.app c (numeral p (diag m).1) = Part.some (bit p true))
    (hb : p.app rα (p.pair a (numeral p (diag m).1)) = Part.some b)
    (he : p.app tβ b = Part.some e) :
    p.app (compositeAt p tα rα tβ a) (numeral p m) = p.app e (numeral p (diag m).2) := by
  rw [compositeAt, p.app_abstract, compositeTerm,
    evaluate_guardTerm p _ _ _ _ _ true (by
      simp [stageTerm, PartialCombinatoryAlgebra.evaluate, hc, app_diagCode, numeralPair, hα])]
  simp [stageTerm, PartialCombinatoryAlgebra.evaluate, app_diagCode, numeralPair, hb, he]

/-- Witness extraction for the composite: `λ r. rβ ⟨rα ⟨r₁, n⟩, k⟩`, where `⟨n, k⟩ = diag r₂`. -/
def compositeWitnessCode (rα rβ : A) : A :=
  p.abstract (0 : Fin 1) (fun _ => p.k)
    (.app (.atom rβ) (Term.pair p.toPartialCombinatoryAlgebra
      (.app (.atom rα) (Term.pair p.toPartialCombinatoryAlgebra (.app (.atom p.first) (.var 0))
        (.app (.atom p.first) (.app (.atom (diagCode p)) (.app (.atom p.second) (.var 0))))))
      (.app (.atom p.second) (.app (.atom (diagCode p)) (.app (.atom p.second) (.var 0))))))

theorem compositeWitnessCode_mem {rα rβ : A} (hrα : rα ∈ p.permitted) (hrβ : rβ ∈ p.permitted) :
    compositeWitnessCode p rα rβ ∈ p.permitted :=
  RelativePCA.abstract_mem _ (fun _ => p.k_mem)
    ⟨hrβ, RelativePCA.AtomsIn.pair
      ⟨hrα, RelativePCA.AtomsIn.pair ⟨RelativePCA.first_mem, trivial⟩
        ⟨RelativePCA.first_mem, diagCode_mem p, RelativePCA.second_mem, trivial⟩⟩
      ⟨RelativePCA.second_mem, diagCode_mem p, RelativePCA.second_mem, trivial⟩⟩

theorem app_compositeWitnessCode {rα rβ a b : A} (m : ℕ)
    (hb : p.app rα (p.pair a (numeral p (diag m).1)) = Part.some b) :
    p.app (compositeWitnessCode p rα rβ) (p.pair a (numeral p m)) =
      p.app rβ (p.pair b (numeral p (diag m).2)) := by
  simp [compositeWitnessCode, p.app_abstract, PartialCombinatoryAlgebra.evaluate, app_diagCode,
    numeralPair, hb]

/-! ## Existential quantification along numerals -/

/-- `λ a m. tα ⟨a, n⟩ k`, where `⟨n, k⟩ = diag m`. -/
def existsTerm (tα : A) : Term A (Fin 2) :=
  .app (.app (.atom tα) (Term.pair p.toPartialCombinatoryAlgebra (.var 0)
      (.app (.atom p.first) (.app (.atom (diagCode p)) (.var 1)))))
    (.app (.atom p.second) (.app (.atom (diagCode p)) (.var 1)))

def existsCode (tα : A) : A := p.abstract 0 (fun _ => p.k) (p.abstractTerm 1 (existsTerm p tα))

def existsAt (tα a : A) : A := p.abstract 1 (Function.update (fun _ => p.k) 0 a) (existsTerm p tα)

theorem app_existsCode (tα a : A) : p.app (existsCode p tα) a = Part.some (existsAt p tα a) := by
  simp [existsCode, existsAt, p.app_abstract]

theorem existsCode_mem {tα : A} (htα : tα ∈ p.permitted) : existsCode p tα ∈ p.permitted :=
  RelativePCA.abstract_mem _ (fun _ => p.k_mem) (RelativePCA_abstractTerm_atoms p _
    ⟨⟨htα, RelativePCA.AtomsIn.pair trivial ⟨RelativePCA.first_mem, diagCode_mem p, trivial⟩⟩,
      RelativePCA.second_mem, diagCode_mem p, trivial⟩)

theorem app_existsAt {tα a e : A} (m : ℕ)
    (he : p.app tα (p.pair a (numeral p (diag m).1)) = Part.some e) :
    p.app (existsAt p tα a) (numeral p m) = p.app e (numeral p (diag m).2) := by
  simp [existsAt, existsTerm, p.app_abstract, PartialCombinatoryAlgebra.evaluate, app_diagCode,
    numeralPair, he]

/-- Witness extraction for `∃ n`: `λ r. rα ⟨⟨r₁, n⟩, k⟩`, where `⟨n, k⟩ = diag r₂`. -/
def existsWitnessCode (rα : A) : A :=
  p.abstract (0 : Fin 1) (fun _ => p.k)
    (.app (.atom rα) (Term.pair p.toPartialCombinatoryAlgebra
      (Term.pair p.toPartialCombinatoryAlgebra (.app (.atom p.first) (.var 0))
        (.app (.atom p.first) (.app (.atom (diagCode p)) (.app (.atom p.second) (.var 0)))))
      (.app (.atom p.second) (.app (.atom (diagCode p)) (.app (.atom p.second) (.var 0))))))

theorem existsWitnessCode_mem {rα : A} (hrα : rα ∈ p.permitted) :
    existsWitnessCode p rα ∈ p.permitted :=
  RelativePCA.abstract_mem _ (fun _ => p.k_mem)
    ⟨hrα, RelativePCA.AtomsIn.pair
      (RelativePCA.AtomsIn.pair ⟨RelativePCA.first_mem, trivial⟩
        ⟨RelativePCA.first_mem, diagCode_mem p, RelativePCA.second_mem, trivial⟩)
      ⟨RelativePCA.second_mem, diagCode_mem p, RelativePCA.second_mem, trivial⟩⟩

theorem app_existsWitnessCode (rα a : A) (m : ℕ) :
    p.app (existsWitnessCode p rα) (p.pair a (numeral p m)) =
      p.app rα (p.pair (p.pair a (numeral p (diag m).1)) (numeral p (diag m).2)) := by
  simp [existsWitnessCode, p.app_abstract, PartialCombinatoryAlgebra.evaluate, app_diagCode,
    numeralPair]

end Programs

namespace Relative

open EffectiveTopos.Realizability EffectiveTopos.RealizabilityObject EffectiveTopos.Partiality
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory
open Programs

variable {A : Type u} {p : RelativePCA A}

/-! ## Streams from names -/

/-- The stream with values `s`, given an ambient name for it. -/
def mkStream (s : ℕ → Bool) (h : ∃ a, StreamName p a s) : streams.{u, v} p where
  toFun n := ULift.up (s n.down)
  tracked := by
    obtain ⟨a, ha⟩ := h
    refine ⟨a, fun c n hc => ⟨bit p (s n.down), ?_, rfl⟩⟩
    rw [show c = numeral p n.down from hc, ha]
    exact Part.mem_some _

@[simp] theorem streamBits_mkStream (s : ℕ → Bool) (h : ∃ a, StreamName p a s) :
    streamBits p (mkStream s h) = s := rfl

/-! ## Domains of assembly monos -/

/-- `a` names an element of the domain of `m` lying over `x`. -/
def fiberPred {U X : Assembly.{u, max u v} p} (m : U ⟶ X) : Predicate (A := A) X :=
  fun a x => ∃ u, U.realizes a u ∧ m u = x

theorem mk_quotientMap_eq {U X : Assembly.{u, max u v} p} (m : U ⟶ X) [Mono m] :
    Subobject.mk (Assembly.quotientMap m) = denoteRaw (fiberPred m) :=
  (classified_fiberTruth m).symm

/-- Theorem 4.15, the assembly case of dependent composition. The stream for `n` is `α`; the
stream for `m`, lifted along the extracted witnesses of `α`-hits, is `β`. The guarded composite
`γ` presents the domain of `m ≫ n`. -/
theorem assembly_domain_comp {U V X : Assembly.{u, max u v} p} (m : U ⟶ V) (n : V ⟶ X)
    [Mono m] [Mono n] (hm : Semidecidable p (Subobject.mk (Assembly.quotientMap m)))
    (hn : Semidecidable p (Subobject.mk (Assembly.quotientMap n))) :
    Semidecidable p (Subobject.mk (Assembly.quotientMap (m ≫ n))) := by
  rw [mk_quotientMap_eq] at hm hn ⊢
  obtain ⟨θ, hθ⟩ := (semidecidable_denoteRaw_iff _).mp hm
  obtain ⟨η, hη⟩ := (semidecidable_denoteRaw_iff _).mp hn
  obtain ⟨tη, htηB, htη⟩ := stream_family_name η
  obtain ⟨rη, hrηB, hrη⟩ := hη.witness
  obtain ⟨tθ, htθB, htθ⟩ := stream_family_name θ
  obtain ⟨rθ, hrθB, hrθ⟩ := hθ.witness
  choose c hc v hv hnv using hrη
  have ninj := (Assembly.mono_iff_injective n).mp inferInstance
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
  refine (semidecidable_denoteRaw_iff _).mpr ⟨γ, ⟨⟨compositeWitnessCode p rη rθ,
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

/-! ## Transport to arbitrary objects -/

/-- Present the base change of an arbitrary mono to an assembly by an assembly mono. -/
theorem exists_assembly_baseChange {V X : RealizabilityObject.{u, max u v} p} (m : V ⟶ X)
    [Mono m] {B : Assembly.{u, max u v} p} (q : Assembly.quotientObject B ⟶ X) :
    ∃ (C : Assembly.{u, max u v} p) (b : C ⟶ B) (_ : Mono b) (k : Assembly.quotientObject C ⟶ V),
      IsPullback k (Assembly.quotientMap b) m q := by
  obtain ⟨C, i, b, hb⟩ := exists_assembly_subobject (pullback.snd m q)
  have hm : Mono (Assembly.quotientMap b) := by rw [← hb]; infer_instance
  refine ⟨C, b, Assembly.embedding.mono_of_mono_map hm, i.hom ≫ pullback.fst _ _, ?_⟩
  apply IsPullback.of_iso_pullback _ i rfl hb
  exact ⟨by rw [Category.assoc, pullback.condition, ← Category.assoc, hb]⟩

theorem semidecidable_comp {U V X : RealizabilityObject.{u, max u v} p} (m : U ⟶ V) (n : V ⟶ X)
    [Mono m] [Mono n] (hm : Semidecidable p (Subobject.mk m))
    (hn : Semidecidable p (Subobject.mk n)) : Semidecidable p (Subobject.mk (m ≫ n)) := by
  let C := assemblyPresentation X
  obtain ⟨B, b, hb, k, outer⟩ := exists_assembly_baseChange n C.quotient
  obtain ⟨D, a, ha, l, inner⟩ := exists_assembly_baseChange m k
  have localDomain {E Y Z W : RealizabilityObject.{u, max u v} p} {i : E ⟶ Y} {j : Z ⟶ W}
      [Mono i] [Mono j] {f : Z ⟶ E} {g : W ⟶ Y} (sq : IsPullback f j i g)
      (h : Semidecidable p (Subobject.mk i)) : Semidecidable p (Subobject.mk j) := by
    rw [← Subobject.pullback_obj_mk sq]
    exact semidecidable_pullback g h
  apply semidecidable_of_cover C.quotient
  rw [Subobject.pullback_obj_mk (inner.paste_vert outer)]
  change Semidecidable p (Subobject.mk (Assembly.embedding.map a ≫ Assembly.embedding.map b))
  have he := Subobject.mk_eq_mk_of_comm (Assembly.embedding.map (a ≫ b))
    (Assembly.embedding.map a ≫ Assembly.embedding.map b) (Iso.refl _) (by simp)
  rw [← he]
  exact assembly_domain_comp a b (localDomain inner hm) (localDomain outer hn)

variable (p) in
/-- The constantly true stream; its name `K K` is permitted. -/
def trueStream : streams.{u, v} p :=
  mkStream (fun _ => true) ⟨p.kApply p.k, fun _ => by simp [p.app_kApply]⟩

theorem trueStream_permitted :
    ∃ b ∈ p.permitted, (streams.{u, v} p).realizes b (trueStream p) :=
  ⟨p.kApply p.k, by permitted, (streams_realizes_iff _ _).mpr fun _ => by
    simp [trueStream, p.app_kApply]⟩

theorem assembly_top (X : Assembly.{u, max u v} p) :
    Semidecidable p (⊤ : Subobject (Assembly.quotientObject X)) := by
  rw [← contextDenote_top]
  change Semidecidable p (denoteRaw X.realizes)
  refine (semidecidable_denoteRaw_iff _).mpr
    ⟨Assembly.const _ (trueStream p) trueStream_permitted, ⟨⟨p.first, RelativePCA.first_mem,
      fun a x h _ _ => ⟨a, by simp, h⟩⟩, fun _ _ _ _ => ⟨0, rfl⟩⟩⟩

theorem semidecidable_top (X : RealizabilityObject.{u, max u v} p) :
    Semidecidable p (⊤ : Subobject X) := by
  let C := assemblyPresentation X
  apply semidecidable_of_cover C.quotient
  rw [Subobject.pullback_top]
  exact assembly_top _

/-- **Theorem 4.15**, first part: the canonical Rosolini object of `RT(B, A)` is a dominance. -/
theorem rosoliniDominance : IsDominance truthRepresentation (sigmaTruth.{u, v} p) where
  total := semidecidable_top
  comp := semidecidable_comp

/-! ## Overtness of `N` -/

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
  obtain ⟨θ, hθ⟩ := (semidecidable_denoteRaw_iff _).mp hS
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
  refine (semidecidable_denoteRaw_iff _).mpr ⟨γ, ⟨⟨existsWitnessCode p rθ,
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

/-- The product of an assembly cover with `N`, presented by an assembly product. -/
def numeralCover {Y : RealizabilityObject.{u, max u v} p} {X : Assembly.{u, max u v} p}
    (q : Assembly.quotientObject X ⟶ Y) :
    Assembly.quotientObject (Assembly.product X (numerals.{u, v} p)) ⟶
      product Y (numeralObject.{u, v} p) :=
  pairLift (Assembly.quotientMap (Assembly.fst X (numerals p)) ≫ q)
    (Assembly.quotientMap (Assembly.snd X (numerals p)))

theorem numeralCover_pullback {Y : RealizabilityObject.{u, max u v} p}
    {X : Assembly.{u, max u v} p} (q : Assembly.quotientObject X ⟶ Y) :
    IsPullback (numeralCover q) (Assembly.quotientMap (Assembly.fst X (numerals.{u, v} p)))
      (productFst Y (numeralObject p)) q := by
  have ht := IsPullback.of_is_product' (productIsLimit Y (numeralObject.{u, v} p))
    RealizabilityObject.terminalIsTerminal
  have hs := IsPullback.of_is_product'
    (Assembly.embeddedProductIsLimit X (numerals.{u, v} p)) RealizabilityObject.terminalIsTerminal
  have hs' : IsPullback (Assembly.quotientMap (Assembly.fst X (numerals.{u, v} p)))
      (numeralCover q ≫ productSnd Y (numeralObject p))
      (q ≫ RealizabilityObject.terminalIsTerminal.from Y)
      (RealizabilityObject.terminalIsTerminal.from (numeralObject p)) := by
    simpa only [numeralCover, pairLift_snd, RealizabilityObject.terminalIsTerminal.comp_from]
      using hs
  exact (IsPullback.of_bot hs' (pairLift_fst _ _).symm ht).flip

theorem semidecidable_exists_numerals {X : RealizabilityObject.{u, max u v} p}
    (S : Subobject (product X (numeralObject.{u, v} p))) (hS : Semidecidable p S) :
    Semidecidable p ((Subobject.«exists» (productFst X (numeralObject p))).obj S) := by
  let q := (assemblyPresentation X).quotient
  apply semidecidable_of_cover q
  rw [subobject_exists_beckChevalley (numeralCover_pullback q)]
  exact assembly_exists_numerals _ (semidecidable_pullback _ hS)

/-- **Theorem 4.15**, second part: `N` is Σ-overt in `RT(B, A)`. -/
theorem numerals_overt :
    Overt truthRepresentation (sigmaTruth.{u, v} p) (numeralObject.{u, v} p) := by
  intro X
  rw [← braiding_hom_fst (numeralObject p) X]
  exact (preservesSemidecidable_iso (β_ (numeralObject p) X).hom).comp
    semidecidable_exists_numerals

end Relative

end EffectiveDomainTheory
