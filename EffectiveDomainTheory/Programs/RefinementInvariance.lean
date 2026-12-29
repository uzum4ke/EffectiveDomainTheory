import EffectiveDomainTheory.Programs.TermInterpretation
import EffectiveDomainTheory.Programs.RelativeEnhancement

/-!
# Common-refinement invariance of terms (Theorem 40.7)

> Two projective presentations `q_s : C_s ↠ X_s` and `q'_s : C'_s ↠ X_s`, with exact
> implementations of the same signature and the same interpreted literal symbols, admit
> partitioned projective common refinements `P_s ↠ C_s ×_{X_s} C'_s`, `p_s : P_s → C_s`,
> `p'_s : P_s → C'_s`, `q̄_s = q_s p_s = q'_s p'_s`. For every partial-value environment
> `v : V → L P` one has
> `L q eval^C_{L p v} = eval^X_{L q̄ v} = L q' eval^{C'}_{L p' v}`  (40.5).
> The equalities include domains, respect expression substitution, and are coherent after
> interpretation under further refinement and parameter change. Paired primitive implementations
> lift to the common refinements, using first-hit search for their partial domains.

**Generic part** (a regular category with a dominance-classified lifting):

* `Implements.comp`: exact implementations compose along refinements.
* `exists_pairing`: two partial maps with the same denotation pair into the fibre product. Their
  common domain carries the pair of values (step (ii): "their output pair is a map
  `U_P → C_t ×_{X_t} C'_t`").
* `Refinement`: a common refinement `p, p'` of `q, q'`, with `q̄ = q p = q' p'`.
* `Refinement.eval_eq`: **(40.5)**. `Refinement.domainOf_eval`: the three domains are equal.
  `Refinement.eval_value`: values on the common domain have the same interpretation.
  `Refinement.bind_eq`: the equalities respect substitution.
* **Coherence.** `Refinement.further`: a further refinement gives the same middle semantic
  evaluation. `Refinement.eval_independent`: two refinements and two environments with the same
  semantic environment give the same interpretation. `Refinement.peval_eq` is (40.5) in a context
  `Γ`, `Refinement.peval_reindex` its change of parameter, and `peval_reindex_id`,
  `peval_reindex_comp` the identity and composition coherence.

**In `RT(B, A)`**:

* `Relative.exists_partitioned_refinement`: partitioned projective common refinements
  `P_s ↠ C_s ×_{X_s} C'_s`; their projections cover `X_s`.
* `Relative.exists_refined_semantics`: **paired primitive implementations lift** to the common
  refinements. The partial domains are handled by `Relative.exists_adequate`, whose section is
  found by first-hit search on a partitioned presentation. The lift is an exact implementation
  over `q̄`, and its two projections are the original implementations.
* `Relative.invariance_under_refinement`: the statement assembled. On the lifted implementation `𝒜`, the
  implementation evaluations on `C` and `C'` are the images of one evaluation on `P`.
-/

noncomputable section

universe u v w₃

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open CoherentSignature (Var ctx ctxMap ctxMap_comp)
open PartialMapClassifier (liftingFunctor)
open EffectiveTopos.Partiality
open Terms

section Generic

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable {Ω : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}
variable (D : IsDominance ρ σ) {L : ∀ A : C, PartialMapClassifier ρ σ A}

/-! ### Pairing two partial maps with the same denotation -/

omit [CartesianMonoidalCategory C] in
/-- The partial map named by a domain `m` and a value `v`, followed by `L g`, is every partial map
with domain `m` and value `v ≫ g`. -/
theorem name_map_eq {N Y Y' U : C} (m : U ⟶ N) [Mono m] (v : U ⟶ Y)
    (hm : Admissible ρ σ (Subobject.mk m)) (g : Y ⟶ Y') (u : N ⟶ (L Y').obj)
    (hd : domainOf L u = Subobject.mk m) (hv : m ≫ u = (v ≫ g) ≫ (L Y').defined) :
    (L Y).name m v hm ≫ (liftingFunctor D L).map g = u := by
  have sq := (L Y).name_pullback m v hm
  have hdom : domainOf L ((L Y).name m v hm) = Subobject.mk m := Subobject.pullback_obj_mk sq
  refine (partial_eq_iff L _ _).mpr ⟨by rw [domainOf_map, hdom, hd], fun Z n y y' hy hy' => ?_⟩
  obtain ⟨z, hz, rfl⟩ := (lifting_map_value D L g (n ≫ (L Y).name m v hm) y).mp
    (by rw [Category.assoc]; exact hy)
  have e₁ : sq.lift z n hz.symm ≫ v = z := sq.lift_fst _ _ _
  have e₂ : sq.lift z n hz.symm ≫ m = n := sq.lift_snd _ _ _
  rw [← e₂, Category.assoc, hv] at hy'
  rw [← e₁, Category.assoc]
  exact (cancel_mono (L Y').defined).mp (by simpa only [Category.assoc] using hy')

omit [CartesianMonoidalCategory C] in
/-- **Pairing**: two partial maps `u₁ : N ⇀ C`, `u₂ : N ⇀ C'` with the same denotation,
`L q ∘ u₁ = L q' ∘ u₂`, are the projections of one partial map into `C ×_X C'`. -/
theorem exists_pairing {N X Cc Cc' : C} (q : Cc ⟶ X) (q' : Cc' ⟶ X) (u₁ : N ⟶ (L Cc).obj)
    (u₂ : N ⟶ (L Cc').obj)
    (h : u₁ ≫ (liftingFunctor D L).map q = u₂ ≫ (liftingFunctor D L).map q') :
    ∃ U : N ⟶ (L (pullback q q')).obj,
      U ≫ (liftingFunctor D L).map (pullback.fst q q') = u₁ ∧
        U ≫ (liftingFunctor D L).map (pullback.snd q q') = u₂ := by
  have hd : domainOf L u₂ = domainOf L u₁ := by
    rw [← domainOf_map D L q' u₂, ← h, domainOf_map]
  have hS : (domainOf L u₁).Factors (domainOf L u₁).arrow := by
    simpa using Subobject.factors_comp_arrow (𝟙 ((domainOf L u₁ : Subobject N) : C))
  obtain ⟨d₁, e₁⟩ := (factors_domainOf L u₁ _).mp hS
  have hS₂ : (domainOf L u₂).Factors (domainOf L u₁).arrow := by rw [hd]; exact hS
  obtain ⟨d₂, e₂⟩ := (factors_domainOf L u₂ _).mp hS₂
  have hq : d₁ ≫ q = d₂ ≫ q' := by
    apply (cancel_mono (L X).defined).mp
    have k₁ : (domainOf L u₁).arrow ≫ u₁ ≫ (liftingFunctor D L).map q =
        d₁ ≫ q ≫ (L X).defined := by
      rw [← Category.assoc, e₁, Category.assoc, defined_map]
    have k₂ : (domainOf L u₁).arrow ≫ u₂ ≫ (liftingFunctor D L).map q' =
        d₂ ≫ q' ≫ (L X).defined := by
      rw [← Category.assoc, e₂, Category.assoc, defined_map]
    rw [Category.assoc, Category.assoc, ← k₁, ← k₂, h]
  have hm : Admissible ρ σ (Subobject.mk (domainOf L u₁).arrow) := by
    rw [Subobject.mk_arrow]
    exact domainOf_admissible L u₁
  refine ⟨(L _).name _ (pullback.lift d₁ d₂ hq) hm, ?_, ?_⟩
  · exact name_map_eq D _ _ hm _ _ (by rw [Subobject.mk_arrow])
      (by rw [pullback.lift_fst]; exact e₁)
  · exact name_map_eq D _ _ hm _ _ (by rw [Subobject.mk_arrow, hd])
      (by rw [pullback.lift_snd]; exact e₂)

variable {I : Type} {R : Type w₃} {G : TreeSignature I R} {Lit : I → C}

namespace PartialSemantics

variable {D}

/-- **Exact implementations compose along refinements.** -/
theorem Implements.comp {𝒜 𝒞 𝒳 : PartialSemantics L G Lit} {p : ∀ s, 𝒜.X s ⟶ 𝒞.X s}
    {q : ∀ s, 𝒞.X s ⟶ 𝒳.X s} (hp : Implements D 𝒜 𝒞 p) (hq : Implements D 𝒞 𝒳 q) :
    Implements D 𝒜 𝒳 (fun s => p s ≫ q s) where
  op r := by
    have e₁ : 𝒜.op r ≫ (liftingFunctor D L).map (p _) = ctxMap p _ ≫ 𝒞.op r := hp.op r
    have e₂ : 𝒞.op r ≫ (liftingFunctor D L).map (q _) = ctxMap q _ ≫ 𝒳.op r := hq.op r
    change 𝒜.op r ≫ (liftingFunctor D L).map (p _ ≫ q _) =
      ctxMap (fun s => p s ≫ q s) _ ≫ 𝒳.op r
    rw [Functor.map_comp, ← Category.assoc, e₁, Category.assoc, e₂, ← Category.assoc,
      ← ctxMap_comp]
  lit i := by
    rw [Functor.map_comp, ← Category.assoc, hp.lit, hq.lit]

/-- **A common refinement** of two exact implementations `q : C ↠ X`, `q' : C' ↠ X`: maps
`p : P → C`, `p' : P → C'` with `q̄ = q p = q' p'`. -/
structure Refinement (𝒞 𝒞' 𝒳 : PartialSemantics L G Lit) (q : ∀ s, 𝒞.X s ⟶ 𝒳.X s)
    (q' : ∀ s, 𝒞'.X s ⟶ 𝒳.X s) where
  /-- The refining carriers. -/
  P : G.Srt → C
  /-- The first projection. -/
  p : ∀ s, P s ⟶ 𝒞.X s
  /-- The second projection. -/
  p' : ∀ s, P s ⟶ 𝒞'.X s
  /-- The square `q p = q' p'`. -/
  comm : ∀ s, p s ≫ q s = p' s ≫ q' s

namespace Refinement

variable {𝒞 𝒞' 𝒳 : PartialSemantics L G Lit} {q : ∀ s, 𝒞.X s ⟶ 𝒳.X s}
variable {q' : ∀ s, 𝒞'.X s ⟶ 𝒳.X s} (𝔓 : Refinement 𝒞 𝒞' 𝒳 q q')

/-- `q̄ = q p = q' p'`. -/
def qbar (s : G.Srt) : 𝔓.P s ⟶ 𝒳.X s := 𝔓.p s ≫ q s

variable (hq : Implements D 𝒞 𝒳 q) (hq' : Implements D 𝒞' 𝒳 q') (T : TermAlgebra G Lit)
include hq hq'

/-- **(40.5)**: `L q eval^C_{L p v} = eval^X_{L q̄ v} = L q' eval^{C'}_{L p' v}`. -/
theorem eval_eq {V : G.Srt → C} (v : ∀ s, V s ⟶ (L (𝔓.P s)).obj) (s : G.Srt) :
    𝒞.eval D T (fun s => v s ≫ (liftingFunctor D L).map (𝔓.p s)) s ≫
        (liftingFunctor D L).map (q s) =
      𝒳.eval D T (fun s => v s ≫ (liftingFunctor D L).map (𝔓.qbar s)) s ∧
    𝒳.eval D T (fun s => v s ≫ (liftingFunctor D L).map (𝔓.qbar s)) s =
      𝒞'.eval D T (fun s => v s ≫ (liftingFunctor D L).map (𝔓.p' s)) s ≫
        (liftingFunctor D L).map (q' s) := by
  refine ⟨?_, ?_⟩
  · rw [hq.eval_square]
    congr 1
    funext t
    rw [Category.assoc, ← Functor.map_comp]
    rfl
  · rw [hq'.eval_square]
    congr 1
    funext t
    rw [Category.assoc, ← Functor.map_comp, ← 𝔓.comm]
    rfl

/-- **The equalities include domains.** -/
theorem domainOf_eval {V : G.Srt → C} (v : ∀ s, V s ⟶ (L (𝔓.P s)).obj) (s : G.Srt) :
    domainOf L (𝒞.eval D T (fun s => v s ≫ (liftingFunctor D L).map (𝔓.p s)) s) =
        domainOf L (𝒳.eval D T (fun s => v s ≫ (liftingFunctor D L).map (𝔓.qbar s)) s) ∧
      domainOf L (𝒳.eval D T (fun s => v s ≫ (liftingFunctor D L).map (𝔓.qbar s)) s) =
        domainOf L (𝒞'.eval D T (fun s => v s ≫ (liftingFunctor D L).map (𝔓.p' s)) s) := by
  obtain ⟨e₁, e₂⟩ := 𝔓.eval_eq hq hq' T v s
  exact ⟨by rw [← e₁, domainOf_map], by rw [e₂, domainOf_map]⟩

/-- **Restriction to the common domain gives the value equation**: the two implementation values
have the same interpretation. -/
theorem eval_value {V : G.Srt → C} (v : ∀ s, V s ⟶ (L (𝔓.P s)).obj) {s : G.Srt} {Z : C}
    (n : Z ⟶ T.obj V s) (c : Z ⟶ 𝒞.X s) (c' : Z ⟶ 𝒞'.X s)
    (hc : n ≫ 𝒞.eval D T (fun s => v s ≫ (liftingFunctor D L).map (𝔓.p s)) s =
      c ≫ (L (𝒞.X s)).defined)
    (hc' : n ≫ 𝒞'.eval D T (fun s => v s ≫ (liftingFunctor D L).map (𝔓.p' s)) s =
      c' ≫ (L (𝒞'.X s)).defined) :
    c ≫ q s = c' ≫ q' s := by
  obtain ⟨e₁, e₂⟩ := 𝔓.eval_eq hq hq' T v s
  have k := congrArg (n ≫ ·) (e₁.trans e₂)
  simp only [← Category.assoc] at k
  rw [hc, hc', Category.assoc, Category.assoc, defined_map, defined_map, ← Category.assoc,
    ← Category.assoc] at k
  exact (cancel_mono _).mp k

/-- **The equalities respect expression substitution.** -/
theorem bind_eq {U V : G.Srt → C} (τ : ∀ s, U s ⟶ T.obj V s)
    (v : ∀ s, V s ⟶ (L (𝔓.P s)).obj) (s : G.Srt) :
    T.bind τ s ≫ 𝒞.eval D T (fun s => v s ≫ (liftingFunctor D L).map (𝔓.p s)) s ≫
        (liftingFunctor D L).map (q s) =
      𝒳.eval D T (fun s => τ s ≫
        𝒳.eval D T (fun s => v s ≫ (liftingFunctor D L).map (𝔓.qbar s)) s) s ∧
    𝒳.eval D T (fun s => τ s ≫
        𝒳.eval D T (fun s => v s ≫ (liftingFunctor D L).map (𝔓.qbar s)) s) s =
      T.bind τ s ≫ 𝒞'.eval D T (fun s => v s ≫ (liftingFunctor D L).map (𝔓.p' s)) s ≫
        (liftingFunctor D L).map (q' s) := by
  have k₁ : ∀ s, 𝒞.eval D T (fun s => v s ≫ (liftingFunctor D L).map (𝔓.p s)) s ≫
      (liftingFunctor D L).map (q s) =
        𝒳.eval D T (fun s => v s ≫ (liftingFunctor D L).map (𝔓.qbar s)) s :=
    fun s => (𝔓.eval_eq hq hq' T v s).1
  have k₂ : ∀ s, 𝒞'.eval D T (fun s => v s ≫ (liftingFunctor D L).map (𝔓.p' s)) s ≫
      (liftingFunctor D L).map (q' s) =
        𝒳.eval D T (fun s => v s ≫ (liftingFunctor D L).map (𝔓.qbar s)) s :=
    fun s => (𝔓.eval_eq hq hq' T v s).2.symm
  rw [k₁, k₂, eval_bind]
  exact ⟨rfl, rfl⟩

omit hq hq' in
/-- **Coherence under further refinement**: refining `P` along `e : P₂ → P` gives the same middle
semantic evaluation. -/
theorem further {P₂ : G.Srt → C} (e : ∀ s, P₂ s ⟶ 𝔓.P s) {V : G.Srt → C}
    (v : ∀ s, V s ⟶ (L (P₂ s)).obj) (s : G.Srt) :
    𝒳.eval D T (fun s => v s ≫ (liftingFunctor D L).map (e s ≫ 𝔓.qbar s)) s =
      𝒳.eval D T (fun s => (v s ≫ (liftingFunctor D L).map (e s)) ≫
        (liftingFunctor D L).map (𝔓.qbar s)) s := by
  congr 1
  funext t
  rw [Functor.map_comp, Category.assoc]

/-- **Independence of the refinement**: two common refinements, with environments of the same
semantic environment, give the same interpretation. -/
theorem eval_independent (𝔓₂ : Refinement 𝒞 𝒞' 𝒳 q q') {V : G.Srt → C}
    (v : ∀ s, V s ⟶ (L (𝔓.P s)).obj) (v₂ : ∀ s, V s ⟶ (L (𝔓₂.P s)).obj)
    (h : ∀ s, v s ≫ (liftingFunctor D L).map (𝔓.qbar s) =
      v₂ s ≫ (liftingFunctor D L).map (𝔓₂.qbar s)) (s : G.Srt) :
    𝒞.eval D T (fun s => v s ≫ (liftingFunctor D L).map (𝔓.p s)) s ≫
        (liftingFunctor D L).map (q s) =
      𝒞.eval D T (fun s => v₂ s ≫ (liftingFunctor D L).map (𝔓₂.p s)) s ≫
        (liftingFunctor D L).map (q s) ∧
    𝒞'.eval D T (fun s => v s ≫ (liftingFunctor D L).map (𝔓.p' s)) s ≫
        (liftingFunctor D L).map (q' s) =
      𝒞'.eval D T (fun s => v₂ s ≫ (liftingFunctor D L).map (𝔓₂.p' s)) s ≫
        (liftingFunctor D L).map (q' s) := by
  obtain ⟨a₁, a₂⟩ := 𝔓.eval_eq hq hq' T v s
  obtain ⟨b₁, b₂⟩ := 𝔓₂.eval_eq hq hq' T v₂ s
  have e : 𝒳.eval D T (fun s => v s ≫ (liftingFunctor D L).map (𝔓.qbar s)) s =
      𝒳.eval D T (fun s => v₂ s ≫ (liftingFunctor D L).map (𝔓₂.qbar s)) s := by
    simp only [h]
  exact ⟨by rw [a₁, b₁, e], by rw [← a₂, ← b₂, e]⟩

/-! ### Change of parameter -/

section Parameter

variable [MonoidalClosed C] {Γ : C}

/-- **(40.5) in a context `Γ`.** -/
theorem peval_eq {V : G.Srt → C} (v : ∀ s, Γ ⊗ V s ⟶ (L (𝔓.P s)).obj) (s : G.Srt) :
    𝒞.peval D T (fun s => v s ≫ (liftingFunctor D L).map (𝔓.p s)) s ≫
        (liftingFunctor D L).map (q s) =
      𝒳.peval D T (fun s => v s ≫ (liftingFunctor D L).map (𝔓.qbar s)) s ∧
    𝒳.peval D T (fun s => v s ≫ (liftingFunctor D L).map (𝔓.qbar s)) s =
      𝒞'.peval D T (fun s => v s ≫ (liftingFunctor D L).map (𝔓.p' s)) s ≫
        (liftingFunctor D L).map (q' s) := by
  refine ⟨?_, ?_⟩
  · rw [hq.peval_square]
    congr 1
    funext t
    rw [Category.assoc, ← Functor.map_comp]
    rfl
  · rw [hq'.peval_square]
    congr 1
    funext t
    rw [Category.assoc, ← Functor.map_comp, ← 𝔓.comm]
    rfl

omit hq hq' in
/-- **Parameter change** along `h : Γ' → Γ`: the pulled-back equalities are those of the
pulled-back environment. -/
theorem peval_reindex {Γ' : C} (h : Γ' ⟶ Γ) {V : G.Srt → C}
    (v : ∀ s, Γ ⊗ V s ⟶ (L (𝔓.P s)).obj) (s : G.Srt) :
    (h ▷ T.obj V s) ≫ 𝒳.peval D T (fun s => v s ≫ (liftingFunctor D L).map (𝔓.qbar s)) s =
      𝒳.peval D T (fun s => ((h ▷ V s) ≫ v s) ≫ (liftingFunctor D L).map (𝔓.qbar s)) s := by
  rw [PartialSemantics.peval_reindex]
  simp only [Category.assoc]

end Parameter

end Refinement

section Parameter

variable [MonoidalClosed C] {Γ : C} (𝒳 : PartialSemantics L G Lit) (T : TermAlgebra G Lit)

/-- **Identity coherence** of the change of parameter. -/
theorem peval_reindex_id {W : G.Srt → C} (v : ∀ s, Γ ⊗ W s ⟶ (L (𝒳.X s)).obj) (s : G.Srt) :
    𝒳.peval D T (fun s => (𝟙 Γ ▷ W s) ≫ v s) s = 𝒳.peval D T v s := by
  simp only [id_whiskerRight, Category.id_comp]

/-- **Composition coherence** of the change of parameter. -/
theorem peval_reindex_comp {Γ' Γ'' : C} (h : Γ' ⟶ Γ) (h' : Γ'' ⟶ Γ') {W : G.Srt → C}
    (v : ∀ s, Γ ⊗ W s ⟶ (L (𝒳.X s)).obj) (s : G.Srt) :
    ((h' ≫ h) ▷ T.obj W s) ≫ 𝒳.peval D T v s =
      (h' ▷ T.obj W s) ≫ (h ▷ T.obj W s) ≫ 𝒳.peval D T v s := by
  rw [comp_whiskerRight, Category.assoc]

end Parameter

end PartialSemantics

end Generic

/-! ## In `RT(B, A)`: partitioned refinements and first-hit lifts -/

namespace Relative

open EffectiveTopos EffectiveTopos.Computability EffectiveTopos.Realizability
open EffectiveTopos.RealizabilityObject PartialSemantics

variable {A : Type u} {p : RelativePCA A}
variable (L : ∀ Y : RealizabilityObject.{u, max u v} p,
  PartialMapClassifier truthRepresentation (sigmaTruth.{u, v} p) Y)

/-- **Partitioned projective common refinements** `P ↠ C ×_X C'` of two covers; the projections
cover `X`. -/
theorem exists_partitioned_refinement {X Cc Cc' : RealizabilityObject.{u, max u v} p}
    (q : Cc ⟶ X) (q' : Cc' ⟶ X) [IsRegularEpi q] [IsRegularEpi q'] :
    ∃ (V : Assembly.{u, max u v} p) (_ : Assembly.IsPartitioned V)
      (r : Assembly.quotientObject V ⟶ pullback q q'), IsRegularEpi r ∧
        RegularProjective (Assembly.quotientObject V) ∧
        IsRegularEpi (r ≫ pullback.fst q q') ∧ IsRegularEpi (r ≫ pullback.snd q q') ∧
        IsRegularEpi ((r ≫ pullback.fst q q') ≫ q) := by
  obtain ⟨V, hV, r, hr⟩ := exists_partitioned_cover (pullback q q')
  have h₁ : IsRegularEpi (pullback.fst q q') :=
    Regular.regularEpiIsStableUnderBaseChange.of_isPullback (IsPullback.of_hasPullback q q').flip
      ‹IsRegularEpi q'›
  have h₂ : IsRegularEpi (pullback.snd q q') :=
    Regular.regularEpiIsStableUnderBaseChange.of_isPullback (IsPullback.of_hasPullback q q')
      ‹IsRegularEpi q›
  have h₃ : IsRegularEpi (r ≫ pullback.fst q q') := isRegularEpi_comp _ _
  exact ⟨V, hV, r, hr, regularProjective_quotientObject V, h₃, isRegularEpi_comp _ _,
    isRegularEpi_comp _ _⟩

variable {I : Type} {R : Type w₃} {G : TreeSignature I R}
variable {Lit : I → RealizabilityObject.{u, max u v} p}

/-- **Paired primitive implementations lift to the common refinements.** For every common cover
`r_s : P_s ↠ C_s ×_{X_s} C'_s` by projective objects, and projective literal carriers, there are
primitive and literal implementations on `P`. They are exact over `q̄`, and their two projections
are the original implementations (`Implements 𝒜 𝒞 p`, `Implements 𝒜 𝒞' p'`). The partial domains
are found by `exists_adequate`, by first-hit search. -/
theorem exists_refined_semantics (𝒳 𝒞 𝒞' : PartialSemantics L G Lit) (q : ∀ s, 𝒞.X s ⟶ 𝒳.X s)
    (q' : ∀ s, 𝒞'.X s ⟶ 𝒳.X s) (hq : Implements rosoliniDominance 𝒞 𝒳 q)
    (hq' : Implements rosoliniDominance 𝒞' 𝒳 q') (P : G.Srt → RealizabilityObject.{u, max u v} p)
    (r : ∀ s, P s ⟶ pullback (q s) (q' s)) [∀ s, IsRegularEpi (r s)]
    (hP : ∀ s, RegularProjective (P s)) (hLit : ∀ i, RegularProjective (Lit i)) :
    ∃ (op : ∀ k, ctx P (G.dom k) ⟶ (L (P (G.cod k))).obj)
      (lit : ∀ i, Lit i ⟶ (L (P (G.litSort i))).obj),
      Implements rosoliniDominance ⟨P, op, lit⟩ 𝒞 (fun s => r s ≫ pullback.fst _ _) ∧
        Implements rosoliniDominance ⟨P, op, lit⟩ 𝒞' (fun s => r s ≫ pullback.snd _ _) ∧
        Implements rosoliniDominance ⟨P, op, lit⟩ 𝒳 (fun s => (r s ≫ pullback.fst _ _) ≫ q s) := by
  -- the paired partial maps
  have hop : ∀ k, ∃ U : ctx P (G.dom k) ⟶ (L (pullback (q (G.cod k)) (q' (G.cod k)))).obj,
      U ≫ (liftingFunctor rosoliniDominance L).map (pullback.fst _ _) =
          ctxMap (fun s => r s ≫ pullback.fst _ _) _ ≫ 𝒞.op k ∧
        U ≫ (liftingFunctor rosoliniDominance L).map (pullback.snd _ _) =
          ctxMap (fun s => r s ≫ pullback.snd _ _) _ ≫ 𝒞'.op k := fun k => by
    refine exists_pairing rosoliniDominance _ _ _ _ ?_
    have e₁ : 𝒞.op k ≫ (liftingFunctor rosoliniDominance L).map (q _) =
        ctxMap q _ ≫ 𝒳.op k := hq.op k
    have e₂ : 𝒞'.op k ≫ (liftingFunctor rosoliniDominance L).map (q' _) =
        ctxMap q' _ ≫ 𝒳.op k := hq'.op k
    rw [Category.assoc, Category.assoc, e₁, e₂, ← Category.assoc, ← Category.assoc,
      ← ctxMap_comp, ← ctxMap_comp]
    congr 2
    funext s
    rw [Category.assoc, Category.assoc, pullback.condition]
  have hlit : ∀ i, ∃ U : Lit i ⟶ (L (pullback (q (G.litSort i)) (q' (G.litSort i)))).obj,
      U ≫ (liftingFunctor rosoliniDominance L).map (pullback.fst _ _) = 𝒞.lit i ∧
        U ≫ (liftingFunctor rosoliniDominance L).map (pullback.snd _ _) = 𝒞'.lit i :=
    fun i => exists_pairing rosoliniDominance _ _ _ _ (by rw [hq.lit, hq'.lit])
  choose Uop hUop using hop
  choose Ulit hUlit using hlit
  -- first-hit lifts along the covers `r`
  have lop : ∀ k, ∃ u : ctx P (G.dom k) ⟶ (L (P (G.cod k))).obj,
      Adequate rosoliniDominance L (𝟙 _) (r _) (Uop k) u := fun k =>
    exists_adequate L (regularProjective_ctx hP _) (𝟙 _) (r _) (Uop k)
  have llit : ∀ i, ∃ u : Lit i ⟶ (L (P (G.litSort i))).obj,
      Adequate rosoliniDominance L (𝟙 _) (r _) (Ulit i) u := fun i =>
    exists_adequate L (hLit i) (𝟙 _) (r _) (Ulit i)
  choose op hop using lop
  choose lit hlit using llit
  have h₁ : Implements rosoliniDominance ⟨P, op, lit⟩ 𝒞 (fun s => r s ≫ pullback.fst _ _) :=
    { op := fun k => by
        have e : op k ≫ (liftingFunctor rosoliniDominance L).map (r _) = 𝟙 _ ≫ Uop k := hop k
        change op k ≫ (liftingFunctor rosoliniDominance L).map (r _ ≫ pullback.fst _ _) = _
        rw [Functor.map_comp, ← Category.assoc, e, Category.id_comp, (hUop k).1]
      lit := fun i => by
        have e : lit i ≫ (liftingFunctor rosoliniDominance L).map (r _) = 𝟙 _ ≫ Ulit i := hlit i
        change lit i ≫ (liftingFunctor rosoliniDominance L).map (r _ ≫ pullback.fst _ _) = _
        rw [Functor.map_comp, ← Category.assoc, e, Category.id_comp, (hUlit i).1] }
  have h₂ : Implements rosoliniDominance ⟨P, op, lit⟩ 𝒞' (fun s => r s ≫ pullback.snd _ _) :=
    { op := fun k => by
        have e : op k ≫ (liftingFunctor rosoliniDominance L).map (r _) = 𝟙 _ ≫ Uop k := hop k
        change op k ≫ (liftingFunctor rosoliniDominance L).map (r _ ≫ pullback.snd _ _) = _
        rw [Functor.map_comp, ← Category.assoc, e, Category.id_comp, (hUop k).2]
      lit := fun i => by
        have e : lit i ≫ (liftingFunctor rosoliniDominance L).map (r _) = 𝟙 _ ≫ Ulit i := hlit i
        change lit i ≫ (liftingFunctor rosoliniDominance L).map (r _ ≫ pullback.snd _ _) = _
        rw [Functor.map_comp, ← Category.assoc, e, Category.id_comp, (hUlit i).2] }
  exact ⟨op, lit, h₁, h₂, h₁.comp hq⟩

/-- **Theorem 40.7** in `RT(B, A)`. Two projective presentations with exact implementations of the
same signature and literal symbols have partitioned projective common refinements
`P_s ↠ C_s ×_{X_s} C'_s` whose composite `q̄_s` covers `X_s`. The paired implementations lift to
an exact implementation on `P` whose two projections are the given ones. (40.5), with its
domains, substitution and coherence, then holds for it (`Refinement.eval_eq` and the lemmas
after it), and by `Implements.eval_square` the two implementation evaluations are the images of
the evaluation on `P`. -/
theorem invariance_under_refinement (𝒳 𝒞 𝒞' : PartialSemantics L G Lit) (q : ∀ s, 𝒞.X s ⟶ 𝒳.X s)
    (q' : ∀ s, 𝒞'.X s ⟶ 𝒳.X s) [∀ s, IsRegularEpi (q s)] [∀ s, IsRegularEpi (q' s)]
    (hq : Implements rosoliniDominance 𝒞 𝒳 q) (hq' : Implements rosoliniDominance 𝒞' 𝒳 q')
    (hLit : ∀ i, RegularProjective (Lit i)) :
    ∃ (𝔓 : Refinement 𝒞 𝒞' 𝒳 q q') (V : G.Srt → Assembly.{u, max u v} p)
      (_ : ∀ s, Assembly.IsPartitioned (V s)) (r : ∀ s, 𝔓.P s ⟶ pullback (q s) (q' s)),
      𝔓.P = (fun s => Assembly.quotientObject (V s)) ∧ (∀ s, IsRegularEpi (r s)) ∧
      (∀ s, r s ≫ pullback.fst _ _ = 𝔓.p s) ∧ (∀ s, r s ≫ pullback.snd _ _ = 𝔓.p' s) ∧
      (∀ s, IsRegularEpi (𝔓.qbar s)) ∧
      ∃ (op : ∀ k, ctx 𝔓.P (G.dom k) ⟶ (L (𝔓.P (G.cod k))).obj)
        (lit : ∀ i, Lit i ⟶ (L (𝔓.P (G.litSort i))).obj),
        Implements rosoliniDominance ⟨𝔓.P, op, lit⟩ 𝒞 𝔓.p ∧
          Implements rosoliniDominance ⟨𝔓.P, op, lit⟩ 𝒞' 𝔓.p' ∧
          Implements rosoliniDominance ⟨𝔓.P, op, lit⟩ 𝒳 𝔓.qbar := by
  choose V hV r hr hproj _ _ hcov using fun s => exists_partitioned_refinement (q s) (q' s)
  let 𝔓 : Refinement 𝒞 𝒞' 𝒳 q q' := ⟨fun s => Assembly.quotientObject (V s),
    fun s => r s ≫ pullback.fst _ _, fun s => r s ≫ pullback.snd _ _,
    fun s => by simp [pullback.condition]⟩
  obtain ⟨op, lit, h₁, h₂, h₃⟩ := exists_refined_semantics L 𝒳 𝒞 𝒞' q q' hq hq' 𝔓.P r hproj hLit
  exact ⟨𝔓, V, hV, r, rfl, hr, fun _ => rfl, fun _ => rfl, hcov, op, lit, h₁, h₂, h₃⟩

end Relative

end EffectiveDomainTheory
