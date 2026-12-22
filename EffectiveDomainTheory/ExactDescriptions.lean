import EffectiveDomainTheory.PartialInterpretation

/-!
# Exact interpretation of descriptions (Theorem 40.7)

> For the supplied presentations `q_s : C_s ↠ X_s`, the implementation and semantic tree algebras
> satisfy the commuting square
> `L q ∘ α_C = α_X ∘ Syn(L q) : Syn(L C) → L X`  (40.4).
> Consequently every finite typed expression has equal implementation and semantic domains and
> equal interpreted values there. The equality respects substitution and change of parameter.

An implementation of the semantic data `𝒳` over `q` is a second `PartialSemantics` `𝒞` on the
carriers `C_s`. It interprets the same primitive and literal symbols, and it is exact
(`PartialSemantics.Implements`): every primitive implementation is adequate in the sense of
Theorem 38.18, `L(q_t) ô = o (∏_k q_{s_k})`, and every literal satisfies its supplied adequacy
equation `L(q) ĉ = c`. The square needs no hypothesis on `q`, so it holds for every presentation.

* `Implements.sharp_square`: step (i), `L(q_t) ô♯ = o♯ (∏_k L(q_{s_k}))`, from the naturality of
  `seq` and of `μ^L`.
* `Implements.interp_square`: **(40.4)**, by tree induction (uniqueness of tree recursion): the
  variable case is `L q`, the literal case its adequacy equation, the constructor case the
  displayed primitive equation.
* `Implements.eval_square`: `L q ∘ eval^C_w = eval^X_{L q ∘ w}`.
* `Implements.domainOf_eval`, `Implements.eval_value`: equal domains, and equal values there.
* `Implements.bind_square`: the equality after substitution.
* **Change of parameter.** `Implements.peval_square` is the square in a context `Γ` (the slice
  construction, written with the parameter as a product factor). `Implements.domainOf_peval`,
  `Implements.peval_value` are its domains and values, `Implements.peval_reindex_square` its
  pullback along `h : Γ' → Γ`, and `Implements.pbind_square` substitution in context.
-/

noncomputable section

universe u v w₃

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open PositiveGeometric (Var ctx ctxMap ctxMap_comp)
open PartialMapClassifier (liftingFunctor)
open EffectiveTopos.Partiality
open Descriptions

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable {Ω : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}
variable (D : IsDominance ρ σ) {L : ∀ A : C, PartialMapClassifier ρ σ A}
variable {I : Type} {R : Type w₃} {G : TreeSignature I R} {Lit : I → C}

namespace PartialSemantics

/-- **Exact implementations** over the presentations `q_s : C_s → X_s`: the same primitive and
literal symbols, each primitive implementation adequate, `L(q_t) ô = o (∏_k q_{s_k})`, and each
literal with its supplied adequacy equation. -/
structure Implements (𝒞 𝒳 : PartialSemantics L G Lit) (q : ∀ s, 𝒞.X s ⟶ 𝒳.X s) : Prop where
  /-- Exact adequacy of the primitive implementations (Theorem 38.18). -/
  op : ∀ r, Adequate D L (ctxMap q (G.dom r)) (q (G.cod r)) (𝒳.op r) (𝒞.op r)
  /-- The supplied adequacy equation of a literal. -/
  lit : ∀ i, 𝒞.lit i ≫ (liftingFunctor D L).map (q _) = 𝒳.lit i

namespace Implements

variable {D} {𝒞 𝒳 : PartialSemantics L G Lit} {q : ∀ s, 𝒞.X s ⟶ 𝒳.X s}
variable (hq : Implements D 𝒞 𝒳 q) (T : TermAlgebra G Lit)
include hq

/-- **Theorem 40.7, step (i)**: `L(q_t) ô♯ = o♯ (∏_k L(q_{s_k}))`. -/
theorem sharp_square (r : R) :
    sharp D L 𝒞.X (𝒞.op r) ≫ (liftingFunctor D L).map (q _) =
      ctxMap (fun s => (liftingFunctor D L).map (q s)) _ ≫ sharp D L 𝒳.X (𝒳.op r) :=
  sharp_natural D L q (q _) (𝒳.op r) (𝒞.op r) (hq.op r)

/-- **(40.4)**: `L q ∘ α_C = α_X ∘ Syn(L q)`. -/
theorem interp_square (s : G.Srt) :
    𝒞.interp D T s ≫ (liftingFunctor D L).map (q s) =
      T.map (fun s => (liftingFunctor D L).map (q s)) s ≫ 𝒳.interp D T s := by
  change _ = 𝒳.eval D T (fun s => (liftingFunctor D L).map (q s)) s
  rw [eval_eq_fold]
  refine T.fold_unique _ (fun s => 𝒞.interp D T s ≫ (liftingFunctor D L).map (q s))
    (fun s => ?_) (fun i => ?_) (fun r => ?_) s
  · rw [var_interp_assoc]
  · rw [lit_interp_assoc, hq.lit]
  · rw [node_interp_assoc, hq.sharp_square, ← Category.assoc, ← ctxMap_comp]

/-- **Theorem 40.7, step (ii)**: `L q ∘ eval^C_w = eval^X_{L q ∘ w}`. -/
theorem eval_square {W : G.Srt → C} (w : ∀ s, W s ⟶ (L (𝒞.X s)).obj) (s : G.Srt) :
    𝒞.eval D T w s ≫ (liftingFunctor D L).map (q s) =
      𝒳.eval D T (fun s => w s ≫ (liftingFunctor D L).map (q s)) s := by
  rw [eval, Category.assoc, hq.interp_square, ← Category.assoc, ← TermAlgebra.map_comp]
  rfl

/-- **Equal domains**: every finite typed expression has the same implementation and semantic
domain. -/
theorem domainOf_eval {W : G.Srt → C} (w : ∀ s, W s ⟶ (L (𝒞.X s)).obj) (s : G.Srt) :
    domainOf L (𝒞.eval D T w s) =
      domainOf L (𝒳.eval D T (fun s => w s ≫ (liftingFunctor D L).map (q s)) s) := by
  rw [← hq.eval_square, domainOf_map]

/-- **Equal values on the domain**: the semantic value of an expression is the denotation of an
implementation value, and every implementation value denotes the semantic value. -/
theorem eval_value {W : G.Srt → C} (w : ∀ s, W s ⟶ (L (𝒞.X s)).obj) {s : G.Srt} {Z : C}
    (n : Z ⟶ T.obj W s) (x : Z ⟶ 𝒳.X s) :
    n ≫ 𝒳.eval D T (fun s => w s ≫ (liftingFunctor D L).map (q s)) s =
        x ≫ (L (𝒳.X s)).defined ↔
      ∃ c : Z ⟶ 𝒞.X s, n ≫ 𝒞.eval D T w s = c ≫ (L (𝒞.X s)).defined ∧ c ≫ q s = x := by
  rw [← hq.eval_square, ← Category.assoc, lifting_map_value]

/-- **The equality respects substitution**: after `σ^#`, both routes give the semantic
evaluation at the environment `L q ∘ eval^C_w ∘ σ = eval^X_{L q w} ∘ σ`. -/
theorem bind_square {V W : G.Srt → C} (σ : ∀ s, V s ⟶ T.obj W s)
    (w : ∀ s, W s ⟶ (L (𝒞.X s)).obj) (s : G.Srt) :
    T.bind σ s ≫ 𝒞.eval D T w s ≫ (liftingFunctor D L).map (q s) =
        𝒳.eval D T (fun s => σ s ≫ 𝒳.eval D T
          (fun s => w s ≫ (liftingFunctor D L).map (q s)) s) s ∧
      T.bind σ s ≫ 𝒞.eval D T w s ≫ (liftingFunctor D L).map (q s) =
        𝒳.eval D T (fun s => σ s ≫ 𝒞.eval D T w s ≫ (liftingFunctor D L).map (q s)) s := by
  have e : T.bind σ s ≫ 𝒞.eval D T w s ≫ (liftingFunctor D L).map (q s) =
      𝒳.eval D T (fun s => σ s ≫ 𝒳.eval D T
        (fun s => w s ≫ (liftingFunctor D L).map (q s)) s) s := by
    rw [hq.eval_square, eval_bind]
  refine ⟨e, e.trans ?_⟩
  congr 1
  funext t
  rw [hq.eval_square]

/-! ### Change of parameter -/

section Parameter

variable [MonoidalClosed C] {Γ : C}

/-- **(40.4) in a context `Γ`**: `L q ∘ eval^C_w = eval^X_{L q ∘ w}` for `w : Γ × W → L C`. -/
theorem peval_square {W : G.Srt → C} (w : ∀ s, Γ ⊗ W s ⟶ (L (𝒞.X s)).obj) (s : G.Srt) :
    𝒞.peval D T w s ≫ (liftingFunctor D L).map (q s) =
      𝒳.peval D T (fun s => w s ≫ (liftingFunctor D L).map (q s)) s := by
  refine T.pfold_unique _ (fun s => 𝒞.peval D T w s ≫ (liftingFunctor D L).map (q s))
    (fun s => ?_) (fun i => ?_) (fun r => ?_) s
  · rw [var_peval_assoc]
  · rw [lit_peval_assoc, hq.lit]
  · rw [node_peval_assoc, hq.sharp_square, ← Category.assoc, pctx_ctxMap, lift_snd_assoc]

/-- Equal domains in a context. -/
theorem domainOf_peval {W : G.Srt → C} (w : ∀ s, Γ ⊗ W s ⟶ (L (𝒞.X s)).obj) (s : G.Srt) :
    domainOf L (𝒞.peval D T w s) =
      domainOf L (𝒳.peval D T (fun s => w s ≫ (liftingFunctor D L).map (q s)) s) := by
  rw [← hq.peval_square, domainOf_map]

/-- Equal values on the domain, in a context. -/
theorem peval_value {W : G.Srt → C} (w : ∀ s, Γ ⊗ W s ⟶ (L (𝒞.X s)).obj) {s : G.Srt} {Z : C}
    (n : Z ⟶ Γ ⊗ T.obj W s) (x : Z ⟶ 𝒳.X s) :
    n ≫ 𝒳.peval D T (fun s => w s ≫ (liftingFunctor D L).map (q s)) s =
        x ≫ (L (𝒳.X s)).defined ↔
      ∃ c : Z ⟶ 𝒞.X s, n ≫ 𝒞.peval D T w s = c ≫ (L (𝒞.X s)).defined ∧ c ≫ q s = x := by
  rw [← hq.peval_square, ← Category.assoc, lifting_map_value]

/-- **Change of parameter**: pulled back along `h : Γ' → Γ`, the square is the square for the
pulled-back environment. -/
theorem peval_reindex_square {Γ' : C} (h : Γ' ⟶ Γ) {W : G.Srt → C}
    (w : ∀ s, Γ ⊗ W s ⟶ (L (𝒞.X s)).obj) (s : G.Srt) :
    (h ▷ T.obj W s) ≫ 𝒞.peval D T w s ≫ (liftingFunctor D L).map (q s) =
      𝒳.peval D T (fun s => (h ▷ W s) ≫ w s ≫ (liftingFunctor D L).map (q s)) s := by
  rw [hq.peval_square, peval_reindex]

/-- **Substitution in context.** -/
theorem pbind_square {V W : G.Srt → C} (σ : ∀ s, Γ ⊗ V s ⟶ T.obj W s)
    (w : ∀ s, Γ ⊗ W s ⟶ (L (𝒞.X s)).obj) (s : G.Srt) :
    lift (fst _ _) (T.pbind σ s) ≫ 𝒞.peval D T w s ≫ (liftingFunctor D L).map (q s) =
      𝒳.peval D T (fun s => lift (fst _ _) (σ s) ≫ 𝒳.peval D T
        (fun s => w s ≫ (liftingFunctor D L).map (q s)) s) s := by
  rw [hq.peval_square, peval_pbind]

end Parameter

end Implements

end PartialSemantics

end EffectiveDomainTheory
