import EffectiveDomainTheory.Programs.TermsEff

/-!
# Projections of the labels to a common refinement (Theorem 40.7)

"On the common label presentation let `R_V`, `R′_V`, `R^X_V` project terms in `Syn_*(V)` to the two
implementation trees and the semantic tree. For shared labels these are identities." Then, for every
partial-value environment `v : V → LP`,

`L q eval^C_{L p v} R_V = eval^X_{L q̄ v} R^X_V = L q′ eval^{C′}_{L p′ v} R′_V`  (40.5).

`RefinementInvariance` proves (40.5) for shared literal names. Here the two implementations and the
semantics have their own presentations `Λ_C`, `Λ_{C′}`, `Λ_X` of the literals.

* **Relabelling.** `TermAlgebra.relabel l : Syn_Λ(V) → Syn_{Λ′}(V)`, for `l : Λ → Λ′`, fixes the
  variables, projects the literal names and rebuilds each constructor on the projected children. It
  is the only such map (`TermAlgebra.eq_relabel`), the identity for `l = 1`
  (`TermAlgebra.relabel_id`), functorial (`TermAlgebra.relabel_comp`) and natural in `V`
  (`TermAlgebra.map_relabel`). `TermAlgebra.bind_relabel` is the equation of the proof,
  `R_W σ^# = (R_W σ)^# R_V`.
* **Evaluation.** `PartialSemantics.relabel` interprets the names `Λ` of the literals through `l`,
  and `PartialSemantics.relabel_eval` is `eval ∘ R_V`. An exact implementation with its own literal
  names is an exact implementation of the relabelled semantics.
* **`LabelRefinement`**: a common refinement of the sorts, with a common presentation `Λ_*` of the
  literals and its projections. `LabelRefinement.eval_eq` is **(40.5)**.
  `LabelRefinement.domainOf_eval`, `LabelRefinement.eval_value` are its domains and values,
  `LabelRefinement.bind_eq` substitution, `LabelRefinement.further` a further refinement of sorts
  and labels, `LabelRefinement.peval_eq`, `LabelRefinement.peval_reindex` the equation in a context
  and its change of parameter.
* **In `RT(B, A)`**, `Relative.exists_labelRefinement`: covers of the sorts and of the literals have
  a common refinement by partitioned projective covers `P_s ↠ C_s ×_{X_s} C′_s` and
  `Λ_i ↠ Λ_C ×_{Λ_X} Λ_{C′}`, and paired primitives lift to it. For the trees of `Eff` over named
  literals, `Relative.exists_labelRefinement_eff` gives the common trees with (40.5).
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v w₃

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open CoherentSignature (Var ctx ctxMap ctxMap_comp ctxMap_id)
open PartialMapClassifier (liftingFunctor)
open EffectiveTopos.Partiality
open Terms

/-! ## Relabelling the literals -/

namespace TermAlgebra

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
variable {I : Type} {R : Type w₃} {G : TreeSignature I R} {Λ Λ' Λ'' : I → C}
variable (T : TermAlgebra G Λ) (T' : TermAlgebra G Λ') (T'' : TermAlgebra G Λ'')
variable (l : ∀ i, Λ i ⟶ Λ' i) (l' : ∀ i, Λ' i ⟶ Λ'' i) {V W : G.Srt → C}

/-- **Theorem 40.7**: the projection `R_V` of terms along a map of literal names. It fixes the
variables and rebuilds each constructor. -/
def relabel (V : G.Srt → C) (s : G.Srt) : T.obj V s ⟶ T'.obj V s :=
  T.fold ⟨T'.var V, fun i => l i ≫ T'.lit V i, T'.node V⟩ s

@[reassoc (attr := simp)]
theorem var_relabel (s : G.Srt) : T.var V s ≫ T.relabel T' l V s = T'.var V s :=
  T.fold_var _ s

@[reassoc (attr := simp)]
theorem lit_relabel (i : I) : T.lit V i ≫ T.relabel T' l V _ = l i ≫ T'.lit V i :=
  T.fold_lit _ i

@[reassoc (attr := simp)]
theorem node_relabel (r : R) :
    T.node V r ≫ T.relabel T' l V _ = ctxMap (T.relabel T' l V) _ ≫ T'.node V r :=
  T.fold_node _ r

/-- `R_V` is the only map with these clauses. -/
theorem eq_relabel (g : ∀ s, T.obj V s ⟶ T'.obj V s) (hv : ∀ s, T.var V s ≫ g s = T'.var V s)
    (hl : ∀ i, T.lit V i ≫ g _ = l i ≫ T'.lit V i)
    (hn : ∀ r, T.node V r ≫ g _ = ctxMap g _ ≫ T'.node V r) (s : G.Srt) :
    g s = T.relabel T' l V s :=
  T.fold_unique ⟨T'.var V, fun i => l i ≫ T'.lit V i, T'.node V⟩ g hv hl hn s

/-- **Theorem 40.7**: for shared labels the projections are identities. -/
theorem relabel_id (s : G.Srt) : T.relabel T (fun i => 𝟙 (Λ i)) V s = 𝟙 _ :=
  (T.eq_relabel T _ (fun _ => 𝟙 _) (fun _ => Category.comp_id _)
    (fun _ => by rw [Category.comp_id, Category.id_comp])
    (fun r => by rw [Category.comp_id, ctxMap_id, Category.id_comp]) s).symm

/-- Projections of labels compose. -/
theorem relabel_comp (s : G.Srt) :
    T.relabel T' l V s ≫ T'.relabel T'' l' V s = T.relabel T'' (fun i => l i ≫ l' i) V s :=
  T.eq_relabel T'' _ (fun s => T.relabel T' l V s ≫ T'.relabel T'' l' V s)
    (fun _ => by rw [var_relabel_assoc, var_relabel])
    (fun _ => by rw [lit_relabel_assoc, lit_relabel, Category.assoc])
    (fun r => by rw [node_relabel_assoc, node_relabel, ctxMap_comp, Category.assoc]) s

/-- **Theorem 40.7**, the equation of the proof: `R_W ∘ σ^# = (R_W ∘ σ)^# ∘ R_V`. -/
theorem bind_relabel (σ : ∀ s, V s ⟶ T.obj W s) (s : G.Srt) :
    T.bind σ s ≫ T.relabel T' l W s =
      T.relabel T' l V s ≫ T'.bind (fun s => σ s ≫ T.relabel T' l W s) s :=
  T.fold_ext ⟨fun s => σ s ≫ T.relabel T' l W s, fun i => l i ≫ T'.lit W i, T'.node W⟩
    (g := fun s => T.bind σ s ≫ T.relabel T' l W s)
    (h := fun s => T.relabel T' l V s ≫ T'.bind (fun s => σ s ≫ T.relabel T' l W s) s)
    (fun _ => by rw [var_bind_assoc]) (fun _ => by rw [lit_bind_assoc, lit_relabel])
    (fun r => by rw [node_bind_assoc, node_relabel, ctxMap_comp, Category.assoc])
    (fun _ => by rw [var_relabel_assoc, var_bind])
    (fun _ => by rw [lit_relabel_assoc, lit_bind])
    (fun r => by rw [node_relabel_assoc, node_bind, ctxMap_comp, Category.assoc]) s

/-- Projection of labels is natural in the variables. -/
theorem map_relabel (u : ∀ s, V s ⟶ W s) (s : G.Srt) :
    T.map u s ≫ T.relabel T' l W s = T.relabel T' l V s ≫ T'.map u s := by
  rw [map, bind_relabel, map]
  simp only [Category.assoc, var_relabel]

end TermAlgebra

section Generic

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable {Ω : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}
variable (D : IsDominance ρ σ) {L : ∀ A : C, PartialMapClassifier ρ σ A}
variable {I : Type} {R : Type w₃} {G : TreeSignature I R}

namespace PartialSemantics

section Relabel

variable {D} {Λ Λ' : I → C} (𝒳 : PartialSemantics L G Λ') (l : ∀ i, Λ i ⟶ Λ' i)

/-- The same semantics, with the literals named by `Λ` through `l`. -/
abbrev relabel : PartialSemantics L G Λ := ⟨𝒳.X, 𝒳.op, fun i => l i ≫ 𝒳.lit i⟩

/-- **Theorem 40.7**: evaluation after the projection of labels. -/
theorem relabel_eval (T : TermAlgebra G Λ) (T' : TermAlgebra G Λ') {W : G.Srt → C}
    (v : ∀ s, W s ⟶ (L (𝒳.X s)).obj) (s : G.Srt) :
    (𝒳.relabel l).eval D T v s = T.relabel T' l W s ≫ 𝒳.eval D T' v s := by
  rw [eval_eq_fold]
  refine (T.fold_unique _ (fun s => T.relabel T' l W s ≫ 𝒳.eval D T' v s) (fun s => ?_)
    (fun i => ?_) (fun r => ?_) s).symm
  · rw [TermAlgebra.var_relabel_assoc, var_eval]
  · rw [TermAlgebra.lit_relabel_assoc, lit_eval]
  · rw [TermAlgebra.node_relabel_assoc, node_eval, ← Category.assoc, ← ctxMap_comp]

variable [MonoidalClosed C] {Γ : C}

/-- Evaluation in a context after the projection of labels. -/
theorem relabel_peval (T : TermAlgebra G Λ) (T' : TermAlgebra G Λ') {W : G.Srt → C}
    (v : ∀ s, Γ ⊗ W s ⟶ (L (𝒳.X s)).obj) (s : G.Srt) :
    (𝒳.relabel l).peval D T v s = (Γ ◁ T.relabel T' l W s) ≫ 𝒳.peval D T' v s := by
  refine (T.pfold_unique _ (fun s => (Γ ◁ T.relabel T' l W s) ≫ 𝒳.peval D T' v s) (fun s => ?_)
    (fun i => ?_) (fun r => ?_) s).symm
  · rw [← MonoidalCategory.whiskerLeft_comp_assoc, TermAlgebra.var_relabel, var_peval]
  · rw [← MonoidalCategory.whiskerLeft_comp_assoc, TermAlgebra.lit_relabel,
      MonoidalCategory.whiskerLeft_comp_assoc, lit_peval, whiskerLeft_snd_assoc]
  · rw [← MonoidalCategory.whiskerLeft_comp_assoc, TermAlgebra.node_relabel,
      MonoidalCategory.whiskerLeft_comp_assoc, node_peval, ← Category.assoc]
    refine Eq.trans ?_ (lift_snd_assoc _ _ _).symm
    refine congrArg (· ≫ sharp D L 𝒳.X (𝒳.op r)) ?_
    refine CoherentSignature.ctx_hom_ext fun t v => ?_
    simp only [Category.assoc, TermAlgebra.pctx_proj,
      ← MonoidalCategory.whiskerLeft_comp_assoc, CoherentSignature.ctxMap_proj]

omit [MonoidalClosed C] in
/-- An exact implementation stays exact when the names of the literals change. -/
theorem Implements.relabel {𝒞 𝒳 : PartialSemantics L G Λ'} {q : ∀ s, 𝒞.X s ⟶ 𝒳.X s}
    (hq : Implements D 𝒞 𝒳 q) (l : ∀ i, Λ i ⟶ Λ' i) :
    Implements D (𝒞.relabel l) (𝒳.relabel l) q where
  op := hq.op
  lit i := by
    change (l i ≫ 𝒞.lit i) ≫ _ = l i ≫ 𝒳.lit i
    rw [Category.assoc, hq.lit]

end Relabel

/-! ## Common refinements with their labels -/

variable {Λ Λ' ΛX : I → C}

/-- **Theorem 40.7**: a common refinement of two implementations `q : C → X`, `q' : C' → X` whose
literals are named by `l : Λ_C → Λ_X` and `l' : Λ_{C'} → Λ_X`. It refines the sorts and the names of
the literals. -/
structure LabelRefinement (𝒞 : PartialSemantics L G Λ) (𝒞' : PartialSemantics L G Λ')
    (𝒳 : PartialSemantics L G ΛX) (q : ∀ s, 𝒞.X s ⟶ 𝒳.X s) (q' : ∀ s, 𝒞'.X s ⟶ 𝒳.X s)
    (l : ∀ i, Λ i ⟶ ΛX i) (l' : ∀ i, Λ' i ⟶ ΛX i) where
  /-- The refining carriers. -/
  P : G.Srt → C
  /-- The first projection of carriers. -/
  p : ∀ s, P s ⟶ 𝒞.X s
  /-- The second projection of carriers. -/
  p' : ∀ s, P s ⟶ 𝒞'.X s
  /-- The square `q p = q' p'`. -/
  comm : ∀ s, p s ≫ q s = p' s ≫ q' s
  /-- The common names of the literals. -/
  labels : I → C
  /-- The first projection of literal names. -/
  lab : ∀ i, labels i ⟶ Λ i
  /-- The second projection of literal names. -/
  lab' : ∀ i, labels i ⟶ Λ' i
  /-- The two projections name the same literal. -/
  lab_comm : ∀ i, lab i ≫ l i = lab' i ≫ l' i

namespace LabelRefinement

variable {𝒞 : PartialSemantics L G Λ} {𝒞' : PartialSemantics L G Λ'}
variable {𝒳 : PartialSemantics L G ΛX} {q : ∀ s, 𝒞.X s ⟶ 𝒳.X s} {q' : ∀ s, 𝒞'.X s ⟶ 𝒳.X s}
variable {l : ∀ i, Λ i ⟶ ΛX i} {l' : ∀ i, Λ' i ⟶ ΛX i}
variable (𝔓 : LabelRefinement 𝒞 𝒞' 𝒳 q q' l l')

/-- `q̄ = q p = q' p'`. -/
def qbar (s : G.Srt) : 𝔓.P s ⟶ 𝒳.X s := 𝔓.p s ≫ q s

/-- The literal of a common name. -/
def labX (i : I) : 𝔓.labels i ⟶ ΛX i := 𝔓.lab i ≫ l i

/-- With the literals named by the common names, the three models share their literals. -/
def toRefinement :
    Refinement (𝒞.relabel 𝔓.lab) (𝒞'.relabel 𝔓.lab') (𝒳.relabel 𝔓.labX) q q' :=
  ⟨𝔓.P, 𝔓.p, 𝔓.p', 𝔓.comm⟩

variable {D}

theorem implements_left (hq : Implements D 𝒞 (𝒳.relabel l) q) :
    Implements D (𝒞.relabel 𝔓.lab) (𝒳.relabel 𝔓.labX) q where
  op := hq.op
  lit i := by
    have h : 𝒞.lit i ≫ (liftingFunctor D L).map (q _) = l i ≫ 𝒳.lit i := hq.lit i
    change (𝔓.lab i ≫ 𝒞.lit i) ≫ _ = (𝔓.lab i ≫ l i) ≫ 𝒳.lit i
    rw [Category.assoc, h, Category.assoc]

theorem implements_right (hq' : Implements D 𝒞' (𝒳.relabel l') q') :
    Implements D (𝒞'.relabel 𝔓.lab') (𝒳.relabel 𝔓.labX) q' where
  op := hq'.op
  lit i := by
    have h : 𝒞'.lit i ≫ (liftingFunctor D L).map (q' _) = l' i ≫ 𝒳.lit i := hq'.lit i
    change (𝔓.lab' i ≫ 𝒞'.lit i) ≫ _ = (𝔓.lab i ≫ l i) ≫ 𝒳.lit i
    rw [Category.assoc, h, 𝔓.lab_comm, Category.assoc]

variable (T : TermAlgebra G 𝔓.labels) (TC : TermAlgebra G Λ) (TC' : TermAlgebra G Λ')
variable (TX : TermAlgebra G ΛX)

/-- The projection `R_V` to the trees of the first implementation. -/
abbrev left (V : G.Srt → C) (s : G.Srt) : T.obj V s ⟶ TC.obj V s := T.relabel TC 𝔓.lab V s

/-- The projection `R'_V` to the trees of the second implementation. -/
abbrev right (V : G.Srt → C) (s : G.Srt) : T.obj V s ⟶ TC'.obj V s := T.relabel TC' 𝔓.lab' V s

/-- The projection `R^X_V` to the semantic trees. -/
abbrev middle (V : G.Srt → C) (s : G.Srt) : T.obj V s ⟶ TX.obj V s := T.relabel TX 𝔓.labX V s

/-- Both implementation trees of a common tree have the same semantic tree. -/
theorem middle_eq (V : G.Srt → C) (s : G.Srt) :
    𝔓.left T TC V s ≫ TC.relabel TX l V s = 𝔓.middle T TX V s ∧
      𝔓.right T TC' V s ≫ TC'.relabel TX l' V s = 𝔓.middle T TX V s := by
  refine ⟨T.relabel_comp TC TX 𝔓.lab l s, (T.relabel_comp TC' TX 𝔓.lab' l' s).trans ?_⟩
  have e : (fun i => 𝔓.lab' i ≫ l' i) = 𝔓.labX := funext fun i => (𝔓.lab_comm i).symm
  rw [e]

variable (hq : Implements D 𝒞 (𝒳.relabel l) q) (hq' : Implements D 𝒞' (𝒳.relabel l') q')
include hq hq'

/-- **(40.5)**: `L q eval^C_{L p v} R_V = eval^X_{L q̄ v} R^X_V = L q' eval^{C'}_{L p' v} R'_V`. -/
theorem eval_eq {V : G.Srt → C} (v : ∀ s, V s ⟶ (L (𝔓.P s)).obj) (s : G.Srt) :
    𝔓.left T TC V s ≫ 𝒞.eval D TC (fun s => v s ≫ (liftingFunctor D L).map (𝔓.p s)) s ≫
        (liftingFunctor D L).map (q s) =
      𝔓.middle T TX V s ≫
        𝒳.eval D TX (fun s => v s ≫ (liftingFunctor D L).map (𝔓.qbar s)) s ∧
    𝔓.middle T TX V s ≫
        𝒳.eval D TX (fun s => v s ≫ (liftingFunctor D L).map (𝔓.qbar s)) s =
      𝔓.right T TC' V s ≫ 𝒞'.eval D TC' (fun s => v s ≫ (liftingFunctor D L).map (𝔓.p' s)) s ≫
        (liftingFunctor D L).map (q' s) := by
  have h := 𝔓.toRefinement.eval_eq (𝔓.implements_left hq) (𝔓.implements_right hq') T v s
  have e₁ := 𝒞.relabel_eval (D := D) 𝔓.lab T TC
    (fun s => v s ≫ (liftingFunctor D L).map (𝔓.p s)) s
  have e₂ := 𝒞'.relabel_eval (D := D) 𝔓.lab' T TC'
    (fun s => v s ≫ (liftingFunctor D L).map (𝔓.p' s)) s
  have e₃ := 𝒳.relabel_eval (D := D) 𝔓.labX T TX
    (fun s => v s ≫ (liftingFunctor D L).map (𝔓.qbar s)) s
  rw [← Category.assoc, ← Category.assoc, ← e₁, ← e₂, ← e₃]
  exact h

/-- **The equalities include domains.** -/
theorem domainOf_eval {V : G.Srt → C} (v : ∀ s, V s ⟶ (L (𝔓.P s)).obj) (s : G.Srt) :
    domainOf L (𝔓.left T TC V s ≫
        𝒞.eval D TC (fun s => v s ≫ (liftingFunctor D L).map (𝔓.p s)) s) =
      domainOf L (𝔓.middle T TX V s ≫
        𝒳.eval D TX (fun s => v s ≫ (liftingFunctor D L).map (𝔓.qbar s)) s) ∧
    domainOf L (𝔓.middle T TX V s ≫
        𝒳.eval D TX (fun s => v s ≫ (liftingFunctor D L).map (𝔓.qbar s)) s) =
      domainOf L (𝔓.right T TC' V s ≫
        𝒞'.eval D TC' (fun s => v s ≫ (liftingFunctor D L).map (𝔓.p' s)) s) := by
  obtain ⟨e₁, e₂⟩ := 𝔓.eval_eq T TC TC' TX hq hq' v s
  exact ⟨by rw [← e₁, ← Category.assoc, domainOf_map], by rw [e₂, ← Category.assoc, domainOf_map]⟩

/-- **On the common domain** the two implementation values have the same interpretation. -/
theorem eval_value {V : G.Srt → C} (v : ∀ s, V s ⟶ (L (𝔓.P s)).obj) {s : G.Srt} {Z : C}
    (n : Z ⟶ T.obj V s) (c : Z ⟶ 𝒞.X s) (c' : Z ⟶ 𝒞'.X s)
    (hc : n ≫ 𝔓.left T TC V s ≫
      𝒞.eval D TC (fun s => v s ≫ (liftingFunctor D L).map (𝔓.p s)) s = c ≫ (L (𝒞.X s)).defined)
    (hc' : n ≫ 𝔓.right T TC' V s ≫
      𝒞'.eval D TC' (fun s => v s ≫ (liftingFunctor D L).map (𝔓.p' s)) s =
        c' ≫ (L (𝒞'.X s)).defined) :
    c ≫ q s = c' ≫ q' s := by
  refine 𝔓.toRefinement.eval_value (𝔓.implements_left hq) (𝔓.implements_right hq') T v n c c' ?_ ?_
  · have e := 𝒞.relabel_eval (D := D) 𝔓.lab T TC
      (fun s => v s ≫ (liftingFunctor D L).map (𝔓.p s)) s
    exact (congrArg (n ≫ ·) e).trans hc
  · have e := 𝒞'.relabel_eval (D := D) 𝔓.lab' T TC'
      (fun s => v s ≫ (liftingFunctor D L).map (𝔓.p' s)) s
    exact (congrArg (n ≫ ·) e).trans hc'

/-- **The equalities respect substitution of terms**: for `τ : U → Syn_*(V)`, both implementations
evaluate `τ^#` to the semantic evaluation at the environment `eval^X_{L q̄ v} R^X_V τ`. -/
theorem bind_eq {U V : G.Srt → C} (τ : ∀ s, U s ⟶ T.obj V s)
    (v : ∀ s, V s ⟶ (L (𝔓.P s)).obj) (s : G.Srt) :
    T.bind τ s ≫ 𝔓.left T TC V s ≫
        𝒞.eval D TC (fun s => v s ≫ (liftingFunctor D L).map (𝔓.p s)) s ≫
          (liftingFunctor D L).map (q s) =
      𝔓.middle T TX U s ≫ 𝒳.eval D TX (fun s => τ s ≫ 𝔓.middle T TX V s ≫
        𝒳.eval D TX (fun s => v s ≫ (liftingFunctor D L).map (𝔓.qbar s)) s) s ∧
    𝔓.middle T TX U s ≫ 𝒳.eval D TX (fun s => τ s ≫ 𝔓.middle T TX V s ≫
        𝒳.eval D TX (fun s => v s ≫ (liftingFunctor D L).map (𝔓.qbar s)) s) s =
      T.bind τ s ≫ 𝔓.right T TC' V s ≫
        𝒞'.eval D TC' (fun s => v s ≫ (liftingFunctor D L).map (𝔓.p' s)) s ≫
          (liftingFunctor D L).map (q' s) := by
  obtain ⟨e₁, e₂⟩ := 𝔓.eval_eq T TC TC' TX hq hq' v s
  have k : T.bind τ s ≫ 𝔓.middle T TX V s ≫
      𝒳.eval D TX (fun s => v s ≫ (liftingFunctor D L).map (𝔓.qbar s)) s =
      𝔓.middle T TX U s ≫ 𝒳.eval D TX (fun s => τ s ≫ 𝔓.middle T TX V s ≫
        𝒳.eval D TX (fun s => v s ≫ (liftingFunctor D L).map (𝔓.qbar s)) s) s := by
    rw [← Category.assoc, T.bind_relabel, Category.assoc, eval_bind]
    simp only [Category.assoc]
  exact ⟨by rw [e₁, k], by rw [← e₂, k]⟩

omit hq hq' in
/-- **Coherence under further refinement**: refining the sorts along `e : P₂ → P` and the common
names along `m : Λ₂ → Λ_*` gives the same middle semantic evaluation. -/
theorem further {P₂ : G.Srt → C} (e : ∀ s, P₂ s ⟶ 𝔓.P s) {Λ₂ : I → C}
    (m : ∀ i, Λ₂ i ⟶ 𝔓.labels i) (T₂ : TermAlgebra G Λ₂) {V : G.Srt → C}
    (v : ∀ s, V s ⟶ (L (P₂ s)).obj) (s : G.Srt) :
    T₂.relabel TX (fun i => m i ≫ 𝔓.labX i) V s ≫
        𝒳.eval D TX (fun s => v s ≫ (liftingFunctor D L).map (e s ≫ 𝔓.qbar s)) s =
      T₂.relabel T m V s ≫ 𝔓.middle T TX V s ≫
        𝒳.eval D TX (fun s => (v s ≫ (liftingFunctor D L).map (e s)) ≫
          (liftingFunctor D L).map (𝔓.qbar s)) s := by
  rw [← Category.assoc (T₂.relabel T m V s), T₂.relabel_comp T TX]
  congr 1
  congr 1
  funext t
  rw [Functor.map_comp, Category.assoc]

section Parameter

variable [MonoidalClosed C] {Γ : C}

/-- **(40.5) in a context `Γ`.** -/
theorem peval_eq {V : G.Srt → C} (v : ∀ s, Γ ⊗ V s ⟶ (L (𝔓.P s)).obj) (s : G.Srt) :
    (Γ ◁ 𝔓.left T TC V s) ≫
        𝒞.peval D TC (fun s => v s ≫ (liftingFunctor D L).map (𝔓.p s)) s ≫
          (liftingFunctor D L).map (q s) =
      (Γ ◁ 𝔓.middle T TX V s) ≫
        𝒳.peval D TX (fun s => v s ≫ (liftingFunctor D L).map (𝔓.qbar s)) s ∧
    (Γ ◁ 𝔓.middle T TX V s) ≫
        𝒳.peval D TX (fun s => v s ≫ (liftingFunctor D L).map (𝔓.qbar s)) s =
      (Γ ◁ 𝔓.right T TC' V s) ≫
        𝒞'.peval D TC' (fun s => v s ≫ (liftingFunctor D L).map (𝔓.p' s)) s ≫
          (liftingFunctor D L).map (q' s) := by
  have h := 𝔓.toRefinement.peval_eq (𝔓.implements_left hq) (𝔓.implements_right hq') T v s
  have e₁ := 𝒞.relabel_peval (D := D) 𝔓.lab T TC
    (fun s => v s ≫ (liftingFunctor D L).map (𝔓.p s)) s
  have e₂ := 𝒞'.relabel_peval (D := D) 𝔓.lab' T TC'
    (fun s => v s ≫ (liftingFunctor D L).map (𝔓.p' s)) s
  have e₃ := 𝒳.relabel_peval (D := D) 𝔓.labX T TX
    (fun s => v s ≫ (liftingFunctor D L).map (𝔓.qbar s)) s
  rw [← Category.assoc, ← Category.assoc, ← e₁, ← e₂, ← e₃]
  exact h

omit hq hq' in
/-- **Parameter change** along `h : Γ' → Γ`: the pulled-back evaluation is that of the pulled-back
environment. -/
theorem peval_reindex {Γ' : C} (h : Γ' ⟶ Γ) {V : G.Srt → C}
    (v : ∀ s, Γ ⊗ V s ⟶ (L (𝔓.P s)).obj) (s : G.Srt) :
    (h ▷ T.obj V s) ≫ (Γ ◁ 𝔓.middle T TX V s) ≫
        𝒳.peval D TX (fun s => v s ≫ (liftingFunctor D L).map (𝔓.qbar s)) s =
      (Γ' ◁ 𝔓.middle T TX V s) ≫
        𝒳.peval D TX (fun s => ((h ▷ V s) ≫ v s) ≫ (liftingFunctor D L).map (𝔓.qbar s)) s := by
  rw [← whisker_exchange_assoc, PartialSemantics.peval_reindex]
  simp only [Category.assoc]

end Parameter

end LabelRefinement

end PartialSemantics

end Generic

/-! ## In `RT(B, A)`: partitioned refinements of sorts and labels -/

namespace Relative

open EffectiveTopos EffectiveTopos.Computability EffectiveTopos.Realizability
open EffectiveTopos.RealizabilityObject PartialSemantics Programs

variable {A : Type u} {p : RelativePCA A}
variable (L : ∀ Y : RealizabilityObject.{u, max u v} p,
  PartialMapClassifier truthRepresentation (sigmaTruth.{u, v} p) Y)

section Exists

variable {I : Type} {R : Type w₃} {G : TreeSignature I R}
variable {Λ Λ' ΛX : I → RealizabilityObject.{u, max u v} p}

/-- **Theorem 40.7** in `RT(B, A)`, with the names of the literals. Covers of the sorts and of the
literals have a common refinement by partitioned projective covers of the fibre products, and the
paired primitive and literal implementations lift to it by first-hit search. -/
theorem exists_labelRefinement (𝒳 : PartialSemantics L G ΛX) (𝒞 : PartialSemantics L G Λ)
    (𝒞' : PartialSemantics L G Λ') (q : ∀ s, 𝒞.X s ⟶ 𝒳.X s) (q' : ∀ s, 𝒞'.X s ⟶ 𝒳.X s)
    [∀ s, IsRegularEpi (q s)] [∀ s, IsRegularEpi (q' s)]
    (l : ∀ i, Λ i ⟶ ΛX i) (l' : ∀ i, Λ' i ⟶ ΛX i)
    [∀ i, IsRegularEpi (l i)] [∀ i, IsRegularEpi (l' i)]
    (hq : Implements rosoliniDominance 𝒞 (𝒳.relabel l) q)
    (hq' : Implements rosoliniDominance 𝒞' (𝒳.relabel l') q') :
    ∃ (𝔓 : LabelRefinement 𝒞 𝒞' 𝒳 q q' l l') (V : G.Srt → Assembly.{u, max u v} p)
      (W : I → Assembly.{u, max u v} p),
      (∀ s, Assembly.IsPartitioned (V s)) ∧ (∀ i, Assembly.IsPartitioned (W i)) ∧
      𝔓.P = (fun s => Assembly.quotientObject (V s)) ∧
      𝔓.labels = (fun i => Assembly.quotientObject (W i)) ∧
      (∀ s, IsRegularEpi (pullback.lift (𝔓.p s) (𝔓.p' s) (𝔓.comm s))) ∧
      (∀ i, IsRegularEpi (pullback.lift (𝔓.lab i) (𝔓.lab' i) (𝔓.lab_comm i))) ∧
      (∀ s, IsRegularEpi (𝔓.qbar s)) ∧ (∀ i, IsRegularEpi (𝔓.labX i)) ∧
      ∃ (op : ∀ k, ctx 𝔓.P (G.dom k) ⟶ (L (𝔓.P (G.cod k))).obj)
        (lit : ∀ i, 𝔓.labels i ⟶ (L (𝔓.P (G.litSort i))).obj),
        Implements rosoliniDominance ⟨𝔓.P, op, lit⟩ (𝒞.relabel 𝔓.lab) 𝔓.p ∧
          Implements rosoliniDominance ⟨𝔓.P, op, lit⟩ (𝒞'.relabel 𝔓.lab') 𝔓.p' ∧
          Implements rosoliniDominance ⟨𝔓.P, op, lit⟩ (𝒳.relabel 𝔓.labX) 𝔓.qbar := by
  choose V hV r hr hproj _ _ hcov using fun s => exists_partitioned_refinement (q s) (q' s)
  choose W hW t ht htproj _ _ htcov using fun i => exists_partitioned_refinement (l i) (l' i)
  let 𝔓 : LabelRefinement 𝒞 𝒞' 𝒳 q q' l l' :=
    { P := fun s => Assembly.quotientObject (V s)
      p := fun s => r s ≫ pullback.fst _ _
      p' := fun s => r s ≫ pullback.snd _ _
      comm := fun s => by rw [Category.assoc, Category.assoc, pullback.condition]
      labels := fun i => Assembly.quotientObject (W i)
      lab := fun i => t i ≫ pullback.fst _ _
      lab' := fun i => t i ≫ pullback.snd _ _
      lab_comm := fun i => by rw [Category.assoc, Category.assoc, pullback.condition] }
  have := hr
  obtain ⟨op, lit, h₁, h₂, h₃⟩ := exists_refined_semantics L (𝒳.relabel 𝔓.labX) (𝒞.relabel 𝔓.lab)
    (𝒞'.relabel 𝔓.lab') q q' (𝔓.implements_left hq) (𝔓.implements_right hq') 𝔓.P r hproj htproj
  refine ⟨𝔓, V, W, hV, hW, rfl, rfl, fun s => ?_, fun i => ?_, hcov, htcov, op, lit, h₁, h₂, h₃⟩
  · have e : pullback.lift (𝔓.p s) (𝔓.p' s) (𝔓.comm s) = r s :=
      pullback.hom_ext (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
    rw [e]
    exact hr s
  · have e : pullback.lift (𝔓.lab i) (𝔓.lab' i) (𝔓.lab_comm i) = t i :=
      pullback.hom_ext (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
    rw [e]
    exact ht i

end Exists

/-! ### The trees of `Eff` -/

/-- A cover by a partitioned assembly, written with a naming map. -/
theorem exists_named_cover (X : RealizabilityObject.{u, max u v} p) :
    ∃ (P : Type (max u v)) (_ : Named p P) (q : Names.{u, v} p P ⟶ X), IsRegularEpi q := by
  obtain ⟨V, hV, q, hq⟩ := exists_partitioned_cover X
  let : Named p V.Carrier := ⟨fun x => (V.inhabited x).choose⟩
  let e : assemblyOf.{u, max u v} p V.Carrier ≅ V :=
    { hom := ⟨id, p.identity, RelativePCA.identity_mem, fun a x ha =>
        ⟨a, by simp, by
          rw [show a = (V.inhabited x).choose from ha]
          exact (V.inhabited x).choose_spec⟩⟩
      inv := ⟨id, p.identity, RelativePCA.identity_mem, fun a x ha =>
        ⟨a, by simp, Assembly.IsPartitioned.unique_realizer x _ _ ha
          (V.inhabited x).choose_spec⟩⟩
      hom_inv_id := Assembly.Hom.ext fun _ => rfl
      inv_hom_id := Assembly.Hom.ext fun _ => rfl }
  let e' := Assembly.embedding.mapIso e
  have : IsRegularEpi (e'.hom ≫ q) := by infer_instance
  exact ⟨V.Carrier, inferInstance, e'.hom ≫ q, this⟩

variable {I : Type} {R : Type (max u v)} {G : TreeSignature I R} {P P' : I → Type (max u v)}
variable [Named p I] [∀ i, Named p (P i)] [∀ i, Named p (P' i)] [Named p R] [Selectable p R]
variable [Selectable p I] {ΛX : I → RealizabilityObject.{u, max u v} p}

/-- **Theorem 40.7 for the trees of `Eff`**, with the names of the literals. Let two exact
implementations name the literals by `l : P_i ↠ Λ_X` and `l' : P'_i ↠ Λ_X`. There are a common
refinement by projective covers, common names `Q_i` of the literals, and the trees `T` over them, on
which (40.5) holds with the projections `R_V`, `R^X_V`, `R'_V`, for every partial-value environment.
The equation includes domains. -/
theorem exists_labelRefinement_eff (𝒳 : PartialSemantics L G ΛX)
    (𝒞 : PartialSemantics L G (fun i => Names.{u, v} p (P i)))
    (𝒞' : PartialSemantics L G (fun i => Names.{u, v} p (P' i)))
    (q : ∀ s, 𝒞.X s ⟶ 𝒳.X s) (q' : ∀ s, 𝒞'.X s ⟶ 𝒳.X s)
    [∀ s, IsRegularEpi (q s)] [∀ s, IsRegularEpi (q' s)]
    (l : ∀ i, Names.{u, v} p (P i) ⟶ ΛX i) (l' : ∀ i, Names.{u, v} p (P' i) ⟶ ΛX i)
    [∀ i, IsRegularEpi (l i)] [∀ i, IsRegularEpi (l' i)]
    (hq : Implements rosoliniDominance 𝒞 (𝒳.relabel l) q)
    (hq' : Implements rosoliniDominance 𝒞' (𝒳.relabel l') q') (TX : TermAlgebra G ΛX) :
    ∃ (𝔓 : LabelRefinement 𝒞 𝒞' 𝒳 q q' l l') (T : TermAlgebra G 𝔓.labels),
      (∀ s, RegularProjective (𝔓.P s)) ∧ (∀ i, RegularProjective (𝔓.labels i)) ∧
      (∀ s, IsRegularEpi (𝔓.qbar s)) ∧ (∀ i, IsRegularEpi (𝔓.labX i)) ∧
      ∀ {V : G.Srt → RealizabilityObject.{u, max u v} p} (v : ∀ s, V s ⟶ (L (𝔓.P s)).obj)
        (s : G.Srt),
        (𝔓.left T (termAlgebra (p := p) G P) V s ≫
            𝒞.eval rosoliniDominance (termAlgebra (p := p) G P)
              (fun s => v s ≫ (liftingFunctor rosoliniDominance L).map (𝔓.p s)) s ≫
                (liftingFunctor rosoliniDominance L).map (q s) =
          𝔓.middle T TX V s ≫ 𝒳.eval rosoliniDominance TX
            (fun s => v s ≫ (liftingFunctor rosoliniDominance L).map (𝔓.qbar s)) s ∧
        𝔓.middle T TX V s ≫ 𝒳.eval rosoliniDominance TX
            (fun s => v s ≫ (liftingFunctor rosoliniDominance L).map (𝔓.qbar s)) s =
          𝔓.right T (termAlgebra (p := p) G P') V s ≫
            𝒞'.eval rosoliniDominance (termAlgebra (p := p) G P')
              (fun s => v s ≫ (liftingFunctor rosoliniDominance L).map (𝔓.p' s)) s ≫
                (liftingFunctor rosoliniDominance L).map (q' s)) ∧
        (domainOf L (𝔓.left T (termAlgebra (p := p) G P) V s ≫
            𝒞.eval rosoliniDominance (termAlgebra (p := p) G P)
              (fun s => v s ≫ (liftingFunctor rosoliniDominance L).map (𝔓.p s)) s) =
          domainOf L (𝔓.middle T TX V s ≫ 𝒳.eval rosoliniDominance TX
            (fun s => v s ≫ (liftingFunctor rosoliniDominance L).map (𝔓.qbar s)) s) ∧
        domainOf L (𝔓.middle T TX V s ≫ 𝒳.eval rosoliniDominance TX
            (fun s => v s ≫ (liftingFunctor rosoliniDominance L).map (𝔓.qbar s)) s) =
          domainOf L (𝔓.right T (termAlgebra (p := p) G P') V s ≫
            𝒞'.eval rosoliniDominance (termAlgebra (p := p) G P')
              (fun s => v s ≫ (liftingFunctor rosoliniDominance L).map (𝔓.p' s)) s)) := by
  choose V hV r hr hproj _ _ hcov using fun s => exists_partitioned_refinement (q s) (q' s)
  choose Q hQ t ht using fun i => exists_named_cover (pullback (l i) (l' i))
  let 𝔓 : LabelRefinement 𝒞 𝒞' 𝒳 q q' l l' :=
    { P := fun s => Assembly.quotientObject (V s)
      p := fun s => r s ≫ pullback.fst _ _
      p' := fun s => r s ≫ pullback.snd _ _
      comm := fun s => by rw [Category.assoc, Category.assoc, pullback.condition]
      labels := fun i => Names.{u, v} p (Q i)
      lab := fun i => t i ≫ pullback.fst _ _
      lab' := fun i => t i ≫ pullback.snd _ _
      lab_comm := fun i => by rw [Category.assoc, Category.assoc, pullback.condition] }
  refine ⟨𝔓, termAlgebra (p := p) G Q, hproj, fun i => names_projective, hcov, fun i => ?_,
    fun v s => ⟨𝔓.eval_eq _ _ _ TX hq hq' v s, 𝔓.domainOf_eval _ _ _ TX hq hq' v s⟩⟩
  have : IsRegularEpi (pullback.fst (l i) (l' i)) :=
    Regular.regularEpiIsStableUnderBaseChange.of_isPullback
      (IsPullback.of_hasPullback (l i) (l' i)).flip (inferInstanceAs (IsRegularEpi (l' i)))
  have : IsRegularEpi (t i ≫ pullback.fst (l i) (l' i)) := isRegularEpi_comp _ _
  exact isRegularEpi_comp (t i ≫ pullback.fst (l i) (l' i)) (l i)

end Relative

end EffectiveDomainTheory
