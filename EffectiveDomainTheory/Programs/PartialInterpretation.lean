import EffectiveDomainTheory.Programs.TermAlgebras
import EffectiveDomainTheory.DomainTheory.LiftedStrengthLaws
import EffectiveDomainTheory.Programs.PresentationEnhancement

/-!
# Interpretation on partial values (Construction 40.4, Proposition 40.5)

> For each primitive `o : ∏_{k=1}^n X_{s_k} → L X_t`, put
> `o♯ : ∏ L X_{s_k} --seq--> L(∏ X_{s_k}) --L(o)--> L² X_t --μ^L--> L X_t`.
> Here `seq` is the finite product operation supplied by the commutative strength of `L`; its
> extent is the conjunction of the argument extents. The nullary case uses the unit at the
> terminal object. Interpret each literal by its supplied partial value, using `η^L` for a total
> value. Tree recursion defines `α_X : Syn(LX) → LX`.

Throughout, `L` is the classifier of `Σ`-partial maps of a dominance in a regular category with
finite products, and the trees are those of a `TermAlgebra`.

* `seq`: the finite product operation, built from the double strength of the commutative strength
  (`liftingStrength_isCommutative`); for the empty context it is the unit `η^L` at the terminal
  object. `seq_value`: its extent is the conjunction of the argument extents, with the tuple of
  their values. `seq_natural`: it is natural in the context.
* `sharp o`: `o♯ = μ^L ∘ L(o) ∘ seq`, equation (40.1). `sharp_value`: `o♯` is defined exactly
  where all arguments are defined and `o` is defined at their values. `sharp_nil`: the nullary
  case is `o` itself. `sharp_natural`: a square of primitives gives a square of their lifts.
* `PartialSemantics`: the semantic sorts `X_s`, the primitives `o_r` and the partial values of the
  literals. `PartialSemantics.ofTotal`: total literals enter through `η^L`.
* `interp`: `α_X`, with its clauses `var_interp`, `lit_interp`, `node_interp`.
* **Proposition 40.5.** `var_interp` and `join_interp` are the algebra equations (40.2).
  `eval v = α_X ∘ Syn(v)`; `eval_bind` is the substitution equation (40.3). `eval_bind_extent`
  spells out that it is an equality of extents and of values on them. The proofs are the
  manuscript's: the clauses, then uniqueness of tree recursion.
* **Parameter contexts.** `peval v` evaluates in a context `Γ` with an environment
  `v : Γ × W → LX`; it is relabelling in context followed by `α_X` (`peval_eq`). `peval_pbind` is
  (40.3) in context, `pinterp_var`, `pinterp_join` are (40.2) in context, `peval_reindex` is the
  change of parameter and `peval_const` the comparison with parameter-free environments.
-/

noncomputable section

universe u v w₃

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open CoherentSignature (Var ctx ctxMap tuple ctx_hom_ext ctxMap_proj ctxMap_proj_assoc ctxMap_comp
  ctxMap_id tuple_proj tuple_proj_assoc)
open PartialMapClassifier (liftingFunctor liftingMonad liftingStrength bind)
open EffectiveTopos.Partiality

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable {Ω : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}
variable (D : IsDominance ρ σ) (L : ∀ A : C, PartialMapClassifier ρ σ A)

namespace Terms

variable {S : Type}

/-- The family of partial values `L X_s`. -/
abbrev lifted (X : S → C) : S → C := fun s => (L (X s)).obj

/-- **`seq`**: the finite product operation of the commutative strength. The empty context is
the unit at the terminal object. -/
def seq (X : S → C) : (Γ : List S) → ctx (lifted L X) Γ ⟶ (L (ctx X Γ)).obj
  | [] => (L (𝟙_ C)).defined
  | s :: Γ => (seq X Γ ⊗ₘ 𝟙 _) ≫
      leftDoubleStrength (M := liftingMonad D L) (liftingStrength D L) (ctx X Γ) (X s)

/-- **The extent of `seq` is the conjunction of the argument extents**, and its value is the
tuple of the argument values. -/
theorem seq_value (X : S → C) {T : C} : ∀ {Γ : List S} (u : T ⟶ ctx (lifted L X) Γ)
    (w : T ⟶ ctx X Γ), u ≫ seq D L X Γ = w ≫ (L (ctx X Γ)).defined ↔
      ∀ t (v : Var Γ t), u ≫ v.proj = (w ≫ v.proj) ≫ (L (X t)).defined
  | [], u, w => by
    refine ⟨fun _ _ v => (nomatch v), fun _ => ?_⟩
    change u ≫ (L (𝟙_ C)).defined = w ≫ (L (𝟙_ C)).defined
    rw [toUnit_unique u w]
    rfl
  | s :: Γ, u, w => by
    revert u w
    change ∀ (u : T ⟶ ctx (lifted L X) Γ ⊗ lifted L X s) (w : T ⟶ ctx X Γ ⊗ X s),
      u ≫ (seq D L X Γ ⊗ₘ 𝟙 _) ≫ leftDoubleStrength (M := liftingMonad D L)
        (liftingStrength D L) (ctx X Γ) (X s) = w ≫ (L (ctx X Γ ⊗ X s)).defined ↔
      ∀ t (v : Var (s :: Γ) t), u ≫ v.proj = (w ≫ v.proj) ≫ (L (X t)).defined
    intro u w
    rw [← Category.assoc, PartialMapClassifier.leftDouble_value]
    have ih := seq_value X (Γ := Γ) (u ≫ fst _ _) (w ≫ fst _ _)
    simp only [Category.assoc] at ih
    simp only [Category.assoc, tensorHom_fst, tensorHom_snd, Category.comp_id, ih]
    constructor
    · rintro ⟨h₁, h₂⟩ t v
      cases v with
      | zero => simpa using h₂
      | succ v => simpa [Category.assoc] using h₁ t v
    · intro h
      exact ⟨fun t v => by simpa [Category.assoc] using h t v.succ, by simpa using h s .zero⟩

omit [CartesianMonoidalCategory C] in
/-- The unit of `L` is natural. -/
@[reassoc (attr := simp)]
theorem defined_map {X Y : C} (f : X ⟶ Y) :
    (L X).defined ≫ (liftingFunctor D L).map f = f ≫ (L Y).defined :=
  PartialMapClassifier.unit_bind D L _

/-- `seq` is natural in the context. -/
theorem seq_natural {X Y : S → C} (h : ∀ s, X s ⟶ Y s) (Γ : List S) :
    seq D L X Γ ≫ (liftingFunctor D L).map (ctxMap h Γ) =
      ctxMap (fun s => (liftingFunctor D L).map (h s)) Γ ≫ seq D L Y Γ := by
  apply (L (ctx Y Γ)).hom_ext
  intro T x y
  rw [← Category.assoc, Partial.map_value, ← Category.assoc, seq_value]
  constructor
  · rintro ⟨w, hw, rfl⟩ t v
    rw [seq_value] at hw
    simp only [Category.assoc, ctxMap_proj, ← Category.assoc x, hw t v]
    rw [PartialMapClassifier.unit_bind]
  · intro hx
    have k : ∀ t (v : Var Γ t), ∃ w : T ⟶ X t, x ≫ v.proj = w ≫ (L (X t)).defined ∧
        y ≫ v.proj = w ≫ h t := fun t v => by
      have := hx t v
      rw [Category.assoc, ctxMap_proj, ← Category.assoc, Partial.map_value] at this
      obtain ⟨w, hw, e⟩ := this
      exact ⟨w, hw, e⟩
    choose w hw e using k
    refine ⟨tuple Γ w, (seq_value D L X x _).mpr fun t v => by rw [tuple_proj, hw], ?_⟩
    exact ctx_hom_ext fun t v => by rw [e, Category.assoc, ctxMap_proj, tuple_proj_assoc]

/-- **Equation (40.1)**: `o♯ = μ^L ∘ L(o) ∘ seq`. -/
def sharp (X : S → C) {Γ : List S} {Y : C} (o : ctx X Γ ⟶ (L Y).obj) :
    ctx (lifted L X) Γ ⟶ (L Y).obj :=
  seq D L X Γ ≫ (liftingFunctor D L).map o ≫ bind D L (𝟙 (L Y).obj)

/-- `o♯` is defined exactly where every argument is defined and `o` is defined at their
values, with the value of `o` there. -/
theorem sharp_value (X : S → C) {Γ : List S} {Y : C} (o : ctx X Γ ⟶ (L Y).obj) {T : C}
    (u : T ⟶ ctx (lifted L X) Γ) (y : T ⟶ Y) :
    u ≫ sharp D L X o = y ≫ (L Y).defined ↔ ∃ w : T ⟶ ctx X Γ,
      (∀ t (v : Var Γ t), u ≫ v.proj = (w ≫ v.proj) ≫ (L (X t)).defined) ∧
        w ≫ o = y ≫ (L Y).defined := by
  rw [sharp, ← Category.assoc, ← Category.assoc, Partial.mult_value]
  constructor
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨w, hw, e⟩ := (Partial.map_value D _ _ _).mp hb
    exact ⟨w, (seq_value D L X u w).mp hw, e.symm⟩
  · rintro ⟨w, hw, ho⟩
    exact ⟨_, (Partial.map_value D _ _ _).mpr ⟨w, (seq_value D L X u w).mpr hw, rfl⟩, ho⟩

/-- **The nullary case**: through the unit at the terminal object, `o♯ = o`. -/
theorem sharp_nil (X : S → C) {Y : C} (o : ctx X [] ⟶ (L Y).obj) : sharp D L X o = o := by
  have key : ∀ o' : 𝟙_ C ⟶ (L Y).obj,
      (L (𝟙_ C)).defined ≫ (liftingFunctor D L).map o' ≫ bind D L (𝟙 (L Y).obj) = o' :=
    fun o' => by rw [defined_map_assoc, PartialMapClassifier.unit_bind, Category.comp_id]
  exact key o

/-- A square of primitives gives a square of their lifts. -/
theorem sharp_natural {X X' : S → C} (q : ∀ s, X' s ⟶ X s) {Γ : List S} {Y Y' : C}
    (r : Y' ⟶ Y) (o : ctx X Γ ⟶ (L Y).obj) (o' : ctx X' Γ ⟶ (L Y').obj)
    (h : o' ≫ (liftingFunctor D L).map r = ctxMap q Γ ≫ o) :
    sharp D L X' o' ≫ (liftingFunctor D L).map r =
      ctxMap (fun s => (liftingFunctor D L).map (q s)) Γ ≫ sharp D L X o := by
  have hμ : bind D L (𝟙 (L Y').obj) ≫ (liftingFunctor D L).map r =
      (liftingFunctor D L).map ((liftingFunctor D L).map r) ≫ bind D L (𝟙 (L Y).obj) :=
    ((liftingMonad D L).μ.naturality r).symm
  rw [sharp, sharp, Category.assoc, Category.assoc, hμ, ← Category.assoc
    ((liftingFunctor D L).map o'), ← Functor.map_comp, h, Functor.map_comp, ← Category.assoc,
    ← Category.assoc, seq_natural]
  simp only [Category.assoc]

end Terms

open Terms

variable {I : Type} {R : Type w₃} (G : TreeSignature I R) (Lit : I → C)

/-- The semantic data of Construction 40.4: sorts, primitives into partial values, and the
supplied partial values of the literals. -/
structure PartialSemantics where
  /-- The semantic sorts. -/
  X : G.Srt → C
  /-- The primitives `o_r : ∏_k X_{s_k} → L X_t`. -/
  op : ∀ r, ctx X (G.dom r) ⟶ (L (X (G.cod r))).obj
  /-- The supplied partial value of a literal. -/
  lit : ∀ i, Lit i ⟶ (L (X (G.litSort i))).obj

variable {G Lit}

/-- Total literal values enter through the unit `η^L`. -/
def PartialSemantics.ofTotal (X : G.Srt → C) (op : ∀ r, ctx X (G.dom r) ⟶ (L (X (G.cod r))).obj)
    (lit : ∀ i, Lit i ⟶ X (G.litSort i)) : PartialSemantics L G Lit :=
  ⟨X, op, fun i => lit i ≫ (L _).defined⟩

namespace PartialSemantics

variable {D L} (𝒳 : PartialSemantics L G Lit) (T : TermAlgebra G Lit)
variable {V W : G.Srt → C}

variable (D) in
/-- The clauses of Construction 40.4: a variable returns its partial value, a literal its
supplied interpretation, and a constructor applies `o♯` to the results of its children. -/
def algebra : TreeAlgebra G Lit (lifted L 𝒳.X) (lifted L 𝒳.X) :=
  ⟨fun _ => 𝟙 _, 𝒳.lit, fun r => sharp D L 𝒳.X (𝒳.op r)⟩

variable (D) in
/-- **The interpretation `α_X : Syn(LX) → LX`** of Construction 40.4. -/
def interp (s : G.Srt) : T.obj (lifted L 𝒳.X) s ⟶ (L (𝒳.X s)).obj :=
  T.fold (𝒳.algebra D) s

/-- **(40.2), unit equation**: `α_X ∘ η^Syn = id`. -/
@[reassoc (attr := simp)]
theorem var_interp (s : G.Srt) : T.var _ s ≫ 𝒳.interp D T s = 𝟙 _ :=
  T.fold_var _ s

@[reassoc (attr := simp)]
theorem lit_interp (i : I) : T.lit _ i ≫ 𝒳.interp D T _ = 𝒳.lit i :=
  T.fold_lit _ i

@[reassoc]
theorem node_interp (r : R) :
    T.node _ r ≫ 𝒳.interp D T _ = ctxMap (𝒳.interp D T) _ ≫ sharp D L 𝒳.X (𝒳.op r) :=
  T.fold_node _ r

variable (D) in
/-- `eval_v = α_X ∘ Syn(v)`, for an environment of partial values `v : W → LX`. -/
def eval (v : ∀ s, W s ⟶ (L (𝒳.X s)).obj) (s : G.Srt) : T.obj W s ⟶ (L (𝒳.X s)).obj :=
  T.map v s ≫ 𝒳.interp D T s

/-- `eval_v` is the recursion with the variable clause `v`. -/
theorem eval_eq_fold (v : ∀ s, W s ⟶ (L (𝒳.X s)).obj) (s : G.Srt) :
    𝒳.eval D T v s = T.fold ⟨v, 𝒳.lit, fun r => sharp D L 𝒳.X (𝒳.op r)⟩ s :=
  T.fold_unique _ (fun s => 𝒳.eval D T v s) (fun s => by simp [eval]) (fun i => by simp [eval])
    (fun r => by
      rw [eval, TermAlgebra.node_map_assoc, node_interp, ← Category.assoc, ← ctxMap_comp]
      rfl)
    s

@[reassoc (attr := simp)]
theorem var_eval (v : ∀ s, W s ⟶ (L (𝒳.X s)).obj) (s : G.Srt) :
    T.var W s ≫ 𝒳.eval D T v s = v s := by
  rw [eval_eq_fold, TermAlgebra.fold_var]

@[reassoc (attr := simp)]
theorem lit_eval (v : ∀ s, W s ⟶ (L (𝒳.X s)).obj) (i : I) :
    T.lit W i ≫ 𝒳.eval D T v _ = 𝒳.lit i := by
  rw [eval_eq_fold, TermAlgebra.fold_lit]

@[reassoc]
theorem node_eval (v : ∀ s, W s ⟶ (L (𝒳.X s)).obj) (r : R) :
    T.node W r ≫ 𝒳.eval D T v _ = ctxMap (𝒳.eval D T v) _ ≫ sharp D L 𝒳.X (𝒳.op r) := by
  have e : 𝒳.eval D T v = T.fold ⟨v, 𝒳.lit, fun r => sharp D L 𝒳.X (𝒳.op r)⟩ :=
    funext (𝒳.eval_eq_fold T v)
  rw [e, TermAlgebra.fold_node]

/-- **(40.2), multiplication equation**: `α_X ∘ μ^Syn = α_X ∘ Syn(α_X)`. -/
theorem join_interp (s : G.Srt) :
    T.join _ s ≫ 𝒳.interp D T s = T.map (𝒳.interp D T) s ≫ 𝒳.interp D T s := by
  change _ = 𝒳.eval D T (𝒳.interp D T) s
  rw [eval_eq_fold]
  refine T.fold_unique _ (fun s => T.join _ s ≫ 𝒳.interp D T s) (fun s => ?_) (fun i => ?_)
    (fun r => ?_) s
  · rw [TermAlgebra.var_join_assoc]
  · rw [TermAlgebra.join, TermAlgebra.lit_bind_assoc, lit_interp]
  · rw [TermAlgebra.join, TermAlgebra.node_bind_assoc, node_interp, ← Category.assoc,
      ← ctxMap_comp]
    rfl

/-- **(40.3)**: `eval_v ∘ σ^# = eval_{eval_v ∘ σ}`. -/
theorem eval_bind (σ : ∀ s, V s ⟶ T.obj W s) (v : ∀ s, W s ⟶ (L (𝒳.X s)).obj) (s : G.Srt) :
    T.bind σ s ≫ 𝒳.eval D T v s = 𝒳.eval D T (fun s => σ s ≫ 𝒳.eval D T v s) s := by
  rw [eval_eq_fold _ _ (fun s => σ s ≫ 𝒳.eval D T v s)]
  refine T.fold_unique _ (fun s => T.bind σ s ≫ 𝒳.eval D T v s) (fun s => ?_) (fun i => ?_)
    (fun r => ?_) s
  · rw [TermAlgebra.var_bind_assoc]
  · rw [TermAlgebra.lit_bind_assoc, lit_eval]
  · rw [TermAlgebra.node_bind_assoc, node_eval, ← Category.assoc, ← ctxMap_comp]

/-- **(40.3) as an equality of partial results**: the two sides have the same extent, and the
same value on it. -/
theorem eval_bind_extent (σ : ∀ s, V s ⟶ T.obj W s) (v : ∀ s, W s ⟶ (L (𝒳.X s)).obj)
    (s : G.Srt) :
    domainOf L (T.bind σ s ≫ 𝒳.eval D T v s) =
        domainOf L (𝒳.eval D T (fun s => σ s ≫ 𝒳.eval D T v s) s) ∧
      ∀ ⦃Z : C⦄ (n : Z ⟶ T.obj V s) (y y' : Z ⟶ 𝒳.X s),
        n ≫ T.bind σ s ≫ 𝒳.eval D T v s = y ≫ (L (𝒳.X s)).defined →
          n ≫ 𝒳.eval D T (fun s => σ s ≫ 𝒳.eval D T v s) s = y' ≫ (L (𝒳.X s)).defined →
            y = y' :=
  (partial_eq_iff L _ _).mp (𝒳.eval_bind T σ v s)

/-! ### Parameter contexts -/

section Parameter

variable [MonoidalClosed C] {Γ : C}

variable (D) in
/-- Evaluation in the context `Γ`, with an environment `v : Γ × W → LX`. -/
def peval (v : ∀ s, Γ ⊗ W s ⟶ (L (𝒳.X s)).obj) (s : G.Srt) :
    Γ ⊗ T.obj W s ⟶ (L (𝒳.X s)).obj :=
  T.pfold ⟨v, fun i => snd _ _ ≫ 𝒳.lit i, fun r => snd _ _ ≫ sharp D L 𝒳.X (𝒳.op r)⟩ s

@[reassoc (attr := simp)]
theorem var_peval (v : ∀ s, Γ ⊗ W s ⟶ (L (𝒳.X s)).obj) (s : G.Srt) :
    (Γ ◁ T.var W s) ≫ 𝒳.peval D T v s = v s :=
  T.pfold_var _ s

@[reassoc (attr := simp)]
theorem lit_peval (v : ∀ s, Γ ⊗ W s ⟶ (L (𝒳.X s)).obj) (i : I) :
    (Γ ◁ T.lit W i) ≫ 𝒳.peval D T v _ = snd _ _ ≫ 𝒳.lit i :=
  T.pfold_lit _ i

@[reassoc]
theorem node_peval (v : ∀ s, Γ ⊗ W s ⟶ (L (𝒳.X s)).obj) (r : R) :
    (Γ ◁ T.node W r) ≫ 𝒳.peval D T v _ =
      TermAlgebra.pctx (𝒳.peval D T v) _ ≫ sharp D L 𝒳.X (𝒳.op r) := by
  rw [peval, TermAlgebra.pfold_node, lift_snd_assoc]; rfl

omit [Regular C] [MonoidalClosed C] in
theorem pctx_ctxMap {X Y Z : G.Srt → C} (g : ∀ s, Γ ⊗ X s ⟶ Y s) (h : ∀ s, Y s ⟶ Z s)
    (Δ : List G.Srt) :
    TermAlgebra.pctx g Δ ≫ ctxMap h Δ = TermAlgebra.pctx (fun s => g s ≫ h s) Δ :=
  ctx_hom_ext fun t v => by simp

/-- Evaluation in context is relabelling in context followed by `α_X`. -/
theorem peval_eq (v : ∀ s, Γ ⊗ W s ⟶ (L (𝒳.X s)).obj) (s : G.Srt) :
    𝒳.peval D T v s = T.pbind (fun s => v s ≫ T.var (lifted L 𝒳.X) s) s ≫ 𝒳.interp D T s :=
  (T.pfold_unique _ (fun s => T.pbind (fun s => v s ≫ T.var (lifted L 𝒳.X) s) s ≫ 𝒳.interp D T s)
    (fun s => by simp) (fun i => by simp)
    (fun r => by
      rw [TermAlgebra.node_pbind_assoc, node_interp, ← Category.assoc, pctx_ctxMap,
        lift_snd_assoc]) s).symm

/-- A parameter-free environment evaluates after the projection. -/
theorem peval_const (v : ∀ s, W s ⟶ (L (𝒳.X s)).obj) (s : G.Srt) :
    𝒳.peval D T (fun s => snd Γ (W s) ≫ v s) s = snd _ _ ≫ 𝒳.eval D T v s := by
  rw [eval_eq_fold, ← TermAlgebra.pfold_const]
  rfl

omit [MonoidalClosed C] in
/-- **(40.2) in context**: the unit equation. -/
theorem pinterp_var (s : G.Srt) :
    (Γ ◁ T.var _ s) ≫ snd _ _ ≫ 𝒳.interp D T s = snd _ _ := by
  rw [whiskerLeft_snd_assoc, var_interp, Category.comp_id]

omit [MonoidalClosed C] in
/-- **(40.2) in context**: the multiplication equation. -/
theorem pinterp_join (s : G.Srt) :
    (Γ ◁ T.join _ s) ≫ snd _ _ ≫ 𝒳.interp D T s =
      (Γ ◁ T.map (𝒳.interp D T) s) ≫ snd _ _ ≫ 𝒳.interp D T s := by
  rw [whiskerLeft_snd_assoc, whiskerLeft_snd_assoc, join_interp]

/-- **(40.3) in context**: substitution in context and evaluation in context. -/
theorem peval_pbind (σ : ∀ s, Γ ⊗ V s ⟶ T.obj W s) (v : ∀ s, Γ ⊗ W s ⟶ (L (𝒳.X s)).obj)
    (s : G.Srt) :
    lift (fst _ _) (T.pbind σ s) ≫ 𝒳.peval D T v s =
      𝒳.peval D T (fun s => lift (fst _ _) (σ s) ≫ 𝒳.peval D T v s) s := by
  refine T.pfold_unique _ (fun s => lift (fst _ _) (T.pbind σ s) ≫ 𝒳.peval D T v s)
    (fun s => ?_) (fun i => ?_) (fun r => ?_) s
  · rw [TermAlgebra.whiskerLeft_lift_fst_assoc, TermAlgebra.var_pbind]
  · rw [TermAlgebra.whiskerLeft_lift_fst_assoc, TermAlgebra.lit_pbind]
    rw [show lift (fst Γ (Lit i)) (snd _ _ ≫ T.lit W i) = (Γ ◁ T.lit W i) by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp, lit_peval]
  · rw [TermAlgebra.whiskerLeft_lift_fst_assoc, TermAlgebra.node_pbind]
    rw [show lift (fst _ _) (TermAlgebra.pctx (T.pbind σ) _ ≫ T.node W r) = lift (fst _ _)
        (TermAlgebra.pctx (T.pbind σ) _) ≫ (Γ ◁ T.node W r) by
      rw [TermAlgebra.lift_fst_whiskerLeft]]
    rw [Category.assoc, node_peval, ← Category.assoc, TermAlgebra.lift_fst_pctx, lift_snd_assoc]

/-- **Change of parameter** along `h : Γ' → Γ`. -/
theorem peval_reindex {Γ' : C} (h : Γ' ⟶ Γ) (v : ∀ s, Γ ⊗ W s ⟶ (L (𝒳.X s)).obj)
    (s : G.Srt) :
    (h ▷ T.obj W s) ≫ 𝒳.peval D T v s = 𝒳.peval D T (fun s => (h ▷ W s) ≫ v s) s := by
  rw [peval, TermAlgebra.pfold_reindex, peval]
  congr 1
  simp only [ParamAlgebra.reindex, whiskerRight_snd_assoc]

end Parameter

end PartialSemantics

end EffectiveDomainTheory
