import EffectiveDomainTheory.Programs.ChainQuotients
import EffectiveDomainTheory.Programs.SyntaxFolds
import EffectiveDomainTheory.Programs.TermAlgebras

/-!
# The substitution monad on families in `Eff` (Proposition 40.3)

Proposition 40.3: "It also gives a monad on families in `Eff`, agreeing on the presented trees."
Its proof: "The internal construction has the same clauses and equations. Encoding and decoding
are inverse on each constructor, hence inverse on trees by induction."

This module constructs, in `RT(B, A)`, the finite trees with variable leaves in an arbitrary
family `Y`, the supplied literal carriers `P_i` (with their names) and the constructor nodes, as
a `TermAlgebra`: the constructors and tree recursion with its uniqueness. The monad on families,
its laws and the recursion in a parameter context then come from `TermAlgebras`.

* `DescendsIn e a b`: `e` coequalizes `a, b` in every context `Γ ⊗ -`. With reflexive pairs this
  is stable under finite products (`DescendsIn.tensor`, `descendsIn_ctxMap`): a map on a product
  of presented objects descends when it does not distinguish the two ends of simultaneous steps.
* `NamePresentation Y`: names `c : Names(V) ↠ Y`, with tracked names of equalities
  `left, right : K → V` covering the kernel pair of `c`, their reversal and reflexivity. Every
  object has one (`nonempty_namePresentation`), by projectivity of names.
* `treeSteps`: on the trees with variable leaves in `V`, a step is a tree with leaves in `K`, from
  its left to its right relabelling. `Tree P 𝒴 s` is the chain quotient (`ChainQuotients`) of the
  names of the trees. The constructors: `varAt` descends the variable leaf along `c`, `litAt` is
  the literal leaf, and `nodeAt` descends the constructor node along the product of the
  projections.
* `names_syn_ext`: the **internal induction principle**. Two arrows out of the names of trees that
  agree at variables and literals, and satisfy the same constructor clause, are equal. Their
  equalizer is covered by names, the clauses lift to a tracked model on those names, and its
  recursion is a section of the cover.
* `exists_fold`: **tree recursion**. The clauses lift to a tracked model on names of the target,
  the recursion into it (`tracked_foldM`) does not distinguish the two ends of a step, by the
  induction principle, and so it descends to the quotient. `tree_ext`: its uniqueness.
* `termAlgebra G P`: the `TermAlgebra` in `RT(B, A)`, on chosen presentations. Its monad on
  families is `(termAlgebra G P).monad`.
* **Agreement on the presented trees.** `presented X`: the comparison of the trees of the family of
  name objects `Names(X_s)` with the names of the trees `Syn(X)`; it is an isomorphism
  (`isIso_presented`), and it carries the constructors (`var_presented`, `lit_presented`,
  `node_presented`), relabelling (`presented_map`), substitution (`presented_bind`) and flattening
  (`presented_join`) to those of `SubstitutionMonad`.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v w w' w₂ w₃ w₄

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open CoherentSignature (Var ctx ctxMap ctx_hom_ext ctxMap_proj ctxMap_comp ctxMap_cons ctxMap_id)

/-! ## Descent through finite products of coequalizers -/

section ContextDescent

variable {C : Type w} [Category.{w'} C] [CartesianMonoidalCategory C]

/-- `e` is the coequalizer of `a` and `b` in every context `Γ ⊗ -`. -/
def DescendsIn {X Y K : C} (e : X ⟶ Y) (a b : K ⟶ X) : Prop :=
  ∀ ⦃Γ Z : C⦄ (f : Γ ⊗ X ⟶ Z), Γ ◁ a ≫ f = Γ ◁ b ≫ f → ∃ g : Γ ⊗ Y ⟶ Z, Γ ◁ e ≫ g = f

namespace DescendsIn

variable {X Y K : C} {e : X ⟶ Y} {a b : K ⟶ X}

/-- Descent without a context. -/
theorem exists_desc (h : DescendsIn e a b) {Z : C} (f : X ⟶ Z) (hf : a ≫ f = b ≫ f) :
    ∃ g : Y ⟶ Z, e ≫ g = f := by
  obtain ⟨g, hg⟩ := h ((λ_ X).hom ≫ f) (by
    rw [leftUnitor_naturality_assoc, leftUnitor_naturality_assoc, hf])
  exact ⟨(λ_ Y).inv ≫ g, by rw [leftUnitor_inv_naturality_assoc, hg, Iso.inv_hom_id_assoc]⟩

/-- **Products of reflexive coequalizers.** If `e` and `e'` coequalize reflexive pairs in every
context, `e ⊗ e'` coequalizes the simultaneous pair: an arrow not distinguishing simultaneous
steps does not distinguish steps in either coordinate, by reflexivity in the other, and descends
one coordinate at a time. -/
theorem tensor {X' Y' K' : C} {e' : X' ⟶ Y'} {a' b' : K' ⟶ X'}
    (h : DescendsIn e a b) (h' : DescendsIn e' a' b')
    (ρ : X ⟶ K) (ha : ρ ≫ a = 𝟙 X) (hb : ρ ≫ b = 𝟙 X)
    (ρ' : X' ⟶ K') (ha' : ρ' ≫ a' = 𝟙 X') (hb' : ρ' ≫ b' = 𝟙 X')
    (he' : ∀ Γ : C, Epi (Γ ◁ e')) :
    DescendsIn (e ⊗ₘ e') (a ⊗ₘ a') (b ⊗ₘ b') := by
  intro Γ Z f hf
  have h₂ : Γ ◁ (X ◁ a') ≫ f = Γ ◁ (X ◁ b') ≫ f := by
    have e₁ : ∀ (c : K ⟶ X) (c' : K' ⟶ X'), ρ ≫ c = 𝟙 X →
        Γ ◁ (X ◁ c') = Γ ◁ (ρ ▷ K') ≫ Γ ◁ (c ⊗ₘ c') := by
      intro c c' hc
      ext <;> simp [hc]
    rw [e₁ a a' ha, e₁ b b' hb, Category.assoc, Category.assoc, hf]
  have h₁ : Γ ◁ (a ▷ X') ≫ f = Γ ◁ (b ▷ X') ≫ f := by
    have e₁ : ∀ (c : K ⟶ X) (c' : K' ⟶ X'), ρ' ≫ c' = 𝟙 X' →
        Γ ◁ (c ▷ X') = Γ ◁ (K ◁ ρ') ≫ Γ ◁ (c ⊗ₘ c') := by
      intro c c' hc
      ext <;> simp [hc]
    rw [e₁ a a' ha', e₁ b b' hb', Category.assoc, Category.assoc, hf]
  obtain ⟨g₁, hg₁⟩ := h' (Γ := Γ ⊗ X) ((α_ Γ X X').hom ≫ f) (by
    rw [associator_naturality_right_assoc, associator_naturality_right_assoc, h₂])
  let σ : (Γ ⊗ Y') ⊗ X ⟶ (Γ ⊗ X) ⊗ Y' :=
    lift (lift (fst _ _ ≫ fst _ _) (snd _ _)) (fst _ _ ≫ snd _ _)
  have hσ : ∀ c : K ⟶ X, (Γ ⊗ Y') ◁ c ≫ σ =
      lift (lift (fst _ _ ≫ fst _ _) (snd _ _)) (fst _ _ ≫ snd _ _) ≫ (Γ ◁ c) ▷ Y' := by
    intro c
    ext <;> simp [σ]
  have hc : (Γ ◁ a) ▷ Y' ≫ g₁ = (Γ ◁ b) ▷ Y' ≫ g₁ := by
    have := he' (Γ ⊗ K)
    rw [← cancel_epi ((Γ ⊗ K) ◁ e'), whisker_exchange_assoc, whisker_exchange_assoc, hg₁,
      associator_naturality_middle_assoc, associator_naturality_middle_assoc, h₁]
  obtain ⟨g₂, hg₂⟩ := h (Γ := Γ ⊗ Y') (σ ≫ g₁) (by
    rw [reassoc_of% (hσ a), reassoc_of% (hσ b), hc])
  let τ : Γ ⊗ (Y ⊗ Y') ⟶ (Γ ⊗ Y') ⊗ Y :=
    lift (lift (fst _ _) (snd _ _ ≫ snd _ _)) (snd _ _ ≫ fst _ _)
  let σ' : (Γ ⊗ X) ⊗ Y' ⟶ (Γ ⊗ Y') ⊗ X :=
    lift (lift (fst _ _ ≫ fst _ _) (snd _ _)) (fst _ _ ≫ snd _ _)
  have key : Γ ◁ (e ⊗ₘ e') ≫ τ = (α_ Γ X X').inv ≫ (Γ ⊗ X) ◁ e' ≫ σ' ≫ (Γ ⊗ Y') ◁ e := by
    ext <;> simp [τ, σ']
  have hσσ : σ' ≫ σ = 𝟙 _ := by
    ext <;> simp [σ, σ']
  refine ⟨τ ≫ g₂, ?_⟩
  rw [reassoc_of% key, hg₂, reassoc_of% hσσ, hg₁, Iso.inv_hom_id_assoc]

end DescendsIn

/-- **Finite products of reflexive coequalizers**: on a product of sorts, an arrow descends along
the product of the `e_s` when it does not distinguish the two ends of simultaneous steps. -/
theorem descendsIn_ctxMap {S : Type} {X Y K : S → C} (e : ∀ s, X s ⟶ Y s)
    (a b : ∀ s, K s ⟶ X s) (ρ : ∀ s, X s ⟶ K s) (ha : ∀ s, ρ s ≫ a s = 𝟙 _)
    (hb : ∀ s, ρ s ≫ b s = 𝟙 _) (h : ∀ s, DescendsIn (e s) (a s) (b s))
    (he : ∀ s (Γ : C), Epi (Γ ◁ e s)) :
    ∀ Δ : List S, DescendsIn (ctxMap e Δ) (ctxMap a Δ) (ctxMap b Δ)
  | [] => fun Γ Z f _ => ⟨f, by
      rw [show ctxMap e [] = 𝟙 _ from toUnit_unique _ _, whiskerLeft_id, Category.id_comp]⟩
  | s :: Δ => by
    have hρ : ∀ c : ∀ s, K s ⟶ X s, (∀ s, ρ s ≫ c s = 𝟙 _) → ctxMap ρ Δ ≫ ctxMap c Δ = 𝟙 _ := by
      intro c hc
      rw [← ctxMap_comp, show (fun s => ρ s ≫ c s) = fun s => 𝟙 (X s) from funext hc, ctxMap_id]
    have := (descendsIn_ctxMap e a b ρ ha hb h he Δ).tensor (h s) (ctxMap ρ Δ) (hρ a ha)
      (hρ b hb) (ρ s) (ha s) (hb s) (he s)
    rwa [← ctxMap_cons, ← ctxMap_cons, ← ctxMap_cons] at this

end ContextDescent

/-! ## Constructor nodes on tuples -/

section SetLevel

variable {I : Type} {R : Type w₃} {G : TreeSignature I R} {P : I → Type w₂}

/-- The constructor node on a tuple. -/
abbrev nodeEnv {V : G.Srt → Type w} (r : R) (e : Env (Syn G P V) (G.dom r)) :
    Syn G P V (G.cod r) :=
  Syn.node r (Syns.ofEnv e)

/-- Substitution at a constructor node is substitution in its children. -/
theorem Syn.bind_nodeEnv {V : G.Srt → Type w} {W : G.Srt → Type w'} (σ : ∀ s, V s → Syn G P W s)
    (r : R)
    (e : Env (Syn G P V) (G.dom r)) :
    Syn.bind σ (nodeEnv r e) = nodeEnv r (Env.map (fun _ t => Syn.bind σ t) _ e) := by
  rw [Syn.bind_eq_foldM, Syn.foldM_node, Syns.foldM_ofEnv]
  simp only [← Syn.bind_eq_foldM]
  rfl

theorem Syn.map_nodeEnv {V : G.Srt → Type w} {W : G.Srt → Type w'} (u : ∀ s, V s → W s) (r : R)
    (e : Env (Syn G P V) (G.dom r)) :
    Syn.map u (nodeEnv r e) = nodeEnv r (Env.map (fun _ t => Syn.map u t) _ e) :=
  Syn.bind_nodeEnv _ r e

theorem Syn.join_nodeEnv {V : G.Srt → Type w} (r : R)
    (e : Env (Syn G P (Syn G P V)) (G.dom r)) :
    Syn.join (nodeEnv r e) = nodeEnv r (Env.map (fun _ t => Syn.join t) _ e) :=
  Syn.bind_nodeEnv _ r e

theorem Syn.foldM_nodeEnv {V : G.Srt → Type w} (M : TreeModel.{w₂, w₃, w₄} G P)
    (φ : ∀ s, V s → M.V s) (r : R) (e : Env (Syn G P V) (G.dom r)) :
    Syn.foldM M φ (nodeEnv r e) = M.op r (Env.map (fun _ t => Syn.foldM M φ t) _ e) := by
  rw [Syn.foldM_node, Syns.foldM_ofEnv]

theorem Syn.map_congr {V : G.Srt → Type w} {W : G.Srt → Type w'} {u u' : ∀ s, V s → W s}
    (h : ∀ s x, u s x = u' s x) {s : G.Srt} (t : Syn G P V s) : Syn.map u t = Syn.map u' t :=
  Syn.bind_congr (fun s x => by rw [h s x]) t

end SetLevel

namespace Relative

open EffectiveTopos EffectiveTopos.Computability EffectiveTopos.Realizability
open EffectiveTopos.RealizabilityObject
open Programs

variable {A : Type u} {p : RelativePCA A}

/-- Chain quotients are coequalizers of their steps in every context. -/
theorem Steps.descendsIn {X : Type (max u v)} [Named p X] (S : Steps.{u, v} p X) :
    DescendsIn S.proj (mapNames.{u, v} S.l S.l_tracked) (mapNames.{u, v} S.r S.r_tracked) :=
  fun Γ _ f hf => ⟨S.descIn Γ f hf, S.whisker_descIn Γ f hf⟩

instance Steps.epi_whiskerLeft {X : Type (max u v)} [Named p X] (S : Steps.{u, v} p X)
    (Γ : RealizabilityObject.{u, max u v} p) : Epi (Γ ◁ S.proj) :=
  ⟨fun _ _ h => S.descIn_ext Γ h⟩

/-! ## Presentations by names, with names of equalities -/

variable (p) in
/-- **A presentation by names**: `c : Names(V) ↠ Y`, with tracked names of equalities
`left, right : K → V` whose names cover the kernel pair of `c`, their reversal `sw` and
reflexivity `refl`. -/
structure NamePresentation (Y : RealizabilityObject.{u, max u v} p) where
  /-- The names. -/
  V : Type (max u v)
  namedV : Named p V
  /-- The presentation. -/
  c : Names.{u, v} p V ⟶ Y
  regular : IsRegularEpi c
  /-- The names of equalities. -/
  K : Type (max u v)
  namedK : Named p K
  /-- The left end of an equality. -/
  left : K → V
  /-- The right end of an equality. -/
  right : K → V
  /-- The reversed equality. -/
  sw : K → K
  /-- The reflexive equality. -/
  refl : V → K
  left_tracked : Tracked p left
  right_tracked : Tracked p right
  sw_tracked : Tracked p sw
  refl_tracked : Tracked p refl
  /-- The names of equalities cover the kernel pair. -/
  cover : Names.{u, v} p K ⟶ pullback c c
  cover_epi : Epi cover
  cover_fst : cover ≫ pullback.fst c c = mapNames.{u, v} left left_tracked
  cover_snd : cover ≫ pullback.snd c c = mapNames.{u, v} right right_tracked
  left_sw : ∀ k, left (sw k) = right k
  right_sw : ∀ k, right (sw k) = left k
  left_refl : ∀ x, left (refl x) = x
  right_refl : ∀ x, right (refl x) = x

attribute [instance] NamePresentation.namedV NamePresentation.regular NamePresentation.namedK
  NamePresentation.cover_epi

/-- **Every object has a presentation by names with names of equalities**, by projectivity of
names. -/
theorem nonempty_namePresentation (Y : RealizabilityObject.{u, max u v} p) :
    Nonempty (NamePresentation p Y) := by
  obtain ⟨V, nV, c, hc⟩ := exists_names.{u, v} Y
  obtain ⟨K, nK, w, hw⟩ := exists_names.{u, v} (pullback c c)
  obtain ⟨l, hl, el⟩ := exists_mapNames.{u, v} (w ≫ pullback.fst c c)
  obtain ⟨r, hr, er⟩ := exists_mapNames.{u, v} (w ≫ pullback.snd c c)
  obtain ⟨ws, hws⟩ := names_projective w
    (w ≫ pullback.lift (pullback.snd c c) (pullback.fst c c) pullback.condition.symm)
  obtain ⟨sw, hsw, rfl⟩ := exists_mapNames.{u, v} ws
  obtain ⟨wr, hwr⟩ := names_projective w (pullback.lift (𝟙 _) (𝟙 _) rfl)
  obtain ⟨rf, hrf, rfl⟩ := exists_mapNames.{u, v} wr
  refine ⟨⟨V, nV, c, hc, K, nK, l, r, sw, rf, hl, hr, hsw, hrf, w, inferInstance, el.symm,
    er.symm, mapNames_injective (hf := hl.comp hsw) (hg := hr) ?_,
    mapNames_injective (hf := hr.comp hsw) (hg := hl) ?_,
    mapNames_injective (hf := hl.comp hrf) (hg := Tracked.id) ?_,
    mapNames_injective (hf := hr.comp hrf) (hg := Tracked.id) ?_⟩⟩
  · rw [← mapNames_comp hsw hl, el, ← Category.assoc, hws, Category.assoc, pullback.lift_fst, er]
  · rw [← mapNames_comp hsw hr, er, ← Category.assoc, hws, Category.assoc, pullback.lift_snd, el]
  · rw [← mapNames_comp hrf hl, el, ← Category.assoc, hwr, pullback.lift_fst, mapNames_id]
  · rw [← mapNames_comp hrf hr, er, ← Category.assoc, hwr, pullback.lift_snd, mapNames_id]

/-- The chosen presentation of an object. -/
def presentation (Y : RealizabilityObject.{u, max u v} p) : NamePresentation p Y :=
  Classical.choice (nonempty_namePresentation Y)

namespace NamePresentation

variable {Y : RealizabilityObject.{u, max u v} p} (𝒴 : NamePresentation p Y)

/-- The two ends of an equality present the same element. -/
@[reassoc]
theorem cond : mapNames.{u, v} 𝒴.left 𝒴.left_tracked ≫ 𝒴.c =
    mapNames.{u, v} 𝒴.right 𝒴.right_tracked ≫ 𝒴.c := by
  rw [← 𝒴.cover_fst, ← 𝒴.cover_snd, Category.assoc, Category.assoc, pullback.condition]

/-- An arrow on names that does not distinguish the ends of an equality descends. -/
theorem exists_desc {Z : RealizabilityObject.{u, max u v} p} (f : Names.{u, v} p 𝒴.V ⟶ Z)
    (hf : mapNames.{u, v} 𝒴.left 𝒴.left_tracked ≫ f = mapNames.{u, v} 𝒴.right 𝒴.right_tracked ≫ f) :
    ∃ g : Y ⟶ Z, 𝒴.c ≫ g = f :=
  ((InternalLogic.descends_iff 𝒴.c f).mpr (by
    rw [← cancel_epi 𝒴.cover, reassoc_of% 𝒴.cover_fst, reassoc_of% 𝒴.cover_snd, hf])).exists

/-- The descent along the presentation. -/
def desc {Z : RealizabilityObject.{u, max u v} p} (f : Names.{u, v} p 𝒴.V ⟶ Z)
    (hf : mapNames.{u, v} 𝒴.left 𝒴.left_tracked ≫ f = mapNames.{u, v} 𝒴.right 𝒴.right_tracked ≫ f) :
    Y ⟶ Z :=
  (𝒴.exists_desc f hf).choose

@[reassoc (attr := simp)]
theorem c_desc {Z : RealizabilityObject.{u, max u v} p} (f : Names.{u, v} p 𝒴.V ⟶ Z)
    (hf : mapNames.{u, v} 𝒴.left 𝒴.left_tracked ≫ f = mapNames.{u, v} 𝒴.right 𝒴.right_tracked ≫ f) :
    𝒴.c ≫ 𝒴.desc f hf = f :=
  (𝒴.exists_desc f hf).choose_spec

/-- Arrows from names lift to tracked functions of names, by projectivity. -/
theorem exists_lift {X : Type (max u v)} [Named p X] (f : Names.{u, v} p X ⟶ Y) :
    ∃ (g : X → 𝒴.V) (hg : Tracked p g), mapNames.{u, v} g hg ≫ 𝒴.c = f := by
  obtain ⟨w, hw⟩ := names_projective 𝒴.c f
  obtain ⟨g, hg, rfl⟩ := exists_mapNames.{u, v} w
  exact ⟨g, hg, hw⟩

end NamePresentation

/-! ## The constructors -/

section Trees

variable {I : Type} {R : Type (max u v)} {G : TreeSignature I R} {P : I → Type (max u v)}
variable [Named p I] [∀ i, Named p (P i)] [Named p R] [Selectable p R] [Selectable p I]

omit [Selectable p I] in
theorem tracked_nodeEnv {V : G.Srt → Type (max u v)} [∀ s, Named p (V s)] (r : R) :
    Tracked p (nodeEnv (P := P) (V := V) r) :=
  (tracked_synNodeAt r).comp tracked_ofEnv

/-- The arrows of the names of tuples commute with relabelling. -/
theorem ctxMap_inv_envComparison {S : Type} {V V' : S → Type (max u v)} [∀ s, Named p (V s)]
    [∀ s, Named p (V' s)] {h : ∀ s, V s → V' s} (hh : ∀ s, Tracked p (h s)) (Δ : List S) :
    ctxMap (fun s => mapNames.{u, v} (h s) (hh s)) Δ ≫ inv (envComparison.{u, v} V' Δ) =
      inv (envComparison.{u, v} V Δ) ≫ mapNames.{u, v} (Env.map h Δ) (tracked_envMap hh Δ) := by
  rw [IsIso.eq_inv_comp, ← Category.assoc, ← envMap_comparison hh, Category.assoc,
    IsIso.hom_inv_id, Category.comp_id]

variable {Y : G.Srt → RealizabilityObject.{u, max u v} p}

variable (P) in
/-- **The steps between trees.** A step is a tree with leaves names of equalities; it goes from
its left relabelling to its right relabelling. -/
def treeSteps (𝒴 : ∀ s, NamePresentation p (Y s)) (s : G.Srt) :
    Steps.{u, v} p (Syn G P (fun s => (𝒴 s).V) s) where
  K := Syn G P (fun s => (𝒴 s).K) s
  namedK := inferInstance
  l := Syn.map (fun s => (𝒴 s).left)
  r := Syn.map (fun s => (𝒴 s).right)
  sw := Syn.map (fun s => (𝒴 s).sw)
  l_tracked := tracked_synMap (fun s => (𝒴 s).left_tracked) s
  r_tracked := tracked_synMap (fun s => (𝒴 s).right_tracked) s
  sw_tracked := tracked_synMap (fun s => (𝒴 s).sw_tracked) s
  l_sw k := (Syn.map_map _ _ k).trans (Syn.map_congr (fun s x => (𝒴 s).left_sw x) k)
  r_sw k := (Syn.map_map _ _ k).trans (Syn.map_congr (fun s x => (𝒴 s).right_sw x) k)

variable (P) in
/-- **The trees with variable leaves in `Y`**: the names of trees, up to chains of steps. -/
abbrev Tree (𝒴 : ∀ s, NamePresentation p (Y s)) (s : G.Srt) :
    RealizabilityObject.{u, max u v} p :=
  (treeSteps P 𝒴 s).quotient

variable (P) in
/-- The projection from the names of trees. -/
abbrev treeProj (𝒴 : ∀ s, NamePresentation p (Y s)) (s : G.Srt) :
    Names.{u, v} p (Syn G P (fun s => (𝒴 s).V) s) ⟶ Tree P 𝒴 s :=
  (treeSteps P 𝒴 s).proj

variable (𝒴 : ∀ s, NamePresentation p (Y s))

theorem var_cond (s : G.Srt) :
    mapNames.{u, v} (𝒴 s).left (𝒴 s).left_tracked ≫
        mapNames.{u, v} (fun x => (Syn.var x : Syn G P (fun s => (𝒴 s).V) s))
          (tracked_synVar (P := P) (V := fun s => (𝒴 s).V) s) ≫
          treeProj P 𝒴 s =
      mapNames.{u, v} (𝒴 s).right (𝒴 s).right_tracked ≫
        mapNames.{u, v} (fun x => (Syn.var x : Syn G P (fun s => (𝒴 s).V) s))
          (tracked_synVar (P := P) (V := fun s => (𝒴 s).V) s) ≫
          treeProj P 𝒴 s := by
  have hl : mapNames.{u, v} (𝒴 s).left (𝒴 s).left_tracked ≫
      mapNames.{u, v} (fun x => (Syn.var x : Syn G P (fun s => (𝒴 s).V) s))
          (tracked_synVar (P := P) (V := fun s => (𝒴 s).V) s) =
        mapNames.{u, v} (fun x => (Syn.var x : Syn G P (fun s => (𝒴 s).K) s))
          (tracked_synVar (P := P) (V := fun s => (𝒴 s).K) s) ≫
          mapNames.{u, v} (treeSteps P 𝒴 s).l (treeSteps P 𝒴 s).l_tracked := by
    rw [mapNames_comp, mapNames_comp]
    rfl
  have hr : mapNames.{u, v} (𝒴 s).right (𝒴 s).right_tracked ≫
      mapNames.{u, v} (fun x => (Syn.var x : Syn G P (fun s => (𝒴 s).V) s))
          (tracked_synVar (P := P) (V := fun s => (𝒴 s).V) s) =
        mapNames.{u, v} (fun x => (Syn.var x : Syn G P (fun s => (𝒴 s).K) s))
          (tracked_synVar (P := P) (V := fun s => (𝒴 s).K) s) ≫
          mapNames.{u, v} (treeSteps P 𝒴 s).r (treeSteps P 𝒴 s).r_tracked := by
    rw [mapNames_comp, mapNames_comp]
    rfl
  rw [reassoc_of% hl, reassoc_of% hr, (treeSteps P 𝒴 s).condition]

variable (P) in
/-- **Variable insertion** `η`: the variable leaf, descended along the presentation. -/
def varAt (s : G.Srt) : Y s ⟶ Tree P 𝒴 s :=
  (𝒴 s).desc _ (var_cond 𝒴 s)

@[reassoc (attr := simp)]
theorem c_varAt (s : G.Srt) : (𝒴 s).c ≫ varAt P 𝒴 s =
    mapNames.{u, v} (fun x => (Syn.var x : Syn G P (fun s => (𝒴 s).V) s))
          (tracked_synVar (P := P) (V := fun s => (𝒴 s).V) s) ≫
      treeProj P 𝒴 s :=
  (𝒴 s).c_desc _ _

variable (P) in
/-- **The literal leaves.** -/
def litAt (i : I) : Names.{u, v} p (P i) ⟶ Tree P 𝒴 (G.litSort i) :=
  mapNames.{u, v} (fun x => (Syn.lit i x : Syn G P (fun s => (𝒴 s).V) _)) (tracked_synLitAt i) ≫
    treeProj P 𝒴 _

/-- The constructor node on names of tuples of trees does not distinguish the ends of
simultaneous steps, and so descends to the product of the quotients. -/
theorem exists_nodeAt (r : R) : ∃ g : ctx (Tree P 𝒴) (G.dom r) ⟶ Tree P 𝒴 (G.cod r),
    ctxMap (treeProj P 𝒴) _ ≫ g =
      inv (envComparison.{u, v} (fun s => Syn G P (fun s => (𝒴 s).V) s) _) ≫
        mapNames.{u, v} (nodeEnv r) (tracked_nodeEnv r) ≫ treeProj P 𝒴 _ := by
  have hρ : ∀ (u : ∀ s, (𝒴 s).K → (𝒴 s).V) (hu : ∀ s, Tracked p (u s)),
      (∀ s x, u s ((𝒴 s).refl x) = x) → ∀ s,
        mapNames.{u, v} (Syn.map (P := P) (fun s => (𝒴 s).refl))
          (tracked_synMap (fun s => (𝒴 s).refl_tracked) s) ≫
            mapNames.{u, v} (Syn.map (P := P) u) (tracked_synMap hu s) = 𝟙 _ := by
    intro u hu hr s
    rw [mapNames_comp, ← mapNames_id]
    exact mapNames_congr _ _ fun t => by
      rw [Syn.map_map, Syn.map_congr (fun s x => hr s x), Syn.map_id]
  refine (descendsIn_ctxMap (treeProj P 𝒴)
    (fun s => mapNames.{u, v} (treeSteps P 𝒴 s).l (treeSteps P 𝒴 s).l_tracked)
    (fun s => mapNames.{u, v} (treeSteps P 𝒴 s).r (treeSteps P 𝒴 s).r_tracked)
    (fun s => mapNames.{u, v} (Syn.map (P := P) (fun s => (𝒴 s).refl))
      (tracked_synMap (fun s => (𝒴 s).refl_tracked) s))
    (hρ _ (fun s => (𝒴 s).left_tracked) fun s => (𝒴 s).left_refl)
    (hρ _ (fun s => (𝒴 s).right_tracked) fun s => (𝒴 s).right_refl)
    (fun s => (treeSteps P 𝒴 s).descendsIn) (fun s Γ => inferInstance) _).exists_desc _ ?_
  have hsq : ∀ (u : ∀ s, (𝒴 s).K → (𝒴 s).V) (hu : ∀ s, Tracked p (u s)),
      ctxMap (fun s => mapNames.{u, v} (Syn.map (P := P) u) (tracked_synMap hu s)) (G.dom r) ≫
        inv (envComparison.{u, v} (fun s => Syn G P (fun s => (𝒴 s).V) s) _) ≫
          mapNames.{u, v} (nodeEnv r) (tracked_nodeEnv r) =
      inv (envComparison.{u, v} (fun s => Syn G P (fun s => (𝒴 s).K) s) _) ≫
        mapNames.{u, v} (nodeEnv r) (tracked_nodeEnv r) ≫
          mapNames.{u, v} (Syn.map (P := P) u) (tracked_synMap hu _) := by
    intro u hu
    rw [← Category.assoc, ctxMap_inv_envComparison, Category.assoc, mapNames_comp, mapNames_comp]
    exact congrArg _ (mapNames_congr _ _ fun e => (Syn.map_nodeEnv u r e).symm)
  erw [reassoc_of% (hsq _ fun s => (𝒴 s).left_tracked),
    reassoc_of% (hsq _ fun s => (𝒴 s).right_tracked)]
  exact congrArg _ (congrArg _ (treeSteps P 𝒴 (G.cod r)).condition)

variable (P) in
/-- **The constructor nodes**, descended along the product of the projections. -/
def nodeAt (r : R) : ctx (Tree P 𝒴) (G.dom r) ⟶ Tree P 𝒴 (G.cod r) :=
  (exists_nodeAt 𝒴 r).choose

@[reassoc]
theorem ctxProj_nodeAt (r : R) :
    envComparison.{u, v} (fun s => Syn G P (fun s => (𝒴 s).V) s) _ ≫
        ctxMap (treeProj P 𝒴) _ ≫ nodeAt P 𝒴 r =
      mapNames.{u, v} (nodeEnv r) (tracked_nodeEnv r) ≫ treeProj P 𝒴 _ := by
  rw [nodeAt, (exists_nodeAt 𝒴 r).choose_spec, IsIso.hom_inv_id_assoc]

instance (Δ : List G.Srt) : Epi (envComparison.{u, v} (fun s => Syn G P (fun s => (𝒴 s).V) s) Δ ≫
    ctxMap (treeProj P 𝒴) Δ) := by
  have := isRegularEpi_ctxMap (treeProj P 𝒴) (fun _ => inferInstance) Δ
  have := isRegularEpi_comp (envComparison.{u, v} (fun s => Syn G P (fun s => (𝒴 s).V) s) Δ)
    (ctxMap (treeProj P 𝒴) Δ)
  infer_instance

end Trees

/-! ## The internal induction principle -/

section Induction

variable {I : Type} {R : Type (max u v)} {G : TreeSignature I R} {P : I → Type (max u v)}
variable [Named p I] [∀ i, Named p (P i)] [Named p R] [Selectable p R] [Selectable p I]

/-- **The internal induction principle.** Two arrows out of the names of the trees that agree at
variable leaves and at literals, and satisfy the same constructor clause, are equal. Their
equalizer is covered by names; the clauses lift to a tracked model on those names, and its
recursion is a section of the cover. -/
theorem names_syn_ext {U : G.Srt → Type (max u v)} [∀ s, Named p (U s)]
    {Z : G.Srt → RealizabilityObject.{u, max u v} p} (β : ∀ r, ctx Z (G.dom r) ⟶ Z (G.cod r))
    {H H' : ∀ s, Names.{u, v} p (Syn G P U s) ⟶ Z s}
    (hv : ∀ s, mapNames.{u, v} (fun x => (Syn.var x : Syn G P U s)) (tracked_synVar s) ≫ H s =
      mapNames.{u, v} (fun x => (Syn.var x : Syn G P U s)) (tracked_synVar s) ≫ H' s)
    (hl : ∀ i, mapNames.{u, v} (fun x => (Syn.lit i x : Syn G P U _)) (tracked_synLitAt i) ≫ H _ =
      mapNames.{u, v} (fun x => (Syn.lit i x : Syn G P U _)) (tracked_synLitAt i) ≫ H' _)
    (hn : ∀ r, mapNames.{u, v} (nodeEnv r) (tracked_nodeEnv r) ≫ H _ =
      envComparison.{u, v} (fun s => Syn G P U s) _ ≫ ctxMap H _ ≫ β r)
    (hn' : ∀ r, mapNames.{u, v} (nodeEnv r) (tracked_nodeEnv r) ≫ H' _ =
      envComparison.{u, v} (fun s => Syn G P U s) _ ≫ ctxMap H' _ ≫ β r)
    (s : G.Srt) : H s = H' s := by
  choose U' nU w hw using fun s => exists_names.{u, v} (equalizer (H s) (H' s))
  choose π hπ eπ using fun s => exists_mapNames.{u, v} (w s ≫ equalizer.ι (H s) (H' s))
  have hπH : ∀ s, mapNames.{u, v} (π s) (hπ s) ≫ H s = mapNames.{u, v} (π s) (hπ s) ≫ H' s :=
    fun s => by rw [eπ, Category.assoc, Category.assoc, equalizer.condition]
  have lift : ∀ {X : Type (max u v)} [Named p X] (s : G.Srt) (g : X → Syn G P U s)
      (hg : Tracked p g), mapNames.{u, v} g hg ≫ H s = mapNames.{u, v} g hg ≫ H' s →
        ∃ (g' : X → U' s) (_ : Tracked p g'), ∀ x, π s (g' x) = g x := by
    intro X _ s g hg he
    obtain ⟨k, hk⟩ := names_projective (w s) (equalizer.lift _ he)
    obtain ⟨g', hg', rfl⟩ := exists_mapNames.{u, v} k
    refine ⟨g', hg', mapNames_injective (hf := (hπ s).comp hg') (hg := hg) ?_⟩
    rw [← mapNames_comp hg' (hπ s), eπ, ← Category.assoc, hk, equalizer.lift_ι]
  choose ξ hξ eξ using fun s => lift s _ (tracked_synVar s) (hv s)
  choose li hli eli using fun i => lift _ _ (tracked_synLitAt i) (hl i)
  have hctx : ∀ (K : ∀ s, Names.{u, v} p (Syn G P U s) ⟶ Z s),
      (∀ r, mapNames.{u, v} (nodeEnv r) (tracked_nodeEnv r) ≫ K _ =
        envComparison.{u, v} (fun s => Syn G P U s) _ ≫ ctxMap K _ ≫ β r) → ∀ r,
      mapNames.{u, v} (fun e => nodeEnv r (Env.map π _ e))
          ((tracked_nodeEnv r).comp (tracked_envMap hπ _)) ≫ K _ =
        envComparison.{u, v} U' _ ≫
          ctxMap (fun s => mapNames.{u, v} (π s) (hπ s) ≫ K s) _ ≫ β r := by
    intro K hK r
    rw [← mapNames_comp (tracked_envMap hπ _) (tracked_nodeEnv r), Category.assoc, hK,
      ← Category.assoc, envMap_comparison, Category.assoc, ← Category.assoc (ctxMap _ _),
      ← ctxMap_comp]
  have hop : ∀ r, mapNames.{u, v} (fun e => nodeEnv r (Env.map π _ e))
      ((tracked_nodeEnv r).comp (tracked_envMap hπ _)) ≫ H _ =
        mapNames.{u, v} (fun e => nodeEnv r (Env.map π _ e))
          ((tracked_nodeEnv r).comp (tracked_envMap hπ _)) ≫ H' _ := by
    intro r
    rw [hctx H hn, hctx H' hn']
    simp only [hπH]
  choose op hop' eop using fun r => lift _ _ _ (hop r)
  let N : TreeModel G P := ⟨U', op, li⟩
  let _ : ∀ s, Named p (N.V s) := nU
  have hΞ : ∀ s, Tracked p (fun t : Syn G P U s => Syn.foldM N ξ t) :=
    tracked_foldM N hop' hli hξ
  have hid : ∀ s (t : Syn G P U s), π s (Syn.foldM N ξ t) = t := by
    intro s t
    rw [Syn.foldM_hom (M := N) (synModel G P U) π (fun r e => eop r e) (fun i x => eli i x) ξ t,
      ← Syn.bind_eq_foldM]
    exact (Syn.bind_congr (fun s x => eξ s x) t).trans (Syn.bind_var t)
  have key : ∀ (K : Names.{u, v} p (Syn G P U s) ⟶ Z s),
      K = mapNames.{u, v} _ (hΞ s) ≫ mapNames.{u, v} (π s) (hπ s) ≫ K := by
    intro K
    rw [← Category.assoc, mapNames_comp, mapNames_congr _ Tracked.id (hid s), mapNames_id,
      Category.id_comp]
  rw [key (H s), key (H' s), hπH]

end Induction

/-! ## Tree recursion -/

section Fold

variable {I : Type} {R : Type (max u v)} {G : TreeSignature I R} {P : I → Type (max u v)}
variable [Named p I] [∀ i, Named p (P i)] [Named p R] [Selectable p R] [Selectable p I]
variable {Z : G.Srt → RealizabilityObject.{u, max u v} p}

variable (P) in
/-- **The clauses lifted to names**: tracked literal and operation functions on the names of a
presentation of the target, presenting the clauses. -/
structure AlgebraLift (𝒵 : ∀ s, NamePresentation p (Z s))
    (lit : ∀ i, Names.{u, v} p (P i) ⟶ Z (G.litSort i))
    (node : ∀ r, ctx Z (G.dom r) ⟶ Z (G.cod r)) where
  /-- The literals on names. -/
  lit' : ∀ i, P i → (𝒵 (G.litSort i)).V
  lit_tracked : ∀ i, Tracked p (lit' i)
  lit_spec : ∀ i, mapNames.{u, v} (lit' i) (lit_tracked i) ≫ (𝒵 _).c = lit i
  /-- The operations on names. -/
  op : ∀ r, Env (fun s => (𝒵 s).V) (G.dom r) → (𝒵 (G.cod r)).V
  op_tracked : ∀ r, Tracked p (op r)
  op_spec : ∀ r, mapNames.{u, v} (op r) (op_tracked r) ≫ (𝒵 _).c =
    envComparison.{u, v} (fun s => (𝒵 s).V) _ ≫ ctxMap (fun s => (𝒵 s).c) _ ≫ node r

omit [Named p I] [Named p R] [Selectable p R] [Selectable p I] in
/-- The clauses lift, by projectivity of names. -/
theorem nonempty_algebraLift (𝒵 : ∀ s, NamePresentation p (Z s))
    (lit : ∀ i, Names.{u, v} p (P i) ⟶ Z (G.litSort i))
    (node : ∀ r, ctx Z (G.dom r) ⟶ Z (G.cod r)) : Nonempty (AlgebraLift P 𝒵 lit node) := by
  choose l hl el using fun i => (𝒵 (G.litSort i)).exists_lift (lit i)
  choose o ho eo using fun r => (𝒵 (G.cod r)).exists_lift
    (envComparison.{u, v} (fun s => (𝒵 s).V) _ ≫ ctxMap (fun s => (𝒵 s).c) _ ≫ node r)
  exact ⟨⟨l, hl, el, o, ho, eo⟩⟩

namespace AlgebraLift

variable {𝒵 : ∀ s, NamePresentation p (Z s)} {lit : ∀ i, Names.{u, v} p (P i) ⟶ Z (G.litSort i)}
  {node : ∀ r, ctx Z (G.dom r) ⟶ Z (G.cod r)} (L : AlgebraLift P 𝒵 lit node)

/-- The model of the signature on names. -/
abbrev model : TreeModel G P := ⟨fun s => (𝒵 s).V, L.op, L.lit'⟩

/-- Tree recursion into the names of the target, presented. -/
def foldNames {U : G.Srt → Type (max u v)} [∀ s, Named p (U s)] (ψ : ∀ s, U s → (𝒵 s).V)
    (hψ : ∀ s, Tracked p (ψ s)) (s : G.Srt) : Names.{u, v} p (Syn G P U s) ⟶ Z s :=
  mapNames.{u, v} (fun t => Syn.foldM L.model ψ t)
    (tracked_foldM L.model L.op_tracked L.lit_tracked hψ s) ≫ (𝒵 s).c

variable {U : G.Srt → Type (max u v)} [∀ s, Named p (U s)] (ψ : ∀ s, U s → (𝒵 s).V)
  (hψ : ∀ s, Tracked p (ψ s))

theorem var_foldNames (s : G.Srt) :
    mapNames.{u, v} (fun x => (Syn.var x : Syn G P U s)) (tracked_synVar s) ≫
      L.foldNames ψ hψ s = mapNames.{u, v} (ψ s) (hψ s) ≫ (𝒵 s).c := by
  rw [foldNames, ← Category.assoc, mapNames_comp]
  rfl

theorem lit_foldNames (i : I) :
    mapNames.{u, v} (fun x => (Syn.lit i x : Syn G P U _)) (tracked_synLitAt i) ≫
      L.foldNames ψ hψ _ = lit i := by
  rw [foldNames, ← Category.assoc, mapNames_comp]
  exact L.lit_spec i

theorem node_foldNames (r : R) :
    mapNames.{u, v} (nodeEnv r) (tracked_nodeEnv r) ≫ L.foldNames ψ hψ _ =
      envComparison.{u, v} (fun s => Syn G P U s) _ ≫ ctxMap (L.foldNames ψ hψ) _ ≫ node r := by
  have e : mapNames.{u, v} (nodeEnv r) (tracked_nodeEnv r) ≫
      mapNames.{u, v} (fun t => Syn.foldM L.model ψ t)
        (tracked_foldM L.model L.op_tracked L.lit_tracked hψ _) =
      mapNames.{u, v} (Env.map (fun s t => Syn.foldM L.model ψ t) _)
          (tracked_envMap (fun s => tracked_foldM L.model L.op_tracked L.lit_tracked hψ s) _) ≫
        mapNames.{u, v} (L.op r) (L.op_tracked r) := by
    rw [mapNames_comp, mapNames_comp]
    exact mapNames_congr _ _ fun e => Syn.foldM_nodeEnv L.model ψ r e
  rw [foldNames, reassoc_of% e, L.op_spec, ← Category.assoc, envMap_comparison, Category.assoc,
    ← Category.assoc (ctxMap _ _) (ctxMap _ _), ← ctxMap_comp]
  rfl

end AlgebraLift

variable {Y : G.Srt → RealizabilityObject.{u, max u v} p} (𝒴 : ∀ s, NamePresentation p (Y s))

/-- **Tree recursion exists.** The clauses lift to a tracked model on names of the target; the
recursion into it does not distinguish the two ends of a step, by the induction principle, and
descends to the quotient. -/
theorem exists_fold (α : TreeAlgebra G (fun i => Names.{u, v} p (P i)) Y Z) :
    ∃ g : ∀ s, Tree P 𝒴 s ⟶ Z s, (∀ s, varAt P 𝒴 s ≫ g s = α.var s) ∧
      (∀ i, litAt P 𝒴 i ≫ g _ = α.lit i) ∧
        ∀ r, nodeAt P 𝒴 r ≫ g _ = ctxMap g _ ≫ α.node r := by
  let 𝒵 := fun s => presentation (Z s)
  obtain ⟨L⟩ := nonempty_algebraLift 𝒵 α.lit α.node
  choose φ hφ eφ using fun s => (𝒵 s).exists_lift ((𝒴 s).c ≫ α.var s)
  have hrel : ∀ (u : ∀ s, (𝒴 s).K → (𝒴 s).V) (hu : ∀ s, Tracked p (u s)) (s : G.Srt),
      mapNames.{u, v} (Syn.map u) (tracked_synMap hu s) ≫ L.foldNames φ hφ s =
        L.foldNames (fun s x => φ s (u s x)) (fun s => (hφ s).comp (hu s)) s := by
    intro u hu s
    rw [AlgebraLift.foldNames, AlgebraLift.foldNames, ← Category.assoc, mapNames_comp]
    exact congrArg (· ≫ _) (mapNames_congr _ _ fun t => Syn.foldM_map L.model φ u t)
  have hcoeq : ∀ s, mapNames.{u, v} (treeSteps P 𝒴 s).l (treeSteps P 𝒴 s).l_tracked ≫
      L.foldNames φ hφ s =
        mapNames.{u, v} (treeSteps P 𝒴 s).r (treeSteps P 𝒴 s).r_tracked ≫ L.foldNames φ hφ s := by
    intro s
    change mapNames.{u, v} (Syn.map fun s => (𝒴 s).left) _ ≫ _ =
      mapNames.{u, v} (Syn.map fun s => (𝒴 s).right) _ ≫ _
    rw [hrel _ (fun s => (𝒴 s).left_tracked), hrel _ (fun s => (𝒴 s).right_tracked)]
    refine names_syn_ext α.node (fun s => ?_) (fun i => ?_) (fun r => L.node_foldNames _ _ r)
      (fun r => L.node_foldNames _ _ r) s
    · refine (L.var_foldNames (fun s x => φ s ((𝒴 s).left x))
        (fun s => (hφ s).comp (𝒴 s).left_tracked) s).trans (Eq.trans ?_ (L.var_foldNames
          (fun s x => φ s ((𝒴 s).right x)) (fun s => (hφ s).comp (𝒴 s).right_tracked) s).symm)
      rw [← mapNames_comp (𝒴 s).left_tracked (hφ s), ← mapNames_comp (𝒴 s).right_tracked (hφ s),
        Category.assoc, Category.assoc, eφ, (𝒴 s).cond_assoc]
    · exact (L.lit_foldNames _ _ i).trans (L.lit_foldNames _ _ i).symm
  have hpg : ∀ s, treeProj P 𝒴 s ≫ (treeSteps P 𝒴 s).desc _ (hcoeq s) = L.foldNames φ hφ s :=
    fun s => Steps.proj_desc _ _ _
  refine ⟨fun s => (treeSteps P 𝒴 s).desc _ (hcoeq s), fun s => ?_, fun i => ?_, fun r => ?_⟩
  · rw [← cancel_epi (𝒴 s).c, c_varAt_assoc, hpg]
    exact (L.var_foldNames φ hφ s).trans (eφ s)
  · rw [litAt, Category.assoc, hpg, L.lit_foldNames]
  · rw [← cancel_epi (envComparison.{u, v} (fun s => Syn G P (fun s => (𝒴 s).V) s) _ ≫
      ctxMap (treeProj P 𝒴) _), Category.assoc, ctxProj_nodeAt_assoc, hpg, L.node_foldNames,
      Category.assoc, ← Category.assoc (ctxMap _ _) (ctxMap _ _), ← ctxMap_comp]
    simp only [hpg]

/-- **Tree recursion is unique**: two families satisfying the clauses agree. -/
theorem tree_ext (α : TreeAlgebra G (fun i => Names.{u, v} p (P i)) Y Z)
    {g g' : ∀ s, Tree P 𝒴 s ⟶ Z s} (hv : ∀ s, varAt P 𝒴 s ≫ g s = α.var s)
    (hl : ∀ i, litAt P 𝒴 i ≫ g _ = α.lit i) (hn : ∀ r, nodeAt P 𝒴 r ≫ g _ = ctxMap g _ ≫ α.node r)
    (hv' : ∀ s, varAt P 𝒴 s ≫ g' s = α.var s) (hl' : ∀ i, litAt P 𝒴 i ≫ g' _ = α.lit i)
    (hn' : ∀ r, nodeAt P 𝒴 r ≫ g' _ = ctxMap g' _ ≫ α.node r) (s : G.Srt) : g s = g' s := by
  rw [← cancel_epi (treeProj P 𝒴 s)]
  have hnode : ∀ (k : ∀ s, Tree P 𝒴 s ⟶ Z s),
      (∀ r, nodeAt P 𝒴 r ≫ k _ = ctxMap k _ ≫ α.node r) → ∀ r,
        mapNames.{u, v} (nodeEnv r) (tracked_nodeEnv r) ≫ treeProj P 𝒴 _ ≫ k _ =
          envComparison.{u, v} (fun s => Syn G P (fun s => (𝒴 s).V) s) _ ≫
            ctxMap (fun s => treeProj P 𝒴 s ≫ k s) _ ≫ α.node r := by
    intro k hk r
    rw [← ctxProj_nodeAt_assoc, hk, ctxMap_comp, Category.assoc]
  refine names_syn_ext α.node (H := fun s => treeProj P 𝒴 s ≫ g s)
    (H' := fun s => treeProj P 𝒴 s ≫ g' s) (fun s => ?_) (fun i => ?_) (hnode g hn)
    (hnode g' hn') s
  · rw [← c_varAt_assoc, ← c_varAt_assoc, hv, hv']
  · rw [← Category.assoc, ← Category.assoc]
    change litAt P 𝒴 i ≫ g _ = litAt P 𝒴 i ≫ g' _
    rw [hl, hl']

variable (G P) in
/-- **The finite trees in `RT(B, A)`** on chosen presentations: the constructors and tree
recursion with its uniqueness. -/
def termAlgebra : TermAlgebra G (fun i => Names.{u, v} p (P i)) where
  obj Y s := Tree P (fun s => presentation (Y s)) s
  var Y s := varAt P (fun s => presentation (Y s)) s
  lit Y i := litAt P (fun s => presentation (Y s)) i
  node Y r := nodeAt P (fun s => presentation (Y s)) r
  fold α s := (exists_fold _ α).choose s
  fold_var α s := (exists_fold _ α).choose_spec.1 s
  fold_lit α i := (exists_fold _ α).choose_spec.2.1 i
  fold_node α r := (exists_fold _ α).choose_spec.2.2 r
  fold_unique α _ hv hl hn s := tree_ext _ α hv hl hn (exists_fold _ α).choose_spec.1
    (exists_fold _ α).choose_spec.2.1 (exists_fold _ α).choose_spec.2.2 s

end Fold

/-! ## Agreement on the presented trees -/

section Agreement

variable {I : Type} {R : Type (max u v)} {G : TreeSignature I R} {P : I → Type (max u v)}
variable [Named p I] [∀ i, Named p (P i)] [Named p R] [Selectable p R] [Selectable p I]
variable {X X' : G.Srt → Type (max u v)} [∀ s, Named p (X s)] [∀ s, Named p (X' s)]

variable (P) in
/-- The clauses of the names of trees: variable leaves, literals and constructor nodes, on
names. -/
def namesAlgebra (X : G.Srt → Type (max u v)) [∀ s, Named p (X s)] :
    TreeAlgebra G (fun i => Names.{u, v} p (P i)) (fun s => Names.{u, v} p (X s))
      (fun s => Names.{u, v} p (Syn G P X s)) where
  var s := mapNames.{u, v} (fun x => (Syn.var x : Syn G P X s)) (tracked_synVar s)
  lit i := mapNames.{u, v} (fun x => (Syn.lit i x : Syn G P X _)) (tracked_synLitAt i)
  node r := inv (envComparison.{u, v} (fun s => Syn G P X s) _) ≫
    mapNames.{u, v} (nodeEnv r) (tracked_nodeEnv r)

variable (P) in
/-- **The comparison with the presented trees**: the trees of the family of name objects
`Names(X_s)`, recursed into the names of the trees `Syn(X)`. -/
def presented (X : G.Srt → Type (max u v)) [∀ s, Named p (X s)] (s : G.Srt) :
    (termAlgebra (p := p) G P).obj (fun s => Names.{u, v} p (X s)) s ⟶
      Names.{u, v} p (Syn G P X s) :=
  (termAlgebra G P).fold (namesAlgebra P X) s

@[reassoc (attr := simp)]
theorem var_presented (s : G.Srt) :
    (termAlgebra (p := p) G P).var (fun s => Names.{u, v} p (X s)) s ≫ presented P X s =
      mapNames.{u, v} (fun x => (Syn.var x : Syn G P X s)) (tracked_synVar s) :=
  (termAlgebra G P).fold_var _ s

@[reassoc (attr := simp)]
theorem lit_presented (i : I) :
    (termAlgebra (p := p) G P).lit (fun s => Names.{u, v} p (X s)) i ≫ presented P X _ =
      mapNames.{u, v} (fun x => (Syn.lit i x : Syn G P X _)) (tracked_synLitAt i) :=
  (termAlgebra G P).fold_lit _ i

@[reassoc]
theorem node_presented (r : R) :
    (termAlgebra (p := p) G P).node (fun s => Names.{u, v} p (X s)) r ≫ presented P X _ =
      ctxMap (presented P X) _ ≫ inv (envComparison.{u, v} (fun s => Syn G P X s) _) ≫
        mapNames.{u, v} (nodeEnv r) (tracked_nodeEnv r) :=
  (termAlgebra G P).fold_node _ r

/-- Relabelling into names of presentations commutes with the constructor nodes. -/
theorem nodeEnv_map_treeProj {Y : G.Srt → RealizabilityObject.{u, max u v} p}
    (𝒴 : ∀ s, NamePresentation p (Y s)) (u : ∀ s, X s → (𝒴 s).V) (hu : ∀ s, Tracked p (u s))
    (r : R) :
    mapNames.{u, v} (nodeEnv r) (tracked_nodeEnv r) ≫
        mapNames.{u, v} (Syn.map (P := P) u) (tracked_synMap hu _) ≫ treeProj P 𝒴 _ =
      envComparison.{u, v} (fun s => Syn G P X s) _ ≫
        ctxMap (fun s => mapNames.{u, v} (Syn.map (P := P) u) (tracked_synMap hu s) ≫
          treeProj P 𝒴 s) _ ≫ nodeAt P 𝒴 r := by
  rw [← Category.assoc, mapNames_comp, mapNames_congr _
      ((tracked_nodeEnv r).comp (tracked_envMap (fun s => tracked_synMap hu s) _))
      (fun e => Syn.map_nodeEnv u r e),
    ← mapNames_comp (tracked_envMap (fun s => tracked_synMap hu s) _) (tracked_nodeEnv r),
    Category.assoc, ← ctxProj_nodeAt, ← Category.assoc, envMap_comparison, Category.assoc,
    ← Category.assoc (ctxMap _ _), ← ctxMap_comp]

omit [Selectable p I] in
/-- The constructor nodes on names commute with a map of trees that commutes with them. -/
theorem names_node_natural {F : ∀ s, Syn G P X s → Syn G P X' s} (hF : ∀ s, Tracked p (F s))
    (hn : ∀ r e, F _ (nodeEnv r e) = nodeEnv r (Env.map F _ e)) (r : R) :
    inv (envComparison.{u, v} (fun s => Syn G P X s) _) ≫
        mapNames.{u, v} (nodeEnv r) (tracked_nodeEnv r) ≫ mapNames.{u, v} (F _) (hF _) =
      ctxMap (fun s => mapNames.{u, v} (F s) (hF s)) _ ≫
        inv (envComparison.{u, v} (fun s => Syn G P X' s) _) ≫
          mapNames.{u, v} (nodeEnv r) (tracked_nodeEnv r) := by
  rw [mapNames_comp, mapNames_congr _ ((tracked_nodeEnv r).comp (tracked_envMap hF _)) (hn r),
    ← mapNames_comp (tracked_envMap hF _) (tracked_nodeEnv r), ← Category.assoc (ctxMap _ _),
    ctxMap_inv_envComparison hF, Category.assoc]

variable (P X) in
/-- **The trees of presented families are the presented trees**: encoding and decoding are inverse
on each constructor, hence inverse on trees by induction. -/
instance isIso_presented (s : G.Srt) : IsIso (presented (p := p) P X s) := by
  let 𝒴 := fun s => presentation (Names.{u, v} p (X s))
  choose ι hι eι using fun s => (𝒴 s).exists_lift (𝟙 (Names.{u, v} p (X s)))
  let θ : ∀ s, Names.{u, v} p (Syn G P X s) ⟶ Tree P 𝒴 s := fun s =>
    mapNames.{u, v} (Syn.map (P := P) ι) (tracked_synMap hι s) ≫ treeProj P 𝒴 s
  have hvar : ∀ s, mapNames.{u, v} (fun x => (Syn.var x : Syn G P X s)) (tracked_synVar s) ≫
      θ s = varAt P 𝒴 s := by
    intro s
    have e : mapNames.{u, v} (fun x => (Syn.var x : Syn G P X s)) (tracked_synVar s) ≫
        mapNames.{u, v} (Syn.map (P := P) ι) (tracked_synMap hι s) =
          mapNames.{u, v} (ι s) (hι s) ≫
            mapNames.{u, v} (fun x => (Syn.var x : Syn G P (fun s => (𝒴 s).V) s))
              (tracked_synVar (P := P) (V := fun s => (𝒴 s).V) s) := by
      rw [mapNames_comp, mapNames_comp]
      rfl
    rw [reassoc_of% e, ← c_varAt, reassoc_of% (eι s)]
  have hlit : ∀ i, mapNames.{u, v} (fun x => (Syn.lit i x : Syn G P X _)) (tracked_synLitAt i) ≫
      θ _ = litAt P 𝒴 i := by
    intro i
    rw [← Category.assoc, mapNames_comp]
    rfl
  have hnode : ∀ r, mapNames.{u, v} (nodeEnv r) (tracked_nodeEnv r) ≫ θ _ =
      envComparison.{u, v} (fun s => Syn G P X s) _ ≫ ctxMap θ _ ≫ nodeAt P 𝒴 r :=
    nodeEnv_map_treeProj 𝒴 ι hι
  have gv : ∀ s, (termAlgebra (p := p) G P).var (fun s => Names.{u, v} p (X s)) s ≫
      presented P X s ≫ θ s = (termAlgebra (p := p) G P).var (fun s => Names.{u, v} p (X s)) s :=
    fun s => by
    rw [var_presented_assoc, hvar]
    rfl
  have gl : ∀ i, (termAlgebra (p := p) G P).lit (fun s => Names.{u, v} p (X s)) i ≫
      presented P X _ ≫ θ _ = (termAlgebra (p := p) G P).lit (fun s => Names.{u, v} p (X s)) i :=
    fun i => by
    rw [lit_presented_assoc, hlit]
    rfl
  have gn : ∀ r, (termAlgebra (p := p) G P).node (fun s => Names.{u, v} p (X s)) r ≫
      presented P X _ ≫ θ _ = ctxMap (fun s => presented P X s ≫ θ s) _ ≫
        (termAlgebra (p := p) G P).node (fun s => Names.{u, v} p (X s)) r := fun r => by
    rw [node_presented_assoc, hnode, IsIso.inv_hom_id_assoc, ← Category.assoc, ← ctxMap_comp]
    rfl
  refine ⟨⟨θ s, (termAlgebra G P).fold_ext ((termAlgebra G P).constructors _
    ((termAlgebra G P).var _)) (g := fun s => presented P X s ≫ θ s) (h := fun s => 𝟙 _) gv gl gn
      (fun s => Category.comp_id _) (fun i => Category.comp_id _)
      (fun r => by rw [ctxMap_id, Category.id_comp, Category.comp_id]; rfl) s, ?_⟩⟩
  refine names_syn_ext (namesAlgebra P X).node (H := fun s => θ s ≫ presented P X s)
    (H' := fun s => 𝟙 _) (fun s => ?_) (fun i => ?_) (fun r => ?_) (fun r => ?_) s
  · rw [reassoc_of% (hvar s), Category.comp_id]
    exact var_presented s
  · rw [reassoc_of% (hlit i), Category.comp_id]
    exact lit_presented i
  · rw [reassoc_of% (hnode r)]
    erw [node_presented]
    rw [← Category.assoc (ctxMap θ _), ← ctxMap_comp]
    rfl
  · rw [Category.comp_id, ctxMap_id, Category.id_comp]
    exact (IsIso.hom_inv_id_assoc _ _).symm

/-- **Relabelling agrees**: `Syn(u)` on the presented trees is the relabelling of names. -/
theorem presented_map (u : ∀ s, X s → X' s) (hu : ∀ s, Tracked p (u s)) (s : G.Srt) :
    presented P X s ≫ mapNames.{u, v} (Syn.map (P := P) u) (tracked_synMap hu s) =
      (termAlgebra (p := p) G P).map (fun s => mapNames.{u, v} (u s) (hu s)) s ≫
        presented P X' s := by
  refine (termAlgebra G P).fold_ext (Y := fun s => Names.{u, v} p (X s))
    ⟨fun s => mapNames.{u, v} (fun x => (Syn.var (u s x) : Syn G P X' s))
      ((tracked_synVar s).comp (hu s)), (namesAlgebra P X').lit, (namesAlgebra P X').node⟩
    (g := fun s => presented P X s ≫ mapNames.{u, v} (Syn.map (P := P) u) (tracked_synMap hu s))
    (h := fun s => (termAlgebra G P).map (fun s => mapNames.{u, v} (u s) (hu s)) s ≫
      presented P X' s) (fun s => ?_) (fun i => ?_) (fun r => ?_) (fun s => ?_) (fun i => ?_)
    (fun r => ?_) s
  · rw [var_presented_assoc, mapNames_comp]
    rfl
  · rw [lit_presented_assoc, mapNames_comp]
    rfl
  · rw [node_presented_assoc, names_node_natural (fun s => tracked_synMap hu s)
      (fun r e => Syn.map_nodeEnv u r e), ← Category.assoc, ← ctxMap_comp]
    rfl
  · rw [TermAlgebra.var_map_assoc, var_presented, mapNames_comp]
  · rw [TermAlgebra.lit_map_assoc, lit_presented]
    rfl
  · rw [TermAlgebra.node_map_assoc, node_presented, ← Category.assoc, ← ctxMap_comp]
    rfl

/-- **Substitution agrees**: `σ^#` on the presented trees is substitution of names. -/
theorem presented_bind (σ : ∀ s, X s → Syn G P X' s) (hσ : ∀ s, Tracked p (σ s)) (s : G.Srt) :
    presented P X s ≫ mapNames.{u, v} (fun t => Syn.bind σ t) (tracked_synBind hσ s) =
      (termAlgebra (p := p) G P).bind
        (fun s => mapNames.{u, v} (σ s) (hσ s) ≫ inv (presented P X' s)) s ≫
          presented P X' s := by
  refine (termAlgebra G P).fold_ext (Y := fun s => Names.{u, v} p (X s))
    ⟨fun s => mapNames.{u, v} (σ s) (hσ s), (namesAlgebra P X').lit, (namesAlgebra P X').node⟩
    (g := fun s => presented P X s ≫ mapNames.{u, v} (fun t => Syn.bind σ t) (tracked_synBind hσ s))
    (h := fun s => (termAlgebra G P).bind
      (fun s => mapNames.{u, v} (σ s) (hσ s) ≫ inv (presented P X' s)) s ≫ presented P X' s)
    (fun s => ?_) (fun i => ?_) (fun r => ?_) (fun s => ?_) (fun i => ?_) (fun r => ?_) s
  · rw [var_presented_assoc, mapNames_comp]
    rfl
  · rw [lit_presented_assoc, mapNames_comp]
    rfl
  · rw [node_presented_assoc, names_node_natural (fun s => tracked_synBind hσ s)
      (fun r e => Syn.bind_nodeEnv σ r e), ← Category.assoc, ← ctxMap_comp]
    rfl
  · rw [TermAlgebra.var_bind_assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  · rw [TermAlgebra.lit_bind_assoc, lit_presented]
    rfl
  · rw [TermAlgebra.node_bind_assoc, node_presented, ← Category.assoc, ← ctxMap_comp]
    rfl

omit [∀ s, Named p (X' s)] in
/-- Flattening is tracked at every sort. -/
theorem tracked_synJoin (s : G.Srt) :
    Tracked p (fun t : Syn G P (fun s => Syn G P X s) s => Syn.join t) :=
  tracked_synBind (fun _ => Tracked.id) s

/-- **Flattening agrees**: `μ` on the presented trees is flattening of names. -/
theorem presented_join (s : G.Srt) :
    (termAlgebra (p := p) G P).join (fun s => Names.{u, v} p (X s)) s ≫ presented P X s =
      (termAlgebra (p := p) G P).map (presented P X) s ≫
        presented P (fun s => Syn G P X s) s ≫
          mapNames.{u, v} (fun t => Syn.join t) (tracked_synJoin s) := by
  refine (termAlgebra G P).fold_ext
    ⟨presented P X, (namesAlgebra P X).lit, (namesAlgebra P X).node⟩
    (g := fun s => (termAlgebra G P).join (fun s => Names.{u, v} p (X s)) s ≫ presented P X s)
    (h := fun s => (termAlgebra G P).map (presented P X) s ≫
      presented P (fun s => Syn G P X s) s ≫
        mapNames.{u, v} (fun t => Syn.join t) (tracked_synJoin s))
    (fun s => ?_) (fun i => ?_) (fun r => ?_) (fun s => ?_) (fun i => ?_) (fun r => ?_) s
  · rw [TermAlgebra.var_join_assoc]
  · rw [TermAlgebra.join, TermAlgebra.lit_bind_assoc, lit_presented]
    rfl
  · rw [TermAlgebra.join, TermAlgebra.node_bind_assoc, node_presented, ← Category.assoc,
      ← ctxMap_comp]
    rfl
  · rw [TermAlgebra.var_map_assoc, var_presented_assoc, mapNames_comp]
    change presented P X s ≫ mapNames.{u, v} (fun x => x) Tracked.id = presented P X s
    rw [mapNames_id, Category.comp_id]
  · rw [TermAlgebra.lit_map_assoc, lit_presented_assoc, mapNames_comp]
    rfl
  · rw [TermAlgebra.node_map_assoc, node_presented_assoc,
      names_node_natural (fun s => tracked_synJoin s) (fun r e => Syn.join_nodeEnv r e),
      ← Category.assoc, ← ctxMap_comp,
      ← Category.assoc, ← ctxMap_comp]
    simp only [Category.assoc]
    rfl

end Agreement

end Relative

end EffectiveDomainTheory
