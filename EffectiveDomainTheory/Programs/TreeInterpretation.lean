import EffectiveDomainTheory.Programs.TypedTrees
import EffectiveDomainTheory.Programs.ExtensionalDecisions
import EffectiveDomainTheory.Programs.RelativeCoding

/-!
# Interpretation of finite trees in relative realizability (Proposition 40.3)

The typed finite trees of a finite fragment of the computational signature are interpreted by actual
arrows of `RT(B, A)`.

* `Names p X`: the object of `RT(B, A)` presented by a naming map, with its arrows `mapNames` from
  tracked functions. `prodComparison`, `envComparison`: names of pairs and of tuples present finite
  products.
* `SemanticSignature`: semantic sorts `X_s`, operations, partitioned presentations `q_s`, and
  literal carriers with their specified presentations.
* `Implementation`: the operations on names, with trackers uniform in the rules. `Comparison`: their
  lifts to names of equalities. `nonempty_implementation`, `nonempty_comparison`: every finite
  fragment has them. Projectivity supplies the lifts and a numeral selects the tracker.
* `interpretation`: the arrow `⟦Γ⟧ × Der(Γ, s) → X_s`. It does not depend on the names of the
  arguments or on the implementation. `lift_interpretation` computes it on names by the one
  evaluation code. `interpretation_var`, `interpretation_lit`, `interpretation_node` are the
  recursion equations with the semantic operations. `interpretation_subst` is **the substitution
  equation after interpretation** and `interpretation_weaken` the shift equation.
* `wellTyped`: the well-typed subcarrier of the raw tree object. `wellTypedNames` presents it by the
  proof names of §26.2, the derivations, and `factors_wellTyped_iff` reads membership from them, so
  no type checker is assumed. `derivation_mono`, `wellTypedIso`: when the raw constructors determine
  the rules, derivations are unique and the interpretation is defined on the subcarrier
  (`wellTypedInterpretation`).
* `fragment`: the finite fragments of the computational signature of Theorem 39.1, total and partial
  operations, over its canonical name carriers. `fragment_implementation`,
  `fragment_interpretation_node`, `fragment_interpretation_lit`: the statements for them.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open IndexedLogic InternalLogic
open CoherentSignature (Var ctx ctxMap tuple ctx_hom_ext ctxMap_proj ctxMap_proj_assoc tuple_proj
  tuple_proj_assoc ctxMap_comp ctxMap_cons)

/-! ## Derivations are determined by their raw trees -/

section Injective

universe w₂ w₃

variable {I : Type} {R K : Type w₃} {G : TreeSignature I R} {P : I → Type w₂} {Γ : List G.Srt}

theorem varIndex_injective {S : Type} : {Γ : List S} → {s s' : S} → (v : Var Γ s) →
    (v' : Var Γ s') → varIndex v = varIndex v' → s = s' ∧ HEq v v'
  | _, _, _, .zero, .zero, _ => ⟨rfl, HEq.rfl⟩
  | _, _, _, .zero, .succ _, h => nomatch h
  | _, _, _, .succ _, .zero, h => nomatch h
  | _, _, _, .succ v, .succ v', h => by
    obtain ⟨rfl, h⟩ := varIndex_injective v v' (Nat.succ.inj h)
    exact ⟨rfl, by rw [eq_of_heq h]⟩

/-- When the raw constructors determine the rules, a raw tree has at most one sort and at most one
derivation. -/
theorem raw_unique {tag : R → K} (ht : Function.Injective tag) {s : G.Srt} (d : Deriv G P Γ s) :
    ∀ {s' : G.Srt} (d' : Deriv G P Γ s'), d.raw tag = d'.raw tag → s = s' ∧ HEq d d' := by
  refine Deriv.rec (motive_1 := fun s d => ∀ {s' : G.Srt} (d' : Deriv G P Γ s'),
      d.raw tag = d'.raw tag → s = s' ∧ HEq d d')
    (motive_2 := fun ss ds => ∀ ds' : Derivs G P Γ ss, ds.raw tag = ds'.raw tag → ds = ds')
    ?_ ?_ ?_ ?_ ?_ d
  · intro s v s' d' h
    cases d' with
    | var v' =>
      rw [Deriv.raw, Deriv.raw] at h
      obtain ⟨rfl, h⟩ := varIndex_injective v v' (RawTree.var.inj h)
      exact ⟨rfl, by rw [eq_of_heq h]⟩
    | lit i x => rw [Deriv.raw, Deriv.raw] at h; cases h
    | node r ds => rw [Deriv.raw, Deriv.raw] at h; cases h
  · intro i x s' d' h
    cases d' with
    | var v' => rw [Deriv.raw, Deriv.raw] at h; cases h
    | lit i x => rw [Deriv.raw, Deriv.raw] at h; cases h; exact ⟨rfl, HEq.rfl⟩
    | node r ds => rw [Deriv.raw, Deriv.raw] at h; cases h
  · intro r ds ih s' d' h
    cases d' with
    | var v' => rw [Deriv.raw, Deriv.raw] at h; cases h
    | lit i x => rw [Deriv.raw, Deriv.raw] at h; cases h
    | node r' ds' =>
      rw [Deriv.raw, Deriv.raw] at h
      obtain ⟨h₁, h₂⟩ := RawTree.node.inj h
      obtain rfl := ht h₁
      rw [ih ds' h₂]
      exact ⟨rfl, HEq.rfl⟩
  · intro ds' _
    cases ds'
    rfl
  · intro s ss d ds hd hds ds' h
    cases ds' with
    | cons d' ds' =>
      rw [Derivs.raw, Derivs.raw] at h
      obtain ⟨h₁, h₂⟩ := List.cons.inj h
      rw [eq_of_heq (hd d' h₁).2, hds ds' h₂]

theorem raw_injective {tag : R → K} (ht : Function.Injective tag) (s : G.Srt) :
    Function.Injective fun d : Deriv G P Γ s => d.raw tag :=
  fun d d' h => eq_of_heq (raw_unique ht d d' h).2

end Injective

/-! ## Trackers for tuples -/

namespace Programs

open EffectiveTopos.Computability

universe w

variable {A : Type u} {p : RelativePCA A} {S : Type}

section

variable (V : S → Type w) [∀ s, Named p (V s)]

theorem tracked_head {s : S} {Γ : List S} :
    Tracked p (fun ρ : Env V (s :: Γ) => (ρ.2 : V s)) := by
  refine ⟨p.compose p.first p.second, by permitted, fun ρ => ?_⟩
  refine (p.app_compose _ _ _).trans ?_
  rw [show name p ρ = p.pair p.falsehood (p.pair (name p (ρ.2 : V s)) (name p (ρ.1 : Env V Γ)))
    from rfl, p.second_pair, Part.bind_some, p.first_pair]

theorem tracked_rest {s : S} {Γ : List S} :
    Tracked p (fun ρ : Env V (s :: Γ) => (ρ.1 : Env V Γ)) := by
  refine ⟨p.compose p.second p.second, by permitted, fun ρ => ?_⟩
  refine (p.app_compose _ _ _).trans ?_
  rw [show name p ρ = p.pair p.falsehood (p.pair (name p (ρ.2 : V s)) (name p (ρ.1 : Env V Γ)))
    from rfl, p.second_pair, Part.bind_some, p.second_pair]

/-- Extend a tuple by one entry. -/
def extend {s : S} {Γ : List S} (z : Env V Γ × V s) : Env V (s :: Γ) := z

theorem tracked_extend {s : S} {Γ : List S} :
    Tracked p (extend V : Env V Γ × V s → Env V (s :: Γ)) :=
  (Realized.pair (Realized.const RelativePCA.falsehood_mem)
    (Tracked.snd.pair Tracked.fst)).congr fun z => by
      rw [Part.bind_some, Part.map_some]; rfl

theorem tracked_get : {Γ : List S} → {s : S} → (v : Var Γ s) →
    Tracked p (fun ρ : Env V Γ => Env.get v ρ)
  | _, _, .zero => tracked_head V
  | _, _, .succ v => (tracked_get v).comp (tracked_rest V)

end

variable {V V' : S → Type w} [∀ s, Named p (V s)] [∀ s, Named p (V' s)]

theorem tracked_envMap {h : ∀ s, V s → V' s} (hh : ∀ s, Tracked p (h s)) :
    (Γ : List S) → Tracked p (Env.map h Γ)
  | [] => Tracked.const (RelativePCA.pair_mem p.k_mem p.k_mem)
  | s :: Γ => Tracked.comp (g := (extend V' : Env V' Γ × V' s → Env V' (s :: Γ)))
      (tracked_extend V') (f := fun ρ : Env V (s :: Γ) => (Env.map h Γ ρ.1, h s ρ.2))
      (((tracked_envMap hh Γ).comp (tracked_rest V)).pair ((hh s).comp (tracked_head V)))

/-! ### Trackers for derivations -/

section Derivations

universe w₂ w₃ w₄

variable {I : Type} {R : Type w₃} {G : TreeSignature I R} {P : I → Type w₂}
variable [Named p I] [∀ i, Named p (P i)] [Named p R] {Γ Δ : List G.Srt}

/-- The name of a derivation is the name of its tree. -/
theorem tracked_tree {s : G.Srt} :
    Tracked p (fun d : Deriv G P Γ s => (d.raw id : RawTree P R)) :=
  Realized.name (X := Deriv G P Γ s)

theorem tracked_trees {ss : List G.Srt} :
    Tracked p (fun ds : Derivs G P Γ ss => (ds.raw id : List (RawTree P R))) :=
  Realized.name (X := Derivs G P Γ ss)

theorem tracked_of_tree {X : Type w} [Named p X] {s : G.Srt} {f : X → Deriv G P Γ s}
    (h : Tracked p fun x => ((f x).raw id : RawTree P R)) : Tracked p f := h

theorem tracked_of_trees {X : Type w} [Named p X] {ss : List G.Srt} {f : X → Derivs G P Γ ss}
    (h : Tracked p fun x => ((f x).raw id : List (RawTree P R))) : Tracked p f := h

/-- The remaining derivations of a tuple. -/
def restDerivs {s : G.Srt} {ss : List G.Srt} : Derivs G P Γ (s :: ss) → Derivs G P Γ ss
  | .cons _ ds => ds

theorem name_derivs_cons {s : G.Srt} {ss : List G.Srt} (ds : Derivs G P Γ (s :: ss)) :
    name p ds = p.pair p.falsehood
      (p.pair (name p (Derivs.get .zero ds)) (name p (restDerivs ds))) := by
  cases ds with
  | cons d ds =>
    change name p (Derivs.raw id (Derivs.cons d ds)) = _
    rw [Derivs.raw]
    rfl

theorem tracked_headDeriv {s : G.Srt} {ss : List G.Srt} :
    Tracked p (fun ds : Derivs G P Γ (s :: ss) => Derivs.get .zero ds) := by
  refine ⟨p.compose p.first p.second, by permitted, fun ds => ?_⟩
  refine (p.app_compose _ _ _).trans ?_
  rw [name_derivs_cons, p.second_pair, Part.bind_some, p.first_pair]

theorem tracked_restDerivs {s : G.Srt} {ss : List G.Srt} :
    Tracked p (restDerivs : Derivs G P Γ (s :: ss) → Derivs G P Γ ss) := by
  refine ⟨p.compose p.second p.second, by permitted, fun ds => ?_⟩
  refine (p.app_compose _ _ _).trans ?_
  rw [name_derivs_cons, p.second_pair, Part.bind_some, p.second_pair]

theorem tracked_getDeriv : {ss : List G.Srt} → {s : G.Srt} → (v : Var ss s) →
    Tracked p (fun ds : Derivs G P Γ ss => Derivs.get v ds)
  | _, _, .zero => tracked_headDeriv
  | _, _, .succ v => ((tracked_getDeriv v).comp tracked_restDerivs).congr fun ds => by
    cases ds; rfl

theorem name_mem_of_tracked {X : Type w} {Y : Type w₄} [Named p X] [Named p Y] {f : X → Y}
    (hf : Tracked p f) (x : X) (hx : name p x ∈ p.permitted) : name p (f x) ∈ p.permitted := by
  obtain ⟨t, ht, h⟩ := hf
  exact p.app_mem ht hx (h x ▸ Part.mem_some _)

/-- A variable has a name in `B`. -/
theorem name_var_mem {s : G.Srt} (v : Var Γ s) :
    name p (Deriv.var v : Deriv G P Γ s) ∈ p.permitted := by
  have h := name_mem_of_tracked (tracked_var (p := p) (P := P) (K := R)) (varIndex v)
    (numeral_mem p _)
  change name p (Deriv.raw id (Deriv.var v : Deriv G P Γ s) : RawTree P R) ∈ _
  rwa [Deriv.raw]

theorem tracked_derivLit (i : I) (hi : name p i ∈ p.permitted) :
    Tracked p (fun x : P i => (Deriv.lit i x : Deriv G P Γ (G.litSort i))) := by
  refine tracked_of_tree ?_
  have h : Tracked p (fun x : P i => (⟨i, x⟩ : Σ i, P i)) :=
    (Realized.pair (Realized.const hi) Realized.name).congr fun x => by
      rw [Part.bind_some, Part.map_some]; rfl
  exact (Tracked.comp (g := fun z : Σ i, P i => (.lit z.1 z.2 : RawTree P R)) tracked_lit
    h).congr fun x => by rw [Deriv.raw]

theorem tracked_derivNode (r : R) (hr : name p r ∈ p.permitted) :
    Tracked p (fun ds : Derivs G P Γ (G.dom r) => Deriv.node r ds) := by
  refine tracked_of_tree ?_
  exact (Tracked.comp (g := fun z : R × List (RawTree P R) => RawTree.node z.1 z.2) tracked_node
    (f := fun ds : Derivs G P Γ (G.dom r) => (r, (ds.raw id : List (RawTree P R))))
    ((Tracked.const hr).pair tracked_trees)).congr fun ds => by rw [Deriv.raw]; rfl

/-- Substitution of derivations is tracked, jointly in the tuple and the derivation. -/
theorem tracked_substDeriv {s : G.Srt} :
    Tracked p (fun z : Derivs G P Δ Γ × Deriv G P Γ s => Deriv.subst z.1 z.2) := by
  refine tracked_of_tree ?_
  exact (Tracked.comp (g := fun z : RawTree.Subst P R × RawTree P R =>
      RawTree.subst (fun _ => []) z.1 z.2) (tracked_subst tracked_nilArity)
    (f := fun z : Derivs G P Δ Γ × Deriv G P Γ s =>
      (((z.1.raw id : List (RawTree P R)), 0), (z.2.raw id : RawTree P R)))
    (((tracked_trees.comp Tracked.fst).pair (Tracked.const (numeral_mem p 0))).pair
      (tracked_tree.comp Tracked.snd))).congr fun z => by
        rw [raw_subst id 0, RawTree.subst_eq_sub]

/-- Weakening of derivations, the finite variable shift, is tracked. -/
theorem tracked_weakenDeriv (t : G.Srt) {s : G.Srt} :
    Tracked p (fun d : Deriv G P Γ s => d.weaken t) := by
  refine tracked_of_tree ?_
  exact (Tracked.comp (g := fun z : (ℕ × ℕ) × RawTree P R =>
      RawTree.shift (fun _ => []) z.1.1 z.1.2 z.2) (tracked_shift tracked_nilArity)
    (f := fun d : Deriv G P Γ s => ((1, 0), (d.raw id : RawTree P R)))
    ((Tracked.const (y := ((1, 0) : ℕ × ℕ))
      (RelativePCA.pair_mem (numeral_mem p 1) (numeral_mem p 0))).pair tracked_tree)).congr
        fun d => (raw_weaken_eq_shift id t d).symm

/-- Evaluation of tuples has a tracker when evaluation of derivations has one. -/
theorem tracked_evals_of {M : TreeModel.{w₂, w₃, w₄} G P} [∀ s, Named p (M.V s)]
    (h : ∀ s, Tracked p (fun z : Env M.V Γ × Deriv G P Γ s => M.eval z.2 z.1)) :
    (ss : List G.Srt) → Tracked p (fun z : Env M.V Γ × Derivs G P Γ ss => M.evals z.2 z.1)
  | [] => by
    refine (Realized.const (p := p) (X := Env M.V Γ × Derivs G P Γ [])
      (c := name p (X := Env M.V []) PUnit.unit)
        (RelativePCA.pair_mem p.k_mem p.k_mem)).congr ?_
    exact fun z => congrArg (fun y : Env M.V [] => Part.some (name p y))
      (Subsingleton.elim (α := PUnit) _ _)
  | s :: ss => by
    have h₁ : Tracked p (fun z : Env M.V Γ × Derivs G P Γ (s :: ss) =>
        M.evals (restDerivs z.2) z.1) :=
      Tracked.comp (g := fun z : Env M.V Γ × Derivs G P Γ ss => M.evals z.2 z.1)
        (tracked_evals_of h ss) (f := fun z : Env M.V Γ × Derivs G P Γ (s :: ss) =>
          (z.1, restDerivs z.2)) (Tracked.fst.pair (tracked_restDerivs.comp Tracked.snd))
    have h₂ : Tracked p (fun z : Env M.V Γ × Derivs G P Γ (s :: ss) =>
        M.eval (Derivs.get .zero z.2) z.1) :=
      Tracked.comp (g := fun z : Env M.V Γ × Deriv G P Γ s => M.eval z.2 z.1) (h s)
        (f := fun z : Env M.V Γ × Derivs G P Γ (s :: ss) => (z.1, Derivs.get .zero z.2))
        (Tracked.fst.pair (tracked_headDeriv.comp Tracked.snd))
    refine (Tracked.comp (tracked_extend M.V) (f := fun z : Env M.V Γ × Derivs G P Γ (s :: ss) =>
      (M.evals (restDerivs z.2) z.1, M.eval (Derivs.get .zero z.2) z.1)) (h₁.pair h₂)).congr ?_
    rintro ⟨ρ, ds⟩
    cases ds
    rw [TreeModel.evals]
    rfl

end Derivations

end Programs

namespace Relative

open EffectiveTopos EffectiveTopos.Computability EffectiveTopos.Realizability
open EffectiveTopos.RealizabilityObject
open Programs

variable {A : Type u} {p : RelativePCA A}

/-! ## Objects presented by naming maps -/

variable (p) in
/-- The object of `RT(B, A)` presented by a naming map. -/
abbrev Names (X : Type (max u v)) [Named p X] : RealizabilityObject.{u, max u v} p :=
  Assembly.quotientObject (assemblyOf p X)

/-- The names of one element present the terminal object. -/
instance : IsIso (toUnit (Names.{u, v} p PUnit.{max u v + 1})) := by
  let e : Names.{u, v} p PUnit.{max u v + 1} ≅
      Assembly.quotientObject (Assembly.partitionedUnit.{u, max u v} p) :=
    Assembly.embedding.mapIso
      { hom := Assembly.partitionedUnitIsTerminal.from _
        inv :=
          { toFun := fun _ => PUnit.unit
            tracked := ⟨p.kApply p.k, RelativePCA.kApply_mem p.k_mem,
              fun _ _ _ => ⟨_, by rw [p.app_kApply]; exact Part.mem_some _, rfl⟩⟩ }
        hom_inv_id := Assembly.Hom.ext fun _ => rfl
        inv_hom_id := Assembly.Hom.ext fun _ => rfl }
  have h : toUnit (Names.{u, v} p PUnit.{max u v + 1}) =
      (e ≪≫ (isTerminalTensorUnit.uniqueUpToIso
        (RealizabilityObject.globalOneIsTerminal.{u, v} (p := p))).symm).hom := toUnit_unique _ _
  rw [h]
  infer_instance

section Names

variable {X Y Z : Type (max u v)} [Named p X] [Named p Y] [Named p Z]

/-- The arrow of a tracked function of names. -/
def mapNames (f : X → Y) (hf : Tracked p f) : Names.{u, v} p X ⟶ Names.{u, v} p Y :=
  Assembly.quotientMap (homOfTracked f hf)

theorem mapNames_comp {f : X → Y} {g : Y → Z} (hf : Tracked p f) (hg : Tracked p g) :
    mapNames.{u, v} f hf ≫ mapNames.{u, v} g hg = mapNames.{u, v} (fun x => g (f x)) (hg.comp hf) :=
  (quotientMap_comp _ _).symm

theorem mapNames_congr {f g : X → Y} (hf : Tracked p f) (hg : Tracked p g) (h : ∀ x, f x = g x) :
    mapNames.{u, v} f hf = mapNames.{u, v} g hg := by
  obtain rfl : f = g := funext h
  rfl

theorem mapNames_id : mapNames.{u, v} (fun x : X => x) Tracked.id = 𝟙 (Names.{u, v} p X) :=
  Assembly.embedding.map_id (assemblyOf p X)

/-- Every arrow between presented objects comes from a tracked function. -/
theorem exists_mapNames (f : Names.{u, v} p X ⟶ Names.{u, v} p Y) :
    ∃ (g : X → Y) (hg : Tracked p g), mapNames.{u, v} g hg = f := by
  obtain ⟨h, rfl⟩ := Assembly.embedding_full f
  exact ⟨h.toFun, tracked_of_hom h, rfl⟩

theorem mapNames_injective {f g : X → Y} {hf : Tracked p f} {hg : Tracked p g}
    (h : mapNames.{u, v} f hf = mapNames.{u, v} g hg) (x : X) : f x = g x :=
  congrArg (fun k : assemblyOf p X ⟶ assemblyOf p Y => k.toFun x)
    (Assembly.embedding.map_injective h)

theorem names_projective : RegularProjective (Names.{u, v} p X) :=
  regularProjective_quotientObject _

theorem mapNames_mono {f : X → Y} (hf : Tracked p f) (h : Function.Injective f) :
    Mono (mapNames.{u, v} f hf) := by
  have : Mono (homOfTracked f hf) := Assembly.mono_of_injective _ h
  exact Assembly.embedding.map_mono (homOfTracked f hf)

/-- The comparison of the names of pairs with the product. -/
def prodComparison (X Y : Type (max u v)) [Named p X] [Named p Y] :
    Names.{u, v} p (X × Y) ⟶ Names.{u, v} p X ⊗ Names.{u, v} p Y :=
  lift (mapNames.{u, v} Prod.fst Tracked.fst) (mapNames.{u, v} Prod.snd Tracked.snd)

instance : IsIso (prodComparison.{u, v} (p := p) X Y) := by
  let e : assemblyOf p (X × Y) ⟶ Assembly.product (assemblyOf p X) (assemblyOf p Y) :=
    { toFun := id
      tracked := ⟨p.identity, by permitted, fun a z ha =>
        ⟨a, by simp, _, _, ha, rfl, rfl⟩⟩ }
  let e' : Assembly.product (assemblyOf p X) (assemblyOf p Y) ⟶ assemblyOf p (X × Y) :=
    { toFun := id
      tracked := ⟨p.identity, by permitted, fun a z ⟨b, c, h, hb, hc⟩ =>
        ⟨a, by simp, by rw [h, show b = _ from hb, show c = _ from hc]; rfl⟩⟩ }
  have he : IsIso (Assembly.quotientMap e) :=
    ⟨Assembly.quotientMap e', by
      rw [← quotientMap_comp]; exact Assembly.embedding.map_id (assemblyOf p (X × Y)), by
      rw [← quotientMap_comp]
      exact Assembly.embedding.map_id (Assembly.product (assemblyOf p X) (assemblyOf p Y))⟩
  have h : prodComparison.{u, v} (p := p) X Y =
      Assembly.quotientMap e ≫ (Assembly.productComparisonIso _ _).hom := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [prodComparison, lift_fst, Category.assoc]
      refine (quotientMap_comp e (Assembly.fst _ _)).trans (congrArg _ ?_)
      exact (RealizabilityObject.pairLift_fst _ _).symm
    · rw [prodComparison, lift_snd, Category.assoc]
      refine (quotientMap_comp e (Assembly.snd _ _)).trans (congrArg _ ?_)
      exact (RealizabilityObject.pairLift_snd _ _).symm
  rw [h]
  infer_instance

/-- Pairing of names. -/
def namePair {T : RealizabilityObject.{u, max u v} p} (x : T ⟶ Names.{u, v} p X)
    (y : T ⟶ Names.{u, v} p Y) : T ⟶ Names.{u, v} p (X × Y) :=
  lift x y ≫ inv (prodComparison X Y)

variable {T T' : RealizabilityObject.{u, max u v} p}

theorem namePair_comparison (x : T ⟶ Names.{u, v} p X) (y : T ⟶ Names.{u, v} p Y) :
    namePair x y ≫ prodComparison X Y = lift x y := by
  rw [namePair, Category.assoc, IsIso.inv_hom_id, Category.comp_id]

@[reassoc]
theorem namePair_fst (x : T ⟶ Names.{u, v} p X) (y : T ⟶ Names.{u, v} p Y) :
    namePair x y ≫ mapNames.{u, v} Prod.fst Tracked.fst = x := by
  have h := congrArg (· ≫ fst _ _) (namePair_comparison x y)
  simpa only [Category.assoc, prodComparison, lift_fst] using h

@[reassoc]
theorem namePair_snd (x : T ⟶ Names.{u, v} p X) (y : T ⟶ Names.{u, v} p Y) :
    namePair x y ≫ mapNames.{u, v} Prod.snd Tracked.snd = y := by
  have h := congrArg (· ≫ snd _ _) (namePair_comparison x y)
  simpa only [Category.assoc, prodComparison, lift_snd] using h

theorem namePair_ext {f g : T ⟶ Names.{u, v} p (X × Y)}
    (h₁ : f ≫ mapNames.{u, v} Prod.fst Tracked.fst = g ≫ mapNames.{u, v} Prod.fst Tracked.fst)
    (h₂ : f ≫ mapNames.{u, v} Prod.snd Tracked.snd = g ≫ mapNames.{u, v} Prod.snd Tracked.snd) :
    f = g := by
  rw [← cancel_mono (prodComparison X Y)]
  apply CartesianMonoidalCategory.hom_ext
  · simpa only [Category.assoc, prodComparison, lift_fst] using h₁
  · simpa only [Category.assoc, prodComparison, lift_snd] using h₂

theorem comp_namePair (e : T' ⟶ T) (x : T ⟶ Names.{u, v} p X) (y : T ⟶ Names.{u, v} p Y) :
    e ≫ namePair x y = namePair (e ≫ x) (e ≫ y) := by
  rw [namePair, namePair, ← Category.assoc, comp_lift]

variable {X' Y' : Type (max u v)} [Named p X'] [Named p Y']

theorem namePair_map (x : T ⟶ Names.{u, v} p X) (y : T ⟶ Names.{u, v} p Y) {f : X → X'}
    {g : Y → Y'} (hf : Tracked p f) (hg : Tracked p g) :
    namePair (x ≫ mapNames.{u, v} f hf) (y ≫ mapNames.{u, v} g hg) =
      namePair x y ≫ mapNames.{u, v} (fun z => (f z.1, g z.2))
        ((hf.comp Tracked.fst).pair (hg.comp Tracked.snd)) := by
  apply namePair_ext
  · rw [namePair_fst, Category.assoc, mapNames_comp, ← mapNames_comp Tracked.fst hf,
      namePair_fst_assoc]
  · rw [namePair_snd, Category.assoc, mapNames_comp, ← mapNames_comp Tracked.snd hg,
      namePair_snd_assoc]

theorem namePair_mapLeft (x : T ⟶ Names.{u, v} p X) (y : T ⟶ Names.{u, v} p Y) {f : X → X'}
    (hf : Tracked p f) : namePair (x ≫ mapNames.{u, v} f hf) y = namePair x y ≫
      mapNames.{u, v} (fun z : X × Y => (f z.1, z.2)) ((hf.comp Tracked.fst).pair Tracked.snd) := by
  apply namePair_ext
  · rw [namePair_fst, Category.assoc, mapNames_comp, ← mapNames_comp Tracked.fst hf,
      namePair_fst_assoc]
  · rw [namePair_snd, Category.assoc, mapNames_comp]
    exact (namePair_snd x y).symm

theorem namePair_mapRight (x : T ⟶ Names.{u, v} p X) (y : T ⟶ Names.{u, v} p Y) {g : Y → Y'}
    (hg : Tracked p g) : namePair x (y ≫ mapNames.{u, v} g hg) = namePair x y ≫
      mapNames.{u, v} (fun z : X × Y => (z.1, g z.2)) (Tracked.fst.pair (hg.comp Tracked.snd)) := by
  apply namePair_ext
  · rw [namePair_fst, Category.assoc, mapNames_comp]
    exact (namePair_fst x y).symm
  · rw [namePair_snd, Category.assoc, mapNames_comp, ← mapNames_comp Tracked.snd hg,
      namePair_snd_assoc]

/-! ### Points -/

/-- The point of a presented object with a name in `B`. -/
def namePoint (x : X) (hx : name p x ∈ p.permitted) (T : RealizabilityObject.{u, max u v} p) :
    T ⟶ Names.{u, v} p X :=
  toUnit T ≫ inv (toUnit (Names.{u, v} p PUnit.{max u v + 1})) ≫
    mapNames.{u, v} (fun _ : PUnit.{max u v + 1} => x) (Tracked.const hx)

theorem mapNames_const (x : X) (hx : name p x ∈ p.permitted) (w : T ⟶ Names.{u, v} p Y) :
    w ≫ mapNames.{u, v} (fun _ => x) (Tracked.const hx) = namePoint x hx T := by
  rw [namePoint, ← mapNames_comp (f := fun _ : Y => PUnit.unit.{max u v + 1})
    (g := fun _ : PUnit.{max u v + 1} => x) (Tracked.const p.k_mem) (Tracked.const hx),
    ← Category.assoc, ← Category.assoc]
  congr 1
  rw [← cancel_mono (toUnit (Names.{u, v} p PUnit.{max u v + 1}))]
  exact toUnit_unique _ _

theorem comp_namePoint (x : X) (hx : name p x ∈ p.permitted) (e : T' ⟶ T) :
    e ≫ namePoint x hx T = namePoint x hx T' := by
  rw [namePoint, ← Category.assoc, comp_toUnit]
  rfl

end Names

/-! ## Tuples of names -/

section Tuples

variable {S : Type} (V : S → Type (max u v)) [∀ s, Named p (V s)]

/-- The comparison of names of tuples with the finite product of name objects. -/
def envComparison (Γ : List S) : Names.{u, v} p (Env V Γ) ⟶ ctx (fun s => Names.{u, v} p (V s)) Γ :=
  tuple Γ fun _ v => mapNames.{u, v} (Env.get v) (tracked_get V v)

@[reassoc]
theorem envComparison_proj {Γ : List S} {s : S} (v : Var Γ s) :
    envComparison V Γ ≫ v.proj = mapNames.{u, v} (Env.get v) (tracked_get (p := p) V v) :=
  tuple_proj _ v

theorem envComparison_cons (s : S) (Γ : List S) : envComparison.{u, v} (p := p) V (s :: Γ) =
    lift (mapNames.{u, v} (fun ρ : Env V (s :: Γ) => (ρ.1 : Env V Γ)) (tracked_rest V) ≫
      envComparison V Γ) (mapNames.{u, v} (fun ρ : Env V (s :: Γ) => (ρ.2 : V s))
        (tracked_head V)) := by
  refine ctx_hom_ext fun t v => ?_
  rw [envComparison_proj]
  cases v with
  | zero => exact (lift_snd _ _).symm
  | succ v =>
    rw [Var.proj_succ, lift_fst_assoc, Category.assoc, envComparison_proj, mapNames_comp]
    rfl

/-- **Names of tuples present finite products of names.** -/
instance envComparison_isIso : (Γ : List S) → IsIso (envComparison.{u, v} (p := p) V Γ)
  | [] => by
    let i : Names.{u, v} p (Env V []) ≅ Assembly.quotientObject
        (Assembly.partitionedUnit.{u, max u v} p) :=
      { hom := Assembly.quotientMap (Assembly.partitionedUnitIsTerminal.from _)
        inv := Assembly.quotientMap (X := Assembly.partitionedUnit.{u, max u v} p)
          (Y := assemblyOf p (Env V []))
          { toFun := fun _ => PUnit.unit
            tracked := ⟨p.kApply (name p (X := Env V ([] : List S)) PUnit.unit),
              RelativePCA.kApply_mem (RelativePCA.pair_mem p.k_mem p.k_mem),
              fun _ _ _ => ⟨_, by rw [p.app_kApply]; exact Part.mem_some _, rfl⟩⟩ }
        hom_inv_id := by
          rw [← quotientMap_comp]
          exact (congrArg Assembly.quotientMap (Assembly.Hom.ext fun _ => rfl)).trans
            (Assembly.embedding.map_id _)
        inv_hom_id := by
          rw [← quotientMap_comp]
          exact (congrArg Assembly.quotientMap (Assembly.Hom.ext fun _ => rfl)).trans
            (Assembly.embedding.map_id _) }
    have h : envComparison.{u, v} (p := p) V [] = i.hom ≫
        (isTerminalTensorUnit.uniqueUpToIso
          (RealizabilityObject.globalOneIsTerminal.{u, v} (p := p))).inv := toUnit_unique _ _
    rw [h]
    exact (i ≪≫ (isTerminalTensorUnit.uniqueUpToIso
      (RealizabilityObject.globalOneIsTerminal.{u, v} (p := p))).symm).isIso_hom
  | s :: Γ => by
    have := envComparison_isIso Γ
    have e : IsIso (mapNames.{u, v} (extend V : Env V Γ × V s → Env V (s :: Γ))
        (tracked_extend (p := p) V)) :=
      ⟨mapNames.{u, v} (fun ρ : Env V (s :: Γ) => ((ρ.1 : Env V Γ), (ρ.2 : V s)))
        ((tracked_rest V).pair (tracked_head V)), by
          rw [mapNames_comp]; exact mapNames_id, by rw [mapNames_comp]; exact mapNames_id⟩
    have h : mapNames.{u, v} (extend V : Env V Γ × V s → Env V (s :: Γ))
        (tracked_extend (p := p) V) ≫ envComparison.{u, v} V (s :: Γ) =
          prodComparison _ _ ≫ (envComparison V Γ ▷ Names.{u, v} p (V s)) := by
      rw [envComparison_cons, comp_lift, ← Category.assoc, mapNames_comp, mapNames_comp,
        prodComparison, lift_whiskerRight]
      rfl
    have k : IsIso (mapNames.{u, v} (extend V : Env V Γ × V s → Env V (s :: Γ))
        (tracked_extend (p := p) V) ≫ envComparison.{u, v} V (s :: Γ)) := by rw [h]; infer_instance
    exact IsIso.of_isIso_comp_left (mapNames.{u, v}
      (extend V : Env V Γ × V s → Env V (s :: Γ)) (tracked_extend (p := p) V)) _

variable {V} {V' : S → Type (max u v)} [∀ s, Named p (V' s)]

theorem envMap_comparison {h : ∀ s, V s → V' s} (hh : ∀ s, Tracked p (h s)) (Γ : List S) :
    mapNames.{u, v} (Env.map h Γ) (tracked_envMap hh Γ) ≫ envComparison.{u, v} V' Γ =
      envComparison.{u, v} V Γ ≫ ctxMap (fun s => mapNames.{u, v} (h s) (hh s)) Γ := by
  refine ctx_hom_ext fun t v => ?_
  rw [Category.assoc, Category.assoc, envComparison_proj, ctxMap_proj, envComparison_proj_assoc,
    mapNames_comp, mapNames_comp]
  exact mapNames_congr _ _ fun ρ => Env.get_map h v ρ

end Tuples

/-! ## Semantic signatures and their implementations -/

variable (p) in
/-- A many-sorted signature of semantic operations on presented objects of `RT(B, A)`, with literal
carriers and their specified presentations. -/
structure SemanticSignature (I : Type) (R : Type (max u v)) extends TreeSignature I R where
  /-- The semantic sorts. -/
  X : Srt → RealizabilityObject.{u, max u v} p
  /-- The semantic operations. -/
  C : ∀ r, ctx X (dom r) ⟶ X (cod r)
  /-- The carrier of names of a sort. -/
  V : Srt → Type (max u v)
  /-- The naming map of a sort. -/
  namedV : ∀ s, Named p (V s)
  /-- The presentation of a sort. -/
  q : ∀ s, Names.{u, v} p (V s) ⟶ X s
  regular : ∀ s, IsRegularEpi (q s)
  /-- The carrier of a literal family. -/
  P : I → Type (max u v)
  /-- The naming map of a literal family. -/
  namedP : ∀ i, Named p (P i)
  /-- The specified presentation of a literal family. -/
  l : ∀ i, Names.{u, v} p (P i) ⟶ X (litSort i)

attribute [instance] SemanticSignature.namedV SemanticSignature.regular SemanticSignature.namedP

variable {I : Type} {R : Type (max u v)} (𝒮 : SemanticSignature.{u, v} p I R)

/-- The interpretation of a tuple of names. -/
def SemanticSignature.qEnv (Γ : List 𝒮.Srt) : Names.{u, v} p (Env 𝒮.V Γ) ⟶ ctx 𝒮.X Γ :=
  envComparison 𝒮.V Γ ≫ ctxMap 𝒮.q Γ

instance (Γ : List 𝒮.Srt) : IsRegularEpi (𝒮.qEnv Γ) := by
  have := isRegularEpi_ctxMap 𝒮.q 𝒮.regular Γ
  exact isRegularEpi_comp (envComparison 𝒮.V Γ) (ctxMap 𝒮.q Γ)

variable [Named p I] [Named p R]

/-- Implementations of the operations and literals on names, with trackers uniform in the rules. -/
structure Implementation where
  /-- The operations on names. -/
  op : ∀ r, Env 𝒮.V (𝒮.dom r) → 𝒮.V (𝒮.cod r)
  /-- The literals on names. -/
  lit : ∀ i, 𝒮.P i → 𝒮.V (𝒮.litSort i)
  rule_mem : ∀ r : R, name p r ∈ p.permitted
  index_mem : ∀ i : I, name p i ∈ p.permitted
  op_tracked : ∀ r, Tracked p (op r)
  lit_tracked : ∀ i, Tracked p (lit i)
  tracked : TrackedModel p (G := 𝒮.toTreeSignature) (P := 𝒮.P) ⟨𝒮.V, op, lit⟩
  op_square : ∀ r, mapNames.{u, v} (op r) (op_tracked r) ≫ 𝒮.q _ = 𝒮.qEnv _ ≫ 𝒮.C r
  lit_square : ∀ i, mapNames.{u, v} (lit i) (lit_tracked i) ≫ 𝒮.q _ = 𝒮.l i

variable {𝒮}

/-- The model on names. -/
abbrev Implementation.model (U : Implementation 𝒮) : TreeModel 𝒮.toTreeSignature 𝒮.P :=
  ⟨𝒮.V, U.op, U.lit⟩

/-- A comparison of two implementations by equality proof names. `K s` presents the kernel pair of
`q_s`, and the operations lift to names of equalities, uniformly in the rules. -/
structure Comparison (U U' : Implementation 𝒮) where
  /-- Names of equalities. -/
  K : 𝒮.Srt → Type (max u v)
  namedK : ∀ s, Named p (K s)
  /-- The left endpoint. -/
  left : ∀ s, K s → 𝒮.V s
  /-- The right endpoint. -/
  right : ∀ s, K s → 𝒮.V s
  left_tracked : ∀ s, Tracked p (left s)
  right_tracked : ∀ s, Tracked p (right s)
  /-- The cover of the kernel pair. -/
  cover : ∀ s, Names.{u, v} p (K s) ⟶ pullback (𝒮.q s) (𝒮.q s)
  cover_regular : ∀ s, IsRegularEpi (cover s)
  cover_fst : ∀ s, cover s ≫ pullback.fst _ _ = mapNames.{u, v} (left s) (left_tracked s)
  cover_snd : ∀ s, cover s ≫ pullback.snd _ _ = mapNames.{u, v} (right s) (right_tracked s)
  /-- The operations on names of equalities. -/
  opK : ∀ r, Env K (𝒮.dom r) → K (𝒮.cod r)
  /-- The literals on names of equalities. -/
  litK : ∀ i, 𝒮.P i → K (𝒮.litSort i)
  trackedK : TrackedModel p (G := 𝒮.toTreeSignature) (P := 𝒮.P) ⟨K, opK, litK⟩
  left_op : ∀ r x, left _ (opK r x) = U.op r (Env.map left _ x)
  right_op : ∀ r x, right _ (opK r x) = U'.op r (Env.map right _ x)
  left_lit : ∀ i x, left _ (litK i x) = U.lit i x
  right_lit : ∀ i x, right _ (litK i x) = U'.lit i x

attribute [instance] Comparison.namedK Comparison.cover_regular

/-- The model on names of equalities. -/
abbrev Comparison.model {U U' : Implementation 𝒮} (c : Comparison U U') :
    TreeModel 𝒮.toTreeSignature 𝒮.P := ⟨c.K, c.opK, c.litK⟩

/-! ### Every finite fragment is implemented -/

variable (p) in
/-- A family of rules whose indices are permitted and select permitted codes, as a finite family
does. -/
class Selectable (R : Type*) [Named p R] : Prop where
  mem : ∀ r : R, name p r ∈ p.permitted
  select : ∀ c : R → A, (∀ r, c r ∈ p.permitted) →
    ∃ t ∈ p.permitted, ∀ r a, p.app t (p.pair (name p r) a) = p.app (c r) a

instance selectable_fin (n : ℕ) : Selectable p (Fin n) :=
  ⟨fun i => numeral_mem p i, fun c hc => exists_finiteCase c hc⟩

instance selectable_ulift {R : Type*} [Named p R] [h : Selectable p R] :
    Selectable p (ULift R) :=
  ⟨fun r => h.mem r.down, fun c hc => by
    obtain ⟨t, ht, k⟩ := h.select (fun r => c ⟨r⟩) fun r => hc _
    exact ⟨t, ht, fun r a => k r.down a⟩⟩

theorem trackedModel_of_selectable {G : TreeSignature I R} {P : I → Type (max u v)}
    [∀ i, Named p (P i)] [hR : Selectable p R] [hI : Selectable p I]
    (M : TreeModel.{max u v, max u v, max u v} G P) [∀ s, Named p (M.V s)]
    (ho : ∀ r, Tracked p (M.op r)) (hl : ∀ i, Tracked p (M.lit i)) : TrackedModel p M := by
  choose c hc ec using ho
  choose d hd ed using hl
  obtain ⟨t, ht, k⟩ := hR.select c hc
  obtain ⟨t', ht', k'⟩ := hI.select d hd
  exact ⟨⟨t, ht, fun r x => (k r _).trans (ec r x)⟩, ⟨t', ht', fun i x => (k' i _).trans (ed i x)⟩⟩

/-- A partitioned assembly is presented by its naming map. -/
def namesIso (V : Assembly.{u, max u v} p) [Assembly.IsPartitioned V] :
    letI := namedOf V
    Names.{u, v} p V.Carrier ≅ Assembly.quotientObject V :=
  letI := namedOf V
  Assembly.embedding.mapIso
    { hom := { toFun := id
               tracked := ⟨p.identity, RelativePCA.identity_mem, fun a x h =>
                ⟨a, by simp, by rw [show a = _ from h]; exact Assembly.realizer_spec V x⟩⟩ }
      inv := { toFun := id
               tracked := ⟨p.identity, RelativePCA.identity_mem, fun a x h =>
                ⟨a, by simp, Assembly.realizer_eq h⟩⟩ }
      hom_inv_id := Assembly.Hom.ext fun _ => rfl
      inv_hom_id := Assembly.Hom.ext fun _ => rfl }

/-- Every object has a presentation by a naming map. -/
theorem exists_names (Y : RealizabilityObject.{u, max u v} p) :
    ∃ (K : Type (max u v)) (_ : Named p K) (c : Names.{u, v} p K ⟶ Y), IsRegularEpi c := by
  obtain ⟨V, _, c, _⟩ := exists_partitioned_cover Y
  exact ⟨V.Carrier, namedOf V, (namesIso V).hom ≫ c, isRegularEpi_comp _ _⟩

/-- **Every finite fragment has implementations with uniform trackers.** -/
theorem nonempty_implementation [hR : Selectable p R] [hI : Selectable p I] :
    Nonempty (Implementation 𝒮) := by
  have ho : ∀ r, ∃ (f : Env 𝒮.V (𝒮.dom r) → 𝒮.V (𝒮.cod r)) (hf : Tracked p f),
      mapNames.{u, v} f hf ≫ 𝒮.q _ = 𝒮.qEnv _ ≫ 𝒮.C r := fun r => by
    obtain ⟨w, hw⟩ := names_projective (𝒮.q (𝒮.cod r)) (𝒮.qEnv _ ≫ 𝒮.C r)
    obtain ⟨f, hf, rfl⟩ := exists_mapNames w
    exact ⟨f, hf, hw⟩
  have hl : ∀ i, ∃ (f : 𝒮.P i → 𝒮.V (𝒮.litSort i)) (hf : Tracked p f),
      mapNames.{u, v} f hf ≫ 𝒮.q _ = 𝒮.l i := fun i => by
    obtain ⟨w, hw⟩ := names_projective (𝒮.q (𝒮.litSort i)) (𝒮.l i)
    obtain ⟨f, hf, rfl⟩ := exists_mapNames w
    exact ⟨f, hf, hw⟩
  choose f hf ef using ho
  choose g hg eg using hl
  exact ⟨⟨f, g, hR.mem, hI.mem, hf, hg, trackedModel_of_selectable ⟨𝒮.V, f, g⟩ hf hg, ef,
    eg⟩⟩

/-- **Any two implementations of a finite fragment are comparable** by tracked equality names. -/
theorem nonempty_comparison [Selectable p R] [Selectable p I]
    (U U' : Implementation 𝒮) : Nonempty (Comparison U U') := by
  choose K nK c hc using fun s => exists_names.{u, v} (pullback (𝒮.q s) (𝒮.q s))
  choose l hl el using fun s => exists_mapNames.{u, v} (c s ≫ pullback.fst (𝒮.q s) (𝒮.q s))
  choose r hr er using fun s => exists_mapNames.{u, v} (c s ≫ pullback.snd (𝒮.q s) (𝒮.q s))
  have hq (s : 𝒮.Srt) : mapNames.{u, v} (l s) (hl s) ≫ 𝒮.q s =
      mapNames.{u, v} (r s) (hr s) ≫ 𝒮.q s := by
    rw [el, er, Category.assoc, Category.assoc, pullback.condition]
  have hctx (Γ : List 𝒮.Srt) : mapNames.{u, v} (Env.map l Γ) (tracked_envMap hl Γ) ≫ 𝒮.qEnv Γ =
      mapNames.{u, v} (Env.map r Γ) (tracked_envMap hr Γ) ≫ 𝒮.qEnv Γ := by
    rw [SemanticSignature.qEnv, ← Category.assoc, ← Category.assoc, envMap_comparison hl,
      envMap_comparison hr, Category.assoc, Category.assoc, ← ctxMap_comp, ← ctxMap_comp]
    exact congrArg (fun h => envComparison K Γ ≫ ctxMap h Γ) (funext hq)
  have ho : ∀ ω, ∃ (f : Env K (𝒮.dom ω) → K (𝒮.cod ω)), Tracked p f ∧
      (∀ x, l _ (f x) = U.op ω (Env.map l _ x)) ∧ ∀ x, r _ (f x) = U'.op ω (Env.map r _ x) := by
    intro ω
    obtain ⟨w, hw⟩ := names_projective (c (𝒮.cod ω)) (pullback.lift
      (mapNames.{u, v} (Env.map l _) (tracked_envMap hl _) ≫ mapNames.{u, v} _ (U.op_tracked ω))
      (mapNames.{u, v} (Env.map r _) (tracked_envMap hr _) ≫ mapNames.{u, v} _ (U'.op_tracked ω))
      (by rw [Category.assoc, Category.assoc, U.op_square, U'.op_square, ← Category.assoc, hctx,
        Category.assoc]))
    obtain ⟨f, hf, rfl⟩ := exists_mapNames w
    refine ⟨f, hf, mapNames_injective (hf := (hl _).comp hf) (hg := (U.op_tracked ω).comp
      (tracked_envMap hl _)) ?_, mapNames_injective (hf := (hr _).comp hf)
        (hg := (U'.op_tracked ω).comp (tracked_envMap hr _)) ?_⟩
    · rw [← mapNames_comp hf (hl _), ← mapNames_comp (tracked_envMap hl _) (U.op_tracked ω), el,
        ← Category.assoc, hw, pullback.lift_fst]
    · rw [← mapNames_comp hf (hr _), ← mapNames_comp (tracked_envMap hr _) (U'.op_tracked ω), er,
        ← Category.assoc, hw, pullback.lift_snd]
  have hli : ∀ i, ∃ (f : 𝒮.P i → K (𝒮.litSort i)), Tracked p f ∧
      (∀ x, l _ (f x) = U.lit i x) ∧ ∀ x, r _ (f x) = U'.lit i x := by
    intro i
    obtain ⟨w, hw⟩ := names_projective (c (𝒮.litSort i)) (pullback.lift
      (mapNames.{u, v} _ (U.lit_tracked i)) (mapNames.{u, v} _ (U'.lit_tracked i))
      (by rw [U.lit_square, U'.lit_square]))
    obtain ⟨f, hf, rfl⟩ := exists_mapNames w
    refine ⟨f, hf, mapNames_injective (hf := (hl _).comp hf) (hg := U.lit_tracked i) ?_,
      mapNames_injective (hf := (hr _).comp hf) (hg := U'.lit_tracked i) ?_⟩
    · rw [← mapNames_comp hf (hl _), el, ← Category.assoc, hw, pullback.lift_fst]
    · rw [← mapNames_comp hf (hr _), er, ← Category.assoc, hw, pullback.lift_snd]
  choose f hf f₁ f₂ using ho
  choose g hg g₁ g₂ using hli
  exact ⟨⟨K, nK, l, r, hl, hr, c, hc, fun s => (el s).symm, fun s => (er s).symm, f, g,
    trackedModel_of_selectable ⟨K, f, g⟩ hf hg, f₁, f₂, g₁, g₂⟩⟩

/-! ## The interpretation arrow -/

variable (𝒮) in
/-- Derivations over a semantic signature. -/
abbrev Der (Γ : List 𝒮.Srt) (s : 𝒮.Srt) : Type (max u v) := Deriv 𝒮.toTreeSignature 𝒮.P Γ s

variable (𝒮) in
/-- Tuples of derivations over a semantic signature. -/
abbrev Ders (Γ ss : List 𝒮.Srt) : Type (max u v) := Derivs 𝒮.toTreeSignature 𝒮.P Γ ss

section Interpretation

variable {Γ Δ : List 𝒮.Srt} {T T' : RealizabilityObject.{u, max u v} p}

theorem tracked_eval {M : TreeModel.{max u v, max u v, max u v} 𝒮.toTreeSignature 𝒮.P}
    [∀ s, Named p (M.V s)] (h : TrackedModel p M) (s : 𝒮.Srt) :
    Tracked p (fun z : Env M.V Γ × Der 𝒮 Γ s => M.eval z.2 z.1) := by
  obtain ⟨e, he, k⟩ := exists_evalCode h
  exact ⟨e, he, fun z => k z.2 z.1⟩

/-- Evaluation on names. -/
def Implementation.evalNames (U : Implementation 𝒮) (Γ : List 𝒮.Srt) (s : 𝒮.Srt) :
    Names.{u, v} p (Env 𝒮.V Γ × Der 𝒮 Γ s) ⟶ Names.{u, v} p (𝒮.V s) :=
  mapNames.{u, v} (fun z => U.model.eval z.2 z.1) (tracked_eval U.tracked s)

omit [Named p I] [Named p R] in
/-- A tuple of semantic values is locally the interpretation of a tuple of names. -/
theorem eq_of_names (γ : T ⟶ ctx 𝒮.X Γ) {Y : RealizabilityObject.{u, max u v} p} {f g : T ⟶ Y}
    (h : ∀ ⦃S : RealizabilityObject.{u, max u v} p⦄ (e : S ⟶ T)
      (ρ : S ⟶ Names.{u, v} p (Env 𝒮.V Γ)), e ≫ γ = ρ ≫ 𝒮.qEnv Γ → e ≫ f = e ≫ g) : f = g :=
  (cancel_epi (pullback.fst γ (𝒮.qEnv Γ))).mp (h _ _ pullback.condition)

/-- Implementations compared by equality names give the same values on names of equal tuples. -/
theorem eval_eq_of_comparison {U U' : Implementation 𝒮} (c : Comparison U U') {s : 𝒮.Srt}
    (ρ ρ' : T ⟶ Names.{u, v} p (Env 𝒮.V Γ)) (d : T ⟶ Names.{u, v} p (Der 𝒮 Γ s))
    (h : ρ ≫ 𝒮.qEnv Γ = ρ' ≫ 𝒮.qEnv Γ) :
    namePair ρ d ≫ U.evalNames Γ s ≫ 𝒮.q s = namePair ρ' d ≫ U'.evalNames Γ s ≫ 𝒮.q s := by
  have hv (t : 𝒮.Srt) (v : Var Γ t) : (ρ ≫ envComparison 𝒮.V Γ ≫ v.proj) ≫ 𝒮.q t =
      (ρ' ≫ envComparison 𝒮.V Γ ≫ v.proj) ≫ 𝒮.q t := by
    have k := congrArg (· ≫ v.proj) h
    simpa only [SemanticSignature.qEnv, Category.assoc, ctxMap_proj] using k
  let t : T ⟶ ctx (fun s => pullback (𝒮.q s) (𝒮.q s)) Γ :=
    tuple Γ fun s v => pullback.lift _ _ (hv s v)
  have := isRegularEpi_ctxMap c.cover c.cover_regular Γ
  let e := pullback.fst t (ctxMap c.cover Γ)
  let w₀ := pullback.snd t (ctxMap c.cover Γ)
  let w := w₀ ≫ inv (envComparison.{u, v} (p := p) c.K Γ)
  have hw : e ≫ t = w₀ ≫ ctxMap c.cover Γ := pullback.condition
  have hw' : w ≫ envComparison c.K Γ = w₀ := by
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  have kl : w ≫ mapNames.{u, v} (Env.map c.left Γ) (tracked_envMap c.left_tracked Γ) = e ≫ ρ := by
    rw [← cancel_mono (envComparison 𝒮.V Γ), Category.assoc, envMap_comparison c.left_tracked,
      ← Category.assoc, hw']
    refine ctx_hom_ext fun s v => ?_
    have k := congrArg (· ≫ v.proj ≫ pullback.fst _ _) hw
    simp only [t, Category.assoc, ctxMap_proj_assoc, tuple_proj_assoc, pullback.lift_fst] at k
    rw [Category.assoc, ctxMap_proj, ← c.cover_fst, ← k, Category.assoc, Category.assoc]
  have kr : w ≫ mapNames.{u, v} (Env.map c.right Γ) (tracked_envMap c.right_tracked Γ) =
      e ≫ ρ' := by
    rw [← cancel_mono (envComparison 𝒮.V Γ), Category.assoc, envMap_comparison c.right_tracked,
      ← Category.assoc, hw']
    refine ctx_hom_ext fun s v => ?_
    have k := congrArg (· ≫ v.proj ≫ pullback.snd _ _) hw
    simp only [t, Category.assoc, ctxMap_proj_assoc, tuple_proj_assoc, pullback.lift_snd] at k
    rw [Category.assoc, ctxMap_proj, ← c.cover_snd, ← k, Category.assoc, Category.assoc]
  have tK : Tracked p (fun z : Env c.K Γ × Der 𝒮 Γ s => c.model.eval z.2 z.1) :=
    tracked_eval (M := c.model) c.trackedK s
  let hl : c.model.Hom U.model := ⟨c.left, c.left_op, c.left_lit⟩
  let hr : c.model.Hom U'.model := ⟨c.right, c.right_op, c.right_lit⟩
  refine (cancel_epi e).mp ?_
  have el : e ≫ namePair ρ d ≫ U.evalNames Γ s =
      namePair w (e ≫ d) ≫ mapNames.{u, v} _ tK ≫
        mapNames.{u, v} (c.left s) (c.left_tracked s) := by
    rw [← Category.assoc, comp_namePair, ← kl, namePair_mapLeft, Category.assoc,
      Implementation.evalNames, mapNames_comp, mapNames_comp]
    exact congrArg _ (mapNames_congr.{u, v} _ _ fun z : Env c.K Γ × Der 𝒮 Γ s =>
      (hl.map_eval z.1 z.2).symm)
  have er : e ≫ namePair ρ' d ≫ U'.evalNames Γ s =
      namePair w (e ≫ d) ≫ mapNames.{u, v} _ tK ≫
        mapNames.{u, v} (c.right s) (c.right_tracked s) := by
    rw [← Category.assoc, comp_namePair, ← kr, namePair_mapLeft, Category.assoc,
      Implementation.evalNames, mapNames_comp, mapNames_comp]
    exact congrArg _ (mapNames_congr.{u, v} _ _ fun z : Env c.K Γ × Der 𝒮 Γ s =>
      (hr.map_eval z.1 z.2).symm)
  have k₁ := congrArg (· ≫ 𝒮.q s) el
  have k₂ := congrArg (· ≫ 𝒮.q s) er
  simp only [Category.assoc] at k₁ k₂
  rw [k₁, k₂, ← c.cover_fst, ← c.cover_snd, Category.assoc, Category.assoc, pullback.condition]

/-- The value of a derivation, on names of its arguments. -/
def Implementation.valueOn (U : Implementation 𝒮) (Γ : List 𝒮.Srt) (s : 𝒮.Srt) :
    Names.{u, v} p (Env 𝒮.V Γ) ⊗ Names.{u, v} p (Der 𝒮 Γ s) ⟶ 𝒮.X s :=
  inv (prodComparison _ _) ≫ U.evalNames Γ s ≫ 𝒮.q s

theorem Implementation.lift_valueOn (U : Implementation 𝒮) {s : 𝒮.Srt}
    (ρ : T ⟶ Names.{u, v} p (Env 𝒮.V Γ)) (d : T ⟶ Names.{u, v} p (Der 𝒮 Γ s)) :
    lift ρ d ≫ U.valueOn Γ s = namePair ρ d ≫ U.evalNames Γ s ≫ 𝒮.q s := by
  rw [Implementation.valueOn, namePair, Category.assoc]

variable [Selectable p R] [Selectable p I]

/-- The value respects denotation: it does not depend on the names of the arguments. -/
theorem Implementation.valueOn_respects (U : Implementation 𝒮) (Γ : List 𝒮.Srt) (s : 𝒮.Srt) :
    Descent.Respects (𝒮.qEnv Γ) (U.valueOn Γ s) := fun T ρ ρ' d h => by
  obtain ⟨c⟩ := nonempty_comparison U U
  rw [U.lift_valueOn, U.lift_valueOn]
  exact eval_eq_of_comparison c ρ ρ' d h

variable (𝒮) in
/-- **Interpretation of well-typed finite trees**: the arrow `⟦Γ⟧ × Der(Γ, s) → X_s`. -/
def interpretation (Γ : List 𝒮.Srt) (s : 𝒮.Srt) :
    ctx 𝒮.X Γ ⊗ Names.{u, v} p (Der 𝒮 Γ s) ⟶ 𝒮.X s :=
  Descent.descend (𝒮.qEnv Γ) _ ((Classical.choice
    (nonempty_implementation (𝒮 := 𝒮))).valueOn_respects Γ s)

/-- **The interpretation is computed on names by the evaluation code of any implementation.** -/
theorem lift_interpretation (U : Implementation 𝒮) {s : 𝒮.Srt}
    (ρ : T ⟶ Names.{u, v} p (Env 𝒮.V Γ)) (d : T ⟶ Names.{u, v} p (Der 𝒮 Γ s)) :
    lift (ρ ≫ 𝒮.qEnv Γ) d ≫ interpretation 𝒮 Γ s =
      namePair ρ d ≫ U.evalNames Γ s ≫ 𝒮.q s := by
  obtain ⟨c⟩ := nonempty_comparison (Classical.choice (nonempty_implementation (𝒮 := 𝒮))) U
  rw [interpretation, Descent.lift_descend, Implementation.lift_valueOn]
  exact eval_eq_of_comparison c ρ ρ d rfl

/-- The interpretation is the only arrow with these values. -/
theorem interpretation_unique (U : Implementation 𝒮) {s : 𝒮.Srt}
    (f : ctx 𝒮.X Γ ⊗ Names.{u, v} p (Der 𝒮 Γ s) ⟶ 𝒮.X s)
    (h : 𝒮.qEnv Γ ▷ _ ≫ f = U.valueOn Γ s) : f = interpretation 𝒮 Γ s := by
  refine (cancel_epi (𝒮.qEnv Γ ▷ Names.{u, v} p (Der 𝒮 Γ s))).mp (h.trans ?_)
  have k := lift_interpretation U (fst _ (Names.{u, v} p (Der 𝒮 Γ s))) (snd _ _)
  rw [← U.lift_valueOn, lift_fst_snd, Category.id_comp] at k
  rw [← k]
  congr 1
  apply CartesianMonoidalCategory.hom_ext <;> simp

variable (𝒮) in
/-- The interpretation of a tuple of derivations. -/
def interpretations (Γ ss : List 𝒮.Srt) :
    ctx 𝒮.X Γ ⊗ Names.{u, v} p (Ders 𝒮 Γ ss) ⟶ ctx 𝒮.X ss :=
  tuple ss fun s v => ctx 𝒮.X Γ ◁ mapNames.{u, v} (fun ds : Ders 𝒮 Γ ss => Derivs.get v ds)
    (tracked_getDeriv v) ≫ interpretation 𝒮 Γ s

theorem lift_interpretations_proj {ss : List 𝒮.Srt} {s : 𝒮.Srt} (v : Var ss s)
    (γ : T ⟶ ctx 𝒮.X Γ) (ds : T ⟶ Names.{u, v} p (Ders 𝒮 Γ ss)) :
    lift γ ds ≫ interpretations 𝒮 Γ ss ≫ v.proj =
      lift γ (ds ≫ mapNames.{u, v} (fun ds : Ders 𝒮 Γ ss => Derivs.get v ds)
        (tracked_getDeriv v)) ≫ interpretation 𝒮 Γ s := by
  rw [interpretations, tuple_proj, ← Category.assoc, lift_whiskerLeft]

/-- Evaluation of tuples on names. -/
def Implementation.evalsNames (U : Implementation 𝒮) (Γ ss : List 𝒮.Srt) :
    Names.{u, v} p (Env 𝒮.V Γ × Ders 𝒮 Γ ss) ⟶ Names.{u, v} p (Env 𝒮.V ss) :=
  mapNames.{u, v} (fun z => U.model.evals z.2 z.1)
    (tracked_evals_of (M := U.model) (fun s => tracked_eval U.tracked s) ss)

theorem lift_interpretations (U : Implementation 𝒮) {ss : List 𝒮.Srt}
    (ρ : T ⟶ Names.{u, v} p (Env 𝒮.V Γ)) (ds : T ⟶ Names.{u, v} p (Ders 𝒮 Γ ss)) :
    lift (ρ ≫ 𝒮.qEnv Γ) ds ≫ interpretations 𝒮 Γ ss =
      namePair ρ ds ≫ U.evalsNames Γ ss ≫ 𝒮.qEnv ss := by
  refine ctx_hom_ext fun s v => ?_
  rw [Category.assoc, lift_interpretations_proj, lift_interpretation U, namePair_mapRight,
    SemanticSignature.qEnv, Category.assoc, Category.assoc, Category.assoc, Category.assoc,
    ctxMap_proj, envComparison_proj_assoc, Implementation.evalNames, Implementation.evalsNames,
    ← Category.assoc (mapNames.{u, v} _ _), ← Category.assoc (mapNames.{u, v} _ _), mapNames_comp,
    mapNames_comp]
  exact congrArg (fun f => namePair ρ ds ≫ f ≫ 𝒮.q s) (mapNames_congr.{u, v} _ _
    fun z : Env 𝒮.V Γ × Ders 𝒮 Γ ss => U.model.eval_get z.1 v z.2)

/-! ### The recursion equations -/

/-- A variable denotes its value. -/
theorem interpretation_var {s : 𝒮.Srt} (v : Var Γ s) (γ : T ⟶ ctx 𝒮.X Γ) :
    lift γ (namePoint (Deriv.var v : Der 𝒮 Γ s) (name_var_mem v) T) ≫ interpretation 𝒮 Γ s =
      γ ≫ v.proj := by
  obtain ⟨U⟩ := nonempty_implementation (𝒮 := 𝒮)
  refine eq_of_names γ fun S e ρ h => ?_
  have k : (e ≫ γ) ≫ v.proj = namePair ρ ρ ≫ mapNames.{u, v} (fun z : Env 𝒮.V Γ × Env 𝒮.V Γ =>
      Env.get v z.1) ((tracked_get 𝒮.V v).comp Tracked.fst) ≫ 𝒮.q s := by
    rw [h, SemanticSignature.qEnv, Category.assoc, Category.assoc, ctxMap_proj,
      envComparison_proj_assoc, ← mapNames_comp Tracked.fst (tracked_get 𝒮.V v), Category.assoc,
      namePair_fst_assoc]
  rw [← Category.assoc, comp_lift, ← Category.assoc, k, h, comp_namePoint,
    ← mapNames_const _ (name_var_mem v) ρ, lift_interpretation U, namePair_mapRight,
    Category.assoc, Implementation.evalNames, ← Category.assoc (mapNames.{u, v} _ _),
    mapNames_comp]
  exact congrArg (fun f => namePair ρ ρ ≫ f ≫ 𝒮.q s) (mapNames_congr.{u, v} _ _
    fun z : Env 𝒮.V Γ × Env 𝒮.V Γ => by rw [TreeModel.eval])

/-- A literal denotes its value under the specified presentation. -/
theorem interpretation_lit (i : I) (γ : T ⟶ ctx 𝒮.X Γ) (x : T ⟶ Names.{u, v} p (𝒮.P i)) :
    lift γ (x ≫ mapNames.{u, v} (fun x : 𝒮.P i => (Deriv.lit i x : Der 𝒮 Γ (𝒮.litSort i)))
      (tracked_derivLit i (Selectable.mem i))) ≫ interpretation 𝒮 Γ _ = x ≫ 𝒮.l i := by
  obtain ⟨U⟩ := nonempty_implementation (𝒮 := 𝒮)
  refine eq_of_names γ fun S e ρ h => ?_
  have k : e ≫ x ≫ 𝒮.l i = namePair ρ (e ≫ x) ≫ mapNames.{u, v} (fun z : Env 𝒮.V Γ × 𝒮.P i =>
      U.lit i z.2) ((U.lit_tracked i).comp Tracked.snd) ≫ 𝒮.q _ := by
    rw [← U.lit_square, ← mapNames_comp Tracked.snd (U.lit_tracked i), Category.assoc,
      namePair_snd_assoc, Category.assoc]
  rw [k, ← Category.assoc, comp_lift, h, ← Category.assoc e, lift_interpretation U,
    namePair_mapRight, Category.assoc, Implementation.evalNames,
    ← Category.assoc (mapNames.{u, v} _ _), mapNames_comp]
  exact congrArg (fun f => namePair ρ (e ≫ x) ≫ f ≫ 𝒮.q _) (mapNames_congr.{u, v} _ _
    fun z : Env 𝒮.V Γ × 𝒮.P i => by rw [TreeModel.eval])

/-- **A compound tree denotes the semantic operation at the values of its children.** -/
theorem interpretation_node (r : R) (γ : T ⟶ ctx 𝒮.X Γ)
    (ds : T ⟶ Names.{u, v} p (Ders 𝒮 Γ (𝒮.dom r))) :
    lift γ (ds ≫ mapNames.{u, v} (fun ds : Ders 𝒮 Γ (𝒮.dom r) => Deriv.node r ds)
      (tracked_derivNode r (Selectable.mem r))) ≫ interpretation 𝒮 Γ _ =
        lift γ ds ≫ interpretations 𝒮 Γ (𝒮.dom r) ≫ 𝒮.C r := by
  obtain ⟨U⟩ := nonempty_implementation (𝒮 := 𝒮)
  refine eq_of_names γ fun S e ρ h => ?_
  have k : e ≫ lift γ ds ≫ interpretations 𝒮 Γ (𝒮.dom r) ≫ 𝒮.C r = namePair ρ (e ≫ ds) ≫
      mapNames.{u, v} (fun z : Env 𝒮.V Γ × Ders 𝒮 Γ (𝒮.dom r) =>
        U.op r (U.model.evals z.2 z.1)) ((U.op_tracked r).comp (tracked_evals_of (M := U.model)
          (fun s => tracked_eval U.tracked s) _)) ≫ 𝒮.q _ := by
    rw [← Category.assoc, comp_lift, h, ← Category.assoc, lift_interpretations U, Category.assoc,
      Category.assoc, ← U.op_square, Implementation.evalsNames,
      ← Category.assoc (mapNames.{u, v} _ _), mapNames_comp]
  rw [k, ← Category.assoc, comp_lift, h, ← Category.assoc e, lift_interpretation U,
    namePair_mapRight, Category.assoc, Implementation.evalNames,
    ← Category.assoc (mapNames.{u, v} _ _), mapNames_comp]
  exact congrArg (fun f => namePair ρ (e ≫ ds) ≫ f ≫ 𝒮.q _) (mapNames_congr.{u, v} _ _
    fun z : Env 𝒮.V Γ × Ders 𝒮 Γ (𝒮.dom r) => by rw [TreeModel.eval])

/-- **The substitution equation after interpretation**, at every stage. -/
theorem interpretation_subst {s : 𝒮.Srt} (δ : T ⟶ ctx 𝒮.X Δ)
    (σ : T ⟶ Names.{u, v} p (Ders 𝒮 Δ Γ)) (d : T ⟶ Names.{u, v} p (Der 𝒮 Γ s)) :
    lift δ (namePair σ d ≫ mapNames.{u, v} (fun z : Ders 𝒮 Δ Γ × Der 𝒮 Γ s =>
      Deriv.subst z.1 z.2) tracked_substDeriv) ≫ interpretation 𝒮 Δ s =
        lift (lift δ σ ≫ interpretations 𝒮 Δ Γ) d ≫ interpretation 𝒮 Γ s := by
  obtain ⟨U⟩ := nonempty_implementation (𝒮 := 𝒮)
  refine eq_of_names δ fun S e ρ h => ?_
  have ha : namePair ρ (namePair (e ≫ σ) (e ≫ d)) ≫ mapNames.{u, v}
      (fun z : Env 𝒮.V Δ × (Ders 𝒮 Δ Γ × Der 𝒮 Γ s) => (U.model.evals z.2.1 z.1, z.2.2))
        ((Tracked.comp (g := fun z : Env 𝒮.V Δ × Ders 𝒮 Δ Γ => U.model.evals z.2 z.1)
          (tracked_evals_of (M := U.model) (fun s => tracked_eval U.tracked s) _)
            (f := fun z : Env 𝒮.V Δ × (Ders 𝒮 Δ Γ × Der 𝒮 Γ s) => (z.1, z.2.1))
              (Tracked.fst.pair (Tracked.fst.comp Tracked.snd))).pair
                (Tracked.snd.comp Tracked.snd)) =
      namePair (namePair ρ (e ≫ σ) ≫ U.evalsNames Δ Γ) (e ≫ d) := by
    have h₁ : namePair ρ (namePair (e ≫ σ) (e ≫ d)) ≫ mapNames.{u, v}
        (fun z : Env 𝒮.V Δ × (Ders 𝒮 Δ Γ × Der 𝒮 Γ s) => (z.1, z.2.1))
          (Tracked.fst.pair (Tracked.fst.comp Tracked.snd)) = namePair ρ (e ≫ σ) := by
      rw [← namePair_mapRight _ _ Tracked.fst, namePair_fst]
    apply namePair_ext
    · rw [namePair_fst, ← h₁, Category.assoc, Category.assoc, Implementation.evalsNames,
        mapNames_comp, mapNames_comp]
    · rw [namePair_snd, Category.assoc, mapNames_comp,
        ← mapNames_comp (f := fun z : Env 𝒮.V Δ × (Ders 𝒮 Δ Γ × Der 𝒮 Γ s) => z.2)
          (g := fun z : Ders 𝒮 Δ Γ × Der 𝒮 Γ s => z.2) Tracked.snd Tracked.snd,
        namePair_snd_assoc, namePair_snd]
  have k : e ≫ lift (lift δ σ ≫ interpretations 𝒮 Δ Γ) d ≫ interpretation 𝒮 Γ s =
      namePair ρ (namePair (e ≫ σ) (e ≫ d)) ≫ mapNames.{u, v}
        (fun z : Env 𝒮.V Δ × (Ders 𝒮 Δ Γ × Der 𝒮 Γ s) =>
          U.model.eval z.2.2 (U.model.evals z.2.1 z.1)) (Tracked.comp
            (g := fun z : Env 𝒮.V Γ × Der 𝒮 Γ s => U.model.eval z.2 z.1)
              (tracked_eval U.tracked s)
            (f := fun z : Env 𝒮.V Δ × (Ders 𝒮 Δ Γ × Der 𝒮 Γ s) =>
              (U.model.evals z.2.1 z.1, z.2.2)) ((Tracked.comp
                (g := fun z : Env 𝒮.V Δ × Ders 𝒮 Δ Γ => U.model.evals z.2 z.1)
                (tracked_evals_of (M := U.model) (fun s => tracked_eval U.tracked s) _)
                  (f := fun z : Env 𝒮.V Δ × (Ders 𝒮 Δ Γ × Der 𝒮 Γ s) => (z.1, z.2.1))
                    (Tracked.fst.pair (Tracked.fst.comp Tracked.snd))).pair
                      (Tracked.snd.comp Tracked.snd))) ≫ 𝒮.q s := by
    rw [← Category.assoc, comp_lift, ← Category.assoc, comp_lift, h, lift_interpretations U,
      ← Category.assoc (namePair ρ (e ≫ σ)), lift_interpretation U, ← ha, Category.assoc,
      Implementation.evalNames, ← Category.assoc (mapNames.{u, v} _ _), mapNames_comp]
  rw [k, ← Category.assoc, comp_lift, h, ← Category.assoc e, comp_namePair,
    lift_interpretation U, namePair_mapRight, Category.assoc, Implementation.evalNames,
    ← Category.assoc (mapNames.{u, v} _ _), mapNames_comp]
  exact congrArg (fun f => namePair ρ (namePair (e ≫ σ) (e ≫ d)) ≫ f ≫ 𝒮.q _)
    (mapNames_congr.{u, v} _ _ fun z : Env 𝒮.V Δ × (Ders 𝒮 Δ Γ × Der 𝒮 Γ s) =>
      U.model.eval_subst z.2.1 z.1 z.2.2)

omit [Named p I] [Named p R] [Selectable p R] [Selectable p I] in
theorem qEnv_rest (t : 𝒮.Srt) : 𝒮.qEnv (t :: Γ) ≫ fst (ctx 𝒮.X Γ) (𝒮.X t) =
    mapNames.{u, v} (fun ρ : Env 𝒮.V (t :: Γ) => (ρ.1 : Env 𝒮.V Γ)) (tracked_rest 𝒮.V) ≫
      𝒮.qEnv Γ := by
  refine ctx_hom_ext fun s v => ?_
  have h : fst (ctx 𝒮.X Γ) (𝒮.X t) ≫ v.proj = (Var.succ v : Var (t :: Γ) s).proj := rfl
  rw [Category.assoc, h, SemanticSignature.qEnv, SemanticSignature.qEnv, Category.assoc,
    Category.assoc, Category.assoc, ctxMap_proj, ctxMap_proj, envComparison_proj_assoc,
    envComparison_proj_assoc, ← Category.assoc (mapNames.{u, v} _ _), mapNames_comp]
  rfl

/-- **The shift equation after interpretation**: a weakened derivation ignores the new variable. -/
theorem interpretation_weaken (t : 𝒮.Srt) {s : 𝒮.Srt} (γ : T ⟶ ctx 𝒮.X Γ) (x : T ⟶ 𝒮.X t)
    (d : T ⟶ Names.{u, v} p (Der 𝒮 Γ s)) :
    lift (lift γ x : T ⟶ ctx 𝒮.X (t :: Γ)) (d ≫ mapNames.{u, v} (fun d : Der 𝒮 Γ s => d.weaken t)
      (tracked_weakenDeriv t)) ≫ interpretation 𝒮 (t :: Γ) s =
        lift γ d ≫ interpretation 𝒮 Γ s := by
  obtain ⟨U⟩ := nonempty_implementation (𝒮 := 𝒮)
  refine eq_of_names (Γ := t :: Γ) (lift γ x) fun S e ρ h => ?_
  have hγ : e ≫ γ = (ρ ≫ mapNames.{u, v} (fun ρ : Env 𝒮.V (t :: Γ) => (ρ.1 : Env 𝒮.V Γ))
      (tracked_rest 𝒮.V)) ≫ 𝒮.qEnv Γ := by
    rw [Category.assoc, ← qEnv_rest, ← Category.assoc, ← h, Category.assoc, lift_fst]
  rw [← Category.assoc, comp_lift, h, ← Category.assoc e, lift_interpretation U,
    namePair_mapRight, Category.assoc, Implementation.evalNames,
    ← Category.assoc (mapNames.{u, v} _ _), mapNames_comp, ← Category.assoc e, comp_lift, hγ,
    lift_interpretation U, namePair_mapLeft, Category.assoc, Implementation.evalNames,
    ← Category.assoc (mapNames.{u, v} _ _), mapNames_comp]
  exact congrArg (fun f => namePair ρ (e ≫ d) ≫ f ≫ 𝒮.q _) (mapNames_congr.{u, v} _ _
    fun z : Env 𝒮.V (t :: Γ) × Der 𝒮 Γ s => U.model.eval_weaken t z.1.1 z.1.2 z.2)

end Interpretation

/-! ## The well-typed subcarriers -/

section WellTyped

variable {K : Type (max u v)} [Named p K]
variable {tag : R → K} (ht : Tracked p tag) (Γ : List 𝒮.Srt) (s : 𝒮.Srt)

variable (𝒮) in
/-- The raw tree of a derivation, as an arrow. -/
def rawArrow : Names.{u, v} p (Der 𝒮 Γ s) ⟶ Names.{u, v} p (RawTree 𝒮.P K) :=
  mapNames.{u, v} (fun d : Der 𝒮 Γ s => d.raw tag) (tracked_raw ht)

variable (𝒮) in
/-- **The well-typed subcarrier** of the raw tree object. -/
def wellTyped : Subobject (Names.{u, v} p (RawTree 𝒮.P K)) := imageSubobject (rawArrow 𝒮 ht Γ s)

instance : IsRegularEpi (factorThruImageSubobject (rawArrow 𝒮 ht Γ s)) := by
  unfold factorThruImageSubobject
  infer_instance

/-- **The well-typed subcarrier is presented by proof names**, in the sense of §26.2. The proof
names of well-typedness are the derivations. -/
def wellTypedNames : ProofNames (𝟙 _) (wellTyped 𝒮 ht Γ s) where
  obj := Names.{u, v} p (Der 𝒮 Γ s)
  projective := names_projective
  cover := factorThruImageSubobject (rawArrow 𝒮 ht Γ s) ≫
    Subobject.ofLE _ _ (Subobject.pullback_id _).ge
  isRegularEpi := by
    have : IsIso (Subobject.ofLE (imageSubobject (rawArrow 𝒮 ht Γ s))
        ((Subobject.pullback (𝟙 _)).obj (wellTyped 𝒮 ht Γ s)) (Subobject.pullback_id _).ge) :=
      ⟨Subobject.ofLE _ _ (Subobject.pullback_id _).le, by simp, by simp⟩
    exact isRegularEpi_comp_iso _ _

/-- The endpoint of a derivation is its raw tree. -/
theorem wellTypedNames_endpoint : (wellTypedNames ht Γ s).endpoint = rawArrow 𝒮 ht Γ s := by
  change (factorThruImageSubobject (rawArrow 𝒮 ht Γ s) ≫
    Subobject.ofLE _ _ (Subobject.pullback_id _).ge) ≫
      ((Subobject.pullback (𝟙 _)).obj (wellTyped 𝒮 ht Γ s)).arrow = _
  refine (Category.assoc _ _ _).trans ((congrArg (factorThruImageSubobject _ ≫ ·)
    (Subobject.ofLE_arrow _)).trans ?_)
  exact imageSubobject_arrow_comp _

/-- A tracked family of raw trees lies in the well-typed subcarrier exactly when derivations of its
members are found by a tracker in `B`. No type checker is assumed. -/
theorem factors_wellTyped_iff {X : Type (max u v)} [Named p X] {f : X → RawTree 𝒮.P K}
    (hf : Tracked p f) : (wellTyped 𝒮 ht Γ s).Factors (mapNames.{u, v} f hf) ↔
      ∃ g : X → Der 𝒮 Γ s, Tracked p g ∧ ∀ x, (g x).raw tag = f x := by
  constructor
  · intro h
    obtain ⟨w, hw⟩ := names_projective (factorThruImageSubobject (rawArrow 𝒮 ht Γ s))
      (Subobject.factorThru _ _ h)
    obtain ⟨g, hg, rfl⟩ := exists_mapNames w
    refine ⟨g, hg, mapNames_injective (hf := (tracked_raw ht).comp hg) (hg := hf) ?_⟩
    have k := congrArg (· ≫ (imageSubobject (rawArrow 𝒮 ht Γ s)).arrow) hw
    simp only [Category.assoc, imageSubobject_arrow_comp] at k
    rw [← mapNames_comp hg (tracked_raw ht)]
    exact k.trans (Subobject.factorThru_arrow _ _ h)
  · rintro ⟨g, hg, h⟩
    refine (factors_iff_arrow ..).mpr ⟨mapNames.{u, v} g hg ≫
      factorThruImageSubobject (rawArrow 𝒮 ht Γ s), ?_⟩
    refine (Category.assoc _ _ _).trans ((congrArg (mapNames.{u, v} g hg ≫ ·)
      (imageSubobject_arrow_comp (rawArrow 𝒮 ht Γ s))).trans ?_)
    exact (mapNames_comp hg (tracked_raw ht)).trans (mapNames_congr _ _ h)

/-- When the raw constructors determine the rules, derivations are unique. -/
theorem derivation_mono (hi : Function.Injective tag) : Mono (rawArrow 𝒮 ht Γ s) :=
  mapNames_mono _ (raw_injective hi s)

/-- Derivations are then the well-typed trees. -/
def wellTypedIso (hi : Function.Injective tag) :
    Names.{u, v} p (Der 𝒮 Γ s) ≅ (wellTyped 𝒮 ht Γ s : RealizabilityObject.{u, max u v} p) :=
  have := derivation_mono ht Γ s hi
  have : Mono (factorThruImageSubobject (rawArrow 𝒮 ht Γ s)) := by
    have h : Mono (factorThruImageSubobject (rawArrow 𝒮 ht Γ s) ≫
        (imageSubobject (rawArrow 𝒮 ht Γ s)).arrow) := by
      rw [imageSubobject_arrow_comp]; infer_instance
    exact mono_of_mono _ (imageSubobject (rawArrow 𝒮 ht Γ s)).arrow
  have : IsIso (factorThruImageSubobject (rawArrow 𝒮 ht Γ s)) := isIso_of_mono_of_strongEpi _
  asIso (factorThruImageSubobject (rawArrow 𝒮 ht Γ s))

variable [Selectable p R] [Selectable p I]

/-- The interpretation of well-typed trees, on the actual subcarrier. -/
def wellTypedInterpretation (hi : Function.Injective tag) :
    ctx 𝒮.X Γ ⊗ (wellTyped 𝒮 ht Γ s : RealizabilityObject.{u, max u v} p) ⟶ 𝒮.X s :=
  ctx 𝒮.X Γ ◁ (wellTypedIso ht Γ s hi).inv ≫ interpretation 𝒮 Γ s

theorem whisker_wellTypedInterpretation (hi : Function.Injective tag) :
    ctx 𝒮.X Γ ◁ factorThruImageSubobject (rawArrow 𝒮 ht Γ s) ≫
      wellTypedInterpretation ht Γ s hi = interpretation 𝒮 Γ s := by
  have h : factorThruImageSubobject (rawArrow 𝒮 ht Γ s) ≫ (wellTypedIso ht Γ s hi).inv = 𝟙 _ :=
    (wellTypedIso ht Γ s hi).hom_inv_id
  rw [wellTypedInterpretation, ← Category.assoc, ← whiskerLeft_comp, h, whiskerLeft_id,
    Category.id_comp]

end WellTyped

/-! ## Finite fragments of the computational signature of Theorem 39.1 -/

section Fragment

open EffectiveTopos.Partiality ApproximationTheory EffectiveBasis

variable {ι κ : Type} {base : ι → Prop} (M : SignatureData.{u, v} p κ base)
variable (L : ∀ Y : RealizabilityObject.{u, max u v} p,
  PartialMapClassifier truthRepresentation (sigmaTruth.{u, v} p) Y)

/-- The premise sorts of a total or partial operation. -/
def opDom : TotalOp (κ := κ) base ⊕ PartialOp ι κ → List (CompSort ι κ)
  | .inl ω => (compSignature base).totalArgs ω
  | .inr ω => (compSignature (κ := κ) base).partialArgs ω

/-- The conclusion sort: a partial operation returns a suspended value. -/
def opCod : TotalOp (κ := κ) base ⊕ PartialOp ι κ → CompSort ι κ
  | .inl ω => (compSignature base).totalRes ω
  | .inr ω => .lift ((compSignature (κ := κ) base).partialRes ω)

/-- The semantic operation. -/
def opArrow : ∀ ω : TotalOp (κ := κ) base ⊕ PartialOp ι κ,
    ctx (M.sortObject L) (opDom ω) ⟶ M.sortObject L (opCod ω)
  | .inl ω => (M.model L).total ω
  | .inr ω => (M.model L).partialOp ω

/-- **A finite fragment of the computational signature**, with its canonical partitioned
presentations and with the name carriers as literal labels. -/
def fragment {n m : ℕ} (ops : Fin n → TotalOp (κ := κ) base ⊕ PartialOp ι κ)
    (lits : Fin m → CompSort ι κ) :
    SemanticSignature.{u, v} p (Fin m) (ULift.{max u v} (Fin n)) :=
  have := codeAssembly_partitioned M L
  have := codeCover_regular M L
  { Srt := CompSort ι κ
    dom := fun r => opDom (ops r.down)
    cod := fun r => opCod (ops r.down)
    litSort := lits
    X := M.sortObject L
    C := fun r => opArrow M L (ops r.down)
    V := fun a => (codeAssembly M L a).Carrier
    namedV := fun a => namedOf (codeAssembly M L a)
    q := fun a => (namesIso (codeAssembly M L a)).hom ≫ codeCover M L a
    regular := fun _ => isRegularEpi_comp _ _
    P := fun i => (codeAssembly M L (lits i)).Carrier
    namedP := fun i => namedOf (codeAssembly M L (lits i))
    l := fun i => (namesIso (codeAssembly M L (lits i))).hom ≫ codeCover M L (lits i) }

variable {n m : ℕ} (ops : Fin n → TotalOp (κ := κ) base ⊕ PartialOp ι κ)
variable (lits : Fin m → CompSort ι κ)

/-- Every finite fragment is implemented on names. -/
theorem fragment_implementation : Nonempty (Implementation (fragment M L ops lits)) :=
  nonempty_implementation

/-- **Interpretation of the finite trees of a fragment**, by the semantic operations. -/
theorem fragment_interpretation_node (r : Fin n) {Γ : List (CompSort ι κ)}
    {T : RealizabilityObject.{u, max u v} p} (γ : T ⟶ ctx (M.sortObject L) Γ)
    (ds : T ⟶ Names.{u, v} p (Ders (fragment M L ops lits) Γ (opDom (ops r)))) :
    lift γ (ds ≫ mapNames.{u, v} (fun ds : Ders (fragment M L ops lits) Γ (opDom (ops r)) =>
      (Deriv.node (G := (fragment M L ops lits).toTreeSignature) (ULift.up r) ds :
        Der (fragment M L ops lits) Γ (opCod (ops r))))
        (tracked_derivNode (G := (fragment M L ops lits).toTreeSignature) (ULift.up r)
          (Selectable.mem (p := p) (ULift.up r)))) ≫
          interpretation (fragment M L ops lits) Γ (opCod (ops r)) =
      lift γ ds ≫ interpretations (fragment M L ops lits) Γ (opDom (ops r)) ≫
        opArrow M L (ops r) :=
  interpretation_node (𝒮 := fragment M L ops lits) (ULift.up r) γ ds

/-- A literal denotes the value of the name it carries. -/
theorem fragment_interpretation_lit (i : Fin m) {Γ : List (CompSort ι κ)}
    {T : RealizabilityObject.{u, max u v} p} (γ : T ⟶ ctx (M.sortObject L) Γ)
    (x : T ⟶ Names.{u, v} p ((fragment M L ops lits).P i)) :
    lift γ (x ≫ mapNames.{u, v} (fun x : (fragment M L ops lits).P i =>
      (Deriv.lit i x : Der (fragment M L ops lits) Γ (lits i)))
        (tracked_derivLit i (Selectable.mem i))) ≫
          interpretation (fragment M L ops lits) Γ (lits i) = x ≫ (fragment M L ops lits).q _ :=
  interpretation_lit (𝒮 := fragment M L ops lits) i γ x

end Fragment

end Relative

end EffectiveDomainTheory
