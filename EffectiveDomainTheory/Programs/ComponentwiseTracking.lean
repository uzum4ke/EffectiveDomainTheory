import EffectiveDomainTheory.Programs.SyntaxEff
import EffectiveDomainTheory.Realizers.RelativeSigma

/-!
# A tracked family against individually tracked components (§40)

> The distinction between a tracked family and individually tracked components matters even for
> unary symbols. For example, take sorts `N + {o}` and computably tagged symbols `c_n : n → o`. Let
> `V_n = 1`, `W_n = 2`, `V_o = W_o = 1`. For a noncomputable set `A ⊆ N` each component
> `u_n(*) = 1_A(n)` is tracked by a constant program. But a tracker relabelling `c_n(var(*))`
> uniformly would decide `A` by reading its output leaf.

A sorted family is a displayed carrier `V → S` with a tracked display map, so the name of an element
determines its sort.

* `Componentwise.signature`: the sorts `N + {o}`, with a symbol `c_n : n → o` for each `n`.
  `Componentwise.Source`, `Componentwise.Target`: the families `V` and `W`. Their display maps are
  tracked (`Componentwise.tracked_sourceSort`, `Componentwise.tracked_targetSort`), and
  `Componentwise.sourceUnique`, `Componentwise.targetEquiv`: `V_s = 1`, `W_n = 2`, `W_o = 1`.
* `Componentwise.tracked_component`: **each component `u_s : V_s → W_s` is tracked**, by a constant
  program.
* `Componentwise.tracked_mem_of_relabel`: **a tracker of the relabelling
  `c_n(var *) ↦ c_n(var 1_A(n))` decides `A`**, by reading the output leaf.
  `Componentwise.tracked_mem_of_uniform`: so one tracker for all `u_s` decides `A`.
* `Componentwise.exists_not_tracked`: over a countable algebra such as `K₁` there is a set which is
  not decided.
* In the topos: `Componentwise.componentArrow` is the arrow `u_s : V_s ⟶ W_s` of each sort.
  `Componentwise.no_displayed_arrow`: there is no arrow of the displayed carriers whose restriction
  to each sort is `u_s`. `Componentwise.no_relabelling`: there is no arrow `Syn(V)_o ⟶ Syn(W)_o`
  which relabels the leaves of the trees `c_n(var *)`.
  `Relative.componentwise_not_uniform_eff` is the statement in the effective topos, and
  `Relative.exists_not_tracked_eff` gives a set to which it applies.
* `Componentwise.not_selectable_nat`: the rules `N` do not select an arbitrary family of codes. This
  is the hypothesis `Selectable` of `SyntaxEff`, which holds for finite fragments.
-/

noncomputable section

universe u v

namespace EffectiveDomainTheory

open CategoryTheory EffectiveTopos EffectiveTopos.Computability EffectiveTopos.Realizability
open Programs Relative

namespace Componentwise

/-- The sorts `N + {o}` (`some n` is the sort `n` and `none` is `o`), and the unary symbols
`c_n : n → o`. There are no literals. -/
abbrev signature : TreeSignature (Fin 0) ℕ where
  Srt := Option ℕ
  dom n := [some n]
  cod _ := none
  litSort i := i.elim0

/-- The empty family of literal carriers. -/
abbrev literals : Fin 0 → Type := fun _ => Unit

/-- `V_s = 1`. The one element of `V_s` is named by the sort. -/
abbrev Source (s : Option ℕ) : Type := {t : Option ℕ // t = s}

/-- `W_n = 2` and `W_o = 1`. The elements are pairs of the sort and a bit. -/
abbrev Target (s : Option ℕ) : Type := {y : Source s × Bool // s = none → y.2 = false}

instance sourceUnique (s : Option ℕ) : Unique (Source s) :=
  ⟨⟨⟨s, rfl⟩⟩, fun x => Subtype.ext x.property⟩

/-- `W_n = 2`. -/
def targetEquiv (n : ℕ) : Target (some n) ≃ Bool where
  toFun y := y.val.2
  invFun b := ⟨(default, b), fun h => nomatch h⟩
  left_inv _ := Subtype.ext (Prod.ext (Subsingleton.elim _ _) rfl)
  right_inv _ := rfl

/-- `W_o = 1`. -/
instance targetUnique : Unique (Target none) :=
  ⟨⟨⟨(default, false), fun _ => rfl⟩⟩, fun y =>
    Subtype.ext (Prod.ext (Subsingleton.elim _ _) (y.property rfl))⟩

open Classical in
/-- `1_B : N → 2`. The set `B` is decided when this map is tracked. -/
def indicator (B : Set ℕ) (n : ℕ) : Bool := decide (n ∈ B)

/-- Membership in `B ⊆ N` at a sort `n`; `false` at the sort `o`. -/
def bitAt (B : Set ℕ) : Option ℕ → Bool
  | some n => indicator B n
  | none => false

/-- `u_n(*) = 1_B(n)`, and `u_o` is the identity of `1`. -/
def component (B : Set ℕ) (s : Option ℕ) (x : Source s) : Target s :=
  ⟨(x, bitAt B s), fun h => by subst h; rfl⟩

/-- The tree `c_n(var(y))`. -/
def tree {V : Option ℕ → Type} (n : ℕ) (y : V (some n)) :
    Syn signature literals V (none : Option ℕ) :=
  Syn.node (G := signature) n (.cons (.var y) .nil)

theorem map_tree {V W : Option ℕ → Type} (f : ∀ s, V s → W s) (n : ℕ) (y : V (some n)) :
    Syn.map (G := signature) (P := literals) f (tree n y) = tree n (f _ y) := rfl

section Tracking

variable {A : Type u} {p : RelativePCA A}

theorem name_sort_mem (s : Option ℕ) : name p s ∈ p.permitted := by
  cases s with
  | none => exact RelativePCA.pair_mem (numeral_mem p 0) p.k_mem
  | some n => exact RelativePCA.pair_mem (numeral_mem p 1) (numeral_mem p n)

/-- The display map `V → S` is tracked. -/
theorem tracked_sourceSort : Tracked p (fun z : SortedPoint Source => z.sort) :=
  Tracked.of_code (t := p.identity) (by permitted) fun ⟨s, ⟨t, ht⟩⟩ => by
    subst ht
    exact p.app_identity _

/-- The display map `W → S` is tracked. -/
theorem tracked_targetSort : Tracked p (fun z : SortedPoint Target => z.sort) :=
  Tracked.of_code (t := p.first) (by permitted) fun ⟨s, ⟨⟨⟨t, ht⟩, b⟩, hb⟩⟩ => by
    subst ht
    exact p.first_pair _ _

/-- **Each component `u_s` is tracked**, by a constant program. -/
theorem tracked_component (B : Set ℕ) (s : Option ℕ) : Tracked p (component B s) := by
  refine (Tracked.const (y := component B s default) ?_).congr fun x => by
    rw [Subsingleton.elim x default]
  exact RelativePCA.pair_mem (name_sort_mem s) (bit_mem p _)

/-- The trees `c_n(var *)` are named by a program in `n`: the symbols are computably tagged. -/
theorem tracked_tree : Tracked p (fun n : ℕ => tree (V := Source) n default) :=
  (Realized.pair (Realized.pair (Realized.const (numeral_mem p 2)) Tracked.id)
    (Realized.pair (Realized.const RelativePCA.falsehood_mem)
      (Realized.pair (Realized.pair (Realized.const (c := synVarTag p (Fin 0))
          (RelativePCA.pair_mem (numeral_mem p 1)
            (RelativePCA.pair_mem (numeral_mem p 0) p.k_mem)))
        (Realized.pair (Realized.const (numeral_mem p 1)) Tracked.id))
          (Realized.const (RelativePCA.pair_mem p.k_mem p.k_mem))))).congr fun n => by
    rw [show name p (tree (V := Source) n default) = p.pair (p.pair (numeral p 2) (name p n))
      (p.pair p.falsehood (p.pair (p.pair (synVarTag p (Fin 0)) (p.pair (numeral p 1) (name p n)))
        (p.pair p.k p.k))) from rfl]
    simp

/-- `y ↦ c_n(var(y))` is tracked, for each `n`. -/
theorem tracked_symbol (V : Option ℕ → Type) [∀ s, Named p (V s)] (n : ℕ) :
    Tracked p (fun y : V (some n) => tree n y) :=
  (Realized.pair (Realized.const (RelativePCA.pair_mem (numeral_mem p 2) (numeral_mem p n)))
    (Realized.pair (Realized.const RelativePCA.falsehood_mem)
      (Realized.pair (Realized.pair (Realized.const (c := synVarTag p (Fin 0))
          (RelativePCA.pair_mem (numeral_mem p 1)
            (RelativePCA.pair_mem (numeral_mem p 0) p.k_mem))) Tracked.id)
          (Realized.const (RelativePCA.pair_mem p.k_mem p.k_mem))))).congr fun y => by
    rw [show name p (tree n y) = p.pair (p.pair (numeral p 2) (numeral p n))
      (p.pair p.falsehood (p.pair (p.pair (synVarTag p (Fin 0)) (name p y))
        (p.pair p.k p.k))) from rfl]
    simp

/-- The bit at the leaf of `c_n(var(y))`. -/
theorem tracked_leaf : ∃ t ∈ p.permitted, ∀ (n : ℕ) (y : Target (some n)),
    p.app t (name p (tree n y)) = Part.some (name p y.val.2) :=
  ⟨p.compose p.second (p.compose p.second (p.compose p.first (p.compose p.second p.second))),
    by permitted, fun n y => by
    rw [show name p (tree n y) = p.pair (p.pair (numeral p 2) (name p n))
      (p.pair p.falsehood (p.pair (p.pair (synVarTag p (Fin 0)) (p.pair (name p y.val.1)
        (name p y.val.2))) (p.pair p.k p.k))) from rfl]
    simp only [p.app_compose, p.second_pair, p.first_pair, Part.bind_some]⟩

/-- **A tracker of the relabelling `c_n(var *) ↦ c_n(var 1_B(n))` decides `B`**, by reading the
output leaf. -/
theorem tracked_mem_of_relabel (B : Set ℕ)
    (h : Tracked p (fun t : Syn signature literals Source (none : Option ℕ) =>
      Syn.map (component B) t)) : Tracked p (indicator B) := by
  obtain ⟨t, ht, e⟩ := tracked_leaf (p := p)
  obtain ⟨c, hc, k⟩ := h.comp tracked_tree
  refine Tracked.of_code (t := p.compose t c) (by permitted) fun n => ?_
  rw [p.app_compose, k n, Part.bind_some]
  exact e n (component B (some n) default)

/-- So one tracker for all the components decides `B`. -/
theorem tracked_mem_of_uniform (B : Set ℕ) (h : UniformlyTracked p (component B)) :
    Tracked p (indicator B) := by
  obtain ⟨t, ht, e⟩ :=
    (uniformlyTracked_map (G := signature) (P := literals) h).exists
  exact tracked_mem_of_relabel B (Tracked.of_code ht (e none))

variable (p) in
/-- Over a countable algebra there is a set of numbers which is not decided. -/
theorem exists_not_tracked [Countable A] [Nontrivial A] :
    ∃ B : Set ℕ, ¬ Tracked p (indicator B) := by
  by_contra! h
  obtain ⟨c, hc⟩ := exists_surjective_nat A
  refine Function.cantor_surjective
    (fun m : ℕ => {n : ℕ | p.app (c m) (name p n) = Part.some (bit p true)}) fun B => ?_
  obtain ⟨t, _, e⟩ := h B
  obtain ⟨m, rfl⟩ := hc t
  refine ⟨m, Set.ext fun n => ?_⟩
  rw [Set.mem_ofPred_eq, e n, Part.some_inj]
  exact (bit_injective.eq_iff (a := indicator B n) (b := true)).trans
    (by simp [indicator])

/-- **The rules `N` do not select an arbitrary family of codes.** For a finite fragment they do
(`selectable_fin`). -/
theorem not_selectable_nat [Countable A] [Nontrivial A] : ¬ Selectable p ℕ := by
  intro h
  obtain ⟨B, hB⟩ := exists_not_tracked p
  obtain ⟨t, ht, e⟩ := h.select (fun n => p.kApply (bit p (indicator B n)))
    fun n => p.kApply_mem (bit_mem p _)
  refine hB (Tracked.of_code (t := p.compose t (p.fanout p.identity (p.kApply p.k)))
    (by permitted) fun n => ?_)
  rw [p.app_compose, p.app_fanout, p.app_kApply, p.app_identity]
  simp only [Part.bind_some, Part.map_some]
  rw [e n p.k, p.app_kApply]
  rfl

/-! ## In the topos -/

theorem tracked_up {X : Type} [Named p X] :
    Tracked p (fun x : X => (ULift.up.{max u v} x)) :=
  Tracked.of_code (t := p.identity) (by permitted) fun _ => p.app_identity _

theorem tracked_down {X : Type} [Named p X] :
    Tracked p (fun x : ULift.{max u v} X => x.down) :=
  Tracked.of_code (t := p.identity) (by permitted) fun _ => p.app_identity _

/-- A tracked function of small carriers, on the lifted carriers. -/
theorem tracked_lifted {X Y : Type} [Named p X] [Named p Y] {f : X → Y} (hf : Tracked p f) :
    Tracked p (fun x : ULift.{max u v} X => ULift.up.{max u v} (f x.down)) :=
  tracked_up.{u, v}.comp (hf.comp tracked_down.{u, v})

variable (B : Set ℕ)

/-- The arrow `u_s : V_s ⟶ W_s`. -/
def componentArrow (B : Set ℕ) (s : Option ℕ) : Names.{u, v} p (ULift.{max u v} (Source s)) ⟶
    Names.{u, v} p (ULift.{max u v} (Target s)) :=
  mapNames.{u, v} (fun x => ⟨component B s x.down⟩)
    (tracked_lifted.{u, v} (tracked_component B s))

/-- The part of sort `s` of a displayed carrier. -/
def fibre (V : Option ℕ → Type) [∀ s, Named p (V s)] (s : Option ℕ) :
    Names.{u, v} p (ULift.{max u v} (V s)) ⟶
      Names.{u, v} p (ULift.{max u v} (SortedPoint V)) :=
  mapNames.{u, v} (fun x => ⟨⟨s, x.down⟩⟩)
    (tracked_lifted.{u, v} (f := fun x : V s => (⟨s, x⟩ : SortedPoint V))
      (Tracked.id (X := V s)))

/-- **No arrow of the displayed carriers has the restrictions `u_s`**, when `B` is not decided. -/
theorem no_displayed_arrow (hB : ¬ Tracked p (indicator B)) :
    ¬ ∃ f : Names.{u, v} p (ULift.{max u v} (SortedPoint Source)) ⟶
        Names.{u, v} p (ULift.{max u v} (SortedPoint Target)),
      ∀ s, fibre Source s ≫ f = componentArrow B s ≫ fibre Target s := by
  rintro ⟨f, hf⟩
  obtain ⟨g, hg, rfl⟩ := exists_mapNames f
  refine hB (tracked_mem_of_uniform B ?_)
  refine Tracked.congr (f := fun z => (g ⟨z⟩).down)
    (tracked_down.{u, v}.comp (hg.comp tracked_up.{u, v})) fun ⟨s, x⟩ => ?_
  have h := hf s
  rw [fibre, fibre, componentArrow, mapNames_comp, mapNames_comp] at h
  exact congrArg ULift.down (mapNames_injective h ⟨x⟩)

/-- The arrow `y ↦ c_n(var(y))` into the object of trees of sort `o`. -/
def leafArrow (V : Option ℕ → Type) [∀ s, Named p (V s)] (n : ℕ) :
    Names.{u, v} p (ULift.{max u v} (V (some n))) ⟶
      Names.{u, v} p (ULift.{max u v} (Syn signature literals V (none : Option ℕ))) :=
  mapNames.{u, v} (fun y => ⟨tree n y.down⟩)
    (tracked_lifted.{u, v} (tracked_symbol V n))

/-- **No arrow `Syn(V)_o ⟶ Syn(W)_o` relabels the leaves by the components `u_n`**, when `B` is not
decided. -/
theorem no_relabelling (hB : ¬ Tracked p (indicator B)) :
    ¬ ∃ f : Names.{u, v} p (ULift.{max u v} (Syn signature literals Source (none : Option ℕ))) ⟶
        Names.{u, v} p (ULift.{max u v} (Syn signature literals Target (none : Option ℕ))),
      ∀ n, leafArrow Source n ≫ f = componentArrow B (some n) ≫ leafArrow Target n := by
  rintro ⟨f, hf⟩
  obtain ⟨g, hg, rfl⟩ := exists_mapNames f
  refine hB ?_
  obtain ⟨t, ht, e⟩ := tracked_leaf (p := p)
  obtain ⟨c, hc, k⟩ := tracked_down.{u, v}.comp (hg.comp (tracked_up.{u, v}.comp tracked_tree))
  refine Tracked.of_code (t := p.compose t c) (by permitted) fun n => ?_
  have h := hf n
  rw [leafArrow, leafArrow, componentArrow, mapNames_comp, mapNames_comp] at h
  have h' : (g ⟨tree n default⟩).down = tree n (component B (some n) default) :=
    congrArg ULift.down (mapNames_injective h ⟨default⟩)
  rw [p.app_compose, k n, Part.bind_some]
  exact (congrArg (fun x => p.app t (name p x)) h').trans (e n (component B (some n) default))

end Tracking

end Componentwise

/-! ## In the effective topos -/

namespace Relative

open Componentwise

/-- There is a set of numbers which `K₁` does not decide. -/
theorem exists_not_tracked_eff : ∃ B : Set ℕ,
    ¬ Tracked TuringMachine.nativeAlgebra.absolute (indicator B) :=
  exists_not_tracked _

/-- **§40 in the effective topos**: let `B ⊆ N` be noncomputable. All the components
`u_s : V_s ⟶ W_s` are arrows of `Eff` (`componentArrow`), but no arrow of the displayed carriers
restricts to them, and no arrow of the objects of trees relabels the leaves by them. -/
theorem componentwise_not_uniform_eff (B : Set ℕ)
    (hB : ¬ Tracked TuringMachine.nativeAlgebra.absolute (indicator B)) :
    (¬ ∃ f : Names.{0, v} TuringMachine.nativeAlgebra.absolute
          (ULift.{v} (SortedPoint Source)) ⟶ Names.{0, v} _ (ULift.{v} (SortedPoint Target)),
        ∀ s, fibre Source s ≫ f = componentArrow B s ≫ fibre Target s) ∧
      ¬ ∃ f : Names.{0, v} TuringMachine.nativeAlgebra.absolute
          (ULift.{v} (Syn signature literals Source (none : Option ℕ))) ⟶
            Names.{0, v} _ (ULift.{v} (Syn signature literals Target (none : Option ℕ))),
        ∀ n, leafArrow Source n ≫ f = componentArrow B (some n) ≫ leafArrow Target n :=
  ⟨no_displayed_arrow B hB, no_relabelling B hB⟩

end Relative

end EffectiveDomainTheory
