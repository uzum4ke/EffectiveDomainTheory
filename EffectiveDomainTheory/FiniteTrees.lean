import EffectiveDomainTheory.TrackedPrograms

/-!
# Relative finite syntax: raw trees (Part I, Proposition 7.14)

`RawTree P K` is the carrier of finite descriptions: variables with finite indices, literal leaves
labelled by the elements of the name carriers `Pᵢ`, and compound nodes `c(t₁, …, tₘ)` with a
constructor tag `c : K`. The labels are kept, also when distinct labels have the same realizer. The
constructor family `K` is itself presented. Its arity information is `b : K → List ℕ`, the number of
variables bound in each child (all zero in a signature without binders), supplied with its names.

* **Naming.** `name_var`, `name_lit`, `name_node`: a literal leaf has the name `⟨litᵢ, ε(x)⟩`, a
  variable leaf its tag with a numeral, a compound node its tag with the list of the names of its
  children. `treeAssembly` is the partitioned assembly. The constructors are tracked
  (`tracked_var`, `tracked_lit`, `tracked_node`).
* **Structural recursion.** `fold` with a parameter that may change under binders, and
  `Tracked.fold` with one tracker in `B`. `exists_treeCode` is the version for partial data.
  Literal names are opaque inputs: they are not compared and not enumerated.
* **Shifting and substitution.** `rename`, `sub` on arbitrary assignments of the variables.
  `shift` and `subst` on finite data are tracked (`tracked_shift`, `tracked_subst`,
  `tracked_composite`).
* **Laws** on the actual trees: `sub_var`, `sub_sub`, `rename_rename`, `sub_rename`, `rename_sub`,
  and for finite substitutions `subst_identity`, `subst_subst`, `composite_assoc`.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u w w₁ w₂ w₃ w₄ w₅ w₆

namespace EffectiveDomainTheory

open EffectiveTopos.Computability

/-- Finite trees with variables, literal leaves and compound nodes. -/
inductive RawTree {I : Type w₁} (P : I → Type w₂) (K : Type w₃) : Type (max w₁ w₂ w₃)
  | var (j : ℕ) : RawTree P K
  | lit (i : I) (x : P i) : RawTree P K
  | node (c : K) (ts : List (RawTree P K)) : RawTree P K

namespace RawTree

variable {I : Type w₁} {P : I → Type w₂} {K : Type w₃}

/-- Induction on finite trees. -/
theorem induct {C : RawTree P K → Prop} (var : ∀ j, C (.var j)) (lit : ∀ i x, C (.lit i x))
    (node : ∀ c ts, (∀ t ∈ ts, C t) → C (.node c ts)) (t : RawTree P K) : C t :=
  RawTree.rec (motive_1 := C) (motive_2 := fun ts => ∀ t ∈ ts, C t) var lit node
    (fun _ h => absurd h List.not_mem_nil)
    (fun _ _ h hs _ ht => (List.mem_cons.mp ht).elim (fun e => e ▸ h) (hs _)) t

/-! ### Structural recursion -/

/-- The data of a structural recursion with parameters in `S` and values in `Y`. At the child under
`n` binders the parameter `s` becomes `down s n`. -/
structure Alg (P : I → Type w₂) (K : Type w₃) (S : Type w₄) (Y : Type w₅) where
  /-- The value at a variable. -/
  var : S → ℕ → Y
  /-- The value at a literal. -/
  lit : S → (i : I) → P i → Y
  /-- The value at a compound node. -/
  node : S → K → List Y → Y
  /-- The parameter under binders. -/
  down : S → ℕ → S

variable {S : Type w₄} {Y : Type w₅} {S' : Type w₆} (b : K → List ℕ)

mutual

/-- Structural recursion on finite trees. -/
def fold (α : Alg P K S Y) : S → RawTree P K → Y
  | s, .var j => α.var s j
  | s, .lit i x => α.lit s i x
  | s, .node c ts => α.node s c (foldList α s (b c) ts)
termination_by structural _ t => t

/-- The recursion on the children, with their binding numbers. -/
def foldList (α : Alg P K S Y) : S → List ℕ → List (RawTree P K) → List Y
  | _, _, [] => []
  | s, ns, t :: ts => fold α (α.down s (ns.headD 0)) t :: foldList α s ns.tail ts
termination_by structural _ _ ts => ts

end

/-- A recursion that rebuilds every variable is the identity. -/
theorem fold_self {α : Alg P K S (RawTree P K)} (R : S → Prop)
    (hv : ∀ s j, R s → α.var s j = .var j) (hl : ∀ s i x, R s → α.lit s i x = .lit i x)
    (hn : ∀ s c ts, R s → α.node s c ts = .node c ts) (hd : ∀ s n, R s → R (α.down s n))
    (t : RawTree P K) : ∀ s, R s → fold b α s t = t := by
  induction t using induct with
  | var j => exact fun s h => hv s j h
  | lit i x => exact fun s h => hl s i x h
  | node c ts ih =>
    intro s h
    have key : ∀ (ts : List (RawTree P K)) (ns : List ℕ),
        (∀ t ∈ ts, ∀ s, R s → fold b α s t = t) → foldList b α s ns ts = ts := by
      intro ts
      induction ts with
      | nil => intros; rfl
      | cons t ts iht =>
        intro ns hs
        rw [foldList, hs t List.mem_cons_self _ (hd _ _ h),
          iht _ fun t' ht' => hs t' (List.mem_cons_of_mem _ ht')]
    rw [fold, hn s c _ h, key ts _ ih]

/-- Two recursions with related parameters have the same values. -/
theorem fold_congr {α : Alg P K S Y} {β : Alg P K S' Y} (R : S → S' → Prop)
    (hv : ∀ s s' j, R s s' → α.var s j = β.var s' j)
    (hl : ∀ s s' i x, R s s' → α.lit s i x = β.lit s' i x)
    (hn : ∀ s s' c l, R s s' → α.node s c l = β.node s' c l)
    (hd : ∀ s s' n, R s s' → R (α.down s n) (β.down s' n)) (t : RawTree P K) :
    ∀ s s', R s s' → fold b α s t = fold b β s' t := by
  induction t using induct with
  | var j => exact fun s s' h => hv s s' j h
  | lit i x => exact fun s s' h => hl s s' i x h
  | node c ts ih =>
    intro s s' h
    have key : ∀ (ts : List (RawTree P K)) (ns : List ℕ),
        (∀ t ∈ ts, ∀ s s', R s s' → fold b α s t = fold b β s' t) →
          foldList b α s ns ts = foldList b β s' ns ts := by
      intro ts
      induction ts with
      | nil => intros; rfl
      | cons t ts iht =>
        intro ns hs
        rw [foldList, foldList, hs t List.mem_cons_self _ _ (hd _ _ _ h),
          iht _ fun t' ht' => hs t' (List.mem_cons_of_mem _ ht')]
    rw [fold, fold, hn s s' c _ h, key ts _ ih]

/-- **Fusion**: a recursion after a syntactic traversal is one recursion. -/
theorem fold_fold {T : Type w₆} {U : Type w} {α : Alg P K S (RawTree P K)} {β : Alg P K T Y}
    {γ : Alg P K U Y} (R : S → T → U → Prop)
    (hv : ∀ s t u j, R s t u → fold b β t (α.var s j) = γ.var u j)
    (hl : ∀ s t u i x, R s t u → fold b β t (α.lit s i x) = γ.lit u i x)
    (ha : ∀ s c ts, α.node s c ts = .node c ts)
    (hn : ∀ s t u c l, R s t u → β.node t c l = γ.node u c l)
    (hd : ∀ s t u n, R s t u → R (α.down s n) (β.down t n) (γ.down u n)) (x : RawTree P K) :
    ∀ s t u, R s t u → fold b β t (fold b α s x) = fold b γ u x := by
  induction x using induct with
  | var j => exact fun s t u h => hv s t u j h
  | lit i x => exact fun s t u h => hl s t u i x h
  | node c ts ih =>
    intro s t u h
    have key : ∀ (ts : List (RawTree P K)) (ns : List ℕ),
        (∀ x ∈ ts, ∀ s t u, R s t u → fold b β t (fold b α s x) = fold b γ u x) →
          foldList b β t ns (foldList b α s ns ts) = foldList b γ u ns ts := by
      intro ts
      induction ts with
      | nil => intros; rfl
      | cons x ts iht =>
        intro ns hs
        rw [foldList, foldList, foldList, hs x List.mem_cons_self _ _ _ (hd _ _ _ _ h),
          iht _ fun t' ht' => hs t' (List.mem_cons_of_mem _ ht')]
    rw [fold, ha, fold, fold, hn s t u c _ h, key ts _ ih]

/-! ### Shifting and substitution -/

/-- A renaming under `n` binders. -/
def liftRen (r : ℕ → ℕ) (n j : ℕ) : ℕ := if j < n then j else r (j - n) + n

/-- Renaming of the free variables. -/
def rename (r : ℕ → ℕ) (t : RawTree P K) : RawTree P K :=
  fold b ⟨fun r j => .var (r j), fun _ i x => .lit i x, fun _ c ts => .node c ts, liftRen⟩ r t

/-- A substitution under `n` binders: bound variables are fixed and the substituted trees are
shifted. -/
def liftSub (σ : ℕ → RawTree P K) (n j : ℕ) : RawTree P K :=
  if j < n then .var j else rename b (· + n) (σ (j - n))

/-- Substitution. It replaces a variable leaf by the supplied tree, copies a literal leaf and
recurses through the children of a compound node. -/
def sub (σ : ℕ → RawTree P K) (t : RawTree P K) : RawTree P K :=
  fold b ⟨fun σ j => σ j, fun _ i x => .lit i x, fun _ c ts => .node c ts, liftSub b⟩ σ t

@[simp] theorem rename_var (r : ℕ → ℕ) (j : ℕ) :
    rename b r (.var j : RawTree P K) = .var (r j) := rfl

@[simp] theorem rename_lit (r : ℕ → ℕ) (i : I) (x : P i) :
    rename b r (.lit i x : RawTree P K) = .lit i x := rfl

/-- The first clause of substitution. -/
@[simp] theorem sub_at_var (σ : ℕ → RawTree P K) (j : ℕ) : sub b σ (.var j) = σ j := rfl

/-- The literal clause of substitution. -/
@[simp] theorem sub_at_lit (σ : ℕ → RawTree P K) (i : I) (x : P i) :
    sub b σ (.lit i x) = .lit i x := rfl

theorem liftSub_zero (σ : ℕ → RawTree P K) : liftSub b σ 0 = σ := by
  funext j
  rw [liftSub, ite_eq_right (Nat.not_lt_zero j), Nat.sub_zero]
  refine fold_self b (fun r : ℕ → ℕ => ∀ j, r j = j) (fun r j h => congrArg RawTree.var (h j))
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun r n h j => ?_) _ _ fun _ => rfl
  simp only [liftRen, h]; split <;> omega

/-- The compound clause of substitution, for a constructor that binds no variables. -/
theorem sub_at_node (σ : ℕ → RawTree P K) {c : K} (hc : ∀ n ∈ b c, n = 0)
    (ts : List (RawTree P K)) : sub b σ (.node c ts) = .node c (ts.map (sub b σ)) := by
  have key : ∀ (ts : List (RawTree P K)) (ns : List ℕ), (∀ n ∈ ns, n = 0) →
      foldList b (⟨fun σ j => σ j, fun _ i x => .lit i x, fun _ c ts => .node c ts, liftSub b⟩ :
        Alg P K (ℕ → RawTree P K) (RawTree P K)) σ ns ts = ts.map (sub b σ) := by
    intro ts
    induction ts with
    | nil => intros; rfl
    | cons t ts ih =>
      intro ns hns
      have h0 : ns.headD 0 = 0 := by
        cases ns with
        | nil => rfl
        | cons n ns => exact hns n List.mem_cons_self
      rw [foldList, ih _ fun n hn => hns n (List.mem_of_mem_tail hn), h0, List.map_cons]
      change fold b _ (liftSub b σ 0) t :: _ = _
      rw [liftSub_zero]
      rfl
  exact congrArg _ (key ts _ hc)

theorem rename_rename (r r' : ℕ → ℕ) (t : RawTree P K) :
    rename b r' (rename b r t) = rename b (fun j => r' (r j)) t := by
  refine fold_fold b (fun s t u => ∀ j, u j = t (s j)) (fun s t u j h => ?_)
    (fun _ _ _ _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl) (fun s t u n h j => ?_)
    t _ _ _ fun _ => rfl
  · change RawTree.var (t (s j)) = .var (u j)
    rw [h]
  · simp only [liftRen]
    by_cases hj : j < n
    · simp [hj]
    · simp [hj, h]

/-- Renaming is substitution of variables. -/
theorem rename_eq_sub (r : ℕ → ℕ) (t : RawTree P K) :
    rename b r t = sub b (fun j => .var (r j)) t := by
  refine fold_congr b (fun r σ => ∀ j, σ j = .var (r j)) (fun r σ j h => (h j).symm)
    (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) (fun r σ n h j => ?_) t _ _ fun _ => rfl
  simp only [liftSub, liftRen]
  by_cases hj : j < n
  · simp [hj]
  · simp [hj, h]

/-- **Identity.** Substitution by the identity tuple fixes every tree. -/
theorem sub_var (t : RawTree P K) : sub b (fun j => .var j) t = t := by
  refine fold_self b (fun σ : ℕ → RawTree P K => ∀ j, σ j = .var j) (fun σ j h => h j)
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun σ n h j => ?_) t _ fun _ => rfl
  simp only [liftSub]
  by_cases hj : j < n
  · simp [hj]
  · simp only [hj, ite_false, h, rename_var]
    rw [Nat.sub_add_cancel (Nat.le_of_not_lt hj)]

theorem rename_id (t : RawTree P K) : rename b (fun j => j) t = t :=
  (rename_eq_sub b _ t).trans (sub_var b t)

/-- Substitution after a shift. -/
theorem sub_rename (r : ℕ → ℕ) (σ : ℕ → RawTree P K) (t : RawTree P K) :
    sub b σ (rename b r t) = sub b (fun j => σ (r j)) t := by
  refine fold_fold b (fun s t u => ∀ j, u j = t (s j)) (fun s t u j h => (h j).symm)
    (fun _ _ _ _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl) (fun s t u n h j => ?_)
    t _ _ _ fun _ => rfl
  simp only [liftRen, liftSub]
  by_cases hj : j < n
  · simp [hj]
  · simp [hj, h]

/-- A shift after substitution. -/
theorem rename_sub (r : ℕ → ℕ) (σ : ℕ → RawTree P K) (t : RawTree P K) :
    rename b r (sub b σ t) = sub b (fun j => rename b r (σ j)) t := by
  refine fold_fold b (fun s t u => ∀ j, u j = rename b t (s j)) (fun s t u j h => ?_)
    (fun _ _ _ _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl) (fun s t u n h j => ?_)
    t _ _ _ fun _ => rfl
  · exact (h j).symm
  change liftSub b u n j = rename b (liftRen t n) (liftSub b s n j)
  simp only [liftSub]
  by_cases hj : j < n
  · simp [hj, liftRen]
  · simp only [hj, ite_false, h, rename_rename]
    refine congrArg (fun r => rename b r (s (j - n))) (funext fun k => ?_)
    simp [liftRen]

/-- **Associativity.** Two substitutions compose. -/
theorem sub_sub (σ τ : ℕ → RawTree P K) (t : RawTree P K) :
    sub b τ (sub b σ t) = sub b (fun j => sub b τ (σ j)) t := by
  refine fold_fold b (fun s t u => ∀ j, u j = sub b t (s j)) (fun s t u j h => ?_)
    (fun _ _ _ _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl) (fun s t u n h j => ?_)
    t _ _ _ fun _ => rfl
  · exact (h j).symm
  change liftSub b u n j = sub b (liftSub b t n) (liftSub b s n j)
  simp only [liftSub]
  by_cases hj : j < n
  · simp [hj, liftSub]
  · simp only [hj, ite_false, h, sub_rename, rename_sub]
    refine congrArg (fun r => sub b r (s (j - n))) (funext fun k => ?_)
    simp [liftSub]

/-! ### Finite data for shifts and substitutions -/

/-- The shift by `n` of the variables that are not below the cutoff `d`. -/
def shift (n d : ℕ) (t : RawTree P K) : RawTree P K :=
  fold b ⟨fun s j => .var (if decide (j < s.2) then j else j + s.1), fun _ i x => .lit i x,
    fun _ c ts => .node c ts, fun s k => (s.1, s.2 + k)⟩ (n, d) t

theorem shift_eq_rename (n d : ℕ) (t : RawTree P K) :
    shift b n d t = rename b (fun j => if j < d then j else j + n) t := by
  refine fold_congr b (fun (s : ℕ × ℕ) (r : ℕ → ℕ) => ∀ j, r j = if j < s.2 then j else j + s.1)
    (fun s r j h => ?_) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) (fun s r k h j => ?_)
    t _ _ fun _ => rfl
  · simp [h]
  · simp only [liftRen, h]
    split_ifs <;> omega

theorem shift_zero_cutoff (n : ℕ) (t : RawTree P K) : shift b n 0 t = rename b (· + n) t := by
  rw [shift_eq_rename]
  exact congrArg (fun r => rename b r t) (funext fun j => by simp)

/-- A finite substitution `(σ₀, …, σₙ₋₁; m)`: the variable `j < n` goes to `σⱼ`, and a variable
`j ≥ n` outside the tuple to the variable `j - n + m`. -/
abbrev Subst (P : I → Type w₂) (K : Type w₃) := List (RawTree P K) × ℕ

/-- The tree supplied for a variable. -/
def at' (m : ℕ) : List (RawTree P K) → ℕ → RawTree P K
  | [], j => .var (j + m)
  | t :: _, 0 => t
  | _ :: l, j + 1 => at' m l j

/-- The assignment of a finite substitution. -/
def Subst.fn (σ : Subst P K) (j : ℕ) : RawTree P K := at' σ.2 σ.1 j

/-- The first `n` variables. -/
def varTuple (n : ℕ) : List (RawTree P K) := (List.range n).map .var

/-- A finite substitution under `n` binders. -/
def Subst.lift (σ : Subst P K) (n : ℕ) : Subst P K :=
  (varTuple n ++ σ.1.map (shift b n 0), σ.2 + n)

/-- Substitution of a finite tuple. -/
def subst (σ : Subst P K) (t : RawTree P K) : RawTree P K :=
  fold b ⟨Subst.fn, fun _ i x => .lit i x, fun _ c ts => .node c ts, Subst.lift b⟩ σ t

/-- The identity tuple on `n` variables. -/
def identity (n : ℕ) : Subst P K := (varTuple n, n)

/-- Composition of finite substitutions, first `σ` and then `τ`. -/
def composite (σ τ : Subst P K) : Subst P K :=
  (σ.1.map (subst b τ) ++ τ.1.drop σ.2, τ.2 + (σ.2 - τ.1.length))

theorem at'_append (m : ℕ) (l l' : List (RawTree P K)) (j : ℕ) :
    at' m (l ++ l') j = if h : j < l.length then l[j] else at' m l' (j - l.length) := by
  induction l generalizing j with
  | nil => simp
  | cons t l ih =>
    cases j with
    | zero => simp [at']
    | succ j => simp [at', ih]

theorem at'_map {f : RawTree P K → RawTree P K} {m n : ℕ}
    (hf : ∀ i, f (.var (i + m)) = .var (i + n)) (l : List (RawTree P K)) (j : ℕ) :
    at' n (l.map f) j = f (at' m l j) := by
  induction l generalizing j with
  | nil => exact (hf j).symm
  | cons t l ih => cases j <;> simp [at', ih]

theorem at'_drop (m k : ℕ) (l : List (RawTree P K)) (j : ℕ) :
    at' (m + (k - l.length)) (l.drop k) j = at' m l (k + j) := by
  induction k generalizing l with
  | zero => simp
  | succ k ih =>
    cases l with
    | nil => simp only [List.drop_nil, at', List.length_nil]; congr 1; omega
    | cons t l =>
      rw [List.drop_succ_cons, List.length_cons, Nat.add_sub_add_right, ih l,
        show k + 1 + j = (k + j) + 1 by omega]
      rfl

theorem fn_lift (σ : Subst P K) (n : ℕ) : (σ.lift b n).fn = liftSub b σ.fn n := by
  funext j
  rw [Subst.fn, Subst.lift, at'_append]
  simp only [varTuple, List.length_map, List.length_range, List.getElem_map, List.getElem_range,
    liftSub, dite_eq_ite]
  split
  · rfl
  · rw [at'_map (f := shift b n 0) (m := σ.2) fun i => ?_, shift_zero_cutoff]
    · rfl
    · rw [shift_zero_cutoff, rename_var]; congr 1; omega

/-- Substitution of a finite tuple is substitution of its assignment. -/
theorem subst_eq_sub (σ : Subst P K) (t : RawTree P K) : subst b σ t = sub b σ.fn t := by
  refine fold_congr b (fun (σ : Subst P K) (f : ℕ → RawTree P K) => f = σ.fn)
    (fun σ f j h => by rw [h]) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
    (fun σ f n h => ?_) t _ _ rfl
  rw [h, fn_lift]

theorem fn_identity (n : ℕ) : (identity n : Subst P K).fn = fun j => .var j := by
  funext j
  have h := at'_append n (varTuple n : List (RawTree P K)) [] j
  rw [List.append_nil] at h
  rw [Subst.fn, identity, h]
  simp only [varTuple, List.length_map, List.length_range, List.getElem_map, List.getElem_range,
    at', dite_eq_ite]
  split
  · rfl
  · congr 1; omega

theorem fn_composite (σ τ : Subst P K) :
    (composite b σ τ).fn = fun j => subst b τ (σ.fn j) := by
  funext j
  simp only [Subst.fn, composite, at'_append, List.length_map, List.getElem_map]
  have h := at'_append σ.2 σ.1 [] j
  rw [List.append_nil] at h
  rw [h]
  split
  · rfl
  · rw [at'_drop, at', subst_eq_sub, sub_at_var, Subst.fn, Nat.add_comm]

/-- **The identity law** for finite substitutions. -/
theorem subst_identity (n : ℕ) (t : RawTree P K) : subst b (identity n) t = t := by
  rw [subst_eq_sub, fn_identity, sub_var]

/-- **The associativity law** for finite substitutions. -/
theorem subst_subst (σ τ : Subst P K) (t : RawTree P K) :
    subst b τ (subst b σ t) = subst b (composite b σ τ) t := by
  rw [subst_eq_sub, subst_eq_sub, sub_sub, subst_eq_sub, fn_composite]
  exact congrArg (fun f => sub b f t) (funext fun j => (subst_eq_sub b τ _).symm)

/-- Composition of finite substitutions is associative as an assignment of variables. -/
theorem composite_assoc (σ τ υ : Subst P K) :
    (composite b (composite b σ τ) υ).fn = (composite b σ (composite b τ υ)).fn := by
  rw [fn_composite, fn_composite, fn_composite]
  exact funext fun j => subst_subst b τ υ _

/-- **The shift equation**: shifting the substituted trees is shifting the result. -/
theorem shift_subst (n : ℕ) (σ : Subst P K) (t : RawTree P K) :
    shift b n 0 (subst b σ t) = subst b (σ.1.map (shift b n 0), σ.2 + n) t := by
  rw [shift_zero_cutoff, subst_eq_sub, rename_sub, subst_eq_sub]
  refine congrArg (fun f => sub b f t) (funext fun j => ?_)
  change rename b (· + n) (at' σ.2 σ.1 j) = at' (σ.2 + n) (σ.1.map (shift b n 0)) j
  rw [at'_map (f := shift b n 0) (m := σ.2) fun i => ?_, shift_zero_cutoff]
  · rw [shift_zero_cutoff, rename_var]; congr 1; omega

/-- **The shift equation**: a shifted variable is not affected by the tuple of the new variables. -/
theorem subst_shift (l : List (RawTree P K)) (m : ℕ) (t : RawTree P K) :
    subst b (l, m) (shift b l.length 0 t) = shift b m 0 t := by
  rw [shift_zero_cutoff, shift_zero_cutoff, subst_eq_sub, sub_rename, rename_eq_sub]
  refine congrArg (fun f => sub b f t) (funext fun j => ?_)
  have h := at'_append m l [] (j + l.length)
  rw [List.append_nil] at h
  rw [Subst.fn, h, dite_eq_right (by omega), Nat.add_sub_cancel]
  rfl

end RawTree

/-! ## Names and trackers -/

namespace Programs

open RawTree

variable {A : Type u} {p : RelativePCA A}
variable {I : Type w₁} {P : I → Type w₂} {K : Type w₃}
variable [Named p I] [∀ i, Named p (P i)] [Named p K]

variable (p) in
/-- The tag of a variable leaf. -/
def varTag : A := p.pair (numeral p 0) p.k

variable (p) in
/-- The tag `litᵢ` of a literal leaf. -/
def litTag (i : I) : A := p.pair (numeral p 1) (name p i)

variable (p) in
/-- The tag of a compound node. -/
def nodeTag (c : K) : A := p.pair (numeral p 2) (name p c)

variable (p) in
/-- The naming map of finite trees. -/
def treeName (t : RawTree P K) : A :=
  fold (fun _ => []) (⟨fun _ j => p.pair (varTag p) (numeral p j),
    fun _ i x => p.pair (litTag p i) (name p x), fun _ c l => p.pair (nodeTag p c) (listName p l),
    fun _ _ => ()⟩ : Alg P K Unit A) () t

instance : Named p (RawTree P K) := ⟨treeName p⟩

/-- A variable leaf has its tag paired with a numeral. -/
theorem name_var (j : ℕ) : name p (.var j : RawTree P K) = p.pair (varTag p) (numeral p j) := rfl

/-- A literal leaf labelled `x ∈ Pᵢ` has the name `⟨litᵢ, ε(x)⟩`. -/
theorem name_lit (i : I) (x : P i) :
    name p (.lit i x : RawTree P K) = p.pair (litTag p i) (name p x) := rfl

/-- A compound node has its tag paired with the finite list of the names of its children. -/
theorem name_node (c : K) (ts : List (RawTree P K)) :
    name p (.node c ts : RawTree P K) = p.pair (nodeTag p c) (name p ts) := by
  have key : ∀ (ts : List (RawTree P K)) (ns : List ℕ), foldList (fun _ => [])
      (⟨fun _ j => p.pair (varTag p) (numeral p j), fun _ i x => p.pair (litTag p i) (name p x),
        fun _ c l => p.pair (nodeTag p c) (listName p l), fun _ _ => ()⟩ : Alg P K Unit A)
          () ns ts = ts.map (name p) := by
    intro ts
    induction ts with
    | nil => intros; rfl
    | cons t ts ih => intro ns; rw [foldList, ih]; rfl
  change p.pair (nodeTag p c) (listName p (foldList _ _ _ _ ts)) = _
  rw [key]
  rfl

variable (p P K) in
/-- **The partitioned assembly of finite trees.** -/
def treeAssembly : EffectiveTopos.Assembly.{u, max w₁ w₂ w₃} p := assemblyOf p (RawTree P K)

instance : EffectiveTopos.Assembly.IsPartitioned (treeAssembly p P K) :=
  inferInstanceAs (EffectiveTopos.Assembly.IsPartitioned (assemblyOf p (RawTree P K)))

/-! ### The constructors -/

theorem tracked_var : Tracked p (fun j : ℕ => (.var j : RawTree P K)) :=
  (Realized.pair (Realized.const (c := varTag p) (by unfold varTag; permitted))
    Realized.name).congr fun j => by rw [Part.bind_some, Part.map_some]; rfl

theorem tracked_lit : Tracked p (fun z : Σ i, P i => (.lit z.1 z.2 : RawTree P K)) :=
  (Realized.pair (Realized.pair (Realized.const (numeral_mem p 1))
    (Realized.call (f := fun _ => (p.first : Raw p)) (Realized.const RelativePCA.first_mem)
      Tracked.id)) (Realized.call (f := fun _ => (p.second : Raw p))
        (Realized.const RelativePCA.second_mem) Tracked.id)).congr fun ⟨i, x⟩ => by
    simp [name_lit, litTag]

theorem tracked_node : Tracked p (fun z : K × List (RawTree P K) => RawTree.node z.1 z.2) :=
  (Realized.pair (Realized.pair (Realized.const (numeral_mem p 2)) (Tracked.raw.comp Tracked.fst))
    (Tracked.raw.comp Tracked.snd)).congr fun ⟨c, ts⟩ => by
      simp [name_node, nodeTag]

/-! ### Case distinction -/

/-- The kind of a tree: `0` for a variable, `1` for a literal, `2` for a compound node. -/
def kind : RawTree P K → ℕ
  | .var _ => 0
  | .lit _ _ => 1
  | .node _ _ => 2

/-- The second component of the tag, as an element of the algebra. -/
def index (p : RelativePCA A) [Named p I] [Named p K] : RawTree P K → Raw p
  | .var _ => p.k
  | .lit i _ => name p i
  | .node c _ => name p c

/-- The data of a tree, as an element of the algebra. -/
def content (p : RelativePCA A) [Named p I] [∀ i, Named p (P i)] [Named p K] :
    RawTree P K → Raw p
  | .var j => numeral p j
  | .lit _ x => name p x
  | .node _ ts => name p ts

theorem name_eq_pair (t : RawTree P K) :
    name p t = p.pair (p.pair (numeral p (kind t)) (index p t)) (content p t) := by
  cases t with
  | var j => rfl
  | lit i x => rfl
  | node c ts => exact name_node c ts

theorem tracked_kind : Tracked p (kind : RawTree P K → ℕ) :=
  ⟨p.compose p.first p.first, by permitted, fun t => by
    rw [name_eq_pair, p.app_compose, p.first_pair, Part.bind_some, p.first_pair]; rfl⟩

theorem tracked_index : Tracked p (index p : RawTree P K → Raw p) :=
  ⟨p.compose p.second p.first, by permitted, fun t => by
    rw [name_eq_pair, p.app_compose, p.first_pair, Part.bind_some, p.second_pair]; rfl⟩

theorem tracked_content : Tracked p (content p : RawTree P K → Raw p) :=
  ⟨p.second, by permitted, fun t => by rw [name_eq_pair, p.second_pair]; rfl⟩

variable {X : Type w} [Named p X]

/-- Case distinction on a tree. A literal name is passed on and not inspected. -/
theorem Realized.treeCases {φ₀ : X × ℕ → Part A} {φ₁ : X × (Σ i, P i) → Part A}
    {φ₂ : X × (K × List (RawTree P K)) → Part A} (h₀ : Realized p φ₀) (h₁ : Realized p φ₁)
    (h₂ : Realized p φ₂) : Realized p fun z : X × RawTree P K =>
      match z.2 with
      | .var j => φ₀ (z.1, j)
      | .lit i x => φ₁ (z.1, ⟨i, x⟩)
      | .node c ts => φ₂ (z.1, (c, ts)) := by
  obtain ⟨r, hr, e₀⟩ := h₀
  obtain ⟨s, hs, e₁⟩ := h₁
  obtain ⟨t, ht, e₂⟩ := h₂
  have hk : Tracked p (fun z : X × RawTree P K => kind z.2) := tracked_kind.comp Tracked.snd
  have hi : Tracked p (fun z : X × RawTree P K => index p z.2) := tracked_index.comp Tracked.snd
  have hc : Tracked p (fun z : X × RawTree P K => content p z.2) :=
    tracked_content.comp Tracked.snd
  refine (Realized.ite (tracked_isZero.comp hk)
    (Realized.call (f := fun _ => (r : Raw p)) (Realized.const hr) (Tracked.fst.pair hc))
    (Realized.ite (tracked_isZero.comp (Tracked.pred.comp hk))
      (Realized.call (f := fun _ => (s : Raw p)) (Realized.const hs)
        (Tracked.fst.pair (hi.pair hc)))
      (Realized.call (f := fun _ => (t : Raw p)) (Realized.const ht)
        (Tracked.fst.pair (hi.pair hc))))).congr fun ⟨x, y⟩ => ?_
  cases y with
  | var j => exact e₀ (x, j)
  | lit i y => exact e₁ (x, ⟨i, y⟩)
  | node c ts => exact e₂ (x, (c, ts))

/-! ### Structural recursion with one tracker -/

theorem Realized.consName {φ ψ : X → Part A} (hφ : Realized p φ) (hψ : Realized p ψ) :
    Realized p fun x => (φ x).bind fun a => (ψ x).bind fun l =>
      Part.some (p.pair p.falsehood (p.pair a l)) :=
  (Realized.pair (Realized.const RelativePCA.falsehood_mem) (Realized.pair hφ hψ)).congr
    fun x => by
      simp only [Part.bind_some, ← Part.bind_some_eq_map, Part.bind_assoc]

theorem tracked_headD : Tracked p (fun l : List ℕ => l.headD 0) :=
  ((Realized.listCases (X := Unit) (φ₀ := fun _ => Part.some (numeral p 0))
    (φ₁ := fun w => Part.some (name p w.2.1)) (Realized.const (numeral_mem p 0))
    (Tracked.fst.comp Tracked.snd)).comp (f := fun l : List ℕ => ((), l))
      ((Tracked.const (y := ()) p.k_mem).pair Tracked.id)).congr fun l => by cases l <;> rfl

variable {S : Type w₄} [Named p S] {b : K → List ℕ}

/-- The calls of the code `r` at the children `ts`, with binding numbers `ns` and parameters
`d(s, n)`, have the values `ys`. -/
inductive Calls (p : RelativePCA A) [Named p I] [∀ i, Named p (P i)] [Named p K] [Named p S]
    (d : S × ℕ → S) (r : A) (s : S) : List ℕ → List (RawTree P K) → List A → Prop
  | nil (ns : List ℕ) : Calls p d r s ns [] []
  | cons {ns : List ℕ} {t : RawTree P K} {ts : List (RawTree P K)} {y : A} {ys : List A}
      (h : p.app r (name p (d (s, ns.headD 0), t)) = Part.some y)
      (hs : Calls p d r s ns.tail ts ys) : Calls p d r s ns (t :: ts) (y :: ys)

variable (P K) in
/-- One permitted code makes the calls of a supplied code at all children. -/
theorem exists_traverse {d : S × ℕ → S} (hd : Tracked p d) :
    ∃ v ∈ p.permitted, ∀ (r : A) (s : S) (ns : List ℕ) (ts : List (RawTree P K)) (ys : List A),
      Calls p d r s ns ts ys →
        p.app v (p.pair (p.pair r (name p s)) (p.pair (name p ns) (name p ts))) =
          Part.some (listName p ys) := by
  let X := Raw p × ((Raw p × S) × List ℕ)
  have h₁ : Realized p fun w : X × (RawTree P K × List (RawTree P K)) =>
      (p.app w.1.2.1.1 (name p (d (w.1.2.1.2, w.1.2.2.headD 0), w.2.1))).bind fun y =>
        (p.app w.1.1 (name p (w.1.2.1, (w.1.2.2.tail, w.2.2)))).bind fun l =>
          Part.some (p.pair p.falsehood (p.pair y l)) := by
    have k₁ : Tracked p (fun w : X × (RawTree P K × List (RawTree P K)) => w.1.2.1) :=
      Tracked.fst.comp (Tracked.snd.comp Tracked.fst)
    have k₂ : Tracked p (fun w : X × (RawTree P K × List (RawTree P K)) => w.1.2.2) :=
      Tracked.snd.comp (Tracked.snd.comp Tracked.fst)
    exact Realized.consName (Realized.call (Tracked.fst.comp k₁)
      ((hd.comp ((Tracked.snd.comp k₁).pair (tracked_headD.comp k₂))).pair
        (Tracked.fst.comp Tracked.snd)))
      (Realized.call (Tracked.fst.comp Tracked.fst) (k₁.pair ((Tracked.tail.comp k₂).pair
        (Tracked.snd.comp Tracked.snd))))
  have h₀ : Realized p fun _ : X => Part.some (listName p []) :=
    Realized.const (RelativePCA.pair_mem p.k_mem p.k_mem)
  obtain ⟨v, hv, e⟩ := ((Realized.listCases h₀ h₁).comp
    (X := Raw p × ((Raw p × S) × (List ℕ × List (RawTree P K))))
    (f := fun w => ((w.1, (w.2.1, w.2.2.1)), w.2.2.2))
    ((Tracked.fst.pair ((Tracked.fst.comp Tracked.snd).pair
      (Tracked.fst.comp (Tracked.snd.comp Tracked.snd)))).pair
        (Tracked.snd.comp (Tracked.snd.comp Tracked.snd)))).fix
  refine ⟨v, hv, fun r s ns ts ys h => ?_⟩
  induction h with
  | nil ns => exact e (((r : Raw p), s), (ns, []))
  | @cons ns t ts y ys h _ ih =>
    refine (e (((r : Raw p), s), (ns, t :: ts))).trans ?_
    change (p.app r (name p (d (s, ns.headD 0), t))).bind (fun y =>
      (p.app v (p.pair (p.pair r (name p s)) (p.pair (name p ns.tail) (name p ts)))).bind
        fun l => Part.some (p.pair p.falsehood (p.pair y l))) = _
    rw [h, Part.bind_some, ih, Part.bind_some]
    rfl

/-- **Finite structural recursion** has one tracker in `B`, also when the data are partial. The
parameter `d(s, n)` is used under `n` binders. -/
theorem exists_treeCode {d : S × ℕ → S} (hd : Tracked p d) (hb : Tracked p b) {tv tl tn : A}
    (hv : tv ∈ p.permitted) (hl : tl ∈ p.permitted) (hn : tn ∈ p.permitted) :
    ∃ r ∈ p.permitted,
      (∀ (s : S) (j : ℕ), p.app r (name p (s, (.var j : RawTree P K))) =
        p.app tv (name p (s, j))) ∧
      (∀ (s : S) (i : I) (x : P i), p.app r (name p (s, (.lit i x : RawTree P K))) =
        p.app tl (name p (s, (⟨i, x⟩ : Σ i, P i)))) ∧
      ∀ (s : S) (c : K) (ts : List (RawTree P K)) (ys : List A), Calls p d r s (b c) ts ys →
        p.app r (name p (s, RawTree.node c ts)) =
          p.app tn (p.pair (name p s) (p.pair (name p c) (listName p ys))) := by
  obtain ⟨v, hv', ev⟩ := exists_traverse P K hd
  let X := Raw p × S
  have h₀ : Realized p fun w : X × ℕ => p.app tv (name p (w.1.2, w.2)) :=
    Realized.call (f := fun _ => (tv : Raw p)) (Realized.const hv)
      ((Tracked.snd.comp Tracked.fst).pair Tracked.snd)
  have h₁ : Realized p fun w : X × (Σ i, P i) => p.app tl (name p (w.1.2, w.2)) :=
    Realized.call (f := fun _ => (tl : Raw p)) (Realized.const hl)
      ((Tracked.snd.comp Tracked.fst).pair Tracked.snd)
  have h₂ : Realized p fun w : X × (K × List (RawTree P K)) =>
      ((p.app v (name p (w.1, (b w.2.1, w.2.2)))).bind fun l =>
        Part.some (p.pair (name p w.2.1) l)).bind fun l =>
          p.app tn (p.pair (name p w.1.2) l) := by
    refine Realized.bindCode ?_ (Tracked.snd.comp Tracked.fst) hn
    exact (Realized.pair (Tracked.raw.comp (Tracked.fst.comp Tracked.snd))
      (Realized.call (f := fun _ => (v : Raw p)) (Realized.const hv')
        (Tracked.fst.pair ((hb.comp (Tracked.fst.comp Tracked.snd)).pair
          (Tracked.snd.comp Tracked.snd))))).congr fun w => by
            rw [Part.bind_some, ← Part.bind_some_eq_map]; rfl
  obtain ⟨r, hr, e⟩ := ((Realized.treeCases h₀ h₁ h₂).comp
    (X := Raw p × (S × RawTree P K)) (f := fun w => ((w.1, w.2.1), w.2.2))
    ((Tracked.fst.pair (Tracked.fst.comp Tracked.snd)).pair (Tracked.snd.comp Tracked.snd))).fix
  refine ⟨r, hr, fun s j => e (s, .var j), fun s i x => e (s, .lit i x), fun s c ts ys h => ?_⟩
  refine (e (s, .node c ts)).trans ?_
  change ((p.app v (p.pair (p.pair r (name p s)) (p.pair (name p (b c)) (name p ts)))).bind
    fun l => Part.some (p.pair (name p c) l)).bind (fun l => p.app tn (p.pair (name p s) l)) = _
  rw [ev r s _ ts ys h, Part.bind_some, Part.bind_some]

/-- **Finite structural recursion is tracked**, jointly in the parameter and the tree. -/
theorem Tracked.fold {Y : Type w₅} [Named p Y] (hb : Tracked p b) {α : Alg P K S Y}
    (hv : Tracked p (fun z : S × ℕ => α.var z.1 z.2))
    (hl : Tracked p (fun z : S × (Σ i, P i) => α.lit z.1 z.2.1 z.2.2))
    (hn : Tracked p (fun z : S × (K × List Y) => α.node z.1 z.2.1 z.2.2))
    (hd : Tracked p (fun z : S × ℕ => α.down z.1 z.2)) :
    Tracked p (fun z : S × RawTree P K => RawTree.fold b α z.1 z.2) := by
  obtain ⟨tv, mv, ev⟩ := hv
  obtain ⟨tl, ml, el⟩ := hl
  obtain ⟨tn, mn, en⟩ := hn
  obtain ⟨r, hr, e₀, e₁, e₂⟩ := exists_treeCode (P := P) hd hb mv ml mn
  refine ⟨r, hr, fun ⟨s, t⟩ => ?_⟩
  induction t using RawTree.induct generalizing s with
  | var j => exact (e₀ s j).trans (ev (s, j))
  | lit i x => exact (e₁ s i x).trans (el (s, ⟨i, x⟩))
  | node c ts ih =>
    have key : ∀ (ts : List (RawTree P K)) (ns : List ℕ),
        (∀ t ∈ ts, ∀ s, p.app r (name p (s, t)) = Part.some (name p (RawTree.fold b α s t))) →
          Calls p (fun z : S × ℕ => α.down z.1 z.2) r s ns ts
            ((RawTree.foldList b α s ns ts).map (name p)) := by
      intro ts
      induction ts with
      | nil => intro ns _; exact .nil ns
      | cons t ts iht =>
        intro ns hs
        exact .cons (hs t List.mem_cons_self _)
          (iht _ fun t' ht' => hs t' (List.mem_cons_of_mem _ ht'))
    exact (e₂ s c ts _ (key ts _ fun t ht s => ih t ht s)).trans
      (en (s, (c, RawTree.foldList b α s (b c) ts)))

/-! ### Shifting, substitution and composition are tracked -/

section Operations

variable (hb : Tracked p b)

omit [Named p S] in
private theorem tracked_node' : Tracked p (fun z : X × (K × List (RawTree P K)) =>
    RawTree.node z.2.1 z.2.2) :=
  Tracked.comp (g := fun z : K × List (RawTree P K) => RawTree.node z.1 z.2) tracked_node
    Tracked.snd

private theorem tracked_lit' : Tracked p (fun z : X × (Σ i, P i) =>
    (.lit z.2.1 z.2.2 : RawTree P K)) :=
  Tracked.comp (g := fun z : Σ i, P i => (.lit z.1 z.2 : RawTree P K)) tracked_lit Tracked.snd

include hb in
/-- **Finite variable shifting has a tracker in `B`.** -/
theorem tracked_shift :
    Tracked p (fun z : (ℕ × ℕ) × RawTree P K => shift b z.1.1 z.1.2 z.2) := by
  refine Tracked.fold hb ?_ tracked_lit' tracked_node' ?_
  · refine tracked_var.comp (Tracked.ite (Tracked.lt.comp
      ((Tracked.snd.comp Tracked.fst).pair Tracked.snd)) Tracked.snd ?_)
    exact Tracked.add.comp (Tracked.snd.pair (Tracked.fst.comp Tracked.fst))
  · exact (Tracked.fst.comp Tracked.fst).pair
      (Tracked.add.comp ((Tracked.snd.comp Tracked.fst).pair Tracked.snd))

/-- The tree supplied for a variable is tracked. -/
theorem tracked_fn : Tracked p (fun z : Subst P K × ℕ => z.1.fn z.2) := by
  have h : Tracked p (fun z : (ℕ × ℕ) × List (RawTree P K) => at' z.1.1 z.2 z.1.2) := by
    refine Tracked.listRec (z := fun s => .var (s.2 + s.1))
      (c := fun w => if (w.1.1.2 == 0) then w.1.2 else w.2) (d := fun w => (w.1.1, w.1.2.pred))
      (tracked_var.comp (Tracked.add.comp (Tracked.snd.pair Tracked.fst)))
      (Tracked.ite (tracked_isZero.comp (Tracked.snd.comp (Tracked.fst.comp Tracked.fst)))
        (Tracked.snd.comp Tracked.fst) Tracked.snd)
      ((Tracked.fst.comp Tracked.fst).pair (Tracked.pred.comp (Tracked.snd.comp Tracked.fst)))
      (fun _ => rfl) ?_
    rintro ⟨m, _ | j⟩ t l <;> rfl
  exact Tracked.comp (g := fun z : (ℕ × ℕ) × List (RawTree P K) => at' z.1.1 z.2 z.1.2) h
    (((Tracked.snd.comp Tracked.fst).pair Tracked.snd).pair (Tracked.fst.comp Tracked.fst))

theorem tracked_varTuple : Tracked p (varTuple : ℕ → List (RawTree P K)) := by
  have h : Tracked p (fun z : Unit × ℕ => (varTuple z.2 : List (RawTree P K))) := by
    refine Tracked.natRec (z := fun _ => []) (c := fun w => w.2 ++ [.var w.1.2])
      (d := fun w => w.1) tracked_nil ?_ Tracked.fst (fun _ => rfl) fun _ n => ?_
    · exact Tracked.comp (g := fun z : List (RawTree P K) × List (RawTree P K) => z.2 ++ z.1)
        Tracked.append ((Tracked.cons (tracked_var.comp (Tracked.snd.comp Tracked.fst))
          tracked_nil).pair Tracked.snd)
    · simp [varTuple, List.range_succ]
  exact Tracked.comp h ((Tracked.const (y := ()) p.k_mem).pair Tracked.id)

include hb in
theorem tracked_lift : Tracked p (fun z : Subst P K × ℕ => z.1.lift b z.2) := by
  have h : Tracked p (fun z : Subst P K × ℕ => z.1.1.map fun t => shift b z.2 0 t) :=
    Tracked.comp (g := fun z : ℕ × List (RawTree P K) => z.2.map fun t => shift b z.1 0 t)
      (Tracked.listMap (f := fun z : ℕ × RawTree P K => shift b z.1 0 z.2)
        (Tracked.comp (g := fun z : (ℕ × ℕ) × RawTree P K => shift b z.1.1 z.1.2 z.2)
          (tracked_shift hb) ((Tracked.fst.pair (Tracked.const (numeral_mem p 0))).pair
            Tracked.snd)))
      (Tracked.snd.pair (Tracked.fst.comp Tracked.fst))
  exact Tracked.pair (Tracked.comp
    (g := fun z : List (RawTree P K) × List (RawTree P K) => z.2 ++ z.1) Tracked.append
      (h.pair (tracked_varTuple.comp Tracked.snd)))
    (Tracked.add.comp ((Tracked.snd.comp Tracked.fst).pair Tracked.snd))

include hb in
/-- **Substitution has a tracker in `B`**, jointly in the finite tuple and the tree. -/
theorem tracked_subst : Tracked p (fun z : Subst P K × RawTree P K => subst b z.1 z.2) :=
  Tracked.fold hb tracked_fn tracked_lit' tracked_node' (tracked_lift hb)

theorem tracked_drop : Tracked p (fun z : List X × ℕ => z.1.drop z.2) :=
  Tracked.natRec (z := fun l => l) (c := fun w => w.2) (d := fun w => w.1.tail) Tracked.id
    Tracked.snd (Tracked.tail.comp Tracked.fst) (fun _ => rfl) fun l n => by cases l <;> simp

theorem tracked_length : Tracked p (fun l : List X => l.length) := by
  have h : Tracked p (fun z : Unit × List X => z.2.length) :=
    Tracked.listRec (z := fun _ => 0) (c := fun w => w.2.succ) (d := fun w => w.1)
      (Tracked.const (numeral_mem p 0)) (Tracked.succ.comp Tracked.snd) Tracked.fst
      (fun _ => rfl) fun _ _ _ => rfl
  exact h.comp ((Tracked.const (y := ()) p.k_mem).pair Tracked.id)

theorem tracked_monus : Tracked p (fun z : ℕ × ℕ => z.1 - z.2) :=
  Tracked.natRec (z := fun m => m) (c := fun w => w.2.pred) (d := fun w => w.1) Tracked.id
    (Tracked.pred.comp Tracked.snd) Tracked.fst (fun _ => rfl) fun _ _ => rfl

include hb in
/-- Composition of finite substitutions has a tracker in `B`. -/
theorem tracked_composite :
    Tracked p (fun z : Subst P K × Subst P K => composite b z.1 z.2) := by
  have h₁ : Tracked p (fun z : Subst P K × Subst P K => z.1.1.map fun t => subst b z.2 t) :=
    Tracked.comp (g := fun z : Subst P K × List (RawTree P K) => z.2.map fun t => subst b z.1 t)
      (Tracked.listMap (f := fun z : Subst P K × RawTree P K => subst b z.1 z.2)
        (tracked_subst hb)) (Tracked.snd.pair (Tracked.fst.comp Tracked.fst))
  have h₂ : Tracked p (fun z : Subst P K × Subst P K => z.2.1.drop z.1.2) :=
    Tracked.comp (g := fun z : List (RawTree P K) × ℕ => z.1.drop z.2) tracked_drop
      ((Tracked.fst.comp Tracked.snd).pair (Tracked.snd.comp Tracked.fst))
  refine Tracked.pair (Tracked.comp
    (g := fun z : List (RawTree P K) × List (RawTree P K) => z.2 ++ z.1) Tracked.append
      (h₂.pair h₁)) ?_
  exact Tracked.add.comp ((Tracked.snd.comp Tracked.snd).pair (tracked_monus.comp
    ((Tracked.snd.comp Tracked.fst).pair (tracked_length.comp (Tracked.fst.comp Tracked.snd)))))

end Operations

end Programs

end EffectiveDomainTheory
