import EffectiveDomainTheory.Programs.UniformSyntax

/-!
# Substitution and matching trees over a named signature (Proposition 40.3)

* `bindPt σ`, `mapPt f`: substitution and relabelling of trees over displayed carriers, by one
  tracker for all constructor names (`tracked_bindPt`, `tracked_mapPt`). `bindPt_eq` identifies them
  with `Syn.bind`, and `mapPt_eq` with `Syn.map`.
* `Tree.root`: the root of a tree; variables, literals and nodes are disjoint and injective.
* `exists_matchTree`: **matching trees**. Two trees `t`, `t'` with `Syn(r) t = Syn(l) t'` have the
  same shape and pairs of matching leaves. A tracked function gives the tree of pairs. It traverses
  `t` with the corresponding subtree of `t'` as its parameter.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v w w' w'' w₂ w₃

namespace EffectiveDomainTheory

open EffectiveTopos EffectiveTopos.Computability
open Programs Relative

variable {I : Type} {R : Type w₃} {G : TreeSignature I R} {P : I → Type w₂}
variable {V : G.Srt → Type w} {V' : G.Srt → Type w'} {V'' : G.Srt → Type w''}

/-! ## Substitution over displayed carriers -/

section Substitution

variable (σ : SortedPoint V → Tree G P V') (hσ : ∀ x, (σ x).sort = x.sort)

/-- **Substitution** `σ^#`. -/
def bindPt : Tree G P V → Tree G P V' := foldPt synNode (fun _ => rfl) litPt (fun _ => rfl) σ hσ

@[simp] theorem bindPt_var (x : SortedPoint V) : bindPt σ hσ (varPt x) = σ x :=
  foldPt_var _ _ _ _ _ _ _

@[simp] theorem bindPt_lit (z : Σ i, P i) : bindPt σ hσ (litPt z) = litPt z :=
  foldPt_lit _ _ _ _ _ _ _

theorem bindPt_node (z : NodeData (SortedPoint.sort (V := Syn G P V))) :
    bindPt σ hσ (synNode z) = synNode (NodeData.map (bindPt σ hσ) (fun _ => rfl) z) :=
  foldPt_node _ _ _ _ _ _ _

variable (f : SortedPoint V → SortedPoint V') (hf : ∀ x, (f x).sort = x.sort)

/-- **Relabelling** `Syn(f)`. -/
def mapPt : Tree G P V → Tree G P V' := bindPt (fun x => varPt (f x)) hf

@[simp] theorem mapPt_var (x : SortedPoint V) :
    mapPt f hf (varPt x : Tree G P V) = varPt (f x) := bindPt_var _ _ _

@[simp] theorem mapPt_lit (z : Σ i, P i) : mapPt f hf (litPt z : Tree G P V) = litPt z :=
  bindPt_lit _ _ _

theorem mapPt_node (z : NodeData (SortedPoint.sort (V := Syn G P V))) :
    mapPt f hf (synNode z) = synNode (NodeData.map (mapPt f hf) (fun _ => rfl) z) :=
  bindPt_node _ _ _

@[simp] theorem mapPt_sort (t : Tree G P V) : (mapPt f hf t).sort = t.sort := rfl

theorem Syns.toPoints_ofPoints : ∀ (l : List (Tree G P V)) {ss : List G.Srt}
    (h : l.map SortedPoint.sort = ss), (h ▸ Syns.ofPoints l : Syns G P V ss).toPoints = l := by
  rintro l _ rfl
  induction l with
  | nil => rfl
  | cons t l ih => exact congrArg (t :: ·) ih

theorem bind_toPoints (τ : ∀ s, V s → Syn G P V' s) : {ss : List G.Srt} → (ts : Syns G P V ss) →
    (Syns.bind τ ts).toPoints =
      ts.toPoints.map fun t => (⟨t.sort, Syn.bind τ t.val⟩ : Tree G P V')
  | _, .nil => rfl
  | _, .cons (s := s) t ts =>
    congrArg ((⟨s, Syn.bind τ t⟩ : Tree G P V') :: ·) (bind_toPoints τ ts)

theorem exists_toPoints (z : NodeData (SortedPoint.sort (V := Syn G P V))) :
    ∃ (r : R) (ts : Syns G P V (G.dom r)), z = ⟨(r, ts.toPoints), ts.toPoints_sort⟩ :=
  ⟨z.1.1, z.2 ▸ Syns.ofPoints z.1.2, Subtype.ext (Prod.ext rfl
    (Syns.toPoints_ofPoints z.1.2 z.2).symm)⟩

/-- Substitution over displayed carriers is `Syn.bind`. -/
theorem bindPt_eq (t : Tree G P V) :
    bindPt σ hσ t = ⟨t.sort, Syn.bind (fun s x => (σ ⟨s, x⟩).at (hσ _)) t.val⟩ := by
  induction t using Tree.induct with
  | var x => exact (bindPt_var σ hσ x).trans (SortedPoint.mk_at _ _).symm
  | lit z => exact bindPt_lit σ hσ z
  | node z ih =>
    obtain ⟨r, ts, rfl⟩ := exists_toPoints z
    have e : NodeData.map (bindPt σ hσ) (fun _ => rfl) ⟨(r, ts.toPoints), ts.toPoints_sort⟩ =
        ⟨(r, (Syns.bind (fun s x => (σ ⟨s, x⟩).at (hσ _)) ts).toPoints), Syns.toPoints_sort _⟩ :=
      Subtype.ext (Prod.ext rfl ((List.map_congr_left ih).trans
        (bind_toPoints (fun s x => (σ ⟨s, x⟩).at (hσ _)) ts).symm))
    rw [bindPt_node, synNode_toPoints, e, synNode_toPoints]
    rfl

/-- Relabelling over displayed carriers is `Syn.map`. -/
theorem mapPt_eq (t : Tree G P V) :
    mapPt f hf t = ⟨t.sort, Syn.map (fun s x => (f ⟨s, x⟩).at (hf _)) t.val⟩ := by
  refine (bindPt_eq _ _ t).trans
    (congrArg (SortedPoint.mk t.sort) (Syn.bind_congr (fun s x => ?_) _))
  have k : ∀ (z : SortedPoint V') {s : G.Srt} (h : z.sort = s),
      (varPt z : Tree G P V').at h = .var (z.at h) := by
    rintro z _ rfl; rfl
  exact k _ _

variable {f hf} in
/-- Relabelling is functorial. -/
theorem mapPt_mapPt {g : SortedPoint V' → SortedPoint V''} (hg : ∀ x, (g x).sort = x.sort)
    (t : Tree G P V) :
    mapPt g hg (mapPt f hf t) = mapPt (fun x => g (f x)) (fun x => (hg _).trans (hf x)) t := by
  refine Tree.induct (C := fun t => mapPt g hg (mapPt f hf t) =
    mapPt (fun x => g (f x)) (fun x => (hg _).trans (hf x)) t) (fun x => ?_) (fun z => ?_)
    (fun z ih => ?_) t
  · rw [mapPt_var, mapPt_var, mapPt_var]
  · rw [mapPt_lit, mapPt_lit, mapPt_lit]
  · rw [mapPt_node, mapPt_node, mapPt_node]
    refine congrArg synNode (Subtype.ext (Prod.ext rfl ?_))
    exact (List.map_map ..).trans (List.map_congr_left ih)

variable {f hf} in
theorem mapPt_congr {f' : SortedPoint V → SortedPoint V'} {hf' : ∀ x, (f' x).sort = x.sort}
    (h : ∀ x, f x = f' x) (t : Tree G P V) : mapPt f hf t = mapPt f' hf' t := by
  obtain rfl : f = f' := funext h
  rfl

/-- Relabelling along the identity. -/
theorem mapPt_id {e : SortedPoint V → SortedPoint V} (he : ∀ x, (e x).sort = x.sort)
    (h : ∀ x, e x = x) (t : Tree G P V) : mapPt e he t = t := by
  refine Tree.induct (C := fun t => mapPt e he t = t) (fun x => ?_) (fun z => ?_)
    (fun z ih => ?_) t
  · rw [mapPt_var, h]
  · rw [mapPt_lit]
  · rw [mapPt_node]
    refine congrArg synNode (Subtype.ext (Prod.ext rfl ?_))
    exact (List.map_congr_left ih).trans (List.map_id' _)

variable {A : Type u} {p : RelativePCA A} [Named p I] [∀ i, Named p (P i)] [Named p R]
variable [∀ s, Named p (V s)] [∀ s, Named p (V' s)]

theorem tracked_bindPt {σ : SortedPoint V → Tree G P V'} (hσ : ∀ x, (σ x).sort = x.sort)
    (h : Tracked p σ) : Tracked p (bindPt σ hσ) :=
  tracked_foldPt _ _ _ tracked_synNodePt tracked_litPt h

theorem tracked_mapPt {f : SortedPoint V → SortedPoint V'} (hf : ∀ x, (f x).sort = x.sort)
    (h : Tracked p f) : Tracked p (mapPt f hf : Tree G P V → Tree G P V') :=
  tracked_bindPt _ (tracked_varPt.comp h)

end Substitution

/-! ## The root of a tree -/

section Root

/-- The root of a tree: a variable, a literal or a node with its children. -/
def Tree.root : Tree G P V →
    SortedPoint V ⊕ (Σ i, P i) ⊕ NodeData (SortedPoint.sort (V := Syn G P V))
  | ⟨s, .var x⟩ => .inl ⟨s, x⟩
  | ⟨_, .lit i x⟩ => .inr (.inl ⟨i, x⟩)
  | ⟨_, .node r ts⟩ => .inr (.inr ⟨(r, ts.toPoints), ts.toPoints_sort⟩)

theorem Tree.root_var (x : SortedPoint V) : (varPt x : Tree G P V).root = .inl x := rfl

theorem Tree.root_lit (z : Σ i, P i) : (litPt z : Tree G P V).root = .inr (.inl z) := rfl

theorem Tree.root_node (z : NodeData (SortedPoint.sort (V := Syn G P V))) :
    (synNode z).root = .inr (.inr z) :=
  congrArg (fun a => Sum.inr (Sum.inr a)) (Subtype.ext (Prod.ext rfl
    (Syns.toPoints_ofPoints z.1.2 z.2)))

variable (f : SortedPoint V → SortedPoint V') (hf : ∀ x, (f x).sort = x.sort)

theorem mapPt_eq_var {t : Tree G P V} {y : SortedPoint V'} (h : mapPt f hf t = varPt y) :
    ∃ x, t = varPt x ∧ f x = y := by
  induction t using Tree.induct with
  | var x =>
    rw [mapPt_var] at h
    exact ⟨x, rfl, Sum.inl.inj (congrArg Tree.root h)⟩
  | lit z => rw [mapPt_lit] at h; exact nomatch congrArg Tree.root h
  | node z _ =>
    rw [mapPt_node] at h
    have k := congrArg Tree.root h
    rw [Tree.root_node] at k
    exact nomatch k

theorem mapPt_eq_lit {t : Tree G P V} {y : Σ i, P i}
    (h : mapPt f hf t = (litPt y : Tree G P V')) : t = litPt y := by
  induction t using Tree.induct with
  | var x => rw [mapPt_var] at h; exact nomatch congrArg Tree.root h
  | lit z =>
    rw [mapPt_lit] at h
    exact congrArg litPt (Sum.inl.inj (Sum.inr.inj (congrArg Tree.root h)))
  | node z _ =>
    rw [mapPt_node] at h
    have k := congrArg Tree.root h
    rw [Tree.root_node] at k
    exact nomatch k

theorem mapPt_eq_node {t : Tree G P V} {y : NodeData (SortedPoint.sort (V := Syn G P V'))}
    (h : mapPt f hf t = synNode y) :
    ∃ z, t = synNode z ∧ z.1.1 = y.1.1 ∧ z.1.2.map (mapPt f hf) = y.1.2 := by
  induction t using Tree.induct with
  | var x =>
    rw [mapPt_var] at h
    have k := congrArg Tree.root h
    rw [Tree.root_node] at k
    exact nomatch k
  | lit z =>
    rw [mapPt_lit] at h
    have k := congrArg Tree.root h
    rw [Tree.root_node] at k
    exact nomatch k
  | node z _ =>
    rw [mapPt_node] at h
    have k := congrArg Tree.root h
    rw [Tree.root_node, Tree.root_node] at k
    have k' := congrArg Subtype.val (Sum.inr.inj (Sum.inr.inj k))
    exact ⟨z, rfl, congrArg Prod.fst k', congrArg Prod.snd k'⟩

end Root

/-! ## Matching trees -/

section Matching

/-- The children of a raw tree. -/
def RawTree.kids {J : Type*} {Q : J → Type*} {K : Type*} : RawTree Q K → List (RawTree Q K)
  | .var _ => []
  | .lit _ _ => []
  | .node _ ts => ts

variable {A : Type u} {p : RelativePCA A}

theorem tracked_kids {J : Type} {Q : J → Type w} {K : Type w'} [Named p J] [∀ j, Named p (Q j)]
    [Named p K] : Tracked p (RawTree.kids : RawTree Q K → List (RawTree Q K)) := by
  have h : Realized p fun z : Unit × RawTree Q K => match z.2 with
      | .var _ => Part.some (name p ([] : List (RawTree Q K)))
      | .lit _ _ => Part.some (name p ([] : List (RawTree Q K)))
      | .node _ ts => Part.some (name p ts) :=
    Realized.treeCases (X := Unit) (φ₀ := fun _ => Part.some (name p ([] : List (RawTree Q K))))
      (φ₁ := fun _ => Part.some (name p ([] : List (RawTree Q K))))
      (φ₂ := fun z => Part.some (name p z.2.2)) tracked_nil tracked_nil
      (Tracked.snd.comp Tracked.snd)
  exact Realized.congr (h.comp (f := fun t : RawTree Q K => ((), t))
    ((Tracked.const (y := ()) p.k_mem).pair Tracked.id)) fun t => by cases t <;> rfl

theorem toRaw_node (z : NodeData (SortedPoint.sort (V := Syn G P V))) :
    (synNode z).val.toRaw = .node z.1.1 (z.1.2.map fun t => t.val.toRaw) := by
  have key : ∀ (l : List (Tree G P V)) {ss : List G.Srt} (h : l.map SortedPoint.sort = ss),
      (h ▸ Syns.ofPoints l : Syns G P V ss).toRaw = l.map fun t => t.val.toRaw := by
    rintro l _ rfl
    induction l with
    | nil => rfl
    | cons t l ih => exact congrArg (t.val.toRaw :: ·) ih
  exact congrArg (RawTree.node z.1.1) (key z.1.2 z.2)

variable (l r : SortedPoint V → SortedPoint V') (hl : ∀ x, (l x).sort = x.sort)
  (hr : ∀ x, (r x).sort = x.sort)

/-- **Pairs of matching leaves** `(κ, κ')` with `r κ = l κ'`, at the sort of `κ`. -/
abbrev MatchLeaf (s : G.Srt) : Type w := {m : Relative.Matching r l // m.1.1.sort = s}

variable {l r}

/-- The first leaf of a matching pair. -/
def matchFst (m : SortedPoint (MatchLeaf l r)) : SortedPoint V := m.val.1.1.1

/-- The second leaf of a matching pair. -/
def matchSnd (m : SortedPoint (MatchLeaf l r)) : SortedPoint V := m.val.1.1.2

theorem matchFst_sort (m : SortedPoint (MatchLeaf l r)) : (matchFst m).sort = m.sort := m.val.2

include hl hr in
theorem matchSnd_sort (m : SortedPoint (MatchLeaf l r)) : (matchSnd m).sort = m.sort := by
  have h := congrArg SortedPoint.sort m.val.1.2
  rw [hr, hl] at h
  exact h.symm.trans m.val.2

variable [∀ s, Named p (V s)]

theorem tracked_matchFst : Tracked p (matchFst : SortedPoint (MatchLeaf l r) → SortedPoint V) :=
  Tracked.comp (g := fun z : SortedPoint V × SortedPoint V => z.1) Tracked.fst
    (f := fun m : SortedPoint (MatchLeaf l r) => m.val.1.1) Realized.name

theorem tracked_matchSnd : Tracked p (matchSnd : SortedPoint (MatchLeaf l r) → SortedPoint V) :=
  Tracked.comp (g := fun z : SortedPoint V × SortedPoint V => z.2) Tracked.snd
    (f := fun m : SortedPoint (MatchLeaf l r) => m.val.1.1) Realized.name

variable [Named p I] [∀ i, Named p (P i)] [Named p R]

/-- The traversal descends in the second tree along the children. -/
def matchDown (z : RawTree (SynLit G P V) R × ℕ) : RawTree (SynLit G P V) R :=
  RawTree.at' 0 z.1.kids z.2

theorem tracked_matchDown : Tracked p (matchDown (G := G) (P := P) (V := V)) :=
  tracked_fn.comp (((tracked_kids.comp Tracked.fst).pair
    (Tracked.const (y := 0) (show numeral p 0 ∈ p.permitted by permitted))).pair Tracked.snd)

/-- **Matching trees**: one code computes the tree of matching pairs of leaves. -/
theorem exists_matchTree [Named p G.Srt] (hG : Relative.TrackedSignature p G) :
    ∃ e ∈ p.permitted, ∀ t t' : Tree G P V, mapPt r hr t = mapPt l hl t' →
      ∃ u : Tree G P (MatchLeaf l r), u.sort = t.sort ∧ mapPt matchFst matchFst_sort u = t ∧
        mapPt matchSnd (matchSnd_sort hl hr) u = t' ∧
        p.app e (name p (t'.val.toRaw, t.val.toRaw)) = Part.some (name p u) := by
  -- the leaves: a pair at a variable, a copy at a literal
  obtain ⟨tℓ, mℓ, eℓ⟩ : Tracked p (fun z : RawTree (SynLit G P V) R × (Σ j, SynLit G P V j) =>
      (if decide (synOptTag z.2.1 < 1) then
        p.pair (synVarTag p I) (p.pair (name p z.2.2) (content p z.1))
        else name p (RawTree.lit (K := R) z.2.1 z.2.2) : Raw p)) := by
    refine Tracked.ite (tracked_synOptTag.comp Tracked.snd) ?_
      (Tracked.raw.comp (tracked_lit.comp Tracked.snd))
    have hc : synVarTag p I ∈ p.permitted :=
      RelativePCA.pair_mem (numeral_mem p 1) (RelativePCA.pair_mem (numeral_mem p 0) p.k_mem)
    have h₁ : Tracked p (fun z : RawTree (SynLit G P V) R × (Σ j, SynLit G P V j) =>
        ((name p z.2.2 : Raw p), (content p z.1 : Raw p))) :=
      (tracked_synPayload.comp Tracked.snd).pair (tracked_content.comp Tracked.fst)
    exact (Realized.pair (Realized.const hc) h₁).congr fun z => by simp
  -- the recursion
  obtain ⟨e, me, _, e₁, e₂⟩ := exists_treeCode (p := p) (P := SynLit G P V) (K := R)
    (S := RawTree (SynLit G P V) R) (b := fun c => List.range (G.dom c).length) (d := matchDown)
    tracked_matchDown (tracked_range.comp (tracked_length.comp hG.dom)) (tv := p.k) (tl := tℓ)
    (tn := p.fanout (p.fanout (p.kApply (numeral p 2)) (p.compose p.first p.second))
      (p.compose p.second p.second)) p.k_mem mℓ (by permitted)
  refine ⟨e, me, fun t => ?_⟩
  -- the children, from a position on
  have calls : ∀ (ts ts' : List (Tree G P V)) (pre : List (RawTree (SynLit G P V) R))
      (s : RawTree (SynLit G P V) R), s.kids = pre ++ ts'.map (fun t => t.val.toRaw) →
      ts.map (mapPt r hr) = ts'.map (mapPt l hl) →
      (∀ t ∈ ts, ∀ t' : Tree G P V, mapPt r hr t = mapPt l hl t' →
        ∃ u : Tree G P (MatchLeaf l r), u.sort = t.sort ∧ mapPt matchFst matchFst_sort u = t ∧
          mapPt matchSnd (matchSnd_sort hl hr) u = t' ∧
          p.app e (name p (t'.val.toRaw, t.val.toRaw)) = Part.some (name p u)) →
      ∃ us : List (Tree G P (MatchLeaf l r)), us.map (mapPt matchFst matchFst_sort) = ts ∧
        us.map (mapPt matchSnd (matchSnd_sort hl hr)) = ts' ∧
        Calls p matchDown e s (List.range' pre.length ts.length) (ts.map fun t => t.val.toRaw)
          (us.map (name p)) := by
    intro ts
    induction ts with
    | nil =>
      intro ts' pre s _ hm _
      cases ts' with
      | nil => exact ⟨[], rfl, rfl, .nil _⟩
      | cons => exact nomatch hm
    | cons t ts ih =>
      intro ts' pre s hs hm h
      cases ts' with
      | nil => exact nomatch hm
      | cons t' ts' =>
        obtain ⟨hm₁, hm₂⟩ := List.cons.inj hm
        obtain ⟨u, _, hu₁, hu₂, hu⟩ := h t (List.mem_cons_self ..) t' hm₁
        obtain ⟨us, h₁, h₂, h₃⟩ := ih ts' (pre ++ [t'.val.toRaw]) s (by rw [hs]; simp) hm₂
          fun t ht => h t (List.mem_cons_of_mem _ ht)
        refine ⟨u :: us, by rw [List.map_cons, hu₁, h₁], by rw [List.map_cons, hu₂, h₂], ?_⟩
        refine .cons ?_ ?_
        · have hd : matchDown (s, pre.length) = t'.val.toRaw := by
            change RawTree.at' 0 s.kids pre.length = _
            rw [hs, RawTree.at'_append, dite_eq_right (lt_irrefl _), Nat.sub_self]
            rfl
          change p.app e (name p (matchDown (s, pre.length), t.val.toRaw)) = _
          rw [hd]
          exact hu
        · simpa using h₃
  induction t using Tree.induct with
  | var x =>
    intro t' h
    rw [mapPt_var] at h
    obtain ⟨y, rfl, hy⟩ := mapPt_eq_var l hl h.symm
    let m : SortedPoint (MatchLeaf l r) := ⟨x.sort, ⟨⟨(x, y), hy.symm⟩, rfl⟩⟩
    refine ⟨varPt m, rfl, mapPt_var _ _ m, mapPt_var _ _ m, ?_⟩
    exact (e₁ _ none ⟨x⟩).trans (eℓ ((varPt y : Tree G P V).val.toRaw, ⟨none, ⟨x⟩⟩))
  | lit z =>
    intro t' h
    rw [mapPt_lit] at h
    obtain rfl := mapPt_eq_lit l hl h.symm
    refine ⟨litPt z, rfl, mapPt_lit _ _ z, mapPt_lit _ _ z, ?_⟩
    exact (e₁ _ (some z.1) ⟨z.2⟩).trans (eℓ ((litPt z : Tree G P V).val.toRaw, ⟨some z.1, ⟨z.2⟩⟩))
  | node z ih =>
    intro t' h
    rw [mapPt_node] at h
    obtain ⟨z', rfl, hop, hch⟩ := mapPt_eq_node l hl h.symm
    obtain ⟨us, h₁, h₂, h₃⟩ := calls z.1.2 z'.1.2 [] (synNode z').val.toRaw
      (by rw [toRaw_node]; rfl) hch.symm ih
    have hsort : us.map SortedPoint.sort = G.dom z.1.1 := by
      rw [← z.2, ← h₁, List.map_map]
      rfl
    refine ⟨synNode ⟨(z.1.1, us), hsort⟩, rfl, ?_, ?_, ?_⟩
    · rw [mapPt_node]
      exact congrArg synNode (Subtype.ext (Prod.ext rfl h₁))
    · rw [mapPt_node]
      exact congrArg synNode (Subtype.ext (Prod.ext hop.symm h₂))
    · rw [toRaw_node z]
      refine (e₂ _ z.1.1 _ (us.map (name p)) ?_).trans ?_
      · rw [← z.length_eq, List.range_eq_range']
        exact h₃
      · have hn : name p (synNode ⟨(z.1.1, us), hsort⟩ : Tree G P (MatchLeaf l r)) =
            p.pair (nodeTag p z.1.1) (name p us) :=
          (name_synNode z.1.1 _).trans
            (congrArg (p.pair (nodeTag p z.1.1)) (name_ofPoints us hsort))
        rw [hn, p.app_fanout, p.app_fanout, p.app_kApply]
        simp only [Part.bind_some, Part.map_some, p.app_compose, p.second_pair, p.first_pair]
        rfl

end Matching

end EffectiveDomainTheory
