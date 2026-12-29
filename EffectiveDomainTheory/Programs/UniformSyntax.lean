import EffectiveDomainTheory.Programs.NamedSignatures
import EffectiveDomainTheory.Programs.SyntaxFolds

/-!
# Terms over a named signature, on names (Proposition 40.3)

The signature has named sorts, named constructors and tracked sorting data (`TrackedSignature`), and
a family is a displayed carrier `V → S`. The finite sorted trees `Syn(V)` form a displayed carrier
again, and one tracker serves all constructor names: "Universal application therefore evaluates the
supplied implementation uniformly in the operation name."

* `Tree G P V`: the trees with their sorts; `synNode`: the constructor nodes on `NodeData`;
  `Tree.induct`: induction over literals, variables and nodes.
* `foldPt`: recursion into a displayed carrier with an operation on `NodeData`; `foldPt_node`,
  `tracked_foldPt`: its clause at nodes and its tracker. `tracked_treeSort`: the sort of a tree.
* `treeAlg`: the trees as an algebra in `RT(B, A)`.
* `tree_hom_ext`: **induction**. Two maps of algebras out of the names of trees that agree on
  variables are equal. Their equalizer is covered by names, which carry the clauses again, and
  recursion is a section of the cover.
* `exists_treeFold`: **tree recursion** into every algebra in `RT(B, A)`.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v w w' w₂ w₃ w₄

namespace EffectiveDomainTheory

open EffectiveTopos EffectiveTopos.Computability
open Programs

/-! ## Elements with their sorts -/

section Points

variable {S : Type} {V : S → Type w}

/-- The element of a family member with a known sort. -/
def SortedPoint.at (z : SortedPoint V) {s : S} (h : z.sort = s) : V s := h ▸ z.val

@[simp] theorem SortedPoint.mk_at (z : SortedPoint V) {s : S} (h : z.sort = s) :
    (⟨s, z.at h⟩ : SortedPoint V) = z := by subst h; rfl

/-- The entries of a tuple with their sorts. -/
def Env.toPoints : {Γ : List S} → Env V Γ → List (SortedPoint V)
  | [], _ => []
  | s :: _, e => ⟨s, e.2⟩ :: Env.toPoints e.1

theorem Env.toPoints_sort : {Γ : List S} → (e : Env V Γ) → e.toPoints.map SortedPoint.sort = Γ
  | [], _ => rfl
  | s :: _, e => congrArg (s :: ·) (Env.toPoints_sort e.1)

end Points

variable {I : Type} {R : Type w₃} {G : TreeSignature I R} {P : I → Type w₂}

variable (G P) in
/-- **The trees with variable leaves in `V`**, with their sorts. -/
abbrev Tree (V : G.Srt → Type w) : Type (max w w₂ w₃) := SortedPoint (Syn G P V)

section Functions

variable {V : G.Srt → Type w} {V' : G.Srt → Type w'}

/-- The trees of a tuple with their sorts. -/
def Syns.toPoints : {ss : List G.Srt} → Syns G P V ss → List (Tree G P V)
  | _, .nil => []
  | _, .cons (s := s) t ts => ⟨s, t⟩ :: Syns.toPoints ts

theorem Syns.toPoints_sort : {ss : List G.Srt} → (ts : Syns G P V ss) →
    ts.toPoints.map SortedPoint.sort = ss
  | _, .nil => rfl
  | _, .cons (s := s) _ ts => congrArg (s :: ·) ts.toPoints_sort

/-- A list of trees is a tuple of its sorts. -/
def Syns.ofPoints : (l : List (Tree G P V)) → Syns G P V (l.map SortedPoint.sort)
  | [] => .nil
  | t :: l => .cons t.val (Syns.ofPoints l)

theorem Syns.ofPoints_toPoints : {ss : List G.Srt} → (ts : Syns G P V ss) →
    HEq (Syns.ofPoints ts.toPoints) ts
  | _, .nil => HEq.rfl
  | _, .cons (s := s) (ss := ss) t ts => by
    have h := Syns.ofPoints_toPoints ts
    have e := ts.toPoints_sort
    change HEq (Syns.cons t (Syns.ofPoints ts.toPoints)) (Syns.cons t ts)
    generalize Syns.ofPoints ts.toPoints = a at h
    generalize ts.toPoints.map SortedPoint.sort = ss' at e a h
    subst e
    rw [eq_of_heq h]

/-- **The constructor nodes**, on the names of nodes. -/
def synNode (z : Relative.NodeData (SortedPoint.sort (V := Syn G P V))) : Tree G P V :=
  ⟨G.cod z.1.1, .node z.1.1 (z.2 ▸ Syns.ofPoints z.1.2)⟩

theorem synNode_toPoints (r : R) (ts : Syns G P V (G.dom r)) :
    synNode ⟨(r, ts.toPoints), ts.toPoints_sort⟩ = ⟨G.cod r, .node r ts⟩ := by
  have h : (ts.toPoints_sort ▸ Syns.ofPoints ts.toPoints : Syns G P V (G.dom r)) = ts :=
    eq_of_heq ((eqRec_heq _ _).trans ts.ofPoints_toPoints)
  exact congrArg (fun a => (⟨G.cod r, .node r a⟩ : Tree G P V)) h

/-- The variable leaves. -/
def varPt (x : SortedPoint V) : Tree G P V := ⟨x.sort, .var x.val⟩

/-- The literal leaves. -/
def litPt (z : Σ i, P i) : Tree G P V := ⟨G.litSort z.1, .lit z.1 z.2⟩

/-- **Induction over trees**, with lists of children. -/
theorem Tree.induct {C : Tree G P V → Prop} (var : ∀ x, C (varPt x)) (lit : ∀ z, C (litPt z))
    (node : ∀ z : Relative.NodeData (SortedPoint.sort (V := Syn G P V)),
      (∀ t ∈ z.1.2, C t) → C (synNode z)) (t : Tree G P V) : C t := by
  refine Syn.rec (motive_1 := fun s t => C ⟨s, t⟩)
    (motive_2 := fun ss ts => ∀ t ∈ ts.toPoints, C t) ?_ ?_ ?_ ?_ ?_ t.val
  · exact fun x => var ⟨_, x⟩
  · exact fun i x => lit ⟨i, x⟩
  · intro r ts h
    have k := node ⟨(r, ts.toPoints), ts.toPoints_sort⟩ h
    rwa [synNode_toPoints] at k
  · exact fun t h => nomatch h
  · intro s ss t ts ht hts x hx
    rcases List.mem_cons.mp hx with rfl | h
    · exact ht
    · exact hts x h

/-- A sorted function acts on the names of nodes. -/
def NodeData.map {W : Type w} {W' : Type w'} {srt : W → G.Srt} {srt' : W' → G.Srt} (f : W → W')
    (hf : ∀ x, srt' (f x) = srt x) (z : Relative.NodeData srt) : Relative.NodeData srt' :=
  ⟨(z.1.1, z.1.2.map f), by
    rw [List.map_map, ← z.2]
    exact List.map_congr_left fun x _ => hf x⟩

variable (op : Relative.NodeData (SortedPoint.sort (V := V')) → SortedPoint V')
  (hop : ∀ z, (op z).sort = G.cod z.1.1) (li : (Σ i, P i) → SortedPoint V')
  (hli : ∀ z, (li z).sort = G.litSort z.1)

/-- The model of an operation on the names of nodes. -/
def nodeModel : TreeModel G P where
  V := V'
  op r e := (op ⟨(r, e.toPoints), e.toPoints_sort⟩).at (hop _)
  lit i x := (li ⟨i, x⟩).at (hli _)

variable (ξ : SortedPoint V → SortedPoint V') (hξ : ∀ x, (ξ x).sort = x.sort)

/-- **Tree recursion** into a displayed carrier. -/
def foldPt (t : Tree G P V) : SortedPoint V' :=
  ⟨t.sort, Syn.foldM (nodeModel op hop li hli) (fun s x => (ξ ⟨s, x⟩).at (hξ _)) t.val⟩

theorem foldPt_var (x : SortedPoint V) : foldPt op hop li hli ξ hξ (varPt x) = ξ x :=
  SortedPoint.mk_at _ _

theorem foldPt_lit (z : Σ i, P i) : foldPt op hop li hli ξ hξ (litPt z) = li z :=
  SortedPoint.mk_at _ _

theorem toPoints_foldM : ∀ (l : List (Tree G P V)) {ss : List G.Srt}
    (h : l.map SortedPoint.sort = ss),
    Env.toPoints (Syns.foldM (nodeModel op hop li hli) (fun s x => (ξ ⟨s, x⟩).at (hξ _))
      (h ▸ Syns.ofPoints l)) = l.map (foldPt op hop li hli ξ hξ) := by
  rintro l _ rfl
  induction l with
  | nil => rfl
  | cons t l ih => exact congrArg (foldPt op hop li hli ξ hξ t :: ·) ih

theorem foldPt_node (z : Relative.NodeData (SortedPoint.sort (V := Syn G P V))) :
    foldPt op hop li hli ξ hξ (synNode z) =
      op (NodeData.map (foldPt op hop li hli ξ hξ) (fun _ => rfl) z) := by
  refine (SortedPoint.mk_at _ _).trans (congrArg op (Subtype.ext (Prod.ext rfl ?_)))
  exact toPoints_foldM op hop li hli ξ hξ z.1.2 z.2

/-- A displayed carrier whose elements carry the clauses: literals, variables and nodes. The trees
are then values of recursion into it. -/
theorem foldPt_section
    {op : Relative.NodeData (SortedPoint.sort (V := V')) → SortedPoint V'}
    (hop : ∀ z, (op z).sort = G.cod z.1.1) {li : (Σ i, P i) → SortedPoint V'}
    (hli : ∀ z, (li z).sort = G.litSort z.1) {ξ : SortedPoint V → SortedPoint V'}
    (hξ : ∀ x, (ξ x).sort = x.sort) (π : SortedPoint V' → Tree G P V)
    (hπ : ∀ x, (π x).sort = x.sort) (eop : ∀ z, π (op z) = synNode (NodeData.map π hπ z))
    (eli : ∀ z, π (li z) = litPt z) (eξ : ∀ x, π (ξ x) = varPt x) (t : Tree G P V) :
    π (foldPt op hop li hli ξ hξ t) = t := by
  induction t using Tree.induct with
  | var x => rw [foldPt_var, eξ]
  | lit z => rw [foldPt_lit, eli]
  | node z ih =>
    rw [foldPt_node, eop]
    refine congrArg synNode (Subtype.ext (Prod.ext rfl ?_))
    change (z.1.2.map _).map π = z.1.2
    rw [List.map_map]
    exact (List.map_congr_left fun t ht => ih t ht).trans (List.map_id _)

end Functions

/-! ## Trackers -/

section Trackers

variable {A : Type u} {p : RelativePCA A}
variable {V : G.Srt → Type w} {V' : G.Srt → Type w'}

theorem name_at {S : Type} {V : S → Type w} [∀ s, Named p (V s)] (z : SortedPoint V) {s : S}
    (h : z.sort = s) : name p (z.at h) = name p z := by subst h; rfl

theorem name_toPoints {S : Type} {V : S → Type w} [∀ s, Named p (V s)] :
    {Γ : List S} → (e : Env V Γ) → name p e.toPoints = name p e
  | [], _ => rfl
  | s :: Γ, e => by
    exact congrArg (fun a => p.pair p.falsehood (p.pair (name p e.2) a)) (name_toPoints e.1)

variable [Named p I] [∀ i, Named p (P i)] [Named p R] [∀ s, Named p (V s)] [∀ s, Named p (V' s)]

theorem name_ofPoints : ∀ (l : List (Tree G P V)) {ss : List G.Srt}
    (h : l.map SortedPoint.sort = ss),
    name p (h ▸ Syns.ofPoints l : Syns G P V ss) = name p l := by
  rintro l _ rfl
  induction l with
  | nil => rfl
  | cons t l ih =>
    exact congrArg (fun a => p.pair p.falsehood (p.pair (name p t) a)) ih

omit [Named p R] [∀ s, Named p (V s)] [∀ s, Named p (V' s)] in
/-- The index of a literal is tracked. -/
theorem tracked_sigmaFst : Tracked p (fun z : Σ i, P i => z.1) :=
  Tracked.of_code (t := p.first) RelativePCA.first_mem fun _ => p.first_pair _ _

/-- The constructor nodes have one tracker for all constructor names. -/
theorem tracked_synNodePt : Tracked p (synNode : _ → Tree G P V) := by
  have h : Tracked p (fun z : Relative.NodeData (SortedPoint.sort (V := Syn G P V)) =>
      (⟨z.1.1, z.2 ▸ Syns.ofPoints z.1.2⟩ : Σ r, Syns G P V (G.dom r))) :=
    Realized.congr Realized.name fun z => congrArg Part.some
      (congrArg (p.pair (name p z.1.1)) (name_ofPoints z.1.2 z.2).symm)
  exact tracked_synNode.comp h

theorem tracked_varPt : Tracked p (varPt : _ → Tree G P V) := uniformlyTracked_var

theorem tracked_litPt : Tracked p (litPt : _ → Tree G P V) := tracked_synLit

omit [Named p I] in
theorem tracked_nodeMap {W : Type w} {W' : Type w'} [Named p W] [Named p W'] {srt : W → G.Srt}
    {srt' : W' → G.Srt} {f : W → W'} (ht : Tracked p f) (hf : ∀ x, srt' (f x) = srt x) :
    Tracked p (NodeData.map f hf) :=
  Tracked.subtypeMk ((Tracked.fst.comp Tracked.subtypeVal).pair
    ((Relative.tracked_listMap ht).comp (Tracked.snd.comp Tracked.subtypeVal))) _

/-- **Recursion has one tracker**, also for infinitely many constructor names. -/
theorem tracked_foldPt {op : Relative.NodeData (SortedPoint.sort (V := V')) → SortedPoint V'}
    (hop : ∀ z, (op z).sort = G.cod z.1.1) {li : (Σ i, P i) → SortedPoint V'}
    (hli : ∀ z, (li z).sort = G.litSort z.1) {ξ : SortedPoint V → SortedPoint V'}
    (hξ : ∀ x, (ξ x).sort = x.sort) (tₒ : Tracked p op) (tl : Tracked p li) (tξ : Tracked p ξ) :
    Tracked p (foldPt op hop li hli ξ hξ) := by
  let _ : ∀ s, Named p ((nodeModel op hop li hli).V s) := fun s => inferInstanceAs (Named p (V' s))
  refine uniformlyTracked_foldM (M := nodeModel op hop li hli) ⟨?_, ?_⟩ ?_
  · obtain ⟨t, ht, e⟩ := tₒ
    refine ⟨t, ht, fun r x => ?_⟩
    refine Eq.trans ?_ ((e ⟨(r, Env.toPoints x), Env.toPoints_sort x⟩).trans
      (congrArg Part.some (name_at _ _).symm))
    exact congrArg (fun a => p.app t (p.pair (name p r) a))
      (name_toPoints (p := p) (V := V') x).symm
  · obtain ⟨t, ht, e⟩ := tl
    exact ⟨t, ht, fun i x => (e ⟨i, x⟩).trans (congrArg Part.some (name_at _ _).symm)⟩
  · exact Realized.congr tξ fun x => congrArg Part.some (name_at _ _).symm

/-- The sort of a tree is tracked. -/
theorem tracked_treeSort [Named p G.Srt] (hG : Relative.TrackedSignature p G)
    (hV : Tracked p (SortedPoint.sort : SortedPoint V → G.Srt)) :
    Tracked p (SortedPoint.sort : Tree G P V → G.Srt) := by
  let pt : G.Srt → SortedPoint (fun s : G.Srt => {q : G.Srt // q = s}) := fun s => ⟨s, s, rfl⟩
  have h := tracked_foldPt (p := p) (G := G) (P := P) (V := V)
    (V' := fun s : G.Srt => {q : G.Srt // q = s})
    (op := fun z => pt (G.cod z.1.1)) (fun _ => rfl)
    (li := fun z => pt (G.litSort z.1)) (fun _ => rfl) (ξ := fun x => pt x.sort) (fun _ => rfl)
    (hG.cod.comp (Tracked.fst.comp Tracked.subtypeVal))
    (hG.litSort.comp tracked_sigmaFst) hV
  have k : ∀ (s : G.Srt) (x : {q : G.Srt // q = s}), name p x = name p s := fun s x =>
    congrArg (name p) x.2
  exact Realized.congr h fun t => congrArg Part.some (k _ _)

end Trackers

namespace Relative

open CategoryTheory CategoryTheory.Limits
open EffectiveTopos.Realizability EffectiveTopos.RealizabilityObject
open TermSignature

/-! ## Families of `RT(B, A)` and their presentations -/

section Displayed

variable {A : Type u} {p : RelativePCA A}
variable {I : Type} {R : Type (max u v)} {G : TreeSignature I R} [Named p G.Srt]

/-- Maps from a displayed carrier lift through regular epimorphisms of families. -/
theorem exists_displayedLift {W : Type (max u v)} [Named p W] {srt : W → G.Srt}
    {hs : Tracked p srt} {Z Z' : Over (sortObject.{u, v} p G)} (c : Z' ⟶ Z) [IsRegularEpi c.left]
    (f : displayed.{u, v} srt hs ⟶ Z) : ∃ l : displayed.{u, v} srt hs ⟶ Z', l ≫ c = f := by
  obtain ⟨l, hl⟩ := names_projective c.left f.left
  exact ⟨Over.homMk l (by rw [← Over.w c, ← Category.assoc, hl, Over.w]), Over.OverMorphism.ext hl⟩

/-- **Every family is covered by a displayed carrier** of names. -/
theorem exists_displayedCover (Z : Over (sortObject.{u, v} p G)) :
    ∃ (V : G.Srt → Type (max u v)) (_ : ∀ s, Named p (V s))
      (hV : Tracked p (SortedPoint.sort : SortedPoint V → G.Srt))
      (c : displayed.{u, v} (SortedPoint.sort : SortedPoint V → G.Srt) hV ⟶ Z),
      IsRegularEpi c.left := by
  obtain ⟨K, nK, c, hc⟩ := exists_names.{u, v} Z.left
  obtain ⟨s, hs, es⟩ := exists_mapNames.{u, v} (c ≫ Z.hom)
  let V : G.Srt → Type (max u v) := fun q => {k : K // (s k).down = q}
  have hV : Tracked p (SortedPoint.sort : SortedPoint V → G.Srt) :=
    Realized.congr (φ := fun z : SortedPoint V => Part.some (name p (s z.val.1).down))
      (Tracked.comp (g := fun k : K => (s k).down) hs
        (show Tracked p (fun z : SortedPoint V => z.val.1) from Realized.name))
      fun z => congrArg (fun q => Part.some (name p q)) z.val.2
  let f : SortedPoint V → K := fun z => z.val.1
  have hf : Tracked p f := Realized.name
  let g : K → SortedPoint V := fun k => ⟨(s k).down, k, rfl⟩
  have hg : Tracked p g := Realized.name
  have : IsIso (mapNames.{u, v} f hf) := ⟨mapNames.{u, v} g hg, by
    rw [mapNames_comp, ← mapNames_id]
    refine mapNames_congr _ _ fun z => ?_
    obtain ⟨_, k, rfl⟩ := z
    rfl, by
    rw [mapNames_comp, ← mapNames_id]⟩
  refine ⟨V, fun _ => inferInstance, hV, Over.homMk (mapNames.{u, v} f hf ≫ c) ?_,
    (inferInstance : IsRegularEpi (mapNames.{u, v} f hf ≫ c))⟩
  rw [Category.assoc, ← es]
  refine (mapNames_comp hf hs).trans (mapNames_congr _ _ fun z => ?_)
  exact congrArg ULift.up z.val.2

/-- Two maps out of a displayed carrier are equal when the functions are. -/
theorem displayedMap_congr {W W' : Type (max u v)} [Named p W] [Named p W'] {srt : W → G.Srt}
    {hs : Tracked p srt} {srt' : W' → G.Srt} {hs' : Tracked p srt'} {f f' : W → W'}
    {hf : Tracked p f} {hf' : Tracked p f'} {h : ∀ w, srt' (f w) = srt w}
    {h' : ∀ w, srt' (f' w) = srt w} (e : ∀ w, f w = f' w) :
    displayedMap.{u, v} (hs := hs) (hs' := hs') f hf h = displayedMap f' hf' h' := by
  obtain rfl : f = f' := funext e
  rfl

theorem displayedMap_comp {W W' W'' : Type (max u v)} [Named p W] [Named p W'] [Named p W'']
    {srt : W → G.Srt} {hs : Tracked p srt} {srt' : W' → G.Srt} {hs' : Tracked p srt'}
    {srt'' : W'' → G.Srt} {hs'' : Tracked p srt''} {f : W → W'} {f' : W' → W''}
    (hf : Tracked p f) (hf' : Tracked p f') (h : ∀ w, srt' (f w) = srt w)
    (h' : ∀ w, srt'' (f' w) = srt' w) :
    displayedMap.{u, v} (hs := hs) (hs' := hs') f hf h ≫
        displayedMap.{u, v} (hs' := hs'') f' hf' h' =
      displayedMap (fun w => f' (f w)) (hf'.comp hf) fun w => (h' _).trans (h w) :=
  Over.OverMorphism.ext (mapNames_comp hf hf')

theorem displayedMap_id {W : Type (max u v)} [Named p W] {srt : W → G.Srt} {hs : Tracked p srt} :
    displayedMap.{u, v} (hs := hs) (hs' := hs) (fun w => w) Tracked.id (fun _ => rfl) = 𝟙 _ :=
  Over.OverMorphism.ext mapNames_id

theorem displayedMap_injective {W W' : Type (max u v)} [Named p W] [Named p W'] {srt : W → G.Srt}
    {hs : Tracked p srt} {srt' : W' → G.Srt} {hs' : Tracked p srt'} {f f' : W → W'}
    {hf : Tracked p f} {hf' : Tracked p f'} {h : ∀ w, srt' (f w) = srt w}
    {h' : ∀ w, srt' (f' w) = srt w}
    (e : displayedMap.{u, v} (hs := hs) (hs' := hs') f hf h = displayedMap f' hf' h') (w : W) :
    f w = f' w := mapNames_injective.{u, v} (congrArg (·.left) e) w

end Displayed

/-! ## The algebra of trees and its universal property -/

section Free

variable {A : Type u} {p : RelativePCA A}
variable {I : Type} {R : Type (max u v)} {G : TreeSignature I R} (P : I → Type (max u v))
variable [Named p I] [∀ i, Named p (P i)] [Named p R] [Named p G.Srt]
variable (hG : TrackedSignature p G)

/-- **The supplied literals**, with their sorts. -/
abbrev literals : Over (sortObject.{u, v} p G) :=
  displayed.{u, v} (fun z : Σ i, P i => G.litSort z.1)
    (hG.litSort.comp tracked_sigmaFst)

variable {V : G.Srt → Type (max u v)} [∀ s, Named p (V s)]
variable (hV : Tracked p (SortedPoint.sort : SortedPoint V → G.Srt))

/-- The displayed carrier of trees. -/
abbrev trees : Over (sortObject.{u, v} p G) :=
  displayed.{u, v} (SortedPoint.sort : Tree G P V → G.Srt) (tracked_treeSort hG hV)

/-- **The algebra of trees** in `RT(B, A)`. -/
def treeAlg : Alg (namedSignature.{u, v} hG) (literals P hG) (trees P hG hV) :=
  algOfNode hG (tracked_treeSort hG hV) (displayedMap litPt tracked_litPt fun _ => rfl) synNode
    tracked_synNodePt fun _ => rfl

/-- The variable leaves. -/
def treeVar : displayed.{u, v} (SortedPoint.sort : SortedPoint V → G.Srt) hV ⟶ trees P hG hV :=
  displayedMap varPt tracked_varPt fun _ => rfl

variable {P}

/-- The arguments of a mapped node. -/
theorem nodeMap_arg {W W' : Type (max u v)} [Named p W] [Named p W'] {srt : W → G.Srt}
    {srt' : W' → G.Srt} {f : W → W'} (ht : Tracked p f) (hf : ∀ x, srt' (f x) = srt x)
    (hr : nodeOp.{u, v} hG srt =
      mapNames.{u, v} _ (tracked_nodeMap (p := p) ht hf) ≫ nodeOp.{u, v} hG srt') :
    (namedSignature.{u, v} hG).childMap _ hr ≫ nodeArg.{u, v} hG srt' =
      nodeArg.{u, v} hG srt ≫ mapNames.{u, v} f ht := by
  rw [← cancel_epi (childIso.{u, v} hG (g := fun z : NodeData srt => z.1.1)
    (Tracked.fst.comp Tracked.subtypeVal)).hom]
  refine (childIso_nodeArg hG (g := fun z : NodeData srt => z.1.1)
    (Tracked.fst.comp Tracked.subtypeVal) (tracked_nodeMap ht hf) (fun _ => rfl) hr).trans ?_
  rw [nodeArg, Category.assoc, Iso.hom_inv_id_assoc, mapNames_comp]
  exact mapNames_congr _ _ fun z => List.getElem_map f

theorem nodeMap_op {W W' : Type (max u v)} [Named p W] [Named p W'] {srt : W → G.Srt}
    {srt' : W' → G.Srt} {f : W → W'} (ht : Tracked p f) (hf : ∀ x, srt' (f x) = srt x) :
    nodeOp.{u, v} hG srt =
      mapNames.{u, v} _ (tracked_nodeMap (p := p) ht hf) ≫ nodeOp.{u, v} hG srt' :=
  (mapNames_comp (tracked_nodeMap ht hf) (Tracked.fst.comp Tracked.subtypeVal)).symm

/-- The value of an algebra on a mapped node. -/
theorem node_nodeMap {W W' : Type (max u v)} [Named p W] [Named p W'] {srt : W → G.Srt}
    {hs : Tracked p srt} {srt' : W' → G.Srt} {hs' : Tracked p srt'} {f : W → W'}
    (ht : Tracked p f) (hf : ∀ x, srt' (f x) = srt x) {Λ Z : Over (sortObject.{u, v} p G)}
    (B : Alg (namedSignature.{u, v} hG) Λ Z) (c : displayed.{u, v} srt' hs' ⟶ Z) :
    mapNames.{u, v} _ (tracked_nodeMap (p := p) ht hf) ≫ B.node (nodeOp.{u, v} hG srt')
        (nodeArg.{u, v} hG srt' ≫ c.left) (sort_comp c (nodeArg_sort hG hs')) =
      B.node (nodeOp.{u, v} hG srt) (nodeArg.{u, v} hG srt ≫ (displayedMap.{u, v} (hs := hs)
        (hs' := hs') f ht hf ≫ c).left)
          (by rw [Category.assoc, Over.w]; exact nodeArg_sort hG hs) := by
  have e : (namedSignature.{u, v} hG).childMap _ (nodeMap_op hG ht hf) ≫
      nodeArg.{u, v} hG srt' ≫ c.left = nodeArg.{u, v} hG srt ≫ (displayedMap.{u, v} (hs := hs)
        (hs' := hs') f ht hf ≫ c).left := by
    rw [← Category.assoc, nodeMap_arg, Category.assoc]
    rfl
  rw [B.node_comp _ _ _ (nodeMap_op hG ht hf) _ _ (by
    rw [e, Category.assoc, Over.w]; exact nodeArg_sort hG hs)]
  exact B.node_congr e _ _

/-- The clause of a map of algebras at the universal node. -/
theorem treeAlg_hom {Z : Over (sortObject.{u, v} p G)}
    {B : Alg (namedSignature.{u, v} hG) (literals P hG) Z} {f : trees P hG hV ⟶ Z}
    (hf : IsHom (treeAlg P hG hV) B f) :
    mapNames.{u, v} synNode tracked_synNodePt ≫ f.left =
      B.node (nodeOp.{u, v} hG _) (nodeArg.{u, v} hG _ ≫ f.left)
        (sort_comp f (nodeArg_sort hG (tracked_treeSort hG hV))) := by
  have k := hf.node (nodeOp.{u, v} hG _) (nodeArg.{u, v} hG _)
    (nodeArg_sort hG (tracked_treeSort hG hV))
  rw [← k]
  change _ = (toNode hG _ _ _ _ ≫ mapNames.{u, v} synNode tracked_synNodePt) ≫ f.left
  rw [toNode_nodeArg, Category.id_comp]

theorem isHom_treeAlg {Z : Over (sortObject.{u, v} p G)}
    {B : Alg (namedSignature.{u, v} hG) (literals P hG) Z} {f : trees P hG hV ⟶ Z}
    (hl : displayedMap litPt tracked_litPt (fun _ => rfl) ≫ f = B.lit)
    (hf : mapNames.{u, v} synNode tracked_synNodePt ≫ f.left =
      B.node (nodeOp.{u, v} hG _) (nodeArg.{u, v} hG _ ≫ f.left)
        (sort_comp f (nodeArg_sort hG (tracked_treeSort hG hV)))) :
    IsHom (treeAlg P hG hV) B f := isHom_algOfNode hG _ hl hf

/-! ### Induction -/

/-- **Induction in `RT(B, A)`**: two maps of algebras out of the names of trees that agree on the
variables are equal. -/
theorem tree_hom_ext {Z : Over (sortObject.{u, v} p G)}
    {B : Alg (namedSignature.{u, v} hG) (literals P hG) Z} {f g : trees P hG hV ⟶ Z}
    (hf : IsHom (treeAlg P hG hV) B f) (hg : IsHom (treeAlg P hG hV) B g)
    (h : treeVar P hG hV ≫ f = treeVar P hG hV ≫ g) : f = g := by
  -- names of the elements where the two maps agree
  let E : Over (sortObject.{u, v} p G) := Over.mk (equalizer.ι f.left g.left ≫ (trees P hG hV).hom)
  let ι : E ⟶ trees P hG hV := Over.homMk (equalizer.ι f.left g.left)
  have hι : ι ≫ f = ι ≫ g := Over.OverMorphism.ext (equalizer.condition f.left g.left)
  obtain ⟨V', _, hV', c, _⟩ := exists_displayedCover E
  obtain ⟨π, tπ, hπ, eπ⟩ := exists_displayedMap (c ≫ ι)
  -- a displayed family of trees where the maps agree has a lift
  have lift : ∀ {W : Type (max u v)} [Named p W] {srt : W → G.Srt} (hs : Tracked p srt)
      (a : W → Tree G P V) (ta : Tracked p a) (ha : ∀ w, (a w).sort = srt w),
      displayedMap.{u, v} (hs := hs) (hs' := tracked_treeSort hG hV) a ta ha ≫ f =
        displayedMap.{u, v} (hs := hs) (hs' := tracked_treeSort hG hV) a ta ha ≫ g →
      ∃ (b : W → SortedPoint V') (_ : Tracked p b) (_ : ∀ w, (b w).sort = srt w),
        ∀ w, π (b w) = a w := by
    intro W _ srt hs a ta ha e
    let k : displayed.{u, v} srt hs ⟶ E := Over.homMk (equalizer.lift _ (congrArg (·.left) e)) (by
      change equalizer.lift _ _ ≫ equalizer.ι _ _ ≫ (trees P hG hV).hom = _
      rw [equalizer.lift_ι_assoc]
      exact Over.w (displayedMap.{u, v} (hs := hs) (hs' := tracked_treeSort hG hV) a ta ha))
    obtain ⟨l, hl⟩ := exists_displayedLift c k
    obtain ⟨b, tb, hb, rfl⟩ := exists_displayedMap l
    refine ⟨b, tb, hb, displayedMap_injective (hs := hs) (hs' := tracked_treeSort hG hV)
      (hf := tπ.comp tb) (hf' := ta) (h := fun w => (hπ _).trans (hb w)) (h' := ha) ?_⟩
    rw [← displayedMap_comp (hs' := hV') tb tπ hb hπ, eπ, ← Category.assoc, hl]
    exact Over.OverMorphism.ext (equalizer.lift_ι _ _)
  obtain ⟨ξ, tξ, hξ, eξ⟩ := lift hV varPt tracked_varPt (fun _ => rfl) h
  obtain ⟨li, tl, hli, eli⟩ := lift (hG.litSort.comp tracked_sigmaFst) litPt tracked_litPt
    (fun _ => rfl) (hf.lit.trans hg.lit.symm)
  have hcod : Tracked p (fun z : NodeData (SortedPoint.sort (V := V')) => G.cod z.1.1) :=
    hG.cod.comp (Tracked.fst.comp Tracked.subtypeVal)
  obtain ⟨op, tₒ, hop, eop⟩ := lift hcod (fun z => synNode (NodeData.map π hπ z))
    (tracked_synNodePt.comp (tracked_nodeMap tπ hπ)) (fun _ => rfl) (by
      have key : ∀ {k : trees P hG hV ⟶ Z}, IsHom (treeAlg P hG hV) B k →
          mapNames.{u, v} _ (tracked_synNodePt.comp (tracked_nodeMap tπ hπ)) ≫ k.left =
            B.node (nodeOp.{u, v} hG _) (nodeArg.{u, v} hG _ ≫ (displayedMap.{u, v} (hs := hV')
              (hs' := tracked_treeSort hG hV) π tπ hπ ≫ k).left)
                (sort_comp (Z := displayed.{u, v} _ hV') _ (nodeArg_sort hG hV')) := fun hk => by
        rw [← mapNames_comp (tracked_nodeMap tπ hπ) tracked_synNodePt, Category.assoc,
          treeAlg_hom hG hV hk]
        exact node_nodeMap hG tπ hπ B _
      have e : displayedMap.{u, v} (hs := hV') (hs' := tracked_treeSort hG hV) π tπ hπ ≫ f =
          displayedMap.{u, v} (hs := hV') (hs' := tracked_treeSort hG hV) π tπ hπ ≫ g := by
        rw [eπ, Category.assoc, Category.assoc, hι]
      refine Over.OverMorphism.ext ((key hf).trans (Eq.trans ?_ (key hg).symm))
      exact B.node_congr (by rw [e]) _ _)
  -- recursion is a section
  have tφ := tracked_foldPt hop hli hξ tₒ tl tξ
  have hid := foldPt_section hop hli hξ π hπ eop eli eξ
  have key : ∀ k : trees P hG hV ⟶ Z, k = displayedMap.{u, v} (hs := tracked_treeSort hG hV)
      (hs' := hV') _ tφ (fun _ => rfl) ≫ displayedMap.{u, v} (hs := hV')
        (hs' := tracked_treeSort hG hV) π tπ hπ ≫ k := fun k => by
    rw [← Category.assoc, displayedMap_comp (hs' := hV') tφ tπ (fun _ => rfl) hπ]
    refine (Category.id_comp k).symm.trans (congrArg (· ≫ k) ?_)
    exact displayedMap_id.symm.trans (displayedMap_congr fun t => (hid t).symm)
  rw [key f, key g, eπ, Category.assoc, Category.assoc, hι]

/-! ### Recursion -/

/-- **Tree recursion in `RT(B, A)`**: every map of a displayed carrier into an algebra extends to
the trees. -/
theorem exists_treeFold {Z : Over (sortObject.{u, v} p G)}
    (B : Alg (namedSignature.{u, v} hG) (literals P hG) Z)
    (φ : displayed.{u, v} (SortedPoint.sort : SortedPoint V → G.Srt) hV ⟶ Z) :
    ∃ g : trees P hG hV ⟶ Z, IsHom (treeAlg P hG hV) B g ∧ treeVar P hG hV ≫ g = φ := by
  obtain ⟨V', _, hV', c, _⟩ := exists_displayedCover Z
  obtain ⟨x, ex⟩ := exists_displayedLift c φ
  obtain ⟨ξ, tξ, hξ, rfl⟩ := exists_displayedMap x
  obtain ⟨y, ey⟩ := exists_displayedLift c B.lit
  obtain ⟨li, tl, hli, rfl⟩ := exists_displayedMap y
  have hcod : Tracked p (fun z : NodeData (SortedPoint.sort (V := V')) => G.cod z.1.1) :=
    hG.cod.comp (Tracked.fst.comp Tracked.subtypeVal)
  let n : displayed.{u, v} (fun z : NodeData (SortedPoint.sort (V := V')) => G.cod z.1.1) hcod ⟶
    Z :=
    Over.homMk (B.node (nodeOp.{u, v} hG _) (nodeArg.{u, v} hG _ ≫ c.left)
      (sort_comp c (nodeArg_sort hG hV'))) (by
        rw [B.node_sort]
        exact mapNames_comp (Tracked.fst.comp Tracked.subtypeVal) (tracked_up hG.cod))
  obtain ⟨o, eo⟩ := exists_displayedLift c n
  obtain ⟨op, tₒ, hop, rfl⟩ := exists_displayedMap o
  have tφ := tracked_foldPt hop hli hξ tₒ tl tξ
  let φ' : trees P hG hV ⟶ displayed.{u, v} (SortedPoint.sort : SortedPoint V' → G.Srt) hV' :=
    displayedMap _ tφ fun _ => rfl
  refine ⟨φ' ≫ c, isHom_treeAlg hG hV ?_ ?_, ?_⟩
  · rw [← ey, ← Category.assoc, displayedMap_comp (hs' := tracked_treeSort hG hV) (hs'' := hV')
      tracked_litPt tφ (fun _ => rfl) fun _ => rfl]
    exact congrArg (· ≫ c) (displayedMap_congr fun z => foldPt_lit _ _ _ _ _ _ z)
  · have e : mapNames.{u, v} synNode tracked_synNodePt ≫ φ'.left =
        mapNames.{u, v} _ (tracked_nodeMap (p := p) tφ (fun _ => rfl)) ≫ mapNames.{u, v} op tₒ := by
      rw [mapNames_comp]
      refine (mapNames_comp tracked_synNodePt tφ).trans (mapNames_congr _ _ fun z => ?_)
      exact foldPt_node _ _ _ _ _ _ z
    have e' : mapNames.{u, v} op tₒ ≫ c.left = B.node (nodeOp.{u, v} hG _)
        (nodeArg.{u, v} hG _ ≫ c.left) (sort_comp c (nodeArg_sort hG hV')) :=
      congrArg (·.left) eo
    change mapNames.{u, v} synNode tracked_synNodePt ≫ φ'.left ≫ c.left = _
    rw [← Category.assoc, e, Category.assoc, e']
    exact node_nodeMap hG tφ (fun _ => rfl) B c
  · rw [← ex, ← Category.assoc, treeVar, displayedMap_comp (hs' := tracked_treeSort hG hV)
      (hs'' := hV') tracked_varPt tφ (fun _ => rfl) fun _ => rfl]
    exact congrArg (· ≫ c) (displayedMap_congr fun z => foldPt_var _ _ _ _ _ _ z)

end Free

end Relative

end EffectiveDomainTheory
