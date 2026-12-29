import EffectiveDomainTheory.Programs.DisplayedTerms
import EffectiveDomainTheory.Programs.ChainQuotients

/-!
# Signatures with named sorts and constructors (§40.2)

"We regard a sorted family as a displayed carrier `V → S`. A tracked family map is a map over `S`
with one tracker on the supplied sorted names. The name of an operation supplies its sorting data."

A signature with named sorts `S`, named constructors `R` and tracked sorting data is a
`TermSignature` in `RT(B, A)`: constructors and sorts are objects, and the argument positions form
the family `{(r, j) | j < length (dom r)} → R`. The constructors may be infinitely many. Operations
are natural in the constructor name, so they have one tracker for all names.

* `isPullback_names`: names preserve pullbacks.
* `TrackedSignature`: the sorting data are tracked. `namedSignature`: the signature in `RT(B, A)`.
* `displayed srt hs`: the displayed carrier `W → S`.
* `NodeData G srt`: the names `(r, l)` of a constructor and a tuple `l` of arguments of the sorts
  `dom r`. It represents the pairs of a constructor `r : T → R` and a sorted tuple on its argument
  positions: `toNode`, `toNode_op`, `childMap_toNode`, `node_hom_ext`. A tuple over a stage of names
  is tabulated along the finite list of positions.
* `algOfNode`: a tracked function on `NodeData` gives an algebra; `isHom_algOfNode`: a map out of it
  is a map of algebras when it is one on the universal node.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v w w₁ w₂ w₃

namespace EffectiveDomainTheory.Relative

open CategoryTheory CategoryTheory.Limits
open EffectiveTopos EffectiveTopos.Computability EffectiveTopos.Realizability
open EffectiveTopos.RealizabilityObject
open Programs TermSignature

variable {A : Type u} {p : RelativePCA A}

/-! ## Pullbacks of names -/

section Pullback

/-- The pairs with the same image. -/
abbrev Matching {X : Type w₁} {Y : Type w₂} {Z : Type w₃} (f : X → Z) (g : Y → Z) :
    Type (max w₁ w₂) := {z : X × Y // f z.1 = g z.2}

section

variable {X : Type w₁} {Y : Type w₂} {Z : Type w₃} [Named p X] [Named p Y] {f : X → Z} {g : Y → Z}

theorem tracked_matchingFst : Tracked p (fun z : Matching f g => z.1.1) :=
  Tracked.fst.comp Tracked.subtypeVal

theorem tracked_matchingSnd : Tracked p (fun z : Matching f g => z.1.2) :=
  Tracked.snd.comp Tracked.subtypeVal

end

variable {X Y Z : Type (max u v)} [Named p X] [Named p Y] [Named p Z] {f : X → Z} {g : Y → Z}

/-- **Names preserve pullbacks.** -/
theorem isPullback_names (hf : Tracked p f) (hg : Tracked p g) :
    IsPullback (mapNames.{u, v} (fun z : Matching f g => z.1.1) tracked_matchingFst)
      (mapNames.{u, v} (fun z : Matching f g => z.1.2) tracked_matchingSnd)
      (mapNames.{u, v} f hf) (mapNames.{u, v} g hg) := by
  have w : mapNames.{u, v} (fun z : Matching f g => z.1.1) tracked_matchingFst ≫
      mapNames.{u, v} f hf = mapNames.{u, v} (fun z : Matching f g => z.1.2) tracked_matchingSnd ≫
        mapNames.{u, v} g hg := by
    rw [mapNames_comp, mapNames_comp]
    exact mapNames_congr _ _ fun z => z.2
  let κ := pullback.lift _ _ w
  have hv : Tracked p (fun z : Matching f g => z.1) := Tracked.subtypeVal
  have hκ : Mono κ := ⟨fun a b h => by
    have : Mono (mapNames.{u, v} (fun z : Matching f g => z.1) hv) :=
      mapNames_mono _ Subtype.val_injective
    apply (cancel_mono (mapNames.{u, v} (fun z : Matching f g => z.1) hv)).mp
    apply namePair_ext
    · have k := congrArg (· ≫ pullback.fst _ _) h
      simpa only [Category.assoc, mapNames_comp, κ, pullback.lift_fst] using k
    · have k := congrArg (· ≫ pullback.snd _ _) h
      simpa only [Category.assoc, mapNames_comp, κ, pullback.lift_snd] using k⟩
  obtain ⟨K, _, c, _⟩ :=
    exists_names.{u, v} (pullback (mapNames.{u, v} f hf) (mapNames.{u, v} g hg))
  obtain ⟨a, ha, ea⟩ := exists_mapNames.{u, v} (c ≫ pullback.fst _ _)
  obtain ⟨b, hb, eb⟩ := exists_mapNames.{u, v} (c ≫ pullback.snd _ _)
  have hab : ∀ k, f (a k) = g (b k) := mapNames_injective.{u, v} (hf := hf.comp ha)
    (hg := hg.comp hb) (by
      rw [← mapNames_comp ha hf, ← mapNames_comp hb hg, ea, eb, Category.assoc, Category.assoc,
        pullback.condition])
  have hm : Tracked p (fun k => (⟨(a k, b k), hab k⟩ : Matching f g)) :=
    Tracked.subtypeMk (ha.pair hb) hab
  have e : mapNames.{u, v} _ hm ≫ κ = c := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, mapNames_comp, ← ea]
    · rw [Category.assoc, pullback.lift_snd, mapNames_comp, ← eb]
  have : IsRegularEpi (mapNames.{u, v} _ hm ≫ κ) := by rw [e]; infer_instance
  have : IsRegularEpi κ := isRegularEpi_of_comp (mapNames.{u, v} _ hm) κ
  have : IsIso κ := isIso_of_mono_of_strongEpi κ
  exact IsPullback.of_iso_pullback ⟨w⟩ (asIso κ) (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)

end Pullback

/-! ## Entries and tables of lists -/

section Lists

variable {X : Type w} [Named p X]

theorem tracked_listRaw : Tracked p (fun l : List X => (l.map (name p) : List (Raw p))) :=
  Realized.name.congr fun l => by
    change Part.some (listName p (l.map (name p))) =
      Part.some (listName p ((l.map (name p)).map id))
    rw [List.map_id]

theorem entry_map_name : ∀ (l : List X) (j : ℕ) (h : j < l.length),
    entry (p := p) (l.map (name p)) j = name p l[j]
  | _ :: _, 0, _ => rfl
  | _ :: l, j + 1, h => entry_map_name l j (Nat.lt_of_succ_lt_succ h)

/-- The entry at a tracked position of a tracked list is tracked. -/
theorem tracked_getElem {Y : Type*} [Named p Y] {l : Y → List X} {j : Y → ℕ} (hl : Tracked p l)
    (hj : Tracked p j) (h : ∀ y, j y < (l y).length) : Tracked p (fun y => (l y)[j y]'(h y)) :=
  Realized.congr (tracked_entry.comp ((tracked_listRaw.comp hl).pair hj)) fun y =>
    congrArg Part.some (entry_map_name (l y) (j y) (h y))

theorem tracked_range : Tracked p List.range := by
  have h : Tracked p (fun z : ℕ × ℕ => List.range' z.1 z.2) :=
    Tracked.natRec (z := fun _ => []) (c := fun w => w.1.1 :: w.2) (d := fun w => w.1.succ)
      tracked_nil (Tracked.cons (Tracked.fst.comp Tracked.fst) Tracked.snd)
      (Tracked.succ.comp Tracked.fst) (fun _ => rfl) fun _ _ => rfl
  exact (h.comp ((Tracked.const (y := 0) (show numeral p 0 ∈ p.permitted by permitted)).pair
    Tracked.id)).congr
    fun n => List.range_eq_range'.symm

end Lists

/-! ## The signature -/

variable {I : Type} {R : Type (max u v)} (G : TreeSignature I R)

variable (p) in
/-- **The sorting data are tracked** on the names of the constructors and of the literals. -/
structure TrackedSignature {R : Type w} (G : TreeSignature I R) [Named p I] [Named p R]
    [Named p G.Srt] : Prop where
  dom : Tracked p G.dom
  cod : Tracked p G.cod
  litSort : Tracked p G.litSort

/-- The argument positions: a constructor `r` and a number below its arity. -/
abbrev Position {R : Type w} (G : TreeSignature I R) : Type w :=
  {z : R × ℕ // z.2 < (G.dom z.1).length}

/-- The sort of an argument position. -/
def positionSort {R : Type w} (G : TreeSignature I R) (z : Position G) : G.Srt :=
  (G.dom z.1.1)[z.1.2]'z.2

variable [Named p I] [Named p R] [Named p G.Srt]

variable (p) in
/-- The object of sorts. -/
abbrev sortObject : RealizabilityObject.{u, max u v} p := Names.{u, v} p (ULift.{max u v} G.Srt)

variable {G}

omit [Named p I] [Named p R] in
theorem tracked_up {X : Type w} [Named p X] {f : X → G.Srt} (h : Tracked p f) :
    Tracked p (fun x => (ULift.up (f x) : ULift.{max u v} G.Srt)) := h

theorem tracked_positionSort (hG : TrackedSignature p G) :
    Tracked p (positionSort G : Position G → G.Srt) :=
  tracked_getElem (hG.dom.comp (Tracked.fst.comp Tracked.subtypeVal))
    (Tracked.snd.comp Tracked.subtypeVal) fun z => z.2

omit [Named p I] [Named p G.Srt] in
theorem tracked_positionOp : Tracked p (fun z : Position G => z.1.1) :=
  Tracked.fst.comp Tracked.subtypeVal

/-- **The signature in `RT(B, A)`.** -/
@[reducible] def namedSignature (hG : TrackedSignature p G) :
    TermSignature (sortObject.{u, v} p G) where
  Op := Names.{u, v} p R
  Pos := Names.{u, v} p (Position G)
  ar := mapNames.{u, v} (fun z : Position G => z.1.1) tracked_positionOp
  srt := mapNames.{u, v} (fun z => ULift.up (positionSort G z))
    (tracked_up (tracked_positionSort hG))
  cod := mapNames.{u, v} (fun r => ULift.up (G.cod r)) (tracked_up hG.cod)

/-- **A displayed carrier** `W → S`. -/
abbrev displayed {W : Type (max u v)} [Named p W] (srt : W → G.Srt) (hs : Tracked p srt) :
    Over (sortObject.{u, v} p G) :=
  Over.mk (mapNames.{u, v} (fun w => ULift.up (srt w)) (tracked_up hs))

/-- A tracked function over the sorts is a map of displayed carriers. -/
def displayedMap {W W' : Type (max u v)} [Named p W] [Named p W'] {srt : W → G.Srt}
    {hs : Tracked p srt} {srt' : W' → G.Srt} {hs' : Tracked p srt'} (f : W → W')
    (hf : Tracked p f) (h : ∀ w, srt' (f w) = srt w) :
    displayed.{u, v} srt hs ⟶ displayed.{u, v} srt' hs' :=
  Over.homMk (mapNames.{u, v} f hf) (by
    refine (mapNames_comp hf (tracked_up hs')).trans ?_
    exact mapNames_congr _ _ fun w => congrArg ULift.up (h w))

omit [Named p I] [Named p R] in
theorem exists_displayedMap {W W' : Type (max u v)} [Named p W] [Named p W'] {srt : W → G.Srt}
    {hs : Tracked p srt} {srt' : W' → G.Srt} {hs' : Tracked p srt'}
    (φ : displayed.{u, v} srt hs ⟶ displayed.{u, v} srt' hs') :
    ∃ (f : W → W') (hf : Tracked p f) (h : ∀ w, srt' (f w) = srt w),
      displayedMap.{u, v} (hs := hs) (hs' := hs') f hf h = φ := by
  obtain ⟨f, hf, e⟩ := exists_mapNames.{u, v} φ.left
  refine ⟨f, hf, fun w => ?_, Over.OverMorphism.ext e⟩
  have k := Over.w φ
  rw [← e] at k
  exact congrArg ULift.down
    (mapNames_injective ((mapNames_comp hf (tracked_up hs')).symm.trans k) w)

/-! ## The object of nodes -/

section Nodes

variable (hG : TrackedSignature p G)
variable {W : Type (max u v)} [Named p W] {srt : W → G.Srt} (hs : Tracked p srt)

/-- **The names of nodes**: a constructor `r` and a list of arguments whose sorts are `dom r`. -/
abbrev NodeData {R : Type w₁} {G : TreeSignature I R} {W : Type w₂} (srt : W → G.Srt) :
    Type (max w₁ w₂) := {z : R × List W // z.2.map srt = G.dom z.1}

theorem NodeData.length_eq {R : Type w₁} {G : TreeSignature I R} {W : Type w₂} {srt : W → G.Srt}
    (z : NodeData srt) : z.1.2.length = (G.dom z.1.1).length := by
  rw [← z.2, List.length_map]

theorem NodeData.index_lt {R : Type w₁} {G : TreeSignature I R} {W : Type w₂} {srt : W → G.Srt}
    (z : NodeData srt) (w : Position G) (h : z.1.1 = w.1.1) : w.1.2 < z.1.2.length := by
  rw [z.length_eq, h]
  exact w.2

variable (srt) in
/-- The constructor of a node. -/
abbrev nodeOp : Names.{u, v} p (NodeData srt) ⟶ (namedSignature.{u, v} hG).Op :=
  mapNames.{u, v} (fun z : NodeData srt => z.1.1) (Tracked.fst.comp Tracked.subtypeVal)

variable {X : Type (max u v)} [Named p X]

/-- The argument positions over a stage of names are names. -/
def childIso {g : X → R} (hg : Tracked p g) :
    Names.{u, v} p (Matching g (fun z : Position G => z.1.1)) ≅
      (namedSignature.{u, v} hG).children (mapNames.{u, v} g hg) :=
  (isPullback_names.{u, v} hg tracked_positionOp).isoPullback

@[reassoc]
theorem childIso_fst {g : X → R} (hg : Tracked p g) :
    (childIso.{u, v} hG hg).hom ≫
      pullback.fst (mapNames.{u, v} g hg) (namedSignature.{u, v} hG).ar =
      mapNames.{u, v} (fun z => z.1.1) tracked_matchingFst :=
  (isPullback_names.{u, v} hg tracked_positionOp).isoPullback_hom_fst

@[reassoc]
theorem childIso_snd {g : X → R} (hg : Tracked p g) :
    (childIso.{u, v} hG hg).hom ≫
      pullback.snd (mapNames.{u, v} g hg) (namedSignature.{u, v} hG).ar =
      mapNames.{u, v} (fun z => z.1.2) tracked_matchingSnd :=
  (isPullback_names.{u, v} hg tracked_positionOp).isoPullback_hom_snd

/-- The argument positions over a stage of names are projective. -/
theorem children_projective {g : X → R} (hg : Tracked p g) :
    RegularProjective ((namedSignature.{u, v} hG).children (mapNames.{u, v} g hg)) := by
  intro E B e _ f
  obtain ⟨l, hl⟩ := names_projective e ((childIso.{u, v} hG hg).hom ≫ f)
  exact ⟨(childIso.{u, v} hG hg).inv ≫ l, by rw [Category.assoc, hl, Iso.inv_hom_id_assoc]⟩

variable (srt) in
/-- **The arguments of a node.** -/
def nodeArg : (namedSignature.{u, v} hG).children (nodeOp.{u, v} hG srt) ⟶ Names.{u, v} p W :=
  (childIso.{u, v} hG _).inv ≫ mapNames.{u, v}
    (fun z : Matching (fun z : NodeData srt => z.1.1) (fun z : Position G => z.1.1) =>
      z.1.1.1.2[z.1.2.1.2]'(z.1.1.index_lt z.1.2 z.2))
    (tracked_getElem (Tracked.snd.comp (Tracked.subtypeVal.comp tracked_matchingFst))
      (Tracked.snd.comp (Tracked.subtypeVal.comp tracked_matchingSnd))
      fun z => NodeData.index_lt (srt := srt) z.1.1 z.1.2 z.2)

/-- The arguments of a tracked family of nodes. -/
theorem childIso_nodeArg {g : X → R} (hg : Tracked p g) {f : X → NodeData srt} (hf : Tracked p f)
    (h : ∀ x, g x = (f x).1.1)
    (hr : mapNames.{u, v} g hg = mapNames.{u, v} f hf ≫ nodeOp.{u, v} hG srt) :
    (childIso.{u, v} hG hg).hom ≫ (namedSignature.{u, v} hG).childMap (mapNames.{u, v} f hf) hr ≫
        nodeArg.{u, v} hG srt =
      mapNames.{u, v} (fun z : Matching g (fun z : Position G => z.1.1) =>
          (f z.1.1).1.2[z.1.2.1.2]'((f z.1.1).index_lt z.1.2 ((h _).symm.trans z.2)))
        (tracked_getElem (Tracked.snd.comp (Tracked.subtypeVal.comp (hf.comp tracked_matchingFst)))
          (Tracked.snd.comp (Tracked.subtypeVal.comp tracked_matchingSnd))
          fun z => (f z.1.1).index_lt z.1.2 ((h _).symm.trans z.2)) := by
  let ψ : Matching g (fun z : Position G => z.1.1) →
      Matching (fun z : NodeData srt => z.1.1) (fun z : Position G => z.1.1) :=
    fun z => ⟨(f z.1.1, z.1.2), (h _).symm.trans z.2⟩
  have hψ : Tracked p ψ :=
    Tracked.subtypeMk ((hf.comp tracked_matchingFst).pair tracked_matchingSnd) _
  have e : (childIso.{u, v} hG hg).hom ≫
      (namedSignature.{u, v} hG).childMap (mapNames.{u, v} f hf) hr =
        mapNames.{u, v} ψ hψ ≫ (childIso.{u, v} hG _).hom := by
    apply pullback.hom_ext
    · rw [Category.assoc, childMap_fst, childIso_fst_assoc, Category.assoc, childIso_fst,
        mapNames_comp, mapNames_comp]
    · rw [Category.assoc, childMap_snd, childIso_snd, Category.assoc, childIso_snd, mapNames_comp]
  rw [nodeArg, ← Category.assoc, e, Category.assoc, Iso.hom_inv_id_assoc, mapNames_comp]

variable {T T' : RealizabilityObject.{u, max u v} p}

/-- A node is determined by its constructor and its arguments. -/
theorem node_hom_ext {q q' : T ⟶ Names.{u, v} p (NodeData srt)}
    {r : T ⟶ (namedSignature.{u, v} hG).Op}
    (h : r = q ≫ nodeOp.{u, v} hG srt) (h' : r = q' ≫ nodeOp.{u, v} hG srt)
    (e : (namedSignature.{u, v} hG).childMap q h ≫ nodeArg.{u, v} hG srt =
      (namedSignature.{u, v} hG).childMap q' h' ≫ nodeArg.{u, v} hG srt) : q = q' := by
  obtain ⟨X, _, c, _⟩ := exists_names.{u, v} T
  rw [← cancel_epi c]
  obtain ⟨f, hf, ef⟩ := exists_mapNames.{u, v} (c ≫ q)
  obtain ⟨f', hf', ef'⟩ := exists_mapNames.{u, v} (c ≫ q')
  have hop : ∀ x, (f x).1.1 = (f' x).1.1 := mapNames_injective.{u, v}
    (hf := (Tracked.fst.comp Tracked.subtypeVal).comp hf)
    (hg := (Tracked.fst.comp Tracked.subtypeVal).comp hf') (by
      rw [← mapNames_comp hf (Tracked.fst.comp Tracked.subtypeVal),
        ← mapNames_comp hf' (Tracked.fst.comp Tracked.subtypeVal), ef, ef', Category.assoc,
        Category.assoc]
      exact congrArg (c ≫ ·) (h.symm.trans h'))
  let g : X → R := fun x => (f x).1.1
  have hg : Tracked p g := (Tracked.fst.comp Tracked.subtypeVal).comp hf
  have hr : mapNames.{u, v} g hg = mapNames.{u, v} f hf ≫ nodeOp.{u, v} hG srt :=
    (mapNames_comp hf (Tracked.fst.comp Tracked.subtypeVal)).symm
  have hr' : mapNames.{u, v} g hg = mapNames.{u, v} f' hf' ≫ nodeOp.{u, v} hG srt :=
    (mapNames_congr _ _ hop).trans
      (mapNames_comp hf' (Tracked.fst.comp Tracked.subtypeVal)).symm
  have hc : mapNames.{u, v} g hg = c ≫ r := by rw [hr, ef, Category.assoc, ← h]
  have k : (namedSignature.{u, v} hG).childMap (mapNames.{u, v} f hf) hr ≫ nodeArg.{u, v} hG srt =
      (namedSignature.{u, v} hG).childMap (mapNames.{u, v} f' hf') hr' ≫ nodeArg.{u, v} hG srt := by
    have e₁ : ∀ {q₀ : T ⟶ Names.{u, v} p (NodeData srt)} {m} (_ : m = c ≫ q₀)
        (h₀ : r = q₀ ≫ nodeOp.{u, v} hG srt) (h₁ : mapNames.{u, v} g hg = m ≫ nodeOp.{u, v} hG srt),
        (namedSignature.{u, v} hG).childMap m h₁ = (namedSignature.{u, v} hG).childMap c hc ≫
          (namedSignature.{u, v} hG).childMap q₀ h₀ := by
      rintro q₀ _ rfl h₀ h₁
      exact ((namedSignature.{u, v} hG).childMap_comp q₀ c h₀ hc h₁).symm
    rw [e₁ ef h hr, e₁ ef' h' hr', Category.assoc, Category.assoc, e]
  have k' := congrArg ((childIso.{u, v} hG hg).hom ≫ ·) k
  rw [childIso_nodeArg hG hg hf (fun _ => rfl) hr, childIso_nodeArg hG hg hf' hop hr'] at k'
  have k'' := mapNames_injective k'
  rw [← ef, ← ef']
  refine mapNames_congr _ _ fun x => Subtype.ext (Prod.ext (hop x) (List.ext_getElem ?_ ?_))
  · rw [(f x).length_eq, (f' x).length_eq, hop x]
  · intro j h₁ _
    exact k'' ⟨(x, ⟨((f x).1.1, j), by rwa [← (f x).length_eq]⟩), rfl⟩

/-- The list of the argument positions over a name. -/
def positions {R : Type w₁} {G : TreeSignature I R} {X : Type w₂} (g : X → R) (x : X) :
    List (Matching g (fun z : Position G => z.1.1)) :=
  (List.finRange (G.dom (g x)).length).map fun i => ⟨(x, ⟨(g x, i.1), i.2⟩), rfl⟩

include hG in
theorem tracked_positions {g : X → R} (hg : Tracked p g) :
    Tracked p (positions (G := G) g : X → List (Matching g (fun z : Position G => z.1.1))) := by
  have h : Tracked p (fun x : X => (List.range (G.dom (g x)).length).map fun j => (x, (g x, j))) :=
    (Tracked.listMap (f := fun w : X × ℕ => (w.1, (g w.1, w.2)))
      (Tracked.fst.pair ((hg.comp Tracked.fst).pair Tracked.snd))).comp
      (Tracked.id.pair (tracked_range.comp (tracked_length.comp (hG.dom.comp hg))))
  refine Realized.congr h fun x => congrArg Part.some ?_
  change listName p (((List.range (G.dom (g x)).length).map fun j => (x, (g x, j))).map (name p)) =
    listName p ((positions g x).map (name p))
  rw [positions, List.map_map, List.map_map, ← List.map_coe_finRange_eq_range, List.map_map]
  rfl

/-- A sorted family of arguments over a stage of names has the sorts of the positions. -/
theorem arguments_sorted {g : X → R} (hg : Tracked p g)
    {b : Matching g (fun z : Position G => z.1.1) → W} (hb : Tracked p b)
    (h : mapNames.{u, v} b hb ≫ (displayed.{u, v} srt hs).hom = (childIso.{u, v} hG hg).hom ≫
      (namedSignature.{u, v} hG).childSort (mapNames.{u, v} g hg))
    (z : Matching g (fun z : Position G => z.1.1)) : srt (b z) = positionSort G z.1.2 := by
  have hπ : Tracked p (fun z : Matching g (fun z : Position G => z.1.1) => z.1.2) :=
    tracked_matchingSnd
  have k := (mapNames_comp hb (tracked_up hs)).symm.trans (h.trans
    ((childIso_snd_assoc.{u, v} hG hg _).trans
      (mapNames_comp hπ (tracked_up (tracked_positionSort hG)))))
  exact congrArg ULift.down (mapNames_injective k z)

/-- Over a stage of names, a sorted tuple of arguments is tabulated. -/
theorem exists_node_names {g : X → R} (hg : Tracked p g)
    (a : (namedSignature.{u, v} hG).children (mapNames.{u, v} g hg) ⟶ Names.{u, v} p W)
    (h : a ≫ (displayed.{u, v} srt hs).hom =
      (namedSignature.{u, v} hG).childSort (mapNames.{u, v} g hg)) :
    ∃ (q : Names.{u, v} p X ⟶ Names.{u, v} p (NodeData srt))
      (hr : mapNames.{u, v} g hg = q ≫ nodeOp.{u, v} hG srt),
      (namedSignature.{u, v} hG).childMap q hr ≫ nodeArg.{u, v} hG srt = a := by
  obtain ⟨b, hb, eb⟩ := exists_mapNames.{u, v} ((childIso.{u, v} hG hg).hom ≫ a)
  have hsort : ∀ z, srt (b z) = positionSort G z.1.2 := arguments_sorted hG hs hg hb (by
    rw [eb, Category.assoc, h])
  let f : X → NodeData srt := fun x => ⟨(g x, (positions g x).map b), by
    refine List.ext_getElem (by simp [positions]) fun j h₁ h₂ => ?_
    simp only [positions, List.getElem_map, hsort, positionSort, List.getElem_finRange,
      Fin.val_cast]⟩
  have hf : Tracked p f := Tracked.subtypeMk
    (hg.pair ((tracked_listMap hb).comp (tracked_positions hG hg))) _
  have hr : mapNames.{u, v} g hg = mapNames.{u, v} f hf ≫ nodeOp.{u, v} hG srt :=
    (mapNames_comp hf (Tracked.fst.comp Tracked.subtypeVal)).symm
  refine ⟨mapNames.{u, v} f hf, hr, ?_⟩
  rw [← cancel_epi (childIso.{u, v} hG hg).hom, childIso_nodeArg hG hg hf (fun _ => rfl) hr, ← eb]
  refine mapNames_congr _ _ fun z => ?_
  obtain ⟨⟨x, ⟨⟨r, j⟩, hj⟩⟩, hz⟩ := z
  obtain rfl : r = g x := hz.symm
  simp only [f, positions, List.getElem_map, List.getElem_finRange, Fin.val_cast]

instance childMap_regularEpi {S : TermSignature (sortObject.{u, v} p G)} (e : T' ⟶ T)
    [IsRegularEpi e] {r : T ⟶ S.Op} {r' : T' ⟶ S.Op} (h : r' = e ≫ r) :
    IsRegularEpi (S.childMap e h) :=
  Regular.regularEpiIsStableUnderBaseChange.of_isPullback (S.childMap_isPullback e h).flip
    ‹IsRegularEpi e›

/-- **A constructor and a sorted tuple of arguments are a node**, at every stage. -/
theorem exists_node (r : T ⟶ (namedSignature.{u, v} hG).Op)
    (a : (namedSignature.{u, v} hG).children r ⟶ Names.{u, v} p W)
    (h : a ≫ (displayed.{u, v} srt hs).hom = (namedSignature.{u, v} hG).childSort r) :
    ∃ (q : T ⟶ Names.{u, v} p (NodeData srt)) (hr : r = q ≫ nodeOp.{u, v} hG srt),
      (namedSignature.{u, v} hG).childMap q hr ≫ nodeArg.{u, v} hG srt = a := by
  obtain ⟨X, _, c, _⟩ := exists_names.{u, v} T
  obtain ⟨g, hg, eg⟩ := exists_mapNames.{u, v} (Y := R) (c ≫ r)
  obtain ⟨q₁, hr₁, e₁⟩ := exists_node_names hG hs hg
    ((namedSignature.{u, v} hG).childMap c eg ≫ a) (by rw [Category.assoc, h, childMap_sort])
  obtain ⟨q, hq⟩ := exists_desc_of_regularEpi c q₁ fun {K} a₁ a₂ ha => by
    have h₁ : a₁ ≫ mapNames.{u, v} g hg = (a₁ ≫ q₁) ≫ nodeOp.{u, v} hG srt := by
      rw [hr₁, Category.assoc]
    have h₂ : a₁ ≫ mapNames.{u, v} g hg = (a₂ ≫ q₁) ≫ nodeOp.{u, v} hG srt := by
      rw [Category.assoc, ← hr₁, eg, ← Category.assoc, ha, Category.assoc]
    have h₂' : a₁ ≫ mapNames.{u, v} g hg = a₂ ≫ mapNames.{u, v} g hg := by
      rw [eg, ← Category.assoc, ha, Category.assoc]
    have h₃ : a₁ ≫ mapNames.{u, v} g hg = (a₁ ≫ c) ≫ r := by rw [eg, Category.assoc]
    have h₄ : a₁ ≫ mapNames.{u, v} g hg = (a₂ ≫ c) ≫ r := by rw [← ha, h₃]
    refine node_hom_ext hG h₁ h₂ ?_
    rw [← (namedSignature.{u, v} hG).childMap_comp q₁ a₁ hr₁ rfl h₁,
      ← (namedSignature.{u, v} hG).childMap_comp q₁ a₂ hr₁ h₂' h₂, Category.assoc, Category.assoc,
      e₁, ← Category.assoc, ← Category.assoc,
      (namedSignature.{u, v} hG).childMap_comp c a₁ eg rfl h₃,
      (namedSignature.{u, v} hG).childMap_comp c a₂ eg h₂' h₄]
    congr 1
    exact pullback.hom_ext (by rw [childMap_fst, childMap_fst, ha])
      (by rw [childMap_snd, childMap_snd])
  have hr : r = q ≫ nodeOp.{u, v} hG srt := by
    rw [← cancel_epi c, ← Category.assoc, hq, ← hr₁, eg]
  refine ⟨q, hr, ?_⟩
  rw [← cancel_epi ((namedSignature.{u, v} hG).childMap c eg), ← e₁, ← Category.assoc,
    (namedSignature.{u, v} hG).childMap_comp q c hr eg (by rw [hq]; exact hr₁)]
  congr 1
  exact pullback.hom_ext (by rw [childMap_fst, childMap_fst, hq])
    (by rw [childMap_snd, childMap_snd])

/-- The node of a constructor and its arguments. -/
def toNode (r : T ⟶ (namedSignature.{u, v} hG).Op)
    (a : (namedSignature.{u, v} hG).children r ⟶ Names.{u, v} p W)
    (h : a ≫ (displayed.{u, v} srt hs).hom = (namedSignature.{u, v} hG).childSort r) :
    T ⟶ Names.{u, v} p (NodeData srt) := (exists_node hG hs r a h).choose

section ToNode

variable (r : T ⟶ (namedSignature.{u, v} hG).Op)
  (a : (namedSignature.{u, v} hG).children r ⟶ Names.{u, v} p W)
  (h : a ≫ (displayed.{u, v} srt hs).hom = (namedSignature.{u, v} hG).childSort r)

theorem toNode_op : r = toNode hG hs r a h ≫ nodeOp.{u, v} hG srt :=
  (exists_node hG hs r a h).choose_spec.choose

theorem childMap_toNode : (namedSignature.{u, v} hG).childMap (toNode hG hs r a h)
    (toNode_op hG hs r a h) ≫ nodeArg.{u, v} hG srt = a :=
  (exists_node hG hs r a h).choose_spec.choose_spec

theorem toNode_unique {q : T ⟶ Names.{u, v} p (NodeData srt)} (hr : r = q ≫ nodeOp.{u, v} hG srt)
    (e : (namedSignature.{u, v} hG).childMap q hr ≫ nodeArg.{u, v} hG srt = a) :
    q = toNode hG hs r a h :=
  node_hom_ext hG hr (toNode_op hG hs r a h) (e.trans (childMap_toNode hG hs r a h).symm)

theorem comp_toNode (e : T' ⟶ T) (r' : T' ⟶ (namedSignature.{u, v} hG).Op) (hr : r' = e ≫ r)
    (h' : ((namedSignature.{u, v} hG).childMap e hr ≫ a) ≫ (displayed.{u, v} srt hs).hom =
      (namedSignature.{u, v} hG).childSort r') :
    e ≫ toNode hG hs r a h = toNode hG hs r' ((namedSignature.{u, v} hG).childMap e hr ≫ a) h' := by
  have k : r' = (e ≫ toNode hG hs r a h) ≫ nodeOp.{u, v} hG srt := by
    rw [Category.assoc, ← toNode_op, hr]
  refine toNode_unique hG hs _ _ _ k ?_
  rw [← (namedSignature.{u, v} hG).childMap_comp _ e (toNode_op hG hs r a h) hr k, Category.assoc,
    childMap_toNode]

end ToNode

/-- The arguments of the universal node have the sorts of its constructor. -/
theorem nodeArg_sort : nodeArg.{u, v} hG srt ≫ (displayed.{u, v} srt hs).hom =
    (namedSignature.{u, v} hG).childSort (nodeOp.{u, v} hG srt) := by
  rw [← cancel_epi (childIso.{u, v} hG (g := fun z : NodeData srt => z.1.1)
    (Tracked.fst.comp Tracked.subtypeVal)).hom, nodeArg, Category.assoc, Iso.hom_inv_id_assoc,
    childSort]
  refine (mapNames_comp _ _).trans (Eq.trans ?_ (childIso_snd_assoc.{u, v} hG _ _).symm)
  refine Eq.trans ?_ (mapNames_comp _ _).symm
  refine mapNames_congr _ _ fun z => congrArg ULift.up ?_
  obtain ⟨⟨⟨⟨r, l⟩, hl⟩, ⟨⟨r', j⟩, hj⟩⟩, hz⟩ := z
  obtain rfl : r = r' := hz
  have hl' : l.map srt = G.dom r := hl
  have hj' : j < l.length := by
    rw [← List.length_map (f := srt), hl']
    exact hj
  change srt (l[j]'hj') = (G.dom r)[j]'hj
  simp only [← hl', List.getElem_map]

theorem toNode_nodeArg :
    toNode hG hs (nodeOp.{u, v} hG srt) (nodeArg.{u, v} hG srt) (nodeArg_sort hG hs) = 𝟙 _ := by
  refine (toNode_unique hG hs _ _ _ (Category.id_comp _).symm ?_).symm
  rw [childMap_id _ _ rfl, eqToHom_refl, Category.id_comp]

/-! ## Algebras on names -/

variable {Λ : Over (sortObject.{u, v} p G)}

/-- **A tracked function on the names of nodes is an algebra**, with one tracker for all
constructors. -/
def algOfNode (l : Λ ⟶ displayed.{u, v} srt hs) (n : NodeData srt → W) (hn : Tracked p n)
    (h : ∀ z, srt (n z) = G.cod z.1.1) :
    Alg (namedSignature.{u, v} hG) Λ (displayed.{u, v} srt hs) where
  lit := l
  node r a ha := toNode hG hs r a ha ≫ mapNames.{u, v} n hn
  node_sort r a ha := by
    rw [Category.assoc]
    conv_rhs => rw [toNode_op hG hs r a ha, Category.assoc]
    refine congrArg (_ ≫ ·) ((mapNames_comp _ _).trans (Eq.trans ?_ (mapNames_comp _ _).symm))
    exact mapNames_congr _ _ fun z => congrArg ULift.up (h z)
  node_comp e r r' hr a ha h' := by rw [← Category.assoc, comp_toNode hG hs r a ha e r' hr h']

/-- A map out of an algebra on names is a map of algebras when it respects the literals and the
universal node. -/
theorem isHom_algOfNode {l : Λ ⟶ displayed.{u, v} srt hs} {n : NodeData srt → W}
    {hn : Tracked p n} {h : ∀ z, srt (n z) = G.cod z.1.1} {Z : Over (sortObject.{u, v} p G)}
    {A' : Alg (namedSignature.{u, v} hG) Λ Z} {f : displayed.{u, v} srt hs ⟶ Z}
    (hl : l ≫ f = A'.lit)
    (hf : mapNames.{u, v} n hn ≫ f.left = A'.node (nodeOp.{u, v} hG srt)
      (nodeArg.{u, v} hG srt ≫ f.left) (sort_comp f (nodeArg_sort hG hs))) :
    IsHom (algOfNode hG hs l n hn h) A' f where
  lit := hl
  node r a ha := by
    change (toNode hG hs r a ha ≫ mapNames.{u, v} n hn) ≫ f.left = _
    rw [Category.assoc, hf, A'.node_comp _ _ r (toNode_op hG hs r a ha) _ _ (by
      rw [Category.assoc, sort_comp f (nodeArg_sort hG hs), childMap_sort])]
    exact A'.node_congr (by rw [← Category.assoc, childMap_toNode]) _ _

end Nodes

end EffectiveDomainTheory.Relative
