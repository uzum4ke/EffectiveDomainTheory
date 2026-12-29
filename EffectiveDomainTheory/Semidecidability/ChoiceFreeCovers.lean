import EffectiveDomainTheory.Semidecidability.ModestLift
import EffectiveDomainTheory.Realizers.RelativeFormulas
import EffectiveDomainTheory.Semidecidability.RelativeStreams

/-!
# Clique covers: lifts out of partitioned assemblies without external choice (Remark 4.5)

Remark 4.5 covers an object with equality `E` by `{(x, n) : n ∈ E(x, x)}` without choosing a
realizer for each `x`. Lifting a map into that cover would still select one element `x` for
each name. The *clique cover* avoids this. Its elements are inhabited sets `U` with a single
realizer `n` of `E(z, z')` for all `z, z' ∈ U`, named by `n`. A map `f : P → Z` out of a
partitioned assembly lifts through it canonically:
* the unique name of `x` and the totality tracker of `f` determine a witness `c`;
* `x` goes to the set of *all* values `z` with `c ⊩ f(x) = z`;
* single-valuedness of `f` supplies its uniform realizer.

No element of a fibre is selected (`exists_cliqueLift`). Everything here holds over every
relative algebra.

Through this lift, three general lemmas get proofs that use no fixed-carrier projectivity. Each
has the statement of the original that uses `exists_lift_of_partitioned`:
* `ChoiceFree.numeral_recursion_exists`: recursion for the natural numbers object `N`;
* `ChoiceFree.exists_bitCases`: definition by cases on the bit object;
* `ChoiceFree.sup_imageSubobject_sum`: the summands of a tagged sum cover it.

The dependency walk of the choice-free audit (`scripts/ChoiceWalk.lean`) uses them in place of
the originals.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v

namespace EffectiveDomainTheory.Relative.ChoiceFree

open EffectiveTopos EffectiveTopos.Computability EffectiveTopos.Realizability
open EffectiveTopos.RealizabilityObject
open CategoryTheory CategoryTheory.Limits

variable {A : Type u} {p : RelativePCA A}

/-! ### Membership in combinator applications -/

theorem mem_identity (a : A) : a ∈ p.app p.identity a := by
  rw [p.app_identity]; exact Part.mem_some a

theorem mem_first (a b : A) : a ∈ p.app p.first (p.pair a b) := by
  rw [p.first_pair]; exact Part.mem_some a

theorem mem_second (a b : A) : b ∈ p.app p.second (p.pair a b) := by
  rw [p.second_pair]; exact Part.mem_some b

theorem mem_compose {f g c x y : A} (hx : x ∈ p.app g c) (hy : y ∈ p.app f x) :
    y ∈ p.app (p.compose f g) c := by
  rw [p.app_compose]; exact Part.mem_bind hx hy

theorem mem_fanout {f g c x y : A} (hx : x ∈ p.app f c) (hy : y ∈ p.app g c) :
    p.pair x y ∈ p.app (p.fanout f g) c := by
  rw [p.app_fanout]; exact Part.mem_bind hx (Part.mem_map _ hy)

/-! ### The clique cover -/

section Cliques

variable {Z : RealizabilityObject.{u, max u v} p} (E : EqualityPrograms Z)

/-- The clique assembly of `Z`: inhabited sets `U ⊆ Z` with one realizer `n` of `E(z, z')` for
all `z, z' ∈ U`, named by `n`. -/
def cliqueAssembly : Assembly.{u, max u v} p where
  Carrier := {Un : Set Z × A //
    (∃ z, z ∈ Un.1) ∧ ∀ z ∈ Un.1, ∀ z' ∈ Un.1, E.predicate Un.2 (z, z')}
  realizes a U := a = U.val.2
  inhabited U := ⟨U.val.2, rfl⟩

instance : Assembly.IsPartitioned (cliqueAssembly E) :=
  ⟨fun _ _ _ ha hb => ha.trans hb.symm⟩

/-- The relation of the clique cover: `⟨n, b⟩ ⊩ κ(U, n) = z` when `b ⊩ E(w, z)` for some
`w ∈ U`. -/
def cliquePred : Predicate (A := A) (cliqueAssembly E × Z) :=
  fun m Uz => ∃ w ∈ Uz.1.val.1, ∃ b, m = p.pair Uz.1.val.2 b ∧ E.predicate b (w, Uz.2)

/-- **Remark 4.5**, the clique cover `κ : Ẑ → Z`. -/
def cliqueMap : Assembly.quotientObject (cliqueAssembly E) ⟶ Z where
  relation := Realizability.Relation.mk (cliquePred E)
  left := by
    apply _root_.Quotient.sound
    constructor
    · refine ⟨p.second, by permitted, ?_⟩
      rintro _ ⟨U, z⟩ ⟨U', a, m, rfl, ⟨hUU, -⟩, hm⟩
      change U = U' at hUU
      subst hUU
      exact ⟨m, mem_second _ _, hm⟩
    · refine ⟨p.fanout p.first p.identity, by permitted, ?_⟩
      rintro _ ⟨U, z⟩ ⟨w, hw, b, rfl, hb⟩
      exact ⟨p.pair U.val.2 (p.pair U.val.2 b), mem_fanout (mem_first _ _) (mem_identity _),
        U, U.val.2, _, rfl, ⟨rfl, rfl⟩, w, hw, b, rfl, hb⟩
  right := by
    have h₁ := E.transCode_mem
    have h₂ := E.symCode_mem
    rw [← E.represents]
    apply _root_.Quotient.sound
    constructor
    · refine ⟨p.fanout (p.compose p.first p.first)
        (p.compose E.transCode (p.fanout (p.compose p.second p.first) p.second)),
        by permitted, ?_⟩
      rintro _ ⟨U, z⟩ ⟨z', _, e, rfl, ⟨w, hw, b, rfl, hb⟩, he⟩
      obtain ⟨c, hc, hcE⟩ := E.transSpec b e w z' z hb he
      exact ⟨p.pair U.val.2 c, mem_fanout (mem_compose (mem_first _ _) (mem_first _ _))
        (mem_compose (mem_fanout (mem_compose (mem_first _ _) (mem_second _ _))
          (mem_second _ _)) hc), w, hw, c, rfl, hcE⟩
    · refine ⟨p.fanout p.identity (p.compose E.transCode
        (p.fanout (p.compose E.symCode p.second) p.second)), by permitted, ?_⟩
      rintro _ ⟨U, z⟩ ⟨w, hw, b, rfl, hb⟩
      obtain ⟨s, hs, hsE⟩ := E.symSpec b w z hb
      obtain ⟨c, hc, hcE⟩ := E.transSpec s b z w z hsE hb
      exact ⟨p.pair (p.pair U.val.2 b) c, mem_fanout (mem_identity _)
        (mem_compose (mem_fanout (mem_compose (mem_second _ _) hs) (mem_second _ _)) hc),
        z, _, c, rfl, ⟨w, hw, b, rfl, hb⟩, hcE⟩
  total := by
    refine ⟨p.fanout (p.fanout p.identity p.identity) (p.fanout p.identity p.identity),
      by permitted, ?_⟩
    rintro n ⟨U, U'⟩ ⟨hUU, hn⟩
    change U = U' at hUU
    subst hUU
    change n = U.val.2 at hn
    subst hn
    obtain ⟨z, hz⟩ := U.property.1
    have hE := U.property.2 z hz z hz
    exact ⟨_, mem_fanout (mem_fanout (mem_identity _) (mem_identity _))
      (mem_fanout (mem_identity _) (mem_identity _)), z, _, _, rfl,
      ⟨z, hz, U.val.2, rfl, hE⟩, ⟨z, hz, U.val.2, rfl, hE⟩⟩
  single := by
    have h₁ := E.transCode_mem
    have h₂ := E.symCode_mem
    rw [← E.represents]
    refine ⟨p.compose E.transCode (p.fanout (p.compose E.transCode
      (p.fanout (p.compose E.symCode (p.compose p.second p.first)) (p.compose p.first p.first)))
      (p.compose p.second p.second)), by permitted, ?_⟩
    rintro _ ⟨z₁, z₂⟩ ⟨U, _, _, rfl, ⟨w₁, hw₁, b₁, rfl, hb₁⟩, ⟨w₂, hw₂, b₂, rfl, hb₂⟩⟩
    obtain ⟨s, hs, hsE⟩ := E.symSpec b₁ w₁ z₁ hb₁
    obtain ⟨t, ht, htE⟩ := E.transSpec s U.val.2 z₁ w₁ w₂ hsE (U.property.2 w₁ hw₁ w₂ hw₂)
    obtain ⟨c, hc, hcE⟩ := E.transSpec t b₂ z₁ w₂ z₂ htE hb₂
    exact ⟨c, mem_compose (mem_fanout (mem_compose (mem_fanout
      (mem_compose (mem_compose (mem_first _ _) (mem_second _ _)) hs)
      (mem_compose (mem_first _ _) (mem_first _ _))) ht)
      (mem_compose (mem_second _ _) (mem_second _ _))) hc, hcE⟩

/-- **Remark 4.5**: the clique cover is regular epic. A realizer `e ⊩ E(z, z')` names the
singleton clique `{z}` with the realizer `E(z, z)` computed from `e`. -/
instance : IsRegularEpi (cliqueMap E) := by
  apply regularEpi_of_full_image
  apply le_antisymm (cliqueMap E).single
  have h₁ := E.transCode_mem
  have h₂ := E.symCode_mem
  change Z.equality ≤ (Realizability.Relation.mk (cliquePred E)).dagger.comp
    (Realizability.Relation.mk (cliquePred E))
  rw [← E.represents]
  let N := p.compose E.transCode (p.fanout p.identity E.symCode)
  refine ⟨p.fanout (p.fanout N N) (p.fanout N p.identity), by permitted, ?_⟩
  rintro e ⟨z, z'⟩ he
  obtain ⟨s, hs, hsE⟩ := E.symSpec e z z' he
  obtain ⟨n, hn, hnE⟩ := E.transSpec e s z z' z he hsE
  let U : cliqueAssembly E := ⟨({z}, n), ⟨z, Set.mem_singleton z⟩, fun w hw w' hw' => by
    rw [Set.mem_singleton_iff] at hw hw'
    subst hw hw'
    exact hnE⟩
  have hN : n ∈ p.app N e := mem_compose (mem_fanout (mem_identity e) hs) hn
  exact ⟨p.pair (p.pair n n) (p.pair n e), mem_fanout (mem_fanout hN hN)
    (mem_fanout hN (mem_identity e)), U, _, _, rfl, ⟨z, Set.mem_singleton z, n, rfl, hnE⟩,
    ⟨z, Set.mem_singleton z, e, rfl, he⟩⟩

/-- **Remark 4.5**, lifting through the clique cover without external choice. A map
`f : P → Z` out of a partitioned assembly lifts to `x ↦ ({z : c ⊩ f(x) = z}, n)`. Here `c` is
computed by the totality tracker from the unique name of `x`, and `n` by the single-valuedness
tracker from `⟨c, c⟩`. -/
theorem exists_cliqueLift {P : Assembly.{u, max u v} p} [Assembly.IsPartitioned P]
    (f : Assembly.quotientObject P ⟶ Z) :
    ∃ g : P ⟶ cliqueAssembly E, Assembly.quotientMap g ≫ cliqueMap E = f := by
  obtain ⟨F, hF⟩ := _root_.Quotient.exists_rep f.relation
  have hFm : Realizability.Relation.mk F = f.relation := hF
  have ht : Entails p (Assembly.diagonalPred P)
      (Realizability.Relation.compPred (p := p) F (fun a yx => F a (yx.2, yx.1))) := by
    have e := f.total
    rw [← hFm] at e
    exact e
  have hs : Entails p (Realizability.Relation.compPred (p := p) (fun a yx => F a (yx.2, yx.1)) F)
      E.predicate := by
    have e := f.single
    rw [← hFm, ← E.represents] at e
    exact e
  have hr : Entails p (Realizability.Relation.compPred (p := p) F E.predicate) F := by
    have e := f.right
    rw [← hFm, ← E.represents] at e
    exact ((Realizability.Relation.mk_eq_mk _ _).mp e).1
  obtain ⟨t, htB, htt⟩ := ht
  obtain ⟨s, hsB, hss⟩ := hs
  obtain ⟨r, hrB, hrr⟩ := hr
  have hreal (x : P) : ∃! a, P.realizes a x := by
    obtain ⟨a, ha⟩ := P.inhabited x
    exact ⟨a, ha, fun b hb => Assembly.IsPartitioned.unique_realizer x b a hb ha⟩
  let a (x : P) : A := uniqueChoice (hreal x)
  have ha (x : P) : P.realizes (a x) x := uniqueChoice_spec (hreal x)
  have hwit (x : P) : ∃ c z, c ∈ p.app (p.compose p.first t) (a x) ∧ F c (x, z) := by
    obtain ⟨_, hw, z, c, c', rfl, hc, -⟩ := htt (a x) (x, x) ⟨rfl, ha x⟩
    exact ⟨c, z, mem_compose hw (mem_first c c'), hc⟩
  have hdom (x : P) : (p.app (p.compose p.first t) (a x)).Dom := by
    obtain ⟨c, -, hc, -⟩ := hwit x
    exact Part.dom_iff_mem.mpr ⟨c, hc⟩
  let c (x : P) : A := (p.app (p.compose p.first t) (a x)).get (hdom x)
  have hc (x : P) : c x ∈ p.app (p.compose p.first t) (a x) := Part.get_mem _
  have hcz (x : P) : ∃ z, F (c x) (x, z) := by
    obtain ⟨c', z, hc', hz⟩ := hwit x
    rw [Part.mem_unique (hc x) hc']
    exact ⟨z, hz⟩
  have hsdom (x : P) : (p.app s (p.pair (c x) (c x))).Dom := by
    obtain ⟨z, hz⟩ := hcz x
    obtain ⟨e, he, -⟩ := hss _ (z, z) ⟨x, c x, c x, rfl, hz, hz⟩
    exact Part.dom_iff_mem.mpr ⟨e, he⟩
  let n (x : P) : A := (p.app s (p.pair (c x) (c x))).get (hsdom x)
  have hn (x : P) : n x ∈ p.app s (p.pair (c x) (c x)) := Part.get_mem _
  let g : P ⟶ cliqueAssembly E := {
    toFun x := ⟨({z | F (c x) (x, z)}, n x), hcz x, fun z hz z' hz' => by
      obtain ⟨e, he, heE⟩ := hss _ (z, z') ⟨x, c x, c x, rfl, hz, hz'⟩
      rw [Part.mem_unique (hn x) he]
      exact heE⟩
    tracked := ⟨p.compose s (p.fanout (p.compose p.first t) (p.compose p.first t)),
      by permitted, fun b x hb => by
        have hb' : b = a x := Assembly.IsPartitioned.unique_realizer x b (a x) hb (ha x)
        subst hb'
        exact ⟨n x, mem_compose (mem_fanout (hc x) (hc x)) (hn x), rfl⟩⟩ }
  refine ⟨g, RealizabilityObject.Hom.eq_of_le ?_⟩
  change (Realizability.Relation.mk (Assembly.graphPred g)).comp
    (Realizability.Relation.mk (cliquePred E)) ≤ f.relation
  rw [← hFm]
  refine ⟨p.compose r (p.fanout (p.compose (p.compose p.first t) p.first)
    (p.compose p.second p.second)), by permitted, ?_⟩
  rintro _ ⟨x, z⟩ ⟨U, b, m, rfl, ⟨hgx, hb⟩, ⟨w, hw, e, rfl, he⟩⟩
  change g x = U at hgx
  subst hgx
  have hb' : b = a x := Assembly.IsPartitioned.unique_realizer x b (a x) hb (ha x)
  subst hb'
  obtain ⟨d, hd, hdF⟩ := hrr _ (x, z) ⟨w, c x, e, rfl, hw, he⟩
  exact ⟨d, mem_compose (mem_fanout (mem_compose (mem_first _ _) (hc x))
    (mem_compose (mem_second _ _) (mem_second _ _))) hd, hdF⟩

end Cliques

/-! ### Applications -/

variable (p) in
/-- **§2**, recursion for the natural numbers object `N`, without external choice: the start
and step lift through the clique cover, and `numeralRec` iterates the lifted step. -/
theorem numeral_recursion_exists (X : RealizabilityObject.{u, max u v} p)
    (z : globalOne.{u, v} p ⟶ X) (s : X ⟶ X) :
    ∃ f : numeralObject.{u, v} p ⟶ X, numeralZero p ≫ f = z ∧ numeralSucc p ≫ f = f ≫ s := by
  obtain ⟨E⟩ := nonempty_equalityPrograms X
  obtain ⟨a, ha⟩ := exists_cliqueLift E z
  obtain ⟨b, hb⟩ := exists_cliqueLift E (cliqueMap E ≫ s)
  let r := numeralRec a b
  refine ⟨Assembly.quotientMap r ≫ cliqueMap E, ?_, ?_⟩
  · rw [← Category.assoc]
    change (Assembly.embedding.map (zeroHom p) ≫ Assembly.embedding.map r) ≫ _ = _
    rw [← Assembly.embedding.map_comp, numeralRec_zero]
    exact ha
  · change Assembly.embedding.map (succHom p) ≫ Assembly.embedding.map r ≫ cliqueMap E = _
    rw [← Category.assoc, ← Assembly.embedding.map_comp, numeralRec_succ,
      Assembly.embedding.map_comp, Category.assoc]
    erw [hb]
    rw [Category.assoc]
    rfl

variable (p) in
/-- **§4.2**, definition by cases on the bit object, without external choice: each of the two
global elements lifts through the clique cover. -/
theorem exists_bitCases {Y : RealizabilityObject.{u, max u v} p}
    (y : Bool → (globalOne.{u, v} p ⟶ Y)) :
    ∃ k : bitObject.{u, v} p ⟶ Y, ∀ b, bitPoint p b ≫ k = y b := by
  obtain ⟨E⟩ := nonempty_equalityPrograms Y
  have lifts (b : Bool) : ∃ a : (cliqueAssembly E).Point,
      assemblyPoint (cliqueAssembly E) a ≫ cliqueMap E = y b := by
    obtain ⟨g, hg⟩ := exists_cliqueLift E (y b)
    refine ⟨Assembly.embeddedElementEquiv (cliqueAssembly E) (Assembly.quotientMap g), ?_⟩
    rw [show assemblyPoint (cliqueAssembly E) (Assembly.embeddedElementEquiv (cliqueAssembly E)
        (Assembly.quotientMap g)) = Assembly.quotientMap g from
      (Assembly.embeddedElementEquiv (cliqueAssembly E)).symm_apply_apply _]
    exact hg
  obtain ⟨x₀, hx₀⟩ := lifts false
  obtain ⟨x₁, hx₁⟩ := lifts true
  let x : Bool → (cliqueAssembly E).Point := fun b => Bool.rec x₀ x₁ b
  have hx (b : Bool) : assemblyPoint _ (x b) ≫ cliqueMap E = y b := by
    cases b
    exacts [hx₀, hx₁]
  refine ⟨Assembly.quotientMap (bitCases p x) ≫ cliqueMap E, fun b => ?_⟩
  rw [bitPoint, ← Category.assoc, assemblyPoint_natural]
  convert hx b using 3
  exact Subtype.ext rfl

/-- A subobject of the quotient of an assembly is total once the identity factors through the
clique cover of its domain. -/
theorem eq_top_of_cliqueSection {W : Assembly.{u, max u v} p}
    (S : Subobject (Assembly.quotientObject W))
    (E : EqualityPrograms (S : RealizabilityObject.{u, max u v} p)) (s : W ⟶ cliqueAssembly E)
    (hs : Assembly.quotientMap s ≫ cliqueMap E ≫ S.arrow = 𝟙 _) : S = ⊤ := by
  have : IsSplitEpi S.arrow :=
    IsSplitEpi.mk' ⟨Assembly.quotientMap s ≫ cliqueMap E, by rw [Category.assoc]; exact hs⟩
  have : IsIso S.arrow := isIso_of_mono_of_isSplitEpi _
  exact Subobject.eq_top_of_isIso_arrow S

/-- **Lemma 25.5**, sums, without external choice: the two summand inclusions of a tagged sum of
partitioned assemblies jointly cover it. The section is assembled from lifts through the clique
cover. -/
theorem sup_imageSubobject_sum (X Y : Assembly.{u, max u v} p) [Assembly.IsPartitioned X]
    [Assembly.IsPartitioned Y] :
    imageSubobject (Assembly.quotientMap (sumInl X Y)) ⊔
      imageSubobject (Assembly.quotientMap (sumInr X Y)) = ⊤ := by
  obtain ⟨E⟩ := nonempty_equalityPrograms ((imageSubobject (Assembly.quotientMap (sumInl X Y)) ⊔
    imageSubobject (Assembly.quotientMap (sumInr X Y)) : Subobject _) :
      RealizabilityObject.{u, max u v} p)
  obtain ⟨g, hg⟩ := Assembly.embedding_full (cliqueMap E ≫ Subobject.arrow _)
  have lift (W : Assembly.{u, max u v} p) [Assembly.IsPartitioned W] (i : W ⟶ sumAssembly X Y)
      (hi : imageSubobject (Assembly.quotientMap i) ≤ imageSubobject (Assembly.quotientMap
        (sumInl X Y)) ⊔ imageSubobject (Assembly.quotientMap (sumInr X Y))) :
      ∃ k : W ⟶ cliqueAssembly E, k ≫ g = i := by
    obtain ⟨k, hk⟩ := exists_cliqueLift E
      (factorThruImageSubobject (Assembly.quotientMap i) ≫ Subobject.ofLE _ _ hi)
    refine ⟨k, Assembly.embedding.map_injective ?_⟩
    change Assembly.quotientMap (k ≫ g) = Assembly.quotientMap i
    rw [quotientMap_comp, show Assembly.quotientMap g = _ from hg, reassoc_of% hk]
    simp
  obtain ⟨k₁, hk₁⟩ := lift X (sumInl X Y) le_sup_left
  obtain ⟨k₂, hk₂⟩ := lift Y (sumInr X Y) le_sup_right
  refine eq_top_of_cliqueSection _ E (sumDesc k₁ k₂) ?_
  have : sumDesc k₁ k₂ ≫ g = 𝟙 _ := sum_hom_ext
    (by rw [← Category.assoc, sumInl_desc, hk₁, Category.comp_id])
    (by rw [← Category.assoc, sumInr_desc, hk₂, Category.comp_id])
  rw [← show Assembly.quotientMap g = _ from hg, ← quotientMap_comp, this]
  exact Assembly.embedding.map_id _

end EffectiveDomainTheory.Relative.ChoiceFree
