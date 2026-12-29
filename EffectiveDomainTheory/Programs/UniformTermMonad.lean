import EffectiveDomainTheory.Programs.MatchingTrees
import EffectiveDomainTheory.Semidecidability.ExactLexCompletion

/-!
# The term monad on families in `Eff`, uniformly in the operation name (Proposition 40.3)

"It also gives a monad on families in `Eff`, agreeing on the presented trees."

The signature is any named signature with tracked sorting data, with finitely or infinitely many
constructors, and a family is an object over the object of sorts. A family `Y` is presented by names
`V ↠ Y` with names `K` of the equalities. The trees with leaves in `K` are names of equalities
between the trees with leaves in `V`: they form a tracked equivalence relation, whose transitivity
matches the leaves of two trees (`exists_matchTree`). The terms over `Y` are the quotient.

* `NamedRelation`, `exists_namesQuotient`: the quotient of names by a tracked equivalence relation;
  two tracked families of names are identified exactly when a tracked family relates them.
* `exists_quotAlg`: the constructor nodes descend, for all constructors at once.
* `IsFree`: free algebras; `isFree_trees`: the trees over presented families are free;
  `exists_isFree`: every family has a free algebra.
* `namedTerms hG P`: the `Terms` of the signature. Its monad on the families over the sorts is
  `(namedTerms hG P).monad`, by `Terms.monad`.
* **Agreement on the presented trees**: `presentedTerms`, with `presentedTerms_hom`,
  `var_presentedTerms`, `presentedTerms_bind`, `presentedTerms_map` and `presentedTerms_join`.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v

namespace EffectiveDomainTheory.Relative

open CategoryTheory CategoryTheory.Limits
open EffectiveTopos EffectiveTopos.Computability EffectiveTopos.Realizability
open EffectiveTopos.RealizabilityObject
open Programs TermSignature

variable {A : Type u} {p : RelativePCA A}

/-! ## Quotients of names -/

section Quotient

variable (p) in
/-- **A tracked equivalence relation** on a named carrier, with names of proofs. -/
structure NamedRelation (X : Type (max u v)) [Named p X] where
  /-- The names of related pairs. -/
  K : Type (max u v)
  [named : Named p K]
  /-- The first element. -/
  l : K → X
  /-- The second element. -/
  r : K → X
  l_tracked : Tracked p l
  r_tracked : Tracked p r
  refl : ∃ e : X → K, Tracked p e ∧ (∀ x, l (e x) = x) ∧ ∀ x, r (e x) = x
  symm : ∃ e : K → K, Tracked p e ∧ (∀ k, l (e k) = r k) ∧ ∀ k, r (e k) = l k
  trans : ∃ e : Matching r l → K, Tracked p e ∧ (∀ m, l (e m) = l m.1.1) ∧ ∀ m, r (e m) = r m.1.2

attribute [instance] NamedRelation.named

variable {X : Type (max u v)} [Named p X]

/-- The object of the exact completion given by a tracked equivalence relation. -/
def NamedRelation.toExactLex (ℛ : NamedRelation.{u, v} p X) : ExactLex (PAsm.{u, v} p) where
  base := ⟨assemblyOf p X, inferInstance⟩
  rel := ⟨assemblyOf p ℛ.K, inferInstance⟩
  fst := ObjectProperty.homMk (homOfTracked ℛ.l ℛ.l_tracked)
  snd := ObjectProperty.homMk (homOfTracked ℛ.r ℛ.r_tracked)
  refl := by
    obtain ⟨e, he, h₁, h₂⟩ := ℛ.refl
    exact ⟨ObjectProperty.homMk (homOfTracked e he),
      ObjectProperty.hom_ext _ (Assembly.Hom.ext h₁),
      ObjectProperty.hom_ext _ (Assembly.Hom.ext h₂)⟩
  symm := by
    obtain ⟨e, he, h₁, h₂⟩ := ℛ.symm
    exact ⟨ObjectProperty.homMk (homOfTracked e he),
      ObjectProperty.hom_ext _ (Assembly.Hom.ext h₁),
      ObjectProperty.hom_ext _ (Assembly.Hom.ext h₂)⟩
  trans T x y h := by
    obtain ⟨e, he, h₁, h₂⟩ := ℛ.trans
    have hm : ∀ t, ℛ.r (x.hom.toFun t) = ℛ.l (y.hom.toFun t) := fun t =>
      congrArg (fun k : T ⟶ _ => k.hom.toFun t) h
    let m : T.obj ⟶ assemblyOf p (Matching ℛ.r ℛ.l) :=
      { toFun := fun t => ⟨(x.hom.toFun t, y.hom.toFun t), hm t⟩
        tracked := by
          obtain ⟨a, ha, ea⟩ := x.hom.tracked
          obtain ⟨b, hb, eb⟩ := y.hom.tracked
          refine ⟨p.fanout a b, RelativePCA.fanout_mem ha hb, fun c t hc => ?_⟩
          obtain ⟨a', h₁, h₁'⟩ := ea c t hc
          obtain ⟨b', h₂, h₂'⟩ := eb c t hc
          refine ⟨p.pair a' b', ?_, ?_⟩
          · rw [p.app_fanout, Part.eq_some_iff.mpr h₁, Part.eq_some_iff.mpr h₂]
            simp
          · rw [show a' = _ from h₁', show b' = _ from h₂']
            rfl }
    exact ⟨ObjectProperty.homMk (m ≫ homOfTracked e he),
      ObjectProperty.hom_ext _ (Assembly.Hom.ext fun t => h₁ _),
      ObjectProperty.hom_ext _ (Assembly.Hom.ext fun t => h₂ _)⟩

/-- **The quotient of names by a tracked equivalence relation** identifies exactly the related
names. -/
theorem exists_namesQuotient (ℛ : NamedRelation.{u, v} p X) :
    ∃ (Q : RealizabilityObject.{u, max u v} p) (c : Names.{u, v} p X ⟶ Q), IsRegularEpi c ∧
      ∀ ⦃W : Type (max u v)⦄ [Named p W] (a b : W → X) (ha : Tracked p a) (hb : Tracked p b),
        mapNames.{u, v} a ha ≫ c = mapNames.{u, v} b hb ≫ c ↔
          ∃ k : W → ℛ.K, Tracked p k ∧ (∀ w, ℛ.l (k w) = a w) ∧ ∀ w, ℛ.r (k w) = b w := by
  let y := partitionedEmbedding.{u, v} p
  have hproj : ∀ P : PAsm.{u, v} p, RegularProjective (y.obj P) :=
    fun P => have := P.property; regularProjective_quotientObject P.obj
  have hcov : ∀ Z : RealizabilityObject.{u, max u v} p,
      ∃ (P : PAsm.{u, v} p) (q : y.obj P ⟶ Z), IsRegularEpi q := fun Z =>
    let P := partitionedPresentation Z
    ⟨⟨P.base, P.partitioned⟩, P.quotient, P.regularEpi⟩
  refine ⟨_, ExactLex.cover y hcov ℛ.toExactLex, inferInstance, fun W _ a b ha hb => ?_⟩
  let W' : PAsm.{u, v} p := ⟨assemblyOf p W, inferInstance⟩
  let a' : W' ⟶ ℛ.toExactLex.base := ObjectProperty.homMk (homOfTracked a ha)
  let b' : W' ⟶ ℛ.toExactLex.base := ObjectProperty.homMk (homOfTracked b hb)
  refine (ExactLex.map_cover_eq_iff y hproj hcov (X := ℛ.toExactLex) a' b').trans ⟨?_, ?_⟩
  · rintro ⟨h, h₁, h₂⟩
    exact ⟨h.hom.toFun, tracked_of_hom h.hom,
      fun w => congrArg (fun k : W' ⟶ _ => k.hom.toFun w) h₁,
      fun w => congrArg (fun k : W' ⟶ _ => k.hom.toFun w) h₂⟩
  · rintro ⟨k, hk, h₁, h₂⟩
    exact ⟨ObjectProperty.homMk (homOfTracked k hk),
      ObjectProperty.hom_ext _ (Assembly.Hom.ext h₁),
      ObjectProperty.hom_ext _ (Assembly.Hom.ext h₂)⟩

/-- Descent along a cover of names is checked on tracked families of names. -/
theorem exists_desc_of_names {Q Z : RealizabilityObject.{u, max u v} p} (c : Names.{u, v} p X ⟶ Q)
    [IsRegularEpi c] (f : Names.{u, v} p X ⟶ Z)
    (h : ∀ ⦃W : Type (max u v)⦄ [Named p W] (a b : W → X) (ha : Tracked p a) (hb : Tracked p b),
      mapNames.{u, v} a ha ≫ c = mapNames.{u, v} b hb ≫ c →
        mapNames.{u, v} a ha ≫ f = mapNames.{u, v} b hb ≫ f) : ∃ g : Q ⟶ Z, c ≫ g = f := by
  refine exists_desc_of_regularEpi c f fun {T} a b e => ?_
  obtain ⟨W, _, d, _⟩ := exists_names.{u, v} T
  obtain ⟨a', ha, ea⟩ := exists_mapNames.{u, v} (d ≫ a)
  obtain ⟨b', hb, eb⟩ := exists_mapNames.{u, v} (d ≫ b)
  rw [← cancel_epi d, ← Category.assoc, ← Category.assoc, ← ea, ← eb]
  exact h a' b' ha hb (by rw [ea, eb, Category.assoc, Category.assoc, e])

end Quotient

variable {I : Type} {R : Type (max u v)} {G : TreeSignature I R}
variable [Named p I] [Named p R] [Named p G.Srt] (hG : TrackedSignature p G)

/-! ## Quotient algebras -/

section QuotAlg

variable {Λ Z₀ Z Z' : Over (sortObject.{u, v} p G)} (A₀ : Alg (namedSignature.{u, v} hG) Λ Z₀)
  (q : Z₀ ⟶ Z) [IsRegularEpi q.left]

/-- The nodes of an algebra do not distinguish arguments with the same image. -/
def NodeRespects : Prop :=
  ∀ ⦃T : RealizabilityObject.{u, max u v} p⦄ (r : T ⟶ (namedSignature.{u, v} hG).Op)
    (a a' : (namedSignature.{u, v} hG).children r ⟶ Z₀.left)
    (h : a ≫ Z₀.hom = (namedSignature.{u, v} hG).childSort r)
    (h' : a' ≫ Z₀.hom = (namedSignature.{u, v} hG).childSort r),
    a ≫ q.left = a' ≫ q.left → A₀.node r a h ≫ q.left = A₀.node r a' h' ≫ q.left

variable {A₀ q}

omit [IsRegularEpi q.left] [Named p I] [Named p R] in
theorem sort_of_lift {T : RealizabilityObject.{u, max u v} p} {a₀ : T ⟶ Z₀.left} {a : T ⟶ Z.left}
    {b : T ⟶ sortObject.{u, v} p G} (e : a₀ ≫ q.left = a) (h : a ≫ Z.hom = b) :
    a₀ ≫ Z₀.hom = b := by
  rw [← Over.w q, ← Category.assoc, e, h]

/-- After a cover of the stage, the arguments lift. -/
theorem exists_argLift {T : RealizabilityObject.{u, max u v} p}
    (r : T ⟶ (namedSignature.{u, v} hG).Op) (a : (namedSignature.{u, v} hG).children r ⟶ Z.left) :
    ∃ (X : Type (max u v)) (_ : Named p X) (c : Names.{u, v} p X ⟶ T) (_ : IsRegularEpi c)
      (a₀ : (namedSignature.{u, v} hG).children (c ≫ r) ⟶ Z₀.left),
        a₀ ≫ q.left = (namedSignature.{u, v} hG).childMap c rfl ≫ a := by
  obtain ⟨X, _, c, hc⟩ := exists_names.{u, v} T
  obtain ⟨g, hg, eg⟩ := exists_mapNames.{u, v} (Y := R) (c ≫ r)
  obtain ⟨a₀, h⟩ := children_projective hG hg q.left ((namedSignature.{u, v} hG).childMap c eg ≫ a)
  have gen : ∀ (r₁ : Names.{u, v} p X ⟶ (namedSignature.{u, v} hG).Op) (e : r₁ = c ≫ r),
      (∃ a₀ : (namedSignature.{u, v} hG).children r₁ ⟶ Z₀.left,
        a₀ ≫ q.left = (namedSignature.{u, v} hG).childMap c e ≫ a) →
      ∃ a₀ : (namedSignature.{u, v} hG).children (c ≫ r) ⟶ Z₀.left,
        a₀ ≫ q.left = (namedSignature.{u, v} hG).childMap c rfl ≫ a := by
    rintro _ rfl h
    exact h
  exact ⟨X, _, c, hc, gen _ eg ⟨a₀, h⟩⟩

variable (hq : NodeRespects hG A₀ q)
include hq

/-- The descended node, with its values on all lifts of the arguments. -/
theorem exists_quotNode {T : RealizabilityObject.{u, max u v} p}
    (r : T ⟶ (namedSignature.{u, v} hG).Op) (a : (namedSignature.{u, v} hG).children r ⟶ Z.left)
    (h : a ≫ Z.hom = (namedSignature.{u, v} hG).childSort r) :
    ∃ n : T ⟶ Z.left, ∀ ⦃T' : RealizabilityObject.{u, max u v} p⦄ (e : T' ⟶ T)
      (r' : T' ⟶ (namedSignature.{u, v} hG).Op) (hr : r' = e ≫ r)
      (a₀ : (namedSignature.{u, v} hG).children r' ⟶ Z₀.left)
      (h₀ : a₀ ≫ Z₀.hom = (namedSignature.{u, v} hG).childSort r'),
      a₀ ≫ q.left = (namedSignature.{u, v} hG).childMap e hr ≫ a →
        e ≫ n = A₀.node r' a₀ h₀ ≫ q.left := by
  obtain ⟨X, _, c, _, a₁, ha₁⟩ := exists_argLift (q := q) hG r a
  have hs₁ : a₁ ≫ Z₀.hom = (namedSignature.{u, v} hG).childSort (c ≫ r) :=
    sort_of_lift ha₁ (by rw [Category.assoc, h, childMap_sort])
  -- two lifts over the same point of `T` have the same node
  have key : ∀ {T₁ : RealizabilityObject.{u, max u v} p} (x : T₁ ⟶ Names.{u, v} p X)
      (r₁ : T₁ ⟶ (namedSignature.{u, v} hG).Op) (hr₁ : r₁ = (x ≫ c) ≫ r)
      (a₀ : (namedSignature.{u, v} hG).children r₁ ⟶ Z₀.left)
      (h₀ : a₀ ≫ Z₀.hom = (namedSignature.{u, v} hG).childSort r₁),
      a₀ ≫ q.left = (namedSignature.{u, v} hG).childMap (x ≫ c) hr₁ ≫ a →
        x ≫ A₀.node (c ≫ r) a₁ hs₁ ≫ q.left = A₀.node r₁ a₀ h₀ ≫ q.left := by
    intro T₁ x r₁ hr₁ a₀ h₀ e₀
    have hr₂ : r₁ = x ≫ c ≫ r := hr₁.trans (Category.assoc ..)
    rw [← Category.assoc,
      A₀.node_comp x _ r₁ hr₂ a₁ hs₁ (by rw [Category.assoc, hs₁, childMap_sort])]
    refine hq _ _ _ _ _ ?_
    rw [Category.assoc, ha₁, ← Category.assoc,
      (namedSignature.{u, v} hG).childMap_comp c x rfl hr₂ hr₁, e₀]
  obtain ⟨n, hn⟩ := exists_desc_of_regularEpi c (A₀.node (c ≫ r) a₁ hs₁ ≫ q.left)
    fun {T₁} x y hxy => by
      have hr₁ : x ≫ c ≫ r = (x ≫ c) ≫ r := (Category.assoc ..).symm
      have hr₂ : x ≫ c ≫ r = (y ≫ c) ≫ r := by rw [← hxy, Category.assoc]
      have hy : x ≫ c ≫ r = y ≫ c ≫ r := by rw [hr₂, Category.assoc]
      have e₁ : ((namedSignature.{u, v} hG).childMap y hy ≫ a₁) ≫ q.left =
          (namedSignature.{u, v} hG).childMap (y ≫ c) hr₂ ≫ a := by
        rw [Category.assoc, ha₁]
        exact (Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ a) ((namedSignature.{u, v} hG).childMap_comp c y rfl hy hr₂))
      have e₂ : (namedSignature.{u, v} hG).childMap (y ≫ c) hr₂ =
          (namedSignature.{u, v} hG).childMap (x ≫ c) hr₁ :=
        pullback.hom_ext (by rw [childMap_fst, childMap_fst, hxy])
          (by rw [childMap_snd, childMap_snd])
      rw [key x _ hr₁ _ (by rw [Category.assoc, hs₁, childMap_sort]) (e₁.trans (by rw [e₂])),
        key y _ hr₂ _ (by rw [Category.assoc, hs₁, childMap_sort]) e₁]
  refine ⟨n, fun T' e r' hr a₀ h₀ e₀ => ?_⟩
  have : IsRegularEpi (pullback.fst e c) :=
    Regular.regularEpiIsStableUnderBaseChange.of_isPullback (IsPullback.of_hasPullback e c).flip
      ‹IsRegularEpi c›
  have hr₁ : pullback.fst e c ≫ r' = (pullback.snd e c ≫ c) ≫ r := by
    rw [hr, ← Category.assoc, pullback.condition]
  have hr₂ : pullback.fst e c ≫ r' = (pullback.fst e c ≫ e) ≫ r := by rw [hr, Category.assoc]
  rw [← cancel_epi (pullback.fst e c), ← Category.assoc, pullback.condition, Category.assoc, hn,
    ← Category.assoc (pullback.fst e c), A₀.node_comp _ r' _ rfl a₀ h₀ (by
      rw [Category.assoc, h₀, childMap_sort])]
  refine key _ _ hr₁ _ _ ?_
  rw [Category.assoc, e₀, ← Category.assoc,
    (namedSignature.{u, v} hG).childMap_comp e _ hr rfl hr₂]
  congr 1
  exact pullback.hom_ext (by rw [childMap_fst, childMap_fst, pullback.condition])
    (by rw [childMap_snd, childMap_snd])

/-- **The nodes descend to the quotient**, for all constructors at once. -/
theorem exists_quotAlg : ∃ A₁ : Alg (namedSignature.{u, v} hG) Λ Z, IsHom A₀ A₁ q := by
  choose n hn using fun (T : RealizabilityObject.{u, max u v} p)
    (r : T ⟶ (namedSignature.{u, v} hG).Op) a h => exists_quotNode (T := T) hG hq r a h
  -- the node on a cover where the arguments lift
  have cov : ∀ {T : RealizabilityObject.{u, max u v} p} (r : T ⟶ (namedSignature.{u, v} hG).Op)
      (a : (namedSignature.{u, v} hG).children r ⟶ Z.left)
      (_ : a ≫ Z.hom = (namedSignature.{u, v} hG).childSort r),
      ∃ (X : Type (max u v)) (_ : Named p X) (c : Names.{u, v} p X ⟶ T) (_ : IsRegularEpi c)
        (a₀ : (namedSignature.{u, v} hG).children (c ≫ r) ⟶ Z₀.left)
        (_ : a₀ ≫ Z₀.hom = (namedSignature.{u, v} hG).childSort (c ≫ r)),
          a₀ ≫ q.left = (namedSignature.{u, v} hG).childMap c rfl ≫ a := fun r a h => by
    obtain ⟨X, i, c, hc, a₀, h₀⟩ := exists_argLift (q := q) hG r a
    exact ⟨X, i, c, hc, a₀, sort_of_lift h₀ (by rw [Category.assoc, h, childMap_sort]), h₀⟩
  let A₁ : Alg (namedSignature.{u, v} hG) Λ Z :=
    { lit := A₀.lit ≫ q
      node := fun {T} r a h => n T r a h
      node_sort := fun r a h => by
        obtain ⟨X, _, c, _, a₀, h₀, e₀⟩ := cov r a h
        rw [← cancel_epi c, ← Category.assoc, hn _ r a h c _ rfl a₀ h₀ e₀, Category.assoc, Over.w,
          A₀.node_sort, Category.assoc]
      node_comp := fun {T T'} e r r' hr a h h' => by
        obtain ⟨X, _, c, _, a₀, h₀, e₀⟩ := cov r' _ h'
        have hr' : c ≫ r' = (c ≫ e) ≫ r := by rw [hr, Category.assoc]
        rw [← cancel_epi c, ← Category.assoc, hn _ r' _ h' c _ rfl a₀ h₀ e₀]
        refine hn _ r a h (c ≫ e) _ hr' a₀ h₀ ?_
        rw [e₀, ← Category.assoc, (namedSignature.{u, v} hG).childMap_comp e c hr rfl hr'] }
  refine ⟨A₁, rfl, fun {T} r a h => ?_⟩
  have k := hn _ r (a ≫ q.left) (sort_comp q h) (𝟙 T) r (Category.id_comp r).symm a h (by
    rw [childMap_id _ _ rfl, eqToHom_refl, Category.id_comp])
  rw [← k, Category.id_comp]

omit hq in
/-- A map out of a quotient algebra is a map of algebras when its composite with the projection
is. -/
theorem isHom_of_quot {A₁ : Alg (namedSignature.{u, v} hG) Λ Z}
    {B : Alg (namedSignature.{u, v} hG) Λ Z'} {f : Z ⟶ Z'} (h₁ : IsHom A₀ A₁ q)
    (h : IsHom A₀ B (q ≫ f)) : IsHom A₁ B f where
  lit := by rw [← h₁.lit, Category.assoc, h.lit]
  node {T} r a ha := by
    obtain ⟨X, _, c, _, a₀, e₀⟩ := exists_argLift (q := q) hG r a
    have h₀ : a₀ ≫ Z₀.hom = (namedSignature.{u, v} hG).childSort (c ≫ r) :=
      sort_of_lift e₀ (by rw [Category.assoc, ha, childMap_sort])
    rw [← cancel_epi c, ← Category.assoc, A₁.node_comp c r _ rfl a ha (by
      rw [Category.assoc, ha, childMap_sort]), B.node_comp c r _ rfl _ (sort_comp f ha) (by
      rw [Category.assoc, sort_comp f ha, childMap_sort])]
    have k₁ : A₁.node (c ≫ r) ((namedSignature.{u, v} hG).childMap c rfl ≫ a) (by
        rw [Category.assoc, ha, childMap_sort]) = A₀.node (c ≫ r) a₀ h₀ ≫ q.left :=
      (A₁.node_congr e₀.symm _ _).trans (h₁.node _ a₀ h₀).symm
    rw [k₁, Category.assoc]
    refine (h.node _ a₀ h₀).trans (B.node_congr ?_ _ _)
    rw [Over.comp_left, ← Category.assoc, e₀, Category.assoc]

end QuotAlg

/-! ## Free algebras -/

section Free

variable {Λ : Over (sortObject.{u, v} p G)}

/-- **The free algebra** on a family. -/
structure IsFree {Y Z : Over (sortObject.{u, v} p G)} (B : Alg (namedSignature.{u, v} hG) Λ Z)
    (η : Y ⟶ Z) : Prop where
  fold : ∀ {Z' : Over (sortObject.{u, v} p G)} (B' : Alg (namedSignature.{u, v} hG) Λ Z')
    (φ : Y ⟶ Z'), ∃ g : Z ⟶ Z', IsHom B B' g ∧ η ≫ g = φ
  ext : ∀ {Z' : Over (sortObject.{u, v} p G)} {B' : Alg (namedSignature.{u, v} hG) Λ Z'}
    {g g' : Z ⟶ Z'}, IsHom B B' g → IsHom B B' g' → η ≫ g = η ≫ g' → g = g'

/-- Free algebras on the same family are isomorphic, as algebras. -/
theorem IsFree.exists_iso {Y Z Z' : Over (sortObject.{u, v} p G)}
    {B : Alg (namedSignature.{u, v} hG) Λ Z} {η : Y ⟶ Z} (h : IsFree hG B η)
    {B' : Alg (namedSignature.{u, v} hG) Λ Z'} {η' : Y ⟶ Z'} (h' : IsFree hG B' η') :
    ∃ e : Z ≅ Z', IsHom B B' e.hom ∧ IsHom B' B e.inv ∧ η ≫ e.hom = η' := by
  obtain ⟨f, hf, ef⟩ := h.fold B' η'
  obtain ⟨g, hg, eg⟩ := h'.fold B η
  exact ⟨⟨f, g, h.ext (hf.comp hg) (IsHom.id _) (by
    rw [← Category.assoc, ef, eg, Category.comp_id]), h'.ext (hg.comp hf) (IsHom.id _) (by
    rw [← Category.assoc, eg, ef, Category.comp_id])⟩, hf, hg, ef⟩

variable (P : I → Type (max u v)) [∀ i, Named p (P i)]
variable {V : G.Srt → Type (max u v)} [∀ s, Named p (V s)]
  {hV : Tracked p (SortedPoint.sort : SortedPoint V → G.Srt)}

/-- **The trees over a presented family are free.** -/
theorem isFree_trees : IsFree hG (treeAlg P hG hV) (treeVar P hG hV) where
  fold B φ := exists_treeFold hG hV B φ
  ext hf hg h := tree_hom_ext hG hV hf hg h

variable {V' : G.Srt → Type (max u v)} [∀ s, Named p (V' s)]
  {hV' : Tracked p (SortedPoint.sort : SortedPoint V' → G.Srt)}

variable {P} in
/-- Substitution on names is a map of the algebras of trees. -/
theorem isHom_bindPt {σ : SortedPoint V → Tree G P V'} (hσ : ∀ x, (σ x).sort = x.sort)
    (tσ : Tracked p σ) : IsHom (treeAlg P hG hV) (treeAlg P hG hV')
      (displayedMap (bindPt σ hσ) (tracked_bindPt hσ tσ) fun _ => rfl) := by
  refine isHom_treeAlg hG hV ?_ ?_
  · exact Over.OverMorphism.ext ((mapNames_comp tracked_litPt (tracked_bindPt hσ tσ)).trans
      (mapNames_congr _ _ fun z => bindPt_lit σ hσ z))
  · have k := node_nodeMap hG (hs := tracked_treeSort hG hV) (hs' := tracked_treeSort hG hV')
      (tracked_bindPt hσ tσ) (fun _ => rfl) (treeAlg P hG hV') (𝟙 _)
    have k' := treeAlg_hom hG hV' (IsHom.id (treeAlg P hG hV'))
    rw [← k'] at k
    refine Eq.trans ?_ (k.trans ((treeAlg P hG hV').node_congr
      (congrArg (fun z : trees P hG hV ⟶ trees P hG hV' =>
        nodeArg.{u, v} hG (SortedPoint.sort (V := Syn G P V)) ≫ z.left) (Category.comp_id _)) _ _))
    exact (mapNames_comp tracked_synNodePt (tracked_bindPt hσ tσ)).trans
      ((mapNames_congr _ _ fun z => bindPt_node σ hσ z).trans
        ((mapNames_comp _ tracked_synNodePt).symm.trans
          (congrArg (mapNames.{u, v} _ _ ≫ ·) (Category.comp_id _).symm)))

/-! ### The free algebra on an arbitrary family -/

variable {P} in
/-- Relabelling on names is a map of the algebras of trees. -/
theorem isHom_mapPt {f : SortedPoint V → SortedPoint V'} (hf : ∀ x, (f x).sort = x.sort)
    (tf : Tracked p f) : IsHom (treeAlg P hG hV) (treeAlg P hG hV')
      (displayedMap (mapPt f hf) (tracked_mapPt hf tf) fun _ => rfl) :=
  isHom_bindPt hG hf (tracked_varPt.comp tf)

/-! ### The free algebra on an arbitrary family -/

/-- **A presentation of a family by names**, with names of the equalities. -/
structure FamilyPresentation (Y : Over (sortObject.{u, v} p G)) where
  /-- The names of the elements. -/
  V : G.Srt → Type (max u v)
  /-- The names of the equalities. -/
  K : G.Srt → Type (max u v)
  [namedV : ∀ s, Named p (V s)]
  [namedK : ∀ s, Named p (K s)]
  hV : Tracked p (SortedPoint.sort : SortedPoint V → G.Srt)
  hK : Tracked p (SortedPoint.sort : SortedPoint K → G.Srt)
  /-- The named elements. -/
  c : displayed.{u, v} (SortedPoint.sort : SortedPoint V → G.Srt) hV ⟶ Y
  [cover : IsRegularEpi c.left]
  /-- The left side of an equality. -/
  l : SortedPoint K → SortedPoint V
  /-- The right side of an equality. -/
  r : SortedPoint K → SortedPoint V
  l_tracked : Tracked p l
  r_tracked : Tracked p r
  l_sort : ∀ k, (l k).sort = k.sort
  r_sort : ∀ k, (r k).sort = k.sort
  comm : mapNames.{u, v} l l_tracked ≫ c.left = mapNames.{u, v} r r_tracked ≫ c.left
  exact ⦃W : Type (max u v)⦄ [Named p W] (a b : W → SortedPoint V) (ha : Tracked p a)
    (hb : Tracked p b) : mapNames.{u, v} a ha ≫ c.left = mapNames.{u, v} b hb ≫ c.left →
      ∃ k : W → SortedPoint K, Tracked p k ∧ (∀ w, l (k w) = a w) ∧ ∀ w, r (k w) = b w

attribute [instance] FamilyPresentation.namedV FamilyPresentation.namedK FamilyPresentation.cover

omit [Named p I] [Named p R] in
/-- Every family has a presentation by names. -/
theorem nonempty_familyPresentation (Y : Over (sortObject.{u, v} p G)) :
    Nonempty (FamilyPresentation Y) := by
  obtain ⟨V, iV, hV, c, hc⟩ := exists_displayedCover Y
  let E : Over (sortObject.{u, v} p G) := Over.mk (pullback.fst c.left c.left ≫
    (displayed.{u, v} (SortedPoint.sort : SortedPoint V → G.Srt) hV).hom)
  obtain ⟨K, iK, hK, d, hd⟩ := exists_displayedCover E
  let π₁ : E ⟶ displayed.{u, v} (SortedPoint.sort : SortedPoint V → G.Srt) hV :=
    Over.homMk (pullback.fst c.left c.left)
  let π₂ : E ⟶ displayed.{u, v} (SortedPoint.sort : SortedPoint V → G.Srt) hV :=
    Over.homMk (pullback.snd c.left c.left) (by
      change _ = pullback.fst c.left c.left ≫ _
      rw [← Over.w c, ← Category.assoc, ← Category.assoc, pullback.condition])
  obtain ⟨l, hl, sl, el⟩ := exists_displayedMap (d ≫ π₁)
  obtain ⟨r, hr, sr, er⟩ := exists_displayedMap (d ≫ π₂)
  have el' : mapNames.{u, v} l hl = d.left ≫ pullback.fst c.left c.left := congrArg (·.left) el
  have er' : mapNames.{u, v} r hr = d.left ≫ pullback.snd c.left c.left := congrArg (·.left) er
  refine ⟨⟨V, K, hV, hK, c, l, r, hl, hr, sl, sr, ?_, fun W _ a b ha hb e => ?_⟩⟩
  · rw [el', er', Category.assoc, Category.assoc, pullback.condition]
  · obtain ⟨k, hk⟩ := names_projective d.left (pullback.lift _ _ e)
    obtain ⟨k, tk, rfl⟩ := exists_mapNames.{u, v} k
    refine ⟨k, tk, mapNames_injective.{u, v} (hf := hl.comp tk) (hg := ha) ?_,
      mapNames_injective.{u, v} (hf := hr.comp tk) (hg := hb) ?_⟩
    · rw [← mapNames_comp tk hl, el', ← Category.assoc, hk, pullback.lift_fst]
    · rw [← mapNames_comp tk hr, er', ← Category.assoc, hk, pullback.lift_snd]

variable {Y : Over (sortObject.{u, v} p G)} (F : FamilyPresentation Y)

/-- **The names of equalities of trees** are the trees whose leaves are names of equalities. -/
def treeRelation : NamedRelation.{u, v} p (Tree G P F.V) where
  K := Tree G P F.K
  l := mapPt F.l F.l_sort
  r := mapPt F.r F.r_sort
  l_tracked := tracked_mapPt _ F.l_tracked
  r_tracked := tracked_mapPt _ F.r_tracked
  refl := by
    obtain ⟨e, te, h₁, h₂⟩ := F.exact (fun x => x) (fun x => x) Tracked.id Tracked.id rfl
    have he : ∀ x, (e x).sort = x.sort := fun x => (F.l_sort _).symm.trans (by rw [h₁])
    exact ⟨mapPt e he, tracked_mapPt _ te, fun t => (mapPt_mapPt ..).trans (mapPt_id _ h₁ t),
      fun t => (mapPt_mapPt ..).trans (mapPt_id _ h₂ t)⟩
  symm := by
    obtain ⟨e, te, h₁, h₂⟩ := F.exact F.r F.l F.r_tracked F.l_tracked F.comm.symm
    have he : ∀ k, (e k).sort = k.sort := fun k => (F.l_sort _).symm.trans (by rw [h₁, F.r_sort])
    refine ⟨mapPt e he, tracked_mapPt _ te, fun t => (mapPt_mapPt ..).trans ?_,
      fun t => (mapPt_mapPt ..).trans ?_⟩
    · exact mapPt_congr h₁ t
    · exact mapPt_congr h₂ t
  trans := by
    -- names of the transitivity of the equalities of leaves
    obtain ⟨e, te, h₁, h₂⟩ := F.exact (fun m : SortedPoint (MatchLeaf F.l F.r) => F.l (matchFst m))
      (fun m => F.r (matchSnd m)) (F.l_tracked.comp tracked_matchFst)
      (F.r_tracked.comp tracked_matchSnd) (by
        rw [← mapNames_comp tracked_matchFst F.l_tracked,
          ← mapNames_comp tracked_matchSnd F.r_tracked, Category.assoc, Category.assoc, ← F.comm]
        refine (congrArg (mapNames.{u, v} matchFst tracked_matchFst ≫ ·) F.comm).trans ?_
        rw [← Category.assoc, ← Category.assoc, mapNames_comp, mapNames_comp]
        exact congrArg (· ≫ F.c.left) (mapNames_congr _ _ fun m => m.val.1.2))
    have he : ∀ m, (e m).sort = m.sort := fun m =>
      (F.l_sort _).symm.trans (by rw [h₁, F.l_sort, matchFst_sort])
    obtain ⟨t, ht, hm⟩ := exists_matchTree (P := P) F.l_sort F.r_sort hG
    choose w _ hw₁ hw₂ hw using fun m : Matching (mapPt (P := P) F.r F.r_sort)
      (mapPt (P := P) F.l F.l_sort) => hm m.1.1 m.1.2 m.2
    have tw : Tracked p w := by
      obtain ⟨s, hs, h⟩ := Tracked.pair (p := p) (tracked_matchingSnd (p := p)
        (f := mapPt (P := P) F.r F.r_sort) (g := mapPt (P := P) F.l F.l_sort)) tracked_matchingFst
      refine ⟨p.compose t s, by permitted, fun m => ?_⟩
      rw [p.app_compose, h, Part.bind_some]
      exact hw m
    refine ⟨fun m => mapPt e he (w m), (tracked_mapPt he te).comp tw, fun m => ?_, fun m => ?_⟩
    · refine (mapPt_mapPt ..).trans (Eq.trans ?_ (congrArg (mapPt F.l F.l_sort) (hw₁ m)))
      exact (mapPt_congr h₁ _).trans (mapPt_mapPt ..).symm
    · refine (mapPt_mapPt ..).trans (Eq.trans ?_ (congrArg (mapPt F.r F.r_sort) (hw₂ m)))
      exact (mapPt_congr h₂ _).trans (mapPt_mapPt ..).symm

include F in
/-- The trees over the elements of a family, up to equality of the leaves, form its free algebra. -/
theorem exists_isFree_of_presentation :
    ∃ (Z : Over (sortObject.{u, v} p G)) (B : Alg (namedSignature.{u, v} hG) (literals P hG) Z)
      (η : Y ⟶ Z), IsFree hG B η := by
  obtain ⟨Q, c, _, hc⟩ := exists_namesQuotient (treeRelation hG P F)
  -- relating names of trees gives equal elements of the quotient
  have rel : mapNames.{u, v} (mapPt (P := P) F.l F.l_sort) (tracked_mapPt _ F.l_tracked) ≫ c =
      mapNames.{u, v} (mapPt (P := P) F.r F.r_sort) (tracked_mapPt _ F.r_tracked) ≫ c :=
    (hc _ _ _ _).mpr ⟨fun k => k, Tracked.id, fun _ => rfl, fun _ => rfl⟩
  obtain ⟨s, hs⟩ := exists_desc_of_names c (trees P hG F.hV).hom fun W _ a b ha hb e => by
    obtain ⟨k, _, h₁, h₂⟩ := (hc a b ha hb).mp e
    refine (mapNames_comp ha _).trans ((mapNames_congr _ _ fun w => ?_).trans
      (mapNames_comp hb _).symm)
    have s₁ : (k w).sort = (a w).sort := congrArg SortedPoint.sort (h₁ w)
    have s₂ : (k w).sort = (b w).sort := congrArg SortedPoint.sort (h₂ w)
    exact congrArg ULift.up (s₁.symm.trans s₂)
  let Z : Over (sortObject.{u, v} p G) := Over.mk s
  let q : trees P hG F.hV ⟶ Z := Over.homMk c hs
  have : IsRegularEpi q.left := ‹IsRegularEpi c›
  let κ₁ : trees P hG F.hK ⟶ trees P hG F.hV :=
    displayedMap (mapPt F.l F.l_sort) (tracked_mapPt _ F.l_tracked) fun _ => rfl
  let κ₂ : trees P hG F.hK ⟶ trees P hG F.hV :=
    displayedMap (mapPt F.r F.r_sort) (tracked_mapPt _ F.r_tracked) fun _ => rfl
  have hκ₁ : IsHom (treeAlg P hG F.hK) (treeAlg P hG F.hV) κ₁ := isHom_mapPt hG F.l_sort F.l_tracked
  have hκ₂ : IsHom (treeAlg P hG F.hK) (treeAlg P hG F.hV) κ₂ := isHom_mapPt hG F.r_sort F.r_tracked
  -- the nodes respect equality of trees
  have resp : NodeRespects hG (treeAlg P hG F.hV) q := by
    intro T r a a' h h' e
    obtain ⟨X, _, d, _⟩ := exists_names.{u, v} T
    obtain ⟨g, hg, eg⟩ := exists_mapNames.{u, v} (Y := R) (d ≫ r)
    let χ := (childIso.{u, v} hG hg).hom ≫ (namedSignature.{u, v} hG).childMap d eg
    obtain ⟨b, hb, eb⟩ := exists_mapNames.{u, v} (Y := Tree G P F.V) (χ ≫ a)
    obtain ⟨b', hb', eb'⟩ := exists_mapNames.{u, v} (Y := Tree G P F.V) (χ ≫ a')
    obtain ⟨k, hk, k₁, k₂⟩ := (hc b b' hb hb').mp (by
      rw [eb, eb']
      exact (Category.assoc _ _ _).trans ((congrArg (χ ≫ ·) e).trans (Category.assoc _ _ _).symm))
    let w := (childIso.{u, v} hG hg).inv ≫ mapNames.{u, v} k hk
    have w₁ : w ≫ κ₁.left = (namedSignature.{u, v} hG).childMap d eg ≫ a := by
      rw [Category.assoc, Iso.inv_comp_eq, ← Category.assoc, ← eb]
      exact (mapNames_comp hk _).trans (mapNames_congr _ _ k₁)
    have w₂ : w ≫ κ₂.left = (namedSignature.{u, v} hG).childMap d eg ≫ a' := by
      rw [Category.assoc, Iso.inv_comp_eq, ← Category.assoc, ← eb']
      exact (mapNames_comp hk _).trans (mapNames_congr _ _ k₂)
    have hw : w ≫ (trees P hG F.hK).hom =
        (namedSignature.{u, v} hG).childSort (mapNames.{u, v} g hg) := by
      rw [← Over.w κ₁, ← Category.assoc, w₁, Category.assoc, h, childMap_sort]
    rw [← cancel_epi d, ← Category.assoc, ← Category.assoc,
      (treeAlg P hG F.hV).node_comp d r _ eg a h (by rw [Category.assoc, h, childMap_sort]),
      (treeAlg P hG F.hV).node_comp d r _ eg a' h' (by rw [Category.assoc, h', childMap_sort]),
      ← (treeAlg P hG F.hV).node_congr w₁ (sort_comp κ₁ hw) _,
      ← (treeAlg P hG F.hV).node_congr w₂ (sort_comp κ₂ hw) _, ← hκ₁.node _ w hw, ← hκ₂.node _ w hw,
      Category.assoc, Category.assoc]
    exact congrArg ((treeAlg P hG F.hK).node (mapNames.{u, v} g hg) w hw ≫ ·) rel
  obtain ⟨B, hB⟩ := exists_quotAlg hG resp
  -- the variables descend
  obtain ⟨η, hη⟩ := exists_desc_of_names F.c.left ((treeVar P hG F.hV).left ≫ c)
    fun W _ a b ha hb e => by
      obtain ⟨k, hk, h₁, h₂⟩ := F.exact a b ha hb e
      rw [← Category.assoc, ← Category.assoc]
      refine (congrArg (· ≫ c) (mapNames_comp ha tracked_varPt)).trans (Eq.trans ?_
        (congrArg (· ≫ c) (mapNames_comp hb tracked_varPt)).symm)
      refine (hc _ _ _ _).mpr
        ⟨fun w => varPt (k w), tracked_varPt.comp hk, fun w => ?_, fun w => ?_⟩
      · exact (mapPt_var F.l F.l_sort _).trans (congrArg varPt (h₁ w))
      · exact (mapPt_var F.r F.r_sort _).trans (congrArg varPt (h₂ w))
  have wη : η ≫ s = Y.hom := by
    rw [← cancel_epi F.c.left, ← Category.assoc, hη, Category.assoc, hs, Over.w, Over.w]
  let η' : Y ⟶ Z := Over.homMk η wη
  have hη' : F.c ≫ η' = treeVar P hG F.hV ≫ q := Over.OverMorphism.ext hη
  refine ⟨Z, B, η', fun B' φ => ?_, fun {Z'} {B'} {g g'} hg hg' e => ?_⟩
  · obtain ⟨g, hg, eg⟩ := exists_treeFold hG F.hV B' (F.c ≫ φ)
    have hK : κ₁ ≫ g = κ₂ ≫ g := by
      refine tree_hom_ext hG F.hK (hκ₁.comp hg) (hκ₂.comp hg) ?_
      have v₁ : treeVar P hG F.hK ≫ κ₁ =
          displayedMap F.l F.l_tracked F.l_sort ≫ treeVar P hG F.hV :=
        Over.OverMorphism.ext ((mapNames_comp tracked_varPt _).trans
          ((mapNames_congr _ _ fun x => mapPt_var _ _ x).trans
            (mapNames_comp F.l_tracked tracked_varPt).symm))
      have v₂ : treeVar P hG F.hK ≫ κ₂ =
          displayedMap F.r F.r_tracked F.r_sort ≫ treeVar P hG F.hV :=
        Over.OverMorphism.ext ((mapNames_comp tracked_varPt _).trans
          ((mapNames_congr _ _ fun x => mapPt_var _ _ x).trans
            (mapNames_comp F.r_tracked tracked_varPt).symm))
      rw [← Category.assoc, ← Category.assoc, v₁, v₂, Category.assoc, Category.assoc, eg,
        ← Category.assoc, ← Category.assoc]
      exact congrArg (· ≫ φ) (Over.OverMorphism.ext F.comm)
    obtain ⟨f, hf⟩ := exists_desc_of_names c g.left fun W _ a b ha hb e => by
      obtain ⟨k, hk, h₁, h₂⟩ := (hc a b ha hb).mp e
      have ea : mapNames.{u, v} a ha = mapNames.{u, v} k hk ≫ κ₁.left :=
        (mapNames_congr _ _ fun w => (h₁ w).symm).trans (mapNames_comp hk _).symm
      have eb : mapNames.{u, v} b hb = mapNames.{u, v} k hk ≫ κ₂.left :=
        (mapNames_congr _ _ fun w => (h₂ w).symm).trans (mapNames_comp hk _).symm
      rw [ea, eb, Category.assoc, Category.assoc]
      exact congrArg (mapNames.{u, v} k hk ≫ ·) (congrArg (·.left) hK)
    let f' : Z ⟶ _ := Over.homMk f (by
      rw [← cancel_epi c, ← Category.assoc, hf, Over.w]
      exact hs.symm)
    have hf' : q ≫ f' = g := Over.OverMorphism.ext hf
    refine ⟨f', isHom_of_quot hG hB (by rwa [hf']), ?_⟩
    have : Epi F.c := Over.epi_of_epi_left F.c
    rw [← cancel_epi F.c, ← Category.assoc, hη', Category.assoc, hf', eg]
  · have : Epi q := Over.epi_of_epi_left q
    rw [← cancel_epi q]
    refine tree_hom_ext hG F.hV (hB.comp hg) (hB.comp hg') ?_
    rw [← Category.assoc, ← Category.assoc, ← hη', Category.assoc, Category.assoc, e]

/-- **Every family has a free algebra of terms.** -/
theorem exists_isFree (Y : Over (sortObject.{u, v} p G)) :
    ∃ (Z : Over (sortObject.{u, v} p G)) (B : Alg (namedSignature.{u, v} hG) (literals P hG) Z)
      (η : Y ⟶ Z), IsFree hG B η :=
  let ⟨F⟩ := nonempty_familyPresentation Y
  exists_isFree_of_presentation hG P F

/-! ## The term monad on families -/

/-- **Proposition 40.3 in `RT(B, A)`, uniformly in the operation name**: the families of terms. Its
monad is `(namedTerms hG P).monad`. -/
def namedTerms : Terms (namedSignature.{u, v} hG) (literals P hG) where
  obj Y := (exists_isFree hG P Y).choose
  alg Y := (exists_isFree hG P Y).choose_spec.choose
  var Y := (exists_isFree hG P Y).choose_spec.choose_spec.choose
  fold {Y _} B φ := ((exists_isFree hG P Y).choose_spec.choose_spec.choose_spec.fold B φ).choose
  fold_hom {Y _} B φ :=
    ((exists_isFree hG P Y).choose_spec.choose_spec.choose_spec.fold B φ).choose_spec.1
  var_fold {Y _} B φ :=
    ((exists_isFree hG P Y).choose_spec.choose_spec.choose_spec.fold B φ).choose_spec.2
  fold_unique {Y _} B φ _ hg e :=
    have F := (exists_isFree hG P Y).choose_spec.choose_spec.choose_spec
    F.ext hg (F.fold B φ).choose_spec.1 (e.trans (F.fold B φ).choose_spec.2.symm)

/-! ### Agreement on the presented trees -/

variable (hV) in
/-- **The terms over a presented family are the presented trees.** -/
theorem exists_presentedTerms :
    ∃ e : (namedTerms hG P).obj (displayed.{u, v} (SortedPoint.sort : SortedPoint V → G.Srt) hV) ≅
        trees P hG hV,
      IsHom ((namedTerms hG P).alg _) (treeAlg P hG hV) e.hom ∧
      IsHom (treeAlg P hG hV) ((namedTerms hG P).alg _) e.inv ∧
      (namedTerms hG P).var _ ≫ e.hom = treeVar P hG hV :=
  ((exists_isFree hG P _).choose_spec.choose_spec.choose_spec).exists_iso hG (isFree_trees hG P)

variable (hV) in
/-- The comparison of the terms over a presented family with the presented trees. -/
def presentedTerms :
    (namedTerms hG P).obj (displayed.{u, v} (SortedPoint.sort : SortedPoint V → G.Srt) hV) ≅
      trees P hG hV := (exists_presentedTerms hG P hV).choose

/-- The comparison is a map of algebras: literals and constructor nodes agree. -/
theorem presentedTerms_hom :
    IsHom ((namedTerms hG P).alg _) (treeAlg P hG hV) (presentedTerms hG P hV).hom :=
  (exists_presentedTerms hG P hV).choose_spec.1

theorem presentedTerms_inv_hom :
    IsHom (treeAlg P hG hV) ((namedTerms hG P).alg _) (presentedTerms hG P hV).inv :=
  (exists_presentedTerms hG P hV).choose_spec.2.1

/-- Variables agree: the unit of the monad is the variable leaf. -/
@[reassoc (attr := simp)]
theorem var_presentedTerms :
    (namedTerms hG P).var _ ≫ (presentedTerms hG P hV).hom = treeVar P hG hV :=
  (exists_presentedTerms hG P hV).choose_spec.2.2

/-- **Substitution agrees**: on presented trees it is `bindPt`, that is `Syn.bind` (`bindPt_eq`). -/
theorem presentedTerms_bind {σ : SortedPoint V → Tree G P V'} (hσ : ∀ x, (σ x).sort = x.sort)
    (tσ : Tracked p σ) :
    (namedTerms hG P).bind
      (displayedMap.{u, v} (hs := hV) (hs' := tracked_treeSort hG hV') σ tσ hσ ≫
        (presentedTerms hG P hV').inv) ≫ (presentedTerms hG P hV').hom =
      (presentedTerms hG P hV).hom ≫
        displayedMap (bindPt σ hσ) (tracked_bindPt hσ tσ) fun _ => rfl := by
  refine (namedTerms hG P).hom_ext (((namedTerms hG P).bind_hom _).comp (presentedTerms_hom hG P))
    ((presentedTerms_hom hG P).comp (isHom_bindPt hG hσ tσ)) ?_
  rw [Terms.var_bind_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    var_presentedTerms_assoc]
  exact Over.OverMorphism.ext (((mapNames_comp tracked_varPt _).trans
    (mapNames_congr _ _ fun x => bindPt_var σ hσ x)).symm)

/-- **Relabelling agrees**: on presented trees it is `mapPt`, that is `Syn.map` (`mapPt_eq`). -/
theorem presentedTerms_map {f : SortedPoint V → SortedPoint V'} (hf : ∀ x, (f x).sort = x.sort)
    (tf : Tracked p f) :
    (namedTerms hG P).map (displayedMap.{u, v} (hs := hV) (hs' := hV') f tf hf) ≫
        (presentedTerms hG P hV').hom =
      (presentedTerms hG P hV).hom ≫
        displayedMap (mapPt f hf) (tracked_mapPt hf tf) fun _ => rfl := by
  refine (namedTerms hG P).hom_ext (((namedTerms hG P).map_hom _).comp (presentedTerms_hom hG P))
    ((presentedTerms_hom hG P).comp (isHom_mapPt hG hf tf)) ?_
  rw [Terms.var_map_assoc, var_presentedTerms, var_presentedTerms_assoc]
  exact Over.OverMorphism.ext ((mapNames_comp tf tracked_varPt).trans
    ((mapNames_comp tracked_varPt _).trans (mapNames_congr _ _ fun x => mapPt_var f hf x)).symm)

/-- **Flattening agrees**: on presented trees the multiplication is flattening of trees of trees,
that is `Syn.bind` of the identity. -/
theorem presentedTerms_join :
    (namedTerms hG P).map (presentedTerms hG P hV).inv ≫ (namedTerms hG P).join _ ≫
        (presentedTerms hG P hV).hom =
      (presentedTerms hG P (tracked_treeSort hG hV)).hom ≫
        displayedMap (bindPt (fun t : Tree G P V => t) fun _ => rfl)
          (tracked_bindPt _ Tracked.id) fun _ => rfl := by
  rw [← presentedTerms_bind hG P (σ := fun t : Tree G P V => t) (fun _ => rfl) Tracked.id,
    ← Category.assoc, ← Terms.bind_eq_map_join]
  exact congrArg (fun z => (namedTerms hG P).bind z ≫ (presentedTerms hG P hV).hom)
    ((congrArg (· ≫ (presentedTerms hG P hV).inv) displayedMap_id).trans (Category.id_comp _)).symm

end Free

end EffectiveDomainTheory.Relative
