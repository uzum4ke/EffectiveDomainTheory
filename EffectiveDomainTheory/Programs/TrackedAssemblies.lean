import EffectiveDomainTheory.Semidecidability.RelativeModest
import EffectiveDomainTheory.Realizers.RelativeCountable

/-!
# Tracked assemblies and realizer exposure (Definition 38.12 – Example 38.16)

Assemblies over a relative combinatory algebra `p`, with permitted trackers; for `K₁` every
element is permitted.

* **Definition 38.12.** `TrArrow X Y`: a pair `(f, r)` of a carrier map and a permitted tracker
  with `a ⊩_X x ⟹ r a↓ ∧ r a ⊩_Y f x`. Extensional equality `(f, r) ∼ (g, s)` is `f = g`
  (`TrArrow.setoid`). Identity is tracked by `i` and composition by `[a] s (r a)`; identity and
  associativity hold up to `∼`, and composition preserves `∼` (`TrArrow.comp_congr`).
  `Exposure` is an exposure of this P-category: it preserves identities and composition up to `∼`
  and reflects `∼`.
* **Construction 38.13.** The terminal assembly `terminalStar` has one point with the unique
  realizer `numeral 0`, and its terminal maps are tracked by the constant-zero program. Products
  are `Assembly.product` with realizers `⟨a, b⟩`, projections tracked by `first` and `second`,
  pairing by `fanout`. The universal properties hold up to `∼`. The associator, symmetry and
  unitors have tracked inverses, are natural, and satisfy the pentagon, triangle and hexagon, all
  up to `∼`.
* **Definition 38.14.** `exposed X = {(x, a) : a ⊩ x}` named by `a` (upstream's
  `Assembly.partitionedCover`, whose pairs are written `(a, x)`), `expose (f, r) (x, a) =
  (f x, r a)` with retained tracker `r`, counit `exposureCounit` and duplication
  `exposureDup`, both with identity tracker.
* **Theorem 38.15.** `realizerExposure` is an exposure; `ε` and `δ` are P-natural and satisfy the
  counit and coassociativity equations; `productComparison` (`m_{X,Y}`) and `terminalComparison`
  (`m₀`) are P-natural isomorphisms, coherent with the associator, symmetry and unitors; product
  beta and eta and terminal uniqueness hold up to `≡_Q`; quotation `δ u ∼ Q u m₀` holds for every
  tracked point.
* **Example 38.16.** `T = Assembly.unit` has one point, realized by every element. It is terminal
  up to `∼` (`unit_terminal`) and isomorphic to `1_*` up to `∼` (`terminalStar_equiv_unit`), but
  `Q T` has one point for each element of the algebra (`exposedUnitEquiv`). The constant-zero and
  constant-one trackers of the identity have different exposures, so `Q` does not preserve `∼`
  (`not_expose_constId_equiv`), and `Q` does not preserve the extensional isomorphism `1_* ≅ T`
  (`not_exposed_iso`).
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v

namespace EffectiveDomainTheory.Relative

open EffectiveTopos EffectiveTopos.Computability EffectiveTopos.Realizability
open CategoryTheory Programs

variable {A : Type u} {p : RelativePCA A}

private theorem mem_compose {f g a b c : A} (hb : b ∈ p.app g a) (hc : c ∈ p.app f b) :
    c ∈ p.app (p.compose f g) a := by
  rw [p.app_compose]
  exact Part.mem_bind hb hc

private theorem mem_fanout {f g a b c : A} (hb : b ∈ p.app f a) (hc : c ∈ p.app g a) :
    p.pair b c ∈ p.app (p.fanout f g) a := by
  rw [p.app_fanout]
  exact Part.mem_bind hb (Part.mem_map _ hc)

private theorem mem_first (a b : A) : a ∈ p.app p.first (p.pair a b) := by simp

private theorem mem_second (a b : A) : b ∈ p.app p.second (p.pair a b) := by simp

private theorem mem_identity (a : A) : a ∈ p.app p.identity a := by simp

/-! ## Definition 38.12: tracked arrows -/

/-- **Definition 38.12**: a tracked arrow `(f, r) : X → Y`. The tracker is permitted, and on every
name `a ⊩ x` it converges to a name of `f x`. -/
structure TrArrow (X Y : Assembly.{u, v} p) where
  /-- The carrier map `f`. -/
  toFun : X → Y
  /-- The tracker `r`. -/
  tracker : A
  tracker_mem : tracker ∈ p.permitted
  tracks : ∀ a x, X.realizes a x → ∃ b ∈ p.app tracker a, Y.realizes b (toFun x)

namespace TrArrow

variable {X Y Z W : Assembly.{u, v} p}

instance : CoeFun (TrArrow X Y) (fun _ => X → Y) := ⟨TrArrow.toFun⟩

/-- Extensional equality: `(f, r) ∼ (g, s)` iff `f = g`. -/
def Equiv (f g : TrArrow X Y) : Prop := f.toFun = g.toFun

instance setoid : Setoid (TrArrow X Y) where
  r := Equiv
  iseqv := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩

theorem equiv_iff {f g : TrArrow X Y} : f ≈ g ↔ f.toFun = g.toFun := Iff.rfl

theorem dom (f : TrArrow X Y) {a : A} {x : X} (h : X.realizes a x) :
    (p.app f.tracker a).Dom := by
  obtain ⟨b, hb, -⟩ := f.tracks a x h
  exact Part.dom_iff_mem.mpr ⟨b, hb⟩

/-- The output name `r a` on a name `a ⊩ x`. -/
def apply (f : TrArrow X Y) {a : A} {x : X} (h : X.realizes a x) : A :=
  (p.app f.tracker a).get (f.dom h)

theorem apply_mem (f : TrArrow X Y) {a : A} {x : X} (h : X.realizes a x) :
    f.apply h ∈ p.app f.tracker a :=
  Part.get_mem _

theorem apply_eq (f : TrArrow X Y) {a b : A} {x : X} (h : X.realizes a x)
    (hb : b ∈ p.app f.tracker a) : f.apply h = b :=
  Part.get_eq_of_mem hb _

theorem realizes_apply (f : TrArrow X Y) {a : A} {x : X} (h : X.realizes a x) :
    Y.realizes (f.apply h) (f.toFun x) := by
  obtain ⟨b, hb, hbx⟩ := f.tracks a x h
  rw [f.apply_eq h hb]
  exact hbx

variable (X) in
/-- The identity, tracked by `i`. -/
def id : TrArrow X X where
  toFun := _root_.id
  tracker := p.identity
  tracker_mem := RelativePCA.identity_mem
  tracks a _ h := ⟨a, mem_identity a, h⟩

/-- Composition `(g, s)(f, r) = (g f, [a] s (r a))`, written in diagrammatic order. -/
def comp (f : TrArrow X Y) (g : TrArrow Y Z) : TrArrow X Z where
  toFun := g.toFun ∘ f.toFun
  tracker := p.compose g.tracker f.tracker
  tracker_mem := RelativePCA.compose_mem g.tracker_mem f.tracker_mem
  tracks a x h := by
    obtain ⟨b, hb, hbx⟩ := f.tracks a x h
    obtain ⟨c, hc, hcx⟩ := g.tracks b _ hbx
    exact ⟨c, mem_compose hb hc, hcx⟩

theorem id_comp (f : TrArrow X Y) : (id X).comp f ≈ f := rfl

theorem comp_id (f : TrArrow X Y) : f.comp (id Y) ≈ f := rfl

theorem assoc (f : TrArrow X Y) (g : TrArrow Y Z) (h : TrArrow Z W) :
    (f.comp g).comp h ≈ f.comp (g.comp h) := rfl

/-- Composition preserves `∼`. -/
theorem comp_congr {f f' : TrArrow X Y} {g g' : TrArrow Y Z} (hf : f ≈ f') (hg : g ≈ g') :
    f.comp g ≈ f'.comp g' := by
  change g.toFun ∘ f.toFun = g'.toFun ∘ f'.toFun
  rw [show f.toFun = f'.toFun from hf, show g.toFun = g'.toFun from hg]

/-- The underlying map of assemblies. -/
def toHom (f : TrArrow X Y) : X ⟶ Y :=
  ⟨f.toFun, f.tracker, f.tracker_mem, f.tracks⟩

theorem equiv_iff_toHom {f g : TrArrow X Y} : f ≈ g ↔ f.toHom = g.toHom := by
  constructor
  · intro h
    exact Assembly.Hom.ext fun x => congrFun h x
  · intro h
    exact funext fun x => congrArg (fun k : X ⟶ Y => k x) h

/-- Every map of assemblies has tracked presentations: `∼`-classes are maps of assemblies. -/
theorem exists_of_hom (h : X ⟶ Y) : ∃ f : TrArrow X Y, f.toHom = h := by
  obtain ⟨r, hr, hrt⟩ := h.tracked
  exact ⟨⟨h, r, hr, hrt⟩, rfl⟩

theorem toHom_comp (f : TrArrow X Y) (g : TrArrow Y Z) :
    (f.comp g).toHom = f.toHom ≫ g.toHom := rfl

end TrArrow

/-- **Definition 38.12**: an exposure of the P-category of tracked assemblies. It preserves
identities and composition up to `∼` and reflects `∼`; preserving `∼` is not required. -/
structure Exposure where
  /-- The object map. -/
  obj : Assembly.{u, max u v} p → Assembly.{u, max u v} p
  /-- The arrow map. -/
  map : {X Y : Assembly.{u, max u v} p} → TrArrow X Y → TrArrow (obj X) (obj Y)
  map_id : ∀ X, map (TrArrow.id X) ≈ TrArrow.id (obj X)
  map_comp : ∀ {X Y Z : Assembly.{u, max u v} p} (f : TrArrow X Y) (g : TrArrow Y Z),
    map (f.comp g) ≈ (map f).comp (map g)
  reflects : ∀ {X Y : Assembly.{u, max u v} p} (f g : TrArrow X Y), map f ≈ map g → f ≈ g

/-- `u ≡_Q v` when `Q u ∼ Q v`. -/
def Exposure.Rel (Q : Exposure.{u, v} (p := p)) {X Y : Assembly.{u, max u v} p}
    (f g : TrArrow X Y) : Prop :=
  Q.map f ≈ Q.map g

/-! ## Construction 38.13: chosen cartesian presentations -/

variable (p) in
/-- The terminal assembly `1_*`: one point, with the unique realizer `0`. -/
abbrev terminalStar : Assembly.{u, v} p where
  Carrier := PUnit
  realizes a _ := a = numeral p 0
  inhabited _ := ⟨_, rfl⟩

/-- The terminal map, tracked by the constant-zero program. -/
def toTerminal (X : Assembly.{u, v} p) : TrArrow X (terminalStar.{u, v} p) where
  toFun _ := PUnit.unit
  tracker := p.kApply (numeral p 0)
  tracker_mem := by permitted
  tracks _ _ _ := ⟨numeral p 0, by simp [p.app_kApply], rfl⟩

/-- Terminal uniqueness up to `∼`. -/
theorem toTerminal_unique {X : Assembly.{u, v} p} (f g : TrArrow X (terminalStar.{u, v} p)) :
    f ≈ g :=
  funext fun _ => rfl

namespace TrArrow

variable {X Y Z W X' Y' : Assembly.{u, v} p}

variable (X Y) in
/-- The first projection, tracked by `first`. -/
def fst : TrArrow (Assembly.product X Y) X where
  toFun := Prod.fst
  tracker := p.first
  tracker_mem := RelativePCA.first_mem
  tracks := by
    rintro _ ⟨x, y⟩ ⟨a, b, rfl, ha, -⟩
    exact ⟨a, mem_first a b, ha⟩

variable (X Y) in
/-- The second projection, tracked by `second`. -/
def snd : TrArrow (Assembly.product X Y) Y where
  toFun := Prod.snd
  tracker := p.second
  tracker_mem := RelativePCA.second_mem
  tracks := by
    rintro _ ⟨x, y⟩ ⟨a, b, rfl, -, hb⟩
    exact ⟨b, mem_second a b, hb⟩

/-- Pairing, tracked by `[c] ⟨r c, s c⟩`. -/
def pair (f : TrArrow Z X) (g : TrArrow Z Y) : TrArrow Z (Assembly.product X Y) where
  toFun z := (f z, g z)
  tracker := p.fanout f.tracker g.tracker
  tracker_mem := RelativePCA.fanout_mem f.tracker_mem g.tracker_mem
  tracks _ _ h := ⟨p.pair (f.apply h) (g.apply h), mem_fanout (f.apply_mem h) (g.apply_mem h),
    _, _, rfl, f.realizes_apply h, g.realizes_apply h⟩

/-- Product maps, tracked by `⟨a, b⟩ ↦ ⟨r a, s b⟩`. -/
def prod (f : TrArrow X X') (g : TrArrow Y Y') :
    TrArrow (Assembly.product X Y) (Assembly.product X' Y') :=
  pair ((fst X Y).comp f) ((snd X Y).comp g)

/-- **Construction 38.13**: the product universal property holds up to `∼`. -/
theorem pair_fst (f : TrArrow Z X) (g : TrArrow Z Y) : (pair f g).comp (fst X Y) ≈ f := rfl

theorem pair_snd (f : TrArrow Z X) (g : TrArrow Z Y) : (pair f g).comp (snd X Y) ≈ g := rfl

theorem pair_unique (h : TrArrow Z (Assembly.product X Y)) :
    h ≈ pair (h.comp (fst X Y)) (h.comp (snd X Y)) := rfl

variable (X Y Z) in
/-- The associator `(X × Y) × Z → X × (Y × Z)`, by the reassociation program. -/
def assocHom : TrArrow (Assembly.product (Assembly.product X Y) Z)
    (Assembly.product X (Assembly.product Y Z)) :=
  pair ((fst _ Z).comp (fst X Y)) (pair ((fst _ Z).comp (snd X Y)) (snd _ Z))

variable (X Y) in
/-- The symmetry `X × Y → Y × X`, by the exchange program. -/
def braid : TrArrow (Assembly.product X Y) (Assembly.product Y X) :=
  pair (snd X Y) (fst X Y)

variable (X) in
/-- The left unitor `1_* × X → X`, by the projection program. -/
def leftUnitor : TrArrow (Assembly.product (terminalStar.{u, v} p) X) X := snd _ X

variable (X) in
/-- The right unitor `X × 1_* → X`, by the projection program. -/
def rightUnitor : TrArrow (Assembly.product X (terminalStar.{u, v} p)) X := fst X _

variable (X Y Z) in
/-- The inverse associator `X × (Y × Z) → (X × Y) × Z`, by the reverse reassociation program. -/
def assocInv : TrArrow (Assembly.product X (Assembly.product Y Z))
    (Assembly.product (Assembly.product X Y) Z) :=
  pair (pair (fst X _) ((snd X _).comp (fst Y Z))) ((snd X _).comp (snd Y Z))

variable (X) in
/-- The inverse left unitor `X → 1_* × X`, by pairing with the constant-zero program. -/
def leftUnitorInv : TrArrow X (Assembly.product (terminalStar.{u, v} p) X) :=
  pair (toTerminal X) (id X)

variable (X) in
/-- The inverse right unitor `X → X × 1_*`, by pairing with the constant-zero program. -/
def rightUnitorInv : TrArrow X (Assembly.product X (terminalStar.{u, v} p)) :=
  pair (id X) (toTerminal X)

/-! ### The coherence maps are isomorphisms up to `∼` -/

/-- **Construction 38.13**: the associator is an isomorphism. -/
theorem assocHom_inv : (assocHom X Y Z).comp (assocInv X Y Z) ≈ id _ := rfl

theorem assocInv_hom : (assocInv X Y Z).comp (assocHom X Y Z) ≈ id _ := rfl

/-- **Construction 38.13**: the symmetry is an isomorphism, inverse to the opposite symmetry. -/
theorem braid_braid : (braid X Y).comp (braid Y X) ≈ id _ := rfl

/-- **Construction 38.13**: the left unitor is an isomorphism. -/
theorem leftUnitor_inv : (leftUnitor X).comp (leftUnitorInv X) ≈ id _ := rfl

theorem leftUnitorInv_hom : (leftUnitorInv X).comp (leftUnitor X) ≈ id X := rfl

/-- **Construction 38.13**: the right unitor is an isomorphism. -/
theorem rightUnitor_inv : (rightUnitor X).comp (rightUnitorInv X) ≈ id _ := rfl

theorem rightUnitorInv_hom : (rightUnitorInv X).comp (rightUnitor X) ≈ id X := rfl

/-! ### Product maps are functorial and the coherence maps natural, up to `∼` -/

section Coherence

variable {X'' Y'' Z' : Assembly.{u, v} p}

/-- Product maps preserve `∼`. -/
theorem prod_congr {f f' : TrArrow X X'} {g g' : TrArrow Y Y'} (hf : f ≈ f') (hg : g ≈ g') :
    prod f g ≈ prod f' g' := by
  change (fun z : X × Y => (f.toFun z.1, g.toFun z.2)) = fun z => (f'.toFun z.1, g'.toFun z.2)
  rw [show f.toFun = f'.toFun from hf, show g.toFun = g'.toFun from hg]

theorem prod_id : prod (id X) (id Y) ≈ id _ := rfl

theorem prod_comp (f : TrArrow X X') (f' : TrArrow X' X'') (g : TrArrow Y Y')
    (g' : TrArrow Y' Y'') : prod (f.comp f') (g.comp g') ≈ (prod f g).comp (prod f' g') := rfl

theorem assocHom_natural (f : TrArrow X X') (g : TrArrow Y Y') (h : TrArrow Z Z') :
    (prod (prod f g) h).comp (assocHom X' Y' Z') ≈
      (assocHom X Y Z).comp (prod f (prod g h)) := rfl

theorem braid_natural (f : TrArrow X X') (g : TrArrow Y Y') :
    (prod f g).comp (braid X' Y') ≈ (braid X Y).comp (prod g f) := rfl

theorem leftUnitor_natural (f : TrArrow X X') :
    (prod (id _) f).comp (leftUnitor X') ≈ (leftUnitor X).comp f := rfl

theorem rightUnitor_natural (f : TrArrow X X') :
    (prod f (id _)).comp (rightUnitor X') ≈ (rightUnitor X).comp f := rfl

/-- The pentagon, up to `∼`. -/
theorem pentagon : (prod (assocHom W X Y) (id Z)).comp
      ((assocHom W (Assembly.product X Y) Z).comp (prod (id W) (assocHom X Y Z))) ≈
    (assocHom (Assembly.product W X) Y Z).comp (assocHom W X (Assembly.product Y Z)) := rfl

/-- The triangle, up to `∼`. -/
theorem triangle : (assocHom X (terminalStar.{u, v} p) Y).comp (prod (id X) (leftUnitor Y)) ≈
    prod (rightUnitor X) (id Y) := rfl

/-- The hexagon, up to `∼`; the second one follows because the symmetry is its own inverse. -/
theorem hexagon : (assocHom X Y Z).comp
      ((braid X (Assembly.product Y Z)).comp (assocHom Y Z X)) ≈
    (prod (braid X Y) (id Z)).comp ((assocHom Y X Z).comp (prod (id Y) (braid X Z))) := rfl

end Coherence

end TrArrow

/-! ## Definition 38.14: the retained-realizer exposure -/

section Exposure

variable {X Y Z : Assembly.{u, max u v} p}

/-- `|Q X| = {(x, a) : a ⊩ x}`, named by `a`: upstream's partitioned cover, with pairs written
`(a, x)`. -/
abbrev exposed (X : Assembly.{u, max u v} p) : Assembly.{u, max u v} p :=
  Assembly.partitionedCover X

/-- `Q (f, r) (x, a) = (f x, r a)`, with retained tracker `r`. -/
def expose (f : TrArrow X Y) : TrArrow (exposed X) (exposed Y) where
  toFun ax := ⟨(f.apply ax.property, f ax.val.2), f.realizes_apply ax.property⟩
  tracker := f.tracker
  tracker_mem := f.tracker_mem
  tracks a ax h := ⟨f.apply ax.property, by subst h; exact f.apply_mem ax.property, rfl⟩

@[simp] theorem expose_apply (f : TrArrow X Y) (ax : exposed X) :
    (expose f).toFun ax = ⟨(f.apply ax.property, f ax.val.2), f.realizes_apply ax.property⟩ :=
  rfl

variable (X) in
/-- The counit `ε (x, a) = x`, with identity tracker. -/
def exposureCounit : TrArrow (exposed X) X where
  toFun ax := ax.val.2
  tracker := p.identity
  tracker_mem := RelativePCA.identity_mem
  tracks a ax h := ⟨a, mem_identity a, h ▸ ax.property⟩

variable (X) in
/-- The duplication `δ (x, a) = ((x, a), a)`, with identity tracker. -/
def exposureDup : TrArrow (exposed X) (exposed (exposed X)) where
  toFun ax := ⟨(ax.val.1, ax), rfl⟩
  tracker := p.identity
  tracker_mem := RelativePCA.identity_mem
  tracks a _ h := ⟨a, mem_identity a, h⟩

theorem expose_id_apply (ax : exposed X) : (expose (TrArrow.id X)).toFun ax = ax :=
  Subtype.ext (Prod.ext ((TrArrow.id X).apply_eq ax.property (mem_identity _)) rfl)

/-- **Theorem 38.15**: `Q` is an exposure. -/
def realizerExposure : Exposure.{u, v} (p := p) where
  obj := exposed
  map := expose
  map_id X := funext fun ax => expose_id_apply ax
  map_comp f g := funext fun ax => Subtype.ext (Prod.ext ((f.comp g).apply_eq ax.property
    (mem_compose (f.apply_mem ax.property) (g.apply_mem (f.realizes_apply ax.property)))) rfl)
  reflects {X' _} f g h := funext fun x => by
    obtain ⟨a, ha⟩ := X'.inhabited x
    exact congrArg (fun ax : exposed _ => ax.val.2) (congrFun h ⟨(a, x), ha⟩)

/-- **Theorem 38.15**: `ε` is P-natural. -/
theorem exposureCounit_natural (f : TrArrow X Y) :
    (expose f).comp (exposureCounit Y) ≈ (exposureCounit X).comp f := rfl

/-- **Theorem 38.15**: `δ` is P-natural. -/
theorem exposureDup_natural (f : TrArrow X Y) :
    (expose f).comp (exposureDup Y) ≈ (exposureDup X).comp (expose (expose f)) := rfl

/-- **Theorem 38.15**, counit equations: `ε_{QX} δ_X ∼ id` and `Q ε_X δ_X ∼ id`. -/
theorem exposureDup_counit : (exposureDup X).comp (exposureCounit (exposed X)) ≈
    TrArrow.id (exposed X) := rfl

theorem exposureDup_expose_counit : (exposureDup X).comp (expose (exposureCounit X)) ≈
    TrArrow.id (exposed X) :=
  funext fun ax => Subtype.ext (Prod.ext
    ((exposureCounit X).apply_eq (show (exposed X).realizes ax.val.1 ax from rfl)
      (mem_identity _)) rfl)

/-- **Theorem 38.15**, coassociativity: `δ_{QX} δ_X ∼ Q δ_X δ_X`. -/
theorem exposureDup_coassoc : (exposureDup X).comp (exposureDup (exposed X)) ≈
    (exposureDup X).comp (expose (exposureDup X)) :=
  funext fun ax => Subtype.ext (Prod.ext
    ((exposureDup X).apply_eq (show (exposed X).realizes ax.val.1 ax from rfl)
      (mem_identity _)).symm rfl)

/-! ### Cartesian comparisons -/

variable (X Y) in
/-- `m_{X,Y} ((x, a), (y, b)) = ((x, y), ⟨a, b⟩)`, with identity tracker. -/
def productComparison :
    TrArrow (Assembly.product (exposed X) (exposed Y)) (exposed (Assembly.product X Y)) where
  toFun z := ⟨(p.pair z.1.val.1 z.2.val.1, (z.1.val.2, z.2.val.2)),
    _, _, rfl, z.1.property, z.2.property⟩
  tracker := p.identity
  tracker_mem := RelativePCA.identity_mem
  tracks := by
    rintro _ ⟨ax, by'⟩ ⟨a, b, rfl, ha, hb⟩
    refine ⟨_, mem_identity _, ?_⟩
    change p.pair a b = p.pair ax.val.1 by'.val.1
    rw [show a = ax.val.1 from ha, show b = by'.val.1 from hb]

theorem dom_first {c : A} {x : X} {y : Y}
    (h : (Assembly.product X Y).realizes c (x, y)) : (p.app p.first c).Dom := by
  obtain ⟨a, b, rfl, -, -⟩ := h
  exact Part.dom_iff_mem.mpr ⟨a, mem_first a b⟩

theorem dom_second {c : A} {x : X} {y : Y}
    (h : (Assembly.product X Y).realizes c (x, y)) : (p.app p.second c).Dom := by
  obtain ⟨a, b, rfl, -, -⟩ := h
  exact Part.dom_iff_mem.mpr ⟨b, mem_second a b⟩

theorem realizes_first {c : A} {x : X} {y : Y}
    (h : (Assembly.product X Y).realizes c (x, y)) :
    X.realizes ((p.app p.first c).get (dom_first h)) x := by
  obtain ⟨a, b, rfl, ha, -⟩ := h
  rw [Part.get_eq_of_mem (mem_first a b)]
  exact ha

theorem realizes_second {c : A} {x : X} {y : Y}
    (h : (Assembly.product X Y).realizes c (x, y)) :
    Y.realizes ((p.app p.second c).get (dom_second h)) y := by
  obtain ⟨a, b, rfl, -, hb⟩ := h
  rw [Part.get_eq_of_mem (mem_second a b)]
  exact hb

theorem pair_first_second {c : A} {x : X} {y : Y}
    (h : (Assembly.product X Y).realizes c (x, y)) :
    p.pair ((p.app p.first c).get (dom_first h)) ((p.app p.second c).get (dom_second h)) = c := by
  obtain ⟨a, b, rfl, -, -⟩ := h
  rw [Part.get_eq_of_mem (mem_first a b), Part.get_eq_of_mem (mem_second a b)]

variable (X Y) in
/-- The inverse of `m_{X,Y}`: extract the two projections of a product realizer. -/
def productComparisonInv :
    TrArrow (exposed (Assembly.product X Y)) (Assembly.product (exposed X) (exposed Y)) where
  toFun c := (⟨((p.app p.first c.val.1).get (dom_first c.property), c.val.2.1),
      realizes_first c.property⟩,
    ⟨((p.app p.second c.val.1).get (dom_second c.property), c.val.2.2),
      realizes_second c.property⟩)
  tracker := p.identity
  tracker_mem := RelativePCA.identity_mem
  tracks a c h := ⟨a, mem_identity a, _, _, by
    rw [pair_first_second c.property]
    exact h, rfl, rfl⟩

/-- **Theorem 38.15**: `m_{X,Y}` is an isomorphism; both composites are carrier identities. -/
theorem productComparison_inv :
    (productComparison X Y).comp (productComparisonInv X Y) ≈ TrArrow.id _ := by
  funext z
  obtain ⟨⟨⟨a, x⟩, ha⟩, ⟨⟨b, y⟩, hb⟩⟩ := z
  refine Prod.ext (Subtype.ext (Prod.ext ?_ rfl)) (Subtype.ext (Prod.ext ?_ rfl))
  · exact Part.get_eq_of_mem (mem_first a b) _
  · exact Part.get_eq_of_mem (mem_second a b) _

theorem productComparisonInv_comp :
    (productComparisonInv X Y).comp (productComparison X Y) ≈ TrArrow.id _ := by
  funext c
  exact Subtype.ext (Prod.ext (pair_first_second c.property) rfl)

variable (p) in
/-- `m₀ : 1_* → Q 1_*`, `* ↦ (*, 0)`. -/
def terminalComparison :
    TrArrow (terminalStar.{u, max u v} p) (exposed (terminalStar.{u, max u v} p)) where
  toFun x := ⟨(numeral p 0, x), rfl⟩
  tracker := p.identity
  tracker_mem := RelativePCA.identity_mem
  tracks a _ h := ⟨a, mem_identity a, h⟩

/-- **Theorem 38.15**: `m₀` is an isomorphism with inverse the counit. -/
theorem terminalComparison_counit :
    (terminalComparison p).comp (exposureCounit _) ≈ TrArrow.id (terminalStar.{u, max u v} p) :=
  rfl

theorem counit_terminalComparison :
    (exposureCounit _).comp (terminalComparison p) ≈
      TrArrow.id (exposed (terminalStar.{u, max u v} p)) := by
  funext ax
  exact Subtype.ext (Prod.ext ax.property.symm rfl)

/-- **Theorem 38.15**: `m_{X,Y}` is P-natural, for the chosen product tracker of `f × g`. -/
theorem productComparison_natural {X' Y' : Assembly.{u, max u v} p} (f : TrArrow X X')
    (g : TrArrow Y Y') :
    (TrArrow.prod (expose f) (expose g)).comp (productComparison X' Y') ≈
      (productComparison X Y).comp (expose (TrArrow.prod f g)) := by
  funext z
  obtain ⟨⟨⟨a, x⟩, ha⟩, ⟨⟨b, y⟩, hb⟩⟩ := z
  refine Subtype.ext (Prod.ext ?_ rfl)
  have h0 : (Assembly.product X Y).realizes (p.pair a b) (x, y) := ⟨a, b, rfl, ha, hb⟩
  exact ((TrArrow.prod f g).apply_eq h0 (mem_fanout (mem_compose (mem_first a b) (f.apply_mem ha))
    (mem_compose (mem_second a b) (g.apply_mem hb)))).symm

/-- **Theorem 38.15**, coherence with the associator. -/
theorem productComparison_assoc :
    ((TrArrow.prod (productComparison X Y) (TrArrow.id (exposed Z))).comp
        (productComparison (Assembly.product X Y) Z)).comp (expose (TrArrow.assocHom X Y Z)) ≈
      (TrArrow.assocHom (exposed X) (exposed Y) (exposed Z)).comp
        ((TrArrow.prod (TrArrow.id (exposed X)) (productComparison Y Z)).comp
          (productComparison X (Assembly.product Y Z))) := by
  funext z
  obtain ⟨⟨⟨⟨a, x⟩, ha⟩, ⟨⟨b, y⟩, hb⟩⟩, ⟨⟨c, w⟩, hc⟩⟩ := z
  refine Subtype.ext (Prod.ext ?_ rfl)
  have h1 : (Assembly.product (Assembly.product X Y) Z).realizes (p.pair (p.pair a b) c)
      ((x, y), w) := ⟨p.pair a b, c, rfl, ⟨a, b, rfl, ha, hb⟩, hc⟩
  exact (TrArrow.assocHom X Y Z).apply_eq h1
    (mem_fanout (mem_compose (mem_first _ c) (mem_first a b))
      (mem_fanout (mem_compose (mem_first _ c) (mem_second a b)) (mem_second _ c)))

/-- **Theorem 38.15**, coherence with the symmetry. -/
theorem productComparison_braid :
    (productComparison X Y).comp (expose (TrArrow.braid X Y)) ≈
      (TrArrow.braid (exposed X) (exposed Y)).comp (productComparison Y X) := by
  funext z
  obtain ⟨⟨⟨a, x⟩, ha⟩, ⟨⟨b, y⟩, hb⟩⟩ := z
  refine Subtype.ext (Prod.ext ?_ rfl)
  have h0 : (Assembly.product X Y).realizes (p.pair a b) (x, y) := ⟨a, b, rfl, ha, hb⟩
  exact (TrArrow.braid X Y).apply_eq h0 (mem_fanout (mem_second a b) (mem_first a b))

/-- **Theorem 38.15**, coherence with the left unitor. -/
theorem productComparison_leftUnitor :
    ((TrArrow.prod (terminalComparison p) (TrArrow.id (exposed X))).comp
        (productComparison _ X)).comp (expose (TrArrow.leftUnitor X)) ≈
      TrArrow.leftUnitor (exposed X) := by
  funext z
  obtain ⟨u, ⟨⟨a, x⟩, ha⟩⟩ := z
  refine Subtype.ext (Prod.ext ?_ rfl)
  have h0 : (Assembly.product (terminalStar.{u, max u v} p) X).realizes
      (p.pair (numeral p 0) a) (u, x) := ⟨numeral p 0, a, rfl, rfl, ha⟩
  exact (TrArrow.leftUnitor X).apply_eq h0 (mem_second _ a)

/-- **Theorem 38.15**, coherence with the right unitor. -/
theorem productComparison_rightUnitor :
    ((TrArrow.prod (TrArrow.id (exposed X)) (terminalComparison p)).comp
        (productComparison X _)).comp (expose (TrArrow.rightUnitor X)) ≈
      TrArrow.rightUnitor (exposed X) := by
  funext z
  obtain ⟨⟨⟨a, x⟩, ha⟩, u⟩ := z
  refine Subtype.ext (Prod.ext ?_ rfl)
  have h0 : (Assembly.product X (terminalStar.{u, max u v} p)).realizes
      (p.pair a (numeral p 0)) (x, u) := ⟨a, numeral p 0, rfl, ha, rfl⟩
  exact (TrArrow.rightUnitor X).apply_eq h0 (mem_first a _)

/-- **Theorem 38.15**, cartesianness: product beta up to `≡_Q`. -/
theorem expose_pair_fst (f : TrArrow Z X) (g : TrArrow Z Y) :
    realizerExposure.Rel ((TrArrow.pair f g).comp (TrArrow.fst X Y)) f := by
  funext az
  refine Subtype.ext (Prod.ext ?_ rfl)
  exact ((TrArrow.pair f g).comp (TrArrow.fst X Y)).apply_eq az.property
    (mem_compose ((TrArrow.pair f g).apply_mem az.property)
      ((TrArrow.pair f g).apply_eq az.property (mem_fanout (f.apply_mem az.property)
        (g.apply_mem az.property)) ▸ mem_first _ _))

theorem expose_pair_snd (f : TrArrow Z X) (g : TrArrow Z Y) :
    realizerExposure.Rel ((TrArrow.pair f g).comp (TrArrow.snd X Y)) g := by
  funext az
  refine Subtype.ext (Prod.ext ?_ rfl)
  exact ((TrArrow.pair f g).comp (TrArrow.snd X Y)).apply_eq az.property
    (mem_compose ((TrArrow.pair f g).apply_mem az.property)
      ((TrArrow.pair f g).apply_eq az.property (mem_fanout (f.apply_mem az.property)
        (g.apply_mem az.property)) ▸ mem_second _ _))

/-- **Theorem 38.15**, cartesianness: product eta up to `≡_Q`. Pairing the projections of a
product realizer returns that realizer. -/
theorem expose_pair_eta (h : TrArrow Z (Assembly.product X Y)) :
    realizerExposure.Rel
      (TrArrow.pair (h.comp (TrArrow.fst X Y)) (h.comp (TrArrow.snd X Y))) h := by
  funext az
  refine Subtype.ext (Prod.ext ?_ rfl)
  have hr := h.realizes_apply az.property
  obtain ⟨a, b, he, -, -⟩ := hr
  change TrArrow.apply _ az.property = h.apply az.property
  refine TrArrow.apply_eq _ az.property (mem_fanout ?_ ?_) |>.trans he.symm
  · exact mem_compose (h.apply_mem az.property) (he ▸ mem_first a b)
  · exact mem_compose (h.apply_mem az.property) (he ▸ mem_second a b)

/-- **Theorem 38.15**, cartesianness: terminal uniqueness up to `≡_Q`. Every terminal arrow sends
a valid realizer to `0`. -/
theorem expose_terminal_unique (f g : TrArrow X (terminalStar.{u, max u v} p)) :
    realizerExposure.Rel f g := by
  funext ax
  refine Subtype.ext (Prod.ext ?_ rfl)
  exact (f.realizes_apply ax.property).trans (g.realizes_apply ax.property).symm

/-- **Theorem 38.15**, quotation: for a tracked point `u : 1_* → Q X`, `δ_X u ∼ Q u m₀`. -/
theorem quotation (u : TrArrow (terminalStar.{u, max u v} p) (exposed X)) :
    u.comp (exposureDup X) ≈ (terminalComparison p).comp (expose u) := by
  funext x
  refine Subtype.ext (Prod.ext ?_ rfl)
  exact (u.realizes_apply (show (terminalStar.{u, max u v} p).realizes (numeral p 0) x
    from rfl)).symm

end Exposure

/-! ## Example 38.16: exposure depends on retained presentations -/

section Example

variable [Nontrivial A]

/-- The identity of `T`, the point realized by every element, tracked by a constant program. -/
def constId (c : A) (hc : c ∈ p.permitted) : TrArrow (Assembly.unit.{u, max u v} p)
    (Assembly.unit p) where
  toFun := _root_.id
  tracker := p.kApply c
  tracker_mem := RelativePCA.kApply_mem hc
  tracks _ _ _ := ⟨c, by simp [p.app_kApply], trivial⟩

omit [Nontrivial A] in
/-- **Example 38.16**: the constant-zero and constant-one trackers implement the same `id_T`. -/
theorem constId_equiv :
    constId.{u, v} (numeral p 0) (by permitted) ≈ constId (numeral p 1) (by permitted) := rfl

/-- **Example 38.16**: their exposed carrier maps differ, so `Q` does not preserve `∼`. -/
theorem not_expose_constId_equiv :
    ¬ expose (constId.{u, v} (numeral p 0) (by permitted)) ≈
      expose (constId (numeral p 1) (by permitted)) := by
  intro h
  have := congrArg (fun ax : exposed _ => ax.val.1)
    (congrFun h ⟨(numeral p 0, PUnit.unit), trivial⟩)
  simp only [expose_apply] at this
  rw [TrArrow.apply_eq _ _ (show numeral p 0 ∈ p.app (p.kApply (numeral p 0)) _ by
      simp [p.app_kApply]),
    TrArrow.apply_eq _ _ (show numeral p 1 ∈ p.app (p.kApply (numeral p 1)) _ by
      simp [p.app_kApply])] at this
  exact absurd (numeral_injective p this) (by decide)

omit [Nontrivial A] in
/-- **Example 38.16**: `T` is terminal up to `∼`: maps into it are unique. -/
theorem unit_terminal {X : Assembly.{u, max u v} p} (f g : TrArrow X (Assembly.unit p)) :
    f ≈ g := funext fun _ => rfl

omit [Nontrivial A] in
/-- **Example 38.16**: `T` and `1_*` are isomorphic up to `∼`. -/
theorem terminalStar_equiv_unit :
    ∃ (i : TrArrow (terminalStar.{u, max u v} p) (Assembly.unit p))
      (j : TrArrow (Assembly.unit p) (terminalStar.{u, max u v} p)),
        i.comp j ≈ TrArrow.id _ ∧ j.comp i ≈ TrArrow.id _ :=
  ⟨⟨fun _ => PUnit.unit, p.identity, RelativePCA.identity_mem,
    fun a _ _ => ⟨a, mem_identity a, trivial⟩⟩, toTerminal _, rfl, rfl⟩

omit [Nontrivial A] in
/-- **Example 38.16**: `Q T` has one point for each element of the algebra (for `K₁`, carrier `ℕ`).
-/
def exposedUnitEquiv : exposed (Assembly.unit.{u, max u v} p) ≃ A where
  toFun t := t.val.1
  invFun a := ⟨(a, PUnit.unit), trivial⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- **Example 38.16**: `Q` does not preserve the extensional isomorphism `1_* ≅ T`: `Q 1_*` has
one point and `Q T` has one for every element. -/
theorem not_exposed_iso :
    ¬ ∃ (i : TrArrow (exposed (terminalStar.{u, max u v} p)) (exposed (Assembly.unit p)))
      (j : TrArrow (exposed (Assembly.unit p)) (exposed (terminalStar.{u, max u v} p))),
        j.comp i ≈ TrArrow.id _ := by
  rintro ⟨i, j, h⟩
  have key : ∀ t : exposed (Assembly.unit.{u, max u v} p), t = i.toFun (j.toFun t) :=
    fun t => (congrFun h t).symm
  have h₀ := key ⟨(numeral p 0, PUnit.unit), trivial⟩
  have h₁ := key ⟨(numeral p 1, PUnit.unit), trivial⟩
  have hj : j.toFun ⟨(numeral p 0, PUnit.unit), trivial⟩ =
      j.toFun ⟨(numeral p 1, PUnit.unit), trivial⟩ :=
    Subtype.ext (Prod.ext ((j.toFun _).property.trans (j.toFun _).property.symm) rfl)
  have := congrArg (fun t : exposed (Assembly.unit.{u, max u v} p) => t.val.1)
    (h₀.trans ((congrArg i.toFun hj).trans h₁.symm))
  exact absurd (numeral_injective p this) (by decide)

end Example

end EffectiveDomainTheory.Relative
