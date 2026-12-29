import EffectiveDomainTheory.Programs.TrackedAssemblies
import EffectiveDomainTheory.Semidecidability.RegisterAlgebra

/-!
# Products named by a bijective pairing of numbers (Construction 38.13)

"Choose a computable bijective pairing of natural numbers with computable projections." The pairing is
`Nat.pair`, with inverse `Nat.unpair` (`Nat.pairEquiv`). This module makes the presentations of
Construction 38.13 with it, over every numerical algebra on `ℕ` (`Relative.IsNumerical`), in
particular over both presentations of `K₁`.

* `IsNumerical.exists_code`: a function tracked on numerals has a program on numbers.
  `IsNumerical.pairCode`, `IsNumerical.fstCode` and `IsNumerical.sndCode` are the programs of the
  pairing and of its projections.
* `natTerminal`: one point, with the unique realizer `0`.
* `natProduct X Y`: `⟨a, b⟩ ⊩ (x, y)` iff `a ⊩ x` and `b ⊩ y` (`natProduct_realizes`). The projections
  are tracked by the numerical projections (`IsNumerical.natFst`, `IsNumerical.natSnd`), and pairing
  by `[c] ⟨r c, s c⟩` (`IsNumerical.natPair`). The universal property holds up to `∼`
  (`natPair_fst`, `natPair_snd`, `natPair_unique`, `toNatTerminal_unique`). Product maps, the
  associator, the symmetry and the unitors are `natProd`, `natAssoc`, `natBraid`, `natLeftUnitor`,
  `natRightUnitor`.
* `IsNumerical.natProductIso`: the comparison with the product named by the pairing of the algebra
  (`Assembly.product`). It is the identity on carriers, tracked in both directions, and commutes with
  the projections and with product maps.
* `natComparison`: `m_{X,Y} : Q X × Q Y ≅ Q (X × Y)` for these products (Theorem 38.15). Both
  directions are tracked by the identity, because the pairing is bijective.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe v

namespace EffectiveDomainTheory.Relative

open EffectiveTopos EffectiveTopos.Computability EffectiveTopos.Realizability
open EffectiveTopos.RealizabilityObject
open CategoryTheory Programs

variable {p : RelativePCA ℕ}

/-! ## Programs on numbers -/

namespace IsNumerical

variable (hp : IsNumerical p)
include hp

/-- A function which is tracked on numerals has a program on numbers. -/
theorem exists_code {f : ℕ → ℕ} (hf : Tracked p f) :
    ∃ t ∈ p.permitted, ∀ n, p.app t n = Part.some (f n) := by
  obtain ⟨q, hq, hqs⟩ := hp.quote
  obtain ⟨u, hu, hus⟩ := hp.unquote
  obtain ⟨e, he, hes⟩ := hf
  have hes' : ∀ n, p.app e (numeral p n) = Part.some (numeral p (f n)) := hes
  exact ⟨p.compose u (p.compose e q), by permitted, fun n => by
    rw [p.app_compose, p.app_compose, hqs, Part.bind_some, hes', Part.bind_some, hus]⟩

theorem exists_pairCode : ∃ t ∈ p.permitted, ∀ a b,
    p.app t (p.pair a b) = Part.some (Nat.pair a b) := by
  obtain ⟨q, hq, hqs⟩ := hp.quote
  obtain ⟨u, hu, hus⟩ := hp.unquote
  obtain ⟨e, he, hes⟩ := Tracked.natPair (p := p)
  have hes' : ∀ a b : ℕ, p.app e (p.pair (numeral p a) (numeral p b)) =
      Part.some (numeral p (Nat.pair a b)) := fun a b => hes (a, b)
  exact ⟨p.compose u (p.compose e (p.fanout (p.compose q p.first) (p.compose q p.second))),
    by permitted, fun a b => by
    simp only [p.app_compose, p.app_fanout, p.first_pair, p.second_pair, Part.bind_some, hqs,
      Part.map_some, hes', hus]⟩

/-- **Construction 38.13**: the program of the pairing, `⟨a, b⟩_p ↦ ⟨a, b⟩`. -/
def pairCode : ℕ := hp.exists_pairCode.choose

theorem pairCode_mem : hp.pairCode ∈ p.permitted := hp.exists_pairCode.choose_spec.1

theorem app_pairCode (a b : ℕ) : p.app hp.pairCode (p.pair a b) = Part.some (Nat.pair a b) :=
  hp.exists_pairCode.choose_spec.2 a b

/-- **Construction 38.13**: the numerical first projection. -/
def fstCode : ℕ := (hp.exists_code Tracked.fstN).choose

theorem fstCode_mem : hp.fstCode ∈ p.permitted := (hp.exists_code Tracked.fstN).choose_spec.1

theorem app_fstCode (c : ℕ) : p.app hp.fstCode c = Part.some c.unpair.1 :=
  (hp.exists_code Tracked.fstN).choose_spec.2 c

/-- **Construction 38.13**: the numerical second projection. -/
def sndCode : ℕ := (hp.exists_code Tracked.sndN).choose

theorem sndCode_mem : hp.sndCode ∈ p.permitted := (hp.exists_code Tracked.sndN).choose_spec.1

theorem app_sndCode (c : ℕ) : p.app hp.sndCode c = Part.some c.unpair.2 :=
  (hp.exists_code Tracked.sndN).choose_spec.2 c

theorem zero_mem : (0 : ℕ) ∈ p.permitted := by
  obtain ⟨u, hu, hus⟩ := hp.unquote
  exact p.app_mem hu (numeral_mem p 0) (by rw [hus]; exact Part.mem_some 0)

end IsNumerical

/-! ## The presentations -/

variable (p) in
/-- **Construction 38.13**: the terminal assembly `1_*`, one point with the unique realizer `0`. -/
def natTerminal : Assembly.{0, v} p where
  Carrier := PUnit
  realizes a _ := a = 0
  inhabited _ := ⟨0, rfl⟩

/-- **Construction 38.13**: the product with the names `⟨a, b⟩`, for the bijective pairing. -/
def natProduct (X Y : Assembly.{0, v} p) : Assembly.{0, v} p where
  Carrier := X × Y
  realizes c z := X.realizes c.unpair.1 z.1 ∧ Y.realizes c.unpair.2 z.2
  inhabited z := by
    obtain ⟨a, ha⟩ := X.inhabited z.1
    obtain ⟨b, hb⟩ := Y.inhabited z.2
    exact ⟨Nat.pair a b, by rw [Nat.unpair_pair]; exact ⟨ha, hb⟩⟩

variable {X Y Z X' Y' : Assembly.{0, v} p}

/-- **Construction 38.13**: `⟨a, b⟩ ⊩ (x, y)` iff `a ⊩ x` and `b ⊩ y`. -/
theorem natProduct_realizes (a b : ℕ) (x : X) (y : Y) :
    (natProduct X Y).realizes (Nat.pair a b) (x, y) ↔ X.realizes a x ∧ Y.realizes b y := by
  change X.realizes (Nat.pair a b).unpair.1 x ∧ Y.realizes (Nat.pair a b).unpair.2 y ↔ _
  rw [Nat.unpair_pair]

namespace IsNumerical

variable (hp : IsNumerical p)

/-- The terminal map, tracked by the constant-zero program. -/
def toNatTerminal (X : Assembly.{0, v} p) : TrArrow X (natTerminal.{v} p) where
  toFun _ := PUnit.unit
  tracker := p.kApply 0
  tracker_mem := RelativePCA.kApply_mem hp.zero_mem
  tracks _ _ _ := ⟨0, by simp [p.app_kApply], rfl⟩

variable (X Y) in
/-- The first projection, tracked by the numerical projection. -/
def natFst : TrArrow (natProduct X Y) X where
  toFun := Prod.fst
  tracker := hp.fstCode
  tracker_mem := hp.fstCode_mem
  tracks c _ h := ⟨c.unpair.1, by rw [hp.app_fstCode]; exact Part.mem_some _, h.1⟩

variable (X Y) in
/-- The second projection, tracked by the numerical projection. -/
def natSnd : TrArrow (natProduct X Y) Y where
  toFun := Prod.snd
  tracker := hp.sndCode
  tracker_mem := hp.sndCode_mem
  tracks c _ h := ⟨c.unpair.2, by rw [hp.app_sndCode]; exact Part.mem_some _, h.2⟩

/-- Pairing, tracked by `[c] ⟨r c, s c⟩`. -/
def natPair (f : TrArrow Z X) (g : TrArrow Z Y) : TrArrow Z (natProduct X Y) where
  toFun z := (f z, g z)
  tracker := p.compose hp.pairCode (p.fanout f.tracker g.tracker)
  tracker_mem :=
    RelativePCA.compose_mem hp.pairCode_mem (RelativePCA.fanout_mem f.tracker_mem g.tracker_mem)
  tracks c z h := ⟨Nat.pair (f.apply h) (g.apply h), by
    rw [p.app_compose, p.app_fanout]
    refine Part.mem_bind (Part.mem_bind (f.apply_mem h) (Part.mem_map _ (g.apply_mem h))) ?_
    rw [hp.app_pairCode]
    exact Part.mem_some _,
    (natProduct_realizes ..).mpr ⟨f.realizes_apply h, g.realizes_apply h⟩⟩

/-- Product maps, tracked by `⟨a, b⟩ ↦ ⟨r a, s b⟩`. -/
def natProd (f : TrArrow X X') (g : TrArrow Y Y') :
    TrArrow (natProduct X Y) (natProduct X' Y') :=
  hp.natPair ((hp.natFst X Y).comp f) ((hp.natSnd X Y).comp g)

variable (X Y Z) in
/-- The associator `(X × Y) × Z → X × (Y × Z)`, by the reassociation program. -/
def natAssoc : TrArrow (natProduct (natProduct X Y) Z) (natProduct X (natProduct Y Z)) :=
  hp.natPair ((hp.natFst _ Z).comp (hp.natFst X Y))
    (hp.natPair ((hp.natFst _ Z).comp (hp.natSnd X Y)) (hp.natSnd _ Z))

variable (X Y) in
/-- The symmetry `X × Y → Y × X`, by the exchange program. -/
def natBraid : TrArrow (natProduct X Y) (natProduct Y X) :=
  hp.natPair (hp.natSnd X Y) (hp.natFst X Y)

variable (X) in
/-- The left unitor `1_* × X → X`, by the projection program. -/
def natLeftUnitor : TrArrow (natProduct (natTerminal.{v} p) X) X := hp.natSnd _ X

variable (X) in
/-- The right unitor `X × 1_* → X`, by the projection program. -/
def natRightUnitor : TrArrow (natProduct X (natTerminal.{v} p)) X := hp.natFst X _

/-! ### The universal properties up to `∼` -/

theorem natPair_fst (f : TrArrow Z X) (g : TrArrow Z Y) :
    (hp.natPair f g).comp (hp.natFst X Y) ≈ f := rfl

theorem natPair_snd (f : TrArrow Z X) (g : TrArrow Z Y) :
    (hp.natPair f g).comp (hp.natSnd X Y) ≈ g := rfl

theorem natPair_unique (h : TrArrow Z (natProduct X Y)) :
    h ≈ hp.natPair (h.comp (hp.natFst X Y)) (h.comp (hp.natSnd X Y)) := rfl

omit hp in
theorem toNatTerminal_unique (f g : TrArrow X (natTerminal.{v} p)) : f ≈ g :=
  funext fun _ => rfl

/-! ### Comparison with the products of the algebra -/

variable (X Y) in
/-- The identity of carriers, from the bijective pairing to the pairing of the algebra. -/
def natToProduct : TrArrow (natProduct X Y) (Assembly.product X Y) :=
  TrArrow.pair (hp.natFst X Y) (hp.natSnd X Y)

variable (X Y) in
/-- The identity of carriers, from the pairing of the algebra to the bijective pairing. -/
def productToNat : TrArrow (Assembly.product X Y) (natProduct X Y) :=
  hp.natPair (TrArrow.fst X Y) (TrArrow.snd X Y)

variable (X Y) in
/-- **Construction 38.13**: the products for the two pairings are isomorphic, by the identity of
carriers. -/
def natProductIso : natProduct X Y ≅ Assembly.product X Y where
  hom := (hp.natToProduct X Y).toHom
  inv := (hp.productToNat X Y).toHom
  hom_inv_id := Assembly.Hom.ext fun _ => rfl
  inv_hom_id := Assembly.Hom.ext fun _ => rfl

theorem natToProduct_fst : (hp.natToProduct X Y).comp (TrArrow.fst X Y) ≈ hp.natFst X Y := rfl

theorem natToProduct_snd : (hp.natToProduct X Y).comp (TrArrow.snd X Y) ≈ hp.natSnd X Y := rfl

theorem natToProduct_natural (f : TrArrow X X') (g : TrArrow Y Y') :
    (hp.natProd f g).comp (hp.natToProduct X' Y') ≈
      (hp.natToProduct X Y).comp (TrArrow.prod f g) := rfl

end IsNumerical

/-! ## The realizer exposure preserves these products -/

variable (X Y) in
/-- **Theorem 38.15** for the bijective pairing: `m_{X,Y} ((x, a), (y, b)) = ((x, y), ⟨a, b⟩)`, tracked
by the identity. -/
def natComparison : TrArrow (natProduct (exposed X) (exposed Y)) (exposed (natProduct X Y)) where
  toFun z := ⟨(Nat.pair z.1.val.1 z.2.val.1, (z.1.val.2, z.2.val.2)),
    (natProduct_realizes ..).mpr ⟨z.1.property, z.2.property⟩⟩
  tracker := p.identity
  tracker_mem := RelativePCA.identity_mem
  tracks c z h := ⟨c, by simp, by
    change c = Nat.pair z.1.val.1 z.2.val.1
    rw [← show c.unpair.1 = z.1.val.1 from h.1, ← show c.unpair.2 = z.2.val.1 from h.2,
      Nat.pair_unpair]⟩

variable (X Y) in
/-- The inverse of `m_{X,Y}`. The pairing is bijective, so it is tracked by the identity too. -/
def natComparisonInv : TrArrow (exposed (natProduct X Y)) (natProduct (exposed X) (exposed Y)) where
  toFun c := (⟨(c.val.1.unpair.1, c.val.2.1), c.property.1⟩,
    ⟨(c.val.1.unpair.2, c.val.2.2), c.property.2⟩)
  tracker := p.identity
  tracker_mem := RelativePCA.identity_mem
  tracks a c h := ⟨a, by simp, by
    have h' : a = c.val.1 := h
    subst h'
    exact ⟨rfl, rfl⟩⟩

theorem natComparison_inv :
    (natComparison X Y).comp (natComparisonInv X Y) ≈ TrArrow.id _ := by
  funext z
  obtain ⟨⟨⟨a, x⟩, ha⟩, ⟨⟨b, y⟩, hb⟩⟩ := z
  exact Prod.ext (Subtype.ext (congrArg (fun n : ℕ × ℕ => (n.1, x)) (Nat.unpair_pair a b)))
    (Subtype.ext (congrArg (fun n : ℕ × ℕ => (n.2, y)) (Nat.unpair_pair a b)))

theorem natComparisonInv_comp :
    (natComparisonInv X Y).comp (natComparison X Y) ≈ TrArrow.id _ := by
  funext c
  exact Subtype.ext (Prod.ext (Nat.pair_unpair c.val.1) rfl)

/-! ## `K₁` -/

/-- **Construction 38.13** for `K₁` with the register numbering: `⟨a, b⟩` and its projections are
computable, and the product named by them is the product of tracked assemblies. -/
def kleeneProductIso (X Y : Assembly.{0, v} Registers.kleene.absolute) :
    natProduct X Y ≅ Assembly.product X Y :=
  (Registers.isNumerical none).natProductIso X Y

/-- **Construction 38.13** for the algebra on which `Eff` is built. -/
def nativeProductIso (X Y : NativeAssembly.{v}) : natProduct X Y ≅ Assembly.product X Y :=
  NativeComparison.isNumerical_native.natProductIso X Y

end EffectiveDomainTheory.Relative
