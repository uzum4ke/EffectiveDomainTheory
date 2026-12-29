import EffectiveDomainTheory.Semidecidability.RelativePrograms
import EffectiveTopos.Topos.ConstantObjects
import EffectiveTopos.Topos.NaturalNumbersObject
import EffectiveTopos.Topos.Projective

/-!
# Numerals, bits and binary streams in `RT(B, A)` (§4)

Here `R = RT(B, A) = PAsm(B, A)_ex`, and `Programs` supplies the representations in `B`.

* `Relative.numerals`: the numeral assembly, named by Curry numerals.
* `Relative.numeralObject_isNNO`: its quotient object is a natural numbers object of `RT(B, A)`.
  Recursion is the permitted iteration program `Programs.iterAt`, started at a permitted name
  of the base point.
* `Relative.bitObject`: the Boolean object, with `bitCoproduct : 2 ≅ 1 + 1`. The proof also
  covers maps into objects that are not assemblies.
* `Relative.streamObject ≅ 2ᴺ`: tracked maps into it are the families of total binary streams
  `θ` of §4. `streams_realizes_iff` identifies a stream name with `Programs.StreamName`.

Global elements are tracked maps out of the terminal object. Following §4, they are the
elements with a *permitted* name (`Assembly.Point`). No statement here assumes that an ambient
name supplies one.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v

namespace EffectiveDomainTheory.Relative

open EffectiveTopos EffectiveTopos.Computability EffectiveTopos.RealizabilityObject
open CategoryTheory CategoryTheory.Limits
open Programs

variable {A : Type u} (p : RelativePCA A)

/-! ## Numerals -/

/-- The numeral assembly: `n` has exactly one name, the Curry numeral. -/
abbrev numerals : Assembly.{u, max u v} p where
  Carrier := ULift.{max u v} ℕ
  realizes a n := a = numeral p n.down
  inhabited _ := ⟨_, rfl⟩

instance : Assembly.IsPartitioned (numerals.{u, v} p) where
  unique_realizer _ _ _ h k := h.trans k.symm

/-- Every numeral is a global element: its name is permitted. -/
def numeralPoint (n : ℕ) : (numerals.{u, v} p).Point :=
  ⟨ULift.up n, numeral p n, numeral_mem p n, rfl⟩

def zeroHom : Assembly.partitionedUnit p ⟶ numerals.{u, v} p :=
  Assembly.constPoint _ (numeralPoint p 0)

def succHom : numerals.{u, v} p ⟶ numerals.{u, v} p where
  toFun n := ULift.up (n.down + 1)
  tracked := ⟨succCode p, succCode_mem p, fun a n h =>
    ⟨numeral p (n.down + 1), by rw [h, app_succCode_numeral]; exact Part.mem_some _, rfl⟩⟩

variable {p}

/-- The `n`th value of a recursion. -/
def recurseValue {X : Assembly.{u, max u v} p} (s : X ⟶ X) (x : X) : ℕ → X
  | 0 => x
  | n + 1 => s (recurseValue s x n)

theorem recurseValue_realizes {X : Assembly.{u, max u v} p} (s : X ⟶ X) (x : X)
    (a r : A) (ha : X.realizes a x) (hr : Assembly.Tracks r s) (n : ℕ) :
    ∃ b, b ∈ iterPart p a r n ∧ X.realizes b (recurseValue s x n) := by
  induction n with
  | zero => exact ⟨a, Part.mem_some _, ha⟩
  | succ n ih =>
    obtain ⟨b, hb, hbx⟩ := ih
    obtain ⟨c, hc, hcx⟩ := hr b _ hbx
    exact ⟨c, Part.mem_bind hb hc, hcx⟩

/-- Recursion on numerals. The base point has a permitted name, since it is the value of a
tracked map out of the terminal assembly. Iteration of the step tracker from it is permitted. -/
def numeralRec {X : Assembly.{u, max u v} p} (z : Assembly.partitionedUnit p ⟶ X) (s : X ⟶ X) :
    numerals.{u, v} p ⟶ X where
  toFun n := recurseValue s (z PUnit.unit) n.down
  tracked := by
    obtain ⟨c, hcB, hc⟩ := z.permitted_realizer (Assembly.unitPoint p).property
    obtain ⟨r, hrB, hr⟩ := s.tracked
    refine ⟨iterAt p c r, iterAt_mem p hcB hrB, fun b n hb => ?_⟩
    obtain ⟨d, hd, hdx⟩ := recurseValue_realizes s (z PUnit.unit) c r hc hr n.down
    refine ⟨d, ?_, hdx⟩
    rw [show b = numeral p n.down from hb, app_iterAt]
    exact hd

theorem numeralRec_zero {X : Assembly.{u, max u v} p} (z : Assembly.partitionedUnit p ⟶ X)
    (s : X ⟶ X) : zeroHom p ≫ numeralRec z s = z := Assembly.Hom.ext fun x => by cases x; rfl

theorem numeralRec_succ {X : Assembly.{u, max u v} p} (z : Assembly.partitionedUnit p ⟶ X)
    (s : X ⟶ X) : succHom p ≫ numeralRec z s = numeralRec z s ≫ s := Assembly.Hom.ext fun _ => rfl

theorem numeralRec_unique {X : Assembly.{u, max u v} p} (z : Assembly.partitionedUnit p ⟶ X)
    (s : X ⟶ X) (f : numerals.{u, v} p ⟶ X) (hz : zeroHom p ≫ f = z)
    (hs : succHom p ≫ f = f ≫ s) : f = numeralRec z s := by
  apply Assembly.Hom.ext
  rintro ⟨n⟩
  induction n with
  | zero => exact congrArg (fun k => k PUnit.unit) hz
  | succ n ih => exact (congrArg (fun k => k (ULift.up n)) hs).trans (congrArg s ih)

variable (p)

/-- The numerals form a natural numbers object of the assemblies over `B ↪ A`. -/
theorem numerals_isNNO :
    IsNaturalNumbersObject (Assembly.partitionedUnitIsTerminal (p := p))
      (zeroHom.{u, v} p) (succHom.{u, v} p) where
  recursion _X z s := ⟨numeralRec z s, ⟨numeralRec_zero z s, numeralRec_succ z s⟩,
    fun f hf => numeralRec_unique z s f hf.1 hf.2⟩

/-! ## The natural numbers object of `RT(B, A)` -/

abbrev numeralObject : RealizabilityObject.{u, max u v} p :=
  Assembly.quotientObject (numerals.{u, v} p)

def numeralZero : globalOne.{u, v} p ⟶ numeralObject.{u, v} p :=
  Assembly.quotientMap (zeroHom p)

def numeralSucc : numeralObject.{u, v} p ⟶ numeralObject.{u, v} p :=
  Assembly.quotientMap (succHom p)

theorem numeral_recursion_exists (X : RealizabilityObject.{u, max u v} p)
    (z : globalOne.{u, v} p ⟶ X) (s : X ⟶ X) :
    ∃ f : numeralObject.{u, v} p ⟶ X, numeralZero p ≫ f = z ∧ numeralSucc p ≫ f = f ≫ s := by
  let P := partitionedPresentation X
  obtain ⟨z', hz⟩ := exists_lift_of_partitioned P.quotient z
  obtain ⟨s', hs⟩ := exists_lift_of_partitioned P.quotient (P.quotient ≫ s)
  let a := Assembly.embedding.preimage z'
  let b := Assembly.embedding.preimage s'
  let r := numeralRec a b
  have ha : Assembly.embedding.map a = z' := Assembly.embedding.map_preimage _
  have hb : Assembly.embedding.map b = s' := Assembly.embedding.map_preimage _
  refine ⟨Assembly.quotientMap r ≫ P.quotient, ?_, ?_⟩
  · rw [← Category.assoc]
    change (Assembly.embedding.map (zeroHom p) ≫ Assembly.embedding.map r) ≫ _ = _
    rw [← Assembly.embedding.map_comp, numeralRec_zero, ha]
    exact hz
  · change Assembly.embedding.map (succHom p) ≫ Assembly.embedding.map r ≫ P.quotient = _
    rw [← Category.assoc, ← Assembly.embedding.map_comp, numeralRec_succ,
      Assembly.embedding.map_comp, Category.assoc, hb, hs, Category.assoc]
    rfl

theorem numeral_recursion_unique (X : RealizabilityObject.{u, max u v} p)
    (z : globalOne.{u, v} p ⟶ X) (s : X ⟶ X) (f g : numeralObject.{u, v} p ⟶ X)
    (hf₀ : numeralZero p ≫ f = z) (hf₁ : numeralSucc p ≫ f = f ≫ s)
    (hg₀ : numeralZero p ≫ g = z) (hg₁ : numeralSucc p ≫ g = g ≫ s) : f = g := by
  let i := equalizer.ι f g
  let a := equalizer.lift (numeralZero p) (hf₀.trans hg₀.symm)
  have hi : i ≫ f = i ≫ g := equalizer.condition f g
  let b : equalizer f g ⟶ equalizer f g := equalizer.lift (f := f) (g := g)
    (i ≫ numeralSucc p) (by
      rw [Category.assoc, hf₁, ← Category.assoc, hi, Category.assoc, ← hg₁, ← Category.assoc])
  obtain ⟨U, e, m, hm⟩ := exists_assembly_subobject i
  change e.hom ≫ i = Assembly.embedding.map m at hm
  let a' := Assembly.embedding.preimage (a ≫ e.inv)
  let b' := Assembly.embedding.preimage (e.hom ≫ b ≫ e.inv)
  have ha : Assembly.embedding.map a' = a ≫ e.inv := Assembly.embedding.map_preimage _
  have hb : Assembly.embedding.map b' = e.hom ≫ b ≫ e.inv := Assembly.embedding.map_preimage _
  have ham : a' ≫ m = zeroHom p := by
    apply Assembly.embedding.map_injective
    rw [Assembly.embedding.map_comp, ha, ← hm, ← Category.assoc,
      Category.assoc a, e.inv_hom_id, Category.comp_id]
    exact equalizer.lift_ι _ _
  have hbm : b' ≫ m = m ≫ succHom p := by
    apply Assembly.embedding.map_injective
    rw [Assembly.embedding.map_comp, Assembly.embedding.map_comp, hb, ← hm]
    simp only [Category.assoc, e.inv_hom_id_assoc]
    rw [equalizer.lift_ι]
    rfl
  let r := numeralRec a' b'
  have hrm : r ≫ m = 𝟙 (numerals p) := by
    have h₀ : zeroHom p ≫ (r ≫ m) = zeroHom p := by
      rw [← Category.assoc, numeralRec_zero, ham]
    have h₁ : succHom p ≫ (r ≫ m) = (r ≫ m) ≫ succHom p := by
      rw [← Category.assoc, numeralRec_succ, Category.assoc, hbm, Category.assoc]
    exact (numeralRec_unique _ _ (r ≫ m) h₀ h₁).trans
      (numeralRec_unique _ _ (𝟙 _) (by simp) (by simp)).symm
  have : IsSplitEpi i := IsSplitEpi.mk' ⟨Assembly.quotientMap r ≫ e.hom, by
    rw [Category.assoc, hm]
    exact (map_fac Assembly.embedding r m (𝟙 _) hrm).trans (Assembly.embedding.map_id _)⟩
  exact (cancel_epi i).mp (equalizer.condition (f := f) (g := g))

/-- `N` of `RT(B, A)`: the quotient of the numeral assembly is a natural numbers object. -/
theorem numeralObject_isNNO :
    IsNaturalNumbersObject (globalOneIsTerminal (p := p)) (numeralZero.{u, v} p)
      (numeralSucc.{u, v} p) where
  recursion X z s := by
    obtain ⟨f, hf₀, hf₁⟩ := numeral_recursion_exists p X z s
    exact ⟨f, ⟨hf₀, hf₁⟩, fun g hg => numeral_recursion_unique p X z s g f hg.1 hg.2 hf₀ hf₁⟩

def naturalNumbersObject : NaturalNumbersObject (RealizabilityObject.{u, max u v} p) where
  one := globalOne p
  isTerminal := globalOneIsTerminal
  N := numeralObject p
  zero := numeralZero p
  succ := numeralSucc p
  isNaturalNumbersObject := numeralObject_isNNO p

instance : HasNaturalNumbersObject (RealizabilityObject.{u, max u v} p) :=
  ⟨⟨naturalNumbersObject.{u, v} p⟩⟩

/-! ## Bits -/

/-- The Boolean assembly: `b` is named by the Boolean combinator `bit b`. -/
abbrev bits : Assembly.{u, max u v} p where
  Carrier := ULift.{max u v} Bool
  realizes a b := a = bit p b.down
  inhabited _ := ⟨_, rfl⟩

instance : Assembly.IsPartitioned (bits.{u, v} p) where
  unique_realizer _ _ _ h k := h.trans k.symm

def bitAssemblyPoint (b : Bool) : (bits.{u, v} p).Point := ⟨ULift.up b, bit p b, bit_mem p b, rfl⟩

/-- Case distinction on a bit, choosing between two global elements. -/
def bitCases {X : Assembly.{u, max u v} p} (x : Bool → X.Point) : bits.{u, v} p ⟶ X where
  toFun b := (x b.down).val
  tracked := by
    obtain ⟨t, htB, ht⟩ := (x true).property
    obtain ⟨f, hfB, hf⟩ := (x false).property
    let code := p.abstract (0 : Fin 1) (fun _ => p.k) (.app (.app (.var 0) (.atom t)) (.atom f))
    have key (a : A) : p.app code a = app₂ p a t f := by
      simp [code, p.app_abstract, PartialCombinatoryAlgebra.evaluate, app₂]
    refine ⟨code, RelativePCA.abstract_mem _ (fun _ => p.k_mem) ⟨⟨trivial, htB⟩, hfB⟩,
      fun a b ha => ?_⟩
    rw [key, show a = bit p b.down from ha, app₂_bit]
    rcases b with ⟨_ | _⟩
    · exact ⟨f, Part.mem_some _, hf⟩
    · exact ⟨t, Part.mem_some _, ht⟩

abbrev bitObject : RealizabilityObject.{u, max u v} p := Assembly.quotientObject (bits.{u, v} p)

def bitPoint (b : Bool) : globalOne.{u, v} p ⟶ bitObject.{u, v} p :=
  assemblyPoint (bits p) (bitAssemblyPoint p b)

theorem exists_bitCases {Y : RealizabilityObject.{u, max u v} p}
    (y : Bool → (globalOne.{u, v} p ⟶ Y)) :
    ∃ k : bitObject.{u, v} p ⟶ Y, ∀ b, bitPoint p b ≫ k = y b := by
  let P := assemblyPresentation Y
  have lifts (b : Bool) : ∃ a : P.base.Point, assemblyPoint P.base a ≫ P.quotient = y b := by
    obtain ⟨f, hf⟩ := exists_lift_of_partitioned P.quotient (y b)
    refine ⟨Assembly.embeddedElementEquiv P.base f, ?_⟩
    rw [show assemblyPoint P.base (Assembly.embeddedElementEquiv P.base f) = f from
      (Assembly.embeddedElementEquiv P.base).symm_apply_apply f]
    exact hf
  choose x hx using lifts
  refine ⟨Assembly.quotientMap (bitCases p x) ≫ P.quotient, fun b => ?_⟩
  rw [bitPoint, ← Category.assoc, assemblyPoint_natural]
  convert hx b using 3
  exact Subtype.ext rfl

private theorem bit_end_ext (f : bitObject.{u, v} p ⟶ bitObject.{u, v} p)
    (h : ∀ b, bitPoint p b ≫ f = bitPoint p b) : f = 𝟙 _ := by
  obtain ⟨g, rfl⟩ := Assembly.embedding_full f
  have hg : g = 𝟙 _ := by
    apply Assembly.Hom.ext
    rintro ⟨b⟩
    have := congrArg (Assembly.embeddedElementEquiv (bits p))
      ((assemblyPoint_natural g (bitAssemblyPoint p b)).symm.trans (h b))
    simp only [bitPoint, embeddedElementEquiv_point] at this
    exact congrArg Subtype.val this
  exact hg ▸ Assembly.embedding.map_id _

theorem bit_hom_ext {Y : RealizabilityObject.{u, max u v} p} (f g : bitObject.{u, v} p ⟶ Y)
    (h : ∀ b, bitPoint p b ≫ f = bitPoint p b ≫ g) : f = g := by
  obtain ⟨k, hk⟩ := exists_bitCases p (fun b => equalizer.lift (bitPoint p b) (h b))
  have he : k ≫ equalizer.ι f g = 𝟙 _ := bit_end_ext p _ fun b => by
    rw [← Category.assoc, hk, equalizer.lift_ι]
  calc
    f = (k ≫ equalizer.ι f g) ≫ f := by rw [he, Category.id_comp]
    _ = (k ≫ equalizer.ι f g) ≫ g := by rw [Category.assoc, equalizer.condition, Category.assoc]
    _ = g := by rw [he, Category.id_comp]

/-- The two global points exhibit the Boolean object as `1 + 1`. -/
def bitCoproduct : IsColimit (BinaryCofan.mk (bitPoint.{u, v} p false) (bitPoint p true)) :=
  BinaryCofan.IsColimit.mk _
    (fun f g => (exists_bitCases p (fun b => cond b g f)).choose)
    (fun f g => (exists_bitCases p (fun b => cond b g f)).choose_spec false)
    (fun f g => (exists_bitCases p (fun b => cond b g f)).choose_spec true)
    (fun f g m hf hg => bit_hom_ext p _ _ (fun b => by
      cases b
      · exact hf.trans ((exists_bitCases p (fun b => cond b g f)).choose_spec false).symm
      · exact hg.trans ((exists_bitCases p (fun b => cond b g f)).choose_spec true).symm))

/-! ## Binary streams -/

/-- Total binary streams: maps `N → 2` with an ambient tracker. -/
abbrev streams := Assembly.exponential (numerals.{u, v} p) (bits.{u, v} p)

abbrev streamObject : RealizabilityObject.{u, max u v} p := Assembly.quotientObject (streams p)

/-- The stream presentation has the universal property of `2ᴺ` in `RT(B, A)`. -/
def streamObjectIso :
    streamObject.{u, v} p ≅ (ihom (numeralObject p)).obj (bitObject.{u, v} p) :=
  Assembly.embeddedExponentialIso _ _

/-- The values of a stream as a function `ℕ → Bool`. -/
def streamBits (s : streams.{u, v} p) (n : ℕ) : Bool := (s (ULift.up n)).down

variable {p}

/-- A name of a stream is exactly a `B`-free ambient program computing it on numerals. -/
theorem streams_realizes_iff (a : A) (s : streams.{u, v} p) :
    (streams p).realizes a s ↔ StreamName p a (streamBits p s) := by
  constructor
  · intro h n
    obtain ⟨b, hb, hbs⟩ := h (numeral p n) (ULift.up n) rfl
    rw [show b = bit p (streamBits p s n) from hbs] at hb
    exact Part.eq_some_iff.mpr hb
  · intro h c n hc
    refine ⟨bit p (streamBits p s n.down), ?_, rfl⟩
    rw [show c = numeral p n.down from hc, h]
    exact Part.mem_some _

/-- A tracked family of streams on `X` gives, uniformly in a name of `x`, a stream name. -/
theorem stream_family_name {X : Assembly.{u, max u v} p} (θ : X ⟶ streams.{u, v} p) :
    ∃ t ∈ p.permitted, ∀ a x, X.realizes a x →
      ∃ c, c ∈ p.app t a ∧ StreamName p c (streamBits p (θ x)) := by
  obtain ⟨t, htB, ht⟩ := θ.tracked
  refine ⟨t, htB, fun a x ha => ?_⟩
  obtain ⟨c, hc, hcs⟩ := ht a x ha
  exact ⟨c, hc, (streams_realizes_iff c _).mp hcs⟩

end EffectiveDomainTheory.Relative
