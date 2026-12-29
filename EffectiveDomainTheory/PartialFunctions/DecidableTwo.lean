import EffectiveDomainTheory.PartialFunctions.RelativePrinciples
import EffectiveDomainTheory.DomainTheory.SierpinskiDomain

/-!
# The object `2` is `1 + 1` in `RT(B, A)`

The generic setting assumes no coproducts. The library therefore takes the object of decidable
truth values `Two.obj`, with its points `0 = ⊥` and `1 = ⊤`, for the object `2` of the
manuscript (Example 15.4, Remark 31.4, Theorem 32.2, Proposition 35.9, Lemma 36.1, Theorem 36.2
and Theorem 42.1). In every relative realizability topos, hence in `Eff`, this object is the
coproduct `1 + 1`:

* `Relative.trueBitName_mono`, `Relative.mk_trueBitName`: the truth value of a bit,
  `bitObject → Ω`, is a mono whose image is the decidable truth values. A decidable truth value
  is the pullback of the true bit (`exists_pull_bit`). Two bits with the same truth value agree,
  by cases on it.
* `Relative.twoIsoBits`: `2 ≅ bitObject`, sending `0` and `1` to the false and the true bit
  (`Relative.zero_twoIsoBits`, `Relative.one_twoIsoBits`).
* `Relative.twoCoproduct`: `0` and `1` exhibit `2` as the binary coproduct `1 + 1`, transported
  from `Relative.bitCoproduct`.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory.Relative

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos EffectiveTopos.Computability EffectiveTopos.RealizabilityObject
open EffectiveTopos.Partiality IndexedLogic InternalLogic

variable {A : Type u} {p : RelativePCA A}

variable (p) in
/-- The truth value of a bit, `b ↦ (b = 1)`: the name of the true bit. -/
abbrev trueBitName : bitObject.{u, v} p ⟶ truthValues.{u, v} p :=
  Truth.name truthRepresentation.{u, v} (trueBit.{u, v} p)

/-- A bit in the true bit is the true bit. -/
theorem eq_truePoint {T : RealizabilityObject.{u, max u v} p} {z : T ⟶ bitObject.{u, v} p}
    (h : (trueBit.{u, v} p).Factors z) : z = globalOneIsTerminal.from T ≫ bitPoint p true := by
  obtain ⟨g, hg⟩ := (Subobject.mk_factors_iff _ _).mp h
  rw [← hg]
  exact congrArg (· ≫ bitPoint p true) (globalOneIsTerminal.hom_ext _ _)

/-- A bit outside the true bit is the false bit. -/
theorem eq_falsePoint {T : RealizabilityObject.{u, max u v} p} {z : T ⟶ bitObject.{u, v} p}
    (h : (Truth.neg truthRepresentation.{u, v} (trueBit.{u, v} p)).Factors z) :
    z = globalOneIsTerminal.from T ≫ bitPoint p false := by
  set P := implies truthRepresentation.{u, v}
    (Truth.neg truthRepresentation.{u, v} (trueBit.{u, v} p))
    (Subobject.mk (bitPoint.{u, v} p false)) with hP
  have htop : P = ⊤ := by
    refine eq_top_of_bitPoint fun b => (holds_implies _ _ _ _).mpr fun S e he => ?_
    cases b with
    | false => exact (Subobject.mk_factors_iff _ _).mpr ⟨e, rfl⟩
    | true =>
      exact (Truth.degenerate_of_neg he ((Subobject.mk_factors_iff _ _).mpr ⟨e, rfl⟩)).factors
        _ _
  have hz : P.Factors z := by
    rw [htop]
    exact Subobject.top_factors z
  have k := (holds_implies _ _ _ _).mp hz (𝟙 T) (by rwa [Category.id_comp])
  rw [Category.id_comp] at k
  obtain ⟨g, hg⟩ := (Subobject.mk_factors_iff _ _).mp k
  rw [← hg]
  exact congrArg (· ≫ bitPoint p false) (globalOneIsTerminal.hom_ext _ _)

/-- **Two bits with the same truth value agree**: the truth value of a bit is a mono. -/
instance trueBitName_mono : Mono (trueBitName.{u, v} p) := ⟨fun {T} x y hxy => by
  have hT : pull x (trueBit.{u, v} p) = pull y (trueBit.{u, v} p) := by
    apply (truthRepresentation.{u, v} (p := p)).homEquiv.symm.injective
    change Truth.name _ (pull x _) = Truth.name _ (pull y _)
    rw [Truth.name_pull, Truth.name_pull]
    exact hxy
  have hD := (isDecidable_trueBit (p := p)).pull x
  refine hD.hom_ext (𝟙 T) (fun S e he => ?_) (fun S e he => ?_)
  · rw [Category.comp_id] at he
    have hy := he
    rw [hT] at hy
    rw [eq_truePoint ((holds_pull _ _ _).mp he), eq_truePoint ((holds_pull _ _ _).mp hy)]
  · rw [Category.comp_id] at he
    have hy := he
    rw [hT] at hy
    rw [← Truth.pull_neg] at he hy
    rw [eq_falsePoint ((holds_pull _ _ _).mp he), eq_falsePoint ((holds_pull _ _ _).mp hy)]⟩

/-- **The decidable truth values are the truth values of bits.** -/
theorem mk_trueBitName :
    Subobject.mk (trueBitName.{u, v} p) = Truth.decidable truthRepresentation.{u, v} := by
  apply le_antisymm
  · exact Subobject.mk_le_of_comm _ (Subobject.factorThru_arrow _ _ (isDecidable_trueBit (p := p)))
  · refine Subobject.le_of_factors ?_
    let D : Subobject (Truth.decidable (truthRepresentation.{u, v} (p := p)) :
        RealizabilityObject.{u, max u v} p) :=
      (truthRepresentation.{u, v} (p := p)).homEquiv (Truth.decidable _).arrow
    have hname : Truth.name truthRepresentation.{u, v} D =
        (Truth.decidable (truthRepresentation.{u, v} (p := p))).arrow :=
      Equiv.symm_apply_apply _ _
    have hD : Truth.IsDecidable truthRepresentation.{u, v} D := by
      unfold Truth.IsDecidable
      rw [hname]
      exact Subobject.factors_self _
    obtain ⟨b, hb⟩ := exists_pull_bit (trueBit_true (p := p)) trueBit_false hD
    refine (Subobject.mk_factors_iff _ _).mpr ⟨b, ?_⟩
    have k := congrArg (Truth.name truthRepresentation.{u, v}) hb
    rw [Truth.name_pull, hname] at k
    exact k

variable (p) in
/-- **`2 ≅ 1 + 1`**: the object `2` of decidable truth values is the object of bits. -/
def twoIsoBits : (Two.obj (truthRepresentation.{u, v} (p := p))).carrier ≅ bitObject.{u, v} p :=
  Subobject.isoOfEq _ _ mk_trueBitName.symm ≪≫ Subobject.underlyingIso _

@[reassoc]
theorem twoIsoBits_hom_name :
    (twoIsoBits.{u, v} p).hom ≫ trueBitName.{u, v} p =
      (Truth.decidable (truthRepresentation.{u, v} (p := p))).arrow := by
  change (Subobject.ofLE _ _ _ ≫ (Subobject.underlyingIso _).hom) ≫ trueBitName.{u, v} p = _
  rw [Category.assoc, Subobject.underlyingIso_hom_comp_eq_mk, Subobject.ofLE_arrow]

/-- `1` is the true bit. -/
theorem one_twoIsoBits :
    Two.one (truthRepresentation.{u, v} (p := p)) ≫ (twoIsoBits.{u, v} p).hom = bitAt p true := by
  rw [← cancel_mono (trueBitName.{u, v} p), Category.assoc, twoIsoBits_hom_name, Two.one_arrow,
    ← Truth.name_pull, Truth.top]
  congr 1
  exact (eq_of_holds fun S x => by
    rw [holds_pull]
    exact ⟨fun _ => Subobject.top_factors x, fun _ => holds_precomp trueBit_true x⟩).symm

/-- `0` is the false bit. -/
theorem zero_twoIsoBits :
    Two.zero (truthRepresentation.{u, v} (p := p)) ≫ (twoIsoBits.{u, v} p).hom = bitAt p false := by
  rw [← cancel_mono (trueBitName.{u, v} p), Category.assoc, twoIsoBits_hom_name, Two.zero_arrow,
    ← Truth.name_pull, Truth.bot]
  congr 1
  exact (eq_of_holds fun S x => by
    rw [holds_pull, Truth.holds_falsum]
    exact ⟨fun h => Truth.degenerate_of_neg (holds_precomp trueBit_false x) h,
      fun h => h.factors _ _⟩).symm

/-- The point of a bit out of the terminal object is the bit at the monoidal unit. -/
theorem globalOne_toUnit_bitAt (b : Bool) :
    toUnit (globalOne.{u, v} p) ≫ bitAt p b = bitPoint p b := by
  rw [bitAt, ← Category.assoc, globalOneIsTerminal.hom_ext (toUnit _ ≫ _) (𝟙 _),
    Category.id_comp]

theorem bitPoint_desc_false {Y : RealizabilityObject.{u, max u v} p}
    (f g : globalOne.{u, v} p ⟶ Y) :
    bitPoint p false ≫ BinaryCofan.IsColimit.desc (bitCoproduct.{u, v} p) f g = f :=
  BinaryCofan.IsColimit.inl_desc (bitCoproduct.{u, v} p) f g

theorem bitPoint_desc_true {Y : RealizabilityObject.{u, max u v} p}
    (f g : globalOne.{u, v} p ⟶ Y) :
    bitPoint p true ≫ BinaryCofan.IsColimit.desc (bitCoproduct.{u, v} p) f g = g :=
  BinaryCofan.IsColimit.inr_desc (bitCoproduct.{u, v} p) f g

/-- **`2 = 1 + 1` in `RT(B, A)`**: `0` and `1` exhibit the object of decidable truth values as a
binary coproduct of the terminal object with itself. -/
def twoCoproduct :
    IsColimit (BinaryCofan.mk (Two.zero (truthRepresentation.{u, v} (p := p)))
      (Two.one (truthRepresentation.{u, v} (p := p)))) :=
  BinaryCofan.IsColimit.mk _
    (fun f g => (twoIsoBits.{u, v} p).hom ≫
      BinaryCofan.IsColimit.desc (bitCoproduct.{u, v} p) (toUnit _ ≫ f) (toUnit _ ≫ g))
    (fun f g => by
      rw [BinaryCofan.mk_inl, ← Category.assoc, zero_twoIsoBits, bitAt, Category.assoc,
        bitPoint_desc_false, ← Category.assoc, toUnit_unique (_ ≫ _) (𝟙 _),
        Category.id_comp])
    (fun f g => by
      rw [BinaryCofan.mk_inr, ← Category.assoc, one_twoIsoBits, bitAt, Category.assoc,
        bitPoint_desc_true, ← Category.assoc, toUnit_unique (_ ≫ _) (𝟙 _),
        Category.id_comp])
    (fun f g m hf hg => by
      rw [BinaryCofan.mk_inl] at hf
      rw [BinaryCofan.mk_inr] at hg
      rw [← Iso.inv_comp_eq]
      refine BinaryCofan.IsColimit.hom_ext (bitCoproduct.{u, v} p) ?_ ?_
      · rw [BinaryCofan.mk_inl, bitPoint_desc_false, ← globalOne_toUnit_bitAt false,
          Category.assoc, ← zero_twoIsoBits, Category.assoc, Iso.hom_inv_id_assoc, hf]
      · rw [BinaryCofan.mk_inr, bitPoint_desc_true, ← globalOne_toUnit_bitAt true,
          Category.assoc, ← one_twoIsoBits, Category.assoc, Iso.hom_inv_id_assoc, hg])

end EffectiveDomainTheory.Relative
