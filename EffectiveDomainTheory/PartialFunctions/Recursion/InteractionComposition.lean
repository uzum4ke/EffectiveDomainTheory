import EffectiveDomainTheory.PartialFunctions.Recursion.ElgotMonads

/-!
# Composition by feedback over a coproduct trace (§34.8)

Let `K` be a category with finite coproducts and an iteration operator, hence with a trace for
`(+, 0)`. An interaction `(A⁺, A⁻) → (B⁺, B⁻)` is an arrow `A⁺ + B⁻ → B⁺ + A⁻` of `K`.

* `IterationOperator.tr` is the trace (34.9), with its symmetric trace equations in the form used
  here: tightening (`tr_both`), conjugation by an isomorphism of the interface (`tr_conj`),
  vanishing for nested feedback (`tr_tr`) and superposing with an arrow on the unaffected summand
  (`tr_map_right`, `tr_map_left`).
* `IterationOperator.link` **connects the `B⁺` and `B⁻` interfaces** of `A⁺ + B⁻ → B⁺ + A⁻` and
  `B⁺ + C⁻ → C⁺ + B⁻`, using the symmetries of the coproduct, and traces out the shared interface
  `B⁻ + B⁺`. It is associative by vanishing for nested feedback (`link_assoc`), and the identity
  wires are its units (`link_diag_right`, `link_diag_left`).
* `ChosenCoproducts.tens` is the coproduct on both components; it is functorial for `link`
  (`link_tens`).
-/

universe v u

namespace EffectiveDomainTheory

open CategoryTheory

/-! ## Wirings -/

namespace ChosenCoproducts

variable {K : Type u} [Category.{v} K] (S : ChosenCoproducts K) {X Y Z W : K}

theorem fromZero_comp (f : X ⟶ Y) : S.fromZero X ≫ f = S.fromZero Y := S.zero_ext _ _

theorem inr_zero (X : K) : S.inr X S.zero = S.fromZero _ := S.zero_ext _ _

theorem inl_zero (Y : K) : S.inl S.zero Y = S.fromZero _ := S.zero_ext _ _

theorem desc_inl_fromZero (X : K) :
    S.desc (S.inl X S.zero) (S.fromZero _) = 𝟙 (S.sum X S.zero) := by
  rw [← S.inr_zero, S.desc_inl_inr]

theorem desc_fromZero_inr (Y : K) :
    S.desc (S.fromZero _) (S.inr S.zero Y) = 𝟙 (S.sum S.zero Y) := by
  rw [← S.inl_zero, S.desc_inl_inr]

/-- The middle interchange `(A + B) + (C + D) → (A + C) + (B + D)`. -/
def mid (A B C D : K) : S.sum (S.sum A B) (S.sum C D) ⟶ S.sum (S.sum A C) (S.sum B D) :=
  S.desc (S.desc (S.inl _ _ ≫ S.inl _ _) (S.inl _ _ ≫ S.inr _ _))
    (S.desc (S.inr _ _ ≫ S.inl _ _) (S.inr _ _ ≫ S.inr _ _))

/-- The exchange `(X + Z) + U → (X + U) + Z`. -/
def exch (X Z U : K) : S.sum (S.sum X Z) U ⟶ S.sum (S.sum X U) Z :=
  S.desc (S.desc (S.inl _ _ ≫ S.inl _ _) (S.inr _ _)) (S.inr _ _ ≫ S.inl _ _)

/-- The inputs of two interactions: `(A⁺ + C⁻) + (B⁻ + B⁺) → (A⁺ + B⁻) + (B⁺ + C⁻)`. -/
def plug (A C' B' B : K) :
    S.sum (S.sum A C') (S.sum B' B) ⟶ S.sum (S.sum A B') (S.sum B C') :=
  S.desc (S.desc (S.inl _ _ ≫ S.inl _ _) (S.inr _ _ ≫ S.inr _ _))
    (S.desc (S.inr _ _ ≫ S.inl _ _) (S.inl _ _ ≫ S.inr _ _))

/-- The outputs of two interactions: `(B⁺ + A⁻) + (C⁺ + B⁻) → (C⁺ + A⁻) + (B⁻ + B⁺)`. -/
def unplug (B A' D B' : K) :
    S.sum (S.sum B A') (S.sum D B') ⟶ S.sum (S.sum D A') (S.sum B' B) :=
  S.desc (S.desc (S.inr _ _ ≫ S.inr _ _) (S.inr _ _ ≫ S.inl _ _))
    (S.desc (S.inl _ _ ≫ S.inl _ _) (S.inl _ _ ≫ S.inr _ _))

/-- **The tensor of two interactions**, by the coproduct on both components. -/
def tens {A A' B B' D D' E E' : K} (f : S.sum A D' ⟶ S.sum D A') (g : S.sum B E' ⟶ S.sum E B') :
    S.sum (S.sum A B) (S.sum D' E') ⟶ S.sum (S.sum D E) (S.sum A' B') :=
  S.mid A B D' E' ≫ S.map f g ≫ S.mid D A' E B'

end ChosenCoproducts

/-- Computation of wirings on the injections. -/
macro "wire_simp" : tactic => `(tactic| simp only [ChosenCoproducts.inl_desc,
  ChosenCoproducts.inl_desc_assoc, ChosenCoproducts.inr_desc, ChosenCoproducts.inr_desc_assoc,
  ChosenCoproducts.map, ChosenCoproducts.mid, ChosenCoproducts.exch, ChosenCoproducts.plug,
  ChosenCoproducts.unplug, ChosenCoproducts.tens, ChosenCoproducts.desc_comp,
  ChosenCoproducts.desc_inl_inr, ChosenCoproducts.fromZero_comp, ChosenCoproducts.inr_zero,
  ChosenCoproducts.inl_zero, ChosenCoproducts.desc_inl_fromZero,
  ChosenCoproducts.desc_fromZero_inr, ChosenCoproducts.assocIso_hom,
  ChosenCoproducts.assocIso_inv, ChosenCoproducts.leftIso_hom, ChosenCoproducts.leftIso_inv,
  ChosenCoproducts.rightIso_hom, ChosenCoproducts.rightIso_inv, ChosenCoproducts.swapIso_hom,
  ChosenCoproducts.swapIso_inv, Category.assoc, Category.id_comp, Category.comp_id])

/-- Reduction of an equation between wirings to the summands of the source. -/
macro "wire_ext" : tactic => `(tactic|
  repeat' first | apply ChosenCoproducts.zero_ext | apply ChosenCoproducts.hom_ext)

/-- Equality of wirings, checked on each summand of the source. -/
macro "wires" : tactic => `(tactic| (wire_ext <;> wire_simp))

namespace ChosenCoproducts

variable {K : Type u} [Category.{v} K] (S : ChosenCoproducts K)

/-- The middle interchange is an isomorphism. -/
def midIso (A B C D : K) :
    S.sum (S.sum A B) (S.sum C D) ≅ S.sum (S.sum A C) (S.sum B D) where
  hom := S.mid A B C D
  inv := S.mid A C B D
  hom_inv_id := by wires
  inv_hom_id := by wires

theorem tens_map {A A' B B' D D' E E' : K} (f : A ⟶ D) (f' : D' ⟶ A') (g : B ⟶ E)
    (g' : E' ⟶ B') : S.tens (S.map f f') (S.map g g') = S.map (S.map f g) (S.map f' g') := by
  wires

theorem tens_map_id {A A' D D' : K} (f : A ⟶ D) (f' : D' ⟶ A') (B B' : K) :
    S.tens (S.map f f') (𝟙 (S.sum B B')) = S.map (S.map f (𝟙 B)) (S.map f' (𝟙 B')) := by
  wires

theorem tens_id_map {B B' E E' : K} (A A' : K) (g : B ⟶ E) (g' : E' ⟶ B') :
    S.tens (𝟙 (S.sum A A')) (S.map g g') = S.map (S.map (𝟙 A) g) (S.map (𝟙 A') g') := by
  wires

theorem tens_id (A A' B B' : K) : S.tens (𝟙 (S.sum A A')) (𝟙 (S.sum B B')) =
    𝟙 (S.sum (S.sum A B) (S.sum A' B')) := by
  wires

end ChosenCoproducts

/-! ## The trace equations -/

namespace IterationOperator

variable {K : Type u} [Category.{v} K] {S : ChosenCoproducts K} (I : IterationOperator S)
variable {X X' Y Y' Z Z' U V : K}

/-- **The coproduct trace (34.9)**: `Tr^U(f) = [id_Y, (f ι_U)‡] f ι_X`. -/
def tr (U : K) (f : S.sum X U ⟶ S.sum Y U) : X ⟶ Y :=
  S.inl X U ≫ f ≫ S.desc (𝟙 Y) (I.iterate (S.inr X U ≫ f))

theorem trace_eq_tr (f : S.sum X U ⟶ S.sum Y U) : (letI := S.monoidal; letI := S.symmetric;
    (I.trace).trace (X := X) (Y := Y) U f) = I.tr U f := I.trace_eq f

/-- The trace, with the solution of its feedback equation. -/
theorem tr_spec (f : S.sum X U ⟶ S.sum Y U) : ∃ k : U ⟶ Y,
    k = S.inr X U ≫ f ≫ S.desc (𝟙 Y) k ∧ I.tr U f = S.inl X U ≫ f ≫ S.desc (𝟙 Y) k :=
  ⟨I.iterate (S.inr X U ≫ f), by
    conv_lhs => rw [← I.fixpoint (S.inr X U ≫ f)]
    rw [Category.assoc], rfl⟩

theorem tr_left (g : X' ⟶ X) (f : S.sum X U ⟶ S.sum Y U) :
    I.tr U (S.map g (𝟙 U) ≫ f) = g ≫ I.tr U f := by
  have e : S.inr X' U ≫ S.map g (𝟙 U) ≫ f = S.inr X U ≫ f := by
    rw [ChosenCoproducts.inr_map_assoc, Category.id_comp]
  rw [tr, e, Category.assoc, ChosenCoproducts.inl_map_assoc, tr]

theorem tr_right (f : S.sum X U ⟶ S.sum Y U) (h : Y ⟶ Y') :
    I.tr U (f ≫ S.map h (𝟙 U)) = I.tr U f ≫ h := by
  have e : I.iterate (S.inr X U ≫ f ≫ S.map h (𝟙 U)) = I.iterate (S.inr X U ≫ f) ≫ h := by
    rw [← I.naturality_map, Category.assoc]
  rw [tr, e, tr]
  wire_simp

/-- Tightening, on both sides. -/
theorem tr_both (g : X' ⟶ X) (f : S.sum X U ⟶ S.sum Y U) (h : Y ⟶ Y') :
    g ≫ I.tr U f ≫ h = I.tr U (S.map g (𝟙 U) ≫ f ≫ S.map h (𝟙 U)) := by
  rw [I.tr_left, I.tr_right]

/-- Sliding. -/
theorem tr_slide (f : S.sum X U ⟶ S.sum Y V) (g : V ⟶ U) :
    I.tr U (f ≫ S.map (𝟙 Y) g) = I.tr V (S.map (𝟙 X) g ≫ f) := by
  let := S.monoidal
  let := S.symmetric
  exact (I.trace_eq (f ≫ S.map (𝟙 Y) g)).symm.trans
    ((I.trace.sliding (X := X) (Y := Y) (U := U) (V := V) f g).trans
      (I.trace_eq (S.map (𝟙 X) g ≫ f)))

/-- The trace is unchanged by an isomorphism of the interface. -/
theorem tr_conj (e : U ≅ V) (f : S.sum X U ⟶ S.sum Y U) :
    I.tr V (S.map (𝟙 X) e.inv ≫ f ≫ S.map (𝟙 Y) e.hom) = I.tr U f := by
  rw [← Category.assoc, I.tr_slide, ← Category.assoc, S.map_map, e.hom_inv_id, Category.comp_id,
    S.map_id_id, Category.id_comp]

/-- Vanishing for nested feedback. -/
theorem tr_tr (f : S.sum (S.sum X U) V ⟶ S.sum (S.sum Y U) V) : I.tr U (I.tr V f) =
    I.tr (S.sum U V) ((S.assocIso X U V).inv ≫ f ≫ (S.assocIso Y U V).hom) := by
  let := S.monoidal
  let := S.symmetric
  have h := I.trace.vanishing_tensor (X := X) (Y := Y) (U := U) (V := V) f
  refine Eq.trans ?_ (h.symm.trans (I.trace_eq _))
  exact (I.trace_eq _).symm.trans
    (congrArg (fun t => I.trace.trace (X := X) (Y := Y) U t) (I.trace_eq f).symm)

/-- Superposing, with an arrow on the unaffected right summand. -/
theorem tr_map_right (f : S.sum X U ⟶ S.sum Y U) (k : Z ⟶ Z') :
    S.map (I.tr U f) k = I.tr U (S.exch X Z U ≫ S.map f k ≫ S.exch Y U Z') := by
  have e : I.iterate (S.inr (S.sum X Z) U ≫ S.exch X Z U ≫ S.map f k ≫ S.exch Y U Z') =
      I.iterate (S.inr X U ≫ f) ≫ S.inl Y Z' := by
    rw [← I.naturality_map]
    congr 1
    wire_simp
  rw [tr, tr, e]
  wires

/-- Superposing, with an arrow on the unaffected left summand. -/
theorem tr_map_left (f : S.sum X U ⟶ S.sum Y U) (k : Z ⟶ Z') : S.map k (I.tr U f) =
    I.tr U ((S.assocIso Z X U).hom ≫ S.map k f ≫ (S.assocIso Z' Y U).inv) := by
  have e : I.iterate (S.inr (S.sum Z X) U ≫ (S.assocIso Z X U).hom ≫ S.map k f ≫
      (S.assocIso Z' Y U).inv) = I.iterate (S.inr X U ≫ f) ≫ S.inr Z' Y := by
    rw [← I.naturality_map]
    congr 1
    wire_simp
  rw [tr, tr, e]
  wires

end IterationOperator

/-- Evaluation of a feedback loop which every wire leaves after finitely many turns: `h` is the
fixed-point equation `k = … k …` of the loop. -/
macro "unroll" h:ident : tactic => `(tactic| (wire_ext <;> (try wire_simp) <;>
  repeat (rw [$h:ident]; wire_simp)))

/-! ## Composition through the shared interface -/

namespace IterationOperator

variable {K : Type u} [Category.{v} K] {S : ChosenCoproducts K} (I : IterationOperator S)
variable {A A' B B' C C' D D' E E' F F' : K}

/-- **Composition of interactions**: the interfaces `B⁺` and `B⁻` are connected and traced out. -/
def link (f : S.sum A B' ⟶ S.sum B A') (g : S.sum B C' ⟶ S.sum C B') :
    S.sum A C' ⟶ S.sum C A' :=
  I.tr (S.sum B' B) (S.plug A C' B' B ≫ S.map f g ≫ S.unplug B A' C B')

/-- Composition with a pair of wires on the right. -/
theorem link_diag_right (f : S.sum A B' ⟶ S.sum B A') (φ : B ⟶ C) (ψ : C' ⟶ B') :
    I.link f (S.map φ ψ) = S.map (𝟙 A) ψ ≫ f ≫ S.map φ (𝟙 A') := by
  obtain ⟨k, hk, ht⟩ := I.tr_spec
    (S.plug A C' B' B ≫ S.map f (S.map φ ψ) ≫ S.unplug B A' C B')
  rw [link, ht]
  clear ht
  unroll hk

/-- Composition with a pair of wires on the left. -/
theorem link_diag_left (φ : A ⟶ B) (ψ : B' ⟶ A') (g : S.sum B C' ⟶ S.sum C B') :
    I.link (S.map φ ψ) g = S.map φ (𝟙 C') ≫ g ≫ S.map (𝟙 C) ψ := by
  obtain ⟨k, hk, ht⟩ := I.tr_spec
    (S.plug A C' B' B ≫ S.map (S.map φ ψ) g ≫ S.unplug B A' C B')
  rw [link, ht]
  clear ht
  unroll hk

theorem link_diag_diag (φ : A ⟶ B) (ψ : B' ⟶ A') (φ' : B ⟶ C) (ψ' : C' ⟶ B') :
    I.link (S.map φ ψ) (S.map φ' ψ') = S.map (φ ≫ φ') (ψ' ≫ ψ) := by
  rw [link_diag_left, S.map_map, S.map_map, Category.id_comp, Category.comp_id]

theorem link_id_right (f : S.sum A B' ⟶ S.sum B A') : I.link f (𝟙 (S.sum B B')) = f := by
  rw [← S.map_id_id, link_diag_right, S.map_id_id, S.map_id_id, Category.id_comp,
    Category.comp_id]

theorem link_id_left (g : S.sum B C' ⟶ S.sum C B') : I.link (𝟙 (S.sum B B')) g = g := by
  rw [← S.map_id_id, link_diag_left, S.map_id_id, S.map_id_id, Category.id_comp,
    Category.comp_id]

/-- **Associativity of interaction** is vanishing for nested feedback. -/
theorem link_assoc (f : S.sum A B' ⟶ S.sum B A') (g : S.sum B C' ⟶ S.sum C B')
    (h : S.sum C D' ⟶ S.sum D C') : I.link (I.link f g) h = I.link f (I.link g h) := by
  rw [link, link, tr_map_right, tr_both, tr_tr,
    ← I.tr_conj (S.swapIso (S.sum C' C) (S.sum B' B))]
  rw [link, link, tr_map_left, tr_both, tr_tr]
  congr 1
  wires

/-- Two independent feedbacks are one feedback. -/
theorem map_tr_tr {X Y Z W U V : K} (f : S.sum X U ⟶ S.sum Y U) (g : S.sum Z V ⟶ S.sum W V) :
    S.map (I.tr U f) (I.tr V g) =
      I.tr (S.sum U V) (S.mid X Z U V ≫ S.map f g ≫ S.mid Y U W V) := by
  rw [tr_map_right, tr_map_left, tr_both, tr_tr]
  congr 1
  wires

/-- **The tensor is functorial.** -/
theorem link_tens (f : S.sum A C' ⟶ S.sum C A') (g : S.sum B D' ⟶ S.sum D B')
    (f' : S.sum C E' ⟶ S.sum E C') (g' : S.sum D F' ⟶ S.sum F D') :
    I.link (S.tens f g) (S.tens f' g') = S.tens (I.link f f') (I.link g g') := by
  symm
  rw [ChosenCoproducts.tens, link, link, map_tr_tr, tr_both]
  rw [link, ← I.tr_conj (S.midIso C' D' C D)]
  congr 1
  simp only [ChosenCoproducts.midIso]
  wires

end IterationOperator

end EffectiveDomainTheory
