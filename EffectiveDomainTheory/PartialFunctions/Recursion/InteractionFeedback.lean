import EffectiveDomainTheory.PartialFunctions.Recursion.InteractionComposition

/-!
# Duals and feedback for interactions (§34.8)

The equations behind Corollary 34.27, on the arrows `A⁺ + B⁻ → B⁺ + A⁻` of a category `K` with
finite coproducts and an iteration operator.

* `ChosenCoproducts.coev` and `ChosenCoproducts.ev` are **the identity wires with the indicated
  polarities**; their triangle equations (`link_coev_ev`, `link_ev_coev`) are yanking.
* `IterationOperator.loop` is feedback of an interaction through `(U⁺, U⁻)`: the trace of `K` over
  `U⁺ + U⁻`. It satisfies the trace equations for `link` and `tens`, and it is the canonical trace
  given by the duals (`loop_eq_canonical`).
* On positive interfaces it is the trace of `K` (`loop_positive`).
-/

universe v u

namespace EffectiveDomainTheory

open CategoryTheory

/-- Equality of wirings behind a common prefix. -/
macro "wire_close" : tactic => `(tactic|
  ((repeat refine congrArg (CategoryStruct.comp _) ?_) <;> wires))

/-- Evaluation of a feedback loop which every wire leaves after finitely many turns, with the
wirings behind opaque arrows compared on their summands. -/
macro "unroll_close" h:ident : tactic => `(tactic| (unroll $h <;> wire_close))

namespace ChosenCoproducts

variable {K : Type u} [Category.{v} K] (S : ChosenCoproducts K)

/-- The coevaluation `0 → A ⊗ A*`: the identity wires of `A⁺` and `A⁻`. -/
def coev (A A' : K) : S.sum S.zero (S.sum A' A) ⟶ S.sum (S.sum A A') S.zero :=
  S.desc (S.fromZero _) ((S.swapIso A' A).hom ≫ S.inl _ _)

/-- The evaluation `A* ⊗ A → 0`: the identity wires of `A⁺` and `A⁻`. -/
def ev (A A' : K) : S.sum (S.sum A' A) S.zero ⟶ S.sum S.zero (S.sum A A') :=
  S.desc ((S.swapIso A' A).hom ≫ S.inr _ _) (S.fromZero _)

end ChosenCoproducts

namespace IterationOperator

variable {K : Type u} [Category.{v} K] {S : ChosenCoproducts K} (I : IterationOperator S)
variable {A A' B B' C C' D D' E E' F F' X X' Y Y' Z Z' U U' V V' : K}

/-- The value of a trace, from the fixed-point equation of its loop. -/
theorem tr_eq_of (f : S.sum X U ⟶ S.sum Y U) (r : X ⟶ Y)
    (h : ∀ k : U ⟶ Y, k = S.inr X U ≫ f ≫ S.desc (𝟙 Y) k →
      S.inl X U ≫ f ≫ S.desc (𝟙 Y) k = r) : I.tr U f = r := by
  obtain ⟨k, hk, ht⟩ := I.tr_spec f
  rw [ht, h k hk]

/-- Vanishing, for feedback through a sum. -/
theorem tr_sum (f : S.sum X (S.sum U V) ⟶ S.sum Y (S.sum U V)) : I.tr (S.sum U V) f =
    I.tr U (I.tr V ((S.assocIso X U V).hom ≫ f ≫ (S.assocIso Y U V).inv)) := by
  rw [tr_tr]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]

/-! ## Coherence -/

theorem link_assoc_natural (f : S.sum A D' ⟶ S.sum D A') (g : S.sum B E' ⟶ S.sum E B')
    (h : S.sum C F' ⟶ S.sum F C') :
    I.link (S.tens (S.tens f g) h) (S.map (S.assocIso D E F).hom (S.assocIso D' E' F').inv) =
      I.link (S.map (S.assocIso A B C).hom (S.assocIso A' B' C').inv)
        (S.tens f (S.tens g h)) := by
  rw [link_diag_right, link_diag_left]
  wires

theorem link_left_natural (f : S.sum A B' ⟶ S.sum B A') :
    I.link (S.tens (𝟙 (S.sum S.zero S.zero)) f) (S.map (S.leftIso B).hom (S.leftIso B').inv) =
      I.link (S.map (S.leftIso A).hom (S.leftIso A').inv) f := by
  rw [link_diag_right, link_diag_left]
  wires

theorem link_right_natural (f : S.sum A B' ⟶ S.sum B A') :
    I.link (S.tens f (𝟙 (S.sum S.zero S.zero))) (S.map (S.rightIso B).hom (S.rightIso B').inv) =
      I.link (S.map (S.rightIso A).hom (S.rightIso A').inv) f := by
  rw [link_diag_right, link_diag_left]
  wires

theorem link_pentagon (A A' B B' C C' D D' : K) :
    I.link (S.tens (S.map (S.assocIso A B C).hom (S.assocIso A' B' C').inv) (𝟙 (S.sum D D')))
      (I.link (S.map (S.assocIso A (S.sum B C) D).hom (S.assocIso A' (S.sum B' C') D').inv)
        (S.tens (𝟙 (S.sum A A'))
          (S.map (S.assocIso B C D).hom (S.assocIso B' C' D').inv))) =
      I.link (S.map (S.assocIso (S.sum A B) C D).hom (S.assocIso (S.sum A' B') C' D').inv)
        (S.map (S.assocIso A B (S.sum C D)).hom (S.assocIso A' B' (S.sum C' D')).inv) := by
  rw [S.tens_map_id, S.tens_id_map, link_diag_diag, link_diag_diag, link_diag_diag]
  wires

theorem link_triangle (A A' B B' : K) :
    I.link (S.map (S.assocIso A S.zero B).hom (S.assocIso A' S.zero B').inv)
        (S.tens (𝟙 (S.sum A A')) (S.map (S.leftIso B).hom (S.leftIso B').inv)) =
      S.tens (S.map (S.rightIso A).hom (S.rightIso A').inv) (𝟙 (S.sum B B')) := by
  rw [S.tens_map_id, S.tens_id_map, link_diag_diag]
  wires

theorem link_swap_natural (f : S.sum A C' ⟶ S.sum C A') (g : S.sum B D' ⟶ S.sum D B') :
    I.link (S.tens f g) (S.map (S.swapIso C D).hom (S.swapIso D' C').hom) =
      I.link (S.map (S.swapIso A B).hom (S.swapIso B' A').hom) (S.tens g f) := by
  rw [link_diag_right, link_diag_left]
  wires

theorem link_hexagon (A A' B B' C C' : K) :
    I.link (S.map (S.assocIso A B C).hom (S.assocIso A' B' C').inv)
      (I.link (S.map (S.swapIso A (S.sum B C)).hom (S.swapIso (S.sum B' C') A').hom)
        (S.map (S.assocIso B C A).hom (S.assocIso B' C' A').inv)) =
      I.link (S.tens (S.map (S.swapIso A B).hom (S.swapIso B' A').hom) (𝟙 (S.sum C C')))
        (I.link (S.map (S.assocIso B A C).hom (S.assocIso B' A' C').inv)
          (S.tens (𝟙 (S.sum B B')) (S.map (S.swapIso A C).hom (S.swapIso C' A').hom))) := by
  rw [S.tens_map_id, S.tens_id_map, link_diag_diag, link_diag_diag, link_diag_diag, link_diag_diag]
  wires

theorem link_hexagon' (A A' B B' C C' : K) :
    I.link (S.map (S.assocIso A B C).inv (S.assocIso A' B' C').hom)
      (I.link (S.map (S.swapIso (S.sum A B) C).hom (S.swapIso C' (S.sum A' B')).hom)
        (S.map (S.assocIso C A B).inv (S.assocIso C' A' B').hom)) =
      I.link (S.tens (𝟙 (S.sum A A')) (S.map (S.swapIso B C).hom (S.swapIso C' B').hom))
        (I.link (S.map (S.assocIso A C B).inv (S.assocIso A' C' B').hom)
          (S.tens (S.map (S.swapIso A C).hom (S.swapIso C' A').hom) (𝟙 (S.sum B B')))) := by
  rw [S.tens_map_id, S.tens_id_map, link_diag_diag, link_diag_diag, link_diag_diag, link_diag_diag]
  wires

/-! ## Duals -/

/-- **The triangle equation for `A*`** is yanking. -/
theorem link_coev_ev (A A' : K) : I.link (S.tens (𝟙 (S.sum A' A)) (S.coev A A'))
      (I.link (S.map (S.assocIso A' A A').inv (S.assocIso A A' A).hom)
        (S.tens (S.ev A A') (𝟙 (S.sum A' A)))) =
    I.link (S.map (S.rightIso A').hom (S.rightIso A).inv)
      (S.map (S.leftIso A').inv (S.leftIso A).hom) := by
  rw [link_diag_diag, link_diag_left]
  refine I.tr_eq_of _ _ fun k hk => ?_
  simp only [ChosenCoproducts.ev, ChosenCoproducts.coev] at hk ⊢
  unroll hk

/-- **The triangle equation for `A`** is yanking. -/
theorem link_ev_coev (A A' : K) : I.link (S.tens (S.coev A A') (𝟙 (S.sum A A')))
      (I.link (S.map (S.assocIso A A' A).hom (S.assocIso A' A A').inv)
        (S.tens (𝟙 (S.sum A A')) (S.ev A A'))) =
    I.link (S.map (S.leftIso A).hom (S.leftIso A').inv)
      (S.map (S.rightIso A).inv (S.rightIso A').hom) := by
  rw [link_diag_diag, link_diag_left]
  refine I.tr_eq_of _ _ fun k hk => ?_
  simp only [ChosenCoproducts.ev, ChosenCoproducts.coev] at hk ⊢
  unroll hk

/-! ## Composition with a tensor: the unaffected wires leave the loop -/

/-- `(g ⊗ id_U) ≫ f` feeds back only through the interface of `g`. -/
theorem link_tens_id_left (g : S.sum A X' ⟶ S.sum X A') (U U' : K)
    (f : S.sum (S.sum X U) B' ⟶ S.sum B (S.sum X' U')) :
    I.link (S.tens g (𝟙 (S.sum U U'))) f = I.tr (S.sum X' X)
      (S.desc (S.desc (S.desc (S.inl _ _ ≫ S.inl _ _) (S.inr _ _ ≫ S.inl _ _ ≫ S.inr _ _))
          (S.inr _ _ ≫ S.inr _ _))
          (S.desc (S.inr _ _ ≫ S.inl _ _) (S.inl _ _ ≫ S.inl _ _ ≫ S.inr _ _)) ≫
        S.map g f ≫ S.desc (S.desc (S.inr _ _ ≫ S.inr _ _) (S.inl _ _ ≫ S.inr _ _ ≫ S.inl _ _))
          (S.desc (S.inl _ _ ≫ S.inl _ _)
            (S.desc (S.inl _ _ ≫ S.inr _ _) (S.inr _ _ ≫ S.inr _ _ ≫ S.inl _ _)))) := by
  rw [link, ← I.tr_conj (S.midIso X' U' X U), tr_sum]
  refine congrArg (I.tr _) (I.tr_eq_of _ _ fun k hk => ?_)
  simp only [ChosenCoproducts.midIso] at hk ⊢
  unroll_close hk

/-- `(id_X ⊗ g) ≫ f` feeds back only through the interface of `g`. -/
theorem link_id_tens_left (X X' : K) (g : S.sum A U' ⟶ S.sum U A')
    (f : S.sum (S.sum X U) B' ⟶ S.sum B (S.sum X' U')) :
    I.link (S.tens (𝟙 (S.sum X X')) g) f = I.tr (S.sum U' U)
      (S.desc (S.desc (S.desc (S.inl _ _ ≫ S.inl _ _ ≫ S.inr _ _) (S.inl _ _ ≫ S.inl _ _))
          (S.inr _ _ ≫ S.inr _ _))
          (S.desc (S.inr _ _ ≫ S.inl _ _) (S.inr _ _ ≫ S.inl _ _ ≫ S.inr _ _)) ≫
        S.map g f ≫ S.desc (S.desc (S.inr _ _ ≫ S.inr _ _) (S.inr _ _ ≫ S.inr _ _ ≫ S.inl _ _))
          (S.desc (S.inl _ _ ≫ S.inl _ _)
            (S.desc (S.inl _ _ ≫ S.inr _ _ ≫ S.inl _ _) (S.inl _ _ ≫ S.inr _ _)))) := by
  rw [link, ← I.tr_conj (S.midIso X' U' X U ≪≫ S.swapIso _ _), tr_sum]
  refine congrArg (I.tr _) (I.tr_eq_of _ _ fun k hk => ?_)
  simp only [ChosenCoproducts.midIso, Iso.trans_hom, Iso.trans_inv] at hk ⊢
  unroll_close hk

/-- `f ≫ (h ⊗ id_U)` feeds back only through the interface of `h`. -/
theorem link_tens_id_right (f : S.sum A (S.sum Y' U') ⟶ S.sum (S.sum Y U) A')
    (h : S.sum Y B' ⟶ S.sum B Y') :
    I.link f (S.tens h (𝟙 (S.sum U U'))) = I.tr (S.sum Y' Y)
      (S.desc (S.desc (S.inl _ _ ≫ S.inl _ _)
          (S.desc (S.inr _ _ ≫ S.inr _ _) (S.inr _ _ ≫ S.inr _ _ ≫ S.inl _ _)))
          (S.desc (S.inl _ _ ≫ S.inr _ _ ≫ S.inl _ _) (S.inl _ _ ≫ S.inr _ _)) ≫
        S.map f h ≫ S.desc (S.desc (S.desc (S.inr _ _ ≫ S.inr _ _)
            (S.inr _ _ ≫ S.inl _ _ ≫ S.inl _ _)) (S.inr _ _ ≫ S.inl _ _))
          (S.desc (S.inl _ _ ≫ S.inl _ _ ≫ S.inl _ _) (S.inl _ _ ≫ S.inr _ _))) := by
  rw [link, ← I.tr_conj (S.midIso Y' U' Y U), tr_sum]
  refine congrArg (I.tr _) (I.tr_eq_of _ _ fun k hk => ?_)
  simp only [ChosenCoproducts.midIso] at hk ⊢
  unroll_close hk

/-- `f ≫ (id_Y ⊗ h)` feeds back only through the interface of `h`. -/
theorem link_id_tens_right (f : S.sum A (S.sum Y' U') ⟶ S.sum (S.sum Y U) A')
    (h : S.sum U B' ⟶ S.sum B U') :
    I.link f (S.tens (𝟙 (S.sum Y Y')) h) = I.tr (S.sum U' U)
      (S.desc (S.desc (S.inl _ _ ≫ S.inl _ _)
          (S.desc (S.inl _ _ ≫ S.inr _ _ ≫ S.inl _ _) (S.inr _ _ ≫ S.inr _ _)))
          (S.desc (S.inr _ _ ≫ S.inr _ _ ≫ S.inl _ _) (S.inl _ _ ≫ S.inr _ _)) ≫
        S.map f h ≫ S.desc (S.desc (S.desc (S.inl _ _ ≫ S.inl _ _ ≫ S.inl _ _)
            (S.inr _ _ ≫ S.inr _ _)) (S.inr _ _ ≫ S.inl _ _))
          (S.desc (S.inr _ _ ≫ S.inl _ _ ≫ S.inl _ _) (S.inl _ _ ≫ S.inr _ _))) := by
  rw [link, ← I.tr_conj (S.midIso Y' U' Y U ≪≫ S.swapIso _ _), tr_sum]
  refine congrArg (I.tr _) (I.tr_eq_of _ _ fun k hk => ?_)
  simp only [ChosenCoproducts.midIso, Iso.trans_hom, Iso.trans_inv] at hk ⊢
  unroll_close hk

/-! ## Feedback of an interaction -/

/-- **Feedback of an interaction** `(X⁺, X⁻) ⊗ (U⁺, U⁻) → (Y⁺, Y⁻) ⊗ (U⁺, U⁻)`: the trace of `K`
over `U⁺ + U⁻`. -/
def loop (U U' : K)
    (f : S.sum (S.sum X U) (S.sum Y' U') ⟶ S.sum (S.sum Y U) (S.sum X' U')) :
    S.sum X Y' ⟶ S.sum Y X' :=
  I.tr (S.sum U U') (S.mid X Y' U U' ≫ f ≫ S.mid Y U X' U')

theorem loop_tighten_left (g : S.sum Z X' ⟶ S.sum X Z')
    (f : S.sum (S.sum X U) (S.sum Y' U') ⟶ S.sum (S.sum Y U) (S.sum X' U')) :
    I.loop U U' (I.link (S.tens g (𝟙 (S.sum U U'))) f) = I.link g (I.loop U U' f) := by
  rw [link_tens_id_left, loop, tr_both, tr_tr,
    ← I.tr_conj (S.swapIso (S.sum U U') (S.sum X' X))]
  rw [link, loop, tr_map_left, tr_both, tr_tr]
  congr 1
  wires

theorem loop_tighten_right
    (f : S.sum (S.sum X U) (S.sum Y' U') ⟶ S.sum (S.sum Y U) (S.sum X' U'))
    (h : S.sum Y Z' ⟶ S.sum Z Y') :
    I.loop U U' (I.link f (S.tens h (𝟙 (S.sum U U')))) = I.link (I.loop U U' f) h := by
  rw [link_tens_id_right, loop, tr_both, tr_tr,
    ← I.tr_conj (S.swapIso (S.sum U U') (S.sum Y' Y))]
  rw [link, loop, tr_map_right, tr_both, tr_tr]
  congr 1
  wires

theorem loop_slide (f : S.sum (S.sum X U) (S.sum Y' V') ⟶ S.sum (S.sum Y V) (S.sum X' U'))
    (g : S.sum V U' ⟶ S.sum U V') :
    I.loop U U' (I.link f (S.tens (𝟙 (S.sum Y Y')) g)) =
      I.loop V V' (I.link (S.tens (𝟙 (S.sum X X')) g) f) := by
  rw [link_id_tens_right, loop, tr_both, tr_tr, ← I.tr_conj (S.swapIso (S.sum U U') (S.sum V' V) ≪≫
    ⟨S.map (S.swapIso V' V).hom (S.swapIso U U').hom,
      S.map (S.swapIso V V').hom (S.swapIso U' U).hom, by wires, by wires⟩)]
  rw [link_id_tens_left, loop, tr_both, tr_tr]
  congr 1
  simp only [Iso.trans_hom, Iso.trans_inv]
  wires

theorem loop_unit (f : S.sum (S.sum X S.zero) (S.sum Y' S.zero) ⟶
      S.sum (S.sum Y S.zero) (S.sum X' S.zero)) : I.loop S.zero S.zero f =
    I.link (S.map (S.rightIso X).inv (S.rightIso X').hom)
      (I.link f (S.map (S.rightIso Y).hom (S.rightIso Y').inv)) := by
  rw [link_diag_right, link_diag_left, loop]
  refine I.tr_eq_of _ _ fun k hk => ?_
  clear hk
  wires

theorem loop_tensor (f : S.sum (S.sum (S.sum X U) V) (S.sum (S.sum Y' U') V') ⟶
      S.sum (S.sum (S.sum Y U) V) (S.sum (S.sum X' U') V')) :
    I.loop (S.sum U V) (S.sum U' V')
      (I.link (S.map (S.assocIso X U V).inv (S.assocIso X' U' V').hom)
        (I.link f (S.map (S.assocIso Y U V).hom (S.assocIso Y' U' V').inv))) =
      I.loop U U' (I.loop V V' f) := by
  rw [link_diag_right, link_diag_left, loop, ← I.tr_conj (S.midIso U V U' V')]
  rw [loop, loop, tr_both, tr_tr]
  congr 1
  simp only [ChosenCoproducts.midIso]
  wires

theorem loop_superpose (Z Z' : K)
    (f : S.sum (S.sum X U) (S.sum Y' U') ⟶ S.sum (S.sum Y U) (S.sum X' U')) :
    I.loop U U' (I.link (S.map (S.assocIso Z X U).hom (S.assocIso Z' X' U').inv)
      (I.link (S.tens (𝟙 (S.sum Z Z')) f)
        (S.map (S.assocIso Z Y U).inv (S.assocIso Z' Y' U').hom))) =
      S.tens (𝟙 (S.sum Z Z')) (I.loop U U' f) := by
  rw [link_diag_right, link_diag_left, loop, loop]
  conv_rhs => rw [ChosenCoproducts.tens, tr_map_left, tr_both]
  congr 1
  wires

theorem loop_yank (U U' : K) :
    I.loop U U' (S.map (S.swapIso U U).hom (S.swapIso U' U').hom) = 𝟙 (S.sum U U') := by
  refine I.tr_eq_of _ _ fun k hk => ?_
  unroll hk

/-- **On positive interfaces, feedback of interactions is the trace of `K`.** -/
theorem loop_positive (f : S.sum X U ⟶ S.sum Y U) :
    I.loop U S.zero (I.link (S.map (𝟙 (S.sum X U)) (S.leftIso S.zero).inv)
      (I.link (S.map f (𝟙 S.zero)) (S.map (𝟙 (S.sum Y U)) (S.leftIso S.zero).hom))) =
      S.map (I.tr U f) (𝟙 S.zero) := by
  rw [link_diag_diag, link_diag_diag, tr_map_right, ← I.tr_conj (S.rightIso U).symm, loop]
  congr 1
  simp only [Iso.symm_hom, Iso.symm_inv]
  wires

/-! ## The canonical trace -/

/-- `X → (X ⊗ U) ⊗ U*`. -/
theorem link_coev_assoc (X X' U U' : K) :
    I.link (S.map (S.rightIso X).inv (S.rightIso X').hom)
      (I.link (S.tens (𝟙 (S.sum X X')) (S.coev U U'))
        (S.map (S.assocIso X U U').inv (S.assocIso X' U' U).hom)) =
      S.desc (S.inl _ _ ≫ S.inl _ _ ≫ S.inl _ _)
        (S.desc (S.desc (S.inr _ _) (S.inr _ _ ≫ S.inl _ _))
          (S.inr _ _ ≫ S.inl _ _ ≫ S.inl _ _)) := by
  rw [link_diag_right, link_diag_left, ChosenCoproducts.coev]
  wires

/-- `(Y ⊗ U) ⊗ U* → Y`. -/
theorem link_assoc_ev (Y Y' U U' : K) :
    I.link (S.map (S.assocIso Y U U').hom (S.assocIso Y' U' U).inv)
      (I.link (S.tens (𝟙 (S.sum Y Y')) (S.map (S.swapIso U U').hom (S.swapIso U U').hom))
        (I.link (S.tens (𝟙 (S.sum Y Y')) (S.ev U U'))
          (S.map (S.rightIso Y).hom (S.rightIso Y').inv))) =
      S.desc (S.desc (S.desc (S.inl _ _) (S.inr _ _ ≫ S.inr _ _))
          (S.inr _ _ ≫ S.inl _ _ ≫ S.inr _ _))
        (S.inl _ _ ≫ S.inl _ _ ≫ S.inr _ _) := by
  rw [S.tens_id_map, link_diag_right, link_diag_left, link_diag_left, ChosenCoproducts.ev]
  wires

/-- `(f ⊗ id_{U*}) ≫ ((Y ⊗ U) ⊗ U* → Y)`. -/
theorem link_tens_ev
    (f : S.sum (S.sum X U) (S.sum Y' U') ⟶ S.sum (S.sum Y U) (S.sum X' U')) :
    I.link (S.tens f (𝟙 (S.sum U' U)))
      (S.desc (S.desc (S.desc (S.inl _ _) (S.inr _ _ ≫ S.inr _ _))
          (S.inr _ _ ≫ S.inl _ _ ≫ S.inr _ _))
        (S.inl _ _ ≫ S.inl _ _ ≫ S.inr _ _)) =
      S.desc (S.desc (S.inl _ _) (S.inr _ _ ≫ S.inr _ _)) (S.inl _ _ ≫ S.inr _ _) ≫ f ≫
        S.desc (S.desc (S.inl _ _) (S.inr _ _ ≫ S.inr _ _)) (S.inl _ _ ≫ S.inr _ _) := by
  refine I.tr_eq_of _ _ fun k hk => ?_
  unroll_close hk

/-- The interfaces of `(X ⊗ U) ⊗ U*` consist of those of `U` and of wires. -/
def canonicalIso (S : ChosenCoproducts K) (X X' U U' : K) :
    S.sum (S.sum (S.sum X' U') U) (S.sum (S.sum X U) U') ≅
      S.sum (S.sum U U') (S.sum (S.sum (S.sum X' U') U) X) where
  hom := S.desc (S.inl _ _ ≫ S.inr _ _)
    (S.desc (S.desc (S.inr _ _ ≫ S.inr _ _) (S.inl _ _ ≫ S.inl _ _)) (S.inr _ _ ≫ S.inl _ _))
  inv := S.desc (S.desc (S.inr _ _ ≫ S.inl _ _ ≫ S.inr _ _) (S.inr _ _ ≫ S.inr _ _))
    (S.desc (S.inl _ _) (S.inl _ _ ≫ S.inl _ _ ≫ S.inr _ _))
  hom_inv_id := by wires
  inv_hom_id := by wires

/-- The remaining feedback goes around `U` exactly as the trace does. -/
theorem link_coev_loop
    (f : S.sum (S.sum X U) (S.sum Y' U') ⟶ S.sum (S.sum Y U) (S.sum X' U')) :
    I.link (S.desc (S.inl _ _ ≫ S.inl _ _ ≫ S.inl _ _)
        (S.desc (S.desc (S.inr _ _) (S.inr _ _ ≫ S.inl _ _))
          (S.inr _ _ ≫ S.inl _ _ ≫ S.inl _ _)))
      (S.desc (S.desc (S.inl _ _) (S.inr _ _ ≫ S.inr _ _)) (S.inl _ _ ≫ S.inr _ _) ≫ f ≫
        S.desc (S.desc (S.inl _ _) (S.inr _ _ ≫ S.inr _ _)) (S.inl _ _ ≫ S.inr _ _)) =
      I.loop U U' f := by
  rw [link, ← I.tr_conj (canonicalIso S X X' U U'), tr_sum, loop]
  refine congrArg (I.tr _) (I.tr_eq_of _ _ fun k hk => ?_)
  simp only [canonicalIso] at hk ⊢
  unroll_close hk

/-- **Feedback is the canonical trace of the duals**:
`X → X ⊗ (U ⊗ U*) → (X ⊗ U) ⊗ U* → (Y ⊗ U) ⊗ U* → Y ⊗ (U ⊗ U*) → Y ⊗ (U* ⊗ U) → Y`. -/
theorem loop_eq_canonical
    (f : S.sum (S.sum X U) (S.sum Y' U') ⟶ S.sum (S.sum Y U) (S.sum X' U')) : I.loop U U' f =
    I.link (S.map (S.rightIso X).inv (S.rightIso X').hom)
      (I.link (S.tens (𝟙 (S.sum X X')) (S.coev U U'))
        (I.link (S.map (S.assocIso X U U').inv (S.assocIso X' U' U).hom)
          (I.link (S.tens f (𝟙 (S.sum U' U)))
            (I.link (S.map (S.assocIso Y U U').hom (S.assocIso Y' U' U).inv)
              (I.link (S.tens (𝟙 (S.sum Y Y')) (S.map (S.swapIso U U').hom (S.swapIso U U').hom))
                (I.link (S.tens (𝟙 (S.sum Y Y')) (S.ev U U'))
                  (S.map (S.rightIso Y).hom (S.rightIso Y').inv))))))) := by
  rw [link_assoc_ev, link_tens_ev, ← I.link_assoc (S.tens (𝟙 (S.sum X X')) (S.coev U U')),
    ← I.link_assoc (S.map (S.rightIso X).inv (S.rightIso X').hom), link_coev_assoc,
    link_coev_loop]

end IterationOperator

end EffectiveDomainTheory
