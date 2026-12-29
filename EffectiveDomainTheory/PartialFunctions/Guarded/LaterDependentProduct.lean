import EffectiveDomainTheory.PartialFunctions.Slices.SliceAlgebras
import EffectiveDomainTheory.PartialFunctions.Guarded.InverseSlices

/-!
# The later diagram as a dependent product (§34.6)

An inverse diagram `A` over `X` is a family over `N × X` (`InverseDiagram.family`), with fibre
`A_{n,x}` at `(n, x)`. Let `s = succ × X : N × X → N × X` (`InverseDiagram.shiftMap`).

* `▷A = Π_s A` as families (`InverseDiagram.later_isDependentProduct`): an element of `▷A` at stage
  `n` is an element of `A` at the predecessor of `n`, wherever `n` has one. At stage zero there is
  no condition, so `(▷A)₀` is terminal, and `s* ▷A = A` since `s` is monic.
* `InverseDiagram.component_left` computes the component of an element of `▷A`, and
  `InverseDiagram.component_res` says that components commute with restriction.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open IndexedLogic InternalLogic Slice

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω : C} (ρ : SubobjectRepresentableBy Ω) [HasFiniteCoproducts C]
variable {S T X : C} {𝒩 : NumeralObject C}

namespace InverseDiagram

section Family

omit [HasFiniteCoproducts C]

/-- The family over `N × X` of the stages of a diagram. -/
abbrev family (A : InverseDiagram 𝒩 X) : Over (𝒩.N ⊗ X) := Over.mk (lift A.stage A.base)

/-- The map of families of a morphism of diagrams. -/
abbrev familyMap {A B : InverseDiagram 𝒩 X} (f : A ⟶ B) : family A ⟶ family B :=
  Over.homMk f.arrow (by
    change f.arrow ≫ lift B.stage B.base = lift A.stage A.base
    rw [comp_lift, f.stage, f.base])

variable (X 𝒩) in
/-- The shift `(n, x) ↦ (n + 1, x)` of the index. -/
abbrev shiftMap : 𝒩.N ⊗ X ⟶ 𝒩.N ⊗ X := 𝒩.succ ▷ X

instance mono_shiftMap : Mono (shiftMap X 𝒩) := ⟨fun f g h => by
  have h₁ := congrArg (· ≫ fst 𝒩.N X) h
  have h₂ := congrArg (· ≫ snd 𝒩.N X) h
  simp only [Category.assoc, whiskerRight_fst, whiskerRight_snd] at h₁ h₂
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ h₂
  rwa [← Category.assoc, ← Category.assoc, cancel_mono] at h₁⟩

variable {A : InverseDiagram 𝒩 X} {W : Over (𝒩.N ⊗ X)}

theorem family_stage (x : W ⟶ family A) : x.left ≫ A.stage = W.hom ≫ fst _ _ := by
  have h : x.left ≫ lift A.stage A.base = W.hom := Over.w x
  rw [← h, Category.assoc, lift_fst]

theorem family_base (x : W ⟶ family A) : x.left ≫ A.base = W.hom ≫ snd _ _ := by
  have h : x.left ≫ lift A.stage A.base = W.hom := Over.w x
  rw [← h, Category.assoc, lift_snd]

/-- An element of a diagram as an element of its family. -/
def toFamily (a : W.left ⟶ A.total) (hs : a ≫ A.stage = W.hom ≫ fst _ _)
    (hb : a ≫ A.base = W.hom ≫ snd _ _) : W ⟶ family A :=
  Over.homMk a (by
    change a ≫ lift A.stage A.base = W.hom
    rw [comp_lift, hs, hb, ← comp_lift, lift_fst_snd, Category.comp_id])

@[simp] theorem toFamily_left (a : W.left ⟶ A.total) (hs hb) :
    (toFamily (W := W) a hs hb).left = a := rfl

omit [Regular C] [MonoidalClosed C] in
theorem shift_stage (n : T ⟶ 𝒩.N ⊗ X) :
    (n ≫ shiftMap X 𝒩) ≫ fst _ _ = (n ≫ fst _ _) ≫ 𝒩.succ := by
  rw [Category.assoc, whiskerRight_fst, Category.assoc]

omit [Regular C] [MonoidalClosed C] in
theorem shift_base (n : T ⟶ 𝒩.N ⊗ X) : (n ≫ shiftMap X 𝒩) ≫ snd _ _ = n ≫ snd _ _ := by
  rw [Category.assoc, whiskerRight_snd]

/-- A stage of `W` which lies over a successor, as a stage over the predecessor. -/
def succElt (e : S ⟶ W.left) (k : S ⟶ 𝒩.N) (hk : e ≫ W.hom ≫ fst _ _ = k ≫ 𝒩.succ) :
    (push (shiftMap X 𝒩)).obj (Over.mk (lift k (e ≫ W.hom ≫ snd _ _))) ⟶ W :=
  Over.homMk e (by
    change e ≫ W.hom = lift k (e ≫ W.hom ≫ snd _ _) ≫ shiftMap X 𝒩
    rw [lift_whiskerRight, ← hk, ← comp_lift, ← comp_lift, lift_fst_snd, Category.comp_id])

omit [Regular C] [MonoidalClosed C] in
@[simp] theorem succElt_left (e : S ⟶ W.left) (k : S ⟶ 𝒩.N) (hk) :
    (succElt (W := W) e k hk).left = e := rfl

end Family

variable {A : InverseDiagram 𝒩 X}

section Component

/-- An element of `▷A` at a successor stage is an element of `A`. -/
theorem exists_component {V : Over (𝒩.N ⊗ X)}
    (x : (push (shiftMap X 𝒩)).obj V ⟶ family (later ρ A)) :
    ∃ a : V ⟶ family A, a.left ≫ laterSucc ρ A = x.left := by
  have hs : x.left ≫ (later ρ A).stage = (V.hom ≫ fst _ _) ≫ 𝒩.succ :=
    (family_stage x).trans (shift_stage V.hom)
  have hb : x.left ≫ (later ρ A).base = V.hom ≫ snd _ _ :=
    (family_base x).trans (shift_base V.hom)
  obtain ⟨a, ha, ha'⟩ := later_succ ρ hs
  refine ⟨toFamily a ha' ?_, ha.symm⟩
  rw [← laterSucc_base ρ a, ← ha]
  exact hb

variable (A) in
/-- The comparison `s* ▷A → A`. -/
def component : (reindex (shiftMap X 𝒩)).obj (family (later ρ A)) ⟶ family A :=
  (exists_component ρ (toS (𝟙 ((reindex (shiftMap X 𝒩)).obj (family (later ρ A)))))).choose

theorem component_spec : (component ρ A).left ≫ laterSucc ρ A =
    (toS (𝟙 ((reindex (shiftMap X 𝒩)).obj (family (later ρ A))))).left :=
  (exists_component ρ (toS (𝟙 ((reindex (shiftMap X 𝒩)).obj (family (later ρ A)))))).choose_spec

/-- The component of an element of `▷A` at stage `n + 1` is that element, in `A` at stage `n`. -/
theorem component_left {V : Over (𝒩.N ⊗ X)}
    (x : (push (shiftMap X 𝒩)).obj V ⟶ family (later ρ A)) :
    (value (component ρ A) x).left ≫ laterSucc ρ A = x.left := by
  have e : (push (shiftMap X 𝒩)).map (ofS x) ≫
      toS (𝟙 ((reindex (shiftMap X 𝒩)).obj (family (later ρ A)))) = x := by
    rw [toS_eq_map, toS_ofS]
  rw [value, Over.comp_left, Category.assoc, component_spec]
  exact congrArg CommaMorphism.left e

theorem component_ext {V : Over (𝒩.N ⊗ X)} {a b : V ⟶ family A}
    (h : a.left ≫ laterSucc ρ A = b.left ≫ laterSucc ρ A) : a = b :=
  Over.OverMorphism.ext ((cancel_mono (laterSucc ρ A)).mp h)

/-- **Components commute with restriction**: the restriction of `x ∈ (▷A)ₙ₊₁` to stage `m + 1` is
the restriction in `A` from stage `n` to stage `m`. -/
theorem component_res {V V₁ : Over (𝒩.N ⊗ X)} {c : V.left ⟶ V₁.left}
    {x : (push (shiftMap X 𝒩)).obj V₁ ⟶ family (later ρ A)}
    {y : (push (shiftMap X 𝒩)).obj V ⟶ family (later ρ A)}
    (h : (later ρ A).Res (c ≫ x.left) ((V.hom ≫ fst _ _) ≫ 𝒩.succ) y.left) :
    A.Res (c ≫ (value (component ρ A) x).left) (V.hom ≫ fst _ _)
      (value (component ρ A) y).left := by
  rw [← component_left ρ x, ← component_left ρ y, ← Category.assoc] at h
  obtain ⟨b, hb, hb'⟩ := later_res_succ ρ h
  rwa [(cancel_mono (laterSucc ρ A)).mp hb']

end Component

/-! ## The universal property -/

theorem family_later_ext {W : Over (𝒩.N ⊗ X)} {x y : W ⟶ family (later ρ A)}
    (h : ∀ ⦃V : Over (𝒩.N ⊗ X)⦄ (g : (push (shiftMap X 𝒩)).obj V ⟶ W),
      value (component ρ A) (g ≫ x) = value (component ρ A) (g ≫ y)) : x = y := by
  apply Over.OverMorphism.ext
  refine 𝒩.hom_ext_on ρ (W.hom ≫ fst _ _) (fun S e he => ?_) (fun S e k hk => ?_)
  · have hx : ∀ z : W ⟶ family (later ρ A),
        e ≫ z.left = (e ≫ W.hom ≫ snd _ _) ≫ laterZero ρ A := by
      intro z
      have k := later_zero ρ (A := A) (w := e ≫ z.left) (by
        rw [Category.assoc, family_stage z, he])
      rwa [Category.assoc e, family_base z] at k
    rw [hx, hx]
  · have k' := congrArg (fun z => z.left ≫ laterSucc ρ A) (h (succElt e k hk))
    rw [component_left, component_left] at k'
    exact k'

/-- The value of a family `h : s* W → A` at a stage of `W` lying over a successor. -/
def valueAt {W : Over (𝒩.N ⊗ X)} (h : (reindex (shiftMap X 𝒩)).obj W ⟶ family A) (e : S ⟶ W.left)
    (k : S ⟶ 𝒩.N) (hk : e ≫ W.hom ≫ fst _ _ = k ≫ 𝒩.succ) : S ⟶ A.total :=
  (ofS (succElt e k hk) ≫ h).left

omit [HasFiniteCoproducts C] in
theorem valueAt_congr {W : Over (𝒩.N ⊗ X)} (h : (reindex (shiftMap X 𝒩)).obj W ⟶ family A)
    {e e' : S ⟶ W.left} {k k' : S ⟶ 𝒩.N} (he : e = e') (hk hk') :
    valueAt h e k hk = valueAt h e' k' hk' := by
  subst he
  obtain rfl : k = k' := (cancel_mono 𝒩.succ).mp (hk.symm.trans hk')
  rfl

omit [HasFiniteCoproducts C] in
theorem valueAt_comp {W : Over (𝒩.N ⊗ X)} (h : (reindex (shiftMap X 𝒩)).obj W ⟶ family A)
    (e : S ⟶ W.left) (k : S ⟶ 𝒩.N) (hk) (d : T ⟶ S) (k' : T ⟶ 𝒩.N) (hk') :
    valueAt h (d ≫ e) k' hk' = d ≫ valueAt h e k hk := by
  obtain rfl : k' = d ≫ k := (cancel_mono 𝒩.succ).mp (by
    rw [← hk', Category.assoc, hk, Category.assoc])
  let t : Over.mk (lift (d ≫ k) ((d ≫ e) ≫ W.hom ≫ snd _ _)) ⟶
      Over.mk (lift k (e ≫ W.hom ≫ snd _ _)) := Over.homMk d (by
    change d ≫ lift k (e ≫ W.hom ≫ snd _ _) = lift (d ≫ k) ((d ≫ e) ≫ W.hom ≫ snd _ _)
    rw [comp_lift, Category.assoc])
  have e₁ : (push (shiftMap X 𝒩)).map t ≫ succElt e k hk = succElt (d ≫ e) (d ≫ k) hk' :=
    Over.OverMorphism.ext rfl
  have e₂ : ofS (succElt (d ≫ e) (d ≫ k) hk') = t ≫ ofS (succElt e k hk) := by
    rw [← e₁, ofS_comp]
  exact (congrArg (fun z => (z ≫ h).left) e₂).trans (Category.assoc _ _ _)

theorem exists_family_later {W : Over (𝒩.N ⊗ X)}
    (h : (reindex (shiftMap X 𝒩)).obj W ⟶ family A) : ∃ x : W ⟶ family (later ρ A),
      (reindex (shiftMap X 𝒩)).map x ≫ component ρ A = h := by
  obtain ⟨w, h₁, h₂⟩ := (𝒩.isDisjointUnion ρ).exists_cases (D := (later ρ A).total)
    (W.hom ≫ fst _ _)
    (P₁ := fun S e b => b = (e ≫ W.hom ≫ snd _ _) ≫ laterZero ρ A)
    (P₂ := fun S e b => ∀ ⦃S' : C⦄ (d : S' ⟶ S) (k : S' ⟶ 𝒩.N)
      (hk : (d ≫ e) ≫ W.hom ≫ fst _ _ = k ≫ 𝒩.succ),
        d ≫ b = valueAt h (d ≫ e) k hk ≫ laterSucc ρ A)
    (fun S S' e d b hb => by rw [hb]; simp only [Category.assoc])
    (fun S S' e d b hb S'' d' k hk => by
      have hk' : ((d' ≫ d) ≫ e) ≫ W.hom ≫ fst _ _ = k ≫ 𝒩.succ := by
        rw [Category.assoc d' d e]; exact hk
      rw [← Category.assoc, hb (d' ≫ d) k hk',
        valueAt_congr h (Category.assoc d' d e) hk' hk])
    (fun S e _ _ => ⟨_, rfl⟩)
    (fun S e k hk => ⟨valueAt h e k hk ≫ laterSucc ρ A, fun S' d k' hk' => by
      rw [valueAt_comp h e k hk d k' hk', Category.assoc]⟩)
  have hw₁ : ∀ ⦃S : C⦄ (e : S ⟶ W.left), e ≫ W.hom ≫ fst _ _ = 𝒩.zeroAt S →
      e ≫ w = (e ≫ W.hom ≫ snd _ _) ≫ laterZero ρ A := fun S e he => h₁ e (toUnit S) he
  have hw₂ : ∀ ⦃S : C⦄ (e : S ⟶ W.left) (k : S ⟶ 𝒩.N)
      (hk : e ≫ W.hom ≫ fst _ _ = k ≫ 𝒩.succ),
        e ≫ w = valueAt h e k hk ≫ laterSucc ρ A := fun S e k hk => by
    have hk' : (𝟙 S ≫ e) ≫ W.hom ≫ fst _ _ = k ≫ 𝒩.succ := by rw [Category.id_comp]; exact hk
    have q := h₂ e k hk (𝟙 S) k hk'
    rwa [Category.id_comp, valueAt_congr h (Category.id_comp e) hk' hk] at q
  have hs : w ≫ (later ρ A).stage = W.hom ≫ fst _ _ := by
    refine 𝒩.hom_ext_on ρ (W.hom ≫ fst _ _) (fun S e he => ?_) (fun S e k hk => ?_)
    · rw [← Category.assoc, hw₁ e he, laterZero_stage, he]
    · rw [← Category.assoc, hw₂ e k hk, laterSucc_stage, hk]
      refine congrArg (· ≫ 𝒩.succ) ((family_stage (ofS (succElt e k hk) ≫ h)).trans ?_)
      exact lift_fst _ _
  have hb : w ≫ (later ρ A).base = W.hom ≫ snd _ _ := by
    refine 𝒩.hom_ext_on ρ (W.hom ≫ fst _ _) (fun S e he => ?_) (fun S e k hk => ?_)
    · rw [← Category.assoc, hw₁ e he, laterZero_base]
    · rw [← Category.assoc, hw₂ e k hk, laterSucc_base]
      exact (family_base (ofS (succElt e k hk) ≫ h)).trans (lift_snd _ _)
  refine ⟨toFamily w hs hb, component_ext ρ ?_⟩
  have e₁ := component_left ρ (toS ((reindex (shiftMap X 𝒩)).map (toFamily w hs hb)))
  rw [value_toS] at e₁
  have e₂ : toS ((reindex (shiftMap X 𝒩)).map (toFamily w hs hb)) =
      toS (𝟙 ((reindex (shiftMap X 𝒩)).obj W)) ≫ toFamily w hs hb := by
    rw [← toS_comp_map, Category.id_comp]
  rw [e₁, e₂]
  have hc : pullback.fst W.hom (shiftMap X 𝒩) ≫ W.hom ≫ fst _ _ =
      (pullback.snd W.hom (shiftMap X 𝒩) ≫ fst _ _) ≫ 𝒩.succ := by
    rw [← Category.assoc, pullback.condition, shift_stage]
  have e₃ := hw₂ (pullback.fst W.hom (shiftMap X 𝒩)) _ hc
  have e₄ : (ofS (succElt (pullback.fst W.hom (shiftMap X 𝒩)) _ hc)).left = 𝟙 _ := by
    apply pullback.hom_ext
    · refine (pullback.lift_fst _ _ _).trans ?_
      rw [Category.id_comp]
      rfl
    · refine (pullback.lift_snd _ _ _).trans ?_
      rw [Category.id_comp]
      change lift _ _ = _
      rw [← Category.assoc (pullback.fst _ _), pullback.condition, shift_base, ← comp_lift,
        lift_fst_snd, Category.comp_id]
  have e₅ : valueAt h (pullback.fst W.hom (shiftMap X 𝒩)) _ hc = h.left :=
    (congrArg (· ≫ h.left) e₄).trans (Category.id_comp _)
  rw [e₅] at e₃
  rw [← e₃]
  change (𝟙 _ ≫ pullback.fst W.hom (shiftMap X 𝒩)) ≫ w = _
  rw [Category.id_comp]

variable (A) in
/-- **`▷A` is the dependent product of `A` along the shift `(n, x) ↦ (n + 1, x)`.** -/
theorem later_isDependentProduct : IsDependentProduct (component ρ A) where
  ex _ h := exists_family_later ρ h
  uniq W x y h := family_later_ext ρ fun V g => by
    rw [value_map, value_map, h]

end InverseDiagram

end EffectiveDomainTheory
