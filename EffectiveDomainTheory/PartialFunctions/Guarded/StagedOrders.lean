import EffectiveDomainTheory.PartialFunctions.Guarded.InverseClassifier
import EffectiveDomainTheory.PartialFunctions.Guarded.StagedAlgebras

/-!
# Diagrams of internal posets (Lemma 34.20)

A diagram of posets is an order on every `Aₙ` for which the restrictions are monotone. That is an
order relation `P ↪ A × A` in the topos of trees, or an Ω-category for the classifier `Ω_𝒯`.

* **Relations at elements** (`InverseDiagram.Related`). Two elements `a`, `b` of diagrams, with the
  same stage and base point, are related by `F ↪ A × B` when the pair lies in `F`. Restriction
  preserves relations (`InverseDiagram.Related.res`).
* **The family of posets** (`InverseDiagram.fibres`). An Ω-category `P` of `𝒯` over `X` gives an
  Ω-category in the slice `E/(N × X)`, with the orders of the `Pₙ`. It is functorial and faithful
  (`InverseDiagram.fibresFunctor`).
* **Conversely** (`InverseDiagram.ofFibres`), an Ω-category over `N × X` carried by the stages of a
  diagram, with monotone restrictions, is one in `𝒯`.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open IndexedLogic InternalLogic Slice

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω : C} {ρ : SubobjectRepresentableBy Ω}
variable {S T X : C} {𝒩 : NumeralObject C}

namespace InverseDiagram

/-! ## Relations at elements -/

section Related

variable {A B D : InverseDiagram 𝒩 X}

/-- `a` and `b` are related by `F`: they have the same stage and base point, and the pair lies
in `F`. -/
def Related (F : Subobject (A ⊗ B)) (a : T ⟶ A.total) (b : T ⟶ B.total) : Prop :=
  ∃ w : T ⟶ (A ⊗ B).total, w ≫ (fst A B).arrow = a ∧ w ≫ (snd A B).arrow = b ∧ At F w

variable {F G : Subobject (A ⊗ B)} {a a' : T ⟶ A.total} {b b' : T ⟶ B.total}

theorem related_iff_at (w : T ⟶ (A ⊗ B).total) :
    Related F (w ≫ (fst A B).arrow) (w ≫ (snd A B).arrow) ↔ At F w := by
  constructor
  · rintro ⟨w', h₁, h₂, h⟩
    rwa [← prod_hom_ext h₁ h₂]
  · exact fun h => ⟨w, rfl, rfl, h⟩

theorem related_iff_pair (hs : a ≫ A.stage = b ≫ B.stage) (hb : a ≫ A.base = b ≫ B.base) :
    Related F a b ↔ At F (pair a b hs hb) := by
  rw [← related_iff_at, pair_fst, pair_snd]

theorem Related.stage (h : Related F a b) : a ≫ A.stage = b ≫ B.stage := by
  obtain ⟨w, rfl, rfl, -⟩ := h
  rw [fst_stage, snd_stage]

theorem Related.base (h : Related F a b) : a ≫ A.base = b ≫ B.base := by
  obtain ⟨w, rfl, rfl, -⟩ := h
  rw [fst_base, snd_base]

theorem Related.comp (h : Related F a b) (e : S ⟶ T) : Related F (e ≫ a) (e ≫ b) := by
  obtain ⟨w, rfl, rfl, hw⟩ := h
  exact ⟨e ≫ w, Category.assoc _ _ _, Category.assoc _ _ _, holds_precomp hw e⟩

theorem related_of_cover (e : S ⟶ T) [IsRegularEpi e] (h : Related F (e ≫ a) (e ≫ b)) :
    Related F a b := by
  have hs : a ≫ A.stage = b ≫ B.stage := by
    rw [← cancel_epi e, ← Category.assoc, ← Category.assoc, h.stage]
  have hb : a ≫ A.base = b ≫ B.base := by
    rw [← cancel_epi e, ← Category.assoc, ← Category.assoc, h.base]
  rw [related_iff_pair hs hb]
  obtain ⟨w, h₁, h₂, hw⟩ := h
  have k : w = e ≫ pair a b hs hb := prod_hom_ext (by rw [h₁, Category.assoc, pair_fst])
    (by rw [h₂, Category.assoc, pair_snd])
  rw [k] at hw
  exact holds_of_cover e hw

theorem Related.mono (h : Related F a b) (hFG : F ≤ G) : Related G a b := by
  obtain ⟨w, h₁, h₂, hw⟩ := h
  exact ⟨w, h₁, h₂, le_iff_at.mp hFG w hw⟩

/-- **Restriction preserves relations.** -/
theorem Related.res (h : Related F a b) {m : T ⟶ 𝒩.N} (ha : A.Res a m a') (hb : B.Res b m b') :
    Related F a' b' := by
  obtain ⟨w, rfl, rfl, hw⟩ := h
  have hle := ha.le
  rw [fst_stage] at hle
  obtain ⟨w', hr⟩ := exists_res hle
  have hr' := (prod_res _ _ _).mp hr
  exact ⟨w', hr'.1.unique ha, hr'.2.unique hb, At.res hw hr⟩

/-- Relations are tested on the underlying elements of a pair of morphisms. -/
theorem factors_lift_iff (f : D ⟶ A) (g : D ⟶ B) :
    F.Factors (lift f g) ↔ Related F f.arrow g.arrow := by
  rw [factors_iff_at, ← related_iff_at, ← comp_arrow, ← comp_arrow, lift_fst, lift_snd]

theorem related_pull {A' B' : InverseDiagram 𝒩 X} (f : A' ⟶ A) (g : B' ⟶ B)
    (a : T ⟶ A'.total) (b : T ⟶ B'.total) :
    Related ((Subobject.pullback (lift (fst A' B' ≫ f) (snd A' B' ≫ g))).obj F) a b ↔
      Related F (a ≫ f.arrow) (b ≫ g.arrow) := by
  constructor
  · rintro ⟨w, rfl, rfl, hw⟩
    rw [at_pull, ← related_iff_at] at hw
    rwa [Category.assoc, Category.assoc, ← comp_arrow, ← comp_arrow, lift_fst, lift_snd,
      comp_arrow, comp_arrow, ← Category.assoc, ← Category.assoc] at hw
  · intro h
    have hs : a ≫ A'.stage = b ≫ B'.stage := by rw [← stage_comp f, ← stage_comp g, h.stage]
    have hb : a ≫ A'.base = b ≫ B'.base := by rw [← base_comp f, ← base_comp g, h.base]
    rw [related_iff_pair hs hb, at_pull, ← related_iff_at, Category.assoc, Category.assoc,
      ← comp_arrow, ← comp_arrow, lift_fst, lift_snd, comp_arrow, comp_arrow, pair_fst_assoc,
      pair_snd_assoc]
    exact h

end Related

/-! ## Families of elements and morphisms from free diagrams -/

section Families

variable {A B : InverseDiagram 𝒩 X} {W : Over (𝒩.N ⊗ X)}

/-- The morphism from the free diagram given by a family of elements. -/
abbrev extension (a : W ⟶ family A) : free W ⟶ A := freeLift W a

theorem extension_unit (a : W ⟶ family A) : freeUnit W ≫ (extension a).arrow = a.left :=
  freeUnit_lift W a

/-- A relation between families of elements is a relation between the morphisms from the free
diagram. -/
theorem related_extension (F : Subobject (A ⊗ B)) (a : W ⟶ family A) (b : W ⟶ family B) :
    F.Factors (lift (extension a) (extension b)) ↔ Related F a.left b.left := by
  rw [factors_lift_iff]
  constructor
  · intro h
    have k := h.comp (freeUnit W)
    rwa [extension_unit, extension_unit] at k
  · intro h
    exact (h.comp ((𝒩.below (overStage W)).arrow ≫ fst _ _)).res (freeLift_res W a)
      (freeLift_res W b)

/-- An element as a family over its stage and base point. -/
def asFamily (a : T ⟶ A.total) (w : T ⟶ 𝒩.N ⊗ X) (h : a ≫ lift A.stage A.base = w) :
    Over.mk w ⟶ family A := Over.homMk a h

@[simp] theorem asFamily_left (a : T ⟶ A.total) (w : T ⟶ 𝒩.N ⊗ X) (h) :
    (asFamily a w h).left = a := rfl

theorem family_eq {a : T ⟶ A.total} {b : T ⟶ B.total} (hs : a ≫ A.stage = b ≫ B.stage)
    (hb : a ≫ A.base = b ≫ B.base) : b ≫ lift B.stage B.base = a ≫ lift A.stage A.base := by
  rw [comp_lift, comp_lift, hs, hb]

variable (A B) in
/-- The comparison of the fibre product over `N × X` with the total object of `A × B`. -/
def famPair : (family A ⊗ family B).left ⟶ (A ⊗ B).total :=
  pair (fst (family A) (family B)).left (snd (family A) (family B)).left
    (by rw [family_stage, family_stage]) (by rw [family_base, family_base])

/-- **The family of relations** given by a relation of diagrams. -/
def stageFam (F : Subobject (A ⊗ B)) : Subobject (family A ⊗ family B) :=
  raise (pull (famPair A B) (stages F))

theorem factors_stageFam (F : Subobject (A ⊗ B)) (a : W ⟶ family A) (b : W ⟶ family B) :
    (stageFam F).Factors (lift a b) ↔ Related F a.left b.left := by
  rw [stageFam, factors_raise, holds_pull]
  refine (related_iff_at (F := F) _).symm.trans ?_
  rw [famPair, Category.assoc, Category.assoc, pair_fst, pair_snd]
  have e₁ : (lift a b).left ≫ (fst (family A) (family B)).left = a.left :=
    congrArg CommaMorphism.left (lift_fst a b)
  have e₂ : (lift a b).left ≫ (snd (family A) (family B)).left = b.left :=
    congrArg CommaMorphism.left (lift_snd a b)
  rw [e₁, e₂]

end Families

/-! ## The family of posets of an Ω-category of `𝒯` -/

section Fibres

variable (P Q R : OmegaCat (truthRepresentation X 𝒩 ρ))

/-- The order of `P` at elements. -/
abbrev Below (a b : T ⟶ P.carrier.total) : Prop := Related P.matrix a b

variable {P} in
theorem below_iff {D : InverseDiagram 𝒩 X} (f g : D ⟶ P.carrier) :
    P.relates f g ↔ Below P f.arrow g.arrow := factors_lift_iff f g

theorem below_refl (a : T ⟶ P.carrier.total) : Below P a a := by
  have h := (below_iff (𝟙 P.carrier) (𝟙 P.carrier)).mp (P.refl _)
  have k := h.comp a
  rwa [id_arrow, Category.comp_id] at k

variable {P} in
theorem below_trans {a b c : T ⟶ P.carrier.total} (h : Below P a b) (h' : Below P b c) :
    Below P a c := by
  let w : T ⟶ 𝒩.N ⊗ X := a ≫ lift P.carrier.stage P.carrier.base
  let a' := asFamily (A := P.carrier) a w rfl
  let b' := asFamily (A := P.carrier) b w (family_eq h.stage h.base)
  let c' := asFamily (A := P.carrier) c w
    (family_eq (h.stage.trans h'.stage) (h.base.trans h'.base))
  exact (related_extension P.matrix a' c').mp
    (P.trans ((related_extension P.matrix a' b').mpr h) ((related_extension P.matrix b' c').mpr h'))

/-- **The family of posets** `Pₙ` over `N × X` of an Ω-category in `𝒯`. -/
def fibres : OmegaCat (rho ρ (𝒩.N ⊗ X)) :=
  OmegaCat.ofMatrix (A := family P.carrier) (stageFam P.matrix)
    (fun _ x => (factors_stageFam _ _ _).mpr (below_refl P x.left))
    (fun _ _ _ _ h h' => (factors_stageFam _ _ _).mpr
      (below_trans ((factors_stageFam _ _ _).mp h) ((factors_stageFam _ _ _).mp h')))

@[simp] theorem fibres_carrier : (fibres P).carrier = family P.carrier := rfl

theorem fibres_relates {W : Over (𝒩.N ⊗ X)} (a b : W ⟶ family P.carrier) :
    (fibres P).relates a b ↔ Below P a.left b.left := by
  have e : (fibres P).matrix = stageFam P.matrix := by
    unfold fibres
    exact OmegaCat.matrix_ofMatrix _ _ _
  change (fibres P).matrix.Factors (lift a b) ↔ _
  rw [e, factors_stageFam]

variable {P Q R}

theorem below_map (f : P ⟶ Q) {a b : T ⟶ P.carrier.total} (h : Below P a b) :
    Below Q (a ≫ f.arrow.arrow) (b ≫ f.arrow.arrow) := by
  let w : T ⟶ 𝒩.N ⊗ X := a ≫ lift P.carrier.stage P.carrier.base
  let a' := asFamily (A := P.carrier) a w rfl
  let b' := asFamily (A := P.carrier) b w (family_eq h.stage h.base)
  have k := (below_iff _ _).mp (f.map_rel ((related_extension P.matrix a' b').mpr h))
  have k' := k.comp (freeUnit (Over.mk w))
  rw [comp_arrow, comp_arrow, ← Category.assoc, ← Category.assoc, extension_unit,
    extension_unit] at k'
  exact k'

/-- A morphism of diagrams which is monotone at every stage. -/
def ofMonotone (f : P.carrier ⟶ Q.carrier) (h : ∀ ⦃T : C⦄ {a b : T ⟶ P.carrier.total},
    Below P a b → Below Q (a ≫ f.arrow) (b ≫ f.arrow)) : P ⟶ Q :=
  OmegaFunctor.ofArrow f fun _ _ _ hxy => (below_iff _ _).mpr (h ((below_iff _ _).mp hxy))

@[simp] theorem ofMonotone_arrow (f : P.carrier ⟶ Q.carrier) (h) :
    (ofMonotone f h).arrow = f := rfl

/-- The monotone maps between the stages. -/
def fibresMap (f : P ⟶ Q) : fibres P ⟶ fibres Q :=
  OmegaFunctor.ofArrow (familyMap f.arrow) fun _ _ _ h =>
    (fibres_relates Q _ _).mpr (below_map f ((fibres_relates P _ _).mp h))

@[simp] theorem fibresMap_arrow (f : P ⟶ Q) : (fibresMap f).arrow = familyMap f.arrow := rfl

variable (ρ X 𝒩) in
/-- **The family of posets is functorial.** -/
def fibresFunctor : OmegaCat (truthRepresentation X 𝒩 ρ) ⥤ OmegaCat (rho ρ (𝒩.N ⊗ X)) where
  obj := fibres
  map := fibresMap
  map_id _ := OmegaFunctor.ext (Over.OverMorphism.ext rfl)
  map_comp _ _ := OmegaFunctor.ext (Over.OverMorphism.ext rfl)

instance : (fibresFunctor ρ X 𝒩).Faithful where
  map_injective {P Q _f _g} h := OmegaFunctor.ext (hom_ext
    (congrArg (fun k : fibres P ⟶ fibres Q => k.arrow.left) h))

/-- A map of families of posets which commutes with restriction. -/
theorem exists_fibresMap (g : fibres P ⟶ fibres Q)
    (h : ∀ ⦃T : C⦄ {a b : T ⟶ P.carrier.total} {m : T ⟶ 𝒩.N}, P.carrier.Res a m b →
      Q.carrier.Res (a ≫ g.arrow.left) m (b ≫ g.arrow.left)) : ∃ f : P ⟶ Q, fibresMap f = g := by
  have hw : g.arrow.left ≫ lift Q.carrier.stage Q.carrier.base =
      lift P.carrier.stage P.carrier.base := Over.w g.arrow
  let k : P.carrier ⟶ Q.carrier :=
    ⟨g.arrow.left, by simpa only [Category.assoc, lift_fst] using congrArg (· ≫ fst _ _) hw,
      by simpa only [Category.assoc, lift_snd] using congrArg (· ≫ snd _ _) hw, h⟩
  refine ⟨ofMonotone k fun T a b hab => ?_, OmegaFunctor.ext (Over.OverMorphism.ext rfl)⟩
  let w : T ⟶ 𝒩.N ⊗ X := a ≫ lift P.carrier.stage P.carrier.base
  let a' := asFamily (A := P.carrier) a w rfl
  let b' := asFamily (A := P.carrier) b w (family_eq hab.stage hab.base)
  have k' := g.map_rel ((fibres_relates P a' b').mpr hab)
  exact (fibres_relates Q _ _).mp k'

/-- The stages of a separated Ω-category are separated. -/
theorem separated_fibres (h : P.IsSeparated) : (fibres P).IsSeparated := by
  intro W a b hab hba
  have k := h ((related_extension P.matrix a b).mpr ((fibres_relates P _ _).mp hab))
    ((related_extension P.matrix b a).mpr ((fibres_relates P _ _).mp hba))
  refine Over.OverMorphism.ext ?_
  rw [← extension_unit a, ← extension_unit b]
  exact congrArg (fun f : free W ⟶ P.carrier => freeUnit W ≫ f.arrow) k

end Fibres

/-! ## Diagrams of posets as Ω-categories of `𝒯` -/

section OfFibres

variable {A : InverseDiagram 𝒩 X} {Q : OmegaCat (rho ρ (𝒩.N ⊗ X))} (i : Q.carrier ≅ family A)

variable (Q) in
/-- The order of `Q` on the elements of `A`. -/
def orderLocus : Subobject (A ⊗ A).total :=
  let w : (A ⊗ A).total ⟶ 𝒩.N ⊗ X := lift (A ⊗ A).stage (A ⊗ A).base
  let a := asFamily (A := A) (fst A A).arrow w (by rw [comp_lift, Hom.stage, Hom.base])
  let b := asFamily (A := A) (snd A A).arrow w (by rw [comp_lift, Hom.stage, Hom.base])
  pull (lift (a ≫ i.inv) (b ≫ i.inv)).left (lower Q.matrix)

theorem factors_orderLocus {W : Over (𝒩.N ⊗ X)} (a b : W ⟶ family A)
    (w : W.left ⟶ (A ⊗ A).total) (h₁ : w ≫ (fst A A).arrow = a.left)
    (h₂ : w ≫ (snd A A).arrow = b.left) :
    (orderLocus Q i).Factors w ↔ Q.relates (a ≫ i.inv) (b ≫ i.inv) := by
  have hw : w ≫ lift (A ⊗ A).stage (A ⊗ A).base = W.hom := by
    rw [comp_lift, ← fst_stage, ← fst_base, h₁, ← comp_lift]
    exact Over.w a
  let w' : W ⟶ Over.mk (lift (A ⊗ A).stage (A ⊗ A).base) := Over.homMk w hw
  rw [orderLocus, holds_pull]
  change (lower Q.matrix).Factors (w'.left ≫ _) ↔ _
  rw [← Over.comp_left, factors_lower, comp_lift, ← Category.assoc, ← Category.assoc]
  have e₁ : w' ≫ asFamily (A := A) (fst A A).arrow (lift (A ⊗ A).stage (A ⊗ A).base)
      (by rw [comp_lift, Hom.stage, Hom.base]) = a := Over.OverMorphism.ext h₁
  have e₂ : w' ≫ asFamily (A := A) (snd A A).arrow (lift (A ⊗ A).stage (A ⊗ A).base)
      (by rw [comp_lift, Hom.stage, Hom.base]) = b := Over.OverMorphism.ext h₂
  rw [e₁, e₂]

/-- The restrictions of a diagram of posets are monotone. -/
def MonotoneRes : Prop :=
  ∀ ⦃W₁ W₂ : Over (𝒩.N ⊗ X)⦄ (c : W₂.left ⟶ W₁.left) ⦃x x' : W₁ ⟶ Q.carrier⦄
    ⦃y y' : W₂ ⟶ Q.carrier⦄, Restr A i x c y → Restr A i x' c y' → Q.relates x x' →
      Q.relates y y'

variable {i} (hi : MonotoneRes (Q := Q) i)

include hi in
theorem isClosed_orderLocus : IsClosed (A ⊗ A) (orderLocus Q i) := by
  intro T w w' m hr hw
  let d : T ⟶ 𝒩.N ⊗ X := w ≫ lift (A ⊗ A).stage (A ⊗ A).base
  let d' : T ⟶ 𝒩.N ⊗ X := w' ≫ lift (A ⊗ A).stage (A ⊗ A).base
  have k : ∀ (w : T ⟶ (A ⊗ A).total), (w ≫ (fst A A).arrow) ≫ lift A.stage A.base =
      w ≫ lift (A ⊗ A).stage (A ⊗ A).base ∧ (w ≫ (snd A A).arrow) ≫ lift A.stage A.base =
        w ≫ lift (A ⊗ A).stage (A ⊗ A).base := fun w => by
    constructor
    · rw [Category.assoc, comp_lift, Hom.stage, Hom.base]
    · rw [Category.assoc, comp_lift, Hom.stage, Hom.base]
  let a := asFamily (A := A) (w ≫ (fst A A).arrow) d (k w).1
  let b := asFamily (A := A) (w ≫ (snd A A).arrow) d (k w).2
  let a' := asFamily (A := A) (w' ≫ (fst A A).arrow) d' (k w').1
  let b' := asFamily (A := A) (w' ≫ (snd A A).arrow) d' (k w').2
  have h := (factors_orderLocus i a b w rfl rfl).mp hw
  refine (factors_orderLocus i a' b' w' rfl rfl).mpr (hi (𝟙 T) ?_ ?_ h)
  · unfold Restr
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]
    have e : d' ≫ fst _ _ = m := by
      rw [Category.assoc, lift_fst, hr.stage]
    change A.Res (𝟙 T ≫ w ≫ (fst A A).arrow) (d' ≫ fst _ _) (w' ≫ (fst A A).arrow)
    rw [Category.id_comp, e]
    exact (fst A A).natural hr
  · unfold Restr
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]
    have e : d' ≫ fst _ _ = m := by
      rw [Category.assoc, lift_fst, hr.stage]
    change A.Res (𝟙 T ≫ w ≫ (snd A A).arrow) (d' ≫ fst _ _) (w' ≫ (snd A A).arrow)
    rw [Category.id_comp, e]
    exact (snd A A).natural hr

theorem related_ofStages {W : Over (𝒩.N ⊗ X)} (a b : W ⟶ family A) :
    Related (ofStages _ (isClosed_orderLocus hi)) a.left b.left ↔
      Q.relates (a ≫ i.inv) (b ≫ i.inv) := by
  have hs : a.left ≫ A.stage = b.left ≫ A.stage := by rw [family_stage, family_stage]
  have hb : a.left ≫ A.base = b.left ≫ A.base := by rw [family_base, family_base]
  rw [related_iff_pair hs hb, at_ofStages,
    factors_orderLocus i a b _ (pair_fst _ _ _ _) (pair_snd _ _ _ _)]

/-- **A diagram of posets is an Ω-category of the topos of trees.** -/
def ofFibres : OmegaCat (truthRepresentation X 𝒩 ρ) :=
  OmegaCat.ofMatrix (A := A) (ofStages _ (isClosed_orderLocus hi))
    (fun _T f => (factors_lift_iff f f).mpr
      ((related_ofStages hi (familyMap f) (familyMap f)).mpr (Q.refl _)))
    (fun _T f g h hfg hgh => (factors_lift_iff f h).mpr
      ((related_ofStages hi (familyMap f) (familyMap h)).mpr (Q.trans
        ((related_ofStages hi (familyMap f) (familyMap g)).mp ((factors_lift_iff f g).mp hfg))
        ((related_ofStages hi (familyMap g) (familyMap h)).mp ((factors_lift_iff g h).mp hgh)))))

@[simp] theorem ofFibres_carrier : (ofFibres hi).carrier = A := rfl

theorem below_ofFibres {W : Over (𝒩.N ⊗ X)} (a b : W ⟶ family A) :
    Below (ofFibres hi) a.left b.left ↔ Q.relates (a ≫ i.inv) (b ≫ i.inv) := by
  have e : (ofFibres hi).matrix = ofStages _ (isClosed_orderLocus hi) := by
    unfold ofFibres
    exact OmegaCat.matrix_ofMatrix _ _ _
  rw [Below, e, related_ofStages hi]

/-- The family of posets of `ofFibres` is the given one. -/
def fibresOfFibres : fibres (ofFibres hi) ≅ Q where
  hom := OmegaFunctor.ofArrow (P := fibres (ofFibres hi)) i.inv fun _ a b h =>
    (below_ofFibres hi a b).mp ((fibres_relates _ _ _).mp h)
  inv := OmegaFunctor.ofArrow (Q := fibres (ofFibres hi)) i.hom fun _ a b h =>
    (fibres_relates _ _ _).mpr ((below_ofFibres hi _ _).mpr (by
      rw [Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.comp_id]
      exact h))
  hom_inv_id := OmegaFunctor.ext i.inv_hom_id
  inv_hom_id := OmegaFunctor.ext i.hom_inv_id

@[simp] theorem fibresOfFibres_hom_arrow : (fibresOfFibres hi).hom.arrow = i.inv := rfl

@[simp] theorem fibresOfFibres_inv_arrow : (fibresOfFibres hi).inv.arrow = i.hom := rfl

end OfFibres

end InverseDiagram

end EffectiveDomainTheory
