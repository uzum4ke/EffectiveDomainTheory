import EffectiveDomainTheory.Semidecidability.Lifting
import EffectiveDomainTheory.DomainTheory.SierpinskiDomain

/-!
# Partial elements and the extension order (§22, §23)

A partial element of `Y` in context `Γ` is a map `Γ → L Y` into the partial map classifier of
Section 2. By its universal property it is exactly a dependent extent: an admissible
subobject of `Γ`, where it is defined, and a value on that subobject. So
`L Y = Σ_{p : Σ} Y^p`, read internally. No option type is used. The test
`a = y ≫ η` says that `a` is defined with value `y`. Every statement below is checked at
generalized elements, so it holds uniformly in the parameter context.

* `Partial.extent`, `Partial.factors_extent`: the extent of a partial element. Definedness
  descends along regular epimorphisms (`Partial.exists_value_of_locally`).
* `Partial.obj L P`: for an Ω-category `P`, partial elements ordered by extension and increase
  of value, `(p, x) ≤ (q, y) ⇔ (p ⇒ q) ∧ ∀ a : p, x(a) ≤ y(a)` (`Partial.relates_iff`). It is
  separated when `P` is.
* `Partial.eta`: the unit, with true extent, is a full embedding. `Partial.bot`: for Ω-extents,
  the partial element with false extent is least.
* `Partial.defMap`: the extent map `def : L P → Ω`. It factors through `Σ` and is monotone
  (`Partial.defHom`).
* `Partial.monad`: lifting is a monad on internal Ω-categories (§23), with the operations of
  the lifting monad of §5 on carriers.
* `Partial.toOmega`: every `Σ`-partial element is an Ω-partial element. An Ω-partial element
  comes from a `Σ`-partial one exactly when its extent is `Σ`-admissible.

`omegaLift ρ` is the classifier of Ω-extents, for the dominance `⊤`
(`isDominance_top`). Domain lifting `D⊥` uses it.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality IndexedLogic InternalLogic

variable {C : Type u} [Category.{v} C] [Regular C]
variable {Ω Γ Δ S T Y Z : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}

/-- Every subobject is `⊤`-admissible, so Ω-extents form a dominance. -/
theorem isDominance_top : IsDominance ρ (⊤ : Subobject Ω) where
  total _ := admissible_all _ _
  comp _ _ _ _ _ _ := admissible_all _ _

namespace Partial

/-! ## Extents and values -/

section Elements

variable {L : ∀ A : C, PartialMapClassifier ρ σ A}

/-- The subobject of the context where a partial element is defined. -/
def extent (a : Γ ⟶ (L Y).obj) : Subobject Γ := pull a (Subobject.mk (L Y).defined)

theorem factors_extent (a : Γ ⟶ (L Y).obj) (e : T ⟶ Γ) :
    (extent a).Factors e ↔ ∃ y : T ⟶ Y, e ≫ a = y ≫ (L Y).defined := by
  rw [extent, holds_pull, Subobject.mk_factors_iff]
  exact ⟨fun ⟨y, hy⟩ => ⟨y, hy.symm⟩, fun ⟨y, hy⟩ => ⟨y, hy.symm⟩⟩

/-- Extents are admissible. -/
theorem extent_admissible (a : Γ ⟶ (L Y).obj) : Admissible ρ σ (extent a) :=
  admissible_pullback ρ σ a (L Y).admissible

theorem extent_substitute (a : Γ ⟶ (L Y).obj) (e : Δ ⟶ Γ) :
    extent (e ≫ a) = pull e (extent a) := by
  apply eq_of_holds
  intro T x
  rw [holds_pull, factors_extent, factors_extent, Category.assoc]

/-- A partial element has at most one value. -/
theorem value_unique {a : Γ ⟶ (L Y).obj} {y y' : Γ ⟶ Y} (h : a = y ≫ (L Y).defined)
    (h' : a = y' ≫ (L Y).defined) : y = y' :=
  (cancel_mono _).mp (h.symm.trans h')

/-- Definedness descends along regular epimorphisms. -/
theorem exists_value_of_cover (d : S ⟶ T) [IsRegularEpi d] {a : T ⟶ (L Y).obj}
    (h : ∃ y : S ⟶ Y, d ≫ a = y ≫ (L Y).defined) : ∃ y : T ⟶ Y, a = y ≫ (L Y).defined := by
  have h' : (extent a).Factors (d ≫ 𝟙 T) := (factors_extent a _).mpr (by
    simpa only [Category.comp_id] using h)
  obtain ⟨y, hy⟩ := (factors_extent a (𝟙 T)).mp (holds_of_cover d h')
  exact ⟨y, by simpa only [Category.id_comp] using hy⟩

theorem exists_value_of_locally {a : T ⟶ (L Y).obj}
    (h : Locally T (fun S d => ∃ y : S ⟶ Y, d ≫ a = y ≫ (L Y).defined)) :
    ∃ y : T ⟶ Y, a = y ≫ (L Y).defined := by
  obtain ⟨S, d, hd, h⟩ := h
  have := hd
  exact exists_value_of_cover d h

/-- A total element has true extent. -/
theorem extent_defined (y : Γ ⟶ Y) : extent (y ≫ (L Y).defined) = ⊤ := by
  apply eq_of_holds
  intro T e
  simp only [holds_top, iff_true, factors_extent]
  exact ⟨e ≫ y, (Category.assoc ..).symm⟩

end Elements

end Partial

variable [CartesianMonoidalCategory C] [MonoidalClosed C]

variable (ρ) in
/-- The classifier of partial elements with arbitrary (Ω-valued) extent. -/
abbrev omegaLift (A : C) : PartialMapClassifier ρ (⊤ : Subobject Ω) A :=
  PartialSingleton.classifier isDominance_top A

namespace Partial

/-! ## The graph of the unit -/

section Graph

instance mono_lift_defined (L : ∀ A : C, PartialMapClassifier ρ σ A) (Y : C) :
    Mono (lift (𝟙 Y) (L Y).defined) :=
  mono_of_mono_fac (lift_fst (𝟙 Y) (L Y).defined)

/-- The graph `{(y, a) | a = η y}` of the unit. -/
def graph (L : ∀ A : C, PartialMapClassifier ρ σ A) (Y : C) : Subobject (Y ⊗ (L Y).obj) :=
  Subobject.mk (lift (𝟙 Y) (L Y).defined)

variable {L : ∀ A : C, PartialMapClassifier ρ σ A}

omit [MonoidalClosed C] in
theorem factors_graph (y : T ⟶ Y) (a : T ⟶ (L Y).obj) :
    (graph L Y).Factors (lift y a) ↔ a = y ≫ (L Y).defined := by
  rw [graph, Subobject.mk_factors_iff]
  change (∃ k : T ⟶ Y, k ≫ lift (𝟙 Y) (L Y).defined = lift y a) ↔ _
  constructor
  · rintro ⟨k, hk⟩
    rw [comp_lift, Category.comp_id] at hk
    have h1 := congrArg (· ≫ fst _ _) hk
    have h2 := congrArg (· ≫ snd _ _) hk
    simp only [lift_fst, lift_snd] at h1 h2
    rw [← h2, h1]
  · intro h
    exact ⟨y, by rw [comp_lift, Category.comp_id, h]⟩

end Graph

/-! ## The extension order -/

section Order

variable (L : ∀ A : C, PartialMapClassifier ρ σ A) (P : OmegaCat ρ)

/-- `∀x. s = η x ⇒ ∃y. t = η y ∧ x ≤ y`, as a subobject of pairs `(s, t)`. -/
private def orderMatrix : Subobject ((L P.carrier).obj ⊗ (L P.carrier).obj) :=
  let Y := P.carrier
  let A := (L Y).obj
  let X := A ⊗ A
  forallOn ρ Y (implies ρ (pull (lift (fst Y X) (snd Y X ≫ fst A A)) (graph L Y))
    (existsOn Y (pull (lift (fst Y (Y ⊗ X)) (snd Y (Y ⊗ X) ≫ snd Y X ≫ snd A A)) (graph L Y) ⊓
      pull (lift (snd Y (Y ⊗ X) ≫ fst Y X) (fst Y (Y ⊗ X))) P.matrix)))

variable {L P}

private theorem holds_orderMatrix (s t : Γ ⟶ (L P.carrier).obj) :
    (orderMatrix L P).Factors (lift s t) ↔ ∀ ⦃T : C⦄ (e : T ⟶ Γ) (x : T ⟶ P.carrier),
      e ≫ s = x ≫ (L P.carrier).defined →
        ∃ y : T ⟶ P.carrier, e ≫ t = y ≫ (L P.carrier).defined ∧ P.relates x y := by
  unfold orderMatrix
  rw [holds_forallOn]
  simp only [holds_implies, holds_pull, comp_lift, Category.assoc, lift_fst,
    lift_snd_assoc, factors_graph]
  constructor
  · intro h T e x hx
    have hk := h e x (𝟙 T) (by simpa only [Category.id_comp] using hx)
    rw [holds_existsOn] at hk
    simp only [holds_inf, holds_pull, comp_lift, lift_fst, lift_snd,
      lift_snd_assoc, factors_graph, Category.id_comp] at hk
    obtain ⟨y, hy⟩ := exists_value_of_locally (hk.map fun _ d ⟨y, hy, _⟩ => ⟨y, hy⟩)
    refine ⟨y, hy, ?_⟩
    obtain ⟨S, d, hd, y', hy', hxy⟩ := hk
    have := hd
    have hdy : d ≫ e ≫ t = (d ≫ y) ≫ (L P.carrier).defined := by rw [hy, Category.assoc]
    have e' : y' = d ≫ y := value_unique hy' hdy
    rw [e'] at hxy
    exact P.reflect d hxy
  · intro h T e x S d hx
    obtain ⟨y, hy, hxy⟩ := h (d ≫ e) (d ≫ x) (by simpa only [Category.assoc] using hx)
    rw [holds_existsOn]
    refine Locally.here ⟨y, ?_⟩
    simp only [holds_inf, holds_pull, comp_lift, lift_fst, lift_snd,
      lift_snd_assoc, factors_graph, Category.id_comp]
    exact ⟨by simpa only [Category.assoc] using hy, hxy⟩

variable (L P)

/-- `L P` ordered by extension and increase of value. -/
abbrev obj : OmegaCat ρ :=
  OmegaCat.ofMatrix (orderMatrix L P)
    (by
      intro T s
      refine (holds_orderMatrix s s).mpr fun _ e x hx => ⟨x, hx, P.refl x⟩)
    (by
      intro T s t r hst htr
      refine (holds_orderMatrix s r).mpr fun _ e x hx => ?_
      obtain ⟨y, hy, hxy⟩ := (holds_orderMatrix s t).mp hst e x hx
      obtain ⟨z, hz, hyz⟩ := (holds_orderMatrix t r).mp htr e y hy
      exact ⟨z, hz, P.trans hxy hyz⟩)

variable {L P}

/-- `(p, x) ≤ (q, y) ⇔ (p ⇒ q) ∧ ∀ a : p, x(a) ≤ y(a)`, tested at generalized elements. -/
theorem relates_iff (s t : Γ ⟶ (L P.carrier).obj) :
    (obj L P).relates s t ↔ ∀ ⦃T : C⦄ (e : T ⟶ Γ) (x : T ⟶ P.carrier),
      e ≫ s = x ≫ (L P.carrier).defined →
        ∃ y : T ⟶ P.carrier, e ≫ t = y ≫ (L P.carrier).defined ∧ P.relates x y := by
  unfold OmegaCat.relates
  rw [OmegaCat.matrix_ofMatrix]
  exact holds_orderMatrix s t

/-- The extension order raises extents. -/
theorem extent_le_of_relates {s t : Γ ⟶ (L P.carrier).obj} (h : (obj L P).relates s t) :
    extent s ≤ extent t := by
  apply le_iff_holds.mpr
  intro T e he
  obtain ⟨x, hx⟩ := (factors_extent s e).mp he
  obtain ⟨y, hy, _⟩ := (relates_iff s t).mp h e x hx
  exact (factors_extent t e).mpr ⟨y, hy⟩

theorem separated (hP : P.IsSeparated) : (obj L P).IsSeparated := by
  intro T s t hst hts
  apply (L P.carrier).hom_ext
  intro S e y
  constructor
  · intro hy
    obtain ⟨y', hy', h₁⟩ := (relates_iff s t).mp hst e y hy
    obtain ⟨y'', hy'', h₂⟩ := (relates_iff t s).mp hts e y' hy'
    have e₁ : y'' = y := value_unique hy'' hy
    rw [e₁] at h₂
    rw [hy', hP h₂ h₁]
  · intro hy
    obtain ⟨y', hy', h₁⟩ := (relates_iff t s).mp hts e y hy
    obtain ⟨y'', hy'', h₂⟩ := (relates_iff s t).mp hst e y' hy'
    have e₁ : y'' = y := value_unique hy'' hy
    rw [e₁] at h₂
    rw [hy', hP h₂ h₁]

/-! ### The unit -/

variable (L P) in
/-- The unit `η(x)`, with true extent, is monotone. -/
def eta : P ⟶ obj L P :=
  OmegaFunctor.ofArrow (L P.carrier).defined (by
    intro T x y h
    refine (relates_iff _ _).mpr fun _ e x' hx => ⟨e ≫ y, (Category.assoc ..).symm, ?_⟩
    have e' : x' = e ≫ x := value_unique hx (Category.assoc ..).symm
    rw [e']
    exact P.reindex e h)

@[simp] theorem eta_arrow : (eta L P).arrow = (L P.carrier).defined := rfl

/-- Below a total element: `η x ≤ t ⇔ ∃y. t = η y ∧ x ≤ y`. -/
theorem eta_relates_iff (x : Γ ⟶ P.carrier) (t : Γ ⟶ (L P.carrier).obj) :
    (obj L P).relates (x ≫ (L P.carrier).defined) t ↔
      ∃ y : Γ ⟶ P.carrier, t = y ≫ (L P.carrier).defined ∧ P.relates x y := by
  constructor
  · intro h
    obtain ⟨y, hy, hxy⟩ := (relates_iff _ t).mp h (𝟙 Γ) x (Category.id_comp _)
    exact ⟨y, by simpa only [Category.id_comp] using hy, hxy⟩
  · rintro ⟨y, rfl, hxy⟩
    exact (eta L P).map_rel hxy

/-- The unit is a full embedding. -/
theorem eta_relates_eta (x y : Γ ⟶ P.carrier) :
    (obj L P).relates (x ≫ (L P.carrier).defined) (y ≫ (L P.carrier).defined) ↔
      P.relates x y := by
  rw [eta_relates_iff]
  constructor
  · rintro ⟨y', hy', hxy⟩
    rwa [value_unique hy' rfl] at hxy
  · exact fun h => ⟨y, rfl, h⟩

end Order

/-! ## The extent map -/

section Extent

/-- The extent map `def : L Y → Ω`. -/
def defMap (L : ∀ A : C, PartialMapClassifier ρ σ A) (Y : C) : (L Y).obj ⟶ Ω :=
  Truth.name ρ (Subobject.mk (L Y).defined)

variable {L : ∀ A : C, PartialMapClassifier ρ σ A}

theorem holds_defMap (a : Γ ⟶ (L Y).obj) :
    Truth.Holds ρ (a ≫ defMap L Y) ↔ ∃ y : Γ ⟶ Y, a = y ≫ (L Y).defined := by
  rw [defMap, Truth.holds_name, Subobject.mk_factors_iff]
  exact ⟨fun ⟨y, hy⟩ => ⟨y, hy.symm⟩, fun ⟨y, hy⟩ => ⟨y, hy.symm⟩⟩

omit [CartesianMonoidalCategory C] [MonoidalClosed C] in
/-- `def` takes values in `Σ`. -/
theorem defMap_factors : ∃ d : (L Y).obj ⟶ (σ : C), d ≫ σ.arrow = defMap L Y :=
  (admissible_iff_factor ..).mp (L Y).admissible

variable (L) in
/-- `def : L P → Ω` is monotone. -/
def defHom (P : OmegaCat ρ) : obj L P ⟶ Truth.obj ρ :=
  OmegaFunctor.ofArrow (defMap L P.carrier) (by
    intro T s t h
    apply (Truth.relates_iff ..).mpr
    intro S e hs
    rw [← Category.assoc, holds_defMap] at hs ⊢
    obtain ⟨x, hx⟩ := hs
    obtain ⟨y, hy, _⟩ := (relates_iff s t).mp h e x hx
    exact ⟨y, hy⟩)

end Extent

/-! ## The least element of Ω-extents -/

section Bottom

variable (ρ) in
/-- The empty part of `Y`, as the impredicative falsum. -/
abbrev emptyPart (Y : C) : Subobject Y := Truth.falsum ρ Y

instance mono_toUnit_emptyPart (Y : C) : Mono (toUnit (emptyPart ρ Y : C)) := by
  constructor
  intro T a b _
  have hT : Truth.Degenerate ρ T :=
    (Truth.holds_falsum ρ (a ≫ (emptyPart ρ Y).arrow)).mp (Subobject.factors_comp_arrow a)
  have h := hT.factors (equalizerSubobject a b) (𝟙 T)
  rw [equalizerSubobject_factors_iff] at h
  simpa only [Category.id_comp] using h

variable (ρ) in
/-- The partial element with false extent. -/
def bot (Y : C) : 𝟙_ C ⟶ (omegaLift ρ Y).obj :=
  (omegaLift ρ Y).name (toUnit (emptyPart ρ Y : C)) (emptyPart ρ Y).arrow (admissible_all _ _)

/-- `⊥` is defined only in a degenerate context. -/
theorem bot_value (e : T ⟶ 𝟙_ C) (y : T ⟶ Y) :
    e ≫ bot ρ Y = y ≫ (omegaLift ρ Y).defined ↔ Truth.Degenerate ρ T := by
  rw [bot, (omegaLift ρ Y).value_iff ((omegaLift ρ Y).name_pullback ..)]
  constructor
  · rintro ⟨w, -, -⟩
    exact (Truth.holds_falsum ρ (w ≫ (emptyPart ρ Y).arrow)).mp (Subobject.factors_comp_arrow w)
  · intro hT
    have hy : (emptyPart ρ Y).Factors y := hT.factors _ y
    exact ⟨(emptyPart ρ Y).factorThru y hy, toUnit_unique _ _, Subobject.factorThru_arrow ..⟩

/-- `⊥` is least. -/
theorem bot_relates (P : OmegaCat ρ) (s : Γ ⟶ (omegaLift ρ P.carrier).obj) :
    (obj (omegaLift ρ) P).relates (toUnit Γ ≫ bot ρ P.carrier) s := by
  refine (relates_iff _ s).mpr fun T e x hx => ?_
  rw [← Category.assoc, bot_value] at hx
  obtain ⟨y, hy⟩ := (factors_extent (e ≫ s) (𝟙 T)).mp (hx.factors _ _)
  exact ⟨y, by simpa only [Category.id_comp] using hy, hx.factors _ _⟩

end Bottom

/-! ## Lifting as a monad on Ω-categories -/

section Monad

variable (hD : IsDominance ρ σ) (L : ∀ A : C, PartialMapClassifier ρ σ A)

open PartialMapClassifier

variable {L}

omit [CartesianMonoidalCategory C] [MonoidalClosed C] in
/-- The lifted map defines exactly where its argument does, with the image value. -/
theorem map_value (f : Y ⟶ Z) (a : Γ ⟶ (L Y).obj) (z : Γ ⟶ Z) :
    a ≫ (liftingFunctor hD L).map f = z ≫ (L Z).defined ↔
      ∃ y : Γ ⟶ Y, a = y ≫ (L Y).defined ∧ z = y ≫ f := by
  change a ≫ bind hD L (f ≫ (L Z).defined) = _ ↔ _
  rw [bind_value]
  refine exists_congr fun y => and_congr Iff.rfl ⟨fun h => ?_, fun h => ?_⟩
  · exact ((cancel_mono _).mp (by rw [Category.assoc]; exact h)).symm
  · rw [h, Category.assoc]

omit [CartesianMonoidalCategory C] [MonoidalClosed C] in
/-- Multiplication flattens two extents. -/
theorem mult_value (a : Γ ⟶ (L (L Y).obj).obj) (y : Γ ⟶ Y) :
    a ≫ bind hD L (𝟙 (L Y).obj) = y ≫ (L Y).defined ↔
      ∃ b : Γ ⟶ (L Y).obj, a = b ≫ (L (L Y).obj).defined ∧ b = y ≫ (L Y).defined := by
  rw [bind_value]
  simp only [Category.comp_id]

variable (L)

/-- The lifted Ω-functor. -/
def map {P Q : OmegaCat ρ} (f : P ⟶ Q) : obj L P ⟶ obj L Q :=
  OmegaFunctor.ofArrow ((liftingFunctor hD L).map f.arrow) (by
    intro T s t h
    refine (relates_iff _ _).mpr fun S e z hz => ?_
    rw [← Category.assoc, map_value] at hz
    obtain ⟨x, hx, rfl⟩ := hz
    obtain ⟨y, hy, hxy⟩ := (relates_iff s t).mp h e x hx
    exact ⟨y ≫ f.arrow, by rw [← Category.assoc, map_value]; exact ⟨y, hy, rfl⟩,
      f.map_rel hxy⟩)

@[simp] theorem map_arrow {P Q : OmegaCat ρ} (f : P ⟶ Q) :
    (map hD L f).arrow = (liftingFunctor hD L).map f.arrow := rfl

/-- Multiplication `L L P → L P` is monotone. -/
def mult (P : OmegaCat ρ) : obj L (obj L P) ⟶ obj L P :=
  OmegaFunctor.ofArrow (bind hD L (𝟙 (L P.carrier).obj)) (by
    intro T s t h
    refine (relates_iff _ _).mpr fun S e x hx => ?_
    rw [← Category.assoc, mult_value] at hx
    obtain ⟨b, hb, hbx⟩ := hx
    obtain ⟨c, hc, hbc⟩ := (relates_iff s t).mp h e b hb
    rw [hbx, eta_relates_iff] at hbc
    obtain ⟨y, rfl, hxy⟩ := hbc
    exact ⟨y, by rw [← Category.assoc, mult_value]; exact ⟨_, hc, rfl⟩, hxy⟩)

@[simp] theorem mult_arrow (P : OmegaCat ρ) :
    (mult hD L P).arrow = bind hD L (𝟙 (L P.carrier).obj) := rfl

/-- Lifting as an endofunctor of internal Ω-categories. -/
def functor : OmegaCat ρ ⥤ OmegaCat ρ where
  obj P := obj L P
  map f := map hD L f
  map_id P := OmegaFunctor.ext ((liftingFunctor hD L).map_id P.carrier)
  map_comp f g := OmegaFunctor.ext ((liftingFunctor hD L).map_comp f.arrow g.arrow)

/-- §23: lifting is a monad on internal Ω-categories, with the operations of the lifting
monad of §5 on carriers. -/
def monad : Monad (OmegaCat ρ) where
  toFunctor := functor hD L
  η := { app := fun P => eta L P
         naturality := fun _ _ f => OmegaFunctor.ext ((liftingMonad hD L).η.naturality f.arrow) }
  μ := { app := fun P => mult hD L P
         naturality := fun _ _ f => OmegaFunctor.ext ((liftingMonad hD L).μ.naturality f.arrow) }
  assoc P := OmegaFunctor.ext ((liftingMonad hD L).assoc P.carrier)
  left_unit P := OmegaFunctor.ext ((liftingMonad hD L).left_unit P.carrier)
  right_unit P := OmegaFunctor.ext ((liftingMonad hD L).right_unit P.carrier)

@[simp] theorem monad_obj (P : OmegaCat ρ) : (monad hD L).obj P = obj L P := rfl

@[simp] theorem monad_map_arrow {P Q : OmegaCat ρ} (f : P ⟶ Q) :
    ((monad hD L).map f).arrow = (liftingFunctor hD L).map f.arrow := rfl

@[simp] theorem monad_η_arrow (P : OmegaCat ρ) :
    ((monad hD L).η.app P).arrow = (L P.carrier).defined := rfl

@[simp] theorem monad_μ_arrow (P : OmegaCat ρ) :
    ((monad hD L).μ.app P).arrow = bind hD L (𝟙 (L P.carrier).obj) := rfl

end Monad

/-! ## `Σ`-extents among Ω-extents -/

section Comparison

/-- A `Σ`-partial element is an Ω-partial element with the same extent and value. -/
def toOmega (L : ∀ A : C, PartialMapClassifier ρ σ A) (Y : C) :
    (L Y).obj ⟶ (omegaLift ρ Y).obj :=
  (omegaLift ρ Y).name (L Y).defined (𝟙 Y) (admissible_all _ _)

variable {L : ∀ A : C, PartialMapClassifier ρ σ A}

theorem toOmega_value (a : Γ ⟶ (L Y).obj) (y : Γ ⟶ Y) :
    a ≫ toOmega L Y = y ≫ (omegaLift ρ Y).defined ↔ a = y ≫ (L Y).defined := by
  rw [toOmega, (omegaLift ρ Y).value_iff ((omegaLift ρ Y).name_pullback ..)]
  constructor
  · rintro ⟨w, hw, rfl⟩
    simpa only [Category.comp_id] using hw.symm
  · intro h
    exact ⟨y, h.symm, Category.comp_id _⟩

@[simp] theorem defined_toOmega (y : Γ ⟶ Y) :
    (y ≫ (L Y).defined) ≫ toOmega L Y = y ≫ (omegaLift ρ Y).defined :=
  (toOmega_value _ y).mpr rfl

instance mono_toOmega : Mono (toOmega L Y) := by
  constructor
  intro T a b h
  apply (L Y).hom_ext
  intro S e y
  rw [← toOmega_value (L := L) (e ≫ a) y, ← toOmega_value (L := L) (e ≫ b) y, Category.assoc,
    Category.assoc, h]

theorem extent_toOmega (a : Γ ⟶ (L Y).obj) : extent (a ≫ toOmega L Y) = extent a := by
  apply eq_of_holds
  intro T e
  rw [factors_extent, factors_extent]
  simp only [← Category.assoc, toOmega_value]

/-- An Ω-partial element is a `Σ`-partial element exactly when its extent is `Σ`-admissible. -/
theorem exists_toOmega_iff (b : Γ ⟶ (omegaLift ρ Y).obj) :
    (∃ a : Γ ⟶ (L Y).obj, b = a ≫ toOmega L Y) ↔ Admissible ρ σ (extent b) := by
  constructor
  · rintro ⟨a, rfl⟩
    rw [extent_toOmega]
    exact extent_admissible a
  · intro h
    let sq := IsPullback.of_hasPullback (omegaLift ρ Y).defined b
    have hm : Admissible ρ σ (Subobject.mk (pullback.snd (omegaLift ρ Y).defined b)) := by
      rw [← Subobject.pullback_obj_mk sq]
      exact h
    refine ⟨(L Y).name _ (pullback.fst _ _) hm, ?_⟩
    apply (omegaLift ρ Y).hom_ext
    intro T x y
    rw [← Category.assoc, toOmega_value, (L Y).value_iff ((L Y).name_pullback ..)]
    constructor
    · intro hb
      exact ⟨sq.lift y x hb.symm, sq.lift_snd .., sq.lift_fst ..⟩
    · rintro ⟨w, rfl, rfl⟩
      rw [Category.assoc, ← sq.w, Category.assoc]

variable (L) in
/-- The comparison is an order embedding. -/
theorem toOmega_relates_iff (P : OmegaCat ρ) (s t : Γ ⟶ (L P.carrier).obj) :
    (obj (omegaLift ρ) P).relates (s ≫ toOmega L P.carrier) (t ≫ toOmega L P.carrier) ↔
      (obj L P).relates s t := by
  rw [relates_iff, relates_iff]
  simp only [← Category.assoc, toOmega_value]

variable (L) in
/-- `L_Σ P → L_Ω P`, as an Ω-functor. -/
def toOmegaHom (P : OmegaCat ρ) : obj L P ⟶ obj (omegaLift ρ) P :=
  OmegaFunctor.ofArrow (toOmega L P.carrier) fun _ _ _ h => (toOmega_relates_iff L P _ _).mpr h

end Comparison

end Partial

end EffectiveDomainTheory
