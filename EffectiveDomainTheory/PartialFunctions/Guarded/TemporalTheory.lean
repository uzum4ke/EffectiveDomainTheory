import EffectiveDomainTheory.PartialFunctions.Guarded.IndexedTheories
import EffectiveDomainTheory.PartialFunctions.Guarded.PriorLater
import EffectiveDomainTheory.PartialFunctions.Guarded.SliceExponentials
import EffectiveDomainTheory.PartialFunctions.Guarded.LaterProducts
import EffectiveDomainTheory.PartialFunctions.Guarded.InverseSlices
import EffectiveDomainTheory.PartialFunctions.Guarded.GuardedSlices

/-!
# The temporal indexed theory (Construction 34.18, Theorem 34.19)

Inverse diagrams `T = Seq(E)` over `X` carry a pre-introspective theory in the sense of
Ramesh (Definitions 2.1 and 2.8):

  `C(X) = T/Prior X`,  `u^{C*} = (Prior u)*`,  `F_X = p_X* : T/X → C(X)`

(`InverseDiagram.temporalTheory`). Theorem 34.19 states:

* **local introspection**: the indexed hom-presheaves between displayed objects are
  representable (`InverseDiagram.temporalTheory_isLocallyIntrospective`). For `A, B ∈ C(X)` the
  representing object is `R_X(Bᴬ)` (`InverseDiagram.displayedHom`), where `Bᴬ` is the exponential
  in the slice over `Prior X` (`InverseDiagram.Slice.expAdj`) and
  `R_X(H) = X ×_{▷ Prior X} ▷H` is the right adjoint of `Prior_X : T/X → T/Prior X` obtained by
  restricting `Prior ⊣ ▷` to commuting triangles, along the unit `ι_X`
  (`InverseDiagram.priorSliceAdj`). The bijection
  `Hom_{T/X}(Y, R_X(Bᴬ)) ≅ Hom_{T/Prior Y}((Prior u)*A, (Prior u)*B)` is natural in `u : Y → X`
  (`InverseDiagram.displayedHomRepresentableBy`);
* **the global interpretation is the identity**: since `Prior 1 = 1`
  (`InverseDiagram.priorTerminal`), `F_1 = p_1*` is the identity under `T/Prior 1 ≃ T`
  (`InverseDiagram.globalInterpretationIso`);
* **the indexed global-element object at `A` is `▷A`**: indexed global elements of `A` over `Y`
  are `Hom_T(Prior Y, A)` (`InverseDiagram.globalElementsEquiv`), represented by `▷A`
  (`InverseDiagram.globalElementsRepresentableBy`);
* **the induced name map is `next_A`**: the transpose of `p_A` is `▷p_A ι_A = next_A`
  (`InverseDiagram.nameMap_eq_next`);
* **unique guarded solutions**: for `h : Z × ▷A → A` there is a unique `h♯ : Z → A` with
  `h ⟨id, next_A h♯⟩ = h♯` (`InverseDiagram.guarded_existsUnique`), natural in `Z`
  (`InverseDiagram.comp_sharp`), with the guarded Conway identities and the guarded cartesian trace
  (`InverseDiagram.guardedFixedPoints`, `InverseDiagram.guardedTrace`);
* **every slice**: the slice of `T` over any `S` has the delay `▷_S = R_S F_S`
  (`InverseDiagram.sliceLaterIso`) and the same rule (`InverseDiagram.sliceFixedPoints`), its
  solutions are preserved by pullback (`InverseDiagram.slice_pullback`), and it has the guarded
  Conway identities and the guarded cartesian trace (`InverseDiagram.sliceTrace`). Diagrams over
  `X` are the slice over `ΔX` (`InverseDiagram.sliceEquivalence`), and there `▷_{ΔX}` is `▷_X`
  (`InverseDiagram.laterSliceIso`).

`InverseDiagram.temporalTheorem` collects the clauses (`InverseDiagram.TemporalTheorem`).
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open IndexedLogic InternalLogic Indexed

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω : C} (ρ : SubobjectRepresentableBy Ω)
variable {X : C} {𝒩 : NumeralObject C}

namespace InverseDiagram

/-! ## Construction 34.18 -/

variable (X 𝒩) in
/-- **The temporal indexed theory** (Construction 34.18): `C(X) = T/Prior X`,
`u^{C*} = (Prior u)*` and `F_X = p_X* : T/X → C(X)`. -/
abbrev temporalTheory : PreIntrospectiveTheory (InverseDiagram 𝒩 X) :=
  PreIntrospectiveTheory.ofPullback (priorPNat X 𝒩)

/-! ## Representability of displayed homs (Theorem 34.19(iii)) -/

section Representability

variable [HasFiniteCoproducts C]

/-- **`R_X(H) = X ×_{▷ Prior X} ▷H`** (Theorem 34.19(iii)): the induced
`Prior_X : T/X → T/Prior X` has the right adjoint `H ↦ X ×_{▷ Prior X} ▷H`, the pullback along the
unit `ι_X`, by restricting `Prior ⊣ ▷` to commuting triangles. -/
def priorSliceAdj (D : InverseDiagram 𝒩 X) :
    Over.post (priorFunctor X 𝒩) ⊣
      Over.post (laterFunctor ρ X 𝒩) ⋙ Over.pullback ((priorLaterAdj ρ X 𝒩).unit.app D) :=
  Over.postAdjunctionLeft (X := D) (priorLaterAdj ρ X 𝒩)

/-- **The displayed hom object `R_X(Bᴬ)`** of `A, B ∈ C(X) = T/Prior X`. -/
def displayedHom {D : InverseDiagram 𝒩 X} (M N : Over (prior D)) : Over D :=
  (Over.post (laterFunctor ρ X 𝒩) ⋙ Over.pullback ((priorLaterAdj ρ X 𝒩).unit.app D)).obj
    ((Slice.expoFunctor ρ M).obj N)

/-- **`R_X(Bᴬ)` represents the indexed hom-presheaf** (Theorem 34.19(iii)): for `u : Y → X`,
`Hom_{T/X}(Y, R_X(Bᴬ)) ≅ Hom_{T/Prior Y}((Prior u)*A, (Prior u)*B)`, naturally in `u`. -/
def displayedHomRepresentableBy {D : InverseDiagram 𝒩 X}
    (M N : (temporalTheory X 𝒩).C.obj ⟨op D⟩) :
    ((temporalTheory X 𝒩).C.presheafHom M N).RepresentableBy (displayedHom ρ M N) :=
  representableBy (priorFunctor X 𝒩) (priorLaterAdj ρ X 𝒩) M N (Slice.expAdj ρ M)

variable (X 𝒩) in
include ρ in
/-- **The temporal theory is locally introspective** (Theorem 34.19). -/
theorem temporalTheory_isLocallyIntrospective : (temporalTheory X 𝒩).IsLocallyIntrospective :=
  isLocallyRepresentable_of_isRepresentable fun _ M N =>
    (displayedHomRepresentableBy ρ M N).isRepresentable

end Representability

/-! ## The global interpretation is the identity -/

section Global

variable [HasFiniteCoproducts C]

variable (X 𝒩) in
/-- **`Prior 1 = 1`**, for the chosen terminal object. -/
def priorTerminal : IsTerminal (prior (⊤_ InverseDiagram 𝒩 X)) :=
  (priorTopIsTerminal X 𝒩).ofIso
    ((priorFunctor X 𝒩).mapIso (terminalIsoIsTerminal (topIsTerminal X 𝒩)).symm)

instance isIso_priorP_terminal : IsIso (priorP (⊤_ InverseDiagram 𝒩 X)) :=
  isIso_of_isTerminal (priorTerminal X 𝒩) terminalIsTerminal _

variable (X 𝒩) in
/-- **The global interpretation is the identity** (Theorem 34.19(iii): `Prior 1 = 1`, so
`F_1 = id`): `S t = p_1*(t → 1)` is `t` itself, over the terminal `Prior 1`. -/
def globalInterpretationIso :
    (temporalTheory X 𝒩).globalInterpretation ≅
      (Over.equivalenceOfIsTerminal (priorTerminal X 𝒩)).inverse :=
  have : IsIso ((priorPNat X 𝒩).app (⊤_ InverseDiagram 𝒩 X)) := isIso_priorP_terminal
  NatIso.ofComponents
    (fun A => Over.isoMk (asIso (pullback.fst _ _)) ((priorTerminal X 𝒩).hom_ext _ _))
    (fun f => by
      apply Over.OverMorphism.ext
      exact pullback.lift_fst _ _ _)

variable (X 𝒩) in
/-- The global interpretation followed by `T/Prior 1 ≃ T` is the identity of `T`. -/
def globalInterpretationForgetIso :
    (temporalTheory X 𝒩).globalInterpretation ⋙ Over.forget _ ≅ 𝟭 _ :=
  Functor.isoWhiskerRight (globalInterpretationIso X 𝒩) _ ≪≫
    (Over.equivalenceOfIsTerminal (priorTerminal X 𝒩)).counitIso

end Global

/-! ## Indexed global elements and the name map -/

section OverTerminal

variable {𝒟 : Type*} [Category 𝒟] [HasPullbacks 𝒟] {P Q : 𝒟} (hP : IsTerminal P)
  (hQ : IsTerminal Q) {Y A : 𝒟} (k : Y ⟶ P) (a : A ⟶ Q) (q : P ⟶ Q)

/-- Over a terminal `P`, arrows `Y ×_P P → A ×_Q P` over `P` (for a terminal `Q`) are arrows
`Y → A`. -/
def overTerminalEquiv :
    (Y ⟶ A) ≃ ((Over.pullback (𝟙 P) ⋙ Over.map (𝟙 P)).obj (Over.mk k) ⟶
      (Over.pullback q).obj (Over.mk a)) where
  toFun v := Over.homMk (pullback.lift (pullback.fst _ _ ≫ v) (pullback.snd _ _)
    (hQ.hom_ext _ _)) (by simp)
  invFun ψ := pullback.lift (𝟙 Y) k (by simp) ≫ ψ.left ≫ pullback.fst a q
  left_inv v := by simp
  right_inv ψ := by
    have e : pullback.fst k (𝟙 P) ≫ pullback.lift (𝟙 Y) k (by simp) = 𝟙 _ := by
      apply pullback.hom_ext
      · simp
      · simp [pullback.condition]
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · simp [reassoc_of% e]
    · exact hP.hom_ext _ _

theorem overTerminalEquiv_apply_left_fst (v : Y ⟶ A) :
    (overTerminalEquiv hP hQ k a q v).left ≫ pullback.fst a q = pullback.fst k (𝟙 P) ≫ v :=
  pullback.lift_fst _ _ _

theorem overTerminalEquiv_comp {Y' : 𝒟} (p : Y' ⟶ Y) (k' : Y' ⟶ P) (hk : p ≫ k = k')
    (v : Y ⟶ A) :
    overTerminalEquiv hP hQ k' a q (p ≫ v) =
      (Over.pullback (𝟙 P) ⋙ Over.map (𝟙 P)).map (Over.homMk p hk : Over.mk k' ⟶ Over.mk k) ≫
        overTerminalEquiv hP hQ k a q v := by
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · simp [overTerminalEquiv]
  · exact hP.hom_ext _ _

end OverTerminal

section GlobalElements

variable [HasFiniteCoproducts C]

variable (X 𝒩) in
/-- The terminal object `1 = (Prior 1 → Prior 1)` of `Glob(C) = T/Prior 1`. -/
abbrev globOne : (temporalTheory X 𝒩).Glob := Over.mk (𝟙 (prior (⊤_ InverseDiagram 𝒩 X)))

/-- `Prior ⊣ ▷` as the bijection `Hom(Y, ▷A) ≅ Hom(Prior Y, A)`. -/
def priorLaterEquiv (Y A : InverseDiagram 𝒩 X) : (Y ⟶ later ρ A) ≃ (prior Y ⟶ A) :=
  ((priorLaterAdj ρ X 𝒩).homEquiv Y A).symm

theorem priorLaterEquiv_comp {Y' Y A : InverseDiagram 𝒩 X} (p : Y' ⟶ Y) (g : Y ⟶ later ρ A) :
    priorLaterEquiv ρ Y' A (p ≫ g) = priorMap p ≫ priorLaterEquiv ρ Y A g :=
  Adjunction.homEquiv_naturality_left_symm _ _ _

/-- The transpose of `p_A` is `next_A`. -/
theorem priorLaterEquiv_next (A : InverseDiagram 𝒩 X) :
    priorLaterEquiv ρ A A (next ρ A) = priorP A := by
  rw [priorLaterEquiv, Equiv.symm_apply_eq]
  exact (priorLaterAdj_homEquiv_priorP ρ A).symm

/-- Arrows into `B → 1` over `1` are arrows into `B`. -/
def overTerminalHomEquiv (T : Over (⊤_ InverseDiagram 𝒩 X)) (B : InverseDiagram 𝒩 X) :
    (T ⟶ Over.mk (terminal.from B)) ≃ (T.left ⟶ B) where
  toFun g := g.left
  invFun f := Over.homMk f (terminal.hom_ext _ _)
  left_inv _ := Over.OverMorphism.ext rfl
  right_inv _ := rfl

/-- **Indexed global elements of `A` over `Y` are `Hom_T(Prior Y, A)`** (Theorem 34.19(iii)):
a displayed arrow `1 → S A` over `Prior Y` is an arrow `Prior Y ×_{Prior 1} 1 → S A` over
`Prior 1`, that is an arrow `Prior Y → A`. -/
def globalElementsEquiv (A : InverseDiagram 𝒩 X) (T : Over (⊤_ InverseDiagram 𝒩 X)) :
    ((temporalTheory X 𝒩).C.presheafHom (globOne X 𝒩)
      ((temporalTheory X 𝒩).globalInterpretation.obj A)).obj (op T) ≃ (prior T.left ⟶ A) :=
  (mapHomEquiv (priorFunctor X 𝒩) T.hom.op.toLoc _ _).trans
    (overTerminalEquiv (priorTerminal X 𝒩) terminalIsTerminal (priorMap T.hom)
      (terminal.from A) (priorP (⊤_ InverseDiagram 𝒩 X))).symm

omit [HasFiniteCoproducts C] in
theorem mapHomEquiv_globalElementsEquiv_symm (A : InverseDiagram 𝒩 X)
    (T : Over (⊤_ InverseDiagram 𝒩 X)) (v : prior T.left ⟶ A) :
    mapHomEquiv (priorFunctor X 𝒩) T.hom.op.toLoc _ _ ((globalElementsEquiv A T).symm v) =
      overTerminalEquiv (priorTerminal X 𝒩) terminalIsTerminal (priorMap T.hom)
        (terminal.from A) (priorP (⊤_ InverseDiagram 𝒩 X)) v :=
  Equiv.apply_symm_apply _ _

/-- **The indexed global-element object at `A` is `▷A`** (Theorem 34.19): indexed global elements
of `A` over `Y` are `Hom_T(Prior Y, A) ≅ Hom_T(Y, ▷A)`, naturally in `Y`. -/
def globalElementsRepresentableBy (A : InverseDiagram 𝒩 X) :
    ((temporalTheory X 𝒩).C.presheafHom (globOne X 𝒩)
      ((temporalTheory X 𝒩).globalInterpretation.obj A)).RepresentableBy
      (Over.mk (terminal.from (later ρ A))) where
  homEquiv {T} := (overTerminalHomEquiv T (later ρ A)).trans
    ((priorLaterEquiv ρ T.left A).trans (globalElementsEquiv A T).symm)
  homEquiv_comp {T₂ T₁} p g := by
    apply (mapHomEquiv (priorFunctor X 𝒩) T₂.hom.op.toLoc _ _).injective
    rw [mapHomEquiv_presheafHom_map]
    simp only [Equiv.trans_apply]
    rw [mapHomEquiv_globalElementsEquiv_symm, mapHomEquiv_globalElementsEquiv_symm]
    change overTerminalEquiv _ _ _ _ _ (priorLaterEquiv ρ _ _ (p.left ≫ g.left)) = _
    rw [priorLaterEquiv_comp]
    exact overTerminalEquiv_comp _ _ _ _ _ _ _
      (((priorFunctor X 𝒩).map_comp _ _).symm.trans (congrArg priorMap (Over.w p))) _

/-- **The global-element correspondent of `next_A` is the name element**: the transpose of `p_A`
is `▷p_A ι_A = next_A` (Theorem 34.19(iii)). -/
theorem globalElementsRepresentableBy_homEquiv_next (A : InverseDiagram 𝒩 X) :
    (globalElementsRepresentableBy ρ A).homEquiv
        (Over.homMk (next ρ A) (terminal.hom_ext _ _) :
          Over.mk (terminal.from A) ⟶ Over.mk (terminal.from (later ρ A))) =
      (temporalTheory X 𝒩).nameElement (globOne X 𝒩) A := by
  apply (mapHomEquiv (priorFunctor X 𝒩) (Over.mk (terminal.from A)).hom.op.toLoc _ _).injective
  simp only [globalElementsRepresentableBy, Equiv.trans_apply]
  rw [mapHomEquiv_globalElementsEquiv_symm]
  change overTerminalEquiv _ _ _ _ _ (priorLaterEquiv ρ A A (next ρ A)) = _
  rw [priorLaterEquiv_next]
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · exact (overTerminalEquiv_apply_left_fst _ _ _ _ _ _).trans
      (PreIntrospectiveTheory.ofPullback_mapHomEquiv_nameElement_fst (priorPNat X 𝒩)
        (globOne X 𝒩) A).symm
  · exact (priorTerminal X 𝒩).hom_ext _ _

/-- **The induced name map is `next_A`** (Theorem 34.19). -/
theorem nameMap_eq_next (A : InverseDiagram 𝒩 X) :
    (temporalTheory X 𝒩).nameMap (globalElementsRepresentableBy ρ A) = next ρ A := by
  rw [PreIntrospectiveTheory.nameMap, ← globalElementsRepresentableBy_homEquiv_next,
    Equiv.symm_apply_apply]
  rfl

end GlobalElements

/-! ## Theorem 34.19 -/

section Theorem

variable [HasFiniteCoproducts C]

attribute [local instance] Over.cartesianMonoidalCategory Over.braidedCategory

variable (X 𝒩) in
/-- **Theorem 34.19 (local introspection and constructed guarded solutions)**, one field for each
clause of the statement. -/
structure TemporalTheorem : Prop where
  /-- "The displayed theory is locally introspective." -/
  locallyIntrospective : (temporalTheory X 𝒩).IsLocallyIntrospective
  /-- The indexed hom-presheaf of `A, B ∈ C(X)` is represented by `R_X(Bᴬ)` (proof, (iii)). -/
  represents_displayedHom : ∀ (D : InverseDiagram 𝒩 X) (M N : (temporalTheory X 𝒩).C.obj ⟨op D⟩),
    Nonempty (((temporalTheory X 𝒩).C.presheafHom M N).RepresentableBy (displayedHom ρ M N))
  /-- "Its global interpretation is the identity." -/
  globalInterpretation_id : Nonempty ((temporalTheory X 𝒩).globalInterpretation ≅
    (Over.equivalenceOfIsTerminal (priorTerminal X 𝒩)).inverse)
  /-- "Its indexed global-element object at `A` is `▷A`, and its induced name map is
  `next_A`." -/
  globalElements : ∀ A : InverseDiagram 𝒩 X,
    ∃ R : ((temporalTheory X 𝒩).C.presheafHom (globOne X 𝒩)
        ((temporalTheory X 𝒩).globalInterpretation.obj A)).RepresentableBy
        (Over.mk (terminal.from (later ρ A))),
      (temporalTheory X 𝒩).nameMap R = next ρ A
  /-- "For every `h : Z × ▷A → A` there is a unique arrow `h♯ : Z → A` satisfying
  `h ⟨id, next_A h♯⟩ = h♯`." -/
  guarded : ∀ {Z A : InverseDiagram 𝒩 X} (h : Z ⊗ later ρ A ⟶ A),
    ∃! g : Z ⟶ A, lift (𝟙 Z) (g ≫ next ρ A) ≫ h = g
  /-- "The construction is natural in `Z`." -/
  natural : ∀ {Z Z' A : InverseDiagram 𝒩 X} (h : Z ⊗ later ρ A ⟶ A) (k : Z' ⟶ Z),
    sharp ρ ((k ▷ later ρ A) ≫ h) = k ≫ sharp ρ h
  /-- The delay in the slice over `S` is `R_S F_S`, which is `S ×_{▷S} ▷A`. -/
  sliceDelay : ∀ S : InverseDiagram 𝒩 X, Nonempty (priorPullback (priorPNat X 𝒩) S ⋙
    priorRight (priorLaterAdj ρ X 𝒩) S ≅ sliceLater ρ X 𝒩 S)
  /-- "The same rule holds in every slice of `T`": for `h : Z ×_S ▷_S A → A` there is a unique
  `h♯ : Z → A` over `S` satisfying `h ⟨id, next_A h♯⟩ = h♯`. -/
  sliceGuarded : ∀ (S : InverseDiagram 𝒩 X) {Z A : Over S}
    (h : Z ⊗ (sliceLater ρ X 𝒩 S).obj A ⟶ A),
    ∃! g : Z ⟶ A, lift (𝟙 Z) (g ≫ pointing (delayedNext (nextNat ρ X 𝒩) S) A) ≫ h = g
  /-- "… coherently under pullback": along `f : Y → S` the solution is the solution of the pulled
  back equation, for the comparison `f* ▷_S A ≅ ▷_Y (f* A)`. -/
  slicePullback : ∀ {Y S : InverseDiagram 𝒩 X} (f : Y ⟶ S) {Z A : Over S}
    (h : Z ⊗ (sliceLater ρ X 𝒩 S).obj A ⟶ A) (g : Z ⟶ A),
    lift (𝟙 Z) (g ≫ pointing (delayedNext (nextNat ρ X 𝒩) S) A) ≫ h = g →
      lift (𝟙 _) ((Over.pullback f).map g ≫ pointing (delayedNext (nextNat ρ X 𝒩) Y) _) ≫
        GuardedFixedPoints.pullbackEquation f h = (Over.pullback f).map g
  /-- Diagrams over `X` are the slice over `ΔX`, where the delay is `▷_X`, and `h♯` commutes with
  substitution in `X`. -/
  constantSlices : (Nonempty (InverseDiagram 𝒩 X ≌ Over (delta X 𝒩)) ∧
      Nonempty (laterFunctor ρ X 𝒩 ⋙ toSlice X 𝒩 ≅
        toSlice X 𝒩 ⋙ sliceLater ρ (𝟙_ C) 𝒩 (delta X 𝒩))) ∧
    ∀ {X' : C} (u : X' ⟶ X) {Z A : InverseDiagram 𝒩 X} (h : Z ⊗ later ρ A ⟶ A),
      baseChangeMap u (sharp ρ h) = sharp ρ (equationBaseChange ρ u h)
  /-- "… and gives the guarded Conway identities" (`GuardedConwayIdentities`), for the operation
  `h ↦ h♯` in `T` and for the unique solutions in every slice. -/
  conway : GuardedConwayIdentities (laterFunctor ρ X 𝒩) (nextNat ρ X 𝒩) (fun h => sharp ρ h) ∧
    ∀ S : InverseDiagram 𝒩 X,
      ∃ K : GuardedFixedPoints (sliceLater ρ X 𝒩 S) (delayedNext (nextNat ρ X 𝒩) S),
        GuardedConwayIdentities (sliceLater ρ X 𝒩 S) (delayedNext (nextNat ρ X 𝒩) S) K.dagger
  /-- "… and a guarded cartesian trace", `Tr(t) = π_B t ⟨id, next_A (π_A t)♯⟩`, in `T` and, with
  the unique solutions there, in every slice. -/
  trace : (∃ K : GuardedTrace (laterFunctor ρ X 𝒩) (nextNat ρ X 𝒩),
      ∀ {Z B : InverseDiagram 𝒩 X} (A : InverseDiagram 𝒩 X) (t : Z ⊗ later ρ A ⟶ B ⊗ A),
        K.trace A t = lift (𝟙 Z) (sharp ρ (t ≫ snd B A) ≫ next ρ A) ≫ t ≫ fst B A) ∧
    ∀ S : InverseDiagram 𝒩 X,
      ∃ (K : GuardedFixedPoints (sliceLater ρ X 𝒩 S) (delayedNext (nextNat ρ X 𝒩) S))
        (R : GuardedTrace (sliceLater ρ X 𝒩 S) (delayedNext (nextNat ρ X 𝒩) S)),
        ∀ {Z B : Over S} (A : Over S) (t : Z ⊗ (sliceLater ρ X 𝒩 S).obj A ⟶ B ⊗ A),
          R.trace A t = lift (𝟙 Z) (K.dagger (t ≫ snd B A) ≫
            pointing (delayedNext (nextNat ρ X 𝒩) S) A) ≫ t ≫ fst B A

variable (X 𝒩) in
/-- **Theorem 34.19.** -/
theorem temporalTheorem : TemporalTheorem ρ X 𝒩 where
  locallyIntrospective := temporalTheory_isLocallyIntrospective ρ X 𝒩
  represents_displayedHom _ M N := ⟨displayedHomRepresentableBy ρ M N⟩
  globalInterpretation_id := ⟨globalInterpretationIso X 𝒩⟩
  globalElements A := ⟨globalElementsRepresentableBy ρ A, nameMap_eq_next ρ A⟩
  guarded h := guarded_existsUnique ρ h
  natural h k := comp_sharp ρ h k
  sliceDelay S := ⟨sliceLaterIso ρ S⟩
  sliceGuarded S _ _ h := ⟨(sliceFixedPoints ρ S).dagger h, (sliceFixedPoints ρ S).fixed h,
    fun g hg => (sliceFixedPoints ρ S).unique h g hg⟩
  slicePullback {Y S} f _ _ h g hg := by
    rw [(sliceFixedPoints ρ S).unique h g hg, slice_pullback]
    exact (sliceFixedPoints ρ Y).fixed _
  constantSlices := ⟨⟨⟨sliceEquivalence X 𝒩⟩, ⟨laterSliceIso ρ X 𝒩⟩⟩,
    fun u _ _ h => baseChange_sharp ρ u h⟩
  conway := ⟨(guardedFixedPoints ρ X 𝒩).conway,
    fun S => ⟨sliceFixedPoints ρ S, (sliceFixedPoints ρ S).conway⟩⟩
  trace := ⟨⟨guardedTrace ρ X 𝒩, fun _ _ => rfl⟩,
    fun S => ⟨sliceFixedPoints ρ S, sliceTrace ρ S, fun _ _ => rfl⟩⟩

end Theorem

end InverseDiagram

end EffectiveDomainTheory
