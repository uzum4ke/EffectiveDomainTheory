import EffectiveDomainTheory.RoundedComparison

/-!
# The adequacy square of searchable presentations (Part I, Theorem 5.22)

*Kleisli splitting.* A searchable presentation `(B, r)` has the Kleisli idempotent
`r_J : B → JΣ B`. Splitting it in `AΣ` gives the fixed algebra `A_r = {I ∈ JΣ B | r# I = I}`.
A positive rounded matrix `m` is a rounded `JΣ`-Kleisli arrow (Proposition 4.43); on fixed
algebras it gives the restriction of its extension (`splitMap`). This is defined without the
semantic completion. It is the functor `kleisliSplitting`.

*The comparison.* Proposition 4.43 identifies `splitMap m` with `PtΣ(D_m)` through the
identification `A_r ≅ PtΣ D_r` of Lemma 4.42 (`splitMap_comm`). Hence `kleisliSplitting` is a
functor, and the square

  `kleisliSplitting ≅ D_(-) ⋙ PtΣ`

commutes up to its canonical comparison isomorphism (`splittingComparison`). Both composites
are fully faithful (Theorem 4.46 and Proposition 4.43).

*The four corners.* Fix a property `M` of basis carriers (in `RT(B, A)`, modesty).
- `ApOf hD M`: searchable presentations with basis in `M`, and positive rounded matrices.
- `SearchOf hD M`: the effective dcpos isomorphic to some `D_r` with basis in `M`, a full
  subcategory of `EDcpoΣ`.
- `SplitOf hD M`: the `JΣ`-algebras isomorphic to some `A_r` with basis in `M`, a full
  subcategory of `AΣ`.

Completion `semanticOf` and Kleisli splitting `splittingOf` are equivalences onto these.
`PtΣ` restricts to `pointsOf`, which is an equivalence because the square commutes
(`squareComparison`). Essential surjectivity of the right and lower edges is the defining
splitting property of `SplitOf`.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits CategoryTheory.Idempotents
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality IndexedLogic InternalLogic

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω Γ : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}

/-- Conjugating a functor by isomorphisms preserves identities. -/
private theorem conj_map_id {D E : Type*} [Category D] [Category E] (G : D ⥤ E) {obj : D → E}
    (e : ∀ X, obj X ≅ G.obj X) (X : D) : (e X).hom ≫ G.map (𝟙 X) ≫ (e X).inv = 𝟙 _ := by
  simp

/-- Conjugating a functor by isomorphisms preserves composition. -/
private theorem conj_map_comp {D E : Type*} [Category D] [Category E] (G : D ⥤ E) {obj : D → E}
    (e : ∀ X, obj X ≅ G.obj X) {X Y Z : D} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (e X).hom ≫ G.map (f ≫ g) ≫ (e Z).inv =
      ((e X).hom ≫ G.map f ≫ (e Y).inv) ≫ ((e Y).hom ≫ G.map g ≫ (e Z).inv) := by
  simp

namespace SearchablePresentation

open ApproximationPresentation

variable (hD : IsDominance ρ σ)

/-! ## Kleisli splitting -/

/-- The algebra map `A_r → A_s` of a positive rounded matrix: the extension of the rounded
`JΣ`-Kleisli arrow, restricted to the fixed algebras. -/
def splitMap {P Q : SearchablePresentation hD} (m : P ⟶ Q) :
    (fixedSplitting hD P.searchable).obj ⟶ (fixedSplitting hD Q.searchable).obj :=
  (fixedSplitting hD P.searchable).inclusion ≫
    (Admitted.doctrine ρ σ).extendFree
      ((roundedKleisliEquiv P.pres Q.pres hD P.searchable Q.searchable).symm m).1 ≫
    (fixedSplitting hD Q.searchable).project

/-- Proposition 4.43: the algebra map of a matrix is the one attached to its completed map. -/
theorem splitMap_eq_fixedEquiv {P Q : SearchablePresentation hD} (m : P ⟶ Q) :
    splitMap hD m =
      P.pres.fixedEquiv Q.pres hD P.searchable Q.searchable ((toEffective hD).map m) := by
  rw [fixedEquiv_apply]
  have h : P.pres.effectiveEquiv Q.pres hD P.searchable Q.searchable ((toEffective hD).map m) =
      m := toEffectiveFullyFaithful.preimage_map m
  rw [h]
  rfl

/-- **Proposition 4.43**, through Lemma 4.42: the algebra map of a matrix `m` is `PtΣ(D_m)`. -/
theorem splitMap_comm {P Q : SearchablePresentation hD} (m : P ⟶ Q) :
    splitMap hD m ≫ (fixedAlgebraIso hD Q.searchable).hom =
      (fixedAlgebraIso hD P.searchable).hom ≫
        (pointComparison hD).map ((toEffective hD).map m) := by
  rw [splitMap_eq_fixedEquiv]
  exact fixedEquiv_comm hD P.searchable Q.searchable _

theorem splitMap_eq {P Q : SearchablePresentation hD} (m : P ⟶ Q) :
    splitMap hD m = (fixedAlgebraIso hD P.searchable).hom ≫
      (pointComparison hD).map ((toEffective hD).map m) ≫
        (fixedAlgebraIso hD Q.searchable).inv := by
  rw [← Category.assoc, ← splitMap_comm, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- **Kleisli splitting**: each searchable presentation to the fixed algebra `A_r` of its
`JΣ`-Kleisli idempotent, each positive rounded matrix to the restriction of its extension. -/
def kleisliSplitting : SearchablePresentation hD ⥤ (Admitted.monad ρ σ).Algebra where
  obj P := (fixedSplitting hD P.searchable).obj
  map m := splitMap hD m
  map_id P := by
    rw [splitMap_eq]
    exact conj_map_id (toEffective hD ⋙ pointComparison hD)
      (fun P => fixedAlgebraIso hD P.searchable) P
  map_comp m n := by
    rw [splitMap_eq, splitMap_eq, splitMap_eq]
    exact conj_map_comp (toEffective hD ⋙ pointComparison hD)
      (fun P => fixedAlgebraIso hD P.searchable) m n

@[simp] theorem kleisliSplitting_map {P Q : SearchablePresentation hD} (m : P ⟶ Q) :
    (kleisliSplitting hD).map m = splitMap hD m := rfl

/-- **Theorem 5.22**, commutativity: Kleisli splitting is `PtΣ ∘ D_(-)` up to the canonical
comparison `A_r ≅ PtΣ D_r` of Lemma 4.42. -/
def splittingComparison : kleisliSplitting hD ≅ toEffective hD ⋙ pointComparison hD :=
  NatIso.ofComponents (fun P => fixedAlgebraIso hD P.searchable) fun m => splitMap_comm hD m

instance : (toEffective hD ⋙ pointComparison hD).Faithful where
  map_injective {P Q} _ _ h :=
    (toEffective hD).map_injective
      ((ApproximationPresentation.pointComparison_map_bijective hD P.searchable
        Q.searchable).1 h)

instance : (toEffective hD ⋙ pointComparison hD).Full where
  map_surjective {P Q} g := by
    obtain ⟨f, hf⟩ :=
      (ApproximationPresentation.pointComparison_map_bijective hD P.searchable Q.searchable).2 g
    exact ⟨(toEffective hD).preimage f, by simpa only [Functor.comp_map, Functor.map_preimage]
      using hf⟩

instance : (kleisliSplitting hD).Faithful :=
  Functor.Faithful.of_iso (splittingComparison hD).symm

instance : (kleisliSplitting hD).Full :=
  Functor.Full.of_iso (splittingComparison hD).symm

/-! ## The four corners -/

variable (M : ObjectProperty C)

/-- `Ap_Σ,M`: searchable presentations with basis in `M`, and their positive rounded
matrices. -/
abbrev ApOf := ObjectProperty.FullSubcategory fun P : SearchablePresentation hD =>
  M P.pres.B.carrier

/-- `Search_Σ,M`: the full subcategory of `EDcpoΣ` on the completions `D_r` with basis in `M`,
up to isomorphism. -/
abbrev SearchOf := ObjectProperty.FullSubcategory fun D : EffectiveDcpo ρ σ =>
  ∃ P : SearchablePresentation hD, M P.pres.B.carrier ∧ Nonempty ((toEffective hD).obj P ≅ D)

/-- `A_Σ,sp`: the full subcategory of `AΣ` on the splittings `A_r` with basis in `M`, up to
isomorphism. -/
abbrev SplitOf := ObjectProperty.FullSubcategory fun X : (Admitted.monad ρ σ).Algebra =>
  ∃ P : SearchablePresentation hD, M P.pres.B.carrier ∧
    Nonempty ((kleisliSplitting hD).obj P ≅ X)

/-- The semantic completion `D_(-)` on presentations with basis in `M`. -/
def semanticOf : ApOf hD M ⥤ SearchOf hD M :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ toEffective hD)
    fun P => ⟨P.obj, P.property, ⟨Iso.refl _⟩⟩

/-- Kleisli splitting on presentations with basis in `M`. -/
def splittingOf : ApOf hD M ⥤ SplitOf hD M :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ kleisliSplitting hD)
    fun P => ⟨P.obj, P.property, ⟨Iso.refl _⟩⟩

/-- `PtΣ` on the completions with basis in `M`. -/
def pointsOf : SearchOf hD M ⥤ SplitOf hD M :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ pointComparison hD) fun D => by
    obtain ⟨P, hP, ⟨e⟩⟩ := D.property
    exact ⟨P, hP, ⟨(splittingComparison hD).app P ≪≫ (pointComparison hD).mapIso e⟩⟩

instance : (semanticOf hD M).Full := by
  have : (ObjectProperty.ι (fun P : SearchablePresentation hD => M P.pres.B.carrier) ⋙
    toEffective hD).Full := inferInstance
  exact ObjectProperty.instFullFullSubcategoryLift _ _ _

instance : (semanticOf hD M).Faithful := by
  have : (ObjectProperty.ι (fun P : SearchablePresentation hD => M P.pres.B.carrier) ⋙
    toEffective hD).Faithful := inferInstance
  exact ObjectProperty.instFaithfulFullSubcategoryLift _ _ _

instance : (semanticOf hD M).EssSurj where
  mem_essImage D := by
    obtain ⟨P, hP, ⟨e⟩⟩ := D.property
    exact ⟨⟨P, hP⟩, ⟨ObjectProperty.isoMk _ e⟩⟩

instance : (semanticOf hD M).IsEquivalence where

instance : (splittingOf hD M).Full := by
  have : (ObjectProperty.ι (fun P : SearchablePresentation hD => M P.pres.B.carrier) ⋙
    kleisliSplitting hD).Full := inferInstance
  exact ObjectProperty.instFullFullSubcategoryLift _ _ _

instance : (splittingOf hD M).Faithful := by
  have : (ObjectProperty.ι (fun P : SearchablePresentation hD => M P.pres.B.carrier) ⋙
    kleisliSplitting hD).Faithful := inferInstance
  exact ObjectProperty.instFaithfulFullSubcategoryLift _ _ _

/-- Essential surjectivity is the defining splitting property of `A_Σ,sp`. -/
instance : (splittingOf hD M).EssSurj where
  mem_essImage X := by
    obtain ⟨P, hP, ⟨e⟩⟩ := X.property
    exact ⟨⟨P, hP⟩, ⟨ObjectProperty.isoMk _ e⟩⟩

instance : (splittingOf hD M).IsEquivalence where

/-- **Theorem 5.22**, the square on presentations with basis in `M`: Kleisli splitting is the
semantic completion followed by `PtΣ`, up to the canonical comparison `A_r ≅ PtΣ D_r`. -/
def squareComparison : splittingOf hD M ≅ semanticOf hD M ⋙ pointsOf hD M :=
  NatIso.ofComponents (fun P => ObjectProperty.isoMk _ ((splittingComparison hD).app P.obj))
    fun m => ObjectProperty.hom_ext _ ((splittingComparison hD).hom.naturality m.hom)

/-- `PtΣ` is an equivalence on the completions with basis in `M`, since the other three edges of
the square are. -/
instance : (pointsOf hD M).IsEquivalence := by
  have e : (semanticOf hD M).asEquivalence.inverse ⋙ splittingOf hD M ≅ pointsOf hD M :=
    Functor.isoWhiskerLeft _ (squareComparison hD M) ≪≫ (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (semanticOf hD M).asEquivalence.counitIso _ ≪≫
        Functor.leftUnitor _
  exact Functor.isEquivalence_of_iso e

/-- **Theorem 5.22**, left edge: completion identifies presentations with basis in `M` with
`Search_Σ,M` (Theorem 4.46). -/
def semanticEquiv : ApOf hD M ≌ SearchOf hD M := (semanticOf hD M).asEquivalence

/-- **Theorem 5.22**, right edge: Kleisli splitting identifies them with `A_Σ,sp`. -/
def splittingEquiv : ApOf hD M ≌ SplitOf hD M := (splittingOf hD M).asEquivalence

/-- **Theorem 5.22**, lower edge: `PtΣ` identifies `Search_Σ,M` with `A_Σ,sp`. -/
def pointsEquiv : SearchOf hD M ≌ SplitOf hD M := (pointsOf hD M).asEquivalence

end SearchablePresentation

end EffectiveDomainTheory
