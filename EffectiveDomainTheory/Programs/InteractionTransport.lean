import EffectiveDomainTheory.PartialFunctions.Recursion.InteractionCategory

/-!
# Transport of the interaction category along a functor (Theorem 39.2)

`SumComparison F S S'` is a comparison of the chosen finite coproducts of two categories along a
functor `F : K ⥤ K'`. The functor preserves iteration when `F(f‡) = (F f)‡` along the comparison.

* `map_tr`: a functor that preserves coproducts and iteration preserves the coproduct trace.
* `Interaction.mapFunctor`: it induces a functor `Int(K) ⥤ Int(K')`, which keeps both interfaces,
  hence the duals (`mapFunctor_dual`), and preserves the wires (`mapFunctor_diag`).
* `Interaction.mapFunctor_isEquivalence`: if `F` is an equivalence, so is the induced functor.
* `ChosenCoproducts.ofFullyFaithful`, `IterationOperator.ofFullyFaithful`: coproducts and iteration
  are transported to `K` along a fully faithful functor whose image is closed under sums.
-/

noncomputable section

universe u v u' v'

namespace EffectiveDomainTheory

open CategoryTheory

variable {K : Type u} [Category.{v} K] {K' : Type u'} [Category.{v'} K']

/-- A comparison of chosen finite coproducts along a functor. -/
structure SumComparison (F : K ⥤ K') (S : ChosenCoproducts K) (S' : ChosenCoproducts K') where
  /-- `F(X + Y) ≅ F X + F Y`. -/
  iso : ∀ X Y : K, F.obj (S.sum X Y) ≅ S'.sum (F.obj X) (F.obj Y)
  inl_iso : ∀ X Y, F.map (S.inl X Y) ≫ (iso X Y).hom = S'.inl _ _
  inr_iso : ∀ X Y, F.map (S.inr X Y) ≫ (iso X Y).hom = S'.inr _ _

attribute [reassoc (attr := simp)] SumComparison.inl_iso SumComparison.inr_iso

namespace SumComparison

variable {F : K ⥤ K'} {S : ChosenCoproducts K} {S' : ChosenCoproducts K'}
variable (e : SumComparison F S S') {X Y Z W X' Y' U : K}

@[reassoc (attr := simp)] theorem inl_inv (X Y : K) :
    S'.inl _ _ ≫ (e.iso X Y).inv = F.map (S.inl X Y) := by
  rw [← e.inl_iso, Category.assoc, Iso.hom_inv_id, Category.comp_id]

@[reassoc (attr := simp)] theorem inr_inv (X Y : K) :
    S'.inr _ _ ≫ (e.iso X Y).inv = F.map (S.inr X Y) := by
  rw [← e.inr_iso, Category.assoc, Iso.hom_inv_id, Category.comp_id]

theorem map_desc (f : X ⟶ Z) (g : Y ⟶ Z) :
    F.map (S.desc f g) = (e.iso X Y).hom ≫ S'.desc (F.map f) (F.map g) := by
  rw [← Iso.inv_comp_eq]
  refine S'.hom_ext ?_ ?_
  · rw [inl_inv_assoc, ← F.map_comp, S.inl_desc, S'.inl_desc]
  · rw [inr_inv_assoc, ← F.map_comp, S.inr_desc, S'.inr_desc]

theorem inv_map_desc (f : X ⟶ Z) (g : Y ⟶ Z) :
    (e.iso X Y).inv ≫ F.map (S.desc f g) = S'.desc (F.map f) (F.map g) := by
  rw [e.map_desc, Iso.inv_hom_id_assoc]

/-- An arrow between two sums, in the coordinates of the comparison. -/
def conj (f : S.sum X Y ⟶ S.sum Z W) :
    S'.sum (F.obj X) (F.obj Y) ⟶ S'.sum (F.obj Z) (F.obj W) :=
  (e.iso X Y).inv ≫ F.map f ≫ (e.iso Z W).hom

theorem conj_id (X Y : K) : e.conj (𝟙 (S.sum X Y)) = 𝟙 _ := by
  rw [conj, F.map_id, Category.id_comp, Iso.inv_hom_id]

theorem conj_comp (f : S.sum X Y ⟶ S.sum Z W) (g : S.sum Z W ⟶ S.sum X' Y') :
    e.conj (f ≫ g) = e.conj f ≫ e.conj g := by
  simp only [conj, F.map_comp, Category.assoc, Iso.hom_inv_id_assoc]

theorem conj_map (f : X ⟶ Z) (g : Y ⟶ W) :
    e.conj (S.map f g) = S'.map (F.map f) (F.map g) := by
  rw [conj, ChosenCoproducts.map, ← Category.assoc, e.inv_map_desc, S'.desc_comp, F.map_comp,
    F.map_comp, Category.assoc, Category.assoc, e.inl_iso, e.inr_iso]
  rfl

theorem conj_desc_inl (f : S.sum X Y ⟶ S.sum Z W) :
    S'.inl _ _ ≫ e.conj f = F.map (S.inl X Y ≫ f) ≫ (e.iso Z W).hom := by
  rw [conj, inl_inv_assoc, F.map_comp, Category.assoc]

theorem conj_desc_inr (f : S.sum X Y ⟶ S.sum Z W) :
    S'.inr _ _ ≫ e.conj f = F.map (S.inr X Y ≫ f) ≫ (e.iso Z W).hom := by
  rw [conj, inr_inv_assoc, F.map_comp, Category.assoc]

variable {I : IterationOperator S} {I' : IterationOperator S'}

/-- The functor preserves iteration: `F(f‡) = (F f)‡`. -/
def PreservesIteration (I : IterationOperator S) (I' : IterationOperator S') : Prop :=
  ∀ ⦃X Y : K⦄ (f : X ⟶ S.sum Y X),
    F.map (I.iterate f) = I'.iterate (F.map f ≫ (e.iso Y X).hom)

variable {e}

/-- **A functor that preserves coproducts and iteration preserves the trace.** -/
theorem map_tr (h : e.PreservesIteration I I') (f : S.sum X U ⟶ S.sum Y U) :
    F.map (I.tr U f) = I'.tr (F.obj U) (e.conj f) := by
  rw [IterationOperator.tr, IterationOperator.tr, F.map_comp, F.map_comp, e.map_desc, h, F.map_id,
    e.conj_desc_inr, ← Category.assoc (S'.inl _ _), e.conj_desc_inl]
  simp only [F.map_comp, Category.assoc]

end SumComparison

/-! ## The induced functor of interaction categories -/

namespace Interaction

variable {F : K ⥤ K'} {S : ChosenCoproducts K} {S' : ChosenCoproducts K'}
variable {e : SumComparison F S S'} {I : IterationOperator S} {I' : IterationOperator S'}

section Wires

variable (e)

/-- The comparison of a sum of sums. -/
def pairIso (X Y Z W : K) : F.obj (S.sum (S.sum X Y) (S.sum Z W)) ≅
    S'.sum (S'.sum (F.obj X) (F.obj Y)) (S'.sum (F.obj Z) (F.obj W)) where
  hom := (e.iso _ _).hom ≫ S'.map (e.iso X Y).hom (e.iso Z W).hom
  inv := S'.map (e.iso X Y).inv (e.iso Z W).inv ≫ (e.iso _ _).inv
  hom_inv_id := by
    rw [Category.assoc, ← Category.assoc (S'.map _ _), S'.map_map]
    simp [S'.map_id_id]
  inv_hom_id := by
    rw [Category.assoc, Iso.inv_hom_id_assoc, S'.map_map]
    simp [S'.map_id_id]

theorem map_plug (A C' B' B : K) : (pairIso e A C' B' B).inv ≫ F.map (S.plug A C' B' B) ≫
    (pairIso e A B' B C').hom = S'.plug (F.obj A) (F.obj C') (F.obj B') (F.obj B) := by
  simp only [pairIso, ChosenCoproducts.plug]
  refine S'.hom_ext (S'.hom_ext ?_ ?_) (S'.hom_ext ?_ ?_) <;>
    simp [e.map_desc]

theorem map_unplug (B A' D B' : K) : (pairIso e B A' D B').inv ≫ F.map (S.unplug B A' D B') ≫
    (pairIso e D A' B' B).hom = S'.unplug (F.obj B) (F.obj A') (F.obj D) (F.obj B') := by
  simp only [pairIso, ChosenCoproducts.unplug]
  refine S'.hom_ext (S'.hom_ext ?_ ?_) (S'.hom_ext ?_ ?_) <;>
    simp [e.map_desc]

theorem pair_map {X Y Z W X' Y' Z' W' : K} (f : S.sum X Y ⟶ S.sum X' Y')
    (g : S.sum Z W ⟶ S.sum Z' W') : (pairIso e X Y Z W).inv ≫ F.map (S.map f g) ≫
      (pairIso e X' Y' Z' W').hom = S'.map (e.conj f) (e.conj g) := by
  have h := e.conj_map f g
  rw [SumComparison.conj, Iso.inv_comp_eq] at h
  simp only [pairIso, Category.assoc]
  rw [reassoc_of% h, Iso.inv_hom_id_assoc, S'.map_map, S'.map_map]
  rfl

/-- The induced map on arrows of the interaction category preserves composition. -/
theorem conj_link (h : e.PreservesIteration I I') {A A' B B' D D' : K}
    (f : S.sum A B' ⟶ S.sum B A') (g : S.sum B D' ⟶ S.sum D B') :
    e.conj (I.link f g) = I'.link (e.conj f) (e.conj g) := by
  rw [IterationOperator.link, IterationOperator.link, SumComparison.conj,
    SumComparison.map_tr h, I'.tr_both, ← I'.tr_conj (e.iso B' B)]
  refine congrArg (I'.tr _) ?_
  rw [← pair_map e f g, ← map_plug e, ← map_unplug e]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  simp only [SumComparison.conj, pairIso, F.map_comp, Category.assoc]
  rw [← Category.assoc (S'.map (𝟙 _) _), S'.map_map, S'.map_map]
  simp only [Category.id_comp, Category.comp_id]

end Wires

/-- **The functor of interaction categories induced by a functor that preserves coproducts and
iteration.** It keeps both interfaces. -/
def mapFunctor (h : e.PreservesIteration I I') : Interaction I ⥤ Interaction I' where
  obj A := ⟨F.obj A.pos, F.obj A.neg⟩
  map {A B} f := e.conj (X := A.pos) (Y := B.neg) (Z := B.pos) (W := A.neg) f
  map_id A := e.conj_id A.pos A.neg
  map_comp f g := conj_link e h f g

variable (h : e.PreservesIteration I I')

theorem mapFunctor_diag {A B : Interaction I} (φ : A.pos ⟶ B.pos) (ψ : B.neg ⟶ A.neg) :
    (mapFunctor h).map (diag φ ψ : A ⟶ B) = diag (F.map φ) (F.map ψ) :=
  e.conj_map φ ψ

theorem mapFunctor_dual (A : Interaction I) :
    (mapFunctor h).obj (dual A) = dual ((mapFunctor h).obj A) := rfl

instance mapFunctor_faithful [F.Faithful] : (mapFunctor h).Faithful where
  map_injective {A B} f g hfg := by
    change e.conj _ = e.conj _ at hfg
    rw [SumComparison.conj, SumComparison.conj, cancel_epi, cancel_mono] at hfg
    exact F.map_injective hfg

instance mapFunctor_full [F.Full] : (mapFunctor h).Full where
  map_surjective {A B} g := by
    let g' : S'.sum (F.obj A.pos) (F.obj B.neg) ⟶ S'.sum (F.obj B.pos) (F.obj A.neg) := g
    refine ⟨(F.preimage ((e.iso A.pos B.neg).hom ≫ g' ≫ (e.iso B.pos A.neg).inv) :
      S.sum A.pos B.neg ⟶ S.sum B.pos A.neg), ?_⟩
    change e.conj _ = g'
    rw [SumComparison.conj, F.map_preimage]
    simp

instance mapFunctor_essSurj [F.EssSurj] : (mapFunctor h).EssSurj where
  mem_essImage A := ⟨⟨F.objPreimage A.pos, F.objPreimage A.neg⟩,
    ⟨diagIso (F.objObjPreimageIso A.pos) (F.objObjPreimageIso A.neg).symm⟩⟩

/-- **Theorem 39.2, last clause, general form.** An equivalence that preserves coproducts and
iteration induces an equivalence of interaction categories. -/
instance mapFunctor_isEquivalence [F.IsEquivalence] : (mapFunctor h).IsEquivalence where

end Interaction

/-! ## Transport along a fully faithful functor -/

namespace ChosenCoproducts

variable {F : K ⥤ K'} [F.Full] [F.Faithful] (S' : ChosenCoproducts K')
variable (sum : K → K → K) (iso : ∀ X Y, F.obj (sum X Y) ≅ S'.sum (F.obj X) (F.obj Y))
variable (zero : K) (isoZero : F.obj zero ≅ S'.zero)

/-- Chosen finite coproducts transported along a fully faithful functor. -/
def ofFullyFaithful : ChosenCoproducts K where
  sum := sum
  inl X Y := F.preimage (S'.inl _ _ ≫ (iso X Y).inv)
  inr X Y := F.preimage (S'.inr _ _ ≫ (iso X Y).inv)
  desc {X Y Z} f g := F.preimage ((iso X Y).hom ≫ S'.desc (F.map f) (F.map g))
  inl_desc f g := F.map_injective (by simp)
  inr_desc f g := F.map_injective (by simp)
  hom_ext {X Y Z a b} h h' := by
    have k := congrArg F.map h
    have k' := congrArg F.map h'
    simp only [F.map_comp, F.map_preimage, Category.assoc] at k k'
    refine F.map_injective ((cancel_epi (iso X Y).inv).mp (S'.hom_ext k k'))
  zero := zero
  fromZero X := F.preimage (isoZero.hom ≫ S'.fromZero _)
  zero_ext a b := F.map_injective ((cancel_epi isoZero.inv).mp (S'.zero_ext _ _))

/-- The transported coproducts are compared by the given isomorphisms. -/
def comparison : SumComparison F (S'.ofFullyFaithful sum iso zero isoZero) S' where
  iso := iso
  inl_iso X Y := by simp [ofFullyFaithful]
  inr_iso X Y := by simp [ofFullyFaithful]

end ChosenCoproducts

namespace IterationOperator

variable {F : K ⥤ K'} [F.Full] [F.Faithful] {S : ChosenCoproducts K} {S' : ChosenCoproducts K'}
variable (e : SumComparison F S S') (I' : IterationOperator S')

/-- An iteration operator transported along a fully faithful functor that preserves coproducts.
Its value is any arrow whose image is the iteration of the image. -/
def ofFullyFaithful : IterationOperator S where
  iterate {X Y} f := F.preimage (I'.iterate (F.map f ≫ (e.iso Y X).hom))
  fixpoint {X Y} f := F.map_injective (by
    rw [F.map_comp, e.map_desc, F.map_id, F.map_preimage, ← Category.assoc]
    exact I'.fixpoint _)
  naturality {X Y Z} f g := F.map_injective (by
    simp only [F.map_comp, F.map_preimage]
    rw [← I'.naturality, e.map_desc]
    refine congrArg I'.iterate ?_
    simp [S'.desc_comp])
  dinatural {X Y Z} f g := F.map_injective (by
    simp only [F.map_comp, F.map_preimage, e.map_desc, F.map_id]
    have k := I'.dinatural (F.map f ≫ (e.iso Y Z).hom) (F.map g ≫ (e.iso Y X).hom)
    simp only [Category.assoc, S'.desc_comp, e.inl_iso] at k ⊢
    exact k)
  codiagonal {X Y} h := F.map_injective (by
    have k := I'.codiagonal
      (F.map h ≫ (e.iso (S.sum Y X) X).hom ≫ S'.map (e.iso Y X).hom (𝟙 _))
    have n := I'.naturality_map (F.map h ≫ (e.iso (S.sum Y X) X).hom) (e.iso Y X).hom
    rw [Category.assoc] at n
    rw [n] at k
    simp only [F.map_preimage]
    rw [k, F.map_comp, e.map_desc]
    refine congrArg I'.iterate ?_
    simp only [Category.assoc, S'.desc_comp, ChosenCoproducts.map, S'.inl_desc, S'.inr_desc,
      e.inr_iso, F.map_id, Category.id_comp, Category.comp_id])

theorem ofFullyFaithful_preserves :
    e.PreservesIteration (ofFullyFaithful e I') I' := fun X Y f => by
  simp [ofFullyFaithful]

end IterationOperator

end EffectiveDomainTheory
