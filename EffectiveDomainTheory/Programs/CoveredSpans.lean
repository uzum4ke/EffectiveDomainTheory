import EffectiveDomainTheory.Programs.PresentationEnhancement
import EffectiveDomainTheory.Programs.PresentationFibration
import EffectiveDomainTheory.PartialFunctions.Slices.SlicePullback
import EffectiveDomainTheory.PartialFunctions.Slices.SliceRegular

/-!
# Covered spans and the refinement quotient (Proposition 38.3, Theorem 38.4)

A name presentation `q : C ↠ X` (an object of `Pres C`) need not be projective. To implement a
map `f : X → Y` between presentations `q` and `r : D ↠ Y` we then pass to a regular-epimorphic
refinement of the source names instead of lifting on `C` itself.

* `CoveredSpan P Q`: a span `P.names ←p− R −h→ Q.names` with `p` regular epic and `r ∘ h`
  equalizing the kernel pair of `q ∘ p`. Its denotation `denote : P.base ⟶ Q.base` is the unique
  map with `q ∘ p ∘ denote = r ∘ h` (`denote_spec`, `denote_unique`).
* `canonical f`: the cartesian span `C ×_Y D`, formed from `q ≫ f` and `r`, of
  **Proposition 38.3**. It denotes `f`, its first projection is regular epic, and it is universal
  among implementations over a refinement of `C` (`canonical_lift`). Composing two canonical spans
  refines the canonical span of the composite (`canonicalCompRefine`).
* `Agree`: agreement of interpreted outputs after a common regular-epimorphic refinement. Two
  spans agree exactly when they have the same denotation (`agree_iff`).
* `CovPres C`: presentations with arrows the covered spans modulo `Agree`, composed by pullback
  over the middle name object. `den : CovPres C ⥤ C` is an equivalence (`den_isEquivalence`):
  **Theorem 38.4**. No splitting of a cover and no projectivity is used: the proof needs only a
  regular category. Since an exact category is regular, this covers the manuscript's setting.
* `mapFunctor G`: a functor preserving regular epimorphisms induces a functor on covered spans,
  compatible with denotation, with identity components (`mapFunctorDenIso`). Base change between
  slices preserves regular epimorphisms (`isRegularEpi_reindex_map`), which gives the
  compatibility with parameter pullback (`reindexFunctor`, `reindexFunctorDenIso`).
* `projComparison`: on projective presentations the quotient agrees with the semantic quotient
  `PresOver.semFunctor` of `PresentationEnhancement`. An implementation `φ` goes to the span
  `(𝟙, φ.names)` (`CoveredSpan.ofImplementation`). The comparison is fully faithful, commutes with
  denotation (`projComparisonDenIso`), and is an equivalence when there are enough projectives.
* `CovPresOver F`, for a functor `F : B ⥤ C` such as the points functor of effective domains:
  presentations over `F`, with arrows a semantic arrow `f` retained together with a class of
  covered spans denoting `F f`. The class is determined by `f`, so the projection to `B` is an
  equivalence (`proj_isEquivalence`). No projectivity is used: this is **Theorem 38.21(iv)**, and
  the categorical content of **Theorem 39.1(4)**. When `F` is faithful the semantic component is
  detected by the denotation of the span (`hom_ext_of_faithful`). On projective presentations it
  agrees with the semantic quotient `PresOver.semFunctor F` (`retainedComparison`,
  `retainedComparisonProjIso`).
-/

noncomputable section

universe u v u' v'

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Regular C]

/-- A covered span from the presentation `P` to `Q` (Theorem 38.4): a regular-epimorphic
refinement `leg : apex ↠ P.names` and a map `out : apex → Q.names` whose interpretation equalizes
the kernel pair of the refined source interpretation `leg ≫ P.cover`. -/
structure CoveredSpan (P Q : Pres C) where
  /-- The refined object of source names. -/
  apex : C
  /-- The refinement of the source names. -/
  leg : apex ⟶ P.names
  isRegularEpi_leg : IsRegularEpi leg
  /-- The output names. -/
  out : apex ⟶ Q.names
  /-- The interpreted output is constant on the kernel pair of the refined source cover. -/
  descends : pullback.fst (leg ≫ P.cover) (leg ≫ P.cover) ≫ out ≫ Q.cover =
    pullback.snd (leg ≫ P.cover) (leg ≫ P.cover) ≫ out ≫ Q.cover

attribute [instance] CoveredSpan.isRegularEpi_leg

namespace CoveredSpan

variable {P Q R : Pres C}

/-- The denotation of a covered span: the unique descent of `out ≫ Q.cover` along `leg ≫ P.cover`
(Lemma 2.2). -/
def denote (s : CoveredSpan P Q) : P.base ⟶ Q.base :=
  (IsKernelPair.toCoequalizer' (IsKernelPair.of_hasPullback (s.leg ≫ P.cover))).desc
    (Cofork.ofπ (s.out ≫ Q.cover) s.descends)

theorem denote_spec (s : CoveredSpan P Q) : s.leg ≫ P.cover ≫ s.denote = s.out ≫ Q.cover := by
  rw [← Category.assoc]
  exact Cofork.IsColimit.π_desc
    (IsKernelPair.toCoequalizer' (IsKernelPair.of_hasPullback (s.leg ≫ P.cover)))

theorem denote_unique (s : CoveredSpan P Q) {f : P.base ⟶ Q.base}
    (h : s.leg ≫ P.cover ≫ f = s.out ≫ Q.cover) : f = s.denote := by
  refine (cancel_epi (s.leg ≫ P.cover)).mp ?_
  simp only [Category.assoc]
  rw [h, denote_spec]

omit [Regular C] in
/-- An arrow that factors through `e` equalizes the kernel pair of `e`. -/
theorem kernelPair_eq_of_factor [HasPullbacks C] {T X Y : C} (e : T ⟶ X) {o : T ⟶ Y} (f : X ⟶ Y)
    (h : e ≫ f = o) : pullback.fst e e ≫ o = pullback.snd e e ≫ o := by
  subst h
  rw [← Category.assoc, pullback.condition, Category.assoc]

/-- A span whose interpreted output factors through the refined source cover is covered. -/
def ofFactor (apex : C) (leg : apex ⟶ P.names) [IsRegularEpi leg] (out : apex ⟶ Q.names)
    (f : P.base ⟶ Q.base) (h : leg ≫ P.cover ≫ f = out ≫ Q.cover) : CoveredSpan P Q where
  apex := apex
  leg := leg
  isRegularEpi_leg := inferInstance
  out := out
  descends := kernelPair_eq_of_factor _ f (by rw [Category.assoc, h])

theorem denote_ofFactor (apex : C) (leg : apex ⟶ P.names) [IsRegularEpi leg]
    (out : apex ⟶ Q.names) (f : P.base ⟶ Q.base) (h : leg ≫ P.cover ≫ f = out ≫ Q.cover) :
    (ofFactor apex leg out f h).denote = f :=
  ((ofFactor apex leg out f h).denote_unique h).symm

/-- **Proposition 38.3.** The canonical implementation of `f` after refinement: the cartesian
span `C ×_Y D`, formed from `q ≫ f` and `r`. Its first projection is regular epic because `r` is. -/
def canonical (P Q : Pres C) (f : P.base ⟶ Q.base) : CoveredSpan P Q :=
  ofFactor (pullback (P.cover ≫ f) Q.cover) (pullback.fst (P.cover ≫ f) Q.cover)
    (pullback.snd (P.cover ≫ f) Q.cover) f pullback.condition

@[simp]
theorem canonical_leg (P Q : Pres C) (f : P.base ⟶ Q.base) :
    (canonical P Q f).leg = pullback.fst (P.cover ≫ f) Q.cover := rfl

@[simp]
theorem canonical_out (P Q : Pres C) (f : P.base ⟶ Q.base) :
    (canonical P Q f).out = pullback.snd (P.cover ≫ f) Q.cover := rfl

@[simp]
theorem denote_canonical (P Q : Pres C) (f : P.base ⟶ Q.base) : (canonical P Q f).denote = f :=
  denote_ofFactor _ _ _ _ _

/-- **Proposition 38.3**, universality: every implementation of `f` on names `a : T → C` factors
uniquely through the canonical span. -/
theorem canonical_lift (P Q : Pres C) (f : P.base ⟶ Q.base) {T : C} (a : T ⟶ P.names)
    (b : T ⟶ Q.names) (h : a ≫ P.cover ≫ f = b ≫ Q.cover) :
    ∃! k : T ⟶ (canonical P Q f).apex,
      k ≫ (canonical P Q f).leg = a ∧ k ≫ (canonical P Q f).out = b := by
  refine ⟨pullback.lift a b h, ⟨pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩,
    fun k ⟨h₁, h₂⟩ => ?_⟩
  exact pullback.hom_ext (by rw [pullback.lift_fst]; exact h₁)
    (by rw [pullback.lift_snd]; exact h₂)

/-- The composite of two covered spans: pullback over the middle name object. -/
def comp (s : CoveredSpan P Q) (t : CoveredSpan Q R) : CoveredSpan P R :=
  ofFactor (pullback s.out t.leg) (pullback.fst s.out t.leg ≫ s.leg)
    (pullback.snd s.out t.leg ≫ t.out) (s.denote ≫ t.denote) (by
      calc (pullback.fst s.out t.leg ≫ s.leg) ≫ P.cover ≫ s.denote ≫ t.denote
          = pullback.fst s.out t.leg ≫ (s.leg ≫ P.cover ≫ s.denote) ≫ t.denote := by
            simp only [Category.assoc]
        _ = pullback.fst s.out t.leg ≫ s.out ≫ Q.cover ≫ t.denote := by
            rw [s.denote_spec]; simp only [Category.assoc]
        _ = pullback.snd s.out t.leg ≫ t.leg ≫ Q.cover ≫ t.denote := by
            rw [← Category.assoc, pullback.condition, Category.assoc]
        _ = (pullback.snd s.out t.leg ≫ t.out) ≫ R.cover := by
            rw [t.denote_spec, Category.assoc])

@[simp]
theorem denote_comp (s : CoveredSpan P Q) (t : CoveredSpan Q R) :
    (s.comp t).denote = s.denote ≫ t.denote :=
  denote_ofFactor _ _ _ _ _

/-- **Proposition 38.3**, composition: the composite of the canonical spans of `f` and `g`
refines the canonical span of `f ≫ g`, over the source names and the output names. -/
def canonicalCompRefine (f : P.base ⟶ Q.base) (g : Q.base ⟶ R.base) :
    ((canonical P Q f).comp (canonical Q R g)).apex ⟶ (canonical P R (f ≫ g)).apex :=
  pullback.lift ((canonical P Q f).comp (canonical Q R g)).leg
    ((canonical P Q f).comp (canonical Q R g)).out (by
      have k := ((canonical P Q f).comp (canonical Q R g)).denote_spec
      rw [denote_comp, denote_canonical, denote_canonical] at k
      exact k)

theorem canonicalCompRefine_leg (f : P.base ⟶ Q.base) (g : Q.base ⟶ R.base) :
    canonicalCompRefine f g ≫ (canonical P R (f ≫ g)).leg =
      ((canonical P Q f).comp (canonical Q R g)).leg :=
  pullback.lift_fst _ _ _

theorem canonicalCompRefine_out (f : P.base ⟶ Q.base) (g : Q.base ⟶ R.base) :
    canonicalCompRefine f g ≫ (canonical P R (f ≫ g)).out =
      ((canonical P Q f).comp (canonical Q R g)).out :=
  pullback.lift_snd _ _ _

/-- The identity span. -/
def id (P : Pres C) : CoveredSpan P P :=
  ofFactor P.names (𝟙 P.names) (𝟙 P.names) (𝟙 P.base) (by simp)

@[simp]
theorem denote_id (P : Pres C) : (id P).denote = 𝟙 P.base :=
  denote_ofFactor _ _ _ _ _

/-- Two covered spans agree when, after a common regular-epimorphic refinement of their apexes
over the source names, their interpreted outputs agree (Theorem 38.4). -/
def Agree (s t : CoveredSpan P Q) : Prop :=
  ∃ (T : C) (a : T ⟶ s.apex) (b : T ⟶ t.apex), IsRegularEpi a ∧ IsRegularEpi b ∧
    a ≫ s.leg = b ≫ t.leg ∧ a ≫ s.out ≫ Q.cover = b ≫ t.out ≫ Q.cover

/-- **Theorem 38.4**, faithfulness: two covered spans agree after a common refinement exactly
when they have the same denotation. -/
theorem agree_iff (s t : CoveredSpan P Q) : Agree s t ↔ s.denote = t.denote := by
  constructor
  · rintro ⟨T, a, b, ha, hb, hleg, hout⟩
    refine (cancel_epi (a ≫ s.leg ≫ P.cover)).mp ?_
    calc (a ≫ s.leg ≫ P.cover) ≫ s.denote = a ≫ s.out ≫ Q.cover := by
          rw [Category.assoc, Category.assoc, denote_spec]
      _ = b ≫ t.out ≫ Q.cover := hout
      _ = (b ≫ t.leg ≫ P.cover) ≫ t.denote := by
          rw [Category.assoc, Category.assoc, denote_spec]
      _ = (a ≫ s.leg ≫ P.cover) ≫ t.denote := by
          simp only [Category.assoc]
          rw [← Category.assoc a s.leg, hleg, Category.assoc]
  · intro h
    refine ⟨pullback s.leg t.leg, pullback.fst _ _, pullback.snd _ _, inferInstance, inferInstance,
      pullback.condition, ?_⟩
    rw [← denote_spec, ← denote_spec, h, ← Category.assoc, ← Category.assoc (pullback.snd _ _),
      pullback.condition]

instance setoid (P Q : Pres C) : Setoid (CoveredSpan P Q) where
  r := Agree
  iseqv := by
    refine ⟨fun s => (agree_iff s s).mpr rfl, fun h => ?_, fun h k => ?_⟩
    · exact (agree_iff _ _).mpr ((agree_iff _ _).mp h).symm
    · exact (agree_iff _ _).mpr (((agree_iff _ _).mp h).trans ((agree_iff _ _).mp k))

end CoveredSpan

variable (C) in
/-- **Theorem 38.4.** Regular-epimorphic name presentations, with arrows the covered spans modulo
agreement after a common refinement. -/
structure CovPres where
  /-- The underlying name presentation. -/
  pres : Pres C

namespace CovPres

open CoveredSpan

variable {P Q R : CovPres C}

/-- The class of a covered span. -/
abbrev Hom (P Q : CovPres C) := Quotient (CoveredSpan.setoid P.pres Q.pres)

/-- The denotation of a class of covered spans. -/
def Hom.denote (φ : Hom P Q) : P.pres.base ⟶ Q.pres.base :=
  Quotient.lift CoveredSpan.denote (fun s t h => (agree_iff s t).mp h) φ

@[simp]
theorem Hom.denote_mk (s : CoveredSpan P.pres Q.pres) : Hom.denote (⟦s⟧ : Hom P Q) = s.denote := rfl

theorem Hom.denote_injective : Function.Injective (Hom.denote (P := P) (Q := Q)) := by
  intro φ ψ h
  induction φ using Quotient.ind
  induction ψ using Quotient.ind
  exact Quotient.sound ((agree_iff _ _).mpr h)

instance : Category (CovPres C) where
  Hom := Hom
  id P := ⟦CoveredSpan.id P.pres⟧
  comp φ ψ := Quotient.map₂ CoveredSpan.comp (fun s s' h t t' k => by
    change Agree _ _
    rw [agree_iff, denote_comp, denote_comp, (agree_iff _ _).mp h, (agree_iff _ _).mp k]) φ ψ
  id_comp φ := by
    induction φ using Quotient.ind
    refine Quotient.sound ((agree_iff _ _).mpr ?_)
    simp
  comp_id φ := by
    induction φ using Quotient.ind
    refine Quotient.sound ((agree_iff _ _).mpr ?_)
    simp
  assoc φ ψ χ := by
    induction φ using Quotient.ind
    induction ψ using Quotient.ind
    induction χ using Quotient.ind
    refine Quotient.sound ((agree_iff _ _).mpr ?_)
    simp

theorem hom_denote_id (P : CovPres C) : Hom.denote (𝟙 P) = 𝟙 P.pres.base := denote_id P.pres

theorem hom_denote_comp (φ : P ⟶ Q) (ψ : Q ⟶ R) :
    Hom.denote (φ ≫ ψ) = Hom.denote φ ≫ Hom.denote ψ := by
  induction φ using Quotient.ind
  induction ψ using Quotient.ind
  exact denote_comp _ _

variable (C) in
/-- **Theorem 38.4.** Denotation of covered spans. -/
def den : CovPres C ⥤ C where
  obj P := P.pres.base
  map := Hom.denote
  map_id := hom_denote_id
  map_comp := hom_denote_comp

instance : (den C).Faithful := ⟨fun h => Hom.denote_injective h⟩

instance : (den C).Full :=
  ⟨fun {P Q} f => ⟨⟦canonical P.pres Q.pres f⟧, denote_canonical P.pres Q.pres f⟩⟩

/-- Every object is presented by its identity cover. -/
def identityPresentation (X : C) : CovPres C :=
  ⟨⟨X, X, 𝟙 X, inferInstance⟩⟩

instance : (den C).EssSurj := ⟨fun X => ⟨identityPresentation X, ⟨Iso.refl _⟩⟩⟩

/-- **Theorem 38.4.** Denotation is an equivalence from covered spans modulo agreement to the
regular category itself. Its proof uses neither a splitting of a cover nor projectivity. -/
instance den_isEquivalence : (den C).IsEquivalence where

section Functoriality

variable {D : Type u'} [Category.{v'} D] [Regular D]

/-- A name presentation transported along a functor preserving regular epimorphisms. -/
abbrev mapPres (G : C ⥤ D)
    (hG : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), IsRegularEpi f → IsRegularEpi (G.map f)) (P : Pres C) :
    Pres D :=
  ⟨G.obj P.base, G.obj P.names, G.map P.cover, hG _ P.regular⟩

/-- A covered span transported along a functor preserving regular epimorphisms. -/
def mapSpan (G : C ⥤ D) (hG : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), IsRegularEpi f → IsRegularEpi (G.map f))
    {P Q : Pres C} (s : CoveredSpan P Q) : CoveredSpan (mapPres G hG P) (mapPres G hG Q) :=
  haveI := hG _ s.isRegularEpi_leg
  ofFactor (G.obj s.apex) (G.map s.leg) (G.map s.out) (G.map s.denote) (by
    simp only [Functor.id_obj, ← Functor.map_comp, denote_spec])

theorem denote_mapSpan (G : C ⥤ D)
    (hG : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), IsRegularEpi f → IsRegularEpi (G.map f))
    {P Q : Pres C} (s : CoveredSpan P Q) : (mapSpan G hG s).denote = G.map s.denote :=
  haveI := hG _ s.isRegularEpi_leg
  denote_ofFactor _ _ _ _ _

/-- The action on classes of covered spans. -/
def mapHom (G : C ⥤ D) (hG : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), IsRegularEpi f → IsRegularEpi (G.map f))
    {P Q : CovPres C} (φ : P ⟶ Q) :
    (⟨mapPres G hG P.pres⟩ : CovPres D) ⟶ ⟨mapPres G hG Q.pres⟩ :=
  Quotient.map (mapSpan G hG) (fun s t h => by
    change Agree _ _
    rw [agree_iff, denote_mapSpan, denote_mapSpan, (agree_iff _ _).mp h]) φ

theorem denote_mapHom (G : C ⥤ D)
    (hG : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), IsRegularEpi f → IsRegularEpi (G.map f))
    {P Q : CovPres C} (φ : P ⟶ Q) : Hom.denote (mapHom G hG φ) = G.map (Hom.denote φ) := by
  induction φ using Quotient.ind
  exact denote_mapSpan G hG _

/-- A functor preserving regular epimorphisms induces a functor on covered spans. It is compatible
with denotation, with identity components (`mapFunctorDenIso`). -/
def mapFunctor (G : C ⥤ D)
    (hG : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), IsRegularEpi f → IsRegularEpi (G.map f)) :
    CovPres C ⥤ CovPres D where
  obj P := ⟨mapPres G hG P.pres⟩
  map φ := mapHom G hG φ
  map_id P := Hom.denote_injective (by rw [denote_mapHom, hom_denote_id, hom_denote_id, G.map_id])
  map_comp φ ψ := Hom.denote_injective (by
    rw [denote_mapHom, hom_denote_comp, hom_denote_comp, denote_mapHom, denote_mapHom,
      G.map_comp])

/-- **Theorem 38.4**, compatibility with a change of category: transporting covered spans along
`G` and then taking denotations is taking denotations and then applying `G`. The components are
identities. -/
def mapFunctorDenIso (G : C ⥤ D)
    (hG : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), IsRegularEpi f → IsRegularEpi (G.map f)) :
    mapFunctor G hG ⋙ den D ≅ den C ⋙ G :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun φ =>
    (Category.comp_id _).trans ((denote_mapHom G hG φ).trans (Category.id_comp _).symm)

end Functoriality

section Reindex

variable {S T : C} (u : T ⟶ S)

/-- Base change between slices preserves regular epimorphisms: the underlying map of the base
change of `k` is a pullback of `k`. -/
theorem isRegularEpi_reindex_map {X Y : Over S} (k : X ⟶ Y) [IsRegularEpi k] :
    IsRegularEpi ((Over.pullback u).map k) := by
  have : IsRegularEpi k.left := Slice.isRegularEpi_left k
  have sq : IsPullback ((Over.pullback u).map k).left (pullback.fst X.hom u)
      (pullback.fst Y.hom u) k.left := by
    refine IsPullback.of_right ?_ (pullback.lift_fst _ _ _)
      (IsPullback.of_hasPullback Y.hom u).flip
    have e : ((Over.pullback u).map k).left ≫ pullback.snd Y.hom u = pullback.snd X.hom u :=
      pullback.lift_snd _ _ _
    rw [e, Over.w k]
    exact (IsPullback.of_hasPullback X.hom u).flip
  have : IsRegularEpi ((Over.pullback u).map k).left := by
    apply Regular.regularEpiIsStableUnderBaseChange.of_isPullback sq.flip
    dsimp [MorphismProperty.regularEpi]
    infer_instance
  exact Slice.isRegularEpi_of_left _

/-- **Theorem 38.4**, compatibility with parameter pullback: base change along `u : T → S`
transports covered spans over `S` to covered spans over `T`. -/
def reindexFunctor : CovPres (Over S) ⥤ CovPres (Over T) :=
  mapFunctor (Over.pullback u) fun _ _ k _ => isRegularEpi_reindex_map u k

/-- Reindexing covered spans and then taking denotations is taking denotations and then
reindexing. -/
def reindexFunctorDenIso : reindexFunctor u ⋙ den (Over T) ≅ den (Over S) ⋙ Over.pullback u :=
  mapFunctorDenIso _ _

end Reindex

section Projective

open PresOver

/-- An implementation `φ` between presentations, as the covered span `(𝟙, φ.names)`. -/
def _root_.EffectiveDomainTheory.CoveredSpan.ofImplementation {P Q : Pres C} (φ : P ⟶ Q) :
    CoveredSpan P Q :=
  CoveredSpan.ofFactor P.names (𝟙 _) φ.names φ.base (by simp)

@[simp]
theorem _root_.EffectiveDomainTheory.CoveredSpan.denote_ofImplementation {P Q : Pres C}
    (φ : P ⟶ Q) : (CoveredSpan.ofImplementation φ).denote = φ.base :=
  CoveredSpan.denote_ofFactor _ _ _ _ _

variable (C) in
/-- The comparison of the projective quotient by retained semantic arrows (`semFunctor`) with
covered spans: the class of an implementation `φ` goes to the class of the span `(𝟙, φ.names)`. -/
def projComparison : CategoryTheory.Quotient (semRel (𝟭 C)) ⥤ CovPres C :=
  CategoryTheory.Quotient.lift _
    { obj := fun P => ⟨P.obj⟩
      map := fun φ => (⟦CoveredSpan.ofImplementation φ.hom⟧ : Hom _ _)
      map_id := fun P => Hom.denote_injective (by
        change (CoveredSpan.ofImplementation (𝟙 P.obj)).denote =
          Hom.denote (𝟙 (⟨P.obj⟩ : CovPres C))
        rw [CoveredSpan.denote_ofImplementation, hom_denote_id]
        rfl)
      map_comp := fun φ ψ => Hom.denote_injective (by
        rw [hom_denote_comp]
        exact (CoveredSpan.denote_ofImplementation _).trans
          (congrArg₂ (· ≫ ·) (CoveredSpan.denote_ofImplementation φ.hom)
            (CoveredSpan.denote_ofImplementation ψ.hom)).symm) }
    fun _ _ φ ψ h => Hom.denote_injective (by
      rw [Hom.denote_mk, Hom.denote_mk, CoveredSpan.denote_ofImplementation,
        CoveredSpan.denote_ofImplementation]
      exact h)

@[simp]
theorem hom_denote_projComparison_map {P Q : Proj (𝟭 C)} (φ : P ⟶ Q) :
    Hom.denote ((projComparison C).map ((CategoryTheory.Quotient.functor (semRel (𝟭 C))).map φ)) =
      φ.hom.base :=
  CoveredSpan.denote_ofImplementation _

/-- The comparison commutes with denotation, with identity components. -/
def projComparisonDenIso : projComparison C ⋙ den C ≅ semFunctor (𝟭 C) :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun {P Q} φ => by
    obtain ⟨φ, rfl⟩ := (CategoryTheory.Quotient.functor (semRel (𝟭 C))).map_surjective φ
    exact (Category.comp_id _).trans ((hom_denote_projComparison_map φ).trans
      (Category.id_comp _).symm)

instance : (projComparison C).Faithful := ⟨fun {P Q} φ ψ h => by
  obtain ⟨φ, rfl⟩ := (CategoryTheory.Quotient.functor (semRel (𝟭 C))).map_surjective φ
  obtain ⟨ψ, rfl⟩ := (CategoryTheory.Quotient.functor (semRel (𝟭 C))).map_surjective ψ
  refine CategoryTheory.Quotient.sound _ ?_
  have k := congrArg Hom.denote h
  rwa [hom_denote_projComparison_map, hom_denote_projComparison_map] at k⟩

instance : (projComparison C).Full := ⟨fun {P Q} χ => by
  obtain ⟨φ, hφ⟩ := exists_implementation (P := P.as.obj) (Q := Q.as.obj) P.as.property
    (Hom.denote χ)
  refine ⟨(CategoryTheory.Quotient.functor (semRel (𝟭 C))).map (ObjectProperty.homMk φ),
    Hom.denote_injective ?_⟩
  rw [hom_denote_projComparison_map]
  exact hφ⟩

/-- With enough projectives, the projective quotient and the covered-span quotient are
equivalent. -/
theorem isEquivalence_projComparison (hC : EnoughRegularProjectives C) :
    (projComparison C).IsEquivalence where
  essSurj := ⟨fun P => by
    obtain ⟨Q, hQ⟩ := exists_proj (F := 𝟭 C) hC P.pres.base
    exact ⟨⟨Q⟩, ⟨(den C).preimageIso (eqToIso hQ)⟩⟩⟩

end Projective

end CovPres

section Retained

variable {B : Type u'} [Category.{v'} B] (F : B ⥤ C)

/-- The presentation of `F b` underlying a presentation over `F`. -/
abbrev PresOver.underlying (P : PresOver F) : Pres C :=
  ⟨F.obj P.base, P.names, P.cover, P.regular⟩

/-- **Theorem 38.21(iv).** Presentations over `F`. An arrow retains a semantic arrow together
with a class of covered spans denoting its image under `F`. -/
structure CovPresOver where
  /-- The underlying presentation over `F`. -/
  pres : PresOver F

namespace CovPresOver

variable {F}

/-- An arrow: a semantic arrow and a class of covered spans that denotes it. -/
@[ext]
structure Hom (P Q : CovPresOver F) where
  /-- The retained semantic arrow. -/
  base : P.pres.base ⟶ Q.pres.base
  /-- The class of covered spans. -/
  span : (⟨P.pres.underlying⟩ : CovPres C) ⟶ ⟨Q.pres.underlying⟩
  /-- The span denotes the semantic arrow. -/
  denote : CovPres.Hom.denote span = F.map base

instance : Category (CovPresOver F) where
  Hom := Hom
  id P := ⟨𝟙 _, 𝟙 _, by rw [CovPres.hom_denote_id, F.map_id]⟩
  comp f g := ⟨f.base ≫ g.base, f.span ≫ g.span, by
    rw [CovPres.hom_denote_comp, f.denote, g.denote, F.map_comp]⟩
  id_comp f := Hom.ext (Category.id_comp _) (Category.id_comp _)
  comp_id f := Hom.ext (Category.comp_id _) (Category.comp_id _)
  assoc f g h := Hom.ext (Category.assoc _ _ _) (Category.assoc _ _ _)

@[ext]
theorem hom_ext {P Q : CovPresOver F} {f g : P ⟶ Q} (h : f.base = g.base) : f = g :=
  Hom.ext h (CovPres.Hom.denote_injective (f.denote.trans (h ▸ g.denote.symm)))

variable (F) in
/-- The projection to the semantic category. -/
def proj : CovPresOver F ⥤ B where
  obj P := P.pres.base
  map f := f.base

instance : (proj F).Faithful := ⟨fun h => hom_ext h⟩

instance : (proj F).Full :=
  ⟨fun {P Q} f => ⟨⟨f, ⟦CoveredSpan.canonical P.pres.underlying Q.pres.underlying (F.map f)⟧,
    CoveredSpan.denote_canonical _ _ _⟩, rfl⟩⟩

instance : (proj F).EssSurj :=
  ⟨fun b => ⟨⟨⟨b, F.obj b, 𝟙 _, inferInstance⟩⟩, ⟨Iso.refl _⟩⟩⟩

/-- **Theorem 38.21(iv).** Every semantic arrow has an implementation by covered spans, unique up to
agreement, so retaining the semantic arrow gives a category equivalent to `B`, without
projectivity of the names. -/
instance proj_isEquivalence : (proj F).IsEquivalence where

/-- When `F` is faithful, the denotation of the span already detects the semantic arrow. -/
theorem hom_ext_of_faithful [F.Faithful] {P Q : CovPresOver F} {f g : P ⟶ Q}
    (h : CovPres.Hom.denote f.span = CovPres.Hom.denote g.span) : f = g :=
  hom_ext (F.map_injective (f.denote.symm.trans (h.trans g.denote)))

open PresOver in
variable (F) in
/-- The comparison with the projective semantic quotient of `PresentationEnhancement`: the class
of an implementation `φ` goes to `φ.base` with the class of the span `(𝟙, φ.names)`. -/
def retainedComparison : CategoryTheory.Quotient (semRel F) ⥤ CovPresOver F :=
  CategoryTheory.Quotient.lift _
    { obj := fun P => ⟨P.obj⟩
      map := fun φ => ⟨φ.hom.base, ⟦CoveredSpan.ofFactor _ (𝟙 _) φ.hom.names (F.map φ.hom.base)
        (by rw [Category.id_comp, φ.hom.comm])⟧, CoveredSpan.denote_ofFactor _ _ _ _ _⟩
      map_id := fun _ => hom_ext rfl
      map_comp := fun _ _ => hom_ext rfl }
    fun _ _ _ _ h => hom_ext h

open PresOver in
/-- The comparison commutes with the projections, with identity components. -/
def retainedComparisonProjIso : retainedComparison F ⋙ proj F ≅ semFunctor F :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun {P Q} φ => by
    obtain ⟨φ, rfl⟩ := (CategoryTheory.Quotient.functor (semRel F)).map_surjective φ
    exact (Category.comp_id _).trans (Category.id_comp _).symm

end CovPresOver

end Retained

end EffectiveDomainTheory
