import EffectiveDomainTheory.Programs.TrackedAssemblies
import EffectiveDomainTheory.Semidecidability.ModestLift
import EffectiveDomainTheory.Programs.RelativeEnhancement
import EffectiveDomainTheory.Realizers.RelativeFormulas

/-!
# Exposed names and change of presentation (Proposition 38.17, Definition 38.20)

* **§38, after Proposition 38.17.** For a partitioned assembly `C`, `Q C ≅ C`: the name of `c` is
  its unique realizer (`partitionedExpose`, `partitionedExpose_counit`,
  `counit_partitionedExpose`).
* **Proposition 38.17 (i).** `Q X_ρ ≅ P_ρ` by the inverse tracked maps `(x, a) ↦ a` and
  `a ↦ ([a], a)` (`exposedPerHom`, `exposedPerInv`, `exposedPerIso`), and `ε_{X_ρ}` is the name
  cover `P_ρ ↠ X_ρ` under this isomorphism (`exposedPerHom_perQuotient`).
* **Proposition 38.17 (ii).** Exposed names interpret by `q ε_C` (`exposedCover`), a regular
  epimorphism with partitioned, hence projective, names (`regularProjective_exposed`). A tracked
  implementation `(f̂, r)` of `G` on presentations gives the exposed implementation square
  (`TrArrow.Implements`, `expose_implements`).
* **Proposition 38.17 (iii).** The comparisons respect refinements (`expose_refinement`), and
  successive refinements are compared by the exposure composition law
  (`expose_refinement_comp`). Parameter pullback followed by projective refinement is implemented
  by a tracked arrow with exposed square (`exists_pullback_refinement`). The semantic quotient of
  tracked presentations (`TrPres`, `TrPresSem`, `trSemFunctor`) is equivalent to the base, and
  its comparison with the category of Theorem 38.21 is an equivalence over the base
  (`trPresComparison`, `trPresComparison_isEquivalence`, `trPresComparison_semFunctor`), also for
  every full subcategory of effective dcpos (`trackedSemanticEquivalence`).
* **Definition 38.20.** `TrackedImplementation`: name presentations by assemblies with selected
  tracked implementations of the operations. A partial implementation `TrPartial` retains its
  domain on the names and its tracked arrow on that domain; its classified partial map has
  exactly the pulled-back semantic domain and the specified value (`Adequate`). Forgetting the
  trackers gives `ImplementedPresentation` (`TrackedImplementation.toImplementedPresentation`),
  where semantic equality is equality after interpretation through the target kernel pair
  (`PresOver.denRel_iff_kernel`). Every semantic model has a tracked implementation on any
  partitioned name covers (`exists_trackedImplementation`).
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v w w'

namespace EffectiveDomainTheory.Relative

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos EffectiveTopos.Computability EffectiveTopos.Realizability
open EffectiveTopos.RealizabilityObject EffectiveTopos.Partiality
open IndexedLogic Programs

variable {A : Type u} {p : RelativePCA A}

private theorem mem_identity (a : A) : a ∈ p.app p.identity a := by simp

/-! ## Partitioned assemblies: `Q C ≅ C` -/

/-- A partitioned assembly has exactly one realizer of each element. -/
theorem existsUnique_partitionedRealizer (C : Assembly.{u, v} p) [C.IsPartitioned] (c : C) :
    ∃! a, C.realizes a c := by
  obtain ⟨a, ha⟩ := C.inhabited c
  exact ⟨a, ha, fun b hb => Assembly.IsPartitioned.unique_realizer c b a hb ha⟩

/-- For a partitioned assembly, `c ↦ (c, a)` with `a` the unique realizer of `c`. -/
def partitionedExpose (C : Assembly.{u, max u v} p) [C.IsPartitioned] :
    TrArrow C (exposed C) where
  toFun c := ⟨(uniqueChoice (existsUnique_partitionedRealizer C c), c),
    uniqueChoice_spec (existsUnique_partitionedRealizer C c)⟩
  tracker := p.identity
  tracker_mem := RelativePCA.identity_mem
  tracks a c h := ⟨a, mem_identity a,
    (uniqueChoice_eq (existsUnique_partitionedRealizer C c) h).symm⟩

/-- **§38**: for partitioned `C`, `Q C ≅ C`; this composite is the identity of `C`. -/
theorem partitionedExpose_counit (C : Assembly.{u, max u v} p) [C.IsPartitioned] :
    (partitionedExpose C).comp (exposureCounit C) ≈ TrArrow.id C := rfl

/-- **§38**: for partitioned `C`, `Q C ≅ C`; this composite is the identity of `Q C`. -/
theorem counit_partitionedExpose (C : Assembly.{u, max u v} p) [C.IsPartitioned] :
    (exposureCounit C).comp (partitionedExpose C) ≈ TrArrow.id (exposed C) := by
  funext ax
  exact Subtype.ext (Prod.ext
    (uniqueChoice_eq (existsUnique_partitionedRealizer C ax.val.2) ax.property) rfl)

/-! ## Proposition 38.17 (i): exposed modest assemblies -/

section Modest

variable (ρ : PER A)

/-- `(x, a) ↦ a`. -/
def exposedPerHom : TrArrow (exposed (perAssembly.{u, v} (p := p) ρ)) (perCover ρ) where
  toFun ax := ULift.up ⟨ax.val.1, ax.property.1⟩
  tracker := p.identity
  tracker_mem := RelativePCA.identity_mem
  tracks a _ h := ⟨a, mem_identity a, h⟩

/-- `a ↦ ([a], a)`. -/
def exposedPerInv : TrArrow (perCover.{u, v} (p := p) ρ) (exposed (perAssembly ρ)) where
  toFun a := ⟨(a.down.val, ULift.up (Quotient.mk _ a.down)), a.down.property, rfl⟩
  tracker := p.identity
  tracker_mem := RelativePCA.identity_mem
  tracks a _ h := ⟨a, mem_identity a, h⟩

theorem exposedPerHom_inv :
    (exposedPerHom.{u, v} (p := p) ρ).comp (exposedPerInv ρ) ≈ TrArrow.id _ := by
  funext ax
  exact Subtype.ext (Prod.ext rfl (congrArg ULift.up ax.property.2))

theorem exposedPerInv_hom :
    (exposedPerInv.{u, v} (p := p) ρ).comp (exposedPerHom ρ) ≈ TrArrow.id _ := rfl

/-- **Proposition 38.17 (i)**: `Q X_ρ ≅ P_ρ`, canonically. -/
def exposedPerIso : exposed (perAssembly.{u, v} (p := p) ρ) ≅ perCover ρ where
  hom := (exposedPerHom ρ).toHom
  inv := (exposedPerInv ρ).toHom
  hom_inv_id := TrArrow.equiv_iff_toHom.mp (exposedPerHom_inv ρ)
  inv_hom_id := TrArrow.equiv_iff_toHom.mp (exposedPerInv_hom ρ)

/-- **Proposition 38.17 (i)**: under `Q X_ρ ≅ P_ρ`, the counit `ε_{X_ρ}` is the name cover
`P_ρ ↠ X_ρ`. -/
theorem exposedPerHom_perQuotient :
    (exposedPerHom.{u, v} (p := p) ρ).toHom ≫ perQuotient ρ = (exposureCounit _).toHom :=
  Assembly.Hom.ext fun ax => congrArg ULift.up ax.property.2

end Modest

/-! ## Proposition 38.17 (ii): exposed implementation squares -/

section Squares

variable {C D E : Assembly.{u, max u v} p} {X Y Z : RealizabilityObject.{u, max u v} p}

theorem exposureCounit_toHom (C : Assembly.{u, max u v} p) :
    (exposureCounit C).toHom = Assembly.partitionedπ C :=
  Assembly.Hom.ext fun _ => rfl

instance isRegularEpi_quotientMap_counit (C : Assembly.{u, max u v} p) :
    IsRegularEpi (Assembly.quotientMap (exposureCounit C).toHom) := by
  rw [exposureCounit_toHom]
  change IsRegularEpi (Assembly.embedding.map _)
  infer_instance

/-- **Proposition 38.17 (ii)**: exposed names interpret by `q ε_C`. -/
abbrev exposedCover (q : Assembly.quotientObject C ⟶ X) :
    Assembly.quotientObject (exposed C) ⟶ X :=
  Assembly.quotientMap (exposureCounit C).toHom ≫ q

instance (q : Assembly.quotientObject C ⟶ X) [IsRegularEpi q] : IsRegularEpi (exposedCover q) :=
  isRegularEpi_comp _ _

/-- **Proposition 38.17 (iii)**: exposed names are partitioned, hence projective. -/
theorem regularProjective_exposed (C : Assembly.{u, max u v} p) :
    RegularProjective (Assembly.quotientObject (exposed C)) :=
  regularProjective_quotientObject _

/-- `(f̂, r)` implements `G` on the presentations `q` and `r'`: `r' f̂ = G q`, diagram (38.2). -/
def TrArrow.Implements (f : TrArrow C D) (q : Assembly.quotientObject C ⟶ X)
    (r : Assembly.quotientObject D ⟶ Y) (G : X ⟶ Y) : Prop :=
  Assembly.quotientMap f.toHom ≫ r = q ≫ G

theorem counit_toHom_natural (f : TrArrow C D) :
    (expose f).toHom ≫ (exposureCounit D).toHom = (exposureCounit C).toHom ≫ f.toHom :=
  TrArrow.equiv_iff_toHom.mp (exposureCounit_natural f)

/-- **Proposition 38.17 (ii)**: a tracked implementation `(f̂, r)` of `G` gives the exposed square
`q_E ε Q(f̂, r) = G q_D ε`. -/
theorem expose_implements {f : TrArrow C D} {q : Assembly.quotientObject C ⟶ X}
    {r : Assembly.quotientObject D ⟶ Y} {G : X ⟶ Y} (h : f.Implements q r G) :
    (expose f).Implements (exposedCover q) (exposedCover r) G := by
  unfold TrArrow.Implements at h ⊢
  rw [← Category.assoc, ← quotientMap_comp, counit_toHom_natural, quotientMap_comp,
    Category.assoc, h, Category.assoc]

theorem TrArrow.Implements.comp {f : TrArrow C D} {g : TrArrow D E}
    {q : Assembly.quotientObject C ⟶ X} {r : Assembly.quotientObject D ⟶ Y}
    {s : Assembly.quotientObject E ⟶ Z} {G : X ⟶ Y} {H : Y ⟶ Z}
    (hf : f.Implements q r G) (hg : g.Implements r s H) : (f.comp g).Implements q s (G ≫ H) := by
  unfold TrArrow.Implements at hf hg ⊢
  rw [TrArrow.toHom_comp, quotientMap_comp, Category.assoc, hg, ← Category.assoc, hf,
    Category.assoc]

theorem TrArrow.Implements.of_equiv {f g : TrArrow C D} (e : f ≈ g)
    {q : Assembly.quotientObject C ⟶ X} {r : Assembly.quotientObject D ⟶ Y} {G : X ⟶ Y}
    (h : f.Implements q r G) : g.Implements q r G := by
  unfold TrArrow.Implements at h ⊢
  rwa [← TrArrow.equiv_iff_toHom.mp e]

/-! ## Proposition 38.17 (iii): refinements and parameter pullback -/

/-- **Proposition 38.17 (iii)**: a refinement `u` with `q u = q'` gives exposed names with
`q ε Q u = q' ε`. -/
theorem expose_refinement {u : TrArrow D C} {q : Assembly.quotientObject C ⟶ X}
    {q' : Assembly.quotientObject D ⟶ X} (h : u.Implements q' q (𝟙 X)) :
    (expose u).Implements (exposedCover q') (exposedCover q) (𝟙 X) :=
  expose_implements h

/-- **Proposition 38.17 (iii)**: successive refinements compose, and the exposure composition law
`Q(u u') ∼ Q u Q u'` compares the exposed refinements. -/
theorem expose_refinement_comp {u' : TrArrow E D} {u : TrArrow D C}
    {q : Assembly.quotientObject C ⟶ X} {q' : Assembly.quotientObject D ⟶ X}
    {q'' : Assembly.quotientObject E ⟶ X} (h' : u'.Implements q'' q' (𝟙 X))
    (h : u.Implements q' q (𝟙 X)) :
    (expose (u'.comp u)).Implements (exposedCover q'') (exposedCover q) (𝟙 X) ∧
      expose (u'.comp u) ≈ (expose u').comp (expose u) := by
  refine ⟨expose_implements ?_, realizerExposure.map_comp u' u⟩
  simpa using h'.comp h

/-- **Proposition 38.17 (iii)**: parameter pullback followed by projective refinement. Given a
presentation `q` of `X` and a parameter map `g : X' → X`, a partitioned assembly `C'` refines the
pullback of `q` along `g`, and its names map to those of `q` by a tracked arrow implementing `g`.
Its exposed square commutes. -/
theorem exists_pullback_refinement (q : Assembly.quotientObject C ⟶ X) [IsRegularEpi q]
    {X' : RealizabilityObject.{u, max u v} p} (g : X' ⟶ X) :
    ∃ (C' : Assembly.{u, max u v} p) (_ : C'.IsPartitioned)
      (e : Assembly.quotientObject C' ⟶ pullback q g) (_ : IsRegularEpi e)
      (u : TrArrow C' C),
      Assembly.quotientMap u.toHom = e ≫ pullback.fst q g ∧
      u.Implements (e ≫ pullback.snd q g) q g ∧
      (expose u).Implements (exposedCover (e ≫ pullback.snd q g)) (exposedCover q) g := by
  obtain ⟨C', hC', e, he⟩ := exists_partitioned_cover (pullback q g)
  obtain ⟨h, hh⟩ := Assembly.embedding_full (e ≫ pullback.fst q g)
  obtain ⟨u, hu⟩ := TrArrow.exists_of_hom h
  have hi : u.Implements (e ≫ pullback.snd q g) q g := by
    unfold TrArrow.Implements
    rw [hu, hh, Category.assoc, pullback.condition, Category.assoc]
  exact ⟨C', hC', e, he, u, by rw [hu, hh], hi, expose_implements hi⟩

instance (q : Assembly.quotientObject C ⟶ X) [IsRegularEpi q]
    {X' : RealizabilityObject.{u, max u v} p} (g : X' ⟶ X) : IsRegularEpi (pullback.snd q g) :=
  Regular.regularEpiIsStableUnderBaseChange.of_isPullback (IsPullback.of_hasPullback q g)
    (show IsRegularEpi q from inferInstance)

end Squares

/-! ## Proposition 38.17 (iii): the semantic quotient -/

section Quotient

variable {B : Type w} [Category.{w'} B] (F : B ⥤ RealizabilityObject.{u, max u v} p)

/-- A tracked projective presentation over `F`: an assembly of names with projective quotient
object and a regular-epimorphic interpretation in `F b`. -/
structure TrPres where
  /-- The presented object. -/
  base : B
  /-- The assembly of names. -/
  names : Assembly.{u, max u v} p
  /-- The interpretation of names. -/
  cover : Assembly.quotientObject names ⟶ F.obj base
  regular : IsRegularEpi cover
  projective : RegularProjective (Assembly.quotientObject names)

variable {F}

/-- A tracked implementation arrow over `b`, diagram (38.2), retaining the semantic arrow and the
tracked arrow `(f̂, r)`. -/
structure TrPres.Hom (P Q : TrPres F) where
  /-- The semantic arrow. -/
  base : P.base ⟶ Q.base
  /-- The tracked implementation. -/
  impl : TrArrow P.names Q.names
  comm : impl.Implements P.cover Q.cover (F.map base)

/-- Identity, tracked by `i`. -/
def TrPres.Hom.id (P : TrPres F) : TrPres.Hom P P where
  base := 𝟙 _
  impl := TrArrow.id _
  comm := by
    unfold TrArrow.Implements
    rw [F.map_id, Category.comp_id]
    exact Category.id_comp _

/-- Composition of tracked implementation arrows. -/
def TrPres.Hom.comp {P Q R : TrPres F} (φ : TrPres.Hom P Q) (ψ : TrPres.Hom Q R) :
    TrPres.Hom P R where
  base := φ.base ≫ ψ.base
  impl := φ.impl.comp ψ.impl
  comm := by
    rw [F.map_comp]
    exact φ.comm.comp ψ.comm

/-- Two tracked implementations are identified when their semantic arrows agree. -/
def TrPres.semSetoid (P Q : TrPres F) : Setoid (TrPres.Hom P Q) where
  r φ ψ := φ.base = ψ.base
  iseqv := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩

variable (F) in
/-- The semantic quotient of tracked presentations. -/
structure TrPresSem where
  /-- The underlying tracked presentation. -/
  as : TrPres F

instance : Category (TrPresSem F) where
  Hom P Q := Quotient (TrPres.semSetoid P.as Q.as)
  id P := Quotient.mk _ (TrPres.Hom.id P.as)
  comp := Quotient.map₂ TrPres.Hom.comp fun _ _ h _ _ k => by
    change _ ≫ _ = _ ≫ _
    rw [show _ = _ from h, show _ = _ from k]
  id_comp f := Quotient.inductionOn f fun _ => Quotient.sound (Category.id_comp _)
  comp_id f := Quotient.inductionOn f fun _ => Quotient.sound (Category.comp_id _)
  assoc f g h := Quotient.inductionOn₃ f g h fun _ _ _ => Quotient.sound (Category.assoc _ _ _)

variable (F) in
/-- The projection of the semantic quotient. -/
def trSemFunctor : TrPresSem F ⥤ B where
  obj P := P.as.base
  map f := Quotient.lift TrPres.Hom.base (fun _ _ h => h) f
  map_id _ := rfl
  map_comp f g := Quotient.inductionOn₂ f g fun _ _ => rfl

/-- Every semantic arrow between projective presentations has a tracked implementation. -/
theorem TrPres.exists_hom (P Q : TrPres F) (b : P.base ⟶ Q.base) :
    ∃ φ : TrPres.Hom P Q, φ.base = b := by
  have := Q.regular
  obtain ⟨g, hg⟩ := P.projective Q.cover (P.cover ≫ F.map b)
  obtain ⟨h, hh⟩ := Assembly.embedding_full g
  obtain ⟨t, ht⟩ := TrArrow.exists_of_hom h
  exact ⟨⟨b, t, by unfold TrArrow.Implements; rw [ht, hh, hg]⟩, rfl⟩

/-- Every object of the base has a tracked presentation by a partitioned assembly. -/
theorem TrPres.exists_over (b : B) : ∃ P : TrPres F, P.base = b := by
  obtain ⟨V, _, q, hq⟩ := exists_partitioned_cover (F.obj b)
  exact ⟨⟨b, V, q, hq, regularProjective_quotientObject V⟩, rfl⟩

/-- **Proposition 38.17 (iii)**: the semantic quotient of tracked projective presentations is
equivalent to the base. -/
instance trSemFunctor_isEquivalence : (trSemFunctor F).IsEquivalence where
  faithful := ⟨fun {_ _} f g h => by
    induction f using Quotient.inductionOn
    induction g using Quotient.inductionOn
    exact Quotient.sound h⟩
  full := ⟨fun {P Q} b => by
    obtain ⟨φ, hφ⟩ := TrPres.exists_hom P.as Q.as b
    exact ⟨Quotient.mk _ φ, hφ⟩⟩
  essSurj := ⟨fun b => by
    obtain ⟨P, rfl⟩ := TrPres.exists_over (F := F) b
    exact ⟨⟨P⟩, ⟨Iso.refl _⟩⟩⟩

/-- The presentation of Theorem 38.21 underlying a tracked presentation. -/
def TrPres.toProj (P : TrPres F) : PresOver.Proj F :=
  ⟨⟨P.base, Assembly.quotientObject P.names, P.cover, P.regular⟩, P.projective⟩

/-- The implementation arrow of Theorem 38.21 underlying a tracked one: forget the tracker. -/
def TrPres.Hom.toProj {P Q : TrPres F} (φ : TrPres.Hom P Q) : P.toProj ⟶ Q.toProj :=
  ObjectProperty.homMk ⟨φ.base, Assembly.quotientMap φ.impl.toHom, φ.comm⟩

variable (F) in
/-- **Proposition 38.17 (iii)**: the comparison of the semantic quotient of tracked presentations
with the category of Theorem 38.21. -/
def trPresComparison : TrPresSem F ⥤ CategoryTheory.Quotient (PresOver.semRel F) where
  obj P := ⟨P.as.toProj⟩
  map f := Quotient.lift (fun φ : TrPres.Hom _ _ =>
      (CategoryTheory.Quotient.functor (PresOver.semRel F)).map φ.toProj)
    (fun _ _ h => CategoryTheory.Quotient.sound _ h) f
  map_id _ := CategoryTheory.Quotient.sound _ rfl
  map_comp f g := Quotient.inductionOn₂ f g fun φ ψ => by
    change (CategoryTheory.Quotient.functor _).map _ = (CategoryTheory.Quotient.functor _).map _ ≫
      (CategoryTheory.Quotient.functor _).map _
    rw [← Functor.map_comp]
    exact CategoryTheory.Quotient.sound _ rfl

variable (F) in
/-- **Proposition 38.17 (iii)**: the comparison lies over the base. -/
def trPresComparison_semFunctor :
    trPresComparison F ⋙ PresOver.semFunctor F ≅ trSemFunctor F :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun {P Q} f => by
    induction f using Quotient.inductionOn
    simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
    rfl

/-- **Proposition 38.17 (iii)**: the semantic quotient of tracked presentations recovers the
category of Theorem 38.21. -/
instance trPresComparison_isEquivalence : (trPresComparison F).IsEquivalence := by
  have : (PresOver.semFunctor F).IsEquivalence :=
    PresOver.isEquivalence_semFunctor enoughRegularProjectives
  have : (trPresComparison F ⋙ PresOver.semFunctor F).IsEquivalence :=
    Functor.isEquivalence_of_iso (trPresComparison_semFunctor F).symm
  exact Functor.isEquivalence_of_comp_right _ (PresOver.semFunctor F)

end Quotient

/-- **Proposition 38.17 (iii)** with **Theorem 38.21**: for every full subcategory of effective
dcpos, tracked projective presentations with retained semantic arrows, identified when these
agree, are equivalent to the subcategory. -/
instance trackedSemanticEquivalence (𝒟 : ObjectProperty
    (EffectiveDcpo (truthRepresentation.{u, v} (p := p)) (sigmaTruth.{u, v} p))) :
    (trSemFunctor (𝒟.ι ⋙ (EffectiveDcpo.pointsFunctor :
      EffectiveDcpo (truthRepresentation.{u, v} (p := p)) (sigmaTruth.{u, v} p) ⥤
        RealizabilityObject.{u, max u v} p))).IsEquivalence :=
  inferInstance

/-! ## Definition 38.20: tracked implemented presentations -/

section Signature

open CoherentSignature (ctx ctxMap)
open PartialMapClassifier (liftingFunctor)

variable {S : Type} (C : S → Assembly.{u, max u v} p)

/-- The names of a context: tuples of names of its sorts. -/
def asmCtx : List S → Assembly.{u, max u v} p
  | [] => Assembly.partitionedUnit p
  | s :: Γ => Assembly.product (asmCtx Γ) (C s)

instance asmCtx_partitioned [∀ s, (C s).IsPartitioned] :
    (Γ : List S) → (asmCtx C Γ).IsPartitioned
  | [] => inferInstanceAs (Assembly.IsPartitioned (Assembly.partitionedUnit p))
  | _ :: Γ =>
    have := asmCtx_partitioned Γ
    inferInstanceAs (Assembly.IsPartitioned (Assembly.product _ _))

/-- The context of quotient objects is the quotient object of the tuples. -/
def asmCtxIso : (Γ : List S) →
    Assembly.quotientObject (asmCtx C Γ) ≅ ctx (fun s => Assembly.quotientObject (C s)) Γ
  | [] => (RealizabilityObject.globalOneIsTerminal.{u, v} (p := p)).uniqueUpToIso
      isTerminalTensorUnit
  | _ :: Γ => Assembly.productComparisonIso _ _ ≪≫ tensorIso (asmCtxIso Γ) (Iso.refl _)

variable {C} {X : S → RealizabilityObject.{u, max u v} p}

/-- The context cover of tuples of names. -/
abbrev asmCover (cover : ∀ s, Assembly.quotientObject (C s) ⟶ X s) (Γ : List S) :
    Assembly.quotientObject (asmCtx C Γ) ⟶ ctx X Γ :=
  (asmCtxIso C Γ).hom ≫ ctxMap cover Γ

instance (cover : ∀ s, Assembly.quotientObject (C s) ⟶ X s) [∀ s, IsRegularEpi (cover s)]
    (Γ : List S) : IsRegularEpi (asmCover cover Γ) :=
  have := isRegularEpi_ctxMap cover (fun _ => inferInstance) Γ
  isRegularEpi_comp _ _

instance (V : Assembly.{u, max u v} p) (P : V → Prop) : Mono (Assembly.inclusion V P) :=
  Assembly.mono_of_injective _ Subtype.val_injective

/-- **Definition 38.20**, a tracked partial implementation: its domain of definition on the names,
with a tracked arrow on that domain. -/
structure TrPartial (V W : Assembly.{u, max u v} p) where
  /-- The domain of definition. -/
  dom : V → Prop
  /-- The tracked value on the domain. -/
  value : TrArrow (Assembly.restrict V dom) W
  semidecidable : Semidecidable p (Subobject.mk (Assembly.quotientMap (Assembly.inclusion V dom)))

variable (L : ∀ Y : RealizabilityObject.{u, max u v} p,
  PartialMapClassifier truthRepresentation (sigmaTruth.{u, v} p) Y)

/-- The `Σ`-partial map of names classified by a tracked partial implementation. -/
def TrPartial.toPartial {V W : Assembly.{u, max u v} p} (t : TrPartial V W) :
    Assembly.quotientObject V ⟶ (L (Assembly.quotientObject W)).obj :=
  (L _).name (Assembly.quotientMap (Assembly.inclusion V t.dom))
    (Assembly.quotientMap t.value.toHom) t.semidecidable

/-- **Definition 38.20**: an implemented presentation whose names are assemblies and whose
operations are retained as tracked arrows, with partial operations implemented on exactly the
pulled-back semantic domain. -/
structure TrackedImplementation {S : ComputationalSignature} (M : SemanticModel L S) where
  /-- Names of a sort. -/
  names : S.Sorts → Assembly.{u, max u v} p
  /-- Interpretation of names. -/
  cover : ∀ s, Assembly.quotientObject (names s) ⟶ M.carrier s
  regular : ∀ s, IsRegularEpi (cover s)
  /-- Tracked implementations of total operations. -/
  total : ∀ ω, TrArrow (asmCtx names (S.totalArgs ω)) (names (S.totalRes ω))
  total_comm : ∀ ω, (total ω).Implements (asmCover cover _) (cover _) (M.total ω)
  /-- Tracked implementations of partial operations. -/
  partialOp : ∀ ω, TrPartial (asmCtx names (S.partialArgs ω)) (names (S.partialRes ω))
  partial_comm : ∀ ω, Adequate rosoliniDominance L (asmCover cover _) (cover _) (M.partialOp ω)
    ((partialOp ω).toPartial L)

namespace TrackedImplementation

variable {L} {S : ComputationalSignature} {M : SemanticModel L S}

/-- **Definition 38.20**: forgetting the trackers gives an implemented presentation. -/
def toImplementedPresentation (T : TrackedImplementation L M) :
    ImplementedPresentation rosoliniDominance L M where
  names s := Assembly.quotientObject (T.names s)
  cover := T.cover
  regular := T.regular
  total ω := (asmCtxIso T.names _).inv ≫ Assembly.quotientMap (T.total ω).toHom
  total_comm ω := by
    have h := T.total_comm ω
    unfold TrArrow.Implements at h
    rw [Category.assoc, h]
    simp only [asmCover, Category.assoc, Iso.inv_hom_id_assoc]
  partialOp ω := (asmCtxIso T.names _).inv ≫ (T.partialOp ω).toPartial L
  partial_comm ω := by
    have h := T.partial_comm ω
    unfold Adequate at h
    rw [Category.assoc, h]
    simp only [asmCover, Category.assoc, Iso.inv_hom_id_assoc]

end TrackedImplementation

/-- A tracked partial implementation from a `Σ`-partial map on the names of a partitioned
assembly. Its domain is the subassembly of first hits and its value a tracked arrow. -/
theorem exists_trPartial {V W : Assembly.{u, max u v} p} [V.IsPartitioned]
    (u : Assembly.quotientObject V ⟶ (L (Assembly.quotientObject W)).obj) :
    ∃ t : TrPartial V W, t.toPartial L = u := by
  have hS : Semidecidable p (domainOf L u) := domainOf_admissible L u
  obtain ⟨P, hP⟩ := exists_restrict_eq (domainOf L u) hS
  let i := Assembly.quotientMap (Assembly.inclusion V P)
  have hi : Semidecidable p (Subobject.mk i) := hP ▸ hS
  obtain ⟨d, hd⟩ := (factors_domainOf L u i).mp (by rw [hP]; exact Subobject.mk_factors_self i)
  obtain ⟨h, hh⟩ := Assembly.embedding_full d
  obtain ⟨v, hv⟩ := TrArrow.exists_of_hom h
  have hvd : Assembly.quotientMap v.toHom = d := by rw [hv, hh]
  refine ⟨⟨P, v, hi⟩, (L _).hom_ext fun {T} x y => ?_⟩
  unfold TrPartial.toPartial
  rw [(L _).value_iff ((L _).name_pullback i (Assembly.quotientMap v.toHom) hi), hvd]
  constructor
  · rintro ⟨w, rfl, rfl⟩
    rw [Category.assoc, hd, Category.assoc]
  · intro e
    have hx : (Subobject.mk i).Factors x := hP ▸ (factors_domainOf L u x).mpr ⟨y, e⟩
    obtain ⟨w, hw⟩ := (Subobject.mk_factors_iff _ _).mp hx
    refine ⟨w, hw, (cancel_mono (L _).defined).mp ?_⟩
    rw [Category.assoc, ← hd, ← Category.assoc, show w ≫ i = x from hw, e]

/-- **Definition 38.20** with **Theorem 38.21**: every semantic model of a computational
signature has a tracked implementation on any partitioned name covers of its sorts. -/
theorem exists_trackedImplementation {S : ComputationalSignature} (M : SemanticModel L S)
    (names : S.Sorts → Assembly.{u, max u v} p) [∀ s, (names s).IsPartitioned]
    (cover : ∀ s, Assembly.quotientObject (names s) ⟶ M.carrier s)
    (hc : ∀ s, IsRegularEpi (cover s)) :
    ∃ T : TrackedImplementation L M, ∃ h : T.names = names,
      ∀ s, T.cover s = eqToHom (congrArg Assembly.quotientObject (congrFun h s)) ≫ cover s := by
  have := hc
  have tot : ∀ ω : S.Total, ∃ t : TrArrow (asmCtx names (S.totalArgs ω)) (names (S.totalRes ω)),
      t.Implements (asmCover cover _) (cover _) (M.total ω) := fun ω => by
    obtain ⟨g, hg⟩ := regularProjective_quotientObject (asmCtx names (S.totalArgs ω))
      (cover (S.totalRes ω)) (asmCover cover _ ≫ M.total ω)
    obtain ⟨h, hh⟩ := Assembly.embedding_full g
    obtain ⟨t, ht⟩ := TrArrow.exists_of_hom h
    exact ⟨t, by unfold TrArrow.Implements; rw [ht, hh, hg]⟩
  have par : ∀ ω : S.Partial,
      ∃ t : TrPartial (asmCtx names (S.partialArgs ω)) (names (S.partialRes ω)),
        Adequate rosoliniDominance L (asmCover cover _) (cover _) (M.partialOp ω)
          (t.toPartial L) := fun ω => by
    obtain ⟨u, hu⟩ := exists_adequate L
      (regularProjective_quotientObject (asmCtx names (S.partialArgs ω)))
      (asmCover cover _) (cover (S.partialRes ω)) (M.partialOp ω)
    obtain ⟨t, rfl⟩ := exists_trPartial L u
    exact ⟨t, hu⟩
  choose t ht using tot
  choose e he using par
  exact ⟨⟨names, cover, hc, t, ht, e, he⟩, rfl, fun s => (Category.id_comp _).symm⟩

end Signature

end EffectiveDomainTheory.Relative
