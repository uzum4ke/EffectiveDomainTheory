import EffectiveDomainTheory.Realizers.ProjectiveExtraction
import Mathlib.CategoryTheory.FiberedCategory.HasFibers

/-!
# The fibration of name presentations (§38 and §38.1)

A name presentation of an object `X` is a regular epimorphism `q : C ↠ X`. Elements of `C` are
names for elements of `X`, and the kernel pair `C ×_X C` records equality of denotations.

* `PresOver F`: name presentations of the objects `F b`, for a functor `F : B ⥤ C`, with
  commuting squares over arrows of `B`. `Pres C` is the case of the identity functor,
  **Definition 38.1**. `PresOver F` is the pullback of `Pres C` along `F`, diagram (38.1)
  (`presOverSquare`, `homEquiv`, `lift`, `lift_proj`, `liftForget`, `liftUnique`).
* `isStronglyCartesian_iff`: the cartesian arrows of the projection are exactly the pullback
  squares. `isFibered`: **Proposition 38.2**, and the first clause after (38.1). The comparisons of
  iterated pullbacks are coherent (`pullId`, `pullPull`, `pullPull_assoc`).
* `exists_implementation`, `same_denotation_iff`: **Lemma 38.7**.
* `PresAt X`: the fibre category over `X`; `refinement` is the common refinement `C ×_X D`, and
  `exists_projective_refinement` the common projective refinement (§38.1).
* `descends_iff`, `descends_unique`, `descent_eq_iff`: **Proposition 38.8**.
  `implementationEquiv`: the quotient of implementations recovers the hom-set.
* `ContextualName`: contextual names, their existence after a projective cover, their agreement
  on common refinements, and reindexing.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe v₁ u₁ v u

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] {B : Type u₁} [Category.{v₁} B]

/-- A name presentation of `F b`: a regular epimorphism `q : C ↠ F b`. -/
structure PresOver (F : B ⥤ C) where
  /-- The presented object. -/
  base : B
  /-- The object of names. -/
  names : C
  /-- The interpretation of names. -/
  cover : names ⟶ F.obj base
  regular : IsRegularEpi cover

attribute [instance] PresOver.regular

/-- A regular epimorphism followed by an isomorphism is a regular epimorphism. -/
theorem isRegularEpi_comp_iso {X Y Z : C} (q : X ⟶ Y) [h : IsRegularEpi q] (e : Y ⟶ Z) [IsIso e] :
    IsRegularEpi (q ≫ e) := by
  obtain ⟨⟨r⟩⟩ := h
  exact ⟨⟨RegularEpi.ofArrowIso (Arrow.isoMk (f := Arrow.mk q) (g := Arrow.mk (q ≫ e))
    (Iso.refl _) (asIso e) (by simp)) r⟩⟩

/-- **Definition 38.1.** The category `Pres(E)` of regular epimorphisms and commuting squares. -/
abbrev Pres (C : Type u) [Category.{v} C] := PresOver (𝟭 C)

namespace PresOver

variable {F : B ⥤ C}

/-- An arrow of presentations over `base` is an implementation of `F base` on names, diagram
(38.2). -/
@[ext]
structure Hom (P Q : PresOver F) where
  /-- The semantic arrow. -/
  base : P.base ⟶ Q.base
  /-- Its action on names. -/
  names : P.names ⟶ Q.names
  comm : names ≫ Q.cover = P.cover ≫ F.map base

attribute [reassoc (attr := simp)] Hom.comm

instance : Category (PresOver F) where
  Hom := Hom
  id P := ⟨𝟙 _, 𝟙 _, by simp⟩
  comp f g := ⟨f.base ≫ g.base, f.names ≫ g.names, by simp⟩

@[ext]
theorem hom_ext {P Q : PresOver F} {f g : P ⟶ Q} (h : f.base = g.base) (k : f.names = g.names) :
    f = g := Hom.ext h k

@[simp] theorem id_base (P : PresOver F) : Hom.base (𝟙 P) = 𝟙 _ := rfl
@[simp] theorem id_names (P : PresOver F) : Hom.names (𝟙 P) = 𝟙 _ := rfl
@[simp] theorem comp_base {P Q R : PresOver F} (f : P ⟶ Q) (g : Q ⟶ R) :
    (f ≫ g).base = f.base ≫ g.base := rfl
@[simp] theorem comp_names {P Q R : PresOver F} (f : P ⟶ Q) (g : Q ⟶ R) :
    (f ≫ g).names = f.names ≫ g.names := rfl

@[reassoc]
theorem comm' {P Q : PresOver F} (f : P ⟶ Q) : f.names ≫ Q.cover = P.cover ≫ F.map f.base :=
  f.comm

variable (F) in
/-- The projection to the presented objects. For `F = 𝟭` it is the codomain functor. -/
abbrev proj : PresOver F ⥤ B where
  obj P := P.base
  map f := f.base

variable (F) in
/-- The functor `PresOver F ⥤ Pres C` of diagram (38.1). -/
abbrev forget : PresOver F ⥤ Pres C where
  obj P := ⟨F.obj P.base, P.names, P.cover, P.regular⟩
  map f := ⟨F.map f.base, f.names, f.comm⟩

/-- An isomorphism of presentations from an isomorphism of semantic objects and one of names. -/
@[simps]
def isoMk {P Q : PresOver F} (b : P.base ≅ Q.base) (n : P.names ≅ Q.names)
    (h : n.hom ≫ Q.cover = P.cover ≫ F.map b.hom) : P ≅ Q where
  hom := ⟨b.hom, n.hom, h⟩
  inv := ⟨b.inv, n.inv, by
    rw [Iso.inv_comp_eq, reassoc_of% h, ← F.map_comp, b.hom_inv_id, F.map_id, Category.comp_id]⟩

/-! ### Diagram (38.1): the pullback along a functor -/

section Square

variable (F) in
/-- Diagram (38.1) commutes strictly. -/
theorem presOverSquare : forget F ⋙ proj (𝟭 C) = proj F ⋙ F := rfl

/-- Arrows of `PresOver F` are pairs of an arrow of `B` and an arrow of `Pres C` with the same
image in `C`. -/
def homEquiv (P Q : PresOver F) : (P ⟶ Q) ≃
    {z : (P.base ⟶ Q.base) × ((forget F).obj P ⟶ (forget F).obj Q) //
      F.map z.1 = (proj (𝟭 C)).map z.2} where
  toFun f := ⟨(f.base, (forget F).map f), rfl⟩
  invFun z := ⟨z.val.1, z.val.2.names, by
    have h := z.val.2.comm
    have e : F.map z.val.1 = z.val.2.base := z.property
    rw [e]; exact h⟩
  left_inv _ := rfl
  right_inv z := by
    obtain ⟨⟨f, g⟩, h⟩ := z
    refine Subtype.ext (Prod.ext rfl ?_)
    exact hom_ext h rfl

variable {T : Type*} [Category* T] (G : T ⥤ B) (H : T ⥤ Pres C) (α : G ⋙ F ≅ H ⋙ proj (𝟭 C))

/-- The comparison functor into the pullback. -/
abbrev lift : T ⥤ PresOver F where
  obj t := ⟨G.obj t, (H.obj t).names, (H.obj t).cover ≫ α.inv.app t,
    isRegularEpi_comp_iso (H.obj t).cover (α.inv.app t)⟩
  map f := ⟨G.map f, (H.map f).names, by
    have h := α.inv.naturality f
    have k := (H.map f).comm
    change _ = (H.obj _).cover ≫ (H.map f).base at k
    change (H.map f).base ≫ α.inv.app _ = α.inv.app _ ≫ F.map (G.map f) at h
    rw [reassoc_of% k, h, Category.assoc]⟩

/-- The comparison functor lies over `G`. -/
theorem lift_proj : lift G H α ⋙ proj F = G := rfl

/-- The comparison functor presents `H`. -/
def liftForget : lift G H α ⋙ forget F ≅ H :=
  NatIso.ofComponents (fun t => isoMk (α.app t) (Iso.refl _) (by simp))
    (fun f => by
      refine hom_ext ?_ ?_
      · exact α.hom.naturality f
      · simp)

/-- The comparison functor is the only one, up to a unique isomorphism over the two legs. -/
def liftUnique (K : T ⥤ PresOver F) (β : K ⋙ proj F ≅ G) (γ : K ⋙ forget F ≅ H)
    (h : ∀ t, F.map (β.hom.app t) ≫ α.hom.app t = (γ.hom.app t).base) : K ≅ lift G H α :=
  NatIso.ofComponents
    (fun t => isoMk (β.app t) ⟨(γ.hom.app t).names, (γ.inv.app t).names,
        by rw [← comp_names, Iso.hom_inv_id_app]; rfl,
        by rw [← comp_names, Iso.inv_hom_id_app]; rfl⟩ (by
      have k := (γ.hom.app t).comm
      rw [← h t] at k
      change _ = (K.obj t).cover ≫ F.map (β.hom.app t) ≫ α.hom.app t at k
      change (γ.hom.app t).names ≫ (H.obj t).cover ≫ α.inv.app t = _
      rw [reassoc_of% k]
      simp))
    (fun f => by
      refine hom_ext ?_ ?_
      · exact β.hom.naturality f
      · exact congrArg (fun k : (K ⋙ forget F).obj _ ⟶ H.obj _ => Hom.names k)
          (γ.hom.naturality f))

end Square

/-! ### Proposition 38.2: cartesian arrows and the fibration -/

section Fibration

variable {P Q R : PresOver F}

theorem base_eq_of_isHomLift {P Q : PresOver F} (f : P.base ⟶ Q.base) (φ : P ⟶ Q)
    [h : (proj F).IsHomLift f φ] : φ.base = f :=
  (IsHomLift.eq_of_isHomLift (proj F) f φ).symm

theorem isHomLift_of_base_eq {P Q : PresOver F} (f : P.base ⟶ Q.base) (φ : P ⟶ Q)
    (h : φ.base = f) : (proj F).IsHomLift f φ := by
  subst h
  exact IsHomLift.map (p := proj F) φ

/-- A pullback square is a cartesian arrow. This is the universal property of the pullback. -/
theorem isStronglyCartesian_of_isPullback (φ : P ⟶ Q)
    (h : IsPullback φ.names P.cover Q.cover (F.map φ.base)) :
    (proj F).IsStronglyCartesian φ.base φ where
  toIsHomLift := isHomLift_of_base_eq _ _ rfl
  universal_property' {R} g ψ hψ := by
    have hb : ψ.base = g ≫ φ.base := base_eq_of_isHomLift (g ≫ φ.base) ψ
    have hw : ψ.names ≫ Q.cover = (R.cover ≫ F.map g) ≫ F.map φ.base := by
      rw [ψ.comm, hb, F.map_comp, Category.assoc]
    refine ⟨⟨g, h.lift ψ.names (R.cover ≫ F.map g) hw, h.lift_snd _ _ _⟩,
      ⟨isHomLift_of_base_eq _ _ rfl, hom_ext hb.symm (h.lift_fst _ _ _)⟩, ?_⟩
    rintro χ ⟨hχ, hc⟩
    have hχb : χ.base = g := base_eq_of_isHomLift g χ
    refine hom_ext hχb (h.hom_ext ?_ ?_)
    · rw [h.lift_fst, ← hc, comp_names]
    · rw [h.lift_snd, χ.comm, hχb]

variable [Regular C]

/-- The pullback presentation `Y ×_X C ↠ Y` along `f : Y → X`. -/
@[simps]
def pull (P : PresOver F) {b : B} (f : b ⟶ P.base) : PresOver F where
  base := b
  names := pullback (F.map f) P.cover
  cover := pullback.fst _ _
  regular := inferInstance

/-- The cartesian lift of `f` at `P`. -/
@[simps]
def pullHom (P : PresOver F) {b : B} (f : b ⟶ P.base) : P.pull f ⟶ P where
  base := f
  names := pullback.snd _ _
  comm := pullback.condition.symm

theorem pullHom_isPullback (P : PresOver F) {b : B} (f : b ⟶ P.base) :
    IsPullback (P.pullHom f).names (P.pull f).cover P.cover (F.map (P.pullHom f).base) :=
  (IsPullback.of_hasPullback (F.map f) P.cover).flip

/-- **Proposition 38.2**, the cartesian lift. The pullback presentation is the cartesian lift. -/
theorem pullHom_isStronglyCartesian (P : PresOver F) {b : B} (f : b ⟶ P.base) :
    (proj F).IsStronglyCartesian f (P.pullHom f) :=
  isStronglyCartesian_of_isPullback _ (P.pullHom_isPullback f)

variable (F) in
/-- **Proposition 38.2.** The projection is a Grothendieck fibration, for `Pres(E) → E` and for
its pullback (38.1) along any functor. -/
instance isFibered : (proj F).IsFibered :=
  Functor.IsFibered.of_exists_isStronglyCartesian fun P _ f =>
    ⟨P.pull f, P.pullHom f, P.pullHom_isStronglyCartesian f⟩

/-- The arrow into a pullback presentation with prescribed projections. -/
@[simps]
def toPull (P : PresOver F) {b : B} (f : b ⟶ P.base) {R : PresOver F} (g : R.base ⟶ b)
    (ψ : R ⟶ P) (h : ψ.base = g ≫ f) : R ⟶ P.pull f where
  base := g
  names := pullback.lift (R.cover ≫ F.map g) ψ.names (by rw [ψ.comm, h]; simp)
  comm := pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem toPull_pullHom (P : PresOver F) {b : B} (f : b ⟶ P.base) {R : PresOver F}
    (g : R.base ⟶ b) (ψ : R ⟶ P) (h : ψ.base = g ≫ f) : P.toPull f g ψ h ≫ P.pullHom f = ψ :=
  hom_ext h.symm (pullback.lift_snd _ _ _)

/-- An arrow into a pullback presentation is determined by its two projections. -/
theorem pull_hom_ext (P : PresOver F) {b : B} {f : b ⟶ P.base} {R : PresOver F}
    {χ χ' : R ⟶ P.pull f} (hb : χ.base = χ'.base)
    (h : χ ≫ P.pullHom f = χ' ≫ P.pullHom f) : χ = χ' := by
  refine hom_ext hb (pullback.hom_ext ?_ (congrArg Hom.names h))
  exact χ.comm.trans ((congrArg (fun k => R.cover ≫ F.map k) hb).trans χ'.comm.symm)

/-- **Proposition 38.2**, the universal property. The cartesian arrows are exactly the pullback
squares. -/
theorem isStronglyCartesian_iff (φ : P ⟶ Q) :
    (proj F).IsStronglyCartesian φ.base φ ↔
      IsPullback φ.names P.cover Q.cover (F.map φ.base) := by
  refine ⟨fun h => ?_, isStronglyCartesian_of_isPullback φ⟩
  have := Q.pullHom_isStronglyCartesian φ.base
  have hi : φ.base = (Iso.refl P.base).hom ≫ φ.base := by simp
  let e := Functor.IsStronglyCartesian.domainIsoOfBaseIso (proj F) hi (Q.pullHom φ.base) φ
  have he : e.hom ≫ Q.pullHom φ.base = φ :=
    Functor.IsStronglyCartesian.fac (proj F) φ.base (Q.pullHom φ.base) hi φ
  have hl : (proj F).IsHomLift (𝟙 P.base) e.hom :=
    Functor.IsStronglyCartesian.domainUniqueUpToIso_inv_isHomLift (proj F) hi (Q.pullHom φ.base) φ
  have heb : e.hom.base = 𝟙 _ := base_eq_of_isHomLift (P := P) (Q := Q.pull φ.base) (𝟙 _) e.hom
  have hn : e.hom.names ≫ pullback.snd (F.map φ.base) Q.cover = φ.names :=
    congrArg Hom.names he
  have hc : e.hom.names ≫ pullback.fst (F.map φ.base) Q.cover = P.cover := by
    have := e.hom.comm
    rw [heb] at this
    simpa using this
  let n : P.names ≅ pullback (F.map φ.base) Q.cover :=
    ⟨e.hom.names, e.inv.names, by rw [← comp_names, e.hom_inv_id]; rfl,
      by rw [← comp_names, e.inv_hom_id]; rfl⟩
  exact IsPullback.of_iso (Q.pullHom_isPullback φ.base) n.symm (Iso.refl _) (Iso.refl _)
    (Iso.refl _) (by rw [Iso.refl_hom, Category.comp_id, Iso.symm_hom, Iso.eq_inv_comp]; exact hn)
    (by rw [Iso.refl_hom, Category.comp_id, Iso.symm_hom, Iso.eq_inv_comp]; exact hc)
    (by simp) (by simp)

/-! #### Coherence of iterated pullbacks -/

/-- Pullback along the identity. -/
def pullId (P : PresOver F) : P.pull (𝟙 P.base) ≅ P where
  hom := P.pullHom _
  inv := P.toPull _ (𝟙 _) (𝟙 _) (by simp)
  hom_inv_id := P.pull_hom_ext (Category.comp_id _) (by simp)
  inv_hom_id := by simp

/-- The comparison of an iterated pullback with the pullback along the composite. -/
def pullPull (P : PresOver F) {b c : B} (f : b ⟶ P.base) (g : c ⟶ b) :
    (P.pull f).pull g ≅ P.pull (g ≫ f) where
  hom := P.toPull _ (𝟙 _) ((P.pull f).pullHom g ≫ P.pullHom f) (by simp)
  inv := (P.pull f).toPull _ (𝟙 _) (P.toPull f g (P.pullHom (g ≫ f)) (by simp)) (by simp)
  hom_inv_id := by
    refine (P.pull f).pull_hom_ext (by simp) (P.pull_hom_ext (by simp) (by simp))
  inv_hom_id := P.pull_hom_ext (by simp) (by simp)

@[simp] theorem pullPull_hom_base (P : PresOver F) {b c : B} (f : b ⟶ P.base) (g : c ⟶ b) :
    (P.pullPull f g).hom.base = 𝟙 _ := rfl

@[reassoc (attr := simp)]
theorem pullPull_hom_pullHom (P : PresOver F) {b c : B} (f : b ⟶ P.base) (g : c ⟶ b) :
    (P.pullPull f g).hom ≫ P.pullHom (g ≫ f) = (P.pull f).pullHom g ≫ P.pullHom f := by
  simp [pullPull]

/-- The comparison is the only arrow with the prescribed projections. -/
theorem pullPull_hom_unique (P : PresOver F) {b c : B} (f : b ⟶ P.base) (g : c ⟶ b)
    (χ : (P.pull f).pull g ⟶ P.pull (g ≫ f)) (hb : χ.base = 𝟙 _)
    (h : χ ≫ P.pullHom (g ≫ f) = (P.pull f).pullHom g ≫ P.pullHom f) :
    χ = (P.pullPull f g).hom :=
  P.pull_hom_ext (by rw [hb, pullPull_hom_base]) (by rw [h, pullPull_hom_pullHom])

/-- Reindexing of an arrow of presentations over `b` along `g : c → b`. -/
def pullMap {P Q : PresOver F} {b c : B} (f : b ⟶ P.base) (f' : b ⟶ Q.base) (g : c ⟶ b)
    (χ : P.pull f ⟶ Q.pull f') (hχ : χ.base = 𝟙 _) :
    (P.pull f).pull g ⟶ (Q.pull f').pull g :=
  (Q.pull f').toPull g (𝟙 _) ((P.pull f).pullHom g ≫ χ) (by simp [hχ])

/-- Pullbacks along equal arrows are equal. -/
def pullCongr (P : PresOver F) {b : B} {f g : b ⟶ P.base} (h : f = g) : P.pull f ≅ P.pull g :=
  eqToIso (by rw [h])

@[simp] theorem pullCongr_hom_base (P : PresOver F) {b : B} {f g : b ⟶ P.base} (h : f = g) :
    (P.pullCongr h).hom.base = 𝟙 _ := by subst h; rfl

@[reassoc (attr := simp)]
theorem pullCongr_hom_pullHom (P : PresOver F) {b : B} {f g : b ⟶ P.base} (h : f = g) :
    (P.pullCongr h).hom ≫ P.pullHom g = P.pullHom f := by
  subst h; simp [pullCongr]

/-- **Proposition 38.2**, coherence for three successive pullbacks. Both sides are the unique arrow
with the prescribed projections. -/
theorem pullPull_assoc (P : PresOver F) {b c d : B} (f : b ⟶ P.base) (g : c ⟶ b) (h : d ⟶ c) :
    ((P.pull f).pullPull g h).hom ≫ (P.pullPull f (h ≫ g)).hom =
      ((P.pull f).pull g).toPull h (𝟙 _) (((P.pull f).pull g).pullHom h) (by simp) ≫
        (P.pull (g ≫ f)).toPull h (𝟙 _)
          (((P.pull f).pull g).pullHom h ≫ (P.pullPull f g).hom) (by simp) ≫
        (P.pullPull (g ≫ f) h).hom ≫ (P.pullCongr (Category.assoc h g f).symm).hom := by
  refine P.pull_hom_ext (by simp) ?_
  simp

/-- **Proposition 38.2**, coherence for a pullback along an identity on either side. -/
theorem pullPull_id_left (P : PresOver F) {b : B} (f : b ⟶ P.base) :
    (P.pullPull f (𝟙 b)).hom ≫ (P.pullCongr (Category.id_comp f)).hom =
      (P.pull f).pullHom (𝟙 b) :=
  P.pull_hom_ext (by rw [comp_base, pullCongr_hom_base]; exact Category.comp_id _) (by simp)

theorem pullPull_id_right (P : PresOver F) {b : B} (f : b ⟶ P.base) :
    (P.pullPull (𝟙 P.base) f).hom ≫ (P.pullCongr (Category.comp_id f)).hom =
      P.toPull f (𝟙 _) ((P.pull (𝟙 P.base)).pullHom f ≫ P.pullHom (𝟙 P.base))
        ((Category.comp_id f).trans (Category.id_comp f).symm) :=
  P.pull_hom_ext (by simp) (by simp)

end Fibration

/-! ### Lemma 38.7: implementations -/

section Implementation

variable [HasPullbacks C] {P Q : PresOver F}

omit [HasPullbacks C] in
/-- **Lemma 38.7.** Over a projective source every arrow has an implementation. -/
theorem exists_implementation (hP : RegularProjective P.names) (f : P.base ⟶ Q.base) :
    ∃ φ : P ⟶ Q, φ.base = f := by
  obtain ⟨g, hg⟩ := hP Q.cover (P.cover ≫ F.map f)
  exact ⟨⟨f, g, hg⟩, rfl⟩

/-- Two implementations have the same denotation exactly when their pair factors through the
kernel pair of the target interpretation. -/
theorem same_denotation_iff (φ ψ : P ⟶ Q) : F.map φ.base = F.map ψ.base ↔
    ∃ t : P.names ⟶ pullback Q.cover Q.cover,
      t ≫ pullback.fst _ _ = φ.names ∧ t ≫ pullback.snd _ _ = ψ.names := by
  constructor
  · intro h
    exact ⟨pullback.lift φ.names ψ.names (by rw [φ.comm, ψ.comm, h]), by simp, by simp⟩
  · rintro ⟨t, h₁, h₂⟩
    have : Epi P.cover := inferInstance
    rw [← cancel_epi P.cover, ← φ.comm, ← ψ.comm, ← h₁, ← h₂, Category.assoc, Category.assoc,
      pullback.condition]

/-- **Lemma 38.7**, second clause. Two implementations of one arrow factor through the kernel
pair. -/
theorem factors_of_base_eq (φ ψ : P ⟶ Q) (h : φ.base = ψ.base) :
    ∃ t : P.names ⟶ pullback Q.cover Q.cover,
      t ≫ pullback.fst _ _ = φ.names ∧ t ≫ pullback.snd _ _ = ψ.names :=
  (same_denotation_iff φ ψ).mp (by rw [h])

end Implementation

end PresOver

/-! ### Section 7.1.1: the fibre category and common refinements -/

/-- The fibre `Pres(E)_X`: the regular-epimorphic presentations of `X`, with translations of names
over `X`. -/
abbrev PresAt (X : C) := ObjectProperty.FullSubcategory fun q : Over X => IsRegularEpi q.hom

namespace PresAt

variable {X Y : C}

instance (P : PresAt X) : IsRegularEpi P.obj.hom := P.property

/-- The presentation with a given interpretation. -/
abbrev mk {D : C} (q : D ⟶ X) [h : IsRegularEpi q] : PresAt X := ⟨Over.mk q, h⟩

/-- A translation of names over `X`. -/
abbrev homMk {P Q : PresAt X} (t : P.obj.left ⟶ Q.obj.left) (h : t ≫ Q.obj.hom = P.obj.hom) :
    P ⟶ Q := ObjectProperty.homMk (Over.homMk t h)

variable {F : B ⥤ C}

variable (F) in
/-- The inclusion of the fibre over `b` in the total category. -/
@[simps]
def incl (b : B) : PresAt (F.obj b) ⥤ PresOver F where
  obj P := ⟨b, P.obj.left, P.obj.hom, P.property⟩
  map t := ⟨𝟙 b, t.hom.left, by
    have := Over.w t.hom
    rw [F.map_id]
    exact this.trans (Category.comp_id _).symm⟩

theorem incl_proj (b : B) :
    incl F b ⋙ PresOver.proj F = (Functor.const _).obj b := rfl

/-- `PresAt (F b)` is the fibre of the projection over `b`. -/
instance isEquivalence_fiber (b : B) :
    (Functor.Fiber.inducedFunctor (incl_proj (F := F) b)).IsEquivalence where
  faithful := ⟨fun {P Q} s t h => by
    apply ObjectProperty.hom_ext
    apply Over.OverMorphism.ext
    exact congrArg (fun k => PresOver.Hom.names (Functor.Fiber.fiberInclusion.map k)) h⟩
  full := ⟨fun {P Q} φ => by
    have hφ := φ.property
    let ψ : (incl F b).obj P ⟶ (incl F b).obj Q := φ.val
    have hb : ψ.base = 𝟙 b := PresOver.base_eq_of_isHomLift (𝟙 b) ψ
    have hc : ψ.names ≫ Q.obj.hom = P.obj.hom := by
      have h₁ : ψ.names ≫ Q.obj.hom = P.obj.hom ≫ F.map ψ.base := ψ.comm
      have h₂ : F.map ψ.base = 𝟙 _ := (congrArg F.map hb).trans (F.map_id b)
      exact h₁.trans ((congrArg (P.obj.hom ≫ ·) h₂).trans (Category.comp_id _))
    refine ⟨homMk ψ.names hc, ?_⟩
    apply Functor.Fiber.hom_ext
    exact PresOver.hom_ext hb.symm rfl⟩
  essSurj := ⟨fun ⟨P, hP⟩ => by
    subst hP
    exact ⟨mk P.cover, ⟨Iso.refl _⟩⟩⟩

variable (F) in
/-- The projection has the categories `PresAt (F b)` as its fibres. -/
@[instance_reducible]
def hasFibers : HasFibers (PresOver.proj F) where
  Fib b := PresAt (F.obj b)
  ι := incl F
  comp_const := incl_proj

/-- An isomorphism of presented objects gives an equivalence of fibres. -/
def congr (e : X ≅ Y) : PresAt X ≌ PresAt Y where
  functor := ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ Over.map e.hom) fun P =>
    have : IsRegularEpi P.obj.hom := P.property
    isRegularEpi_comp_iso P.obj.hom e.hom
  inverse := ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ Over.map e.inv) fun P =>
    have : IsRegularEpi P.obj.hom := P.property
    isRegularEpi_comp_iso P.obj.hom e.inv
  unitIso := NatIso.ofComponents
    (fun P => ObjectProperty.isoMk _ (Over.isoMk (Iso.refl _) (by simp)))
    (fun f => by apply ObjectProperty.hom_ext; apply Over.OverMorphism.ext; simp)
  counitIso := NatIso.ofComponents
    (fun P => ObjectProperty.isoMk _ (Over.isoMk (Iso.refl _) (by simp)))
    (fun f => by apply ObjectProperty.hom_ext; apply Over.OverMorphism.ext; simp)
  functor_unitIso_comp P := by
    apply ObjectProperty.hom_ext; apply Over.OverMorphism.ext; simp

section Refinement

variable [Regular C] (P Q : PresAt X)

/-- The common refinement `C ×_X D` of two presentations. -/
def refinement : PresAt X :=
  have : IsRegularEpi (pullback.fst P.obj.hom Q.obj.hom ≫ P.obj.hom) := isRegularEpi_comp _ _
  mk (pullback.fst P.obj.hom Q.obj.hom ≫ P.obj.hom)

/-- The projection of the common refinement to the first presentation. -/
def refinementFst : refinement P Q ⟶ P := homMk (pullback.fst P.obj.hom Q.obj.hom) rfl

/-- The projection of the common refinement to the second presentation. -/
def refinementSnd : refinement P Q ⟶ Q :=
  homMk (pullback.snd P.obj.hom Q.obj.hom) pullback.condition.symm

instance : IsRegularEpi (refinementFst P Q).hom.left :=
  inferInstanceAs (IsRegularEpi (pullback.fst P.obj.hom Q.obj.hom))

instance : IsRegularEpi (refinementSnd P Q).hom.left :=
  inferInstanceAs (IsRegularEpi (pullback.snd P.obj.hom Q.obj.hom))

/-- The common refinement is the product in the fibre category. -/
def refinementIsLimit :
    IsLimit (BinaryFan.mk (refinementFst P Q) (refinementSnd P Q)) :=
  BinaryFan.isLimitMk
    (fun s => homMk (pullback.lift s.fst.hom.left s.snd.hom.left
        ((Over.w s.fst.hom).trans (Over.w s.snd.hom).symm))
      (by
        change pullback.lift _ _ _ ≫ pullback.fst _ _ ≫ P.obj.hom = _
        rw [pullback.lift_fst_assoc]
        exact Over.w s.fst.hom))
    (fun s => by
      apply ObjectProperty.hom_ext; apply Over.OverMorphism.ext
      exact pullback.lift_fst _ _ _)
    (fun s => by
      apply ObjectProperty.hom_ext; apply Over.OverMorphism.ext
      exact pullback.lift_snd _ _ _)
    (fun s m h₁ h₂ => by
      apply ObjectProperty.hom_ext; apply Over.OverMorphism.ext
      refine pullback.hom_ext ?_ ?_
      · exact (congrArg (fun k => k.hom.left) h₁).trans
          (pullback.lift_fst (f := P.obj.hom) (g := Q.obj.hom) _ _ _).symm
      · exact (congrArg (fun k => k.hom.left) h₂).trans
          (pullback.lift_snd (f := P.obj.hom) (g := Q.obj.hom) _ _ _).symm)

end Refinement

end PresAt

variable (C) in
/-- Every object has a regular-projective cover. -/
def EnoughRegularProjectives : Prop :=
  ∀ X : C, ∃ (P : C) (q : P ⟶ X), RegularProjective P ∧ IsRegularEpi q

/-- Two presentations have a common projective refinement, whose comparison maps are regular
epimorphisms over `X`. -/
theorem PresAt.exists_projective_refinement [Regular C] (hC : EnoughRegularProjectives C) {X : C}
    (P Q : PresAt X) : ∃ (R : PresAt X) (a : R ⟶ P) (b : R ⟶ Q), RegularProjective R.obj.left ∧
      IsRegularEpi a.hom.left ∧ IsRegularEpi b.hom.left := by
  obtain ⟨W, c, hW, hc⟩ := hC (refinement P Q).obj.left
  have : IsRegularEpi (c ≫ (refinement P Q).obj.hom) := isRegularEpi_comp _ _
  let k : mk (c ≫ (refinement P Q).obj.hom) ⟶ refinement P Q := homMk c rfl
  exact ⟨mk (c ≫ (refinement P Q).obj.hom), k ≫ refinementFst P Q, k ≫ refinementSnd P Q, hW,
    isRegularEpi_comp c (refinementFst P Q).hom.left,
    isRegularEpi_comp c (refinementSnd P Q).hom.left⟩

/-- A presentation has a projective refinement. This replaces a pullback presentation whose names
are no longer projective. -/
theorem PresAt.exists_projective_cover [Regular C] (hC : EnoughRegularProjectives C) {X : C}
    (P : PresAt X) : ∃ (R : PresAt X) (a : R ⟶ P), RegularProjective R.obj.left ∧
      IsRegularEpi a.hom.left := by
  obtain ⟨W, c, hW, hc⟩ := hC P.obj.left
  have : IsRegularEpi (c ≫ P.obj.hom) := isRegularEpi_comp _ _
  exact ⟨mk (c ≫ P.obj.hom), homMk c rfl, hW, hc⟩

/-! ### Proposition 38.8: descent of maps of names -/

section Descent

variable [HasPullbacks C] {D D' X Y Z : C} (q : D ⟶ X) (r : D' ⟶ Y)

/-- A map of names `u` denotes `f`. -/
def Denotes (u : D ⟶ D') (f : X ⟶ Y) : Prop := u ≫ r = q ≫ f

/-- **Proposition 38.8**, existence. A map of names descends exactly when its interpretation
equalizes the kernel pair. -/
theorem descends_iff [IsRegularEpi q] (u : D ⟶ D') :
    (∃ f, Denotes q r u f) ↔ pullback.fst q q ≫ u ≫ r = pullback.snd q q ≫ u ≫ r := by
  constructor
  · rintro ⟨f, hf⟩
    rw [show u ≫ r = q ≫ f from hf, pullback.condition_assoc]
  · intro h
    have : IsRegularEpi q := inferInstance
    obtain ⟨⟨W, a, b, w, hl⟩⟩ := this
    have hab : a ≫ u ≫ r = b ≫ u ≫ r := by
      have := congrArg (pullback.lift a b w ≫ ·) h
      simpa using this
    obtain ⟨f, hf⟩ := Cofork.IsColimit.desc' hl (u ≫ r) hab
    exact ⟨f, hf.symm⟩

omit [HasPullbacks C] in
/-- **Proposition 38.8**, uniqueness of the descent. -/
theorem descends_unique [IsRegularEpi q] {u : D ⟶ D'} {f g : X ⟶ Y} (hf : Denotes q r u f)
    (hg : Denotes q r u g) : f = g := by
  have : Epi q := inferInstance
  exact (cancel_epi q).mp (hf.symm.trans hg)

/-- **Proposition 38.8**, equality of descents. Two maps of names have the same descent exactly when
their pair factors through the kernel pair of the target. -/
theorem descent_eq_iff [IsRegularEpi q] {u w : D ⟶ D'} {f g : X ⟶ Y} (hf : Denotes q r u f)
    (hg : Denotes q r w g) : f = g ↔ ∃ t : D ⟶ pullback r r,
      t ≫ pullback.fst r r = u ∧ t ≫ pullback.snd r r = w := by
  have : Epi q := inferInstance
  constructor
  · rintro rfl
    exact ⟨pullback.lift u w (hf.trans hg.symm), by simp, by simp⟩
  · rintro ⟨t, rfl, rfl⟩
    rw [← cancel_epi q, ← show _ = q ≫ f from hf, ← show _ = q ≫ g from hg, Category.assoc,
      Category.assoc, pullback.condition]

omit [HasPullbacks C] in
/-- Denotation is preserved by composition. -/
theorem Denotes.comp {E : C} {q : D ⟶ X} {r : D' ⟶ Y} {s : E ⟶ Z} {u : D ⟶ D'} {w : D' ⟶ E}
    {f : X ⟶ Y} {g : Y ⟶ Z} (hu : Denotes q r u f) (hw : Denotes r s w g) :
    Denotes q s (u ≫ w) (f ≫ g) := by
  unfold Denotes at *
  rw [Category.assoc, hw, reassoc_of% hu]

omit [HasPullbacks C] in
/-- Semantic equality is preserved by composing implementations on either side. -/
theorem denotation_congr {E : C} {r : D' ⟶ Y} {s : E ⟶ Z} {u u' : D ⟶ D'} {w w' : D' ⟶ E}
    {g : Y ⟶ Z} (hu : u ≫ r = u' ≫ r) (hw : Denotes r s w g) (h : w ≫ s = w' ≫ s) :
    (u ≫ w) ≫ s = (u' ≫ w') ≫ s := by
  rw [Category.assoc, Category.assoc, ← h, show w ≫ s = r ≫ g from hw, reassoc_of% hu]

/-- Implementations between two presentations: the maps of names which descend. -/
def Implementation := {u : D ⟶ D' // ∃ f, Denotes q r u f}

/-- Semantic equality of implementations. -/
instance implementationSetoid : Setoid (Implementation q r) where
  r u w := u.val ≫ r = w.val ≫ r
  iseqv := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩

omit [HasPullbacks C] in
/-- Over a projective source every arrow has an implementation between the two covers. -/
theorem exists_denotes [IsRegularEpi r] (hD : RegularProjective D) (f : X ⟶ Y) :
    ∃ u, Denotes q r u f := hD r (q ≫ f)

/-- The quotient of implementations recovers the original hom-set. -/
def implementationEquiv [IsRegularEpi q] [IsRegularEpi r] (hD : RegularProjective D) :
    Quotient (implementationSetoid q r) ≃ (X ⟶ Y) :=
  Equiv.ofBijective
    (Quotient.lift (fun u => u.property.choose) fun u w h =>
      descends_unique q r (u := u.val) u.property.choose_spec
        (show _ = _ from (show u.val ≫ r = w.val ≫ r from h).trans w.property.choose_spec))
    ⟨by
      rintro ⟨u⟩ ⟨w⟩ h
      refine Quotient.sound (show u.val ≫ r = w.val ≫ r from ?_)
      have hu : u.val ≫ r = q ≫ u.property.choose := u.property.choose_spec
      have hw : w.val ≫ r = q ≫ w.property.choose := w.property.choose_spec
      rw [hu, hw]
      exact congrArg (q ≫ ·) h, fun f => by
      obtain ⟨u, hu⟩ := exists_denotes q r hD f
      exact ⟨⟦⟨u, f, hu⟩⟧, descends_unique q r (Exists.choose_spec (⟨f, hu⟩ : ∃ _, _)) hu⟩⟩

omit [HasPullbacks C] in
theorem implementationEquiv_mk [HasPullbacks C] [IsRegularEpi q] [IsRegularEpi r]
    (hD : RegularProjective D) (u : Implementation q r) :
    Denotes q r u.val (implementationEquiv q r hD ⟦u⟧) := u.property.choose_spec

end Descent

/-! ### Contextual names -/

section ContextualNames

variable [Regular C] {D X S T : C} (q : D ⟶ X) (x : S ⟶ X)

/-- A contextual name for `x : S → X`: a section of the pulled-back presentation `x*C ↠ S`. -/
def ContextualName := {s : S ⟶ pullback x q // s ≫ pullback.fst x q = 𝟙 S}

namespace ContextualName

variable {q x}

/-- The map of names carried by a contextual name. -/
def name (s : ContextualName q x) : S ⟶ D := s.val ≫ pullback.snd x q

/-- A contextual name denotes `x`. -/
theorem name_denotes (s : ContextualName q x) : s.name ≫ q = x := by
  rw [name, Category.assoc, ← pullback.condition, reassoc_of% s.property]

variable (q x) in
/-- Contextual names of `x` are the lifts of `x` through the presentation. -/
def equivLift : ContextualName q x ≃ {n : S ⟶ D // n ≫ q = x} where
  toFun s := ⟨s.name, s.name_denotes⟩
  invFun n := ⟨pullback.lift (𝟙 S) n.val (by rw [n.property, Category.id_comp]), by simp⟩
  left_inv s := by
    refine Subtype.ext (pullback.hom_ext ?_ ?_)
    · simpa using s.property.symm
    · simp [name]
  right_inv n := Subtype.ext (by simp [name])

/-- Reindexing of a contextual name along `t : T → S`. -/
def reindex (s : ContextualName q x) (t : T ⟶ S) : ContextualName q (t ≫ x) :=
  (equivLift q (t ≫ x)).symm ⟨t ≫ s.name, by rw [Category.assoc, s.name_denotes]⟩

@[simp] theorem reindex_name (s : ContextualName q x) (t : T ⟶ S) :
    (s.reindex t).name = t ≫ s.name :=
  congrArg Subtype.val ((equivLift q (t ≫ x)).apply_symm_apply _)

/-- Reindexing of names is cartesian reindexing: it is the pullback of the section along the
cartesian square over `t`. -/
theorem reindex_section (s : ContextualName q x) (t : T ⟶ S) :
    (s.reindex t).val ≫ pullback.map (t ≫ x) q x q t (𝟙 D) (𝟙 X) (by simp) (by simp) =
      t ≫ s.val := by
  refine pullback.hom_ext ?_ ?_
  · simp [reassoc_of% (s.reindex t).property, s.property]
  · have := s.reindex_name t
    simpa [name] using this

/-- A contextual name exists over a projective context. -/
theorem exists_of_projective [IsRegularEpi q] (hS : RegularProjective S) (x : S ⟶ X) :
    Nonempty (ContextualName q x) := by
  obtain ⟨n, hn⟩ := hS q x
  exact ⟨(equivLift q x).symm ⟨n, hn⟩⟩

/-- A contextual name exists after pulling back to a projective cover of the context. -/
theorem exists_after_cover (hC : EnoughRegularProjectives C) [IsRegularEpi q] (x : S ⟶ X) :
    ∃ (T : C) (t : T ⟶ S), RegularProjective T ∧ IsRegularEpi t ∧
      Nonempty (ContextualName q (t ≫ x)) := by
  obtain ⟨T, t, hT, ht⟩ := hC S
  exact ⟨T, t, hT, ht, exists_of_projective hT _⟩

/-- Two contextual names of `x` over two refinements of the context agree in denotation on their
common refinement. -/
theorem agree {T' : C} {t : T ⟶ S} {t' : T' ⟶ S} (s : ContextualName q (t ≫ x))
    (s' : ContextualName q (t' ≫ x)) :
    (s.reindex (pullback.fst t t')).name ≫ q = (s'.reindex (pullback.snd t t')).name ≫ q := by
  rw [name_denotes, name_denotes, pullback.condition_assoc]

/-- The equivalent form as a map into the kernel pair. -/
theorem agree_kernel {T' : C} {t : T ⟶ S} {t' : T' ⟶ S} (s : ContextualName q (t ≫ x))
    (s' : ContextualName q (t' ≫ x)) : ∃ k : pullback t t' ⟶ pullback q q,
      k ≫ pullback.fst q q = pullback.fst t t' ≫ s.name ∧
        k ≫ pullback.snd q q = pullback.snd t t' ≫ s'.name :=
  ⟨pullback.lift (pullback.fst t t' ≫ s.name) (pullback.snd t t' ≫ s'.name)
    (by simpa using agree s s'), by simp, by simp⟩

end ContextualName

end ContextualNames

end EffectiveDomainTheory
