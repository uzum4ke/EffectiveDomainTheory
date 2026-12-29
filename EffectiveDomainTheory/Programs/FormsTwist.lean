import EffectiveDomainTheory.Programs.FormsIsom
import EffectiveDomainTheory.PartialFunctions.LawvereFixedPoints
import EffectiveTopos.ExactCompletion.ExactCategory

/-!
# Torsors and twisted forms (Proposition 38.10(i))

Work in the slice `𝒯/X` of a topos and fix an internal group `G` (`GrpObj G`).

* A **right `G`-torsor** (`RightTorsor G`), as in the descent formalism, is an epimorphism
  `T ↠ X` with a right action of `G` for which `T ×_X G → T ×_X T`, `(t, g) ↦ (t, tg)`, is
  an isomorphism. Every morphism of torsors is invertible (`RightTorsor.isIso`).
* For a left `G`-object `A` and a torsor `T`, the diagonal action `(t, a)g = (tg, g⁻¹a)` on
  `T ×_X A` has an orbit equivalence relation (`Twist.orbitRel`). Its quotient, supplied by
  exactness, is the **associated object** `T ×^G A = (T ×_X A)/G` (`Twist.twistObj`). The quotient
  map is the coequalizer of the orbit relation (`Twist.isCoequalizer`).
* **After pullback along `T ↠ X`, the local torsor element identifies the quotient with `A`**:
  `(t, a) ↦ (t, [t, a])` is an isomorphism `T ×_X A ≅ T ×_X (T ×^G A)` (`Twist.localIso`).
  So `T ×^G A` is locally `A`, and if `A ↠ X` is epic then so is `T ×^G A ↠ X`
  (`Twist.isRegularEpi_twistObj`).
* Equivariant maps, and morphisms of torsors, descend through the quotients (`Twist.twistMap`,
  `Twist.twistTMap`). A descended map is an isomorphism when it is one after the cover `T`
  (`Twist.isIso_desc`). Monomorphisms and regular epimorphisms are kept (`Twist.mono_twistMap`,
  `Twist.isRegularEpi_twistMap`).
-/

noncomputable section

universe u v

namespace EffectiveDomainTheory.Forms

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory
open scoped MonObj

variable {𝒯 : Type u} [Category.{v} 𝒯] [EffectiveTopos.ExactCategory 𝒯] {X : 𝒯}

/-! ## Arrows over `X` checked after a cover -/

section Over

variable {A B : Over X}

omit [EffectiveTopos.ExactCategory 𝒯] in
/-- An arrow over `X` that is monic, with strong epic underlying arrow, is invertible. -/
theorem isIso_of_mono_of_strongEpi_left (f : A ⟶ B) [Mono f] [StrongEpi f.left] : IsIso f := by
  have : IsIso f.left := isIso_of_mono_of_strongEpi f.left
  have : IsIso ((Over.forget X).map f) := this
  exact isIso_of_reflects_iso f (Over.forget X)

omit [EffectiveTopos.ExactCategory 𝒯] in
/-- An arrow over `X` with epic underlying arrow is epic. -/
theorem epi_of_epi_left (f : A ⟶ B) [Epi f.left] : Epi f :=
  ⟨fun g h e => Over.OverMorphism.ext ((cancel_epi f.left).mp (by
    simpa only [Over.comp_left] using congrArg CommaMorphism.left e))⟩

/-- Pulling back by an object over `X` keeps regular epimorphisms. -/
instance isRegularEpi_whiskerLeft_left (U : Over X) (f : A ⟶ B) [IsRegularEpi f.left] :
    IsRegularEpi (U ◁ f).left := by
  have s : IsPullback ((U ◁ f).left ≫ pullback.fst U.hom B.hom) (pullback.snd U.hom A.hom)
      U.hom (f.left ≫ B.hom) := by
    rw [Over.whiskerLeft_left_fst, Over.w f]
    exact IsPullback.of_hasPullback _ _
  have sq := IsPullback.of_right s (Over.whiskerLeft_left_snd f)
    (IsPullback.of_hasPullback U.hom B.hom)
  apply Regular.regularEpiIsStableUnderBaseChange.of_isPullback sq.flip
  dsimp [MorphismProperty.regularEpi]
  infer_instance

/-- The second projection out of `U ×_X A` is regular epic when `U ↠ X` is. -/
instance isRegularEpi_snd_left (U A : Over X) [IsRegularEpi U.hom] :
    IsRegularEpi (snd U A).left := by
  change IsRegularEpi (pullback.snd U.hom A.hom)
  infer_instance

instance epi_snd (U A : Over X) [IsRegularEpi U.hom] : Epi (snd U A) :=
  epi_of_epi_left _

/-- **Monomorphisms are checked after a cover** `U ↠ X`. -/
theorem mono_of_mono_whiskerLeft (U : Over X) [IsRegularEpi U.hom] (k : A ⟶ B)
    [Mono (U ◁ k)] : Mono k where
  right_cancellation {W} a b h := by
    have h' : U ◁ a ≫ U ◁ k = U ◁ b ≫ U ◁ k := by
      rw [← MonoidalCategory.whiskerLeft_comp, h, MonoidalCategory.whiskerLeft_comp]
    have h'' := (cancel_mono _).mp h'
    have : snd U W ≫ a = snd U W ≫ b := by
      rw [← whiskerLeft_snd, h'', whiskerLeft_snd]
    exact (cancel_epi (snd U W)).mp this

/-- **Isomorphisms are checked after a cover** `U ↠ X`. -/
theorem isIso_of_isIso_whiskerLeft (U : Over X) [IsRegularEpi U.hom] (k : A ⟶ B)
    [IsIso (U ◁ k)] : IsIso k := by
  have := mono_of_mono_whiskerLeft U k
  have : IsIso (U ◁ k).left := inferInstanceAs (IsIso ((Over.forget X).map (U ◁ k)))
  have : StrongEpi ((snd U A).left ≫ k.left) := by
    rw [← Over.comp_left, ← whiskerLeft_snd, Over.comp_left]
    infer_instance
  have := strongEpi_of_strongEpi (snd U A).left k.left
  exact isIso_of_mono_of_strongEpi_left k

omit [EffectiveTopos.ExactCategory 𝒯] in
/-- Jointly monic pairs over `X` stay jointly monic in `𝒯`. -/
theorem jointlyMono₂_forget {R P : Over X} (p₁ p₂ : R ⟶ P) [JointlyMono₂ p₁ p₂] :
    JointlyMono₂ ((Over.forget X).map p₁) ((Over.forget X).map p₂) where
  right_cancellation W f g h₁ h₂ := by
    have hw : g ≫ R.hom = f ≫ R.hom := by
      rw [← Over.w p₁, ← Category.assoc, ← Category.assoc]
      exact congrArg (· ≫ P.hom) h₁.symm
    have := JointlyMono₂.right_cancellation (p₁ := p₁) (p₂ := p₂)
      (Over.homMk f rfl : Over.mk (f ≫ R.hom) ⟶ R) (Over.homMk g hw)
      (Over.OverMorphism.ext h₁) (Over.OverMorphism.ext h₂)
    exact congrArg CommaMorphism.left this

end Over

/-! ## Torsors -/

section Torsor

variable {G : Over X} [GrpObj G]

variable (G) in
/-- A **right `G`-torsor**: an epimorphism `T ↠ X` with a right action of `G` such that
`T ×_X G → T ×_X T`, `(t, g) ↦ (t, tg)`, is an isomorphism. -/
structure RightTorsor where
  /-- The underlying object over `X`. -/
  T : Over X
  /-- The right action. -/
  act : T ⊗ G ⟶ T
  act_one : ∀ {Z : Over X} (t : Z ⟶ T), lift t 1 ≫ act = t
  act_mul : ∀ {Z : Over X} (t : Z ⟶ T) (g h : Z ⟶ G),
    lift t (g * h) ≫ act = lift (lift t g ≫ act) h ≫ act
  epi : Epi T.hom
  isIso_shear : IsIso (lift (fst T G) act)

namespace RightTorsor

variable (P Q R : RightTorsor G) {Z Z' : Over X}

/-- The action at generalized elements, `tg`. -/
def smul (t : Z ⟶ P.T) (g : Z ⟶ G) : Z ⟶ P.T := lift t g ≫ P.act

@[simp]
theorem smul_one (t : Z ⟶ P.T) : P.smul t 1 = t := P.act_one t

theorem smul_mul (t : Z ⟶ P.T) (g h : Z ⟶ G) : P.smul t (g * h) = P.smul (P.smul t g) h :=
  P.act_mul t g h

@[reassoc]
theorem comp_smul (k : Z' ⟶ Z) (t : Z ⟶ P.T) (g : Z ⟶ G) :
    k ≫ P.smul t g = P.smul (k ≫ t) (k ≫ g) := by
  simp only [smul, comp_lift_assoc]

/-- The shear map `(t, g) ↦ (t, tg)`. -/
def shear : P.T ⊗ G ⟶ P.T ⊗ P.T := lift (fst P.T G) P.act

instance : IsIso P.shear := P.isIso_shear

theorem lift_shear (t : Z ⟶ P.T) (g : Z ⟶ G) : lift t g ≫ P.shear = lift t (P.smul t g) := by
  simp only [shear, comp_lift, lift_fst, smul]

@[reassoc (attr := simp)]
theorem inv_shear_fst : inv P.shear ≫ fst _ _ = fst _ _ := by
  rw [IsIso.inv_comp_eq, shear, lift_fst]

/-- The difference `δ(t, t')`, the unique `g` with `tg = t'`. -/
def diff (t t' : Z ⟶ P.T) : Z ⟶ G := lift t t' ≫ inv P.shear ≫ snd _ _

theorem lift_inv_shear (t t' : Z ⟶ P.T) : lift t t' ≫ inv P.shear = lift t (P.diff t t') := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, inv_shear_fst, lift_fst, lift_fst]
  · rw [Category.assoc, lift_snd, diff]

@[simp]
theorem smul_diff (t t' : Z ⟶ P.T) : P.smul t (P.diff t t') = t' := by
  have h : lift t (P.diff t t') ≫ P.shear = lift t t' := by
    rw [← lift_inv_shear, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  have := congrArg (· ≫ snd _ _) h
  simp only [lift_shear, lift_snd] at this
  exact this

@[simp]
theorem diff_smul (t : Z ⟶ P.T) (g : Z ⟶ G) : P.diff t (P.smul t g) = g := by
  rw [diff, ← lift_shear, Category.assoc, IsIso.hom_inv_id_assoc, lift_snd]

theorem smul_left_cancel {t : Z ⟶ P.T} {g g' : Z ⟶ G} (h : P.smul t g = P.smul t g') :
    g = g' := by
  rw [← P.diff_smul t g, h, diff_smul]

theorem comp_diff (k : Z' ⟶ Z) (t t' : Z ⟶ P.T) :
    k ≫ P.diff t t' = P.diff (k ≫ t) (k ≫ t') := by
  simp only [diff, comp_lift_assoc]

variable {P Q R}

/-- A **morphism of torsors**: an equivariant map over `X`. -/
@[ext]
structure Hom (P Q : RightTorsor G) where
  /-- The underlying map. -/
  hom : P.T ⟶ Q.T
  equivariant : ∀ {Z : Over X} (t : Z ⟶ P.T) (g : Z ⟶ G),
    P.smul t g ≫ hom = Q.smul (t ≫ hom) g

instance : Category (RightTorsor G) where
  Hom := Hom
  id P := ⟨𝟙 _, fun t g => by rw [Category.comp_id, Category.comp_id]⟩
  comp f g := ⟨f.hom ≫ g.hom, fun t h => by
    rw [← Category.assoc, f.equivariant, g.equivariant, Category.assoc]⟩

@[ext]
theorem hom_ext {f g : P ⟶ Q} (h : f.hom = g.hom) : f = g := Hom.ext h

@[simp]
theorem id_hom : Hom.hom (𝟙 P) = 𝟙 P.T := rfl

@[simp, reassoc]
theorem comp_hom (f : P ⟶ Q) (g : Q ⟶ R) : (f ≫ g).hom = f.hom ≫ g.hom := rfl

section Topos

variable {Ω : 𝒯} (ρ : SubobjectRepresentableBy Ω)
include ρ

variable (P) in
/-- In a topos the epimorphism `T ↠ X` is regular. -/
theorem isRegularEpi_T : IsRegularEpi P.T.hom := by
  have := P.epi
  exact isRegularEpi_of_epi ρ P.T.hom

/-- **Every morphism of torsors is an isomorphism.** -/
theorem isIso_hom (f : P ⟶ Q) : IsIso f.hom := by
  have : Mono f.hom := ⟨fun {W} x y h => by
    have h₁ : Q.smul (x ≫ f.hom) (P.diff x y) = Q.smul (x ≫ f.hom) 1 := by
      rw [← f.equivariant, smul_diff, Q.smul_one, h]
    rw [← P.smul_diff x y, Q.smul_left_cancel h₁, P.smul_one]⟩
  have hs : P.smul (fst P.T Q.T) (Q.diff (fst P.T Q.T ≫ f.hom) (snd P.T Q.T)) ≫ f.hom =
      snd P.T Q.T := by
    rw [f.equivariant, smul_diff]
  have : StrongEpi ((P.smul (fst P.T Q.T) (Q.diff (fst P.T Q.T ≫ f.hom) (snd P.T Q.T))).left ≫
      f.hom.left) := by
    rw [← Over.comp_left, hs]
    have : IsRegularEpi P.T.hom := P.isRegularEpi_T ρ
    infer_instance
  have := strongEpi_of_strongEpi
    (P.smul (fst P.T Q.T) (Q.diff (fst P.T Q.T ≫ f.hom) (snd P.T Q.T))).left f.hom.left
  exact isIso_of_mono_of_strongEpi_left f.hom

/-- The inverse of a morphism of torsors is equivariant. -/
theorem isIso (f : P ⟶ Q) : IsIso f := by
  have := isIso_hom ρ f
  refine ⟨⟨inv f.hom, fun t g => ?_⟩, hom_ext (IsIso.hom_inv_id f.hom),
    hom_ext (IsIso.inv_hom_id f.hom)⟩
  rw [← cancel_mono f.hom, Category.assoc, IsIso.inv_hom_id, Category.comp_id, f.equivariant,
    Category.assoc, IsIso.inv_hom_id, Category.comp_id]

end Topos

end RightTorsor

end Torsor

/-! ## Left actions -/

section Action

variable {G : Over X} [GrpObj G]

variable (G) in
/-- A **left action** of `G` on `A` in `𝒯/X`. -/
structure LeftAction (A : Over X) where
  /-- The action map. -/
  act : G ⊗ A ⟶ A
  one_act : ∀ {Z : Over X} (a : Z ⟶ A), lift 1 a ≫ act = a
  mul_act : ∀ {Z : Over X} (g h : Z ⟶ G) (a : Z ⟶ A),
    lift (g * h) a ≫ act = lift g (lift h a ≫ act) ≫ act

namespace LeftAction

variable {A B D : Over X} (L : LeftAction G A) {Z Z' : Over X}

/-- The action at generalized elements, `ga`. -/
def smul (g : Z ⟶ G) (a : Z ⟶ A) : Z ⟶ A := lift g a ≫ L.act

@[simp]
theorem one_smul (a : Z ⟶ A) : L.smul 1 a = a := L.one_act a

theorem mul_smul (g h : Z ⟶ G) (a : Z ⟶ A) : L.smul (g * h) a = L.smul g (L.smul h a) :=
  L.mul_act g h a

@[reassoc]
theorem comp_smul (k : Z' ⟶ Z) (g : Z ⟶ G) (a : Z ⟶ A) :
    k ≫ L.smul g a = L.smul (k ≫ g) (k ≫ a) := by
  simp only [smul, comp_lift_assoc]

@[simp]
theorem inv_smul_smul (g : Z ⟶ G) (a : Z ⟶ A) : L.smul g⁻¹ (L.smul g a) = a := by
  rw [← mul_smul, inv_mul_cancel, one_smul]

@[simp]
theorem smul_inv_smul (g : Z ⟶ G) (a : Z ⟶ A) : L.smul g (L.smul g⁻¹ a) = a := by
  rw [← mul_smul, mul_inv_cancel, one_smul]

/-- An **equivariant map** of left `G`-objects. -/
def IsEquivariant {B : Over X} (L : LeftAction G A) (L' : LeftAction G B) (f : A ⟶ B) : Prop :=
  ∀ {Z : Over X} (g : Z ⟶ G) (a : Z ⟶ A), L.smul g a ≫ f = L'.smul g (a ≫ f)

theorem isEquivariant_id : IsEquivariant L L (𝟙 A) := fun g a => by
  rw [Category.comp_id, Category.comp_id]

theorem IsEquivariant.comp {L' : LeftAction G B} {L'' : LeftAction G D} {f : A ⟶ B} {f' : B ⟶ D}
    (hf : IsEquivariant L L' f) (hf' : IsEquivariant L' L'' f') : IsEquivariant L L'' (f ≫ f') :=
  fun g a => by rw [← Category.assoc, hf, hf', Category.assoc]

/-- **Restriction of an action along an internal group homomorphism** `p : G' → G`. -/
@[simps]
def comap {G' : Over X} [GrpObj G'] (p : G' ⟶ G)
    (hp : ∀ {Z : Over X} (g h : Z ⟶ G'), (g * h) ≫ p = (g ≫ p) * (h ≫ p))
    (h1 : ∀ {Z : Over X}, (1 : Z ⟶ G') ≫ p = 1) : LeftAction G' A where
  act := p ▷ A ≫ L.act
  one_act a := by rw [lift_whiskerRight_assoc, h1]; exact L.one_act a
  mul_act g h a := by
    rw [lift_whiskerRight_assoc, lift_whiskerRight_assoc, lift_whiskerRight_assoc, hp]
    exact L.mul_act _ _ a

theorem comap_smul {G' : Over X} [GrpObj G'] (p : G' ⟶ G)
    (hp : ∀ {Z : Over X} (g h : Z ⟶ G'), (g * h) ≫ p = (g ≫ p) * (h ≫ p))
    (h1 : ∀ {Z : Over X}, (1 : Z ⟶ G') ≫ p = 1) (g : Z ⟶ G') (a : Z ⟶ A) :
    (L.comap p hp h1).smul g a = L.smul (g ≫ p) a := by
  simp only [smul, comap_act, lift_whiskerRight_assoc]

end LeftAction

end Action

/-! ## The associated object `T ×^G A` -/

namespace Twist

variable {G : Over X} [GrpObj G] (P : RightTorsor G) {A : Over X} (L : LeftAction G A)

/-- The first projection of the orbit relation, `((t, a), g) ↦ (t, a)`. -/
def orbit₁ (P : RightTorsor G) (_ : LeftAction G A) : (P.T ⊗ A) ⊗ G ⟶ P.T ⊗ A := fst _ _

/-- The diagonal action `((t, a), g) ↦ (tg, g⁻¹a)`. -/
def orbit₂ : (P.T ⊗ A) ⊗ G ⟶ P.T ⊗ A :=
  lift (P.smul (fst _ _ ≫ fst _ _) (snd _ _)) (L.smul (snd _ _)⁻¹ (fst _ _ ≫ snd _ _))

variable {P L}

theorem comp_orbit₂ {Z : Over X} (r : Z ⟶ (P.T ⊗ A) ⊗ G) :
    r ≫ orbit₂ P L = lift (P.smul (r ≫ fst _ _ ≫ fst _ _) (r ≫ snd _ _))
      (L.smul (r ≫ snd _ _)⁻¹ (r ≫ fst _ _ ≫ snd _ _)) := by
  rw [orbit₂, comp_lift, P.comp_smul, L.comp_smul, GrpObj.comp_inv]

@[simp]
theorem lift_orbit₂ {Z : Over X} (t : Z ⟶ P.T) (a : Z ⟶ A) (g : Z ⟶ G) :
    lift (lift t a) g ≫ orbit₂ P L = lift (P.smul t g) (L.smul g⁻¹ a) := by
  rw [comp_orbit₂]
  simp only [lift_fst_assoc, lift_snd, lift_fst]

theorem comp_orbit₁ {Z : Over X} (r : Z ⟶ (P.T ⊗ A) ⊗ G) :
    r ≫ orbit₁ P L = r ≫ fst _ _ := rfl

variable (P L)

instance jointlyMono : JointlyMono₂ (orbit₁ P L) (orbit₂ P L) where
  right_cancellation W f f' h₁ h₂ := by
    rw [comp_orbit₁, comp_orbit₁] at h₁
    rw [comp_orbit₂, comp_orbit₂] at h₂
    have h₃ := congrArg (· ≫ fst _ _) h₂
    simp only [lift_fst] at h₃
    have ht : f' ≫ fst _ _ ≫ fst _ _ = f ≫ fst _ _ ≫ fst _ _ := by
      rw [← Category.assoc, ← h₁, Category.assoc]
    rw [ht] at h₃
    exact CartesianMonoidalCategory.hom_ext _ _ h₁ (P.smul_left_cancel h₃)

/-- **The orbit equivalence relation** of the diagonal action, in `𝒯/X`. -/
def orbitRel : EquivalenceRelation (orbit₁ P L) (orbit₂ P L) where
  right_cancellation := (jointlyMono P L).right_cancellation
  r := lift (𝟙 _) 1
  reflexivity₁ := lift_fst _ _
  reflexivity₂ := by
    rw [comp_orbit₂]
    simp only [lift_fst_assoc, lift_snd, Category.id_comp, inv_one, P.smul_one, L.one_smul,
      lift_fst_snd]
  s := lift (orbit₂ P L) (snd _ _)⁻¹
  symmetry₁ := lift_fst _ _
  symmetry₂ := by
    rw [comp_orbit₂]
    simp only [lift_fst_assoc, lift_snd, inv_inv]
    rw [orbit₂, lift_fst, lift_snd, ← P.smul_mul, mul_inv_cancel, P.smul_one, L.smul_inv_smul,
      lift_comp_fst_snd]
    rfl
  c := PullbackCone.mk (pullback.fst (orbit₂ P L) (orbit₁ P L))
    (pullback.snd (orbit₂ P L) (orbit₁ P L)) pullback.condition
  isLimit := pullbackIsPullback _ _
  t := lift (pullback.fst (orbit₂ P L) (orbit₁ P L) ≫ fst _ _)
    ((pullback.fst (orbit₂ P L) (orbit₁ P L) ≫ snd _ _) *
      (pullback.snd (orbit₂ P L) (orbit₁ P L) ≫ snd _ _))
  transitivity₁ := by
    simp only [PullbackCone.mk_fst, comp_orbit₁, lift_fst]
  transitivity₂ := by
    simp only [PullbackCone.mk_snd]
    have hc : pullback.snd (orbit₂ P L) (orbit₁ P L) ≫ fst _ _ =
        pullback.fst (orbit₂ P L) (orbit₁ P L) ≫ orbit₂ P L := pullback.condition.symm
    have h₁ : pullback.snd (orbit₂ P L) (orbit₁ P L) ≫ fst _ _ ≫ fst _ _ =
        P.smul (pullback.fst (orbit₂ P L) (orbit₁ P L) ≫ fst _ _ ≫ fst _ _)
          (pullback.fst (orbit₂ P L) (orbit₁ P L) ≫ snd _ _) := by
      rw [← Category.assoc, hc, comp_orbit₂, lift_fst]
    have h₂ : pullback.snd (orbit₂ P L) (orbit₁ P L) ≫ fst _ _ ≫ snd _ _ =
        L.smul (pullback.fst (orbit₂ P L) (orbit₁ P L) ≫ snd _ _)⁻¹
          (pullback.fst (orbit₂ P L) (orbit₁ P L) ≫ fst _ _ ≫ snd _ _) := by
      rw [← Category.assoc, hc, comp_orbit₂, lift_snd]
    rw [comp_orbit₂, comp_orbit₂ (pullback.snd _ _)]
    simp only [lift_fst_assoc, lift_snd]
    rw [h₁, h₂, P.smul_mul, mul_inv_rev, L.mul_smul]
    simp only [Category.assoc]

instance :
    JointlyMono₂ ((Over.forget X).map (orbit₁ P L)) ((Over.forget X).map (orbit₂ P L)) :=
  jointlyMono₂_forget _ _

/-- The orbit relation in `𝒯`. -/
def orbitRelT :
    EquivalenceRelation ((Over.forget X).map (orbit₁ P L))
      ((Over.forget X).map (orbit₂ P L)) where
  __ := (orbitRel P L).toReflexiveRelation.map (Over.forget X)
  __ := (orbitRel P L).toSymmetricRelation.map (Over.forget X)
  __ := (orbitRel P L).toTransitiveRelation.map (Over.forget X)

/-- **The quotient of the orbit relation**, supplied by exactness. -/
def quot : EffectiveEquivalenceRelation ((Over.forget X).map (orbit₁ P L))
    ((Over.forget X).map (orbit₂ P L)) :=
  EffectiveTopos.ExactCategory.quotient (orbitRelT P L)

/-- The quotient map is the coequalizer of the orbit relation. -/
def isCoequalizer : IsColimit (Cofork.ofπ (quot P L).π (quot P L).isPushout.w) :=
  EffectiveEquivalenceRelation.isCoequalizer _ _ (quot P L)

/-- The interpretation `T ×^G A → X`, descended from `T ×_X A → X`. -/
def descMap : (quot P L).B ⟶ X :=
  (Cofork.IsColimit.desc' (isCoequalizer P L) (P.T ⊗ A).hom (by
    change (orbit₁ P L).left ≫ _ = (orbit₂ P L).left ≫ _
    rw [Over.w, Over.w])).1

@[reassoc (attr := simp)]
theorem π_descMap : (quot P L).π ≫ descMap P L = (P.T ⊗ A).hom :=
  (Cofork.IsColimit.desc' (isCoequalizer P L) (P.T ⊗ A).hom (by
    change (orbit₁ P L).left ≫ _ = (orbit₂ P L).left ≫ _
    rw [Over.w, Over.w])).2

/-- **The associated object `T ×^G A = (T ×_X A)/G`** over `X`. -/
def twistObj : Over X := Over.mk (descMap P L)

/-- The quotient map `T ×_X A → T ×^G A`, `(t, a) ↦ [t, a]`. -/
def π : P.T ⊗ A ⟶ twistObj P L := Over.homMk (quot P L).π (π_descMap P L)

@[simp]
theorem π_left : (π P L).left = (quot P L).π := rfl

theorem orbit_π : orbit₁ P L ≫ π P L = orbit₂ P L ≫ π P L :=
  Over.OverMorphism.ext (quot P L).isPushout.w

/-- **The class of `(tg, a)` is the class of `(t, ga)`.** -/
theorem π_smul {Z : Over X} (t : Z ⟶ P.T) (g : Z ⟶ G) (a : Z ⟶ A) :
    lift (P.smul t g) a ≫ π P L = lift t (L.smul g a) ≫ π P L := by
  have := congrArg (lift (lift t (L.smul g a)) g ≫ ·) (orbit_π P L)
  simp only [← Category.assoc, comp_orbit₁, lift_fst, lift_orbit₂, L.inv_smul_smul] at this
  exact this.symm

instance : IsRegularEpi (quot P L).π where
  regularEpi := ⟨Cofork.IsColimit.regularEpi (isCoequalizer P L)⟩

instance : IsRegularEpi (π P L).left := by
  change IsRegularEpi (quot P L).π
  infer_instance

instance : Epi (π P L) := epi_of_epi_left _

/-- The underlying map of a descended map. -/
def descLeft {B : Over X} (f : P.T ⊗ A ⟶ B) (hf : orbit₁ P L ≫ f = orbit₂ P L ≫ f) :
    (quot P L).B ⟶ B.left :=
  (Cofork.IsColimit.desc' (isCoequalizer P L) f.left (congrArg CommaMorphism.left hf)).1

@[reassoc]
theorem π_descLeft {B : Over X} (f : P.T ⊗ A ⟶ B)
    (hf : orbit₁ P L ≫ f = orbit₂ P L ≫ f) :
    (quot P L).π ≫ descLeft P L f hf = f.left :=
  (Cofork.IsColimit.desc' (isCoequalizer P L) f.left (congrArg CommaMorphism.left hf)).2

/-- **Descent through the quotient**: a map out of `T ×_X A` constant on orbits. -/
def desc {B : Over X} (f : P.T ⊗ A ⟶ B) (hf : orbit₁ P L ≫ f = orbit₂ P L ≫ f) :
    twistObj P L ⟶ B :=
  Over.homMk (descLeft P L f hf) (by
    have e : (quot P L).π ≫ descLeft P L f hf ≫ B.hom = (quot P L).π ≫ descMap P L := by
      rw [π_descLeft_assoc, Over.w f, π_descMap]
    exact (cancel_epi (quot P L).π).mp e)

@[reassoc (attr := simp)]
theorem π_desc {B : Over X} (f : P.T ⊗ A ⟶ B) (hf : orbit₁ P L ≫ f = orbit₂ P L ≫ f) :
    π P L ≫ desc P L f hf = f :=
  Over.OverMorphism.ext (π_descLeft P L f hf)

/-- Constancy on orbits, at generalized elements. -/
theorem orbit_const_iff {B : Over X} (f : P.T ⊗ A ⟶ B) :
    orbit₁ P L ≫ f = orbit₂ P L ≫ f ↔
      ∀ {Z : Over X} (t : Z ⟶ P.T) (a : Z ⟶ A) (g : Z ⟶ G),
      lift (P.smul t g) (L.smul g⁻¹ a) ≫ f = lift t a ≫ f := by
  constructor
  · intro h Z t a g
    have := congrArg (lift (lift t a) g ≫ ·) h
    simp only [← Category.assoc, comp_orbit₁, lift_fst, lift_orbit₂] at this
    exact this.symm
  · intro h
    have e := h (fst _ _ ≫ fst _ _) (fst _ _ ≫ snd _ _) (snd (P.T ⊗ A) G)
    rw [lift_comp_fst_snd] at e
    exact e.symm

/-- Equality of classes: `[x] = [y]` exactly when `y` is in the orbit of `x`. -/
theorem exists_of_π_eq {Z : Over X} {x y : Z ⟶ P.T ⊗ A} (h : x ≫ π P L = y ≫ π P L) :
    ∃ r : Z ⟶ (P.T ⊗ A) ⊗ G, r ≫ orbit₁ P L = x ∧ r ≫ orbit₂ P L = y := by
  have hk := (quot P L).isKernelPair
  have hw : x.left ≫ (quot P L).π = y.left ≫ (quot P L).π := congrArg CommaMorphism.left h
  let r := hk.lift x.left y.left hw
  have h₁ : r ≫ (orbit₁ P L).left = x.left := hk.lift_fst _ _ _
  have h₂ : r ≫ (orbit₂ P L).left = y.left := hk.lift_snd _ _ _
  refine ⟨Over.homMk r ?_, Over.OverMorphism.ext h₁, Over.OverMorphism.ext h₂⟩
  rw [← Over.w (orbit₁ P L), ← Category.assoc, h₁, Over.w x]

/-! ### The local identification -/

/-- `(t, a) ↦ (t, [t, a])`. -/
def shearπ : P.T ⊗ A ⟶ P.T ⊗ twistObj P L := lift (fst _ _) (π P L)

instance : Mono (shearπ P L) where
  right_cancellation {Z} x y h := by
    have h₁ := congrArg (· ≫ fst _ _) h
    have h₂ := congrArg (· ≫ snd _ _) h
    simp only [shearπ, Category.assoc, lift_fst, lift_snd] at h₁ h₂
    obtain ⟨r, hr₁, hr₂⟩ := exists_of_π_eq P L h₂
    rw [comp_orbit₁] at hr₁
    rw [comp_orbit₂] at hr₂
    have ht := congrArg (· ≫ fst _ _) hr₂
    have ha := congrArg (· ≫ snd _ _) hr₂
    simp only [lift_fst, lift_snd] at ht ha
    rw [← h₁, ← hr₁, Category.assoc] at ht
    have hg : r ≫ snd _ _ = 1 := by
      apply P.smul_left_cancel (t := r ≫ fst _ _ ≫ fst _ _)
      rw [ht, P.smul_one]
    rw [hg, inv_one, L.one_smul, ← Category.assoc, hr₁] at ha
    exact CartesianMonoidalCategory.hom_ext _ _ h₁ ha

/-! ### Functoriality -/

variable {B D : Over X} {L' : LeftAction G B} {L'' : LeftAction G D}

theorem orbit_const_whisker (f : A ⟶ B) (hf : LeftAction.IsEquivariant L L' f) :
    orbit₁ P L ≫ P.T ◁ f ≫ π P L' = orbit₂ P L ≫ P.T ◁ f ≫ π P L' := by
  rw [orbit_const_iff]
  intro Z t a g
  rw [lift_whiskerLeft_assoc, lift_whiskerLeft_assoc, hf, π_smul, L'.smul_inv_smul]

/-- **An equivariant map descends to the associated objects.** -/
def twistMap (f : A ⟶ B) (hf : LeftAction.IsEquivariant L L' f) :
    twistObj P L ⟶ twistObj P L' :=
  desc P L (P.T ◁ f ≫ π P L') (orbit_const_whisker P L f hf)

@[reassoc (attr := simp)]
theorem π_twistMap (f : A ⟶ B) (hf : LeftAction.IsEquivariant L L' f) :
    π P L ≫ twistMap P L f hf = P.T ◁ f ≫ π P L' :=
  π_desc _ _ _ _

@[simp]
theorem twistMap_id : twistMap P L (𝟙 A) (L.isEquivariant_id) = 𝟙 _ := by
  rw [← cancel_epi (π P L), π_twistMap, MonoidalCategory.whiskerLeft_id, Category.id_comp,
    Category.comp_id]

theorem twistMap_comp (f : A ⟶ B) (hf : LeftAction.IsEquivariant L L' f) (f' : B ⟶ D)
    (hf' : LeftAction.IsEquivariant L' L'' f') :
    twistMap P L (f ≫ f') (hf.comp L hf') = twistMap P L f hf ≫ twistMap P L' f' hf' := by
  rw [← cancel_epi (π P L), π_twistMap, π_twistMap_assoc, π_twistMap,
    MonoidalCategory.whiskerLeft_comp_assoc]

theorem shearπ_twistMap (f : A ⟶ B) (hf : LeftAction.IsEquivariant L L' f) :
    shearπ P L ≫ P.T ◁ twistMap P L f hf = P.T ◁ f ≫ shearπ P L' := by
  rw [shearπ, shearπ, lift_whiskerLeft, π_twistMap, comp_lift, whiskerLeft_fst]

/-- **Twisting keeps regular epimorphisms**: interpretation maps stay presentations. -/
theorem isRegularEpi_twistMap (f : A ⟶ B) (hf : LeftAction.IsEquivariant L L' f)
    [IsRegularEpi f.left] : IsRegularEpi (twistMap P L f hf).left := by
  have : StrongEpi ((π P L).left ≫ (twistMap P L f hf).left) := by
    rw [← Over.comp_left, π_twistMap, Over.comp_left]
    infer_instance
  have := strongEpi_of_strongEpi (π P L).left (twistMap P L f hf).left
  infer_instance

/-- **Morphisms of torsors induce maps of associated objects.** -/
def twistTMap {Q : RightTorsor G} (u : P ⟶ Q) : twistObj P L ⟶ twistObj Q L :=
  desc P L (u.hom ▷ A ≫ π Q L) (by
    rw [orbit_const_iff]
    intro Z t a g
    rw [lift_whiskerRight_assoc, lift_whiskerRight_assoc, u.equivariant, π_smul,
      L.smul_inv_smul])

@[reassoc (attr := simp)]
theorem π_twistTMap {Q : RightTorsor G} (u : P ⟶ Q) :
    π P L ≫ twistTMap P L u = u.hom ▷ A ≫ π Q L :=
  π_desc _ _ _ _

@[simp]
theorem twistTMap_id : twistTMap P L (𝟙 P) = 𝟙 _ := by
  rw [← cancel_epi (π P L), π_twistTMap, RightTorsor.id_hom, MonoidalCategory.id_whiskerRight,
    Category.id_comp, Category.comp_id]

theorem twistTMap_comp {Q R : RightTorsor G} (u : P ⟶ Q) (u' : Q ⟶ R) :
    twistTMap P L (u ≫ u') = twistTMap P L u ≫ twistTMap Q L u' := by
  rw [← cancel_epi (π P L), π_twistTMap, π_twistTMap_assoc, π_twistTMap,
    RightTorsor.comp_hom, MonoidalCategory.comp_whiskerRight_assoc]

theorem twistTMap_twistMap {Q : RightTorsor G} (u : P ⟶ Q) (f : A ⟶ B)
    (hf : LeftAction.IsEquivariant L L' f) :
    twistTMap P L u ≫ twistMap Q L f hf = twistMap P L f hf ≫ twistTMap P L' u := by
  rw [← cancel_epi (π P L), π_twistTMap_assoc, π_twistMap_assoc, π_twistMap, π_twistTMap,
    ← whisker_exchange_assoc]

/-! ### Identification after the cover `T` -/

section Topos

variable {Ω : 𝒯} (ρ : SubobjectRepresentableBy Ω)
include ρ

/-- **The local torsor element identifies the quotient with `A`**: after pullback along
`T ↠ X`, `(t, a) ↦ (t, [t, a])` is an isomorphism. -/
theorem isIso_shearπ : IsIso (shearπ P L) := by
  have : IsRegularEpi P.T.hom := P.isRegularEpi_T ρ
  let s : P.T ⊗ (P.T ⊗ A) ⟶ P.T ⊗ A :=
    lift (fst _ _) (L.smul (P.diff (fst _ _) (snd _ _ ≫ fst _ _)) (snd _ _ ≫ snd _ _))
  have hs : s ≫ shearπ P L = P.T ◁ π P L := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [s, shearπ, Category.assoc, lift_fst, whiskerLeft_fst]
    · simp only [s, shearπ, Category.assoc, lift_snd, whiskerLeft_snd]
      rw [← π_smul, P.smul_diff, lift_comp_fst_snd]
  have : StrongEpi (s.left ≫ (shearπ P L).left) := by
    rw [← Over.comp_left, hs]
    infer_instance
  have := strongEpi_of_strongEpi s.left (shearπ P L).left
  exact isIso_of_mono_of_strongEpi_left _

/-- **The local identification `T ×_X A ≅ T ×_X (T ×^G A)`** over `T`. -/
def localIso : P.T ⊗ A ≅ P.T ⊗ twistObj P L :=
  have := isIso_shearπ P L ρ
  asIso (shearπ P L)

@[simp]
theorem localIso_hom : (localIso P L ρ).hom = shearπ P L := rfl

@[reassoc (attr := simp)]
theorem localIso_inv_fst : (localIso P L ρ).inv ≫ fst _ _ = fst _ _ := by
  rw [Iso.inv_comp_eq, localIso_hom, shearπ, lift_fst]

/-- **The local identification as a parametrized isomorphism `T^*A ≅ T^*(T ×^G A)`**:
`a ↦ [t, a]` over the generic point `t` of `T`. -/
@[simps]
def localPIso : PIso P.T A (twistObj P L) where
  hom := lift (snd _ _) (fst _ _) ≫ π P L
  inv := lift (snd _ _) (fst _ _) ≫ (localIso P L ρ).inv ≫ snd _ _
  hom_inv := hom_ext_elem fun a t => by
    simp only [comp_lift_assoc, lift_fst, lift_snd]
    have : lift t (lift t a ≫ π P L) = lift t a ≫ (localIso P L ρ).hom := by
      rw [localIso_hom, shearπ, comp_lift, lift_fst]
    rw [this, Category.assoc, Iso.hom_inv_id_assoc, lift_snd]
  inv_hom := hom_ext_elem fun x t => by
    simp only [comp_lift_assoc, lift_fst, lift_snd]
    have e : lift t (lift t x ≫ (localIso P L ρ).inv ≫ snd _ _) =
        lift t x ≫ (localIso P L ρ).inv := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [lift_fst, Category.assoc, localIso_inv_fst, lift_fst]
      · rw [lift_snd, Category.assoc]
    have hπ : π P L = (localIso P L ρ).hom ≫ snd _ _ := by rw [localIso_hom, shearπ, lift_snd]
    rw [e, Category.assoc, hπ, Iso.inv_hom_id_assoc, lift_snd]

theorem localPIso_hom_app {W : Over X} (a : W ⟶ A) (t : W ⟶ P.T) :
    lift a t ≫ (localPIso P L ρ).hom = lift t a ≫ π P L := by
  simp only [localPIso_hom, comp_lift_assoc, lift_snd, lift_fst]

/-- **`T ×^G A ↠ X` is epic when `A ↠ X` is.** -/
theorem isRegularEpi_twistObj [IsRegularEpi A.hom] : IsRegularEpi (twistObj P L).hom := by
  have : IsRegularEpi P.T.hom := P.isRegularEpi_T ρ
  have : StrongEpi ((quot P L).π ≫ descMap P L) := by
    rw [π_descMap]
    change StrongEpi (pullback.fst P.T.hom A.hom ≫ P.T.hom)
    infer_instance
  have := strongEpi_of_strongEpi (quot P L).π (descMap P L)
  change IsRegularEpi (descMap P L)
  infer_instance

/-- **A descended map is an isomorphism when it is one after the cover `T`.** -/
theorem isIso_desc {B : Over X} (f : P.T ⊗ A ⟶ B) (hf : orbit₁ P L ≫ f = orbit₂ P L ≫ f)
    (h : IsIso (lift (fst P.T A) f)) : IsIso (desc P L f hf) := by
  have : IsRegularEpi P.T.hom := P.isRegularEpi_T ρ
  have e : shearπ P L ≫ P.T ◁ desc P L f hf = lift (fst P.T A) f := by
    rw [shearπ, lift_whiskerLeft, π_desc]
  have := isIso_shearπ P L ρ
  have : IsIso (P.T ◁ desc P L f hf) := by
    rw [← e] at h
    exact IsIso.of_isIso_comp_left (shearπ P L) _
  exact isIso_of_isIso_whiskerLeft P.T _

/-- **Twisting keeps monomorphisms**: the partial domains stay subobjects. -/
theorem mono_twistMap (f : A ⟶ B) (hf : LeftAction.IsEquivariant L L' f) [Mono f] :
    Mono (twistMap P L f hf) := by
  have : IsRegularEpi P.T.hom := P.isRegularEpi_T ρ
  have := isIso_shearπ P L ρ
  have := isIso_shearπ P L' ρ
  have e : P.T ◁ twistMap P L f hf = inv (shearπ P L) ≫ P.T ◁ f ≫ shearπ P L' := by
    rw [← shearπ_twistMap, IsIso.inv_hom_id_assoc]
  have : Mono (P.T ◁ f) := ⟨fun {W} a b h => by
    apply CartesianMonoidalCategory.hom_ext
    · simpa only [Category.assoc, whiskerLeft_fst] using congrArg (· ≫ fst _ _) h
    · have := congrArg (· ≫ snd _ _) h
      simp only [Category.assoc, whiskerLeft_snd] at this
      rw [← Category.assoc, ← Category.assoc] at this
      exact (cancel_mono f).mp this⟩
  have : Mono (P.T ◁ twistMap P L f hf) := by rw [e]; infer_instance
  exact mono_of_mono_whiskerLeft P.T _

end Topos

end Twist

end EffectiveDomainTheory.Forms
