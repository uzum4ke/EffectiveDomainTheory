import EffectiveDomainTheory.PartialFunctions.Guarded.StagedMonadAlgebras

/-!
# Staged algebras from suprema (used in Definition 36.7)

Let `P` be a separated diagram of posets. A map `s` which gives every admitted ideal of a stage its
supremum, and which commutes with restriction, makes the stages of `P` into algebras and the
restrictions into morphisms of algebras (`InverseDiagram.IsStagedSup.stagedAlgebra`).
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open IndexedLogic InternalLogic Slice

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] [∀ S : C, MonoidalClosed (Over S)]
variable {Ω : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}
variable {S T X : C} {𝒩 : NumeralObject C}

namespace InverseDiagram

variable (σ) (P : OmegaCat (truthRepresentation X 𝒩 ρ))

/-- `s` sends an admitted ideal of a stage to its supremum, and commutes with restriction. -/
structure IsStagedSup (s : (idealFamily σ P).left ⟶ P.carrier.total) : Prop where
  over : s ≫ lift P.carrier.stage P.carrier.base = (idealFamily σ P).hom
  sup_le : ∀ ⦃T : C⦄ (I : T ⟶ (idealFamily σ P).left) (b : T ⟶ P.carrier.total),
    b ≫ P.carrier.stage = I ≫ idealStage σ P → b ≫ P.carrier.base = I ≫ idealBase σ P →
      (Below P (I ≫ s) b ↔ ∀ ⦃S : C⦄ (e : S ⟶ T) (a : S ⟶ P.carrier.total),
        InIdeal a (e ≫ I) → Below P a (e ≫ b))
  res : ∀ ⦃T : C⦄ {I I' : T ⟶ (idealFamily σ P).left} {m : T ⟶ 𝒩.N}, IdealRes I m I' →
    P.carrier.Res (I ≫ s) m (I' ≫ s)

variable {σ P} {s : (idealFamily σ P).left ⟶ P.carrier.total} (h : IsStagedSup σ P s)

namespace IsStagedSup

include h in
theorem stage (I : T ⟶ (idealFamily σ P).left) :
    (I ≫ s) ≫ P.carrier.stage = I ≫ idealStage σ P := by
  rw [idealStage, ← h.over, Category.assoc, Category.assoc, lift_fst]

include h in
theorem base (I : T ⟶ (idealFamily σ P).left) :
    (I ≫ s) ≫ P.carrier.base = I ≫ idealBase σ P := by
  rw [idealBase, ← h.over, Category.assoc, Category.assoc, lift_snd]

include h in
/-- The elements of an ideal are below its supremum. -/
theorem le {a : T ⟶ P.carrier.total} {I : T ⟶ (idealFamily σ P).left} (ha : InIdeal a I) :
    Below P a (I ≫ s) := by
  have k := (h.sup_le I (I ≫ s) (h.stage I) (h.base I)).mp (below_refl P _) (𝟙 T) a
    (by rwa [Category.id_comp])
  rwa [Category.id_comp] at k

include h in
theorem mono {I K : T ⟶ (idealFamily σ P).left} (hs : I ≫ idealStage σ P = K ≫ idealStage σ P)
    (hb : I ≫ idealBase σ P = K ≫ idealBase σ P)
    (hIK : ∀ ⦃S : C⦄ (e : S ⟶ T) (a : S ⟶ P.carrier.total),
      InIdeal a (e ≫ I) → InIdeal a (e ≫ K)) : Below P (I ≫ s) (K ≫ s) := by
  refine (h.sup_le I (K ≫ s) ((h.stage K).trans hs.symm) ((h.base K).trans hb.symm)).mpr
    fun S e a ha => ?_
  rw [← Category.assoc]
  exact h.le (hIK e a ha)

/-- The suprema as a map of families over `N × X`. -/
def arrow : idealFamily σ P ⟶ family P.carrier := Over.homMk s h.over

theorem arrow_left {W : Over (𝒩.N ⊗ X)} (I : W ⟶ idealFamily σ P) :
    (I ≫ h.arrow).left = I.left ≫ s := rfl

/-- The suprema as a monotone map of families over `N × X`. -/
def functor : (JSigma ρ σ (𝒩.N ⊗ X)).obj (fibres P) ⟶ fibres P :=
  OmegaFunctor.ofArrow h.arrow fun W I K hIK => by
    rw [fibres_relates, h.arrow_left, h.arrow_left]
    have hw : I.left ≫ (idealFamily σ P).hom = K.left ≫ (idealFamily σ P).hom :=
      (Over.w I).trans (Over.w K).symm
    refine h.mono (by rw [← Category.assoc, hw, Category.assoc])
      (by rw [← Category.assoc, hw, Category.assoc]) fun S e a ha => ?_
    exact (ideal_relates (σ := σ) (P := P) I K).mp hIK e a ha

theorem adjoint : OmegaFunctor.IsAdjoint h.functor ((JSigma ρ σ (𝒩.N ⊗ X)).unit (fibres P)) := by
  refine (OmegaFunctor.isAdjoint_iff _ _).mpr fun W I b => ?_
  have hw : b.left ≫ lift P.carrier.stage P.carrier.base = I.left ≫ (idealFamily σ P).hom :=
    (Over.w b).trans (Over.w I).symm
  have hs : b.left ≫ P.carrier.stage = I.left ≫ idealStage σ P := by
    rw [idealStage, ← Category.assoc, ← hw, Category.assoc, lift_fst]
  have hb : b.left ≫ P.carrier.base = I.left ≫ idealBase σ P := by
    rw [idealBase, ← Category.assoc, ← hw, Category.assoc, lift_snd]
  refine (fibres_relates P _ _).trans ((h.sup_le I.left b.left hs hb).trans ?_)
  refine Iff.trans ?_ ((JSigma ρ σ (𝒩.N ⊗ X)).relates_iff (fibres P) I _).symm
  constructor
  · intro k V e a ha
    rw [← Category.assoc, (JSigma ρ σ (𝒩.N ⊗ X)).mem_unit, fibres_relates]
    exact k e.left a.left ((inIdeal_iff a (e ≫ I)).mpr ha)
  · intro k S e a ha
    let V : Over (𝒩.N ⊗ X) := Over.mk (e ≫ W.hom)
    have ha' : a ≫ lift P.carrier.stage P.carrier.base = V.hom :=
      ha.1.trans ((Category.assoc _ _ _).trans (congrArg (e ≫ ·) (Over.w I)))
    let a₀ : V ⟶ family P.carrier := Over.homMk a ha'
    let e₀ : V ⟶ W := Over.homMk e rfl
    have k' := k e₀ a₀ ((inIdeal_iff a₀ (e₀ ≫ I)).mp ha)
    rw [← Category.assoc, (JSigma ρ σ (𝒩.N ⊗ X)).mem_unit, fibres_relates] at k'
    exact k'

/-- The algebra over `N × X` carried by the stages. -/
def algebra (hsep : P.IsSeparated) : (JSigma ρ σ (𝒩.N ⊗ X)).Algebra :=
  (JSigma ρ σ (𝒩.N ⊗ X)).algebraOfSup h.functor (separated_fibres hsep) h.adjoint

/-- **The stages are algebras and the restrictions are morphisms of algebras.** -/
def stagedAlgebra (hsep : P.IsSeparated) : StagedAlgebra ρ σ P.carrier :=
  StagedAlgebra.ofElements (h.algebra hsep) (Iso.refl _)
    (fun W₁ W₂ c x x' y y' r r' hx => by
      unfold Restr at r r'
      rw [Iso.refl_hom, Category.comp_id, Category.comp_id] at r r'
      exact (fibres_relates P _ _).mpr ((((fibres_relates P _ _).mp hx).comp c).res r r'))
    (fun W₁ W₂ c I y z r hz => by
      unfold Restr at r
      rw [Iso.refl_hom, Category.comp_id, Category.comp_id] at r
      have r₁ : P.carrier.Res ((c ≫ I.left) ≫ s) (W₂.hom ≫ fst _ _) y.left := by
        rw [Category.assoc]
        exact r
      have hle := r₁.le
      rw [h.stage] at hle
      obtain ⟨I', hI'⟩ := exists_idealRes (c ≫ I.left) (W₂.hom ≫ fst _ _) hle
      have hy : I' ≫ s = y.left := (h.res hI').unique r₁
      refine (fibres_relates P _ _).mpr ?_
      rw [← hy]
      have hzy : z.left ≫ lift P.carrier.stage P.carrier.base =
          y.left ≫ lift P.carrier.stage P.carrier.base := (Over.w z).trans (Over.w y).symm
      have hzs : z.left ≫ P.carrier.stage = y.left ≫ P.carrier.stage := by
        have k := congrArg (· ≫ fst _ _) hzy
        rwa [Category.assoc, Category.assoc, lift_fst] at k
      have hzb : z.left ≫ P.carrier.base = y.left ≫ P.carrier.base := by
        have k := congrArg (· ≫ snd _ _) hzy
        rwa [Category.assoc, Category.assoc, lift_snd] at k
      refine (h.sup_le I' z.left (by rw [hzs, ← hy, h.stage]) (by rw [hzb, ← hy, h.base])).mpr
        fun S e b hb => ?_
      obtain ⟨U, d, hd, a, a', ha, hr, hba⟩ := hI'.dense e b hb
      refine related_of_cover d (below_trans hba ?_)
      let V : Over (𝒩.N ⊗ X) := Over.mk ((d ≫ e) ≫ W₂.hom)
      let V' : Over (𝒩.N ⊗ X) := Over.mk ((d ≫ e) ≫ c ≫ W₁.hom)
      have wa : a ≫ lift P.carrier.stage P.carrier.base = V'.hom := by
        refine ha.1.trans ?_
        have k : I.left ≫ (idealFamily σ P).hom = W₁.hom := Over.w I
        simp only [Category.assoc]
        rw [k]
        exact (by simp only [V', Over.mk_hom, Category.assoc])
      have wa' : a' ≫ lift P.carrier.stage P.carrier.base = V.hom := by
        rw [comp_lift, hr.stage, hr.base, ha.base]
        have k : (c ≫ I.left) ≫ idealBase σ P = W₂.hom ≫ snd _ _ := by
          rw [← h.base, ← r₁.base]
          have k' : y.left ≫ lift P.carrier.stage P.carrier.base = W₂.hom := Over.w y
          rw [← k', Category.assoc, lift_snd]
        change lift (d ≫ e ≫ W₂.hom ≫ fst _ _) ((d ≫ e ≫ c ≫ I.left) ≫ idealBase σ P) =
          (d ≫ e) ≫ W₂.hom
        rw [Category.assoc, Category.assoc, k, ← Category.assoc, ← Category.assoc d e,
          ← comp_lift, ← comp_lift, lift_fst_snd, Category.comp_id]
      have k := hz (V := V) (Over.homMk (d ≫ e) rfl) (V' := V')
        (Over.homMk ((d ≫ e) ≫ c) (Category.assoc _ _ _)) (𝟙 U) (Over.homMk a wa)
        (Over.homMk a' wa') (Category.id_comp _) ((inIdeal_iff _ _).mp (by
          have k := ha
          simp only [← Category.assoc] at k ⊢
          exact k)) (by
          unfold Restr
          rw [Iso.refl_hom, Category.comp_id, Category.comp_id]
          change P.carrier.Res (𝟙 U ≫ a) (((d ≫ e) ≫ W₂.hom) ≫ fst _ _) a'
          rw [Category.id_comp, Category.assoc, Category.assoc]
          exact hr)
      have k' := (fibres_relates P _ _).mp k
      change Below P a' ((d ≫ e) ≫ z.left) at k'
      rwa [Category.assoc] at k')

@[simp] theorem stagedAlgebra_algebra (hsep : P.IsSeparated) :
    (h.stagedAlgebra hsep).algebra = h.algebra hsep := rfl

@[simp] theorem algebra_A (hsep : P.IsSeparated) : (h.algebra hsep).A = fibres P := rfl

/-- The structure map is the given supremum. -/
theorem algebra_a (hsep : P.IsSeparated) {W : Over (𝒩.N ⊗ X)} (I : W ⟶ idealFamily σ P) :
    (I ≫ (h.algebra hsep).a.arrow).left = I.left ≫ s := rfl

end IsStagedSup

end InverseDiagram

end EffectiveDomainTheory
