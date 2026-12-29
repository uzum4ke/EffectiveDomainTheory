import EffectiveDomainTheory.DomainTheory.AdmittedIdeals
import EffectiveDomainTheory.DomainTheory.SubmonadAlgebras
import EffectiveDomainTheory.OrderTheory.SeparationWeights
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Preorder presentations of the same submonad (Lemma 10.4)

The monads of §10 are defined on all internal preorders (Ω-categories). Lower ideals are
invariant under `p ∼ q ⇔ p ≤ q ≤ p`: inverse image along the separated quotient
`π : P → P_sep` and lower image identify the two ideal objects internally. Semidecidable upper
predicates descend along `π` because `Σ` is separated, so the pairings agree and the
defining pullback gives `JΣ P ≅ JΣ P_sep`.

Every algebra of an ideal submonad is separated, so the algebras over preorders are the
algebras of the submonad restricted to internal posets.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open IndexedLogic InternalLogic OmegaCat

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω Γ Δ : C} {ρ : SubobjectRepresentableBy Ω}

namespace OmegaCat

@[simp] theorem separationFunctor_arrow (P : OmegaCat ρ) :
    (separationFunctor P).arrow = separationArrow P := rfl

end OmegaCat

/-! ## Ordinary ideals and the separated quotient -/

namespace Ideal

private abbrev pulledFamily (P : OmegaCat ρ) :
    Subobject (P.carrier ⊗ (obj (separation P)).carrier) :=
  ((Presheaf.separatedIdeals P).symm
    ⟨Family.changeParam (family (separation P)) (𝟙 _), isIdeal (separation P) (𝟙 _)⟩).val

private theorem pulledFamily_isIdeal (P : OmegaCat ρ) : IsIdeal P (pulledFamily P) :=
  ((Presheaf.separatedIdeals P).symm
    ⟨Family.changeParam (family (separation P)) (𝟙 _), isIdeal (separation P) (𝟙 _)⟩).property

private theorem pulledFamily_holds (P : OmegaCat ρ) (p : Γ ⟶ P.carrier)
    (J : Γ ⟶ (obj (separation P)).carrier) :
    Family.Holds (pulledFamily P) p J ↔ Mem (separation P) (p ≫ separationArrow P) J := by
  change (pull (separationArrow P ▷ _)
    (Family.changeParam (family (separation P)) (𝟙 _))).Factors (lift p J) ↔ _
  rw [holds_pull, lift_whiskerRight]
  change Family.Holds (Family.changeParam _ _) _ _ ↔ _
  rw [Family.holds_changeParam, Category.comp_id]

/-- Inverse image along the separated quotient: `(π^* I)(p) ⇔ I(π p)`. -/
def pullSeparation (P : OmegaCat ρ) : obj (separation P) ⟶ obj P :=
  OmegaFunctor.ofArrow (encode P (pulledFamily P) (pulledFamily_isIdeal P)) (by
    intro T J J' h
    apply (relates_iff ..).mpr
    intro U e p hp
    rw [← Category.assoc, mem_encode, pulledFamily_holds] at hp ⊢
    exact mem_mono ((obj (separation P)).reindex e h) hp)

@[simp] theorem mem_pullSeparation (P : OmegaCat ρ) (p : Γ ⟶ P.carrier)
    (J : Γ ⟶ (obj (separation P)).carrier) :
    Mem P p (J ≫ (pullSeparation P).arrow) ↔ Mem (separation P) (p ≫ separationArrow P) J := by
  change Mem P p (J ≫ encode P (pulledFamily P) (pulledFamily_isIdeal P)) ↔ _
  rw [mem_encode, pulledFamily_holds]

theorem map_pullSeparation (P : OmegaCat ρ) :
    completionFunctor.map (separationFunctor P) ≫ pullSeparation P = 𝟙 (obj P) := by
  apply OmegaFunctor.ext
  apply ext P
  intro T e p
  simp only [OmegaFunctor.arrow_comp, OmegaFunctor.arrow_id, Category.comp_id]
  rw [← Category.assoc, mem_pullSeparation, mem_lowerImage]
  constructor
  · rintro ⟨S, k, hk, q, hq, hpq⟩
    apply mem_reflect P k
    have h : P.relates (k ≫ p) q := (separation_relates P (k ≫ p) q).mp
      (by simpa only [Category.assoc, separationFunctor_arrow] using hpq)
    exact lower P h hq
  · intro hp
    exact Locally.here ⟨p, by simpa only [Category.id_comp] using hp, by
      simpa only [Category.id_comp, separationFunctor_arrow] using
        (separation P).refl (p ≫ separationArrow P)⟩

theorem pullSeparation_map (P : OmegaCat ρ) :
    pullSeparation P ≫ completionFunctor.map (separationFunctor P) =
      𝟙 (obj (separation P)) := by
  apply OmegaFunctor.ext
  apply ext (separation P)
  intro T e x
  simp only [OmegaFunctor.arrow_comp, OmegaFunctor.arrow_id, Category.comp_id]
  rw [← Category.assoc, mem_lowerImage]
  constructor
  · rintro ⟨S, k, hk, q, hq, hxq⟩
    have hq' := (mem_pullSeparation P q (k ≫ e)).mp (by simpa only [Category.assoc] using hq)
    apply mem_reflect (separation P) k
    exact lower (separation P) (by simpa only [separationFunctor_arrow] using hxq) hq'
  · intro hx
    let s := localRepresentative (separationArrow P) x
    let := s.isRegularEpi
    refine ⟨_, s.cover, inferInstance, s.representative, ?_, ?_⟩
    · have hm := (mem_pullSeparation P s.representative (s.cover ≫ e)).mpr (by
        rw [s.comm]
        exact mem_reindex (separation P) hx s.cover)
      simpa only [Category.assoc] using hm
    · rw [separationFunctor_arrow, s.comm]
      exact (separation P).refl _

/-- Lemma 10.4 for ordinary ideal completion: ideals of a preorder and of its separated
quotient agree, by lower image and inverse image. -/
def separationIso (P : OmegaCat ρ) : obj P ≅ obj (separation P) where
  hom := completionFunctor.map (separationFunctor P)
  inv := pullSeparation P
  hom_inv_id := map_pullSeparation P
  inv_hom_id := pullSeparation_map P

end Ideal

/-! ## Semidecidable upper predicates descend to the separated quotient -/

namespace SemidecidableUpper

variable (σ : Subobject Ω)

instance (P : OmegaCat ρ) (T : C) : IsRegularEpi (separationArrow P ▷ T) :=
  Regular.regularEpiIsStableUnderBaseChange.of_isPullback
    (firstProjection_pullback T (separationArrow P)).flip
    (show IsRegularEpi (separationArrow P) from inferInstance)

theorem sigma_separated : (sigma ρ σ).IsSeparated :=
  OmegaCat.induced_separated (Truth.separated ρ) σ.arrow

/-- The family `(p, t) ↦ u_t(p)`. -/
abbrev uncurried (P : OmegaCat ρ) (u : Γ ⟶ (obj σ P).carrier) : P.carrier ⊗ Γ ⟶ (σ : C) :=
  OmegaCat.evalAt (P := P) (Q := sigma ρ σ) (fst P.carrier Γ)
    (snd P.carrier Γ ≫ u ≫ (locus σ P).arrow)

@[reassoc] theorem lift_uncurried (P : OmegaCat ρ) (u : Γ ⟶ (obj σ P).carrier)
    (p : Δ ⟶ P.carrier) (e : Δ ⟶ Γ) :
    lift p e ≫ uncurried σ P u =
      OmegaCat.evalAt (P := P) (Q := sigma ρ σ) p (e ≫ u ≫ (locus σ P).arrow) := by
  simp only [OmegaCat.evalAt, comp_lift_assoc, lift_fst, lift_snd_assoc]

private theorem uncurried_kernel (P : OmegaCat ρ) (u : Γ ⟶ (obj σ P).carrier) {W : C}
    {x y : W ⟶ P.carrier ⊗ Γ}
    (hc : x ≫ (separationArrow P ▷ Γ) = y ≫ (separationArrow P ▷ Γ)) :
    x ≫ uncurried σ P u = y ≫ uncurried σ P u := by
  have h₁ : (x ≫ fst _ _) ≫ separationArrow P = (y ≫ fst _ _) ≫ separationArrow P := by
    simpa only [Category.assoc, whiskerRight_fst] using congrArg (· ≫ fst _ Γ) hc
  have h₂ : x ≫ snd _ _ = y ≫ snd _ _ := by
    simpa only [Category.assoc, whiskerRight_snd] using congrArg (· ≫ snd _ Γ) hc
  obtain ⟨hxy, hyx⟩ := (separation_kernel P _ _).mp h₁
  have key (a b : W ⟶ P.carrier) (h : P.relates a b) :
      (sigma ρ σ).relates (lift a (x ≫ snd P.carrier Γ) ≫ uncurried σ P u)
        (lift b (x ≫ snd P.carrier Γ) ≫ uncurried σ P u) := by
    have hu := (OmegaCat.functorLocus_holds (P := P) (Q := sigma ρ σ)
      ((x ≫ snd P.carrier Γ) ≫ u ≫ (locus σ P).arrow)).mp
      (by simpa only [Category.assoc] using
        Subobject.factors_comp_arrow ((x ≫ snd P.carrier Γ) ≫ u)) (𝟙 _) a b h
    simpa only [Category.id_comp, lift_uncurried, Category.assoc] using hu
  have ex : x = lift (x ≫ fst _ _) (x ≫ snd _ _) := by simp
  have ey : y = lift (y ≫ fst _ _) (x ≫ snd _ _) := by rw [h₂]; simp
  rw [ex, ey]
  exact sigma_separated σ (key _ _ hxy) (key _ _ hyx)

/-- `ū` with `ū(π p) = u(p)`, defined by descent along the regular epimorphism `π × Γ`. -/
def descendFamily (P : OmegaCat ρ) (u : Γ ⟶ (obj σ P).carrier) :
    (separation P).carrier ⊗ Γ ⟶ (σ : C) :=
  (IsKernelPair.of_hasPullback (separationArrow P ▷ Γ)).toCoequalizer'.desc
    (Cofork.ofπ (uncurried σ P u) (uncurried_kernel σ P u pullback.condition))

@[reassoc] theorem descendFamily_fac (P : OmegaCat ρ) (u : Γ ⟶ (obj σ P).carrier) :
    (separationArrow P ▷ Γ) ≫ descendFamily σ P u = uncurried σ P u := by
  rw [descendFamily]
  exact Cofork.IsColimit.π_desc
    (IsKernelPair.of_hasPullback (separationArrow P ▷ Γ)).toCoequalizer'

theorem lift_descendFamily (P : OmegaCat ρ) (u : Γ ⟶ (obj σ P).carrier) (p : Δ ⟶ P.carrier)
    (e : Δ ⟶ Γ) :
    lift (p ≫ separationArrow P) e ≫ descendFamily σ P u ≫ σ.arrow = value σ (e ≫ u) p := by
  rw [← lift_whiskerRight, Category.assoc, descendFamily_fac_assoc, lift_uncurried_assoc]
  simp only [value, OmegaCat.evalAt, Category.assoc]
  try rfl

private theorem descendFamily_mono (P : OmegaCat ρ) (u : Γ ⟶ (obj σ P).carrier) :
    IsMonotoneFamily σ (separation P) (descendFamily σ P u) := by
  intro T e a b h
  let s := localRepresentative (separationArrow P) a
  let := s.isRegularEpi
  let t := localRepresentative (separationArrow P) (s.cover ≫ b)
  let := t.isRegularEpi
  apply (Truth.obj ρ).reflect (t.cover ≫ s.cover)
  have ha : (t.cover ≫ s.cover) ≫ a = (t.cover ≫ s.representative) ≫ separationArrow P := by
    rw [Category.assoc, Category.assoc, s.comm]
  have hb : (t.cover ≫ s.cover) ≫ b = t.representative ≫ separationArrow P := by
    rw [t.comm, Category.assoc]
  have hpq : P.relates (t.cover ≫ s.representative) t.representative := by
    apply (separation_relates ..).mp
    rw [← ha, ← hb]
    exact (separation P).reindex _ h
  simp only [comp_lift_assoc]
  rw [ha, hb, lift_descendFamily, lift_descendFamily]
  exact value_mono σ _ hpq

/-- The descent of a semidecidable upper predicate to the separated quotient. -/
def descend (P : OmegaCat ρ) (u : Γ ⟶ (obj σ P).carrier) :
    Γ ⟶ (obj σ (separation P)).carrier :=
  encode σ (separation P) (descendFamily σ P u) (descendFamily_mono σ P u)

@[simp] theorem value_descend (P : OmegaCat ρ) (u : Γ ⟶ (obj σ P).carrier) (e : Δ ⟶ Γ)
    (p : Δ ⟶ P.carrier) :
    value σ (e ≫ descend σ P u) (p ≫ separationArrow P) = value σ (e ≫ u) p := by
  rw [descend, value_encode, lift_descendFamily]

end SemidecidableUpper

/-! ## Admitted ideals and the separated quotient -/

namespace Admitted

open SemidecidableUpper

variable (σ : Subobject Ω)

/-- `χ_{π^* K}(u) = χ_K(ū)`. -/
theorem pairing_pullSeparation (P : OmegaCat ρ) (u : Γ ⟶ (SemidecidableUpper.obj σ P).carrier)
    (K : Γ ⟶ (Ideal.obj (separation P)).carrier) :
    lift u (K ≫ (Ideal.pullSeparation P).arrow) ≫ pairing σ P =
      lift (descend σ P u) K ≫ pairing σ (separation P) := by
  apply Truth.ext
  intro T d
  rw [comp_lift_pairing, comp_lift_pairing, holds_pairing, holds_pairing]
  constructor
  · rintro ⟨S, k, hk, p, hp, hu⟩
    refine ⟨S, k, hk, p ≫ separationArrow P, ?_, ?_⟩
    · have hp' := (Ideal.mem_pullSeparation P p (k ≫ d ≫ K)).mp
        (by simpa only [Category.assoc] using hp)
      exact hp'
    · rw [← Category.assoc, value_descend]
      simpa only [Category.assoc] using hu
  · rintro ⟨S, k, hk, x, hx, hv⟩
    let s := localRepresentative (separationArrow P) x
    let := s.isRegularEpi
    refine ⟨_, s.cover ≫ k, inferInstance, s.representative, ?_, ?_⟩
    · have hm := (Ideal.mem_pullSeparation P s.representative ((s.cover ≫ k) ≫ d ≫ K)).mpr
        (by
          rw [s.comm]
          simpa only [Category.assoc] using Ideal.mem_reindex (separation P) hx s.cover)
      simpa only [Category.assoc] using hm
    · have h₁ := holds_value_reindex σ hv s.cover
      rw [← s.comm, show s.cover ≫ k ≫ d ≫ descend σ P u =
        (s.cover ≫ k ≫ d) ≫ descend σ P u by simp only [Category.assoc], value_descend] at h₁
      simpa only [Category.assoc] using h₁

theorem pullSeparation_admitted (P : OmegaCat ρ) {K : Γ ⟶ (Ideal.obj (separation P)).carrier}
    (hK : (locus σ (separation P)).Factors K) :
    (locus σ P).Factors (K ≫ (Ideal.pullSeparation P).arrow) :=
  (factors_iff σ P _).mpr fun T e u => by
    rw [← Category.assoc e, pairing_pullSeparation]
    exact (factors_iff σ _ K).mp hK e (descend σ P u)

/-- Lemma 10.4: `JΣ P ≅ JΣ P_sep` canonically, by lower image along `π` with inverse image
as inverse. -/
def separationIso (P : OmegaCat ρ) :
    (submonad ρ σ).obj P ≅ (submonad ρ σ).obj (separation P) where
  hom := (submonad ρ σ).map (separationFunctor P)
  inv := (submonad ρ σ).corestrict ((submonad ρ σ).incl (separation P) ≫ Ideal.pullSeparation P)
    (pullSeparation_admitted σ P (Subobject.factors_self _))
  hom_inv_id := by
    apply (submonad ρ σ).hom_ext
    rw [Category.assoc, IdealSubmonad.corestrict_incl, IdealSubmonad.map_incl_assoc,
      Ideal.map_pullSeparation, Category.comp_id, Category.id_comp]
  inv_hom_id := by
    apply (submonad ρ σ).hom_ext
    rw [Category.assoc, IdealSubmonad.map_incl, IdealSubmonad.corestrict_incl_assoc,
      Category.assoc, Ideal.pullSeparation_map, Category.comp_id, Category.id_comp]

end Admitted

/-! ## The submonad on internal posets -/

namespace IdealSubmonad

/-- `Pos(E)`: internal posets, the separated Ω-categories. -/
abbrev Pos (ρ : SubobjectRepresentableBy Ω) :=
  ObjectProperty.FullSubcategory (fun P : OmegaCat ρ => P.IsSeparated)

variable (D : IdealSubmonad ρ)

/-- The submonad restricted to internal posets; selected ideals of a poset form a poset. -/
def posMonad : Monad (Pos ρ) where
  toFunctor := ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ D.functor) (fun P => D.separated P.obj)
  η :=
    { app := fun P => ObjectProperty.homMk (D.unit P.obj)
      naturality := fun _ _ f => by ext; exact D.monad.η.naturality f.hom }
  μ :=
    { app := fun P => ObjectProperty.homMk (D.mult P.obj)
      naturality := fun _ _ f => by ext; exact D.monad.μ.naturality f.hom }
  assoc P := by ext; exact D.monad.assoc P.obj
  left_unit P := by ext; exact D.monad.left_unit P.obj
  right_unit P := by ext; exact D.monad.right_unit P.obj

/-- Lemma 10.4: the algebras over internal preorders are the algebras over internal posets,
since every algebra is separated. -/
def posAlgebraEquiv : D.posMonad.Algebra ≌ D.Algebra :=
  CategoryTheory.Equivalence.mk
    { obj := fun X =>
        { A := X.A.obj
          a := X.a.hom
          unit := congrArg (fun g => g.hom) X.unit
          assoc := congrArg (fun g => g.hom) X.assoc }
      map := fun f => { f := f.f.hom, h := congrArg (fun g => g.hom) f.h } }
    { obj := fun X =>
        { A := ⟨X.A, D.algebra_separated X⟩
          a := ObjectProperty.homMk X.a
          unit := by ext; exact X.unit
          assoc := by ext; exact X.assoc }
      map := fun f => { f := ObjectProperty.homMk f.f, h := by ext; exact f.h } }
    (NatIso.ofComponents (fun X => Monad.Algebra.isoMk (Iso.refl _) (by ext; simp))
      (by intros; ext; simp))
    (NatIso.ofComponents (fun X => Monad.Algebra.isoMk (Iso.refl _)
      (by
        change D.monad.map (𝟙 X.A) ≫ X.a = X.a ≫ 𝟙 X.A
        rw [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]))
      (by intros; ext; simp))

end IdealSubmonad

end EffectiveDomainTheory
