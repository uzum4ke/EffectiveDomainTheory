import EffectiveDomainTheory.DomainTheory.InitialObservations
import EffectiveDomainTheory.DomainTheory.DiscreteObservations
import EffectiveDomainTheory.OrderTheory.ScottExponentials
import Mathlib.CategoryTheory.Limits.Preserves.Creates.Finite
import Mathlib.CategoryTheory.Monad.Limits

/-!
# Limiting cones of effective dcpos (Proposition 14.5 and Example 15.4)

Let `(p_i : L → D_i)_i` be a cone over a finite diagram of effective dcpos.

* The forgetful functor `U : EDcpo_Σ → Dcpo` preserves finite limits
  (`EffectiveDcpo.preservesFiniteLimits_toDcpo`).
* The cone is limiting if and only if its underlying dcpo cone is limiting and
  `O_L = clΣ{p_i* V | i, V ∈ O_{D_i}}` (`EffectiveDcpo.isLimit_iff`).
* The Eilenberg–Moore forgetful functor `U_obs : EDcpo_Σ → OPre_Σ` creates finite limits
  (`EffectiveDcpo.createsFiniteLimits_forget`).

The proof is the one in the manuscript. A limit of the underlying diagram, equipped with the
generated observations, is an effective dcpo by Proposition 14.4, and the dcpo mediator of an
effective cone preserves the generators, hence the generated observations (Lemma 13.2). So the
two conditions suffice, and every diagram has a limiting cone of this form. For necessity, equip
the vertex of a limiting cone with the generated observations. The comparison map between the two
limiting cones has underlying map `id`, so the two observation structures agree.

`U` does not reflect finite limits (Example 15.4). The identity from `2` with all semidecidable
observations to `2` with the constant ones is a cone over a diagram with one object and only its
identity arrow. Its underlying map is invertible, and it is not an isomorphism of effective
dcpos (`DiscreteDcpo.not_reflectsFiniteLimits_toDcpo`).
-/

noncomputable section

universe w u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality IndexedLogic InternalLogic Upper

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω Γ Δ T : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}

/-! ## Finite limits of internal dcpos -/

namespace Ideal

instance : HasTerminal (Algebra ρ) := terminalDcpoIsTerminal.hasTerminal

instance : HasBinaryProducts (Algebra ρ) :=
  @hasBinaryProducts_of_hasLimit_pair _ _ fun {D E} =>
    HasLimit.mk ⟨_, Scott.productDcpoIsProduct D E⟩

instance : HasEqualizers (Algebra ρ) :=
  @hasEqualizers_of_hasLimit_parallelPair _ _ fun {_ _ f g} =>
    HasLimit.mk ⟨_, equalizerIsLimit f g⟩

instance : HasFiniteProducts (Algebra ρ) := hasFiniteProducts_of_has_binary_and_terminal

/-- Finite products of dcpos have componentwise order and suprema, and equalizers of
Scott-continuous maps inherit suprema. -/
instance : HasFiniteLimits (Algebra ρ) := hasFiniteLimits_of_hasEqualizers_and_finite_products

end Ideal

namespace ObservedDcpo

/-- The underlying internal dcpo. -/
abbrev forgetDcpo : ObservedDcpo ρ σ ⥤ Ideal.Algebra ρ where
  obj X := X.dcpo
  map f := f.map

variable {J : Type w} [SmallCategory J] [FinCategory J] {F : J ⥤ ObservedDcpo ρ σ}

variable (J) in
/-- An enumeration of the objects of a finite diagram. -/
def enumObj : Fin (Fintype.card J) ≃ J := (Fintype.equivFin J).symm

/-- The leg `p_j : L → D_j` of a cone, on underlying dcpos. -/
abbrev leg (c : Cone F) (j : J) : c.pt.dcpo ⟶ (F.obj j).dcpo := (c.π.app j).map

/-- The generators of a family of maps indexed by the objects of the diagram. -/
abbrev legGenerators (F : J ⥤ ObservedDcpo ρ σ) {D : Ideal.Algebra ρ}
    (p : ∀ j, D ⟶ (F.obj j).dcpo) : Subobject (Upper.obj D.A).carrier :=
  Initial.generators (fun i => F.obj (enumObj J i)) (fun i => p (enumObj J i))

theorem mem_legGenerators {D : Ideal.Algebra ρ} (p : ∀ j, D ⟶ (F.obj j).dcpo) (j : J)
    {V : T ⟶ (Upper.obj (F.obj j).dcpo.A).carrier} (hV : (F.obj j).obs.Factors V) :
    (legGenerators F p).Factors (V ≫ comap (p j).f) := by
  obtain ⟨i, rfl⟩ := (enumObj J).surjective j
  exact Initial.mem_generators (E := fun i => F.obj (enumObj J i))
    (f := fun i => p (enumObj J i)) i hV

/-- The generators `{p_i* V | i, V ∈ O_{D_i}}` of a cone with legs `p_i`. -/
abbrev coneGenerators (c : Cone F) : Subobject (Upper.obj c.pt.dcpo.A).carrier :=
  legGenerators F (leg c)

theorem mem_coneGenerators (c : Cone F) (j : J) {V : T ⟶ (Upper.obj (F.obj j).dcpo.A).carrier}
    (hV : (F.obj j).obs.Factors V) :
    (coneGenerators c).Factors (V ≫ comap (leg c j).f) :=
  mem_legGenerators (leg c) j hV

/-- The generated observations are the least observation structure containing every `p_i* V`. In
particular they do not depend on the enumeration of the diagram. -/
theorem generated_coneGenerators_le_iff (c : Cone F) {O : Subobject (Upper.obj c.pt.dcpo.A).carrier}
    (hO : IsObservationStructure σ c.pt.dcpo.A O) :
    generated σ c.pt.dcpo.A (coneGenerators c) ≤ O ↔
      ∀ (j : J) ⦃T : C⦄ (V : T ⟶ (Upper.obj (F.obj j).dcpo.A).carrier), (F.obj j).obs.Factors V →
        O.Factors (V ≫ comap (leg c j).f) := by
  constructor
  · intro h j T V hV
    exact Subobject.factors_of_le _ ((le_generated _).trans h) (mem_coneGenerators c j hV)
  · intro h
    refine generated_le hO (le_iff_holds.mpr fun T U hU => ?_)
    refine Initial.generators_cases hU (R := O) (w := U) fun i S e a ha => ?_
    rw [← ha, ← Category.assoc]
    exact h _ _ (Subobject.factors_comp_arrow a)

/-- The generated observations are observations of the vertex. -/
theorem generated_le_obs (c : Cone F) :
    generated σ c.pt.dcpo.A (coneGenerators c) ≤ c.pt.obs :=
  (generated_coneGenerators_le_iff c c.pt.isObservation).mpr fun j _ V hV =>
    (c.π.app j).preserves V hV

/-- A mediator of underlying dcpos is effective when the vertex carries the generated
observations. -/
def liftOfGenerated (c : Cone F) (h : c.pt.obs = generated σ c.pt.dcpo.A (coneGenerators c))
    (s : Cone F) (g : s.pt.dcpo ⟶ c.pt.dcpo) (hg : ∀ j, g ≫ leg c j = leg s j) :
    s.pt ⟶ c.pt :=
  ⟨g, fun T V hV => (Initial.homOfComponents (E := fun i => F.obj (enumObj J i))
    (f := fun i => leg c (enumObj J i)) g
    (fun i => ⟨s.π.app (enumObj J i), (hg _).symm⟩)).preserves V (by
      change (generated σ c.pt.dcpo.A (coneGenerators c)).Factors V
      rw [← h]
      exact hV)⟩

/-- **Proposition 14.5, sufficiency**: a cone is limiting when its underlying dcpo cone is and its
vertex carries the generated observations. -/
def isLimitOfGenerated (c : Cone F) (hL : IsLimit (forgetDcpo.mapCone c))
    (h : c.pt.obs = generated σ c.pt.dcpo.A (coneGenerators c)) : IsLimit c where
  lift s := liftOfGenerated c h s (hL.lift (forgetDcpo.mapCone s)) fun j =>
    hL.fac (forgetDcpo.mapCone s) j
  fac s j := Hom.ext (hL.fac (forgetDcpo.mapCone s) j)
  uniq s m hm := Hom.ext (hL.uniq (forgetDcpo.mapCone s) m.map fun j =>
    congrArg Hom.map (hm j))

/-- The legs of a cone of underlying dcpos. -/
abbrev dcpoLeg (c : Cone (F ⋙ forgetDcpo)) (j : J) : c.pt ⟶ (F.obj j).dcpo := c.π.app j

/-- A cone of underlying dcpos, with the generated observations on its vertex. -/
abbrev generatedCone (c : Cone (F ⋙ forgetDcpo)) : Cone F where
  pt := Initial.observed (fun i => F.obj (enumObj J i)) (fun i => dcpoLeg c (enumObj J i))
  π :=
    { app := fun j => ⟨dcpoLeg c j, fun _ _ hV =>
        generator_mem (hG := Initial.generators_isScott) (mem_legGenerators (dcpoLeg c) j hV)⟩
      naturality := fun _ _ f => Hom.ext (c.π.naturality f) }

/-- The cone with generated observations over a limiting dcpo cone is limiting. -/
def isLimitGeneratedCone {c : Cone (F ⋙ forgetDcpo)} (hc : IsLimit c) :
    IsLimit (generatedCone c) :=
  isLimitOfGenerated (generatedCone c)
    (IsLimit.ofIsoLimit hc (Cone.ext (Iso.refl _) fun _ => (Category.id_comp _).symm)) rfl

/-- The forgetful functor to internal dcpos preserves finite limits. -/
instance : PreservesFiniteLimits (forgetDcpo (ρ := ρ) (σ := σ)) where
  preservesFiniteLimits _ _ _ :=
    { preservesLimit := fun {F} =>
        preservesLimit_of_preserves_limit_cone
          (isLimitGeneratedCone (limit.isLimit (F ⋙ forgetDcpo)))
          (IsLimit.ofIsoLimit (limit.isLimit (F ⋙ forgetDcpo))
            (Cone.ext (Iso.refl _) fun _ => (Category.id_comp _).symm)) }

/-- **Proposition 14.5, necessity**: the vertex of a limiting cone carries the generated
observations. -/
theorem obs_eq_generated {c : Cone F} (hc : IsLimit c) :
    c.pt.obs = generated σ c.pt.dcpo.A (coneGenerators c) := by
  apply le_antisymm _ (generated_le_obs c)
  have hL : IsLimit (forgetDcpo.mapCone c) := isLimitOfPreserves forgetDcpo hc
  let k : (generatedCone (forgetDcpo.mapCone c)).pt ⟶ c.pt :=
    hc.lift (generatedCone (forgetDcpo.mapCone c))
  have hk : k.map = 𝟙 c.pt.dcpo := hL.hom_ext fun j =>
    (congrArg Hom.map (hc.fac (generatedCone (forgetDcpo.mapCone c)) j)).trans
      (Category.id_comp ((c.π.app j).map)).symm
  apply le_iff_holds.mpr
  intro T V hV
  have h := k.preserves V hV
  rw [hk, Monad.Algebra.id_f, comap_id] at h
  rwa [Category.comp_id] at h

/-- **Proposition 14.5** for dcpos with Scott-open observations. -/
theorem isLimit_iff (c : Cone F) : Nonempty (IsLimit c) ↔
    Nonempty (IsLimit (forgetDcpo.mapCone c)) ∧
      c.pt.obs = generated σ c.pt.dcpo.A (coneGenerators c) :=
  ⟨fun ⟨hc⟩ => ⟨⟨isLimitOfPreserves forgetDcpo hc⟩, obs_eq_generated hc⟩,
    fun ⟨⟨hL⟩, h⟩ => ⟨isLimitOfGenerated c hL h⟩⟩

end ObservedDcpo

/-! ## Proposition 14.5 for effective dcpos -/

namespace EffectiveDcpo

/-- **Proposition 14.5**: the forgetful functor `U : EDcpo_Σ → Dcpo` preserves finite limits. -/
instance preservesFiniteLimits_toDcpo :
    PreservesFiniteLimits (toDcpo : EffectiveDcpo ρ σ ⥤ Ideal.Algebra ρ) :=
  comp_preservesFiniteLimits equivObservedDcpo.functor ObservedDcpo.forgetDcpo

variable {J : Type w} [SmallCategory J] [FinCategory J] {F : J ⥤ EffectiveDcpo ρ σ}

/-- The generators `{p_i* V | i, V ∈ O_{D_i}}` of a cone of effective dcpos. -/
abbrev coneGenerators (c : Cone F) : Subobject (Upper.obj c.pt.A.carrier).carrier :=
  ObservedDcpo.coneGenerators (toObservedDcpo.mapCone c)

/-- **Proposition 14.5**: the generated observations are the least observation structure
containing the inverse images `p_i* V` of the observations of the diagram. -/
theorem generated_coneGenerators_le_iff (c : Cone F)
    {O : Subobject (Upper.obj c.pt.A.carrier).carrier}
    (hO : IsObservationStructure σ c.pt.A.carrier O) :
    generated σ c.pt.A.carrier (coneGenerators c) ≤ O ↔
      ∀ (j : J) ⦃T : C⦄ (V : T ⟶ (Upper.obj (F.obj j).A.carrier).carrier),
        (F.obj j).A.obs.Factors V → O.Factors (V ≫ comap (c.π.app j).f.map) :=
  ObservedDcpo.generated_coneGenerators_le_iff (toObservedDcpo.mapCone c) hO

/-- **Proposition 14.5**: a cone `(p_i : L → D_i)_i` over a finite diagram of effective dcpos is
limiting if and only if its underlying dcpo cone is limiting and
`O_L = clΣ{p_i* V | i, V ∈ O_{D_i}}`. -/
theorem isLimit_iff (c : Cone F) : Nonempty (IsLimit c) ↔
    Nonempty (IsLimit (toDcpo.mapCone c)) ∧
      c.pt.A.obs = generated σ c.pt.A.carrier (coneGenerators c) := by
  have h := ObservedDcpo.isLimit_iff (equivObservedDcpo.functor.mapCone c)
  constructor
  · rintro ⟨hc⟩
    exact ⟨⟨isLimitOfPreserves toDcpo hc⟩,
      (h.mp ⟨isLimitOfPreserves equivObservedDcpo.functor hc⟩).2⟩
  · rintro ⟨⟨hL⟩, hO⟩
    obtain ⟨hc⟩ := h.mpr ⟨⟨hL⟩, hO⟩
    exact ⟨isLimitOfReflects equivObservedDcpo.functor hc⟩

variable (ρ σ) in
/-- **Proposition 14.5**: the Eilenberg–Moore forgetful functor `U_obs : EDcpo_Σ → OPre_Σ`
creates finite limits: a limiting cone of underlying observed preorders lifts to a limiting cone
of effective dcpos, and `U_obs` reflects limiting cones. -/
@[instance_reducible] def createsFiniteLimits_forget :
    CreatesFiniteLimits (Monad.forget (ObservedPreorder.completionMonad (ρ := ρ) (σ := σ))) where
  createsFiniteLimits _ _ _ := inferInstance

/-- `U_obs` preserves every limit, as the right adjoint of the free algebra functor. So every
finite diagram of effective dcpos has a limiting cone of observed preorders to lift. -/
theorem preservesFiniteLimits_forget :
    PreservesFiniteLimits (Monad.forget (ObservedPreorder.completionMonad (ρ := ρ) (σ := σ))) where
  preservesFiniteLimits _ _ _ :=
    have h : PreservesLimitsOfSize.{0, 0}
        (Monad.forget (ObservedPreorder.completionMonad (ρ := ρ) (σ := σ))) :=
      (ObservedPreorder.completionMonad (ρ := ρ) (σ := σ)).adj.rightAdjoint_preservesLimits
    h.preservesLimitsOfShape

end EffectiveDcpo

/-! ## Example 15.4: `U` does not reflect finite limits -/

section OneObject

variable {𝒟 : Type*} [Category 𝒟] {K : Discrete PUnit.{1} ⥤ 𝒟}

/-- A cone over a diagram with one object and only its identity arrow is limiting when its leg is
invertible. -/
def isLimitOfIsIsoLeg (c : Cone K) [IsIso (c.π.app ⟨⟨⟩⟩)] : IsLimit c where
  lift s := s.π.app ⟨⟨⟩⟩ ≫ inv (c.π.app ⟨⟨⟩⟩)
  fac s j := by
    obtain ⟨⟨⟩⟩ := j
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  uniq s m hm := by rw [← hm, Category.assoc, IsIso.hom_inv_id, Category.comp_id]

/-- The leg of a limiting cone over such a diagram is invertible. -/
theorem isIso_leg_of_isLimit {c : Cone K} (hc : IsLimit c) : IsIso (c.π.app ⟨⟨⟩⟩) := by
  let s : Cone K := ⟨K.obj ⟨⟨⟩⟩, Discrete.natTrans fun ⟨⟨⟩⟩ => 𝟙 _⟩
  refine ⟨hc.lift s, hc.hom_ext fun ⟨⟨⟩⟩ => ?_, hc.fac s ⟨⟨⟩⟩⟩
  rw [Category.assoc, hc.fac s ⟨⟨⟩⟩, Category.id_comp]
  exact Category.comp_id _

/-- **Example 15.4**: a cone over a diagram with one object and only its identity arrow is
limiting precisely when its leg is invertible. -/
theorem nonempty_isLimit_iff_isIso_leg (c : Cone K) :
    Nonempty (IsLimit c) ↔ IsIso (c.π.app ⟨⟨⟩⟩) :=
  ⟨fun ⟨hc⟩ => isIso_leg_of_isLimit hc, fun _ => ⟨isLimitOfIsIsoLeg c⟩⟩

end OneObject

namespace DiscreteDcpo

/-- The identity from `2` with all semidecidable observations to `2` with the constant ones, as an
effective map. -/
abbrev twoIdentity (hD : IsDominance ρ σ) :
    EffectiveDcpo.ofObservedDcpo.obj (two σ hD) ⟶
      EffectiveDcpo.ofObservedDcpo.obj (twoConstant σ hD) :=
  EffectiveDcpo.ofObservedDcpo.map (twoToConstant hD)

/-- **Example 15.4**: the identity on `2` becomes an isomorphism of underlying dcpos. -/
theorem toDcpo_map_twoIdentity (hD : IsDominance ρ σ) :
    EffectiveDcpo.toDcpo.map (twoIdentity hD) = 𝟙 (dcpo ρ (Two.obj ρ).carrier) := rfl

/-- **Example 15.4**: the identity on `2` is not an isomorphism of effective dcpos. -/
theorem not_isIso_twoIdentity (hD : IsDominance ρ σ) (hbot : σ.Factors (Truth.bot ρ))
    (hnd : ¬ Truth.Degenerate ρ (𝟙_ C)) : ¬ IsIso (twoIdentity hD) := by
  intro h
  refine not_exists_constantToTwo hD hbot hnd
    ⟨EffectiveDcpo.toObservedDcpo.map (inv (twoIdentity hD)), ?_⟩
  exact (Category.comp_id _).symm.trans
    (congrArg EffectiveDcpo.toDcpo.map (IsIso.inv_hom_id (twoIdentity hD)))

/-- The cone over a diagram with one object whose leg is the identity on `2`. -/
abbrev twoCone (hD : IsDominance ρ σ) :
    Cone ((Functor.const (Discrete PUnit.{1})).obj
      (EffectiveDcpo.ofObservedDcpo.obj (twoConstant σ hD))) where
  pt := EffectiveDcpo.ofObservedDcpo.obj (two σ hD)
  π := (Functor.const _).map (twoIdentity hD)

/-- **Example 15.4**: the forgetful functor `U` of Proposition 14.5 does not reflect finite
limits. -/
theorem not_reflectsFiniteLimits_toDcpo (hD : IsDominance ρ σ) (hbot : σ.Factors (Truth.bot ρ))
    (hnd : ¬ Truth.Degenerate ρ (𝟙_ C)) :
    ¬ ReflectsFiniteLimits (EffectiveDcpo.toDcpo : EffectiveDcpo ρ σ ⥤ Ideal.Algebra ρ) := by
  intro h
  have hi : IsIso ((EffectiveDcpo.toDcpo.mapCone (twoCone hD)).π.app ⟨⟨⟩⟩) :=
    inferInstanceAs (IsIso (𝟙 (dcpo ρ (Two.obj ρ).carrier)))
  have hL : IsLimit (EffectiveDcpo.toDcpo.mapCone (twoCone hD)) := isLimitOfIsIsoLeg _
  exact not_isIso_twoIdentity hD hbot hnd
    (isIso_leg_of_isLimit (isLimitOfReflects EffectiveDcpo.toDcpo hL))

end DiscreteDcpo

end EffectiveDomainTheory
