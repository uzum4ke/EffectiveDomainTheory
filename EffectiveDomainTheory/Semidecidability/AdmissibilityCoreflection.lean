import EffectiveDomainTheory.PartialFunctions.Slices.SliceIndexed
import EffectiveDomainTheory.DomainTheory.OvertFamilies

/-!
# The indexed coreflection of admissible families (Theorem 2.3)

*Theorem 2.3.* "For any mono `m : M ↪ H` in a topos, composition with `m` and pullback along `m`
give an adjunction `Σ_m : E/M ⇄ E/H : m*`, `Σ_m ⊣ m*`. The left adjoint is fully faithful. Its
counit at a family `f : T → H` is the mono `T ×_H M ↪ T`, which is the largest subobject of `T` on
which `f` admits an `M`-representative. This construction is stable under substitution, and
iterated admissibility is identified with the one-step pullback by canonical, coherently
associative pullback-pasting isomorphisms."

*Proposition 6.5*, last two sentences. "For an ordinary quantifier `q` on a family of predicates,
its maximal semidecidable domain is the pullback of `i : Σ ↪ Ω` along `q`, pointwise in any
remaining variables. A subfamily admits a `Σ`-valued restriction of `q` precisely when it factors
through this pullback, by Theorem 2.3."

The theorem holds in any category with pullbacks.

* `Coreflection.adj`: `Σ_m ⊣ m*` (Mathlib's `Over.mapPullbackAdj`);
  `Coreflection.mapFullyFaithful`: `Σ_m` is fully faithful when `m` is monic.
* `Coreflection.counit_left`: the counit at `f` is the first projection `T ×_H M → T`, a mono;
  `Coreflection.domain f` is the subobject it represents (`Coreflection.domain_eq_counit`).
* `Coreflection.factors_domain_iff`, `Coreflection.le_domain_iff`: a map, or a subobject, of `T`
  lies in `domain f` exactly when `f` restricted to it admits an `M`-representative, so
  `domain f` is the largest such subobject.
* `Coreflection.domain_substitute`: reindexing `f` along `g` and taking the domain is pulling the
  domain back along `g`.
* `Coreflection.iterated`: the pullback-pasting isomorphism `(m₂ ≫ m₁)* ≅ m₁* ⋙ m₂*`, with the
  same specified projections as the one-step pullback (`Coreflection.iterated_fst`,
  `Coreflection.iterated_snd`, `Coreflection.domain_comp`), and associative and unital
  (`Coreflection.iterated_assoc`, `Coreflection.iterated_leftUnit`,
  `Coreflection.iterated_rightUnit`).
* `Coreflection.semidecidableDomain σ q`: the maximal semidecidable domain of `q : F → Ω`;
  `Coreflection.factors_semidecidableDomain_iff`: a subfamily admits a `Σ`-valued restriction of `q`
  exactly when it factors through it; `Coreflection.semidecidableDomain_substitute`: pointwise in
  further variables. For the ordinary quantifiers of a family of predicates
  (`Coreflection.factors_semidecidableDomain_existsOn`,
  `Coreflection.factors_semidecidableDomain_forallOn`) the maximal semidecidable domain is `inSigma`
  of the quantified predicate.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory.Coreflection

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality InternalLogic IndexedLogic

variable {C : Type u} [Category.{v} C] [HasPullbacks C]
variable {M H F F' S T T' : C}

section Coreflection

variable (m : M ⟶ H)

/-- **Theorem 2.3**: composition with `m` is left adjoint to pullback along `m`, `Σ_m ⊣ m*`. -/
abbrev adj : Over.map m ⊣ Over.pullback m := Over.mapPullbackAdj m

variable [Mono m]

/-- **Theorem 2.3**: for a mono `m`, the left adjoint `Σ_m` is fully faithful: an arrow between
two `M`-families commutes with their structure maps exactly when its composite with `m` does. -/
def mapFullyFaithful : (Over.map m).FullyFaithful where
  preimage {X Y} g := Over.homMk g.left ((cancel_mono m).mp (by
    simpa only [Over.map_obj_hom, Category.assoc] using Over.w g))
  map_preimage _ := rfl
  preimage_map _ := rfl

instance : (Over.map m).Full := (mapFullyFaithful m).full

instance : (Over.map m).Faithful := (mapFullyFaithful m).faithful

omit [Mono m] in
/-- **Theorem 2.3**: the counit of `Σ_m ⊣ m*` at a family `f : T → H` is the first projection of
the pullback `T ×_H M → T`. -/
theorem counit_left (f : Over H) : ((adj m).counit.app f).left = pullback.fst f.hom m := by
  simp

instance (f : Over H) : Mono ((adj m).counit.app f).left := by
  rw [counit_left]
  infer_instance

/-- The counit `T ×_H M ↪ T` at `f : T → H`, as a subobject of `T`. -/
def domain (f : T ⟶ H) : Subobject T := (Subobject.pullback f).obj (Subobject.mk m)

theorem domain_eq_counit (f : Over H) :
    domain m f.hom = Subobject.mk ((adj m).counit.app f).left := by
  rw [domain, Subobject.pullback_obj_mk (IsPullback.of_hasPullback f.hom m).flip]
  exact Subobject.mk_eq_mk_of_comm _ _ (Iso.refl _) (by rw [counit_left]; exact Category.id_comp _)

/-- **Theorem 2.3, maximality**: a map `i : S → T` factors through the counit exactly when `f`
admits an `M`-representative after `i`. -/
theorem factors_domain_iff (f : T ⟶ H) (i : S ⟶ T) :
    (domain m f).Factors i ↔ ∃ u : S ⟶ M, u ≫ m = i ≫ f := by
  rw [domain, pullback_factors_iff, Subobject.mk_factors_iff]
  rfl

/-- **Theorem 2.3, maximality**: `domain f` is the largest subobject of `T` on which `f` admits an
`M`-representative. -/
theorem le_domain_iff (f : T ⟶ H) (P : Subobject T) :
    P ≤ domain m f ↔ ∃ u : (P : C) ⟶ M, u ≫ m = P.arrow ≫ f := by
  rw [← factors_domain_iff]
  exact ⟨fun h => Subobject.factors_of_le _ h (Subobject.factors_self P), Subobject.le_of_factors⟩

/-- **Theorem 2.3, substitution**: reindexing the family along `g` and taking the domain gives the
pullback of the original domain along `g`. -/
theorem domain_substitute (g : T' ⟶ T) (f : T ⟶ H) :
    (Subobject.pullback g).obj (domain m f) = domain m (g ≫ f) := by
  rw [domain, domain, Subobject.pullback_comp]

end Coreflection

/-! ## Iterated admissibility -/

section Iterated

variable {M₁ M₂ M₃ : C} (m₁ : M₁ ⟶ H) (m₂ : M₂ ⟶ M₁) (m₃ : M₃ ⟶ M₂)

/-- **Theorem 2.3, pasting**: the canonical pullback-pasting isomorphism identifying iterated
admissibility, first along `m₁` and then along `m₂`, with the one-step pullback along
`m₂ ≫ m₁`. -/
abbrev iterated : Over.pullback (m₂ ≫ m₁) ≅ Over.pullback m₁ ⋙ Over.pullback m₂ :=
  Slice.reindexComp m₁ m₂

/-- The iterated and direct constructions have the same specified projection to `T`. -/
@[reassoc]
theorem iterated_fst (f : Over H) :
    ((iterated m₁ m₂).hom.app f).left ≫ pullback.fst _ m₂ ≫ pullback.fst f.hom m₁ =
      pullback.fst f.hom (m₂ ≫ m₁) := by
  simp

/-- The iterated and direct constructions have the same representative in `M₂`. -/
theorem iterated_snd (f : Over H) :
    ((iterated m₁ m₂).hom.app f).left ≫ pullback.snd _ m₂ = pullback.snd f.hom (m₂ ≫ m₁) := by
  simp

/-- **Theorem 2.3, pasting**: the iterated counit `(T ×_H M₁) ×_{M₁} M₂ ↪ T ×_H M₁ ↪ T` and the
one-step counit `T ×_H M₂ ↪ T` are the same subobject of `T`. -/
theorem domain_comp [Mono m₁] [Mono m₂] (f : T ⟶ H) :
    Subobject.mk (pullback.fst (pullback.snd f m₁) m₂ ≫ pullback.fst f m₁) =
      domain (m₂ ≫ m₁) f := by
  rw [domain, Subobject.pullback_obj_mk (IsPullback.of_hasPullback f (m₂ ≫ m₁)).flip]
  exact Subobject.mk_eq_mk_of_comm _ _
    (asIso ((iterated m₁ m₂).inv.app (Over.mk f)).left) (by
      have h := iterated_fst m₁ m₂ (Over.mk f)
      simp only [Over.mk_hom] at h
      rw [asIso_hom, ← h, ← Category.assoc, ← Over.comp_left, Iso.inv_hom_id_app]
      simp)

/-- **Theorem 2.3, coherence**: the pasting isomorphisms are associative. -/
theorem iterated_assoc (f : Over H) :
    (iterated (m₂ ≫ m₁) m₃).hom.app f ≫ (Over.pullback m₃).map ((iterated m₁ m₂).hom.app f) ≫
      (iterated m₂ m₃).inv.app ((Over.pullback m₁).obj f) ≫ (iterated m₁ (m₃ ≫ m₂)).inv.app f =
        eqToHom (by simp) :=
  Slice.reindex_assoc m₁ m₂ m₃ f

/-- **Theorem 2.3, coherence**: left unit. -/
theorem iterated_leftUnit (f : Over H) :
    (iterated (𝟙 H) m₁).hom.app f ≫ (Over.pullback m₁).map ((Slice.reindexId H).hom.app f) =
      eqToHom (by simp) :=
  Slice.reindex_leftUnit m₁ f

/-- **Theorem 2.3, coherence**: right unit. -/
theorem iterated_rightUnit (f : Over H) :
    (iterated m₁ (𝟙 M₁)).hom.app f ≫ (Slice.reindexId M₁).hom.app ((Over.pullback m₁).obj f) =
      eqToHom (by simp) :=
  Slice.reindex_rightUnit m₁ f

end Iterated

/-! ## The maximal semidecidable domain of a quantifier (Proposition 6.5) -/

section Semidecidable

variable {Ω : C} (σ : Subobject Ω)

/-- **Proposition 6.5**: the maximal semidecidable domain of an ordinary quantifier `q : F → Ω`, the
pullback of `i : Σ ↪ Ω` along `q`. -/
abbrev semidecidableDomain (q : F ⟶ Ω) : Subobject F := domain σ.arrow q

theorem semidecidableDomain_eq (q : F ⟶ Ω) :
    semidecidableDomain σ q = (Subobject.pullback q).obj σ := by
  change (Subobject.pullback q).obj (Subobject.mk σ.arrow) = _
  rw [Subobject.mk_arrow]

/-- **Proposition 6.5**: a subfamily `s : S → F` admits a `Σ`-valued restriction of `q` exactly
when it factors through the maximal semidecidable domain. -/
theorem factors_semidecidableDomain_iff (q : F ⟶ Ω) (s : S ⟶ F) :
    (semidecidableDomain σ q).Factors s ↔ ∃ r : S ⟶ (σ : C), r ≫ σ.arrow = s ≫ q :=
  factors_domain_iff σ.arrow q s

/-- **Proposition 6.5**: the maximal semidecidable domain is formed pointwise in further variables.
-/
theorem semidecidableDomain_substitute (g : F' ⟶ F) (q : F ⟶ Ω) :
    (Subobject.pullback g).obj (semidecidableDomain σ q) = semidecidableDomain σ (g ≫ q) :=
  domain_substitute σ.arrow g q

variable [Regular C] [CartesianMonoidalCategory C] {ρ : SubobjectRepresentableBy Ω}

omit [CartesianMonoidalCategory C] in
/-- The maximal semidecidable domain of the truth value of a predicate is `inSigma`. -/
theorem semidecidableDomain_homEquiv (φ : Subobject F) :
    semidecidableDomain σ (ρ.homEquiv.symm φ) = inSigma ρ σ φ :=
  semidecidableDomain_eq σ _

/-- **Proposition 6.5 for `∃`**: a subfamily `s` of the parameters of a family `P` of predicates
on `X` lies in the maximal semidecidable domain of `∃_X` exactly when `∃_X` of the substituted
family is `Σ`-valued. -/
theorem factors_semidecidableDomain_existsOn {X : C} (P : Subobject (X ⊗ F)) (s : S ⟶ F) :
    (semidecidableDomain σ (ρ.homEquiv.symm (existsOn X P))).Factors s ↔
      Admissible ρ σ (existsOn X ((Subobject.pullback (X ◁ s)).obj P)) := by
  rw [semidecidableDomain_homEquiv, inSigma_factors, existsOn_substitute]

/-- **Proposition 6.5 for `∀`**: the same for the universal quantifier. -/
theorem factors_semidecidableDomain_forallOn [MonoidalClosed C] {X : C} (P : Subobject (X ⊗ F))
    (s : S ⟶ F) :
    (semidecidableDomain σ (ρ.homEquiv.symm (forallOn ρ X P))).Factors s ↔
      Admissible ρ σ (forallOn ρ X ((Subobject.pullback (X ◁ s)).obj P)) := by
  rw [semidecidableDomain_homEquiv, inSigma_factors, forallOn_substitute]

end Semidecidable

end EffectiveDomainTheory.Coreflection
