import EffectiveDomainTheory.Semidecidability.RelativeFiniteHits

/-!
# The classified subobject is the hit support (Lemma 4.12)

For a tracked stream `θ` on `P`, the hit support `Hit(θ) ⊆ |P|` with the names inherited from `P`
is an assembly `hitSupport θ`, and the projection `H_θ → P` factors through it. First-hit search
gives the projection `H_θ → Hit(θ)` a tracked section `p ↦ (p, n)`, with `n` the first hit of
`θ_p` (`firstHitSection`). So the image of `H_θ → P` is this subassembly, and it is the subobject
classified by `e θ` (`streamClassifier_eq_hitSupport`). With `support_order` this is all of
Lemma 4.12.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v

namespace EffectiveDomainTheory.Relative

open EffectiveTopos EffectiveTopos.Computability EffectiveTopos.Realizability
open EffectiveTopos.RealizabilityObject EffectiveTopos.Partiality
open CategoryTheory CategoryTheory.Limits
open Programs
open PartialCombinatoryAlgebra (Term)

variable {A : Type u} {p : RelativePCA A} {X : Assembly.{u, max u v} p}

/-- The hit support `Hit(θ)`, with the names inherited from `P`. -/
abbrev hitSupport (θ : X ⟶ streams.{u, v} p) : Assembly.{u, max u v} p :=
  Assembly.restrict X (fun x => x ∈ Hit θ)

/-- The inclusion `Hit(θ) ↪ P`. -/
abbrev hitSupportInclusion (θ : X ⟶ streams.{u, v} p) : hitSupport θ ⟶ X :=
  Assembly.inclusion X (fun x => x ∈ Hit θ)

/-- The projection `H_θ → Hit(θ)`. -/
def hitToSupport (θ : X ⟶ streams.{u, v} p) : hitAssembly θ ⟶ hitSupport θ :=
  Assembly.restrictLift _ (hitProj θ) fun xn => ⟨xn.val.2.down, xn.property⟩

theorem hitToSupport_inclusion (θ : X ⟶ streams.{u, v} p) :
    hitToSupport θ ≫ hitSupportInclusion θ = hitProj θ := Assembly.Hom.ext fun _ => rfl

variable (p) in
/-- The program `a ↦ ⟨a, m⟩`, where `m` is the first hit of the stream named by `t a`. -/
def firstHitSectionCode (t : A) : A :=
  p.abstract (0 : Fin 1) (fun _ => p.k)
    (Term.pair p.toPartialCombinatoryAlgebra (.var 0)
      (.app (.atom (searchCode p)) (.app (.atom t) (.var 0))))

theorem firstHitSectionCode_mem {t : A} (ht : t ∈ p.permitted) :
    firstHitSectionCode p t ∈ p.permitted :=
  RelativePCA.abstract_mem _ (fun _ => p.k_mem)
    (RelativePCA.AtomsIn.pair trivial ⟨searchCode_mem p, ht, trivial⟩)

theorem app_firstHitSectionCode {t a c : A} {s : ℕ → Bool} (hc : c ∈ p.app t a)
    (hs : StreamName p c s) (h : ∃ n, s n = true) :
    p.pair a (numeral p (Nat.find h)) ∈ p.app (firstHitSectionCode p t) a := by
  simp [firstHitSectionCode, p.app_abstract, PartialCombinatoryAlgebra.evaluate,
    Part.eq_some_iff.mpr hc, search_spec p hs h]

/-- **First-hit search is a tracked section** `p ↦ (p, n)` of `H_θ → Hit(θ)`. -/
def firstHitSection (θ : X ⟶ streams.{u, v} p) : hitSupport θ ⟶ hitAssembly θ where
  toFun x := ⟨(x.val, ULift.up (Nat.find x.property)),
    Nat.find_spec (p := fun n => streamBits p (θ x.val) n = true) x.property⟩
  tracked := by
    obtain ⟨t, htB, ht⟩ := stream_family_name θ
    refine ⟨firstHitSectionCode p t, firstHitSectionCode_mem htB, ?_⟩
    rintro a x ha
    obtain ⟨c, hc, hcs⟩ := ht a x.val ha
    exact ⟨_, app_firstHitSectionCode hc hcs x.property, a, rfl, ha⟩

theorem firstHitSection_hitToSupport (θ : X ⟶ streams.{u, v} p) :
    firstHitSection θ ≫ hitToSupport θ = 𝟙 _ := Assembly.Hom.ext fun _ => rfl

/-- **Lemma 4.12**: the subobject classified by `e θ` is the hit support of `θ` with the inherited
names. The manuscript states it for a partitioned assembly. The proof works for any assembly. -/
theorem streamClassifier_eq_hitSupport (θ : X ⟶ streams.{u, v} p) :
    streamClassifier θ = Subobject.mk (Assembly.quotientMap (hitSupportInclusion θ)) := by
  have hs : Assembly.quotientMap (firstHitSection θ) ≫ Assembly.quotientMap (hitToSupport θ) =
      𝟙 (Assembly.quotientObject (hitSupport θ)) :=
    (Assembly.embedding.map_comp _ _).symm.trans
      ((congrArg Assembly.embedding.map (firstHitSection_hitToSupport θ)).trans
        (Assembly.embedding.map_id _))
  have : IsSplitEpi (Assembly.quotientMap (hitToSupport θ)) := IsSplitEpi.mk' ⟨_, hs⟩
  rw [← hitProj_image, ← hitToSupport_inclusion,
    show Assembly.quotientMap (hitToSupport θ ≫ hitSupportInclusion θ) =
      Assembly.quotientMap (hitToSupport θ) ≫ Assembly.quotientMap (hitSupportInclusion θ) from
      Assembly.embedding.map_comp _ _]
  exact imageSubobject_strongEpi_comp _ _

end EffectiveDomainTheory.Relative
