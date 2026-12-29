import EffectiveDomainTheory.PartialFunctions.CountableIdeals
import EffectiveDomainTheory.DomainTheory.SemidecidableBases

/-!
# The countable-ideal completion is a domain (§35.2, for Proposition 35.9)

Let the model principles hold and let `B` be a poset with a least element, a regular-epimorphic
enumeration `N ↠ B` and decidable order. Then `JΣ B`, which is `ω Idl(B)` by Lemma 35.7, is a domain
in the sense of §35.2 (`ModelPrinciples.isDomain_admitted`, after Bauer's Proposition 3.1):

* suprema of increasing sequences are the suprema in the free algebra `JΣ B`, and membership in the
  supremum is membership in some term (`IdealSubmonad.mem_chainSup`);
* the ideal `↓⊥` is least;
* the principal ideals form a countable base with decidable order. The increasing sequence of basic
  elements with supremum `I` is the cofinal chain of Lemma 35.8;
* principal ideals are compact.

Being a domain is invariant under isomorphism of Ω-categories (`IsDomain.of_iso`).
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality IndexedLogic InternalLogic FunctionValue

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}
variable {K S T X Y Γ Δ : C}

namespace NumeralObject

variable {𝒩 : NumeralObject C} {P Q : OmegaCat ρ}

omit [MonoidalClosed C] in
/-- A compact family stays compact when its parameters are substituted. -/
theorem IsCompact.precomp {b : Γ ⟶ P.carrier} (h : 𝒩.IsCompact P b) (f : Δ ⟶ Γ) :
    𝒩.IsCompact P (f ≫ b) := fun T e a s ha hs hr => by
  have k := h (e ≫ f) a s ha hs (by rwa [Category.assoc])
  simpa only [Category.assoc] using k

/-! ## Transport along isomorphisms -/

omit [MonoidalClosed C] in
private theorem hom_inv (θ : P ≅ Q) : θ.hom.arrow ≫ θ.inv.arrow = 𝟙 _ := by
  rw [← OmegaFunctor.arrow_comp, θ.hom_inv_id, OmegaFunctor.arrow_id]

omit [MonoidalClosed C] in
private theorem inv_hom (θ : P ≅ Q) : θ.inv.arrow ≫ θ.hom.arrow = 𝟙 _ := by
  rw [← OmegaFunctor.arrow_comp, θ.inv_hom_id, OmegaFunctor.arrow_id]

omit [MonoidalClosed C] in
/-- An isomorphism of Ω-categories preserves the suprema of sequences. -/
theorem IsChainSup.iso (θ : P ≅ Q) {a : 𝒩.N ⊗ Γ ⟶ P.carrier} {s : Γ ⟶ P.carrier}
    (h : 𝒩.IsChainSup P a s) : 𝒩.IsChainSup Q (a ≫ θ.hom.arrow) (s ≫ θ.hom.arrow) :=
  fun T γ z => by
    have k := h γ (z ≫ θ.inv.arrow)
    rw [OmegaCat.relates_iso θ]
    simp only [OmegaCat.relates_iso θ, Category.assoc, hom_inv, Category.comp_id]
    exact k

omit [MonoidalClosed C] in
theorem IsOmegaCpo.of_iso (h : 𝒩.IsOmegaCpo P) (θ : P ≅ Q) : 𝒩.IsOmegaCpo Q where
  separated T x y hxy hyx := by
    have k := h.separated (θ.inv.map_rel hxy) (θ.inv.map_rel hyx)
    have k := congrArg (· ≫ θ.hom.arrow) k
    simpa only [Category.assoc, inv_hom, Category.comp_id] using k
  exists_sup Γ a ha := by
    obtain ⟨s, hs⟩ := h.exists_sup (a ≫ θ.inv.arrow) (ha.map θ.inv)
    refine ⟨s ≫ θ.hom.arrow, ?_⟩
    have k := hs.iso θ
    simpa only [Category.assoc, inv_hom, Category.comp_id] using k

omit [MonoidalClosed C] in
theorem IsPointed.of_iso (h : IsPointed P) (θ : P ≅ Q) : IsPointed Q := by
  obtain ⟨b, hb⟩ := h
  refine ⟨b ≫ θ.hom.arrow, fun T x => ?_⟩
  have k := θ.hom.map_rel (hb (x ≫ θ.inv.arrow))
  simpa only [Category.assoc, inv_hom, Category.comp_id] using k

omit [MonoidalClosed C] in
theorem IsCompact.iso {b : Γ ⟶ P.carrier} (h : 𝒩.IsCompact P b) (θ : P ≅ Q) :
    𝒩.IsCompact Q (b ≫ θ.hom.arrow) := fun T e a s ha hs hr => by
  have k := h e (a ≫ θ.inv.arrow) (s ≫ θ.inv.arrow) (ha.map θ.inv) (hs.iso θ.symm) (by
    have k := θ.inv.map_rel hr
    simpa only [Category.assoc, hom_inv, Category.comp_id] using k)
  refine k.map fun S d ⟨n, hn⟩ => ⟨n, ?_⟩
  have k := θ.hom.map_rel hn
  simpa only [Category.assoc, inv_hom, Category.comp_id] using k

variable [HasFiniteCoproducts C]

omit [MonoidalClosed C] in
/-- The image of a countable object is countable. -/
theorem IsCountable.image (h : 𝒩.IsCountable X) (f : X ⟶ Y) [IsRegularEpi f] :
    𝒩.IsCountable Y := by
  obtain ⟨S, q, hq, e, he⟩ := h
  refine ⟨S, q, hq, e ≫ coprod.map (𝟙 _) f, fun T y s => ?_⟩
  simp only [holds_pull, holds_top, true_iff]
  refine ((isRegularEpi_iff_locally f).mp inferInstance y).bind fun V d ⟨x, hx⟩ => ?_
  refine ((he x (d ≫ s)).mp (by rw [holds_pull]; exact holds_top _)).map
    fun W w ⟨n, hn⟩ => ⟨n, ?_⟩
  rw [Category.assoc w d s, ← Category.assoc (lift n _), hn, Category.assoc, coprod.inr_map,
    Category.assoc, Category.assoc, reassoc_of% hx, Category.assoc w d]

/-- A countable base can be given by a monomorphism. -/
theorem isCountableBase_mk (j : K ⟶ P.carrier) [Mono j] (hc : 𝒩.IsCountable K)
    (hd : Truth.IsDecidable ρ (P.induced j).matrix)
    (hg : ∀ ⦃Γ : C⦄ (x : Γ ⟶ P.carrier), Locally Γ (fun S e => ∃ b : 𝒩.N ⊗ S ⟶ K,
      𝒩.IsIncreasing P (b ≫ j) ∧ 𝒩.IsChainSup P (b ≫ j) (e ≫ x))) :
    𝒩.IsCountableBase P (Subobject.mk j) where
  countable := hc.image (Subobject.underlyingIso j).inv
  decidable := (hd.pull (lift (fst _ _ ≫ (Subobject.underlyingIso j).hom)
    (snd _ _ ≫ (Subobject.underlyingIso j).hom))).of_eq (Matrix.eq_of_pairs fun T x y => by
      rw [holds_pull, comp_lift, lift_fst_assoc, lift_snd_assoc]
      refine (OmegaCat.induced_relates P j _ _).trans ?_
      refine Iff.trans ?_ (OmegaCat.induced_relates P (Subobject.mk j).arrow x y).symm
      rw [Category.assoc, Category.assoc, Subobject.underlyingIso_hom_comp_eq_mk])
  generates Γ x := (hg x).map fun S e ⟨b, hb, hs⟩ =>
    ⟨b ≫ (Subobject.underlyingIso j).inv, by
      simpa only [Category.assoc, Subobject.underlyingIso_arrow] using And.intro hb hs⟩

/-- A domain from a monomorphism onto a countable base of compact elements. -/
theorem isDomain_of_base (hP : 𝒩.IsOmegaCpo P) (hb : IsPointed P) (j : K ⟶ P.carrier) [Mono j]
    (hc : 𝒩.IsCountable K) (hd : Truth.IsDecidable ρ (P.induced j).matrix)
    (hg : ∀ ⦃Γ : C⦄ (x : Γ ⟶ P.carrier), Locally Γ (fun S e => ∃ b : 𝒩.N ⊗ S ⟶ K,
      𝒩.IsIncreasing P (b ≫ j) ∧ 𝒩.IsChainSup P (b ≫ j) (e ≫ x)))
    (hk : 𝒩.IsCompact P j) : 𝒩.IsDomain P where
  cpo := hP
  pointed := hb
  base := ⟨Subobject.mk j, isCountableBase_mk j hc hd hg, by
    rw [← Subobject.underlyingIso_hom_comp_eq_mk]
    exact hk.precomp _⟩

/-- **Being a domain is invariant under isomorphism.** -/
theorem IsDomain.of_iso (h : 𝒩.IsDomain P) (θ : P ≅ Q) : 𝒩.IsDomain Q := by
  obtain ⟨B, hB, hk⟩ := h.base
  have hm : Mono (B.arrow ≫ θ.hom.arrow) := inferInstance
  refine isDomain_of_base (h.cpo.of_iso θ) (h.pointed.of_iso θ) (B.arrow ≫ θ.hom.arrow)
    hB.countable (hB.decidable.of_eq (Matrix.eq_of_pairs fun T x y => ?_)) (fun Γ x => ?_)
    (hk.iso θ)
  · refine (OmegaCat.induced_relates P B.arrow x y).trans ?_
    refine Iff.trans ?_ (OmegaCat.induced_relates Q (B.arrow ≫ θ.hom.arrow) x y).symm
    rw [OmegaCat.relates_iso θ]
    simp only [Category.assoc, hom_inv, Category.comp_id]
  · refine (hB.generates (x ≫ θ.inv.arrow)).map fun S e ⟨b, hb, hs⟩ => ⟨b, ?_, ?_⟩
    · simpa only [Category.assoc] using hb.map θ.hom
    · have k := hs.iso θ
      simpa only [Category.assoc, inv_hom, Category.comp_id] using k

end NumeralObject

/-! ## Suprema of sequences of admitted ideals -/

namespace Admitted

open NumeralObject

variable {𝒩 : NumeralObject C} {P : OmegaCat ρ}

/-- **The supremum of an increasing sequence of admitted ideals is their union.** -/
theorem mem_chainSup (hN : Overt ρ σ 𝒩.N) {a : 𝒩.N ⊗ Γ ⟶ ((submonad ρ σ).obj P).carrier}
    (ha : 𝒩.IsIncreasing ((submonad ρ σ).obj P) a) {s : Γ ⟶ ((submonad ρ σ).obj P).carrier}
    (hs : 𝒩.IsChainSup ((submonad ρ σ).obj P) a s) (p : T ⟶ P.carrier) (γ : T ⟶ Γ) :
    (submonad ρ σ).Mem P p (γ ≫ s) ↔ Locally T (fun S e => ∃ n : S ⟶ 𝒩.N,
      (submonad ρ σ).Mem P (e ≫ p) (lift n (e ≫ γ) ≫ a)) := by
  let A : (submonad ρ σ).Algebra := (submonad ρ σ).monad.free.obj P
  have ha' : 𝒩.IsIncreasing A.A a := ha
  have e : s = admittedChain hN ha' ≫ ((submonad ρ σ).mult P).arrow :=
    IsChainSup.unique ((submonad ρ σ).separated P) hs (algebraSup_isChainSup (A := A) hN ha')
  rw [e, ← Category.assoc, IdealSubmonad.mem_mult]
  constructor
  · refine fun h => h.bind fun S d ⟨I, hI, hp⟩ => ?_
    rw [← Category.assoc] at hI
    refine ((mem_admittedChain hN ha' I (d ≫ γ)).mp hI).map fun V v ⟨n, hn⟩ => ⟨n, ?_⟩
    have k := (submonad ρ σ).mem_mono hn ((submonad ρ σ).mem_reindex hp v)
    simpa only [Category.assoc] using k
  · refine fun h => h.map fun S d ⟨n, hn⟩ => ⟨lift n (d ≫ γ) ≫ a, ?_, hn⟩
    rw [← Category.assoc]
    refine (mem_admittedChain hN ha' _ (d ≫ γ)).mpr (Locally.here ⟨n, ?_⟩)
    rw [Category.id_comp, Category.id_comp]
    exact A.A.refl _

/-- Principal ideals are compact: `↓b ⊆ ⋃ₙ Iₙ` says `b ∈ Iₙ` for some `n`. -/
theorem isCompact_unit (hN : Overt ρ σ 𝒩.N) (P : OmegaCat ρ) :
    𝒩.IsCompact ((submonad ρ σ).obj P) ((submonad ρ σ).unit P).arrow :=
  fun T e a s ha hs hr => by
    rw [IdealSubmonad.unit_relates, ← Category.id_comp s, mem_chainSup hN ha hs] at hr
    refine hr.map fun S d ⟨n, hn⟩ => ⟨n, ?_⟩
    rw [Category.comp_id] at hn
    rw [← Category.assoc, IdealSubmonad.unit_relates]
    exact hn

/-- `JΣ P` has the suprema of increasing sequences, for overt `N`. -/
theorem isOmegaCpo (hN : Overt ρ σ 𝒩.N) (P : OmegaCat ρ) :
    𝒩.IsOmegaCpo ((submonad ρ σ).obj P) where
  separated := (submonad ρ σ).separated P
  exists_sup _ _ ha :=
    ⟨_, algebraSup_isChainSup (A := (submonad ρ σ).monad.free.obj P) hN ha⟩

/-- `JΣ P` has a least element if `P` has one. -/
theorem isPointed (hb : IsPointed P) : IsPointed ((submonad ρ σ).obj P) := by
  obtain ⟨b, hb⟩ := hb
  refine ⟨b ≫ ((submonad ρ σ).unit P).arrow, fun T I => ?_⟩
  rw [← Category.assoc, IdealSubmonad.unit_relates]
  obtain ⟨S, e, he, p, hp⟩ := Ideal.inhabited P (I ≫ ((submonad ρ σ).locus P).arrow)
  refine (submonad ρ σ).mem_reflect e ?_
  rw [← Category.assoc, comp_toUnit]
  refine (submonad ρ σ).lower (hb p) ?_
  simpa only [IdealSubmonad.Mem, Category.assoc] using hp

end Admitted

/-! ## Bauer's construction -/

namespace ModelPrinciples

open NumeralObject

variable {𝒩 : NumeralObject C} (hM : ModelPrinciples ρ σ 𝒩) [HasFiniteCoproducts C]
include hM

variable {P : OmegaCat ρ} (ν : 𝒩.N ⟶ P.carrier) [IsRegularEpi ν]
include ν

/-- **Every admitted ideal is, locally, the supremum of an increasing sequence of principal
ideals**, by Lemmas 35.7 and 35.8. -/
theorem exists_principal_chain (hle : Truth.IsDecidable ρ P.matrix)
    (heq : Truth.IsDecidable ρ (graph (𝟙 P.carrier)))
    (I : Γ ⟶ ((Admitted.submonad ρ σ).obj P).carrier) :
    Locally Γ (fun S e => ∃ a : 𝒩.N ⊗ S ⟶ P.carrier, 𝒩.IsIncreasing P a ∧
      (∀ ⦃T : C⦄ (b : T ⟶ P.carrier) (t : T ⟶ S),
        (Admitted.submonad ρ σ).Mem P b (t ≫ e ≫ I) ↔ Locally T (fun V v =>
          ∃ n : V ⟶ 𝒩.N, P.relates (v ≫ b) (lift n (v ≫ t) ≫ a))) ∧
      𝒩.IsChainSup ((Admitted.submonad ρ σ).obj P)
        (a ≫ ((Admitted.submonad ρ σ).unit P).arrow) (e ≫ I)) := by
  have hI : (𝒩.countableIdeals P).Factors (I ≫ (Admitted.locus σ P).arrow) :=
    (hM.factors_locus_iff_countable ν hle heq _).mp (Subobject.factors_comp_arrow I)
  refine (exists_cofinalChain hle hI).map fun S e ⟨a, ha, hmem, hs⟩ =>
    ⟨a, ha, fun T b t => ?_, fun T γ J => ?_⟩
  · rw [← hmem b t]
    simp only [IdealSubmonad.Mem, Category.assoc]
    rfl
  · have hu : ((Admitted.submonad ρ σ).unit P).arrow ≫ ((Admitted.submonad ρ σ).locus P).arrow =
        (Ideal.yoneda P).arrow := congrArg OmegaFunctor.arrow ((Admitted.submonad ρ σ).unit_incl P)
    have k := hs γ (J ≫ ((Admitted.submonad ρ σ).locus P).arrow)
    rw [← hu] at k
    refine (OmegaCat.induced_relates ..).trans ?_
    refine Iff.trans ?_ (k.trans ?_)
    · simp only [Category.assoc]
      rfl
    · refine forall_congr' fun V => forall_congr' fun v => forall_congr' fun n => ?_
      refine Iff.trans ?_ (OmegaCat.induced_relates ..).symm
      simp only [Category.assoc]

/-- **`JΣ B` is a domain** (after Bauer, Proposition 3.1), for a pointed poset `B` with an
enumeration `N ↠ B` and decidable order. Its principal ideals are a countable base of compact
elements. -/
theorem isDomain_admitted (sep : P.IsSeparated) (hle : Truth.IsDecidable ρ P.matrix)
    (hb : IsPointed P) : 𝒩.IsDomain ((Admitted.submonad ρ σ).obj P) := by
  have hj : Mono ((Admitted.submonad ρ σ).unit P).arrow := ⟨fun {Z} x y h => by
    have h₁ := ((Admitted.submonad ρ σ).unit_fullyFaithful P x y).mp
      (h ▸ ((Admitted.submonad ρ σ).obj P).refl _)
    have h₂ := ((Admitted.submonad ρ σ).unit_fullyFaithful P y x).mp
      (h ▸ ((Admitted.submonad ρ σ).obj P).refl _)
    exact sep h₁ h₂⟩
  have := (FiniteSums.coprod_isDisjointUnion ρ (𝟙_ C) P.carrier).mono_right
  refine isDomain_of_base (Admitted.isOmegaCpo hM.overt P) (Admitted.isPointed hb)
    ((Admitted.submonad ρ σ).unit P).arrow (isCountable_of_cover ν)
    (hle.of_eq (Matrix.eq_of_pairs fun T x y => ?_)) (fun Γ I => ?_)
    (Admitted.isCompact_unit hM.overt P)
  · exact ((Admitted.submonad ρ σ).unit_fullyFaithful P x y).symm.trans
      (OmegaCat.induced_relates ..).symm
  · exact (hM.exists_principal_chain ν hle (isDecidable_graph_of_order sep hle) I).map
      fun S e ⟨a, ha, _, hs⟩ => ⟨a, ha.map _, hs⟩

/-- The countable-ideal completion `ω Idl(B)` is a domain. -/
theorem isDomain_countableCompletion (sep : P.IsSeparated) (hle : Truth.IsDecidable ρ P.matrix)
    (hb : IsPointed P) : 𝒩.IsDomain (𝒩.countableCompletion P) :=
  (hM.isDomain_admitted ν sep hle hb).of_iso
    (hM.countableIso ν hle (isDecidable_graph_of_order sep hle))

end ModelPrinciples

end EffectiveDomainTheory
