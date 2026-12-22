import EffectiveDomainTheory.FiniteGraphs
import EffectiveDomainTheory.FiniteInformation

/-!
# The typed function object (§30, Proposition 30.1 and formula (30.3))

Let `N` be a natural numbers object (`NumeralObject`) and `G` the object of finite partial graphs
from `N` to `N` (`FiniteGraph.obj`), a positive basis when `N` is overt
(`FiniteGraph.isPositiveBasis`).

* **(30.1).** `F = Idl(G)` with `O_F = {U ∈ Sc(F) | U(↓g) ∈ Σ uniformly in g}` is the observed
  rounded completion of the algebraic presentation `(G, y_G)` (`FunctionObject.pres`,
  `FunctionObject.observed`). It is searchable (`FunctionObject.isSearchable`).
* **The graph of an ideal.** `R_I(n, m) ⇔ ∃g ∈ I. (n, m) ∈ g` (`FunctionObject.graph`,
  `FunctionObject.mem_graph`). Directedness of `I` makes `R_I` functional
  (`FunctionObject.graph_functional`): two witnesses lie in a common graph of `I`.
* **Proposition 30.1, first part.** `I ↦ R_I` is an isomorphism of Ω-categories from the
  underlying dcpo of `F` onto the Ω-partial maps `N ⇀ N` ordered by graph inclusion
  (`FunctionObject.partialMaps`, `FunctionObject.graphIso`). Its inverse sends a partial graph `R`
  to its finite subgraphs (`FunctionObject.subgraphs`, `FunctionObject.mem_subgraphs`): these
  form an ideal, with the empty graph for inhabitedness and compatible union for directedness.
  Conversely finitely many witnesses in `I` are bounded by one member
  (`FinitePower.exists_bound`), so a finite subgraph of `R_I` belongs to `I`
  (`FunctionObject.mem_iff_le_graph`). Directed unions become graph unions
  (`FunctionObject.mem_graph_sup`).
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality IndexedLogic InternalLogic

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}
variable {Γ S T X Y : C}

omit [Regular C] [CartesianMonoidalCategory C] [MonoidalClosed C] in
/-- Equality of arrows descends along a covering. -/
theorem eq_of_locally {f g : T ⟶ Y} (h : Locally T (fun _ d => d ≫ f = d ≫ g)) : f = g := by
  obtain ⟨S, d, hd, h⟩ := h
  have := hd
  exact (cancel_epi d).mp h

/-! ## Finitely many witnesses in an ideal -/

namespace FinitePower

variable (𝒩 : NumeralObject C) {P : OmegaCat ρ}

/-- `∃a ∈ I. φ(c, a)`, in the variables `(c, I)`. -/
private abbrev someMember (P : OmegaCat ρ) (φ : Subobject (Y ⊗ P.carrier)) :
    Subobject (Y ⊗ (Ideal.obj P).carrier) :=
  existsOn P.carrier (pull (lift (fst _ _) (snd _ _ ≫ snd _ _)) (Ideal.family P) ⊓
    pull (lift (snd _ _ ≫ fst _ _) (fst _ _)) φ)

private theorem holds_someMember (φ : Subobject (Y ⊗ P.carrier)) (c : T ⟶ Y)
    (I : T ⟶ (Ideal.obj P).carrier) :
    (someMember P φ).Factors (lift c I) ↔ Locally T (fun S e => ∃ a : S ⟶ P.carrier,
      Ideal.Mem P a (e ≫ I) ∧ φ.Factors (lift (e ≫ c) a)) := by
  rw [holds_existsOn]
  simp only [holds_inf, holds_pull, comp_lift, lift_fst, lift_snd, lift_snd_assoc]

/-- **Finitely many witnesses are bounded by one member.** Let `K(x, a)` be upward closed in
`a`. If every member `x` of a finite subset `A` has a witness `a ∈ I` with `K(x, a)`, then a
single member of the ideal `I` witnesses all of them. -/
theorem exists_bound (K : Subobject (X ⊗ P.carrier))
    (hK : ∀ ⦃T : C⦄ (x : T ⟶ X) {a b : T ⟶ P.carrier}, P.relates a b →
      K.Factors (lift x a) → K.Factors (lift x b))
    {A : T ⟶ Power (Ω := Ω) X} (hA : (finite ρ X 𝒩).Factors A) (I : T ⟶ (Ideal.obj P).carrier)
    (h : ∀ ⦃S : C⦄ (e : S ⟶ T) (x : S ⟶ X), Mem ρ x (e ≫ A) →
      Locally S (fun S' d => ∃ a : S' ⟶ P.carrier, Ideal.Mem P a (d ≫ e ≫ I) ∧
        K.Factors (lift (d ≫ x) a))) :
    Locally T (fun S e => ∃ a : S ⟶ P.carrier, Ideal.Mem P a (e ≫ I) ∧
      (forallMem ρ K).Factors (lift (e ≫ A) a)) := by
  let R : Subobject (Power (Ω := Ω) X ⊗ (Ideal.obj P).carrier) :=
    implies ρ (forallMem ρ (someMember P K)) (someMember P (forallMem ρ K))
  have hR : ∀ {T : C} (A : T ⟶ Power (Ω := Ω) X) (I : T ⟶ (Ideal.obj P).carrier),
      R.Factors (lift A I) ↔ ∀ ⦃S : C⦄ (e : S ⟶ T),
        (forallMem ρ (someMember P K)).Factors (lift (e ≫ A) (e ≫ I)) →
          (someMember P (forallMem ρ K)).Factors (lift (e ≫ A) (e ≫ I)) := by
    intro T A I
    simp only [R, holds_implies, comp_lift]
  -- Upward closure of `∀x ∈ A. K(x, a)` in `a`.
  have hKall : ∀ ⦃T : C⦄ (A : T ⟶ Power (Ω := Ω) X) {a b : T ⟶ P.carrier}, P.relates a b →
      (forallMem ρ K).Factors (lift A a) → (forallMem ρ K).Factors (lift A b) :=
    fun T A a b hab ha => (holds_forallMem K A b).mpr fun S e x hx =>
      hK x (P.reindex e hab) ((holds_forallMem K A a).mp ha e x hx)
  have key := induction 𝒩 R
    (fun T I => (hR _ _).mpr fun S e _ => by
      rw [holds_someMember]
      refine (Ideal.inhabited P (e ≫ I)).map fun S' d ⟨a, ha⟩ => ⟨a, ha, ?_⟩
      have k := forallMem_empty (ρ := ρ) K a
      simpa only [← Category.assoc, comp_toUnit] using k)
    (fun T A x I _ hRA => (hR _ _).mpr fun S e hall => by
      have ee : e ≫ lift A x ≫ adjoin ρ X = lift (e ≫ A) (e ≫ x) ≫ adjoin ρ X := by
        rw [comp_lift_assoc]
      rw [ee, forallMem_adjoin_iff] at hall
      obtain ⟨hA', hx'⟩ := hall
      have ha := (hR A I).mp hRA e hA'
      rw [ee, holds_someMember]
      rw [holds_someMember] at ha
      refine ha.bind fun S₁ d₁ ⟨a, ha, haK⟩ => ?_
      have hx₁ := holds_precomp hx' d₁
      rw [comp_lift, holds_someMember] at hx₁
      refine hx₁.bind fun S₂ d₂ ⟨b, hb, hbK⟩ => ?_
      have ha₂ := Ideal.mem_reindex P ha d₂
      refine (Ideal.directed P ha₂ hb).map fun S₃ d₃ ⟨c, hc, hac, hbc⟩ => ⟨c, ?_, ?_⟩
      · simpa only [Category.assoc] using hc
      · have haK₃ : (forallMem ρ K).Factors (lift (d₃ ≫ d₂ ≫ d₁ ≫ e ≫ A) (d₃ ≫ d₂ ≫ a)) := by
          simpa only [comp_lift, Category.assoc] using holds_precomp haK (d₃ ≫ d₂)
        have hAc := hKall _ hac haK₃
        have hbK₃ : K.Factors (lift (d₃ ≫ d₂ ≫ d₁ ≫ e ≫ x) (d₃ ≫ b)) := by
          simpa only [comp_lift, Category.assoc] using holds_precomp hbK d₃
        have hxc := hK _ hbc hbK₃
        have goal : ∀ f : S₃ ⟶ S, f = d₃ ≫ d₂ ≫ d₁ →
            (forallMem ρ K).Factors (lift (f ≫ lift (e ≫ A) (e ≫ x) ≫ adjoin ρ X) c) := by
          rintro f rfl
          rw [comp_lift_assoc, forallMem_adjoin_iff]
          exact ⟨by simpa only [Category.assoc] using hAc,
            by simpa only [Category.assoc] using hxc⟩
        exact goal _ (by simp only [Category.assoc]))
    hA I
  have hall : (forallMem ρ (someMember P K)).Factors (lift (𝟙 T ≫ A) (𝟙 T ≫ I)) := by
    rw [Category.id_comp, Category.id_comp]
    exact (holds_forallMem _ A I).mpr fun S e x hx => (holds_someMember K x (e ≫ I)).mpr
      (by simpa only [Category.assoc] using h e x hx)
  have k := (hR A I).mp key (𝟙 T) hall
  rw [Category.id_comp, Category.id_comp, holds_someMember] at k
  exact k

end FinitePower

/-! ## Overt unions and finite meets of observations -/

namespace ObservedDcpo

/-- **Overt unions with `Σ`-weights.** For an overt `A`, a `Σ`-subfamily `F ⊆ A × Γ` and an
observation-valued family `k(a, γ)`, the union `⋃_{a | F(a, γ)} k(a, γ)` is an observation. -/
theorem obs_union_imageOver (X : ObservedDcpo ρ σ) (hD : IsDominance ρ σ) {A : C}
    (hA : Overt ρ σ A) {F : Subobject (A ⊗ Γ)} (hF : Admissible ρ σ F)
    {k : A ⊗ Γ ⟶ (Upper.obj X.dcpo.A).carrier} (hk : X.obs.Factors k) :
    X.obs.Factors (Upper.union X.dcpo.A (Family.imageOver k F)) := by
  have h := X.isObservation.union (toUnit Γ) (Family.imageOver k F) (fun T e U hU => by
      rw [holds_globalFamily]
      rw [Family.holds_imageOver] at hU
      obtain ⟨S, d, hd, a, ha, -⟩ := hU
      have := hd
      apply holds_of_cover d
      rw [← ha]
      exact holds_precomp hk _)
    ((OvertFamily.of_admissible hD hA hF).imageOver k)
  rwa [holds_globalFamily] at h

variable {P : OmegaCat ρ}

/-- `{(p, A, γ) | ∀x ∈ A. p ∈ k(x, γ)}`. -/
private def meetFamily (k : X ⊗ Γ ⟶ (Upper.obj P).carrier) :
    Subobject (P.carrier ⊗ (Power (Ω := Ω) X ⊗ Γ)) :=
  pull (lift (snd _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ snd _ _)))
    (FinitePower.forallMem ρ (pull (lift (snd _ _ ≫ fst _ _)
      (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ k)) (Upper.family P)))

private theorem holds_meetFamily (k : X ⊗ Γ ⟶ (Upper.obj P).carrier) (p : T ⟶ P.carrier)
    (A : T ⟶ Power (Ω := Ω) X) (γ : T ⟶ Γ) :
    Family.Holds (meetFamily k) p (lift A γ) ↔ ∀ ⦃S : C⦄ (e : S ⟶ T) (x : S ⟶ X),
      FinitePower.Mem ρ x (e ≫ A) → Upper.Mem P (e ≫ p) (lift x (e ≫ γ) ≫ k) := by
  rw [Family.Holds, meetFamily, holds_pull, comp_lift, lift_snd_assoc, lift_fst, comp_lift,
    lift_fst, lift_snd_assoc, lift_snd, FinitePower.holds_forallMem]
  simp only [holds_pull, comp_lift, comp_lift_assoc, lift_fst, lift_snd, lift_snd_assoc,
    Upper.Mem, Family.Holds]

variable (ρ) in
/-- `⋀_{x ∈ A} k(x, γ)`, for a code `A` of a subset of `X`. -/
def finiteMeet (k : X ⊗ Γ ⟶ (Upper.obj P).carrier) :
    Power (Ω := Ω) X ⊗ Γ ⟶ (Upper.obj P).carrier :=
  Upper.encode P (meetFamily k) (fun T j p q hpq hp => by
    rw [← lift_comp_fst_snd j, holds_meetFamily] at hp ⊢
    exact fun S e x hx => Upper.upper P (P.reindex e hpq) (hp e x hx))

theorem mem_finiteMeet (k : X ⊗ Γ ⟶ (Upper.obj P).carrier) (p : T ⟶ P.carrier)
    (A : T ⟶ Power (Ω := Ω) X) (γ : T ⟶ Γ) :
    Upper.Mem P p (lift A γ ≫ finiteMeet ρ k) ↔ ∀ ⦃S : C⦄ (e : S ⟶ T) (x : S ⟶ X),
      FinitePower.Mem ρ x (e ≫ A) → Upper.Mem P (e ≫ p) (lift x (e ≫ γ) ≫ k) := by
  rw [finiteMeet, Upper.mem_encode, holds_meetFamily]

/-- **Finite meets of observations.** For an observation-valued family `k(x, γ)` and a finite
subset `A`, the meet `⋀_{x ∈ A} k(x, γ)` is an observation, uniformly in `(A, γ)`. -/
theorem obs_finiteMeet (D : ObservedDcpo ρ σ) (𝒩 : NumeralObject C)
    {k : X ⊗ Γ ⟶ (Upper.obj D.dcpo.A).carrier} (hk : D.obs.Factors k)
    {A : T ⟶ Power (Ω := Ω) X} (hA : (FinitePower.finite ρ X 𝒩).Factors A) (γ : T ⟶ Γ) :
    D.obs.Factors (lift A γ ≫ finiteMeet ρ k) := by
  have k₀ := FinitePower.induction 𝒩 (pull (finiteMeet ρ k) D.obs)
    (fun T γ => by
      rw [holds_pull]
      have heq : lift (toUnit T ≫ FinitePower.empty ρ X) γ ≫ finiteMeet ρ k =
          toUnit T ≫ Upper.top D.dcpo.A := Upper.ext _ fun S e p => by
        rw [comp_lift_assoc, mem_finiteMeet]
        refine iff_of_true (fun S' d x hx => ?_) (by
          rw [← Category.assoc]
          exact Upper.mem_top _ _ _)
        have hx' : FinitePower.Mem ρ x ((d ≫ e ≫ toUnit T) ≫ FinitePower.empty ρ X) := by
          simpa only [Category.assoc] using hx
        rw [FinitePower.mem_empty] at hx'
        exact hx'.factors _ _
      rw [heq]
      exact obs_top D T)
    (fun T A x γ _ hA => by
      rw [holds_pull] at hA ⊢
      have heq : lift (lift A x ≫ FinitePower.adjoin ρ X) γ ≫ finiteMeet ρ k =
          lift (lift A γ ≫ finiteMeet ρ k) (lift x γ ≫ k) ≫ Upper.meet D.dcpo.A :=
        Upper.ext _ fun S e p => by
          simp only [comp_lift_assoc, Upper.mem_meet, mem_finiteMeet]
          constructor
          · intro h
            refine ⟨fun S' d y hy => h d y (FinitePower.mem_adjoin_of_mem _ hy), ?_⟩
            have k := h (𝟙 S) (e ≫ x) (by
              simpa only [Category.id_comp] using FinitePower.mem_adjoin_self (e ≫ A) (e ≫ x))
            simpa only [Category.id_comp] using k
          · rintro ⟨h₁, h₂⟩ S' d y hy
            have := FinitePower.mem_adjoin_cases hy
              (pull (lift (d ≫ p) (lift y (d ≫ e ≫ γ) ≫ k)) (Upper.family D.dcpo.A))
              (fun S'' d' hd' => by
                rw [holds_pull, comp_lift, comp_lift_assoc]
                have k := h₁ (d' ≫ d) (d' ≫ y) (by simpa only [Category.assoc] using hd')
                simpa only [Category.assoc] using k)
              (fun S'' d' hd' => by
                rw [holds_pull, comp_lift, comp_lift_assoc, hd']
                have k := Family.reindex (d' ≫ d) h₂
                simpa only [comp_lift_assoc, Category.assoc] using k)
            simpa only [holds_pull, Category.id_comp] using this
      rw [heq]
      exact obs_meet D hA (holds_precomp hk _))
    hA γ
  rwa [holds_pull] at k₀

end ObservedDcpo

/-! ## The function object `F` -/

namespace FunctionObject

open FinitePower FiniteGraph

variable (𝒩 : NumeralObject C)

variable (ρ) in
/-- The algebraic presentation `(G, y_G)` of finite partial graphs: its completion is `Idl(G)`. -/
abbrev pres : ApproximationPresentation ρ where
  B := FiniteGraph.obj ρ 𝒩
  r := Ideal.yoneda _
  le_yoneda := le_rfl
  idempotent := Ideal.yoneda_extend _

theorem pres_eq : pres ρ 𝒩 = ApproximationPresentation.algebraic ρ (FiniteGraph.obj ρ 𝒩) := rfl

variable (ρ) in
/-- The carrier of `F`: the ideals of finite partial graphs. -/
abbrev carrier : C := (pres ρ 𝒩).rounded.carrier

/-- `(G, y_G)` is a searchable presentation when `N` is overt. -/
theorem isSearchable (hD : IsDominance ρ σ) (hbot : σ.Factors (Truth.bot ρ))
    (hN : Overt ρ σ 𝒩.N) : (pres ρ 𝒩).IsSearchable σ :=
  (ApproximationPresentation.algebraic_isSearchable_iff (σ := σ) _).mpr
    ⟨(isPositiveBasis 𝒩 hD hbot hN).overt, (isPositiveBasis 𝒩 hD hbot hN).classified⟩

variable (σ) in
/-- **The function object** (30.1): `F = Idl(G)` with the Scott opens whose traces on the
principal ideals `↓g` are `Σ`-valued, uniformly in `g`. -/
abbrev observed (hD : IsDominance ρ σ) : ObservedDcpo ρ σ where
  dcpo := (pres ρ 𝒩).completion
  obs := (pres ρ 𝒩).obs σ
  isObservation := (pres ρ 𝒩).obs_isObservation hD
  scott _ U hU := (((pres ρ 𝒩).factors_obs_iff U).mp hU).1

/-- `F` is the observed rounded completion of `(G, y_G)` (Lemma 19.7). -/
theorem observed_eq (hD : IsDominance ρ σ) : observed σ 𝒩 hD = (pres ρ 𝒩).observed hD := rfl

theorem pres_locus : (pres ρ 𝒩).locus = ⊤ :=
  ApproximationPresentation.algebraic_locus (FiniteGraph.obj ρ 𝒩)

theorem factors_locus (I : T ⟶ (Ideal.obj (FiniteGraph.obj ρ 𝒩)).carrier) :
    (pres ρ 𝒩).locus.Factors I := by
  rw [pres_locus]
  exact holds_top I

/-! ### The graph of an ideal -/

variable (ρ) in
/-- `R_I(p) ⇔ ∃g ∈ I. p ∈ g`, in the variables `(p, I)`. -/
def graphFamily : Subobject ((𝒩.N ⊗ 𝒩.N) ⊗ carrier ρ 𝒩) :=
  existsOn (FiniteGraph.obj ρ 𝒩).carrier
    (pull (lift (fst _ _) (snd _ _ ≫ snd _ _ ≫ (pres ρ 𝒩).locus.arrow))
        (Ideal.family (pres ρ 𝒩).B) ⊓
      pull (lift (snd _ _ ≫ fst _ _) (fst _ _ ≫ FiniteGraph.code ρ 𝒩)) (Family.universal ρ _))

theorem holds_graphFamily (p : T ⟶ 𝒩.N ⊗ 𝒩.N) (I : T ⟶ carrier ρ 𝒩) :
    Family.Holds (graphFamily ρ 𝒩) p I ↔ Locally T (fun S e =>
      ∃ g : S ⟶ (FiniteGraph.obj ρ 𝒩).carrier, (pres ρ 𝒩).Mem g (e ≫ I) ∧
        Mem ρ (e ≫ p) (g ≫ FiniteGraph.code ρ 𝒩)) := by
  rw [Family.Holds, graphFamily, holds_existsOn]
  simp only [holds_inf, holds_pull, comp_lift, lift_fst, lift_snd_assoc,
    lift_fst_assoc, ApproximationPresentation.Mem, Ideal.Mem, Mem, Family.Holds, Category.assoc]

variable (ρ) in
/-- The graph `R_I = ⋃ I` of an ideal of finite partial graphs. -/
def graph : carrier ρ 𝒩 ⟶ Power (Ω := Ω) (𝒩.N ⊗ 𝒩.N) := classify ρ (graphFamily ρ 𝒩)

theorem mem_graph (p : T ⟶ 𝒩.N ⊗ 𝒩.N) (I : T ⟶ carrier ρ 𝒩) :
    Mem ρ p (I ≫ graph ρ 𝒩) ↔ Locally T (fun S e =>
      ∃ g : S ⟶ (FiniteGraph.obj ρ 𝒩).carrier, (pres ρ 𝒩).Mem g (e ≫ I) ∧
        Mem ρ (e ≫ p) (g ≫ FiniteGraph.code ρ 𝒩)) := by
  rw [graph, mem_classify, holds_graphFamily]

/-- Every member of `I` is a subgraph of `R_I`. -/
theorem mem_graph_of_mem {g : T ⟶ (FiniteGraph.obj ρ 𝒩).carrier} {I : T ⟶ carrier ρ 𝒩}
    (hg : (pres ρ 𝒩).Mem g I) {p : T ⟶ 𝒩.N ⊗ 𝒩.N} (hp : Mem ρ p (g ≫ FiniteGraph.code ρ 𝒩)) :
    Mem ρ p (I ≫ graph ρ 𝒩) :=
  (mem_graph 𝒩 p I).mpr (Locally.here ⟨g, by rwa [Category.id_comp], by rwa [Category.id_comp]⟩)

/-- **Directedness of `I` implies functionality of `R_I`**: two witnesses lie in a common
graph of `I`, which cannot give different values at the same input. -/
theorem graph_functional (I : T ⟶ carrier ρ 𝒩) : IsFunctional ρ 𝒩 (I ≫ graph ρ 𝒩) := by
  intro S e p q hp hq hpq
  rw [← Category.assoc, mem_graph] at hp
  apply eq_of_locally
  refine hp.bind fun S₁ d₁ ⟨g, hg, hpg⟩ => ?_
  have hq₁ := Mem.reindex hq d₁
  rw [← Category.assoc, ← Category.assoc, mem_graph] at hq₁
  refine hq₁.bind fun S₂ d₂ ⟨g', hg', hqg'⟩ => ?_
  have hg₂ : Ideal.Mem (pres ρ 𝒩).B (d₂ ≫ g) ((d₂ ≫ d₁ ≫ e ≫ I) ≫ (pres ρ 𝒩).locus.arrow) := by
    simpa only [ApproximationPresentation.Mem, Category.assoc] using
      ApproximationPresentation.Mem.reindex hg d₂
  have hg'' : Ideal.Mem (pres ρ 𝒩).B g' ((d₂ ≫ d₁ ≫ e ≫ I) ≫ (pres ρ 𝒩).locus.arrow) := by
    simpa only [ApproximationPresentation.Mem, Category.assoc] using hg'
  refine (Ideal.directed _ hg₂ hg'').map fun S₃ d₃ ⟨c, _, hgc, hg'c⟩ => ?_
  have hpc := (relates_iff 𝒩 _ _).mp hgc (𝟙 S₃) (d₃ ≫ d₂ ≫ d₁ ≫ p) (by
    simpa only [Category.id_comp, Category.assoc] using (hpg.reindex (d₃ ≫ d₂)))
  have hqc := (relates_iff 𝒩 _ _).mp hg'c (𝟙 S₃) (d₃ ≫ d₂ ≫ d₁ ≫ q) (by
    simpa only [Category.id_comp, Category.assoc] using (hqg'.reindex d₃))
  have k := code_functional 𝒩 c (𝟙 S₃) _ _ (by simpa only [Category.id_comp] using hpc)
    (by simpa only [Category.id_comp] using hqc) (by simp only [Category.assoc, hpq])
  simpa only [Category.assoc] using k

/-! ### Proposition 30.1: partial maps -/

variable (ρ) in
/-- **The Ω-partial maps `N ⇀ N`**, as functional relations ordered by graph inclusion. -/
abbrev partialMaps : OmegaCat ρ :=
  Family.inclusionCategory ρ (Family.restrict ρ (functionalLocus ρ 𝒩))

theorem holds_restrict (p : T ⟶ 𝒩.N ⊗ 𝒩.N) (R : T ⟶ (functionalLocus ρ 𝒩 : C)) :
    Family.Holds (Family.restrict ρ (functionalLocus ρ 𝒩)) p R ↔
      Mem ρ p (R ≫ (functionalLocus ρ 𝒩).arrow) := by
  rw [Family.restrict, Family.holds_changeParam]

theorem partialMaps_relates (R R' : T ⟶ (partialMaps ρ 𝒩).carrier) :
    (partialMaps ρ 𝒩).relates R R' ↔ ∀ ⦃S : C⦄ (e : S ⟶ T) (p : S ⟶ 𝒩.N ⊗ 𝒩.N),
      Mem ρ p (e ≫ R ≫ (functionalLocus ρ 𝒩).arrow) →
        Mem ρ p (e ≫ R' ≫ (functionalLocus ρ 𝒩).arrow) := by
  rw [Family.inclusion_relates]
  simp only [holds_restrict, Category.assoc]

theorem partialMaps_ext {R R' : T ⟶ (partialMaps ρ 𝒩).carrier}
    (h : ∀ ⦃S : C⦄ (e : S ⟶ T) (p : S ⟶ 𝒩.N ⊗ 𝒩.N),
      Mem ρ p (e ≫ R ≫ (functionalLocus ρ 𝒩).arrow) ↔
        Mem ρ p (e ≫ R' ≫ (functionalLocus ρ 𝒩).arrow)) : R = R' :=
  (cancel_mono (functionalLocus ρ 𝒩).arrow).mp
    (FinitePower.ext fun S e p => by simpa only [Category.assoc] using h e p)

/-- `{g | g ⊆ R}`, in the variables `(g, R)`. -/
private def subFamily (ρ : SubobjectRepresentableBy Ω) (𝒩 : NumeralObject C) :
    Subobject ((FiniteGraph.obj ρ 𝒩).carrier ⊗ (functionalLocus ρ 𝒩 : C)) :=
  pull (FiniteGraph.code ρ 𝒩 ▷ _) (forallMem ρ (Family.restrict ρ (functionalLocus ρ 𝒩)))

private theorem holds_subFamily (g : T ⟶ (FiniteGraph.obj ρ 𝒩).carrier)
    (R : T ⟶ (functionalLocus ρ 𝒩 : C)) :
    Family.Holds (subFamily ρ 𝒩) g R ↔ ∀ ⦃S : C⦄ (e : S ⟶ T) (p : S ⟶ 𝒩.N ⊗ 𝒩.N),
      Mem ρ p (e ≫ g ≫ FiniteGraph.code ρ 𝒩) → Mem ρ p (e ≫ R ≫ (functionalLocus ρ 𝒩).arrow) := by
  rw [Family.Holds, subFamily, holds_pull, lift_whiskerRight, holds_forallMem]
  simp only [holds_restrict, Category.assoc]

/-- The finite subgraphs of a functional relation form an ideal. -/
private theorem subFamily_isIdeal : Ideal.IsIdeal (FiniteGraph.obj ρ 𝒩) (subFamily ρ 𝒩) where
  lower j a b hab hb := (holds_subFamily 𝒩 a j).mpr fun S e p hp =>
    (holds_subFamily 𝒩 b j).mp hb e p ((relates_iff 𝒩 a b).mp hab e p hp)
  inhabited j := Locally.here ⟨toUnit _ ≫ FiniteGraph.empty ρ 𝒩, (holds_subFamily 𝒩 _ _).mpr
    fun S e p hp => by
      have hp' : Mem ρ p ((e ≫ toUnit _) ≫ FiniteGraph.empty ρ 𝒩 ≫ FiniteGraph.code ρ 𝒩) := by
        simpa only [Category.assoc] using hp
      exact ((mem_empty_iff 𝒩 p _).mp hp').factors _ _⟩
  directed j a b ha hb := by
    have hB : IsFunctional ρ 𝒩 (j ≫ (functionalLocus ρ 𝒩).arrow) :=
      (factors_functionalLocus 𝒩 _).mp (Subobject.factors_comp_arrow j)
    let ha' := (holds_subFamily 𝒩 a j).mp ha
    let hb' := (holds_subFamily 𝒩 b j).mp hb
    refine Locally.here ⟨unionBelow 𝒩 a b hB ha' hb', ?_, ?_, ?_⟩
    · rw [Category.id_comp]
      exact (holds_subFamily 𝒩 _ j).mpr (unionBelow_le 𝒩 a b hB ha' hb')
    · rw [Category.id_comp]
      exact le_unionBelow_left 𝒩 a b hB ha' hb'
    · rw [Category.id_comp]
      exact le_unionBelow_right 𝒩 a b hB ha' hb'

variable (ρ) in
/-- **The finite subgraphs of a partial graph**, as an ideal of `G`. -/
def subgraphs : (functionalLocus ρ 𝒩 : C) ⟶ carrier ρ 𝒩 :=
  (pres ρ 𝒩).locus.factorThru
    (Ideal.encode (FiniteGraph.obj ρ 𝒩) (subFamily ρ 𝒩) (subFamily_isIdeal 𝒩))
    (factors_locus 𝒩 _)

theorem mem_subgraphs (g : T ⟶ (FiniteGraph.obj ρ 𝒩).carrier)
    (R : T ⟶ (functionalLocus ρ 𝒩 : C)) :
    (pres ρ 𝒩).Mem g (R ≫ subgraphs ρ 𝒩) ↔ ∀ ⦃S : C⦄ (e : S ⟶ T) (p : S ⟶ 𝒩.N ⊗ 𝒩.N),
      Mem ρ p (e ≫ g ≫ FiniteGraph.code ρ 𝒩) → Mem ρ p (e ≫ R ≫ (functionalLocus ρ 𝒩).arrow) := by
  change Ideal.Mem (FiniteGraph.obj ρ 𝒩) g ((R ≫ subgraphs ρ 𝒩) ≫ (pres ρ 𝒩).locus.arrow) ↔ _
  rw [subgraphs, Category.assoc, Subobject.factorThru_arrow, Ideal.mem_encode, holds_subFamily]

/-- **A finite subgraph of `R_I` belongs to `I`**: finitely many witnesses in `I` are bounded by
one member, by directedness. -/
theorem mem_iff_le_graph (g : T ⟶ (FiniteGraph.obj ρ 𝒩).carrier) (I : T ⟶ carrier ρ 𝒩) :
    (pres ρ 𝒩).Mem g I ↔ ∀ ⦃S : C⦄ (e : S ⟶ T) (p : S ⟶ 𝒩.N ⊗ 𝒩.N),
      Mem ρ p (e ≫ g ≫ FiniteGraph.code ρ 𝒩) → Mem ρ p (e ≫ I ≫ graph ρ 𝒩) := by
  constructor
  · intro hg S e p hp
    rw [← Category.assoc]
    exact mem_graph_of_mem 𝒩 (ApproximationPresentation.Mem.reindex hg e)
      (by rwa [Category.assoc])
  · intro h
    let K : Subobject ((𝒩.N ⊗ 𝒩.N) ⊗ (FiniteGraph.obj ρ 𝒩).carrier) :=
      pull ((𝒩.N ⊗ 𝒩.N) ◁ FiniteGraph.code ρ 𝒩) (Family.universal ρ _)
    have hK : ∀ {T : C} (p : T ⟶ 𝒩.N ⊗ 𝒩.N) (c : T ⟶ (FiniteGraph.obj ρ 𝒩).carrier),
        K.Factors (lift p c) ↔ Mem ρ p (c ≫ FiniteGraph.code ρ 𝒩) := by
      intro T p c
      rw [holds_pull, lift_whiskerLeft]
    have hup : ∀ ⦃T : C⦄ (p : T ⟶ 𝒩.N ⊗ 𝒩.N) {a b : T ⟶ (FiniteGraph.obj ρ 𝒩).carrier},
        (FiniteGraph.obj ρ 𝒩).relates a b → K.Factors (lift p a) → K.Factors (lift p b) := by
      intro T p a b hab ha
      have k := (relates_iff 𝒩 a b).mp hab (𝟙 T) p (by
        simpa only [Category.id_comp] using (hK p a).mp ha)
      exact (hK p b).mpr (by simpa only [Category.id_comp] using k)
    have hb := exists_bound 𝒩 K hup (code_finite 𝒩 g) (I ≫ (pres ρ 𝒩).locus.arrow)
      fun S e p hp => by
        have k := h e p hp
        rw [← Category.assoc, mem_graph] at k
        refine k.map fun S' d ⟨c, hc, hpc⟩ => ⟨c, ?_, (hK _ c).mpr hpc⟩
        simpa only [ApproximationPresentation.Mem, Category.assoc] using hc
    obtain ⟨S, d, hd, c, hc, hgc⟩ := hb
    have := hd
    apply ApproximationPresentation.Mem.reflect d
    refine Ideal.lower _ ((relates_iff 𝒩 _ _).mpr fun S' e p hp => ?_)
      (by simpa only [ApproximationPresentation.Mem, Category.assoc] using hc)
    have k := (holds_forallMem K _ c).mp hgc e p (by
      simpa only [Category.assoc] using hp)
    simpa only [Category.assoc] using (hK _ _).mp k

/-- `I ↦ R_I` as an arrow into the partial graphs. -/
def graphArrow : carrier ρ 𝒩 ⟶ (partialMaps ρ 𝒩).carrier :=
  (functionalLocus ρ 𝒩).factorThru (graph ρ 𝒩)
    ((factors_functionalLocus 𝒩 _).mpr (by
      simpa only [Category.id_comp] using graph_functional 𝒩 (𝟙 _)))

@[reassoc (attr := simp)] theorem graphArrow_arrow :
    graphArrow 𝒩 ≫ (functionalLocus ρ 𝒩).arrow = graph ρ 𝒩 :=
  Subobject.factorThru_arrow _ _ _

variable (ρ) in
/-- **Proposition 30.1**: the underlying dcpo of `F` is isomorphic to the Ω-partial maps
`N ⇀ N` ordered by graph inclusion, by `I ↦ R_I`, with inverse `R ↦ {g | g ⊆ R}`. -/
def graphIso : (pres ρ 𝒩).rounded ≅ partialMaps ρ 𝒩 where
  hom := OmegaFunctor.ofArrow (graphArrow 𝒩) fun T I J hIJ =>
    (partialMaps_relates 𝒩 _ _).mpr fun S e p hp => by
      simp only [Category.assoc, graphArrow_arrow] at hp ⊢
      rw [← Category.assoc, mem_graph] at hp ⊢
      refine hp.map fun S' d ⟨g, hg, hpg⟩ => ⟨g, ?_, hpg⟩
      have k := ((pres ρ 𝒩).rounded_relates I J).mp hIJ (d ≫ e) g (by
        simpa only [Category.assoc] using hg)
      simpa only [Category.assoc] using k
  inv := OmegaFunctor.ofArrow (subgraphs ρ 𝒩) fun T R R' hRR' =>
    ((pres ρ 𝒩).rounded_relates _ _).mpr fun S e g hg => by
      rw [← Category.assoc, mem_subgraphs] at hg ⊢
      exact fun S' d p hp => (partialMaps_relates 𝒩 R R').mp hRR' (d ≫ e) p
        (by simpa only [Category.assoc] using hg d p hp) |>
          fun k => by simpa only [Category.assoc] using k
  hom_inv_id := by
    apply OmegaFunctor.ext
    apply (pres ρ 𝒩).rounded_ext
    intro T e g
    simp only [OmegaFunctor.arrow_comp, OmegaFunctor.arrow_id, Category.comp_id]
    rw [← Category.assoc, mem_subgraphs, mem_iff_le_graph]
    simp only [Category.assoc, graphArrow_arrow]
  inv_hom_id := by
    apply OmegaFunctor.ext
    apply partialMaps_ext
    intro T e p
    simp only [OmegaFunctor.arrow_comp, OmegaFunctor.arrow_id, Category.id_comp,
      Category.assoc, graphArrow_arrow]
    rw [← Category.assoc, mem_graph]
    constructor
    · intro h
      obtain ⟨S, d, hd, g, hg, hpg⟩ := h
      have := hd
      apply Family.reflect d
      have k := (mem_subgraphs 𝒩 g (d ≫ e)).mp (by simpa only [Category.assoc] using hg) (𝟙 S)
        (d ≫ p) (by simpa only [Category.id_comp] using hpg)
      simpa only [Category.id_comp, Category.assoc] using k
    · intro h
      refine Locally.here ⟨p ≫ single 𝒩, ?_, by
        rw [Category.id_comp, Category.assoc, mem_single_iff]⟩
      rw [Category.id_comp, mem_subgraphs]
      intro S d q hq
      simp only [Category.assoc] at hq
      rw [← Category.assoc, mem_single_iff] at hq
      rw [hq]
      exact h.reindex d |> fun k => by simpa only [Category.assoc] using k

theorem graphIso_hom_arrow : (graphIso ρ 𝒩).hom.arrow = graphArrow 𝒩 := rfl

theorem graphIso_inv_arrow : (graphIso ρ 𝒩).inv.arrow = subgraphs ρ 𝒩 := rfl

/-- **Directed unions become graph unions**: `R_{⋁K} = ⋃_{I ∈ K} R_I`. -/
theorem mem_graph_sup (K : T ⟶ (Ideal.obj (pres ρ 𝒩).rounded).carrier) (p : T ⟶ 𝒩.N ⊗ 𝒩.N) :
    Mem ρ p ((K ≫ (pres ρ 𝒩).sup.arrow) ≫ graph ρ 𝒩) ↔ Locally T (fun S e =>
      ∃ I : S ⟶ carrier ρ 𝒩, Ideal.Mem (pres ρ 𝒩).rounded I (e ≫ K) ∧
        Mem ρ (e ≫ p) (I ≫ graph ρ 𝒩)) := by
  rw [mem_graph]
  constructor
  · refine fun h => h.bind fun S e ⟨g, hg, hpg⟩ => ?_
    rw [← Category.assoc, ApproximationPresentation.mem_sup] at hg
    refine hg.map fun S' d ⟨I, hI, hgI⟩ => ⟨I, by simpa only [Category.assoc] using hI,
      mem_graph_of_mem 𝒩 hgI (by simpa only [Category.assoc] using hpg.reindex d)⟩
  · refine fun h => h.bind fun S e ⟨I, hI, hpI⟩ => ?_
    rw [mem_graph] at hpI
    refine hpI.map fun S' d ⟨g, hg, hpg⟩ => ⟨g, ?_, by simpa only [Category.assoc] using hpg⟩
    have k : (pres ρ 𝒩).Mem g ((d ≫ e ≫ K) ≫ (pres ρ 𝒩).sup.arrow) :=
      ((pres ρ 𝒩).mem_sup _ g).mpr (Locally.here ⟨d ≫ I, by
        simpa only [Category.id_comp] using Ideal.mem_reindex _ hI d,
        by rwa [Category.id_comp]⟩)
    simpa only [Category.assoc] using k

/-! ### The finite graph tests and formula (30.3) -/

/-- `{(I, g) | g ∈ I}`. -/
private def deltaFamily (ρ : SubobjectRepresentableBy Ω) (𝒩 : NumeralObject C) :
    Subobject (carrier ρ 𝒩 ⊗ (FiniteGraph.obj ρ 𝒩).carrier) :=
  pull (lift (snd _ _) (fst _ _ ≫ (pres ρ 𝒩).locus.arrow)) (Ideal.family (pres ρ 𝒩).B)

private theorem holds_deltaFamily (I : T ⟶ carrier ρ 𝒩)
    (g : T ⟶ (FiniteGraph.obj ρ 𝒩).carrier) :
    Family.Holds (deltaFamily ρ 𝒩) I g ↔ (pres ρ 𝒩).Mem g I := by
  rw [Family.Holds, deltaFamily, holds_pull, comp_lift, lift_snd, lift_fst_assoc]

variable (ρ) in
/-- **The finite graph test** `δ_g(I) ⇔ g ∈ I`. -/
def delta : (FiniteGraph.obj ρ 𝒩).carrier ⟶ (Upper.obj (pres ρ 𝒩).rounded).carrier :=
  Upper.encode _ (deltaFamily ρ 𝒩) (fun T j I J hIJ hI => by
    rw [holds_deltaFamily] at hI ⊢
    have k := ((pres ρ 𝒩).rounded_relates I J).mp hIJ (𝟙 T) j (by rwa [Category.id_comp])
    rwa [Category.id_comp] at k)

theorem mem_delta (I : T ⟶ carrier ρ 𝒩) (g : T ⟶ (FiniteGraph.obj ρ 𝒩).carrier) :
    Upper.Mem (pres ρ 𝒩).rounded I (g ≫ delta ρ 𝒩) ↔ (pres ρ 𝒩).Mem g I := by
  rw [delta, Upper.mem_encode, holds_deltaFamily]

/-- On principal ideals, `δ_g(↓b) ⇔ g ≤ b`. -/
theorem mem_basic_delta (b g : T ⟶ (FiniteGraph.obj ρ 𝒩).carrier) :
    Upper.Mem (pres ρ 𝒩).rounded (b ≫ (pres ρ 𝒩).basic.arrow) (g ≫ delta ρ 𝒩) ↔
      (FiniteGraph.obj ρ 𝒩).relates g b := by
  rw [mem_delta, ApproximationPresentation.mem_basic]
  exact Ideal.mem_yoneda _ g b

/-- **The tests `δ_g` are observations of `F`**, uniformly in `g`: `δ_g` is Scott open, since a
member of a directed union is a member of one of its ideals, and its trace `b ↦ g ≤ b` on the
principal ideals is `Σ`-valued. -/
theorem delta_mem_obs (hD : IsDominance ρ σ) (hbot : σ.Factors (Truth.bot ρ)) :
    ((pres ρ 𝒩).obs σ).Factors (delta ρ 𝒩) := by
  rw [ApproximationPresentation.factors_obs_iff]
  refine ⟨(Upper.isScott_iff_isOpen _ _).mpr ⟨fun T j I J hIJ hI => ?_, fun j K hK => ?_⟩, ?_⟩
  · rw [Family.holds_changeParam] at hI ⊢
    exact Upper.upper _ hIJ hI
  · rw [Family.holds_changeParam] at hK
    change Upper.Mem (pres ρ 𝒩).rounded (K ≫ (pres ρ 𝒩).sup.arrow) (j ≫ delta ρ 𝒩) at hK
    rw [mem_delta, ApproximationPresentation.mem_sup] at hK
    refine hK.map fun S e ⟨I, hI, hjI⟩ => ⟨I, hI, ?_⟩
    rw [Family.holds_changeParam]
    exact (mem_delta 𝒩 I (e ≫ j)).mpr hjI
  · apply Positive.factors_uppers_of_admissible
    have e : Points.value (pres ρ 𝒩).B (fst _ _)
        (snd _ _ ≫ delta ρ 𝒩 ≫ (pres ρ 𝒩).traceMap.arrow) =
        pull (lift (snd _ _) (fst _ _)) (FiniteGraph.obj ρ 𝒩).matrix := by
      apply eq_of_holds
      intro T k
      have hk : k ≫ snd _ _ ≫ delta ρ 𝒩 ≫ (pres ρ 𝒩).traceMap.arrow =
          ((k ≫ snd _ _) ≫ delta ρ 𝒩) ≫ (pres ρ 𝒩).traceMap.arrow := by
        simp only [Category.assoc]
      rw [Points.factors_value, hk, ApproximationPresentation.mem_traceMap, mem_basic_delta,
        holds_pull, comp_lift]
    rw [e]
    exact admissible_pullback ρ σ _ (admissible_obj_matrix 𝒩 hD hbot)

/-- **Formula (30.3).** Every observation `U` of `F` satisfies `U(I) ⇔ ∃g [I(g) ∧ S_U(g)]`, where
`S_U(g) = U(↓g)`. -/
theorem mem_obs_iff {U : Γ ⟶ (Upper.obj (pres ρ 𝒩).rounded).carrier}
    (hU : ((pres ρ 𝒩).obs σ).Factors U) (I : Γ ⟶ carrier ρ 𝒩) :
    Upper.Mem (pres ρ 𝒩).rounded I U ↔ Locally Γ (fun T e =>
      ∃ g : T ⟶ (FiniteGraph.obj ρ 𝒩).carrier, (pres ρ 𝒩).Mem g (e ≫ I) ∧
        Upper.Mem (pres ρ 𝒩).rounded (g ≫ (pres ρ 𝒩).basic.arrow) (e ≫ U)) :=
  ApproximationPresentation.mem_obs_iff_basic hU I

/-- Formula (30.3): `S_U(g) = U(↓g)` is `Σ`-valued. -/
theorem trace_sigma {U : Γ ⟶ (Upper.obj (pres ρ 𝒩).rounded).carrier}
    (hU : ((pres ρ 𝒩).obs σ).Factors U) :
    (Positive.uppers σ (FiniteGraph.obj ρ 𝒩)).Factors (U ≫ (pres ρ 𝒩).traceMap.arrow) :=
  (((pres ρ 𝒩).factors_obs_iff U).mp hU).2

/-- **The observations of `F` are generated by the finite graph tests**: `U` is the union of the
`δ_g` over the `Σ`-subfamily `S_U` of the overt `G`. -/
theorem eq_union_delta {U : Γ ⟶ (Upper.obj (pres ρ 𝒩).rounded).carrier}
    (hU : ((pres ρ 𝒩).obs σ).Factors U) :
    U = Upper.union (pres ρ 𝒩).rounded (Family.imageOver (fst _ _ ≫ delta ρ 𝒩)
      ((pres ρ 𝒩).familyOf (U ≫ (pres ρ 𝒩).traceMap.arrow))) := by
  apply Upper.ext
  intro T e I
  rw [mem_obs_iff 𝒩 (holds_precomp hU e), Upper.mem_union_imageOver]
  constructor
  · refine fun h => h.map fun S d ⟨g, hg, hgU⟩ => ⟨g, ?_, ?_⟩
    · rw [Family.holds_changeParam]
      have k := (ApproximationPresentation.mem_traceMap (R := pres ρ 𝒩) g ((d ≫ e) ≫ U)).mpr
        (by simpa only [Category.assoc] using hgU)
      simpa only [Category.assoc] using k
    · rw [lift_fst_assoc, mem_delta]
      exact hg
  · refine fun h => h.map fun S d ⟨g, hg, hgI⟩ => ⟨g, ?_, ?_⟩
    · rwa [lift_fst_assoc, mem_delta] at hgI
    · rw [Family.holds_changeParam] at hg
      have k := (ApproximationPresentation.mem_traceMap (R := pres ρ 𝒩) g ((d ≫ e) ≫ U)).mp
        (by simpa only [Category.assoc] using hg)
      simpa only [Category.assoc] using k

/-- The weights `S_U` of an observation form an overt family. -/
theorem overtFamily_trace (hD : IsDominance ρ σ) (hbot : σ.Factors (Truth.bot ρ))
    (hN : Overt ρ σ 𝒩.N) {U : Γ ⟶ (Upper.obj (pres ρ 𝒩).rounded).carrier}
    (hU : ((pres ρ 𝒩).obs σ).Factors U) :
    OvertFamily ρ σ ((pres ρ 𝒩).familyOf (U ≫ (pres ρ 𝒩).traceMap.arrow)) :=
  OvertFamily.of_admissible hD (isPositiveBasis 𝒩 hD hbot hN).overt
    ((Positive.admissible_changeParam_iff _).mpr (trace_sigma 𝒩 hU))

end FunctionObject

end EffectiveDomainTheory
