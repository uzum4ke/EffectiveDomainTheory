import EffectiveDomainTheory.DomainTheory.RoundedCompletion
import EffectiveDomainTheory.DomainTheory.EffectiveLimits
import EffectiveDomainTheory.DomainTheory.EffectivePointAdjunction
import EffectiveDomainTheory.DomainTheory.ObservedCovers
import EffectiveDomainTheory.DomainTheory.ObservedContinuous

/-!
# Rounded traces and the observed rounded completion (§19: 19.6, 19.7 and 19.8)

*Proposition 19.6.* The Scott opens of `D_r` are in bijection with the fixed points of `ρ↑` in
`Ω^B`. The inverse maps are (19.3)

  `tr(U)(b) = U(r(b))`,     `⟨S⟩(I) ⇔ ∃b [I(b) ∧ S(b)]`.

We prove it in two forms. For families in a context `Γ` it is an order isomorphism between
Scott-open families on `D_r` and rounded families on `B`, natural under substitution
(`roundedTraceOrderIso`). For the internal objects, `tr = κ*` and `⟨-⟩ = j_r* ∘ (-)†` restrict
to an isomorphism of Ω-categories between `Sc(D_r) ⊆ Up(D_r)` and the object of rounded
predicates (`roundedTraceIso`). The upward rounding operator is the internal map
`ρ↑ = r* ∘ (-)† : Up(B) → Up(B)`, and its fixed points in `Up(B)` are the fixed points in all
of `Ω^B`, because a fixed point is upper (`isRounded_iff_factors_roundedLocus`).

*Definition 19.7.* `O_r = {U ∈ Sc(D_r) | tr(U) factors through Σ^B}`. Equivalently `O_r` is
the object of `Σ`-valued rounded traces (`obsTraceIso`).

*Lemma 19.8.* `(D_r, O_r)` is an effective continuous dcpo. Each coordinate open
`δ_a(I) = I(a)` belongs to `O_r`, uniformly in `a`, with trace `ρ(a, -)`.

Two auxiliary facts are proved first. The `Σ`-valued upper predicates `UΣ(P) = Up(P) ∩ Σ^P`
form an observation structure when `Σ` is a dominance (used in the proof of Proposition 19.9).
Inverse image `f*` is an Ω-functor on upper predicates.

The observation-structure clauses for `O_r` hold without effectiveness. Effectiveness is used
only for the coordinate opens, whose trace `ρ(a, -)` must be `Σ`-valued.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality IndexedLogic InternalLogic

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω Γ Δ : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}

/-! ## Auxiliary: induced isomorphisms and inverse image as an Ω-functor -/

namespace OmegaCat

/-- Maps that send one locus into another and are mutually inverse there induce an
isomorphism of the induced Ω-categories. -/
def inducedIsoOfInverse {P Q : OmegaCat ρ} (S : Subobject P.carrier) (S' : Subobject Q.carrier)
    (f : P ⟶ Q) (g : Q ⟶ P) (hf : S'.Factors (S.arrow ≫ f.arrow))
    (hg : S.Factors (S'.arrow ≫ g.arrow))
    (hfg : S.arrow ≫ f.arrow ≫ g.arrow = S.arrow) (hgf : S'.arrow ≫ g.arrow ≫ f.arrow = S'.arrow) :
    P.induced S.arrow ≅ Q.induced S'.arrow where
  hom := inducedLift Q S' (P.inductionMap S.arrow ≫ f) hf
  inv := inducedLift P S (Q.inductionMap S'.arrow ≫ g) hg
  hom_inv_id := by
    apply inductionMap_cancel
    apply OmegaFunctor.ext
    rw [Category.assoc, inducedLift_inductionMap, ← Category.assoc, inducedLift_inductionMap]
    exact (Category.assoc _ _ _).trans (hfg.trans (Category.id_comp _).symm)
  inv_hom_id := by
    apply inductionMap_cancel
    apply OmegaFunctor.ext
    rw [Category.assoc, inducedLift_inductionMap, ← Category.assoc, inducedLift_inductionMap]
    exact (Category.assoc _ _ _).trans (hgf.trans (Category.id_comp _).symm)

omit [MonoidalClosed C] in
@[simp] theorem inducedIsoOfInverse_hom_arrow {P Q : OmegaCat ρ} (S : Subobject P.carrier)
    (S' : Subobject Q.carrier) (f : P ⟶ Q) (g : Q ⟶ P) (hf : S'.Factors (S.arrow ≫ f.arrow))
    (hg : S.Factors (S'.arrow ≫ g.arrow))
    (hfg : S.arrow ≫ f.arrow ≫ g.arrow = S.arrow) (hgf : S'.arrow ≫ g.arrow ≫ f.arrow = S'.arrow) :
    (inducedIsoOfInverse S S' f g hf hg hfg hgf).hom.arrow ≫ S'.arrow = S.arrow ≫ f.arrow :=
  Subobject.factorThru_arrow _ _ hf

omit [MonoidalClosed C] in
@[simp] theorem inducedIsoOfInverse_inv_arrow {P Q : OmegaCat ρ} (S : Subobject P.carrier)
    (S' : Subobject Q.carrier) (f : P ⟶ Q) (g : Q ⟶ P) (hf : S'.Factors (S.arrow ≫ f.arrow))
    (hg : S.Factors (S'.arrow ≫ g.arrow))
    (hfg : S.arrow ≫ f.arrow ≫ g.arrow = S.arrow) (hgf : S'.arrow ≫ g.arrow ≫ f.arrow = S'.arrow) :
    (inducedIsoOfInverse S S' f g hf hg hfg hgf).inv.arrow ≫ S.arrow = S'.arrow ≫ g.arrow :=
  Subobject.factorThru_arrow _ _ hg

end OmegaCat

namespace Upper

/-- Inverse image `f* : Up(Q) → Up(P)` is monotone, so an Ω-functor. -/
def comapHom {P Q : OmegaCat ρ} (f : P ⟶ Q) : obj Q ⟶ obj P :=
  OmegaFunctor.ofArrow (comap f) (by
    intro T U V h
    rw [relates_iff] at h ⊢
    intro T' e x hx
    rw [← Category.assoc, mem_comap] at hx ⊢
    exact h e _ hx)

@[simp] theorem comapHom_arrow {P Q : OmegaCat ρ} (f : P ⟶ Q) : (comapHom f).arrow = comap f :=
  rfl

/-- The extension `(-)† : Up(P) → Up(Idl P)` is monotone. -/
def daggerHom (P : OmegaCat ρ) : obj P ⟶ obj (Ideal.obj P) :=
  OmegaFunctor.ofArrow (dagger P) (by
    intro T U V h
    rw [relates_iff] at h ⊢
    intro T' e I hI
    rw [← Category.assoc, mem_dagger] at hI ⊢
    exact hI.map fun _ d ⟨p, hp, hpU⟩ => ⟨p, hp, by
      simpa only [Category.assoc] using h (d ≫ e) p (by simpa only [Category.assoc] using hpU)⟩)

@[simp] theorem daggerHom_arrow (P : OmegaCat ρ) : (daggerHom P).arrow = dagger P := rfl

end Upper

/-! ## `Σ`-valued upper predicates form an observation structure -/

namespace SemidecidableUpper

open Points

/-- An upper predicate in context is `Σ`-valued exactly when each of its values is. -/
theorem factors_uppers_iff {P : OmegaCat ρ} (U : Γ ⟶ (Upper.obj P).carrier) :
    (uppers σ P).Factors U ↔ ∀ ⦃T : C⦄ (e : T ⟶ Γ) (p : T ⟶ P.carrier),
      Admissible ρ σ (Points.value P p (e ≫ U)) := by
  constructor
  · intro h T e p
    obtain ⟨u, rfl⟩ := (factors_uppers U).mp h
    rw [← Category.assoc]
    exact admissible_value_toUpper _ p
  · intro h
    exact factors_uppers_of_admissible U (h (snd _ _) (fst _ _))

/-- The proof of Proposition 19.9: `O^Σ_P = Up(P) ∩ Σ^P` is an observation structure, by
finite closure of the dominance and overt existential quantification. -/
theorem uppers_isObservation (hD : IsDominance ρ σ) (P : OmegaCat ρ) :
    IsObservationStructure σ P (uppers σ P) where
  constant j s := by
    rw [holds_globalFamily, factors_uppers_iff]
    intro T e p
    have h : e ≫ s ≫ σ.arrow ≫ Upper.constant P = (e ≫ s ≫ σ.arrow) ≫ Upper.constant P := by
      simp only [Category.assoc]
    rw [h, value_constant, admissible_homEquiv_iff]
    simpa only [Category.assoc] using Subobject.factors_comp_arrow (e ≫ s)
  top j := by
    rw [holds_globalFamily, factors_uppers_iff]
    intro T e p
    rw [comp_toUnit_assoc, value_top]
    exact hD.total _
  meet j U V hU hV := by
    rw [holds_globalFamily, factors_uppers_iff] at hU hV ⊢
    intro T e p
    rw [comp_lift_assoc, value_meet]
    exact admissible_inf hD (hU e p) (hV e p)
  union j S hS ho := by
    rw [holds_globalFamily, factors_uppers_iff]
    intro T e p
    rw [Upper.union_substitute, value_union]
    apply (ho.changeParam e).preservesSemidecidable
    have hmem : Family.Holds (Family.changeParam S e)
        ((Family.changeParam S e).arrow ≫ fst _ _) ((Family.changeParam S e).arrow ≫ snd _ _) := by
      change (Family.changeParam S e).Factors
        (lift ((Family.changeParam S e).arrow ≫ fst _ _) ((Family.changeParam S e).arrow ≫ snd _ _))
      rw [← comp_lift, lift_fst_snd, Category.comp_id]
      exact Subobject.factors_self _
    rw [Family.holds_changeParam] at hmem
    have h := (holds_globalFamily ..).mp (hS _ _ hmem)
    simpa only [Category.id_comp] using (factors_uppers_iff _).mp h (𝟙 _)
      (((Family.changeParam S e).arrow ≫ snd _ _) ≫ p)

/-- `clΣ(UΣ P) = UΣ P`: the canonical observations are the `Σ`-valued upper predicates. -/
theorem generated_uppers (hD : IsDominance ρ σ) (P : OmegaCat ρ) :
    generated σ P (uppers σ P) = uppers σ P :=
  le_antisymm (generated_le (uppers_isObservation hD P) le_rfl) (le_generated _)

end SemidecidableUpper

namespace AbstractBasis

variable (R : AbstractBasis ρ)

@[simp] theorem incl_arrow : R.incl.arrow = R.locus.arrow := rfl

/-- A basic point lies below every rounded ideal containing its index: `I(b) ⇒ r(b) ⊆ I`. -/
theorem basic_le {b : Γ ⟶ R.B.carrier} {I : Γ ⟶ R.rounded.carrier} (h : R.Mem b I) :
    R.rounded.relates (b ≫ R.basic.arrow) I := by
  apply (R.rounded_relates _ _).mpr
  intro T e a ha
  rw [← Category.assoc, mem_basic] at ha
  exact Ideal.lower R.B ha.le (h.reindex e)

/-- The basic family is monotone in the strong sense `ρ(a, b) ⇒ r(a) ⊆ r(b)`. -/
theorem basic_le_of_approx {a b : Γ ⟶ R.B.carrier} (h : R.Approx a b) :
    R.rounded.relates (a ≫ R.basic.arrow) (b ≫ R.basic.arrow) :=
  R.basic.map_rel h.le

/-! ## Proposition 19.6 for families in context -/

/-- `tr(U)(b) = U(r(b))`. -/
def trace (G : Subobject (R.rounded.carrier ⊗ Γ)) : Subobject (R.B.carrier ⊗ Γ) :=
  pull (R.basic.arrow ▷ Γ) G

@[simp] theorem holds_trace (G : Subobject (R.rounded.carrier ⊗ Γ)) (b : Δ ⟶ R.B.carrier)
    (j : Δ ⟶ Γ) : Family.Holds (R.trace G) b j ↔ Family.Holds G (b ≫ R.basic.arrow) j := by
  simp only [Family.Holds, trace, holds_pull, lift_whiskerRight]

/-- `⟨S⟩(I) ⇔ ∃b [I(b) ∧ S(b)]`: the extension `S†` of Lemma 8.10 restricted to `D_r`. -/
def extension (S : Subobject (R.B.carrier ⊗ Γ)) : Subobject (R.rounded.carrier ⊗ Γ) :=
  pull (R.locus.arrow ▷ Γ) (Scott.extension R.B S)

theorem holds_extension (S : Subobject (R.B.carrier ⊗ Γ)) (I : Δ ⟶ R.rounded.carrier)
    (j : Δ ⟶ Γ) : Family.Holds (R.extension S) I j ↔ Locally Δ (fun T e =>
      ∃ b : T ⟶ R.B.carrier, R.Mem b (e ≫ I) ∧ Family.Holds S b (e ≫ j)) := by
  simp only [Family.Holds, extension, holds_pull, lift_whiskerRight]
  exact (Scott.holds_extension R.B S (I ≫ R.locus.arrow) j).trans (by
    simp only [Mem, Category.assoc])

variable {R}

theorem extension_intro {S : Subobject (R.B.carrier ⊗ Γ)} {I : Δ ⟶ R.rounded.carrier}
    {j : Δ ⟶ Γ} {b : Δ ⟶ R.B.carrier} (hb : R.Mem b I) (hS : Family.Holds S b j) :
    Family.Holds (R.extension S) I j :=
  (R.holds_extension S I j).mpr (Locally.here ⟨b, by simpa only [Category.id_comp] using hb,
    by simpa only [Category.id_comp] using hS⟩)

variable (R)

/-- `⟨S⟩` is Scott open on `D_r` for every predicate `S`. -/
theorem extension_open (S : Subobject (R.B.carrier ⊗ Γ)) :
    Scott.IsOpen R.completion (R.extension S) where
  upper := by
    intro T j I J hIJ hI
    rw [holds_extension] at hI ⊢
    exact hI.map fun _ e ⟨b, hb, hS⟩ => ⟨b, (R.rounded_relates I J).mp hIJ e b hb, hS⟩
  inaccessible := by
    intro T j K hK
    rw [holds_extension] at hK
    refine hK.bind fun V e ⟨b, hb, hS⟩ => ?_
    have hb' : R.Mem b ((e ≫ K) ≫ R.sup.arrow) := by
      simpa only [Mem, Category.assoc, completion_a] using hb
    rw [mem_sup] at hb'
    exact hb'.map fun W d ⟨I, hI, hbI⟩ => ⟨I, by simpa only [Category.assoc, completion_A] using hI,
      extension_intro hbI (by simpa only [Category.assoc] using Family.reindex d hS)⟩

/-- `tr ⟨S⟩ = ρ↑ S` for every predicate `S`. -/
theorem trace_extension_eq_roundUp (S : Subobject (R.B.carrier ⊗ Γ)) :
    R.trace (R.extension S) = R.roundUp S := by
  apply Matrix.eq_of_pairs
  intro T b j
  change Family.Holds _ b j ↔ Family.Holds _ b j
  rw [holds_trace, holds_extension, holds_roundUp]
  constructor
  · exact fun h => h.map fun _ e ⟨a, ha, hS⟩ => ⟨a, hS, (R.mem_basic a (e ≫ b)).mp
      (by simpa only [Mem, Category.assoc] using ha)⟩
  · exact fun h => h.map fun _ e ⟨a, hS, ha⟩ => ⟨a, by
      simpa only [Mem, Category.assoc] using (R.mem_basic a (e ≫ b)).mpr ha, hS⟩

/-- Proposition 19.6: the trace of a rounded predicate is the predicate itself. -/
theorem trace_extension {S : Subobject (R.B.carrier ⊗ Γ)} (hS : R.IsRounded S) :
    R.trace (R.extension S) = S := by
  rw [trace_extension_eq_roundUp]
  exact hS

/-- (19.2) at a rounded ideal: if a Scott open holds at `I`, it holds at some `r(b)` with
`I(b)`. -/
theorem isOpen_basic {G : Subobject (R.rounded.carrier ⊗ Γ)}
    (hG : Scott.IsOpen R.completion G) {I : Δ ⟶ R.rounded.carrier} {j : Δ ⟶ Γ}
    (h : Family.Holds G I j) : Locally Δ (fun T e => ∃ b : T ⟶ R.B.carrier,
      R.Mem b (e ≫ I) ∧ Family.Holds G (b ≫ R.basic.arrow) (e ≫ j)) := by
  let K := I ≫ R.incl.arrow ≫ (Ideal.completionFunctor.map R.basic).arrow
  have hK : K ≫ R.sup.arrow = I := by
    simpa only [K, OmegaFunctor.arrow_comp, Category.assoc] using R.reconstruct_apply I
  have hi := hG.inaccessible j K (by
    change Family.Holds G (K ≫ R.sup.arrow) j
    rw [hK]
    exact h)
  refine hi.bind fun V e ⟨J, hJ, hGJ⟩ => ?_
  have hJ' : Ideal.Mem R.rounded J ((e ≫ I ≫ R.incl.arrow) ≫
      (Ideal.completionFunctor.map R.basic).arrow) := by
    simpa only [K, Category.assoc, completion_A] using hJ
  rw [Ideal.mem_lowerImage] at hJ'
  exact hJ'.map fun W d ⟨b, hb, hJb⟩ =>
    ⟨b, by simpa only [Mem, Category.assoc, incl_arrow] using hb,
    by simpa only [Category.assoc] using hG.upper _ _ _ hJb (Family.reindex d hGJ)⟩

/-- Proposition 19.6: the trace of a Scott open is rounded. -/
theorem trace_isRounded {G : Subobject (R.rounded.carrier ⊗ Γ)}
    (hG : Scott.IsOpen R.completion G) : R.IsRounded (R.trace G) := by
  rw [isRounded_iff]
  intro T b j
  rw [holds_trace]
  constructor
  · intro h
    refine (R.isOpen_basic hG h).map fun V e ⟨a, ha, hGa⟩ => ⟨a, ?_, ?_⟩
    · rw [holds_trace]
      exact hGa
    · rwa [← Category.assoc, mem_basic] at ha
  · rintro ⟨V, e, _, a, ha, hab⟩
    rw [holds_trace] at ha
    apply Family.reflect e
    have hrel : R.rounded.relates (a ≫ R.basic.arrow) (e ≫ b ≫ R.basic.arrow) := by
      simpa only [Category.assoc] using R.basic_le_of_approx hab
    exact hG.upper _ _ _ hrel ha

/-- Proposition 19.6: a Scott open is the extension of its trace. -/
theorem extension_trace {G : Subobject (R.rounded.carrier ⊗ Γ)}
    (hG : Scott.IsOpen R.completion G) : R.extension (R.trace G) = G := by
  apply Matrix.eq_of_pairs
  intro T I j
  change Family.Holds _ I j ↔ Family.Holds _ I j
  rw [holds_extension]
  constructor
  · rintro ⟨V, e, _, b, hb, hGb⟩
    rw [holds_trace] at hGb
    exact Family.reflect e (hG.upper _ _ _ (R.basic_le hb) hGb)
  · intro h
    exact (R.isOpen_basic hG h).map fun V e ⟨b, hb, hGb⟩ => ⟨b, hb, (R.holds_trace ..).mpr hGb⟩

theorem trace_substitute (G : Subobject (R.rounded.carrier ⊗ Γ)) (g : Δ ⟶ Γ) :
    Family.changeParam (R.trace G) g = R.trace (Family.changeParam G g) := by
  apply Matrix.eq_of_pairs
  intro T b j
  change Family.Holds _ b j ↔ Family.Holds _ b j
  simp only [Family.holds_changeParam, holds_trace]

theorem extension_substitute (S : Subobject (R.B.carrier ⊗ Γ)) (g : Δ ⟶ Γ) :
    Family.changeParam (R.extension S) g = R.extension (Family.changeParam S g) := by
  apply Matrix.eq_of_pairs
  intro T I j
  change Family.Holds _ I j ↔ Family.Holds _ I j
  simp only [Family.holds_changeParam, holds_extension, Category.assoc]

/-- **Proposition 19.6** for families in context `Γ`: Scott opens of `D_r` correspond to the
fixed points of `ρ↑`, by `tr` and `⟨-⟩`. Both maps commute with substitution
(`trace_substitute`, `extension_substitute`). -/
def roundedTraceOrderIso :
    {G : Subobject (R.rounded.carrier ⊗ Γ) // Scott.IsOpen R.completion G} ≃o
      {S : Subobject (R.B.carrier ⊗ Γ) // R.IsRounded S} where
  toFun G := ⟨R.trace G.val, R.trace_isRounded G.property⟩
  invFun S := ⟨R.extension S.val, R.extension_open S.val⟩
  left_inv G := Subtype.ext (R.extension_trace G.property)
  right_inv S := Subtype.ext (R.trace_extension S.property)
  map_rel_iff' := by
    intro G H
    change R.trace G.val ≤ R.trace H.val ↔ G.val ≤ H.val
    constructor
    · intro h
      rw [← R.extension_trace G.property, ← R.extension_trace H.property]
      apply Matrix.le_iff_pairs.mpr
      intro T I j hi
      apply (R.holds_extension ..).mpr
      exact ((R.holds_extension ..).mp hi).map fun _ e ⟨b, hb, hg⟩ =>
        ⟨b, hb, Matrix.le_iff_pairs.mp h _ _ hg⟩
    · intro h
      exact leOfHom ((Subobject.pullback (R.basic.arrow ▷ Γ)).map (homOfLE h))

/-! ## Proposition 19.6 for the internal objects -/

/-- `tr = κ* : Up(D_r) → Up(B)`. -/
abbrev traceMap : Upper.obj R.rounded ⟶ Upper.obj R.B := Upper.comapHom R.basic

/-- `⟨-⟩ = j_r* ∘ (-)† : Up(B) → Up(D_r)`. -/
abbrev extensionMap : Upper.obj R.B ⟶ Upper.obj R.rounded :=
  Upper.daggerHom R.B ≫ Upper.comapHom R.incl

/-- The upward rounding operator as an internal map, `ρ↑ = r* ∘ (-)† : Up(B) → Up(B)`. -/
abbrev roundUpMap : Upper.obj R.B ⟶ Upper.obj R.B := Upper.daggerHom R.B ≫ Upper.comapHom R.r

theorem mem_traceMap (b : Γ ⟶ R.B.carrier) (U : Γ ⟶ (Upper.obj R.rounded).carrier) :
    Upper.Mem R.B b (U ≫ R.traceMap.arrow) ↔ Upper.Mem R.rounded (b ≫ R.basic.arrow) U :=
  Upper.mem_comap ..

theorem mem_extensionMap (I : Γ ⟶ R.rounded.carrier) (S : Γ ⟶ (Upper.obj R.B).carrier) :
    Upper.Mem R.rounded I (S ≫ R.extensionMap.arrow) ↔ Locally Γ (fun T e =>
      ∃ b : T ⟶ R.B.carrier, R.Mem b (e ≫ I) ∧ Upper.Mem R.B b (e ≫ S)) := by
  change Upper.Mem R.rounded I (S ≫ Upper.dagger R.B ≫ Upper.comap R.incl) ↔ _
  rw [← Category.assoc, Upper.mem_comap, Upper.mem_dagger]
  simp only [Mem, incl_arrow, Category.assoc]

theorem mem_roundUpMap (b : Γ ⟶ R.B.carrier) (S : Γ ⟶ (Upper.obj R.B).carrier) :
    Upper.Mem R.B b (S ≫ R.roundUpMap.arrow) ↔ Locally Γ (fun T e =>
      ∃ a : T ⟶ R.B.carrier, Upper.Mem R.B a (e ≫ S) ∧ R.Approx a (e ≫ b)) := by
  change Upper.Mem R.B b (S ≫ Upper.dagger R.B ≫ Upper.comap R.r) ↔ _
  rw [← Category.assoc, Upper.mem_comap, Upper.mem_dagger]
  exact Iff.intro (fun h => h.map fun _ _ ⟨a, ha, hS⟩ => ⟨a, hS, by
    simpa only [Approx, Category.assoc] using ha⟩) (fun h => h.map fun _ _ ⟨a, hS, ha⟩ => ⟨a, by
    simpa only [Approx, Category.assoc] using ha, hS⟩)

/-- The family `{(b, s) | b ∈ S(s)}` of a generalized element `S` of `Up(B)`. -/
abbrev familyOf (S : Γ ⟶ (Upper.obj R.B).carrier) : Subobject (R.B.carrier ⊗ Γ) :=
  Family.changeParam (Upper.family R.B) S

/-- `ρ↑` as an internal map acts on families as the upward rounding operator. -/
theorem familyOf_roundUpMap (S : Γ ⟶ (Upper.obj R.B).carrier) :
    R.familyOf (S ≫ R.roundUpMap.arrow) = R.roundUp (R.familyOf S) := by
  apply Matrix.eq_of_pairs
  intro T b j
  change Family.Holds _ b j ↔ Family.Holds _ b j
  rw [holds_roundUp, Family.holds_changeParam]
  change Upper.Mem R.B b (j ≫ S ≫ R.roundUpMap.arrow) ↔ _
  rw [← Category.assoc, mem_roundUpMap]
  simp only [familyOf, Upper.Mem, Family.holds_changeParam, Category.assoc]

/-- `⟨-⟩ ∘ tr`-side composite: `tr ∘ ⟨-⟩ = ρ↑` on `Up(B)`. -/
theorem extensionMap_traceMap : R.extensionMap ≫ R.traceMap = R.roundUpMap := by
  apply OmegaFunctor.ext
  change (Upper.dagger R.B ≫ Upper.comap R.incl) ≫ Upper.comap R.basic =
    Upper.dagger R.B ≫ Upper.comap R.r
  rw [Category.assoc, ← Upper.comap_comp, basic_incl]

/-- The object of fixed points of `ρ↑` in `Up(B)`. -/
def roundedLocus : Subobject (Upper.obj R.B).carrier :=
  equalizerSubobject R.roundUpMap.arrow (𝟙 _)

theorem factors_roundedLocus_iff (S : Γ ⟶ (Upper.obj R.B).carrier) :
    R.roundedLocus.Factors S ↔ R.IsRounded (R.familyOf S) := by
  rw [roundedLocus, equalizerSubobject_factors_iff, Category.comp_id, IsRounded,
    ← familyOf_roundUpMap]
  constructor
  · intro h
    rw [h]
  · intro h
    apply Upper.ext R.B
    intro T e b
    have hh := congrArg (fun F => Family.Holds F b e) h
    simp only [Family.holds_changeParam, eq_iff_iff] at hh
    exact hh

/-- The fixed points of `ρ↑` in all of `Ω^B` are exactly the fixed points in `Up(B)`: a
rounded predicate is upper, so it is named by a unique element of `roundedLocus`. -/
theorem isRounded_iff_factors_roundedLocus (S : Subobject (R.B.carrier ⊗ Γ)) :
    R.IsRounded S ↔ ∃ U : Γ ⟶ (Upper.obj R.B).carrier,
      R.roundedLocus.Factors U ∧ R.familyOf U = S := by
  constructor
  · intro h
    refine ⟨Upper.encode R.B S h.upper, ?_, ?_⟩
    · rw [factors_roundedLocus_iff]
      have he : R.familyOf (Upper.encode R.B S h.upper) = S := by
        apply Matrix.eq_of_pairs
        intro T b j
        change Family.Holds _ b j ↔ Family.Holds _ b j
        rw [Family.holds_changeParam]
        exact Upper.mem_encode R.B S _ b j
      rw [he]
      exact h
    · apply Matrix.eq_of_pairs
      intro T b j
      change Family.Holds _ b j ↔ Family.Holds _ b j
      rw [Family.holds_changeParam]
      exact Upper.mem_encode R.B S _ b j
  · rintro ⟨U, hU, rfl⟩
    exact (factors_roundedLocus_iff R U).mp hU

/-- The Scott opens of `D_r`, as a subobject of `Up(D_r)`. -/
abbrev scottLocus : Subobject (Upper.obj R.rounded).carrier := Upper.scottLocus R.completion

/-- The family `{(I, s) | I ∈ U(s)}` of a generalized element `U` of `Up(D_r)`. -/
abbrev scottFamily (U : Γ ⟶ (Upper.obj R.rounded).carrier) : Subobject (R.rounded.carrier ⊗ Γ) :=
  Family.changeParam (Upper.family R.rounded) U

theorem scott_familyOf_iff (U : Γ ⟶ (Upper.obj R.rounded).carrier) :
    R.scottLocus.Factors U ↔ Scott.IsOpen R.completion (R.scottFamily U) := by
  rw [Upper.factors_scottLocus]
  exact Upper.isScott_iff_isOpen R.completion U

theorem trace_familyOf (U : Γ ⟶ (Upper.obj R.rounded).carrier) :
    R.familyOf (U ≫ R.traceMap.arrow) = R.trace (R.scottFamily U) := by
  apply Matrix.eq_of_pairs
  intro T b j
  change Family.Holds _ b j ↔ Family.Holds _ b j
  rw [holds_trace, Family.holds_changeParam, Family.holds_changeParam]
  have h := R.mem_traceMap b (j ≫ U)
  rw [Category.assoc] at h
  exact h

theorem extension_familyOf (S : Γ ⟶ (Upper.obj R.B).carrier) :
    R.scottFamily (S ≫ R.extensionMap.arrow) = R.extension (R.familyOf S) := by
  apply Matrix.eq_of_pairs
  intro T I j
  change Family.Holds _ I j ↔ Family.Holds _ I j
  rw [holds_extension, Family.holds_changeParam]
  have h := R.mem_extensionMap I (j ≫ S)
  rw [Category.assoc] at h
  refine h.trans ?_
  simp only [familyOf, Upper.Mem, Family.holds_changeParam, Category.assoc]

/-- Every `⟨S⟩` is Scott open. -/
theorem scottLocus_extensionMap (S : Γ ⟶ (Upper.obj R.B).carrier) :
    R.scottLocus.Factors (S ≫ R.extensionMap.arrow) := by
  rw [scott_familyOf_iff, extension_familyOf]
  exact R.extension_open _

/-- The trace of a Scott open is rounded. -/
theorem roundedLocus_traceMap {U : Γ ⟶ (Upper.obj R.rounded).carrier}
    (hU : R.scottLocus.Factors U) : R.roundedLocus.Factors (U ≫ R.traceMap.arrow) := by
  rw [factors_roundedLocus_iff, trace_familyOf]
  exact R.trace_isRounded ((R.scott_familyOf_iff U).mp hU)

theorem traceMap_extensionMap {U : Γ ⟶ (Upper.obj R.rounded).carrier}
    (hU : R.scottLocus.Factors U) : U ≫ R.traceMap.arrow ≫ R.extensionMap.arrow = U := by
  apply Upper.ext R.rounded
  intro T e I
  have h := congrArg (fun F => Family.Holds F I e)
    (R.extension_trace ((R.scott_familyOf_iff U).mp hU))
  simp only [eq_iff_iff] at h
  rw [← trace_familyOf, ← extension_familyOf, Family.holds_changeParam,
    Family.holds_changeParam] at h
  simpa only [Category.assoc] using h

theorem extensionMap_traceMap_apply {S : Γ ⟶ (Upper.obj R.B).carrier}
    (hS : R.roundedLocus.Factors S) : S ≫ R.extensionMap.arrow ≫ R.traceMap.arrow = S := by
  have h : S ≫ R.roundUpMap.arrow = S := by
    have := hS
    rw [roundedLocus, equalizerSubobject_factors_iff, Category.comp_id] at this
    exact this
  rw [← OmegaFunctor.arrow_comp, extensionMap_traceMap]
  exact h

/-- **Proposition 19.6**, internally: `tr` and `⟨-⟩` restrict to an isomorphism of
Ω-categories between the Scott opens `Sc(D_r) ⊆ Up(D_r)` and the object of rounded
predicates, the fixed points of `ρ↑`. -/
def roundedTraceIso :
    (Upper.obj R.rounded).induced R.scottLocus.arrow ≅
      (Upper.obj R.B).induced R.roundedLocus.arrow :=
  OmegaCat.inducedIsoOfInverse R.scottLocus R.roundedLocus R.traceMap R.extensionMap
    (R.roundedLocus_traceMap (Subobject.factors_self _))
    (R.scottLocus_extensionMap _)
    (R.traceMap_extensionMap (Subobject.factors_self _))
    (R.extensionMap_traceMap_apply (Subobject.factors_self _))

/-! ## Definition 19.7 and Lemma 19.8 -/

/-- **Definition 19.7.** `O_r = {U ∈ Sc(D_r) | tr(U) factors through Σ^B}`. -/
def obs (σ : Subobject Ω) : Subobject (Upper.obj R.rounded).carrier :=
  R.scottLocus ⊓ pull R.traceMap.arrow (SemidecidableUpper.uppers σ R.B)

theorem factors_obs_iff (U : Γ ⟶ (Upper.obj R.rounded).carrier) :
    (R.obs σ).Factors U ↔ Upper.IsScott R.completion U ∧
      (SemidecidableUpper.uppers σ R.B).Factors (U ≫ R.traceMap.arrow) := by
  rw [obs, holds_inf, holds_pull, Upper.factors_scottLocus]

/-- Definition 19.7, second form: `O_r` is the object of `Σ`-valued rounded traces, read
through (19.3). -/
def obsTraceIso :
    (Upper.obj R.rounded).induced (R.obs σ).arrow ≅
      (Upper.obj R.B).induced (R.roundedLocus ⊓ SemidecidableUpper.uppers σ R.B).arrow := by
  refine OmegaCat.inducedIsoOfInverse (R.obs σ) (R.roundedLocus ⊓ SemidecidableUpper.uppers σ R.B)
    R.traceMap R.extensionMap ?_ ?_ ?_ ?_
  · have h := (R.factors_obs_iff _).mp (Subobject.factors_self (R.obs σ))
    exact (holds_inf ..).mpr ⟨R.roundedLocus_traceMap ((Upper.factors_scottLocus _).mpr h.1), h.2⟩
  · have h := (holds_inf ..).mp
      (Subobject.factors_self (R.roundedLocus ⊓ SemidecidableUpper.uppers σ R.B))
    refine (R.factors_obs_iff _).mpr ⟨(Upper.factors_scottLocus _).mp
      (R.scottLocus_extensionMap _), ?_⟩
    rw [Category.assoc, R.extensionMap_traceMap_apply h.1]
    exact h.2
  · have h := (R.factors_obs_iff _).mp (Subobject.factors_self (R.obs σ))
    exact R.traceMap_extensionMap ((Upper.factors_scottLocus _).mpr h.1)
  · exact R.extensionMap_traceMap_apply
      ((holds_inf ..).mp (Subobject.factors_self
        (R.roundedLocus ⊓ SemidecidableUpper.uppers σ R.B))).1

/-- The proof of Lemma 19.8: `O_r` is an observation structure. Trace preserves constants,
finite meets, and unions of overt families, and `Σ`-valued predicates are closed under them. -/
theorem obs_isObservation (hD : IsDominance ρ σ) :
    IsObservationStructure σ R.rounded (R.obs σ) := by
  have e : globalFamily (R.obs σ) = globalFamily R.scottLocus ⊓
      pull (Upper.comap R.basic ▷ 𝟙_ C) (globalFamily (SemidecidableUpper.uppers σ R.B)) := by
    apply Matrix.eq_of_pairs
    intro T U j
    simp only [globalFamily, obs, holds_inf, holds_pull, lift_fst, lift_whiskerRight]
    rfl
  rw [IsObservationStructure, e]
  exact (Upper.scottLocus_isObservation R.completion).inf
    ((SemidecidableUpper.uppers_isObservation hD R.B).comap R.basic)

/-- **Lemma 19.8.** `(D_r, O_r)` as a dcpo with Scott-open observations. -/
def observed (hD : IsDominance ρ σ) : ObservedDcpo ρ σ where
  dcpo := R.completion
  obs := R.obs σ
  isObservation := R.obs_isObservation hD
  scott _ U hU := ((R.factors_obs_iff U).mp hU).1

/-- Lemma 19.8: `(D_r, O_r)` as an effective dcpo, by Theorem 13.5. -/
abbrev effective (hD : IsDominance ρ σ) : EffectiveDcpo ρ σ :=
  EffectiveDcpo.ofObservedDcpo.obj (R.observed hD)

/-- **Lemma 19.8.** `(D_r, O_r)` is an effective continuous dcpo. -/
def effectiveContinuous (hD : IsDominance ρ σ) : ContinuousEffectiveDcpo ρ σ :=
  ⟨R.effective hD, R.continuous⟩

/-- The coordinate family `{(I, a) | I(a)}` on `D_r × B`. -/
def coordinateFamily : Subobject (R.rounded.carrier ⊗ R.B.carrier) :=
  pull (lift (snd _ _) (fst _ _ ≫ R.locus.arrow)) (Ideal.family R.B)

theorem holds_coordinateFamily (I : Γ ⟶ R.rounded.carrier) (a : Γ ⟶ R.B.carrier) :
    Family.Holds R.coordinateFamily I a ↔ R.Mem a I := by
  change (pull _ _).Factors (lift I a) ↔ _
  rw [holds_pull, comp_lift, lift_snd, lift_fst_assoc]

/-- The coordinate opens `δ_a(I) = I(a)`, uniformly in `a`, as a map `B → Up(D_r)`. -/
def coordinate : R.B.carrier ⟶ (Upper.obj R.rounded).carrier :=
  Upper.encode R.rounded R.coordinateFamily (by
    intro T a I J hIJ hI
    rw [holds_coordinateFamily] at hI ⊢
    have h := (R.rounded_relates I J).mp hIJ (𝟙 _) a (by simpa only [Category.id_comp] using hI)
    simpa only [Category.id_comp] using h)

@[simp] theorem mem_coordinate (a : Γ ⟶ R.B.carrier) (I : Γ ⟶ R.rounded.carrier) :
    Upper.Mem R.rounded I (a ≫ R.coordinate) ↔ R.Mem a I := by
  rw [coordinate, Upper.mem_encode, holds_coordinateFamily]

/-- Lemma 19.8: coordinate evaluation preserves directed unions. -/
theorem coordinate_isScott : Upper.IsScott R.completion R.coordinate := by
  apply Upper.ext
  intro T e K
  rw [← Category.assoc, Upper.mem_comap, ← Category.assoc, Upper.mem_dagger]
  change Upper.Mem R.rounded (K ≫ R.sup.arrow) (e ≫ R.coordinate) ↔ Locally T (fun V d =>
    ∃ p : V ⟶ R.rounded.carrier, Ideal.Mem R.rounded p (d ≫ K) ∧
      Upper.Mem R.rounded p (d ≫ e ≫ R.coordinate))
  rw [mem_coordinate, mem_sup]
  constructor
  · exact fun h => h.map fun _ d ⟨I, hI, haI⟩ => ⟨I, hI, by
      rw [← Category.assoc, mem_coordinate]; exact haI⟩
  · exact fun h => h.map fun _ d ⟨I, hI, haI⟩ => ⟨I, hI, by
      rwa [← Category.assoc, mem_coordinate] at haI⟩

/-- Lemma 19.8: the trace of `δ_a` is `ρ(a, -)`. -/
@[simp] theorem mem_trace_coordinate (a b : Γ ⟶ R.B.carrier) :
    Upper.Mem R.B b (a ≫ R.coordinate ≫ R.traceMap.arrow) ↔ R.Approx a b := by
  rw [← Category.assoc, mem_traceMap, mem_coordinate, mem_basic]

/-- **Lemma 19.8.** For an effective basis each coordinate open belongs to `O_r`,
uniformly in `a`. -/
theorem coordinate_mem_obs (hR : R.IsEffective σ) : (R.obs σ).Factors R.coordinate := by
  refine (R.factors_obs_iff _).mpr ⟨R.coordinate_isScott, ?_⟩
  rw [SemidecidableUpper.factors_uppers_iff]
  intro T e p
  have h : Points.value R.B p (e ≫ R.coordinate ≫ R.traceMap.arrow) =
      pull (lift e p) R.relation :=
    eq_of_holds fun _ k => by
      rw [Points.factors_value, holds_pull, comp_lift, relation_holds, ← Category.assoc k e,
        mem_trace_coordinate]
  rw [h]
  exact hR.admissible e p

theorem coordinate_mem_obs_at (hR : R.IsEffective σ) (a : Γ ⟶ R.B.carrier) :
    (R.obs σ).Factors (a ≫ R.coordinate) :=
  holds_precomp (R.coordinate_mem_obs hR) a

end AbstractBasis

end EffectiveDomainTheory
