import EffectiveDomainTheory.DomainTheory.EffectiveLimits
import EffectiveDomainTheory.Foundations.FiniteSums
import EffectiveDomainTheory.DomainTheory.LiftedDcpo

/-!
# Effective points of an initial observation structure (Proposition 14.4)

*Proposition 14.4.* "Given a finite family of Scott-continuous maps `f_i : D → E_i` into
effective dcpos, equip `D` with `O_D = clΣ{f_i* V | i, V ∈ O_{E_i}}`. This constructs an
effective dcpo and makes the following square cartesian:

  `Pt D → ∏_i Pt E_i` over `D → ∏_i E_i`, with the inclusions `j_D` and `∏_i j_{E_i}`."

The family is indexed by `Fin n`. The generators are the union, over the indices, of the inverse
images `f_i* V` of the observations of `E_i` (`Initial.generators`). For `n = 0` the union is
empty and the structure is the least one.

* `Initial.generators`, `Initial.mem_generators`, `Initial.generators_cases`: the tagged
  generators and their introduction and elimination rules.
* `Initial.observed`: `D` with `O_D = clΣ{f_i* V}`, an observed dcpo; `Initial.effective`: the
  effective dcpo (Theorem 13.5); `Initial.proj`: each `f_i` is effective.
* `Initial.homOfComponents`: a Scott map `g : X → D` all of whose composites `f_i g` are
  effective is effective, so `O_D` is the initial structure making the `f_i` effective.
* `Initial.isPullback`: **the cartesian square**, including the empty family.
-/

noncomputable section

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality IndexedLogic InternalLogic Upper Points ObservedDcpo

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω Γ Δ T : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}

namespace Initial

variable {n : ℕ} {D : Ideal.Algebra ρ} (E : Fin n → ObservedDcpo ρ σ) (f : ∀ i, D ⟶ (E i).dcpo)

/-- The inverse images `f_i* V` of the observations of `E_i`. -/
def pullbacks (i : Fin n) : Subobject (Upper.obj D.A).carrier :=
  (Subobject.«exists» ((E i).obs.arrow ≫ Upper.comap (f i).f)).obj ⊤

/-- The union of the inverse images over a list of indices. -/
def generatorsOf : List (Fin n) → Subobject (Upper.obj D.A).carrier
  | [] => Truth.falsum ρ _
  | i :: l => Truth.disj ρ (pullbacks E f i) (generatorsOf l)

/-- The tagged generators `{f_i* V | i, V ∈ O_{E_i}}`. -/
def generators : Subobject (Upper.obj D.A).carrier := generatorsOf E f (List.finRange n)

variable {E f}

theorem mem_generatorsOf {l : List (Fin n)} {i : Fin n} (hi : i ∈ l)
    {V : T ⟶ (Upper.obj (E i).dcpo.A).carrier} (hV : (E i).obs.Factors V) :
    (generatorsOf E f l).Factors (V ≫ Upper.comap (f i).f) := by
  induction l with
  | nil => cases hi
  | cons j l ih =>
    rcases List.mem_cons.mp hi with rfl | h
    · refine Truth.disj_inl _ ((holds_exists ..).mpr (Locally.here ⟨(E i).obs.factorThru V hV,
        ?_, holds_top _⟩))
      simp only [Category.id_comp, Subobject.factorThru_arrow_assoc]
    · exact Truth.disj_inr _ (ih h)

/-- Introduction: each `f_i* V` is a generator. -/
theorem mem_generators (i : Fin n) {V : T ⟶ (Upper.obj (E i).dcpo.A).carrier}
    (hV : (E i).obs.Factors V) : (generators E f).Factors (V ≫ Upper.comap (f i).f) :=
  mem_generatorsOf (List.mem_finRange i) hV

theorem generatorsOf_cases {l : List (Fin n)} {U : T ⟶ (Upper.obj D.A).carrier}
    (hU : (generatorsOf E f l).Factors U) {R : Subobject Δ} {w : T ⟶ Δ}
    (h : ∀ i ∈ l, ∀ ⦃S : C⦄ (e : S ⟶ T) (a : S ⟶ ((E i).obs : C)),
      a ≫ (E i).obs.arrow ≫ Upper.comap (f i).f = e ≫ U → R.Factors (e ≫ w)) :
    R.Factors w := by
  induction l generalizing T with
  | nil => exact ((Truth.holds_falsum ρ U).mp hU).factors _ _
  | cons i l ih =>
    refine FiniteSums.disj_cases hU (fun S e he => ?_) (fun S e he => ?_)
    · obtain ⟨_, d, _, a, ha, -⟩ := (holds_exists ..).mp he
      apply holds_of_cover d
      rw [← Category.assoc]
      exact h i List.mem_cons_self (d ≫ e) a (by rw [ha, Category.assoc])
    · exact ih he fun j hj S d a ha => by
        rw [← Category.assoc]
        exact h j (List.mem_cons_of_mem _ hj) (d ≫ e) a (by rw [ha, Category.assoc])

/-- Elimination: a property of the generators is checked on each `f_i* V`. -/
theorem generators_cases {U : T ⟶ (Upper.obj D.A).carrier} (hU : (generators E f).Factors U)
    {R : Subobject Δ} {w : T ⟶ Δ}
    (h : ∀ (i : Fin n) ⦃S : C⦄ (e : S ⟶ T) (a : S ⟶ ((E i).obs : C)),
      a ≫ (E i).obs.arrow ≫ Upper.comap (f i).f = e ≫ U → R.Factors (e ≫ w)) :
    R.Factors w :=
  generatorsOf_cases hU fun i _ => h i

/-- Inverse images of Scott opens are Scott open. -/
theorem generators_isScott ⦃T : C⦄ (U : T ⟶ (Upper.obj D.A).carrier)
    (hU : (generators E f).Factors U) : IsScott D U := by
  rw [← factors_scottLocus]
  refine generators_cases hU (R := scottLocus D) (w := U) fun i S e a ha => ?_
  rw [factors_scottLocus, ← ha, ← Category.assoc]
  exact IsScott.invImage _ ((E i).scott _ (Subobject.factors_comp_arrow _))

variable (E f)

/-- **Proposition 14.4.** `D` with `O_D = clΣ{f_i* V | i, V ∈ O_{E_i}}`. -/
abbrev observed : ObservedDcpo ρ σ :=
  ofGenerators D (generators E f) generators_isScott

/-- Proposition 14.4: the effective dcpo it constructs (Theorem 13.5). -/
abbrev effective : EffectiveDcpo ρ σ := EffectiveDcpo.ofObservedDcpo.obj (observed E f)

/-- Each `f_i` is effective. -/
def proj (i : Fin n) : observed E f ⟶ E i :=
  ⟨f i, fun _ _ hV => generator_mem (mem_generators i hV)⟩

@[simp] theorem proj_map (i : Fin n) : (proj E f i).map = f i := rfl

variable {E f}

/-- `O_D` is the initial structure making the `f_i` effective: a Scott map `g : X → D` with every
`f_i g` effective is effective. -/
def homOfComponents {X : ObservedDcpo ρ σ} (g : X.dcpo ⟶ D)
    (hg : ∀ i, ∃ k : X ⟶ E i, k.map = g ≫ f i) :
    X ⟶ observed E f :=
  homOfGenerators X g fun T V hV => by
    refine generators_cases hV (R := X.obs) (w := V ≫ Upper.comap g.f) fun i S e a ha => ?_
    obtain ⟨k, hk⟩ := hg i
    have hc : e ≫ V ≫ Upper.comap g.f = (a ≫ (E i).obs.arrow) ≫ Upper.comap k.map.f := by
      rw [hk, Monad.Algebra.comp_f, comap_comp, ← Category.assoc e, ← ha]
      simp only [Category.assoc]
    rw [hc]
    exact k.preserves _ (Subobject.factors_comp_arrow a)

@[simp] theorem homOfComponents_map {X : ObservedDcpo ρ σ} (g : X.dcpo ⟶ D)
    (hg : ∀ i, ∃ k : X ⟶ E i, k.map = g ≫ f i) : (homOfComponents g hg).map = g := rfl

/-! ## The cartesian square -/

variable (E f)

/-- `(Pt f_i)_i : Pt D → ∏_i Pt E_i`. -/
abbrev pointsTop : pointsFunctor.obj (observed E f) ⟶ ∏ᶜ fun i => pointsFunctor.obj (E i) :=
  Pi.lift fun i => pointsFunctor.map (proj E f i)

/-- `(f_i)_i : D → ∏_i E_i`. -/
abbrev carrierBottom : D.A.carrier ⟶ ∏ᶜ fun i => (E i).dcpo.A.carrier :=
  Pi.lift fun i => (f i).f.arrow

/-- `∏_i j_{E_i}`. -/
abbrev pointsRight : (∏ᶜ fun i => pointsFunctor.obj (E i)) ⟶ ∏ᶜ fun i => (E i).dcpo.A.carrier :=
  Limits.Pi.map fun i => (pts (E i)).arrow

theorem square_comm :
    pointsTop E f ≫ pointsRight E = (pts (observed E f)).arrow ≫ carrierBottom E f := by
  refine Pi.hom_ext _ _ fun i => ?_
  simp only [Category.assoc, Limits.Pi.map_π, Pi.lift_comp_π_assoc, Pi.lift_comp_π]
  exact pointsFunctor_map_arrow (proj E f i)

variable (hD : IsDominance ρ σ)
include hD

/-- Testing the generators: a family of `D` whose components are effective points is an
effective point. -/
theorem factors_pts {W : C} (x : W ⟶ D.A.carrier)
    (hx : ∀ i, (pts (E i)).Factors (x ≫ (f i).f.arrow)) : (pts (observed E f)).Factors x := by
  apply (factors_points_generated_iff hD _).mpr
  intro T e U hU
  have k : Family.Holds (sigmaLocus (σ := σ) x) U e := by
    change (sigmaLocus x).Factors (CartesianMonoidalCategory.lift U e)
    refine generators_cases hU (R := sigmaLocus x) (w := CartesianMonoidalCategory.lift U e)
      fun i S d a ha => ?_
    rw [comp_lift]
    change Family.Holds _ (d ≫ U) (d ≫ e)
    rw [holds_sigmaLocus, ← ha, ← Category.assoc, ← value_comap]
    obtain ⟨y, hy⟩ := (factors_iff_arrow _ _).mp (hx i)
    have hy' : ((d ≫ e) ≫ x) ≫ (f i).f.arrow = (d ≫ e ≫ y) ≫ (pts (E i)).arrow := by
      simp only [Category.assoc, hy]
    rw [hy']
    exact points_value (d ≫ e ≫ y) (Subobject.factors_comp_arrow a)
  exact (holds_sigmaLocus ..).mp k

/-- **Proposition 14.4: the square is cartesian.** For `n = 0` it says `Pt D = D` for the least
observation structure. -/
theorem isPullback :
    IsPullback (pointsTop E f) (pts (observed E f)).arrow (pointsRight E) (carrierBottom E f) := by
  refine ⟨⟨square_comm E f⟩, ⟨PullbackCone.IsLimit.mk _ (fun s => ?_) ?_ ?_ ?_⟩⟩
  · refine (pts (observed E f)).factorThru s.snd (factors_pts E f hD s.snd fun i => ?_)
    have e : s.fst ≫ pointsRight E ≫ Pi.π (fun i => (E i).dcpo.A.carrier) i =
        s.snd ≫ carrierBottom E f ≫ Pi.π (fun i => (E i).dcpo.A.carrier) i := by
      rw [← Category.assoc, s.condition, Category.assoc]
    simp only [Limits.Pi.map_π, Pi.lift_comp_π] at e
    rw [← e, ← Category.assoc]
    exact Subobject.factors_comp_arrow _
  · intro s
    refine Pi.hom_ext _ _ fun i => (cancel_mono (pts (E i)).arrow).mp ?_
    have e : s.fst ≫ pointsRight E ≫ Pi.π (fun i => (E i).dcpo.A.carrier) i =
        s.snd ≫ carrierBottom E f ≫ Pi.π (fun i => (E i).dcpo.A.carrier) i := by
      rw [← Category.assoc, s.condition, Category.assoc]
    simp only [Limits.Pi.map_π, Pi.lift_comp_π] at e
    simp only [Category.assoc, Pi.lift_comp_π_assoc, pointsFunctor_map_arrow, proj_map]
    rw [← Category.assoc, Subobject.factorThru_arrow]
    exact e.symm
  · intro s
    exact Subobject.factorThru_arrow _ _ _
  · intro s m _ h₂
    exact (cancel_mono (pts (observed E f)).arrow).mp (by rw [h₂, Subobject.factorThru_arrow])

end Initial

end EffectiveDomainTheory
