import EffectiveDomainTheory.PartialFunctions.AbstractRice
import EffectiveDomainTheory.DomainTheory.SierpinskiDomain

/-!
# Effective decisions are constant (Theorem 32.2, second part)

*Theorem 32.2, "in particular".* Every effective decision `D → 2` on an effective dcpo with an
effective least element is constant, where `2` is discrete and carries the observations `Σ^2`.

* **Discrete dcpos.** The discrete order on an object `A` (`OmegaCat.discrete`) is a dcpo: an
  ideal of a discrete order is an inhabited subsingleton (`DiscreteDcpo.eq_of_mem`), so the
  membership relation is total and single-valued, and its unique value is the supremum
  (`DiscreteDcpo.sup`, by `InternalLogic.uniqueValue`). Ideal suprema are left adjoint to
  principal ideals (`DiscreteDcpo.dcpo`).
* Every upper predicate on a discrete dcpo is Scott open (`DiscreteDcpo.isScott`). Taking all
  `Σ`-valued predicates as observations gives an observed dcpo (`DiscreteDcpo.observed`), whose
  underlying order is discrete (`DiscreteDcpo.observed_isDiscrete`).
* **`2`.** The ambient category has no coproducts in general, so `2` is the object of decidable
  truth values (`Two.obj`), here with the discrete order and observations `Σ^2`
  (`DiscreteDcpo.two`).
* **Theorem 32.2.** For `D` with an effective least element, `C(1, 2) ≅ C(D, 2)` on hom-objects
  (`DiscreteDcpo.decisionIso`), and every effective decision `d : D → 2` is constant,
  `d = d(⊥) ∘ !` (`DiscreteDcpo.decision_const`).
* Read on observations, a pointed domain has no nonconstant observational partition: if
  `U ∧ V = ⊥` and `U ∨ V = ⊤` then `U(x) ⇔ U(⊥)` (`ObservedDcpo.partition_const`).
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality IndexedLogic InternalLogic OmegaCat

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω Γ Δ T : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}

namespace DiscreteDcpo

variable (ρ) (A : C)

/-- The membership relation `{(a, I) | a ∈ I}` of the ideals of the discrete order on `A`. -/
abbrev members : Subobject (A ⊗ (Ideal.obj (discrete ρ A)).carrier) :=
  Ideal.family (discrete ρ A)

/-- The projection of the membership relation to the ideals. -/
abbrev source : (members ρ A : C) ⟶ (Ideal.obj (discrete ρ A)).carrier :=
  (members ρ A).arrow ≫ snd _ _

/-- The projection of the membership relation to `A`. -/
abbrev value : (members ρ A : C) ⟶ A := (members ρ A).arrow ≫ fst _ _

variable {ρ A}

/-- Two members of an ideal of a discrete order are equal. -/
theorem eq_of_mem {I : Γ ⟶ (Ideal.obj (discrete ρ A)).carrier} {a b : Γ ⟶ A}
    (ha : Ideal.Mem (discrete ρ A) a I) (hb : Ideal.Mem (discrete ρ A) b I) : a = b := by
  obtain ⟨S, e, he, z, -, hz1, hz2⟩ := Ideal.directed (discrete ρ A) ha hb
  rw [discrete_relates] at hz1 hz2
  have := he
  exact (cancel_epi e).mp (hz1.trans hz2.symm)

theorem mem_of_factors (m : Γ ⟶ (members ρ A : C)) :
    Ideal.Mem (discrete ρ A) (m ≫ value ρ A) (m ≫ source ρ A) := by
  change (members ρ A).Factors (lift _ _)
  have h : lift (m ≫ value ρ A) (m ≫ source ρ A) = m ≫ (members ρ A).arrow := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  rw [h]
  exact Subobject.factors_comp_arrow m

/-- The membership relation is single-valued. -/
instance mono_source : Mono (source ρ A) where
  right_cancellation {T} m n h := by
    have hm := mem_of_factors m
    have hn := mem_of_factors n
    rw [← h] at hn
    have hv := eq_of_mem hm hn
    apply (cancel_mono (members ρ A).arrow).mp
    apply CartesianMonoidalCategory.hom_ext
    · simpa only [Category.assoc] using hv
    · simpa only [Category.assoc] using h

/-- The membership relation is total, because ideals are inhabited. -/
instance isRegularEpi_source : IsRegularEpi (source ρ A) := by
  obtain ⟨S, e, he, a, ha⟩ :=
    Ideal.inhabited (discrete ρ A) (𝟙 (Ideal.obj (discrete ρ A)).carrier)
  rw [Category.comp_id] at ha
  obtain ⟨m, hm⟩ : ∃ m : S ⟶ (members ρ A : C), m ≫ source ρ A = e :=
    ⟨(members ρ A).factorThru (lift a e) ha, by
      simp only [source, Subobject.factorThru_arrow_assoc, lift_snd]⟩
  have : IsRegularEpi (m ≫ source ρ A) := by
    rw [hm]
    exact he
  have : StrongEpi (source ρ A) := strongEpi_of_strongEpi m (source ρ A)
  infer_instance

variable (ρ A)

/-- The supremum of an ideal of a discrete order: its unique member. -/
def sup : (Ideal.obj (discrete ρ A)).carrier ⟶ A := uniqueValue (source ρ A) (value ρ A)

variable {ρ A}

theorem eq_sup_of_mem {I : Γ ⟶ (Ideal.obj (discrete ρ A)).carrier} {a : Γ ⟶ A}
    (h : Ideal.Mem (discrete ρ A) a I) : a = I ≫ sup ρ A := by
  have h1 : (members ρ A).factorThru (lift a I) h ≫ source ρ A = I := by
    simp only [source, Subobject.factorThru_arrow_assoc, lift_snd]
  have h2 : (members ρ A).factorThru (lift a I) h ≫ value ρ A = a := by
    simp only [value, Subobject.factorThru_arrow_assoc, lift_fst]
  rw [← h1, Category.assoc, sup, uniqueValue_spec, h2]

theorem sup_mem (I : Γ ⟶ (Ideal.obj (discrete ρ A)).carrier) :
    Ideal.Mem (discrete ρ A) (I ≫ sup ρ A) I := by
  obtain ⟨S, e, he, a, ha⟩ := Ideal.inhabited (discrete ρ A) I
  have := he
  apply Ideal.mem_reflect (discrete ρ A) e
  rw [← Category.assoc, ← eq_sup_of_mem ha]
  exact ha

variable (ρ A)

/-- The supremum as an Ω-functor `Idl(A) → A`. -/
def supHom : Ideal.obj (discrete ρ A) ⟶ discrete ρ A :=
  OmegaFunctor.ofArrow (sup ρ A) (by
    intro T I K h
    rw [discrete_relates]
    have k := (Ideal.relates_iff ..).mp h (𝟙 T) (I ≫ sup ρ A)
      (by simpa only [Category.id_comp] using sup_mem I)
    simpa only [Category.id_comp] using eq_sup_of_mem k)

omit [MonoidalClosed C] in
theorem discrete_separated : (discrete ρ A).IsSeparated :=
  fun _ _ _ h _ => (discrete_relates ..).mp h

theorem supHom_adjoint : OmegaFunctor.IsAdjoint (supHom ρ A) (Ideal.yoneda (discrete ρ A)) := by
  apply (OmegaFunctor.isAdjoint_iff ..).mpr
  intro T I y
  change (discrete ρ A).relates (I ≫ sup ρ A) y ↔ _
  rw [discrete_relates, Ideal.relates_iff]
  constructor
  · intro h S e a ha
    rw [← Category.assoc, Ideal.mem_yoneda, discrete_relates, eq_sup_of_mem ha,
      Category.assoc, h]
  · intro h
    have k := h (𝟙 T) (I ≫ sup ρ A) (by simpa only [Category.id_comp] using sup_mem I)
    rw [Category.id_comp, Ideal.mem_yoneda, discrete_relates] at k
    exact k

/-- **The discrete dcpo** on `A`: the discrete order with suprema of ideals. -/
def dcpo : Ideal.Algebra ρ :=
  Ideal.algebraOfSup (supHom ρ A) (discrete_separated ρ A) (supHom_adjoint ρ A)

variable {ρ A}

/-- Every upper predicate on a discrete dcpo is Scott open. -/
theorem isScott (U : Γ ⟶ (Upper.obj (discrete ρ A)).carrier) : Upper.IsScott (dcpo ρ A) U := by
  change U ≫ Upper.comap (supHom ρ A) = U ≫ Upper.dagger (discrete ρ A)
  apply Upper.ext
  intro T e I
  rw [← Category.assoc, Upper.mem_comap, ← Category.assoc, Upper.mem_dagger]
  constructor
  · intro h
    refine Locally.here ⟨I ≫ sup ρ A, by simpa only [Category.id_comp] using sup_mem I, ?_⟩
    simp only [Category.id_comp]
    exact h
  · rintro ⟨S, d, hd, p, hp, hU⟩
    have := hd
    apply Family.reflect d
    change Upper.Mem (discrete ρ A) (d ≫ I ≫ sup ρ A) (d ≫ e ≫ U)
    rw [← Category.assoc, ← eq_sup_of_mem hp]
    simpa only [Category.assoc] using hU

variable (σ A) in
/-- The discrete dcpo on `A` carrying all `Σ`-valued predicates as observations. -/
def observed (hD : IsDominance ρ σ) : ObservedDcpo ρ σ where
  dcpo := dcpo ρ A
  obs := SemidecidableUpper.uppers σ (discrete ρ A)
  isObservation := SemidecidableUpper.uppers_isObservation hD (discrete ρ A)
  scott _ U _ := isScott U

theorem observed_isDiscrete (hD : IsDominance ρ σ) :
    ObservedDcpo.IsDiscrete (observed σ A hD) :=
  fun _ _ _ h => (discrete_relates ..).mp h

variable (σ) in
/-- `2`, the decidable truth values with the discrete order, carrying the observations `Σ^2`. -/
abbrev two (hD : IsDominance ρ σ) : ObservedDcpo ρ σ := observed σ (Two.obj ρ).carrier hD

variable {D : ObservedDcpo ρ σ}

/-- **Theorem 32.2** for `K = 2`: precomposition with `! : D → 1` is an isomorphism of
hom-objects `C(1, 2) ≅ C(D, 2)`. -/
def decisionIso (hD : IsDominance ρ σ) (hb : ObservedDcpo.HasEffectiveBottom D) :
    ObservedDcpo.homObject ObservedDcpo.terminal (two σ hD) ≅
      ObservedDcpo.homObject D (two σ hD) :=
  ObservedDcpo.riceIso (two σ hD) hb (observed_isDiscrete hD)

/-- **Theorem 32.2.** Every effective decision `D → 2` on an effective dcpo with an effective
least element is constant, with value `d(⊥)`. -/
theorem decision_const (hD : IsDominance ρ σ) (hb : ObservedDcpo.HasEffectiveBottom D)
    (d : D ⟶ two σ hD) : d = ObservedDcpo.toTerminal D ≫ hb.bot ≫ d :=
  ObservedDcpo.eq_const_of_discrete hb (observed_isDiscrete hD) d

end DiscreteDcpo

namespace ObservedDcpo

variable {D : ObservedDcpo ρ σ}

/-- Theorem 32.2 read on observations: a pointed domain has no nonconstant observational
partition. If `U ∧ V = ⊥` and `U ∨ V = ⊤`, then `U(x) ⇔ U(⊥)` for every `x`. Only upward
closure of `U` and `V` is used. -/
theorem partition_const (hb : HasEffectiveBottom D) {U V : Γ ⟶ (Upper.obj D.dcpo.A).carrier}
    (hdisj : ∀ ⦃T : C⦄ (e : T ⟶ Γ) (x : T ⟶ D.dcpo.A.carrier),
      Upper.Mem D.dcpo.A x (e ≫ U) → Upper.Mem D.dcpo.A x (e ≫ V) → Truth.Degenerate ρ T)
    (hcover : ∀ ⦃T : C⦄ (e : T ⟶ Γ) (x : T ⟶ D.dcpo.A.carrier), Locally T (fun _ d =>
      Upper.Mem D.dcpo.A (d ≫ x) (d ≫ e ≫ U) ∨ Upper.Mem D.dcpo.A (d ≫ x) (d ≫ e ≫ V)))
    (e : T ⟶ Γ) (x : T ⟶ D.dcpo.A.carrier) :
    Upper.Mem D.dcpo.A x (e ≫ U) ↔
      Upper.Mem D.dcpo.A (toUnit T ≫ hb.bot.map.f.arrow) (e ≫ U) := by
  constructor
  · intro hx
    obtain ⟨S, d, hd, h⟩ := hcover e (toUnit T ≫ hb.bot.map.f.arrow)
    have := hd
    apply Family.reflect d
    rcases h with h | h
    · exact h
    · have hle : D.dcpo.A.relates (d ≫ toUnit T ≫ hb.bot.map.f.arrow) (d ≫ x) := by
        rw [← Category.assoc, comp_toUnit]
        exact hb.bot_le (d ≫ x)
      have hU : Upper.Mem D.dcpo.A (d ≫ x) (d ≫ e ≫ U) := Family.reindex d hx
      exact (hdisj (d ≫ e) (d ≫ x) (by simpa only [Category.assoc] using hU)
        (by simpa only [Category.assoc] using Upper.upper _ hle h)).factors _ _
  · exact Upper.upper _ (hb.bot_le x)

end ObservedDcpo

end EffectiveDomainTheory
