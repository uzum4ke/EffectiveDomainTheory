import EffectiveDomainTheory.DomainTheory.ObservationStructures
import EffectiveDomainTheory.OrderTheory.ScottTrace

/-!
# The lifted ideal completion (§13: Theorem 13.3, Definition 13.4)

The extension `U ↦ U†`, `U†(I) ⇔ ∃ p ∈ I. U(p)`, is an arrow `Up(P) → Up(Idl P)`. By
the trace identity it has the retraction `y*`, so it identifies `Up(P)` with its image.
It preserves constants, finite meets and unions; the meet case uses directedness and the
union case is existential interchange. The three identities (13.2),

  `(Tf)*(V†) = (f*V)†`,   `y*(U†) = U`,   `μ*(U†) = (U†)†`,

are proved as equations of arrows, so they hold in every context.

For an observed preorder `(P, O_P)`, `O_P† = {U† | U ∈ O_P}` is the image of `O_P`
under `dagger`. It is an observation structure on `Idl P`: an overt subfamily of `O_P†`
is carried back to an overt subfamily of `O_P` by the retraction (an image, hence overt).
Ordinary ideal completion therefore lifts to a KZ monad `T̂` on `OPreΣ(E)`, strictly over
the forgetful functor. Its algebras are the effective dcpos. The ideals themselves are
not restricted: every internal ideal is retained.
-/

noncomputable section

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality IndexedLogic InternalLogic

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω Γ Δ : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}

namespace Upper

variable (P : OmegaCat ρ) {Q : OmegaCat ρ}

/-- The extension of upper predicates to ideals, `U†(I) ⇔ ∃ p ∈ I. U(p)`. -/
def dagger : (obj P).carrier ⟶ (obj (Ideal.obj P)).carrier :=
  encode (Ideal.obj P) (Scott.extension P (family P)) (Scott.extension_open P (family P)).upper

theorem mem_dagger (I : Γ ⟶ (Ideal.obj P).carrier) (U : Γ ⟶ (obj P).carrier) :
    Mem (Ideal.obj P) I (U ≫ dagger P) ↔ Locally Γ (fun T e =>
      ∃ p : T ⟶ P.carrier, Ideal.Mem P p (e ≫ I) ∧ Mem P p (e ≫ U)) := by
  rw [dagger, mem_encode, Scott.holds_extension]

variable {P}

theorem dagger_intro {I : Γ ⟶ (Ideal.obj P).carrier} {U : Γ ⟶ (obj P).carrier}
    {p : Γ ⟶ P.carrier} (hp : Ideal.Mem P p I) (hU : Mem P p U) :
    Mem (Ideal.obj P) I (U ≫ dagger P) :=
  (mem_dagger P I U).mpr (Locally.here ⟨p, by simpa only [Category.id_comp] using hp,
    by simpa only [Category.id_comp] using hU⟩)

variable (P)

/-- The trace identity `y*(U†) = U` of (13.2). -/
theorem dagger_comap_yoneda : dagger P ≫ comap (Ideal.yoneda P) = 𝟙 (obj P).carrier :=
  ext P fun _ e p => by
    rw [← Category.assoc, mem_comap, mem_dagger, Category.comp_id]
    constructor
    · rintro ⟨_, d, _, q, hq, hU⟩
      rw [← Category.assoc, Ideal.mem_yoneda] at hq
      exact Family.reflect d (upper P hq hU)
    · intro h
      exact Locally.here ⟨p, by rw [Category.id_comp, Ideal.mem_yoneda]; exact P.refl p,
        by rwa [Category.id_comp]⟩

@[reassoc (attr := simp)]
theorem dagger_comap_yoneda' : dagger P ≫ comap (Ideal.yoneda P) = 𝟙 (obj P).carrier :=
  dagger_comap_yoneda P

instance : Mono (dagger P) := mono_of_mono_fac (dagger_comap_yoneda P)

theorem constant_dagger : constant P ≫ dagger P = constant (Ideal.obj P) :=
  ext (Ideal.obj P) fun _ e I => by
    rw [← Category.assoc, mem_dagger, mem_constant]
    constructor
    · rintro ⟨_, d, _, p, _, hp⟩
      rw [← Category.assoc, mem_constant] at hp
      exact holds_of_cover d hp
    · intro ht
      exact (Ideal.inhabited _ I).map fun _ d ⟨p, hp⟩ => ⟨p, hp, by
        rw [← Category.assoc, mem_constant]
        exact holds_precomp ht d⟩

theorem top_dagger : top P ≫ dagger P = top (Ideal.obj P) :=
  ext (Ideal.obj P) fun _ e I => by
    rw [← Category.assoc, mem_dagger]
    refine ⟨fun _ => mem_top _ I e, fun _ => ?_⟩
    exact (Ideal.inhabited _ I).map fun _ d ⟨p, hp⟩ => ⟨p, hp, by
      rw [← Category.assoc]
      exact mem_top P p _⟩

variable {P}

theorem dagger_monotone {I : Γ ⟶ (Ideal.obj P).carrier} {U V : Γ ⟶ (obj P).carrier}
    (h : ∀ ⦃T : C⦄ (e : T ⟶ Γ) (p : T ⟶ P.carrier), Mem P p (e ≫ U) → Mem P p (e ≫ V))
    (hU : Mem (Ideal.obj P) I (U ≫ dagger P)) : Mem (Ideal.obj P) I (V ≫ dagger P) := by
  rw [mem_dagger] at hU ⊢
  exact hU.map fun _ e ⟨p, hp, hpU⟩ => ⟨p, hp, h e p hpU⟩

theorem meet_dagger_intro {I : Γ ⟶ (Ideal.obj P).carrier} {U V : Γ ⟶ (obj P).carrier}
    (hU : Mem (Ideal.obj P) I (U ≫ dagger P)) (hV : Mem (Ideal.obj P) I (V ≫ dagger P)) :
    Mem (Ideal.obj P) I ((lift U V ≫ meet P) ≫ dagger P) := by
  rw [mem_dagger] at hU
  obtain ⟨S, d, _, p, hp, hUp⟩ := hU
  apply Family.reflect d
  have hV' := Family.reindex d hV
  change Mem (Ideal.obj P) (d ≫ I) (d ≫ V ≫ dagger P) at hV'
  rw [← Category.assoc, mem_dagger] at hV'
  obtain ⟨S', d', _, q, hq, hVq⟩ := hV'
  apply Family.reflect d'
  obtain ⟨S'', d'', _, z, hz, hpz, hqz⟩ := Ideal.directed _ (Ideal.mem_reindex _ hp d') hq
  apply Family.reflect d''
  change Mem (Ideal.obj P) (d'' ≫ d' ≫ d ≫ I) (d'' ≫ d' ≫ d ≫ (lift U V ≫ meet P) ≫ dagger P)
  have e : d'' ≫ d' ≫ d ≫ (lift U V ≫ meet P) ≫ dagger P =
      (lift (d'' ≫ d' ≫ d ≫ U) (d'' ≫ d' ≫ d ≫ V) ≫ meet P) ≫ dagger P := by
    simp only [comp_lift_assoc, Category.assoc]
  rw [e]
  refine dagger_intro (p := z) (by simpa only [Category.assoc] using hz) ?_
  rw [mem_meet]
  refine ⟨upper P hpz ?_, upper P hqz ?_⟩
  · simpa only [Category.assoc] using Family.reindex (d'' ≫ d') hUp
  · simpa only [Category.assoc] using Family.reindex d'' hVq

theorem meet_dagger (U V : Γ ⟶ (obj P).carrier) :
    (lift U V ≫ meet P) ≫ dagger P = lift (U ≫ dagger P) (V ≫ dagger P) ≫ meet (Ideal.obj P) :=
  ext (Ideal.obj P) fun _ e I => by
    have hl : e ≫ (lift U V ≫ meet P) ≫ dagger P =
        (lift (e ≫ U) (e ≫ V) ≫ meet P) ≫ dagger P := by
      simp only [comp_lift_assoc, Category.assoc]
    have hr : e ≫ lift (U ≫ dagger P) (V ≫ dagger P) ≫ meet (Ideal.obj P) =
        lift ((e ≫ U) ≫ dagger P) ((e ≫ V) ≫ dagger P) ≫ meet (Ideal.obj P) := by
      simp only [comp_lift_assoc, Category.assoc]
    rw [hl, hr, mem_meet]
    constructor
    · intro h
      refine ⟨dagger_monotone (fun _ d p hp => ?_) h, dagger_monotone (fun _ d p hp => ?_) h⟩
      · rw [comp_lift_assoc, mem_meet] at hp
        exact hp.1
      · rw [comp_lift_assoc, mem_meet] at hp
        exact hp.2
    · exact fun ⟨hU, hV⟩ => meet_dagger_intro hU hV

/-- Unions are preserved: `(⋁ S)† = ⋁ {U† | U ∈ S}`, by existential interchange. -/
theorem union_dagger (S : Subobject ((obj P).carrier ⊗ Γ)) :
    union P S ≫ dagger P = union (Ideal.obj P) (Family.image (dagger P) S) :=
  ext (Ideal.obj P) fun _ e I => by
    rw [← Category.assoc, mem_dagger, mem_union_image]
    constructor
    · intro h
      refine h.bind fun _ d ⟨p, hp, hpU⟩ => ?_
      rw [← Category.assoc, mem_union] at hpU
      exact hpU.map fun _ d' ⟨U, hU, hpU'⟩ => ⟨U, by simpa only [Category.assoc] using hU,
        dagger_intro (by simpa only [Category.assoc] using Ideal.mem_reindex _ hp d') hpU'⟩
    · intro h
      refine h.bind fun _ d ⟨U, hU, hIU⟩ => ?_
      rw [mem_dagger] at hIU
      exact hIU.map fun _ d' ⟨p, hp, hpU⟩ => ⟨p, by simpa only [Category.assoc] using hp, by
        rw [← Category.assoc, mem_union]
        exact Locally.here ⟨d' ≫ U, by
          simpa only [Category.id_comp, Category.assoc] using Family.reindex d' hU,
          by simpa only [Category.id_comp] using hpU⟩⟩

/-- The first identity of (13.2): `(Tf)*(V†) = (f*V)†`. Upperness eliminates the
lower-image witness. -/
theorem dagger_lowerImage (f : P ⟶ Q) :
    dagger Q ≫ comap (Ideal.completionFunctor.map f) = comap f ≫ dagger P :=
  ext (Ideal.obj P) fun _ e I => by
    rw [← Category.assoc, mem_comap, mem_dagger, ← Category.assoc, mem_dagger]
    constructor
    · intro h
      refine h.bind fun _ d ⟨q, hq, hqV⟩ => ?_
      rw [← Category.assoc, Ideal.mem_lowerImage] at hq
      exact hq.map fun _ d' ⟨p, hp, hqp⟩ => ⟨p, by simpa only [Category.assoc] using hp, by
        rw [← Category.assoc, mem_comap]
        exact upper Q hqp (by simpa only [Category.assoc] using Family.reindex d' hqV)⟩
    · intro h
      exact h.map fun _ d ⟨p, hp, hpV⟩ => ⟨p ≫ f.arrow, by
        rw [← Category.assoc]
        exact Ideal.mem_lowerImage_of_mem f hp, by
        rw [← Category.assoc, mem_comap] at hpV
        exact hpV⟩

/-- The third identity of (13.2): `μ*(U†) = (U†)†`. -/
theorem dagger_union (P : OmegaCat ρ) :
    dagger P ≫ comap (Ideal.completionMonad.μ.app P) = dagger P ≫ dagger (Ideal.obj P) :=
  ext (Ideal.obj (Ideal.obj P)) fun _ e K => by
    rw [← Category.assoc, mem_comap, mem_dagger, ← Category.assoc, mem_dagger]
    constructor
    · intro h
      refine h.bind fun _ d ⟨p, hp, hpU⟩ => ?_
      rw [← Category.assoc, Ideal.mem_union] at hp
      exact hp.map fun _ d' ⟨I, hI, hpI⟩ => ⟨I, by simpa only [Category.assoc] using hI,
        by
          rw [← Category.assoc]
          exact dagger_intro hpI (by simpa only [Category.assoc] using Family.reindex d' hpU)⟩
    · intro h
      refine h.bind fun _ d ⟨I, hI, hIU⟩ => ?_
      rw [← Category.assoc, mem_dagger] at hIU
      exact hIU.map fun _ d' ⟨p, hp, hpU⟩ => ⟨p, by
        rw [← Category.assoc, Ideal.mem_union]
        exact Locally.here ⟨d' ≫ I, by
          simpa only [Category.id_comp, Category.assoc] using Ideal.mem_reindex _ hI d',
          by simpa only [Category.id_comp] using hp⟩,
        by simpa only [Category.assoc] using hpU⟩

variable (P)

/-- `O† = {U† | U ∈ O}`, the image of `O` under `dagger`. -/
def daggerObs (O : Subobject (obj P).carrier) : Subobject (obj (Ideal.obj P)).carrier :=
  (Subobject.«exists» (dagger P)).obj O

variable {P}

theorem factors_daggerObs {O : Subobject (obj P).carrier}
    (W : Γ ⟶ (obj (Ideal.obj P)).carrier) :
    (daggerObs P O).Factors W ↔ ∃ U : Γ ⟶ (obj P).carrier, O.Factors U ∧ U ≫ dagger P = W := by
  rw [daggerObs, holds_exists]
  constructor
  · rintro ⟨_, e, _, a, ha, hO⟩
    have hea : e ≫ W ≫ comap (Ideal.yoneda P) = a := by
      rw [← Category.assoc, ← ha, Category.assoc, dagger_comap_yoneda, Category.comp_id]
    refine ⟨W ≫ comap (Ideal.yoneda P), holds_of_cover e (by rwa [hea]), ?_⟩
    apply (cancel_epi e).mp
    rw [← Category.assoc, hea, ha]
  · rintro ⟨U, hU, rfl⟩
    exact Locally.here ⟨U, (Category.id_comp _).symm, hU⟩

theorem dagger_mem_daggerObs {O : Subobject (obj P).carrier} {U : Γ ⟶ (obj P).carrier}
    (h : O.Factors U) : (daggerObs P O).Factors (U ≫ dagger P) :=
  (factors_daggerObs _).mpr ⟨U, h, rfl⟩

theorem daggerObs_fixed {O : Subobject (obj P).carrier} {W : Γ ⟶ (obj (Ideal.obj P)).carrier}
    (h : (daggerObs P O).Factors W) : W ≫ comap (Ideal.yoneda P) ≫ dagger P = W := by
  obtain ⟨U, _, rfl⟩ := (factors_daggerObs _).mp h
  simp only [Category.assoc, dagger_comap_yoneda'_assoc]

/-- Theorem 13.3, (13.1): `O_P†` is an observation structure on `Idl P`. -/
theorem daggerObs_isObservation {O : Subobject (obj P).carrier}
    (hO : IsObservationStructure σ P O) :
    IsObservationStructure σ (Ideal.obj P) (daggerObs P O) where
  constant j s := (holds_globalFamily ..).mpr ((factors_daggerObs _).mpr
    ⟨s ≫ σ.arrow ≫ constant P, (holds_globalFamily ..).mp (hO.constant j s),
      by rw [Category.assoc, Category.assoc, constant_dagger]⟩)
  top j := (holds_globalFamily ..).mpr ((factors_daggerObs _).mpr
    ⟨toUnit _ ≫ top P, (holds_globalFamily ..).mp (hO.top j),
      by rw [Category.assoc, top_dagger]⟩)
  meet j U V hU hV := by
    obtain ⟨U₀, hU₀, rfl⟩ := (factors_daggerObs _).mp ((holds_globalFamily ..).mp hU)
    obtain ⟨V₀, hV₀, rfl⟩ := (factors_daggerObs _).mp ((holds_globalFamily ..).mp hV)
    exact (holds_globalFamily ..).mpr ((factors_daggerObs _).mpr
      ⟨lift U₀ V₀ ≫ meet P, (holds_globalFamily ..).mp
        (hO.meet j ((holds_globalFamily ..).mpr hU₀) ((holds_globalFamily ..).mpr hV₀)),
        meet_dagger U₀ V₀⟩)
  union j S hS ho := by
    have mem : ∀ ⦃T' : C⦄ (e : T' ⟶ _) (W : T' ⟶ (obj (Ideal.obj P)).carrier),
        Family.Holds S W e → (daggerObs P O).Factors W :=
      fun _ e W h => (holds_globalFamily ..).mp (hS e W h)
    have hS' : ∀ ⦃T' : C⦄ (e : T' ⟶ _) (U : T' ⟶ (obj P).carrier),
        Family.Holds (Family.image (comap (Ideal.yoneda P)) S) U e →
          Family.Holds (globalFamily O) U (e ≫ j) := by
      intro T' e U hU
      obtain ⟨_, d, _, W, hW, hSW⟩ := (Family.holds_image ..).mp hU
      obtain ⟨U₀, hU₀, rfl⟩ := (factors_daggerObs _).mp (mem _ _ hSW)
      rw [Category.assoc, dagger_comap_yoneda, Category.comp_id] at hW
      rw [holds_globalFamily]
      exact holds_of_cover d (by rw [← hW]; exact hU₀)
    have hu := (holds_globalFamily ..).mp (hO.union j _ hS' (ho.image _))
    have hfix : Family.image (comap (Ideal.yoneda P) ≫ dagger P) S = S := by
      apply Matrix.eq_of_pairs
      intro T' W t
      change Family.Holds _ W t ↔ Family.Holds S W t
      rw [Family.holds_image]
      constructor
      · rintro ⟨_, d, _, a, ha, hSa⟩
        rw [daggerObs_fixed (mem _ _ hSa)] at ha
        exact Family.reflect d (by rw [← ha]; exact hSa)
      · intro h
        exact Locally.here ⟨W, by rw [daggerObs_fixed (mem _ _ h), Category.id_comp],
          by rwa [Category.id_comp]⟩
    apply (holds_globalFamily ..).mpr
    apply (factors_daggerObs _).mpr
    refine ⟨union P (Family.image (comap (Ideal.yoneda P)) S), hu, ?_⟩
    rw [union_dagger, ← Family.image_comp, hfix]

end Upper

open Upper in
/-- The object part of the lifted completion (13.1): `T̂(P, O_P) = (Idl P, O_P†)`. -/
abbrev ObservedPreorder.completion (X : ObservedPreorder ρ σ) : ObservedPreorder ρ σ :=
  ⟨Ideal.obj X.carrier, daggerObs X.carrier X.obs, daggerObs_isObservation X.isObservation⟩

namespace ObservedPreorder

open Upper

/-- Theorem 13.3: the lifted completion functor on `OPreΣ(E)`. -/
abbrev completionFunctor : ObservedPreorder ρ σ ⥤ ObservedPreorder ρ σ where
  obj := completion
  map {X Y} f := ⟨Ideal.completionFunctor.map f.map, fun _ V hV => by
    obtain ⟨V₀, hV₀, rfl⟩ := (factors_daggerObs _).mp hV
    refine (factors_daggerObs _).mpr ⟨V₀ ≫ comap f.map, f.preserves V₀ hV₀, ?_⟩
    exact (Category.assoc _ _ _).trans ((congrArg (V₀ ≫ ·) (dagger_lowerImage f.map).symm).trans
      (Category.assoc _ _ _).symm)⟩
  map_id X := hom_ext (Ideal.completionFunctor.map_id X.carrier)
  map_comp f g := hom_ext (Ideal.completionFunctor.map_comp f.map g.map)

/-- Theorem 13.3: the lifted KZ monad `T̂` on `OPreΣ(E)`. -/
abbrev completionMonad : Monad (ObservedPreorder ρ σ) where
  toFunctor := completionFunctor
  η := { app X := ⟨Ideal.yoneda X.carrier, fun _ V hV => by
           obtain ⟨V₀, hV₀, rfl⟩ := (factors_daggerObs _).mp hV
           show X.obs.Factors ((V₀ ≫ dagger X.carrier) ≫ comap (Ideal.yoneda X.carrier))
           rw [Category.assoc, dagger_comap_yoneda, Category.comp_id]
           exact hV₀⟩
         naturality X Y f := hom_ext (Ideal.completionMonad.η.naturality f.map) }
  μ := { app X := ⟨Ideal.completionMonad.μ.app X.carrier, fun _ V hV => by
           obtain ⟨V₀, hV₀, rfl⟩ := (factors_daggerObs _).mp hV
           show (daggerObs (Ideal.obj X.carrier) (daggerObs X.carrier X.obs)).Factors
             ((V₀ ≫ dagger X.carrier) ≫ comap (Ideal.completionMonad.μ.app X.carrier))
           rw [Category.assoc, dagger_union, ← Category.assoc]
           exact dagger_mem_daggerObs (dagger_mem_daggerObs hV₀)⟩
         naturality X Y f := hom_ext (Ideal.completionMonad.μ.naturality f.map) }
  assoc X := hom_ext (Ideal.completionMonad.assoc X.carrier)
  left_unit X := hom_ext (Ideal.completionMonad.left_unit X.carrier)
  right_unit X := hom_ext (Ideal.completionMonad.right_unit X.carrier)

/-- The forgetful functor strictly preserves the monad. -/
theorem forget_completion :
    completionFunctor ⋙ forget = forget (ρ := ρ) (σ := σ) ⋙ Ideal.completionFunctor :=
  rfl

@[simp] theorem completionMonad_η_map (X : ObservedPreorder ρ σ) :
    (completionMonad.η.app X).map = Ideal.yoneda X.carrier := rfl

@[simp] theorem completionMonad_μ_map (X : ObservedPreorder ρ σ) :
    (completionMonad.μ.app X).map = Ideal.completionMonad.μ.app X.carrier := rfl

@[simp] theorem completionMonad_map_map {X Y : ObservedPreorder ρ σ} (f : X ⟶ Y) :
    (completionMonad.map f).map = Ideal.completionFunctor.map f.map := rfl

/-- The KZ inequality, inherited through the faithful forgetful functor. -/
theorem kockZoeberlein (X : ObservedPreorder ρ σ) :
    completionMonad.map (completionMonad.η.app X) ≤ completionMonad.η.app (completionMonad.obj X) :=
  Ideal.kockZoeberlein X.carrier

end ObservedPreorder

/-- Definition 13.4: an effective dcpo is an algebra of the lifted completion. -/
abbrev EffectiveDcpo (ρ : SubobjectRepresentableBy Ω) (σ : Subobject Ω) :=
  (ObservedPreorder.completionMonad (ρ := ρ) (σ := σ)).Algebra

instance (D E : EffectiveDcpo ρ σ) : Preorder (D ⟶ E) where
  le f g := f.f ≤ g.f
  le_refl f := le_refl f.f
  le_trans _ _ _ h k := le_trans h k

end EffectiveDomainTheory
