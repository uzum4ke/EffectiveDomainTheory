import EffectiveDomainTheory.Foundations.InternalLogic

/-!
# The finite-hit image and dominance

The image represents *locally presented* streams, not chosen streams. The descent lemmas
also apply to other presentations of the same truth-value subobject.
-/

noncomputable section

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality InternalLogic

variable {C : Type u} [Category.{v} C] [Regular C] {Ω : C}
variable {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}
variable {U V X Y : C}

/-- Semidecidability can be checked on a regular cover. -/
theorem admissible_of_cover (q : U ⟶ X) [IsRegularEpi q] (P : Subobject X)
    (h : Admissible ρ σ ((Subobject.pullback q).obj P)) : Admissible ρ σ P := by
  obtain ⟨g, hg⟩ := (admissible_iff_factor ..).mp h
  apply (admissible_iff_factor ..).mpr
  apply EffectiveTopos.exists_desc_of_mono q σ.arrow g (ρ.homEquiv.symm P)
  apply ρ.homEquiv.injective
  have hq : ρ.homEquiv (q ≫ ρ.homEquiv.symm P) = (Subobject.pullback q).obj P :=
    (classified_comp ρ q _).trans
      (congrArg (Subobject.pullback q).obj (ρ.homEquiv.apply_symm_apply P))
  exact (congrArg ρ.homEquiv hg).trans ((ρ.homEquiv.apply_symm_apply _).trans hq.symm)

/-- The named partial predicate depends only on its classified subobject. -/
theorem admissible_descend_iff (q : U ⟶ X) [IsRegularEpi q] (P : Subobject X) :
    Admissible ρ σ ((Subobject.pullback q).obj P) ↔ Admissible ρ σ P :=
  ⟨admissible_of_cover q P, admissible_pullback ρ σ q⟩

/-- The finite-hit map for a chosen evaluation and numerical projection. These
can be the chosen product/exponential or an isomorphic presentation of them. -/
def finiteHitAlong (ρ : SubobjectRepresentableBy Ω) {IndexStream Streams Bit : C}
    (projection : IndexStream ⟶ Streams) (evaluation : IndexStream ⟶ Bit)
    (trueBit : Subobject Bit) : Streams ⟶ Ω :=
  ρ.homEquiv.symm ((Subobject.«exists» projection).obj
    ((Subobject.pullback evaluation).obj trueBit))

/-- The canonical stream observation `α ↦ ∃ n, α(n) = true`. -/
def finiteHit [CartesianMonoidalCategory C] [MonoidalClosed C]
    (ρ : SubobjectRepresentableBy Ω) (N : C) {Bit : C} (trueBit : Subobject Bit) :
    (ihom N).obj Bit ⟶ Ω :=
  finiteHitAlong ρ (snd N ((ihom N).obj Bit)) ((ihom.ev N).app Bit) trueBit

theorem finiteHit_in_context [CartesianMonoidalCategory C] [MonoidalClosed C]
    (N : C) {Bit : C} (trueBit : Subobject Bit) (s : X ⟶ (ihom N).obj Bit) :
    ρ.homEquiv (s ≫ finiteHit ρ N trueBit) =
      (Subobject.«exists» (snd N X)).obj
        ((Subobject.pullback (MonoidalClosed.uncurry s)).obj trueBit) := by
  let P : Subobject (N ⊗ (ihom N).obj Bit) :=
    (Subobject.pullback ((ihom.ev N).app Bit)).obj trueBit
  have h : ρ.homEquiv (finiteHit ρ N trueBit) =
      (Subobject.«exists» (snd N ((ihom N).obj Bit))).obj P :=
    ρ.homEquiv.apply_symm_apply _
  rw [classified_comp, h, EffectiveTopos.subobject_exists_beckChevalley
    (projection_pullback N s) P]
  change (Subobject.«exists» (snd N X)).obj
    ((Subobject.pullback (N ◁ s)).obj ((Subobject.pullback ((ihom.ev N).app Bit)).obj trueBit)) = _
  rw [← Subobject.pullback_comp, MonoidalClosed.uncurry_eq]

/-- The Rosolini object is the image of the observation map. -/
abbrev rosoliniImage (hit : X ⟶ Ω) : Subobject Ω := imageSubobject hit

abbrev IsRosoliniDominant [CartesianMonoidalCategory C] [MonoidalClosed C]
    (ρ : SubobjectRepresentableBy Ω) (N : C) {Bit : C} (trueBit : Subobject Bit) :=
  IsDominance ρ (rosoliniImage (finiteHit ρ N trueBit))

theorem classified_hit (hit : U ⟶ Ω) (a : X ⟶ U) :
    Admissible ρ (rosoliniImage hit) (ρ.homEquiv (a ≫ hit)) := by
  refine ⟨a ≫ factorThruImageSubobject hit, ?_⟩
  rw [Category.assoc, imageSubobject_arrow_comp]

/-- A Boolean decision is represented by a constant-in-time stream; this
includes the constantly true and constantly false decisions. -/
theorem admissible_of_decision [CartesianMonoidalCategory C] [MonoidalClosed C]
    (N : C) (zero : 𝟙_ C ⟶ N) {Bit : C} (trueBit : Subobject Bit) (b : X ⟶ Bit) :
    Admissible ρ (rosoliniImage (finiteHit ρ N trueBit)) ((Subobject.pullback b).obj trueBit) := by
  let s := MonoidalClosed.curry (snd N X ≫ b)
  have : IsSplitEpi (snd N X) :=
    IsSplitEpi.mk' ⟨lift (toUnit X ≫ zero) (𝟙 X), lift_snd _ _⟩
  have h := classified_hit (ρ := ρ) (finiteHit ρ N trueBit) s
  rw [finiteHit_in_context, MonoidalClosed.uncurry_curry, Subobject.pullback_comp,
    exists_pullback_cover] at h
  exact h

theorem finiteHit_top [CartesianMonoidalCategory C] [MonoidalClosed C]
    (N : C) (zero : 𝟙_ C ⟶ N) {Bit : C} (trueBit : Subobject Bit)
    (truePoint : 𝟙_ C ⟶ Bit) (isTrue : (Subobject.pullback truePoint).obj trueBit = ⊤) :
    Admissible ρ (rosoliniImage (finiteHit ρ N trueBit)) (⊤ : Subobject X) := by
  simpa only [Subobject.pullback_comp, isTrue, Subobject.pullback_top] using
    admissible_of_decision (ρ := ρ) N zero trueBit (toUnit X ≫ truePoint)

theorem finiteHit_bot [CartesianMonoidalCategory C] [MonoidalClosed C]
    [HasInitial C] [InitialMonoClass C]
    (N : C) (zero : 𝟙_ C ⟶ N) {Bit : C} (trueBit : Subobject Bit)
    (falsePoint : 𝟙_ C ⟶ Bit) (isFalse : (Subobject.pullback falsePoint).obj trueBit = ⊥) :
    Admissible ρ (rosoliniImage (finiteHit ρ N trueBit)) (⊥ : Subobject X) := by
  have adj : GaloisConnection ((Subobject.pullback (toUnit X)).obj) (forallAlong ρ (toUnit X)) :=
    fun P Q => forallAlong_adj ρ (toUnit X) Q P
  simpa only [Subobject.pullback_comp, isFalse, adj.l_bot] using
    admissible_of_decision (ρ := ρ) N zero trueBit (toUnit X ≫ falsePoint)

/-- Image membership is equivalent to a stream on a regular cover, without
requiring a section of the finite-hit image. -/
theorem admissible_iff_local_hit (hit : V ⟶ Ω) (P : Subobject X) :
    Admissible ρ (rosoliniImage hit) P ↔
      ∃ (T : C) (q : T ⟶ X), IsRegularEpi q ∧
        ∃ a : T ⟶ V, ρ.homEquiv (a ≫ hit) = (Subobject.pullback q).obj P := by
  constructor
  · rintro ⟨g, rfl⟩
    have : IsRegularEpi (factorThruImageSubobject hit) := by
      unfold factorThruImageSubobject
      infer_instance
    let rep := localRepresentative (factorThruImageSubobject hit) g
    refine ⟨rep.context, rep.cover, rep.isRegularEpi, rep.representative, ?_⟩
    rw [← classified_comp, ← Category.assoc, ← rep.comm, Category.assoc,
      imageSubobject_arrow_comp]
  · rintro ⟨T, q, hq, a, ha⟩
    apply admissible_of_cover (ρ := ρ) q P
    exact ha ▸ classified_hit hit a

/-- Binary operations on the *presenting* streams descend to truth values.
In particular, a stream for two local presentations suffices; no representative
of an element of σ is chosen globally. -/
theorem admissible_image_binary (hit : V ⟶ Ω)
    (op : ∀ {T : C}, Subobject T → Subobject T → Subobject T)
    (substitute : ∀ {T X : C} (q : T ⟶ X) (P Q : Subobject X),
      (Subobject.pullback q).obj (op P Q) =
        op ((Subobject.pullback q).obj P) ((Subobject.pullback q).obj Q))
    (streams : ∀ {T : C} (a b : T ⟶ V), ∃ c : T ⟶ V,
      ρ.homEquiv (c ≫ hit) = op (ρ.homEquiv (a ≫ hit)) (ρ.homEquiv (b ≫ hit)))
    {P Q : Subobject X}
    (hP : Admissible ρ (rosoliniImage hit) P) (hQ : Admissible ρ (rosoliniImage hit) Q) :
    Admissible ρ (rosoliniImage hit) (op P Q) := by
  obtain ⟨A, p, hp, a, ha⟩ := (admissible_iff_local_hit hit P).mp hP
  obtain ⟨B, q, hq, b, hb⟩ := (admissible_iff_local_hit hit Q).mp hQ
  let l := pullback.fst p q
  let r := pullback.snd p q
  let e := l ≫ p
  have he : e = r ≫ q := pullback.condition
  obtain ⟨c, hc⟩ := streams (l ≫ a) (r ≫ b)
  refine (admissible_iff_local_hit hit _).mpr ⟨_, e, inferInstance, c, ?_⟩
  rw [hc, substitute]
  congr 1
  · rw [Category.assoc, classified_comp, ha, Subobject.pullback_comp]
  · rw [Category.assoc, classified_comp, hb, he, Subobject.pullback_comp]

/-- For a Boolean disjunction gate, pointwise disjunction of streams presents
the join of their finite-hit predicates. The image closure is by local descent. -/
theorem finiteHit_sup [CartesianMonoidalCategory C] [MonoidalClosed C] [HasBinaryCoproducts C]
    (N : C) {Bit : C} (trueBit : Subobject Bit) (orGate : Bit ⊗ Bit ⟶ Bit)
    (gate : (Subobject.pullback orGate).obj trueBit =
      (Subobject.pullback (fst Bit Bit)).obj trueBit ⊔
        (Subobject.pullback (snd Bit Bit)).obj trueBit)
    {P Q : Subobject X}
    (hP : Admissible ρ (rosoliniImage (finiteHit ρ N trueBit)) P)
    (hQ : Admissible ρ (rosoliniImage (finiteHit ρ N trueBit)) Q) :
    Admissible ρ (rosoliniImage (finiteHit ρ N trueBit)) (P ⊔ Q) := by
  have pbSup {A B : C} (f : A ⟶ B) (P Q : Subobject B) :
      (Subobject.pullback f).obj (P ⊔ Q) =
        (Subobject.pullback f).obj P ⊔ (Subobject.pullback f).obj Q :=
    (show GaloisConnection ((Subobject.pullback f).obj) (forallAlong ρ f) from
      fun Q P => forallAlong_adj ρ f P Q).l_sup
  apply admissible_image_binary (finiteHit ρ N trueBit) (fun P Q => P ⊔ Q)
    (fun q P Q => pbSup q P Q) _ hP hQ
  intro T a b
  let l := MonoidalClosed.uncurry a
  let r := MonoidalClosed.uncurry b
  refine ⟨MonoidalClosed.curry (lift l r ≫ orGate), ?_⟩
  rw [finiteHit_in_context, finiteHit_in_context, finiteHit_in_context,
    MonoidalClosed.uncurry_curry, Subobject.pullback_comp, gate, pbSup,
    ← Subobject.pullback_comp, ← Subobject.pullback_comp, lift_fst, lift_snd]
  exact (Subobject.existsPullbackAdj (snd N T)).gc.l_sup

/-- A numerical enumeration of pairs lets one search two streams jointly.
This finite meet law does not require the stronger dependent dominance axiom. -/
theorem finiteHit_inf [CartesianMonoidalCategory C] [MonoidalClosed C]
    (N : C) (pairs : N ⟶ N ⊗ N) [IsRegularEpi pairs]
    {Bit : C} (trueBit : Subobject Bit) (andGate : Bit ⊗ Bit ⟶ Bit)
    (gate : (Subobject.pullback andGate).obj trueBit =
      (Subobject.pullback (fst Bit Bit)).obj trueBit ⊓
        (Subobject.pullback (snd Bit Bit)).obj trueBit)
    {P Q : Subobject X}
    (hP : Admissible ρ (rosoliniImage (finiteHit ρ N trueBit)) P)
    (hQ : Admissible ρ (rosoliniImage (finiteHit ρ N trueBit)) Q) :
    Admissible ρ (rosoliniImage (finiteHit ρ N trueBit)) (P ⊓ Q) := by
  have pbInf {A B : C} (f : A ⟶ B) (P Q : Subobject B) :
      (Subobject.pullback f).obj (P ⊓ Q) =
        (Subobject.pullback f).obj P ⊓ (Subobject.pullback f).obj Q :=
    (Subobject.existsPullbackAdj f).gc.u_inf
  apply admissible_image_binary (finiteHit ρ N trueBit) (fun P Q => P ⊓ Q)
    (fun q P Q => pbInf q P Q) _ hP hQ
  intro T a b
  let f := snd N T
  let p := N ◁ f
  let q := snd N (N ⊗ T)
  let e := pairs ▷ T ≫ (α_ N N T).hom
  let : IsRegularEpi (pairs ▷ T) := Regular.regularEpiIsStableUnderBaseChange.of_isPullback
    (firstProjection_pullback T pairs).flip (show IsRegularEpi pairs from inferInstance)
  let : IsRegularEpi e := (inferInstance : IsRegularEpi (pairs ▷ T ≫ (α_ N N T).hom))
  have he : f = e ≫ q ≫ f := by simp [f, e, q, Category.assoc]
  let Pa := (Subobject.pullback (MonoidalClosed.uncurry a)).obj trueBit
  let Qb := (Subobject.pullback (MonoidalClosed.uncurry b)).obj trueBit
  let evalPair := lift (e ≫ p ≫ MonoidalClosed.uncurry a)
    (e ≫ q ≫ MonoidalClosed.uncurry b)
  have test : (Subobject.pullback (evalPair ≫ andGate)).obj trueBit =
      (Subobject.pullback e).obj
        ((Subobject.pullback p).obj Pa ⊓ (Subobject.pullback q).obj Qb) := by
    rw [Subobject.pullback_comp, gate, pbInf, ← Subobject.pullback_comp,
      ← Subobject.pullback_comp, lift_fst, lift_snd]
    simp only [Pa, Qb, Subobject.pullback_comp, pbInf]
  refine ⟨MonoidalClosed.curry (evalPair ≫ andGate), ?_⟩
  rw [finiteHit_in_context, finiteHit_in_context, finiteHit_in_context,
    MonoidalClosed.uncurry_curry, test]
  change (Subobject.«exists» f).obj ((Subobject.pullback e).obj _) =
    (Subobject.«exists» f).obj Pa ⊓ (Subobject.«exists» f).obj Qb
  nth_rw 1 [he]
  rw [Subobject.exists_comp, exists_pullback_cover, Subobject.exists_comp]
  have exchange : (Subobject.«exists» q).obj ((Subobject.pullback p).obj Pa) =
      (Subobject.pullback f).obj ((Subobject.«exists» f).obj Pa) :=
    (EffectiveTopos.subobject_exists_beckChevalley (projection_pullback N f) Pa).symm
  rw [Regular.exists_inf_pullback_eq_exists_inf q _ Qb, exchange, inf_comm _ Qb,
    Regular.exists_inf_pullback_eq_exists_inf, inf_comm]

theorem dependent_admissible (D : IsDominance ρ σ) {P : Subobject X}
    {Q : Subobject (P : C)} (hP : Admissible ρ σ P) (hQ : Admissible ρ σ Q) :
    Admissible ρ σ (dependentExists P Q) := by
  rw [dependentExists_eq]
  exact D.comp Q.arrow P.arrow (by simpa only [Subobject.mk_arrow] using hQ)
    (by simpa only [Subobject.mk_arrow] using hP)

/-- Dependent conjunction and stability of classified monos under composition
are equivalent. Pullback stability is already supplied by the classifier. -/
theorem dominance_iff_dependent :
    IsDominance ρ σ ↔
      (∀ X : C, Admissible ρ σ (⊤ : Subobject X)) ∧
        (∀ {X : C} {P : Subobject X} {Q : Subobject (P : C)},
          Admissible ρ σ P → Admissible ρ σ Q → Admissible ρ σ (dependentExists P Q)) := by
  refine ⟨fun D => ⟨D.total, dependent_admissible D⟩, ?_⟩
  rintro ⟨total, dependent⟩
  refine ⟨total, ?_⟩
  intro A B X m n hm hn hM hN
  let P := Subobject.mk n
  let e := Subobject.underlyingIso n
  let Q := Subobject.mk (m ≫ e.inv)
  have hArrow : e.inv ≫ P.arrow = n := Subobject.underlyingIso_arrow n
  have hQ : Q = (Subobject.pullback e.hom).obj (Subobject.mk m) := by
    symm
    apply Subobject.pullback_obj_mk (f' := 𝟙 A)
    apply IsPullback.of_horiz_isIso
    constructor
    simp [e]
  have h := dependent hN (hQ.symm ▸ admissible_pullback ρ σ e.hom hM)
  rw [dependentExists_eq] at h
  have he : Subobject.mk (m ≫ n) = Subobject.mk (Q.arrow ≫ P.arrow) := by
    apply Subobject.mk_eq_mk_of_comm _ _ (Subobject.underlyingIso (m ≫ e.inv)).symm
    change (Subobject.underlyingIso (m ≫ e.inv)).inv ≫
      (Subobject.mk (m ≫ e.inv)).arrow ≫ P.arrow = _
    rw [← Category.assoc, Subobject.underlyingIso_arrow, Category.assoc, hArrow]
  exact he.symm ▸ h

theorem admissible_inf (D : IsDominance ρ σ) {P Q : Subobject X}
    (hP : Admissible ρ σ P) (hQ : Admissible ρ σ Q) : Admissible ρ σ (P ⊓ Q) := by
  have h := dependent_admissible D hQ (admissible_pullback ρ σ Q.arrow hP)
  change Admissible ρ σ ((Subobject.«exists» Q.arrow).obj
    ((Subobject.pullback Q.arrow).obj P)) at h
  rwa [Subobject.exists_pullback_eq_inf_of_mono, Subobject.mk_arrow] at h

end EffectiveDomainTheory
