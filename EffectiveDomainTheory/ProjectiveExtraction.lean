import EffectiveTopos.Topos.Descent
import Mathlib.CategoryTheory.Subobject.Limits

/-!
# Projective extraction of witnesses (Part I, §5.3)

This file contains the categorical core of §5.3, in an arbitrary regular category. Projectivity
is taken relative to regular epimorphisms. The realizability instance, in which partitioned
assemblies are projective, is in `EffectiveDomainTheory.RelativeExtraction`.

* `extensional_cover_criterion`: **Proposition 5.9.** The comparison `∂̄ : P_R → P ×_X R` is a
  regular epimorphism exactly when there is an equality-transport operation
  `tr : P_R ×_{∂,P,d₀} E_P → P_R` with `∂ ∘ tr = d₁ ∘ π₂`.
* `ProofNames`: a proof-name presentation of a subobject `R ≤ X` over a cover `q : P → X`, a
  regular epimorphism from a projective object onto `P ×_X R`.
* `witness_extraction`, `witness_extraction_exists`: **Lemma 5.10.** An inclusion of relations
  holds exactly when there is a transformation of proof names over the context. For an
  existential conclusion, the transformation also returns the witness and its proof.
-/

noncomputable section

universe v u

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Regular C]

/-- `T` lifts along regular epimorphisms. -/
def RegularProjective (T : C) : Prop :=
  ∀ ⦃X Y : C⦄ (e : X ⟶ Y) [IsRegularEpi e] (f : T ⟶ Y), ∃ g : T ⟶ X, g ≫ e = f

omit [Regular C] in
theorem RegularProjective.of_iso {S T : C} (i : S ≅ T) (h : RegularProjective T) :
    RegularProjective S := by
  intro X Y e _ f
  obtain ⟨g, hg⟩ := h e (i.inv ≫ f)
  exact ⟨i.hom ≫ g, by rw [Category.assoc, hg, Iso.hom_inv_id_assoc]⟩

theorem isRegularEpi_comp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) [IsRegularEpi f]
    [IsRegularEpi g] : IsRegularEpi (f ≫ g) := by
  have : StrongEpi (f ≫ g) := strongEpi_comp f g
  infer_instance

theorem isRegularEpi_of_comp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) [IsRegularEpi (f ≫ g)] :
    IsRegularEpi g := by
  have : StrongEpi g := strongEpi_of_strongEpi f g
  infer_instance

instance isRegularEpi_factorThruImageSubobject {X Y : C} (f : X ⟶ Y) :
    IsRegularEpi (factorThruImageSubobject f) := by
  have : StrongEpi (factorThruImageSubobject f) := by
    unfold factorThruImageSubobject
    infer_instance
  infer_instance

/-- Base change of a regular epimorphism `e`, on the left factor of `e ≫ m = f`, along `q`. -/
theorem pullback_lift_regularEpi {A B X P : C} (e : A ⟶ B) [IsRegularEpi e] (m : B ⟶ X)
    (f : A ⟶ X) (hf : e ≫ m = f) (q : P ⟶ X) :
    IsRegularEpi (pullback.lift (pullback.fst f q ≫ e) (pullback.snd f q)
      (by rw [Category.assoc, hf, pullback.condition]) : pullback f q ⟶ pullback m q) := by
  subst hf
  have t : IsPullback (pullback.snd m q) (pullback.fst m q) q m :=
    (IsPullback.of_hasPullback m q).flip
  have s : IsPullback (pullback.lift (pullback.fst (e ≫ m) q ≫ e) (pullback.snd (e ≫ m) q)
      (by rw [Category.assoc, pullback.condition]) ≫ pullback.snd m q)
      (pullback.fst (e ≫ m) q) q (e ≫ m) := by
    rw [pullback.lift_snd]
    exact (IsPullback.of_hasPullback (e ≫ m) q).flip
  have sq := IsPullback.of_right s (pullback.lift_fst _ _ _) t
  exact Regular.regularEpiIsStableUnderBaseChange.of_isPullback sq.flip
    (show IsRegularEpi e from inferInstance)

/-! ### Proposition 5.9: the extensional cover criterion -/

section Criterion

variable {PR P X : C} (q : P ⟶ X) (d : PR ⟶ P)

/-- The interpreted relation `R ↪ X`, the regular image of `q ∂`. -/
abbrev interpretedRelation : Subobject X := imageSubobject (d ≫ q)

/-- The canonical comparison `∂̄ : P_R → P ×_X R`. -/
def coverComparison : PR ⟶ pullback q (interpretedRelation q d).arrow :=
  pullback.lift d (factorThruImageSubobject (d ≫ q)) (imageSubobject_arrow_comp _).symm

variable {E T : C} {d₀ d₁ : E ⟶ P} (hE : IsPullback d₀ d₁ q q)
  {π₁ : T ⟶ PR} {π₂ : T ⟶ E} (hT : IsPullback π₁ π₂ d d₀)

/-- The map `k : P_R ×_{∂,P,d₀} E_P → P ×_X R`. It sends a proof over a name `a`, together with
an equality of `a` with `a'`, to the same relation instance at `a'`. -/
def transportComparison : T ⟶ pullback q (interpretedRelation q d).arrow :=
  pullback.lift (π₂ ≫ d₁) (π₁ ≫ factorThruImageSubobject (d ≫ q)) (by
    simp only [Category.assoc, imageSubobject_arrow_comp]
    rw [← hE.w, ← reassoc_of% hT.w])

/-- Proposition 5.9: `k` is regular epic. Every element of `P ×_X R` is locally in its image. -/
theorem transportComparison_regularEpi : IsRegularEpi (transportComparison q d hE hT) := by
  let α : T ⟶ pullback (d ≫ q) q := pullback.lift π₁ (π₂ ≫ d₁) (by
    simp only [Category.assoc]
    rw [reassoc_of% hT.w, hE.w])
  let σ : pullback (d ≫ q) q ⟶ T :=
    hT.lift (pullback.fst _ _) (hE.lift (pullback.fst _ _ ≫ d) (pullback.snd _ _)
      (by rw [Category.assoc]; exact pullback.condition)) (by rw [hE.lift_fst])
  have hσ : σ ≫ α = 𝟙 _ := by
    apply pullback.hom_ext <;> simp [α, σ]
  have : IsSplitEpi α := ⟨⟨σ, hσ⟩⟩
  let β := pullback.lift (pullback.fst (d ≫ q) q ≫ factorThruImageSubobject (d ≫ q))
    (pullback.snd (d ≫ q) q) (by
      rw [Category.assoc, imageSubobject_arrow_comp, pullback.condition])
  have : IsRegularEpi β :=
    pullback_lift_regularEpi _ (interpretedRelation q d).arrow (d ≫ q)
      (imageSubobject_arrow_comp _) q
  have hk : transportComparison q d hE hT =
      α ≫ β ≫ (pullbackSymmetry (interpretedRelation q d).arrow q).hom := by
    apply pullback.hom_ext <;> simp [transportComparison, α, β]
  rw [hk]
  have : IsRegularEpi (β ≫ (pullbackSymmetry (interpretedRelation q d).arrow q).hom) :=
    isRegularEpi_comp _ _
  exact isRegularEpi_comp _ _

include hE hT in
/-- Proposition 5.9, transport implies cover: if `k = ∂̄ ∘ tr` with `k` regular epic, then
`∂̄` is regular epic. -/
theorem coverComparison_regularEpi_of_transport (tr : T ⟶ PR) (htr : tr ≫ d = π₂ ≫ d₁) :
    IsRegularEpi (coverComparison q d) := by
  have hk : tr ≫ coverComparison q d = transportComparison q d hE hT := by
    apply pullback.hom_ext
    · simp [coverComparison, transportComparison, htr]
    · rw [← cancel_mono (interpretedRelation q d).arrow]
      simp only [coverComparison, transportComparison, Category.assoc, pullback.lift_snd,
        imageSubobject_arrow_comp]
      rw [reassoc_of% htr, reassoc_of% hT.w, hE.w]
  have := transportComparison_regularEpi q d hE hT
  have : IsRegularEpi (tr ≫ coverComparison q d) := by rw [hk]; infer_instance
  exact isRegularEpi_of_comp tr _

include hE hT in
/-- Proposition 5.9, cover implies transport, when `T` is projective. Lift `k` through `∂̄`. -/
theorem exists_transport_of_coverComparison (hproj : RegularProjective T)
    [IsRegularEpi (coverComparison q d)] : ∃ tr : T ⟶ PR, tr ≫ d = π₂ ≫ d₁ := by
  obtain ⟨tr, htr⟩ := hproj (coverComparison q d) (transportComparison q d hE hT)
  refine ⟨tr, ?_⟩
  have := congrArg (· ≫ pullback.fst _ _) htr
  simpa [coverComparison, transportComparison] using this

include hE hT in
/-- **Proposition 5.9** (Extensional cover criterion). -/
theorem extensional_cover_criterion (hproj : RegularProjective T) :
    IsRegularEpi (coverComparison q d) ↔ ∃ tr : T ⟶ PR, tr ≫ d = π₂ ≫ d₁ :=
  ⟨fun _ => exists_transport_of_coverComparison q d hE hT hproj,
    fun ⟨tr, htr⟩ => coverComparison_regularEpi_of_transport q d hE hT tr htr⟩

end Criterion

/-! ### Proof-name presentations and Lemma 5.10 -/

section ProofNames

/-- A proof-name presentation of `R ≤ X` over the cover `q : P → X`. It is a regular epimorphism
from a projective object onto `P ×_X R`. It keeps witnesses for membership rather than only
its external support. -/
structure ProofNames {P X : C} (q : P ⟶ X) (R : Subobject X) where
  /-- The object of proof names. -/
  obj : C
  projective : RegularProjective obj
  /-- The cover of `P ×_X R`. -/
  cover : obj ⟶ ((Subobject.pullback q).obj R : C)
  isRegularEpi : IsRegularEpi cover

attribute [instance] ProofNames.isRegularEpi

variable {P X : C} {q : P ⟶ X}

/-- The endpoint map `∂ : P_R → P`, sending a proof name to its carrier names. -/
def ProofNames.endpoint {R : Subobject X} (N : ProofNames q R) : N.obj ⟶ P :=
  N.cover ≫ ((Subobject.pullback q).obj R).arrow

/-- **Lemma 5.10** (Witness extraction). An internal implication `R ⇒ S` holds exactly when
there is a transformation of proof names over the context. -/
theorem witness_extraction [IsRegularEpi q] {R S : Subobject X} (NR : ProofNames q R)
    (NS : ProofNames q S) :
    R ≤ S ↔ ∃ t : NR.obj ⟶ NS.obj, t ≫ NS.endpoint = NR.endpoint := by
  constructor
  · intro h
    obtain ⟨t, ht⟩ := NR.projective NS.cover
      (NR.cover ≫ Subobject.ofLE _ _ ((Subobject.pullback q).monotone h))
    refine ⟨t, ?_⟩
    simp [ProofNames.endpoint, reassoc_of% ht]
  · rintro ⟨t, ht⟩
    apply EffectiveTopos.subobject_le_of_pullback_le q
    obtain ⟨l, hl⟩ := EffectiveTopos.exists_desc_of_mono NR.cover
      ((Subobject.pullback q).obj S).arrow (t ≫ NS.cover)
      ((Subobject.pullback q).obj R).arrow (by simpa [ProofNames.endpoint] using ht)
    exact Subobject.le_of_comm l hl

/-- Forgetting the `y`-endpoint of a proof name for `S(x, y)` gives a proof-name presentation of
any `E ≤ X` covered by `S`. The proof name still contains the witness name. -/
def ProofNames.forget {Px Py X Y : C} {qx : Px ⟶ X} {qy : Py ⟶ Y} [IsRegularEpi qy]
    {S : Subobject (X ⨯ Y)} (N : ProofNames (prod.map qx qy) S) (E : Subobject X)
    (e : (S : C) ⟶ E) [IsRegularEpi e] (he : e ≫ E.arrow = S.arrow ≫ prod.fst) :
    ProofNames qx E := by
  let iS := Subobject.isPullback (prod.map qx qy) S
  let V₁ := ((Subobject.pullback (prod.map qx qy)).obj S : C)
  let a₁ : V₁ ⟶ Px ⨯ Py := ((Subobject.pullback (prod.map qx qy)).obj S).arrow
  let π₁ : V₁ ⟶ S := Subobject.pullbackπ (prod.map qx qy) S
  have w₁ : π₁ ≫ S.arrow ≫ prod.fst = (a₁ ≫ prod.fst) ≫ qx := by
    rw [reassoc_of% iS.w]; simp [a₁]
  let m₁₂ : V₁ ⟶ pullback (S.arrow ≫ prod.fst) qx := pullback.lift π₁ (a₁ ≫ prod.fst) w₁
  have sq : IsPullback (a₁ ≫ prod.snd) m₁₂ qy
      (pullback.fst (S.arrow ≫ prod.fst) qx ≫ S.arrow ≫ prod.snd) := by
    have hcomm : (a₁ ≫ prod.snd) ≫ qy =
        m₁₂ ≫ pullback.fst (S.arrow ≫ prod.fst) qx ≫ S.arrow ≫ prod.snd := by
      simp only [m₁₂, pullback.lift_fst_assoc]
      rw [reassoc_of% iS.w]; simp [a₁]
    refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk (fst := a₁ ≫ prod.snd) (snd := m₁₂) hcomm
      (fun s => iS.lift (s.snd ≫ pullback.fst _ _) (prod.lift (s.snd ≫ pullback.snd _ _) s.fst)
        (by
          apply prod.hom_ext
          · simp [pullback.condition]
          · simp [s.condition]))
      (fun s => by simp [a₁]) (fun s => by
        apply pullback.hom_ext
        · simp [m₁₂, π₁]
        · simp [m₁₂, a₁]) (fun s m h₁ h₂ => ?_))
    apply (cancel_mono a₁).mp
    simp only [a₁, IsPullback.lift_snd]
    apply prod.hom_ext
    · simp only [Category.assoc, prod.lift_fst]
      rw [← h₂]; simp [m₁₂, a₁]
    · simpa using h₁
  have : IsRegularEpi m₁₂ :=
    Regular.regularEpiIsStableUnderBaseChange.of_isPullback sq
      (show IsRegularEpi qy from inferInstance)
  let m₂₃ : pullback (S.arrow ≫ prod.fst) qx ⟶ pullback E.arrow qx :=
    pullback.lift (pullback.fst _ qx ≫ e) (pullback.snd _ qx)
      (by rw [Category.assoc, he, pullback.condition])
  have : IsRegularEpi m₂₃ := pullback_lift_regularEpi e E.arrow _ he qx
  let m₃₄ := (Subobject.isPullback qx E).isoPullback.inv
  have : IsRegularEpi (m₂₃ ≫ m₃₄) := isRegularEpi_comp _ _
  have : IsRegularEpi (m₁₂ ≫ m₂₃ ≫ m₃₄) := isRegularEpi_comp _ _
  exact ⟨N.obj, N.projective, N.cover ≫ m₁₂ ≫ m₂₃ ≫ m₃₄, isRegularEpi_comp _ _⟩

theorem ProofNames.forget_obj {Px Py X Y : C} {qx : Px ⟶ X} {qy : Py ⟶ Y} [IsRegularEpi qy]
    {S : Subobject (X ⨯ Y)} (N : ProofNames (prod.map qx qy) S) (E : Subobject X)
    (e : (S : C) ⟶ E) [IsRegularEpi e] (he : e ≫ E.arrow = S.arrow ≫ prod.fst) :
    (N.forget E e he).obj = N.obj := rfl

theorem ProofNames.forget_endpoint {Px Py X Y : C} {qx : Px ⟶ X} {qy : Py ⟶ Y}
    [IsRegularEpi qy] {S : Subobject (X ⨯ Y)} (N : ProofNames (prod.map qx qy) S)
    (E : Subobject X) (e : (S : C) ⟶ E) [IsRegularEpi e]
    (he : e ≫ E.arrow = S.arrow ≫ prod.fst) :
    (N.forget E e he).endpoint = N.endpoint ≫ prod.fst := by
  simp [ProofNames.forget, ProofNames.endpoint]

/-- The existential clause: forgetting the `y`-endpoint presents `∃ y, S(x, y)`. -/
def ProofNames.exists {Px Py X Y : C} {qx : Px ⟶ X} {qy : Py ⟶ Y} [IsRegularEpi qy]
    {S : Subobject (X ⨯ Y)} (N : ProofNames (prod.map qx qy) S) :
    ProofNames qx (imageSubobject (S.arrow ≫ prod.fst)) :=
  N.forget _ (factorThruImageSubobject _) (imageSubobject_arrow_comp _)

theorem ProofNames.exists_endpoint {Px Py X Y : C} {qx : Px ⟶ X} {qy : Py ⟶ Y}
    [IsRegularEpi qy] {S : Subobject (X ⨯ Y)} (N : ProofNames (prod.map qx qy) S) :
    N.exists.endpoint = N.endpoint ≫ prod.fst :=
  N.forget_endpoint _ _ _

/-- **Lemma 5.10**, existential conclusion. `R(x) ⇒ ∃ y, S(x, y)` holds exactly when there is a
transformation from proof names of `R` to proof names of `S` over the `x`-names. Composed with
the `y`-endpoint, it also returns a name of the witness `y`. -/
theorem witness_extraction_exists {Px Py X Y : C} {qx : Px ⟶ X} {qy : Py ⟶ Y}
    [IsRegularEpi qx] [IsRegularEpi qy] {R : Subobject X} {S : Subobject (X ⨯ Y)}
    (NR : ProofNames qx R) (NS : ProofNames (prod.map qx qy) S) :
    R ≤ (Subobject.exists prod.fst).obj S ↔
      ∃ t : NR.obj ⟶ NS.obj, t ≫ NS.endpoint ≫ prod.fst = NR.endpoint := by
  rw [Subobject.exists_eq_imageSubobject, witness_extraction NR NS.exists,
    NS.exists_endpoint]
  rfl

end ProofNames

end EffectiveDomainTheory
