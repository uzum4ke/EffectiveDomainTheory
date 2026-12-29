import EffectiveDomainTheory.Realizers.RelativeExtraction
import EffectiveDomainTheory.Realizers.RelativePartialElements
import EffectiveDomainTheory.Semidecidability.SemidecidabilityEff

/-!
# `Eff ≃ PAsm(K₁)_ex` (Definition 4.2)

The exact/lex completion of a category `𝒜` has as objects the **pseudo-equivalence relations** in
`𝒜`: pairs `R ⇉ P` which are reflexive, symmetric and transitive up to a map of `𝒜`, not
necessarily jointly monic. An arrow is a map `P → Q` which carries related elements to related
elements. Two such maps are the same arrow when a map `P → S` into the relation `S ⇉ Q` relates
them (`ExactLex`).

Let `y : 𝒜 → E` be a full and faithful functor into an exact category whose values are
regular-projective and cover every object. The quotient of the image of `y R ⇉ y P` gives a functor
`𝒜_ex → E` (`ExactLex.realize`), and it is an equivalence (`ExactLex.equivalence`). It is full
and faithful because maps out of `y P` lift through regular epimorphisms, and essentially surjective
because the kernel pair of a cover `y P ↠ Z` is itself covered. Sending `P` to its diagonal relation
embeds `𝒜` in `𝒜_ex` (`ExactLex.inclusion`), and there the equivalence is `y`
(`ExactLex.inclusionIso`).

The partitioned assemblies are full in `RT(B, A)`, are projective by the external choice of
the manuscript's remark on projectivity, and cover every object. Hence `RT(B, A) ≃ PAsm_ex`
(`Relative.partitionedEquivalence`), and `Eff ≃ PAsm(K₁)_ex` (`effPartitionedEquivalence`).
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v u₁ v₁ u₂ v₂

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open IndexedLogic InternalLogic
open EffectiveTopos

/-! ## The exact/lex completion -/

/-- **A pseudo-equivalence relation** `R ⇉ P`: an object of the exact/lex completion of `𝒜`. -/
structure ExactLex (𝒜 : Type u₁) [Category.{v₁} 𝒜] where
  /-- The object `P`. -/
  base : 𝒜
  /-- The object `R` of proofs that two elements are related. -/
  rel : 𝒜
  /-- The first element. -/
  fst : rel ⟶ base
  /-- The second element. -/
  snd : rel ⟶ base
  refl : ∃ r : base ⟶ rel, r ≫ fst = 𝟙 base ∧ r ≫ snd = 𝟙 base
  symm : ∃ s : rel ⟶ rel, s ≫ fst = snd ∧ s ≫ snd = fst
  trans : ∀ ⦃T : 𝒜⦄ (x y : T ⟶ rel), x ≫ snd = y ≫ fst →
    ∃ z : T ⟶ rel, z ≫ fst = x ≫ fst ∧ z ≫ snd = y ≫ snd

namespace ExactLex

section Category

variable {𝒜 : Type u₁} [Category.{v₁} 𝒜]

/-- Two generalized elements of `P` are related when a map into `R` relates them. -/
def Related (X : ExactLex 𝒜) {T : 𝒜} (a b : T ⟶ X.base) : Prop :=
  ∃ h : T ⟶ X.rel, h ≫ X.fst = a ∧ h ≫ X.snd = b

variable {X Y Z : ExactLex 𝒜} {S T : 𝒜}

theorem Related.refl (a : T ⟶ X.base) : X.Related a a := by
  obtain ⟨r, h₁, h₂⟩ := X.refl
  exact ⟨a ≫ r, by rw [Category.assoc, h₁, Category.comp_id],
    by rw [Category.assoc, h₂, Category.comp_id]⟩

theorem Related.symm {a b : T ⟶ X.base} (h : X.Related a b) : X.Related b a := by
  obtain ⟨s, h₁, h₂⟩ := X.symm
  obtain ⟨k, rfl, rfl⟩ := h
  exact ⟨k ≫ s, by rw [Category.assoc, h₁], by rw [Category.assoc, h₂]⟩

theorem Related.trans {a b c : T ⟶ X.base} (h : X.Related a b) (h' : X.Related b c) :
    X.Related a c := by
  obtain ⟨k, rfl, rfl⟩ := h
  obtain ⟨l, hl, rfl⟩ := h'
  exact X.trans k l hl.symm

theorem Related.of_eq {a b : T ⟶ X.base} (h : a = b) : X.Related a b := h ▸ Related.refl a

theorem Related.comp {a b : T ⟶ X.base} (h : X.Related a b) (e : S ⟶ T) :
    X.Related (e ≫ a) (e ≫ b) := by
  obtain ⟨k, rfl, rfl⟩ := h
  exact ⟨e ≫ k, Category.assoc _ _ _, Category.assoc _ _ _⟩

variable (X Y) in
/-- A map `P → Q` which carries related elements to related elements. -/
def Respects (f : X.base ⟶ Y.base) : Prop := Y.Related (X.fst ≫ f) (X.snd ≫ f)

theorem Respects.related {f : X.base ⟶ Y.base} (hf : Respects X Y f) {a b : T ⟶ X.base}
    (h : X.Related a b) : Y.Related (a ≫ f) (b ≫ f) := by
  obtain ⟨k, rfl, rfl⟩ := h
  rw [Category.assoc, Category.assoc]
  exact Related.comp hf k

/-- Two maps are the same arrow of the completion when a map into the relation relates them. -/
instance setoid (X Y : ExactLex 𝒜) : Setoid {f : X.base ⟶ Y.base // Respects X Y f} where
  r f g := Y.Related f.val g.val
  iseqv := ⟨fun f => Related.refl f.val, Related.symm, Related.trans⟩

theorem Related.comp_respects {f f' : X.base ⟶ Y.base} {g g' : Y.base ⟶ Z.base}
    (hg : Respects Y Z g) (h : Y.Related f f') (k : Z.Related g g') :
    Z.Related (f ≫ g) (f' ≫ g') := (hg.related h).trans (k.comp f')

/-- **The exact/lex completion** `𝒜_ex`. -/
instance category : Category (ExactLex 𝒜) where
  Hom X Y := Quotient (setoid X Y)
  id X := ⟦⟨𝟙 X.base, by
    rw [Respects, Category.comp_id, Category.comp_id]
    exact ⟨𝟙 _, Category.id_comp _, Category.id_comp _⟩⟩⟧
  comp {X Y Z} f g := Quotient.map₂ (fun f g => ⟨f.val ≫ g.val, by
      have k := g.property.related f.property
      rwa [Category.assoc, Category.assoc] at k⟩)
    (fun _ _ h g _ k => Related.comp_respects g.property h k) f g
  id_comp f := by
    induction f using Quotient.inductionOn with
    | h f => exact Quotient.sound (Related.of_eq (Category.id_comp f.val))
  comp_id f := by
    induction f using Quotient.inductionOn with
    | h f => exact Quotient.sound (Related.of_eq (Category.comp_id f.val))
  assoc f g h := by
    induction f using Quotient.inductionOn with
    | h f =>
    induction g using Quotient.inductionOn with
    | h g =>
    induction h using Quotient.inductionOn with
    | h h => exact Quotient.sound (Related.of_eq (Category.assoc f.val g.val h.val))

/-- The arrow of the completion given by a map which respects the relations. -/
def homMk (f : X.base ⟶ Y.base) (hf : Respects X Y f) : X ⟶ Y := ⟦⟨f, hf⟩⟧

theorem homMk_surjective (φ : X ⟶ Y) : ∃ f hf, homMk (X := X) (Y := Y) f hf = φ := by
  obtain ⟨⟨f, hf⟩, rfl⟩ := Quotient.exists_rep φ
  exact ⟨f, hf, rfl⟩

theorem homMk_eq_iff {f g : X.base ⟶ Y.base} (hf : Respects X Y f) (hg : Respects X Y g) :
    homMk f hf = homMk g hg ↔ Y.Related f g := Quotient.eq (r := setoid X Y)

/-- The object `P` of `𝒜` with its diagonal relation. -/
def diagonal (P : 𝒜) : ExactLex 𝒜 where
  base := P
  rel := P
  fst := 𝟙 P
  snd := 𝟙 P
  refl := ⟨𝟙 P, Category.comp_id _, Category.comp_id _⟩
  symm := ⟨𝟙 P, Category.comp_id _, Category.comp_id _⟩
  trans _ x _ h := ⟨x, rfl, h⟩

theorem diagonal_related {P T : 𝒜} (a b : T ⟶ P) : (diagonal P).Related a b ↔ a = b := by
  constructor
  · rintro ⟨h, h₁, h₂⟩
    exact h₁.symm.trans h₂
  · exact fun h => Related.of_eq h

variable (𝒜) in
/-- **The inclusion `𝒜 → 𝒜_ex`**, which sends `P` to its diagonal relation. -/
def inclusion : 𝒜 ⥤ ExactLex 𝒜 where
  obj := diagonal
  map {P Q} f := homMk (X := diagonal P) (Y := diagonal Q) f (Related.of_eq rfl)
  map_id _ := rfl
  map_comp _ _ := rfl

instance : (inclusion 𝒜).Full where
  map_surjective φ := by
    obtain ⟨f, _, h⟩ := homMk_surjective φ
    exact ⟨f, h⟩

instance : (inclusion 𝒜).Faithful where
  map_injective {_ _ f g} h :=
    (diagonal_related f g).mp ((homMk_eq_iff (Related.of_eq rfl) (Related.of_eq rfl)).mp h)

end Category

/-! ## Comparison with an exact category -/

section Comparison

variable {𝒜 : Type u₁} [Category.{v₁} 𝒜] {E : Type u₂} [Category.{v₂} E] [ExactCategory E]
variable [CartesianMonoidalCategory E] (y : 𝒜 ⥤ E)

/-- The relation which `R ⇉ P` presents: the image of `y R → y P × y P`. -/
def image (X : ExactLex 𝒜) : Subobject (y.obj X.base ⊗ y.obj X.base) :=
  (Subobject.«exists» (lift (y.map X.fst) (y.map X.snd))).obj ⊤

theorem factors_image (X : ExactLex 𝒜) {T : E} (a b : T ⟶ y.obj X.base) :
    (image y X).Factors (lift a b) ↔ Locally T (fun S e => ∃ c : S ⟶ y.obj X.rel,
      c ≫ y.map X.fst = e ≫ a ∧ c ≫ y.map X.snd = e ≫ b) := by
  rw [image, holds_exists]
  constructor
  · refine fun h => h.map fun S e ⟨c, hc, _⟩ => ⟨c, ?_, ?_⟩
    · have k := congrArg (· ≫ CartesianMonoidalCategory.fst _ _) hc
      simpa only [Category.assoc, lift_fst] using k
    · have k := congrArg (· ≫ CartesianMonoidalCategory.snd _ _) hc
      simpa only [Category.assoc, lift_snd] using k
  · refine fun h => h.map fun S e ⟨c, h₁, h₂⟩ => ⟨c, ?_, Subobject.top_factors _⟩
    rw [comp_lift, comp_lift, h₁, h₂]

variable [y.Full] [y.Faithful]
variable (hproj : ∀ P : 𝒜, RegularProjective (y.obj P))
variable (hcov : ∀ Z : E, ∃ (P : 𝒜) (q : y.obj P ⟶ Z), IsRegularEpi q)

include hproj in
/-- At elements of `𝒜` the image relation is the given one. -/
theorem factors_image_map (X : ExactLex 𝒜) {T : 𝒜} (a b : T ⟶ X.base) :
    (image y X).Factors (lift (y.map a) (y.map b)) ↔ X.Related a b := by
  rw [factors_image]
  constructor
  · rintro ⟨S, e, he, c, h₁, h₂⟩
    obtain ⟨s, hs⟩ := hproj T e (𝟙 _)
    refine ⟨y.preimage (s ≫ c), y.map_injective ?_, y.map_injective ?_⟩
    · rw [y.map_comp, y.map_preimage, Category.assoc, h₁, ← Category.assoc, hs, Category.id_comp]
    · rw [y.map_comp, y.map_preimage, Category.assoc, h₂, ← Category.assoc, hs, Category.id_comp]
  · rintro ⟨h, rfl, rfl⟩
    exact Locally.here ⟨y.map h, by rw [Category.id_comp, y.map_comp],
      by rw [Category.id_comp, y.map_comp]⟩

omit [y.Full] [y.Faithful] in
theorem image_refl (X : ExactLex 𝒜) {T : E} (a : T ⟶ y.obj X.base) :
    (image y X).Factors (lift a a) := by
  obtain ⟨r, h₁, h₂⟩ := X.refl
  refine (factors_image y X a a).mpr (Locally.here ⟨a ≫ y.map r, ?_, ?_⟩)
  · rw [Category.assoc, ← y.map_comp, h₁, y.map_id, Category.comp_id, Category.id_comp]
  · rw [Category.assoc, ← y.map_comp, h₂, y.map_id, Category.comp_id, Category.id_comp]

omit [y.Full] [y.Faithful] in
theorem image_symm (X : ExactLex 𝒜) {T : E} {a b : T ⟶ y.obj X.base}
    (h : (image y X).Factors (lift a b)) : (image y X).Factors (lift b a) := by
  obtain ⟨s, h₁, h₂⟩ := X.symm
  refine (factors_image y X b a).mpr (((factors_image y X a b).mp h).map
    fun S e ⟨c, hc, hc'⟩ => ⟨c ≫ y.map s, ?_, ?_⟩)
  · rw [Category.assoc, ← y.map_comp, h₁, hc']
  · rw [Category.assoc, ← y.map_comp, h₂, hc]

include hcov in
theorem image_trans (X : ExactLex 𝒜) {T : E} {a b c : T ⟶ y.obj X.base}
    (h : (image y X).Factors (lift a b)) (h' : (image y X).Factors (lift b c)) :
    (image y X).Factors (lift a c) := by
  refine (factors_image y X a c).mpr (((factors_image y X a b).mp h).bind
    fun S e ⟨k, hk, hk'⟩ => ?_)
  have h'' := holds_precomp h' e
  rw [comp_lift] at h''
  refine ((factors_image y X _ _).mp h'').bind fun V d ⟨l, hl, hl'⟩ => ?_
  obtain ⟨P, q, hq⟩ := hcov V
  obtain ⟨z, hz, hz'⟩ := X.trans (y.preimage (q ≫ d ≫ k)) (y.preimage (q ≫ l))
    (y.map_injective (by
      simp only [y.map_comp, y.map_preimage, Category.assoc, hk', hl]))
  refine ⟨_, q, hq, y.map z, ?_, ?_⟩
  · rw [← y.map_comp, hz, y.map_comp, y.map_preimage]
    simp only [Category.assoc, hk]
  · rw [← y.map_comp, hz', y.map_comp, y.map_preimage]
    simp only [Category.assoc, hl']

variable (X : ExactLex 𝒜)

/-- The two legs of the image relation. -/
abbrev legFst : (image y X : E) ⟶ y.obj X.base :=
  (image y X).arrow ≫ CartesianMonoidalCategory.fst _ _

@[inherit_doc legFst]
abbrev legSnd : (image y X : E) ⟶ y.obj X.base :=
  (image y X).arrow ≫ CartesianMonoidalCategory.snd _ _

omit [y.Full] [y.Faithful] in
theorem factors_legs {T : E} (w : T ⟶ (image y X : E)) :
    (image y X).Factors (lift (w ≫ legFst y X) (w ≫ legSnd y X)) := by
  rw [← comp_lift, ← comp_lift, lift_fst_snd, Category.comp_id]
  exact Subobject.factors_comp_arrow w

omit [y.Full] [y.Faithful] in
theorem factorThru_legFst {T : E} {a b : T ⟶ y.obj X.base}
    (h : (image y X).Factors (lift a b)) :
    (image y X).factorThru _ h ≫ legFst y X = a := by
  rw [legFst, ← Category.assoc, Subobject.factorThru_arrow, lift_fst]

omit [y.Full] [y.Faithful] in
theorem factorThru_legSnd {T : E} {a b : T ⟶ y.obj X.base}
    (h : (image y X).Factors (lift a b)) :
    (image y X).factorThru _ h ≫ legSnd y X = b := by
  rw [legSnd, ← Category.assoc, Subobject.factorThru_arrow, lift_snd]

/-- The image of a pseudo-equivalence relation is an equivalence relation of `E`. -/
def equivalenceRelation : CategoryTheory.EquivalenceRelation (legFst y X) (legSnd y X) :=
  have ht : (image y X).Factors (lift (pullback.fst (legSnd y X) (legFst y X) ≫ legFst y X)
      (pullback.snd (legSnd y X) (legFst y X) ≫ legSnd y X)) :=
    image_trans y hcov X (factors_legs y X _) (by
      rw [pullback.condition]
      exact factors_legs y X _)
  { right_cancellation := fun T f g h₁ h₂ => by
      refine (cancel_mono (image y X).arrow).mp (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
      · simpa only [Category.assoc] using h₁
      · simpa only [Category.assoc] using h₂
    r := (image y X).factorThru _ (image_refl y X (𝟙 _))
    reflexivity₁ := factorThru_legFst y X _
    reflexivity₂ := factorThru_legSnd y X _
    s := (image y X).factorThru _ (image_symm y X (by
      have h := factors_legs y X (𝟙 _)
      rwa [Category.id_comp, Category.id_comp] at h))
    symmetry₁ := factorThru_legFst y X _
    symmetry₂ := factorThru_legSnd y X _
    c := PullbackCone.mk _ _ pullback.condition
    isLimit := pullbackIsPullback _ _
    t := (image y X).factorThru _ ht
    transitivity₁ := factorThru_legFst y X _
    transitivity₂ := factorThru_legSnd y X _ }

/-- The quotient of the image relation, with its universal property. -/
def quotient : EffectiveEquivalenceRelation (legFst y X) (legSnd y X) :=
  ExactCategory.quotient (equivalenceRelation y hcov X)

/-- The object of `E` presented by a pseudo-equivalence relation. -/
def object : E := (quotient y hcov X).B

/-- The cover `y P ↠ y P / R`. -/
def cover : y.obj X.base ⟶ object y hcov X := (quotient y hcov X).π

instance : IsRegularEpi (cover y hcov X) := by
  unfold cover
  infer_instance

variable {X} {Y Z : ExactLex 𝒜}

/-- Elements have the same class exactly when the image relation relates them. -/
theorem comp_cover_eq_iff {T : E} (a b : T ⟶ y.obj X.base) :
    a ≫ cover y hcov X = b ≫ cover y hcov X ↔ (image y X).Factors (lift a b) := by
  have hk := (quotient y hcov X).isKernelPair
  constructor
  · intro h
    have k := factors_legs y X (hk.lift a b h)
    rwa [hk.lift_fst, hk.lift_snd] at k
  · intro h
    have k := congrArg ((image y X).factorThru _ h ≫ ·) hk.w
    have h₁ := congrArg (· ≫ cover y hcov X) (factorThru_legFst y X h)
    have h₂ := congrArg (· ≫ cover y hcov X) (factorThru_legSnd y X h)
    exact h₁.symm.trans (((Category.assoc _ _ _).trans k).trans
      ((Category.assoc _ _ _).symm.trans h₂))

include hproj in
theorem map_cover_eq_iff {T : 𝒜} (a b : T ⟶ X.base) :
    y.map a ≫ cover y hcov X = y.map b ≫ cover y hcov X ↔ X.Related a b :=
  (comp_cover_eq_iff y hcov _ _).trans (factors_image_map y hproj X a b)

include hproj in
theorem cover_desc_condition {f : X.base ⟶ Y.base} (hf : Respects X Y f) :
    legFst y X ≫ y.map f ≫ cover y hcov Y = legSnd y X ≫ y.map f ≫ cover y hcov Y := by
  have h := factors_legs y X (𝟙 _)
  rw [Category.id_comp, Category.id_comp, factors_image] at h
  obtain ⟨S, e, he, c, h₁, h₂⟩ := h
  apply (cancel_epi e).mp
  have k := (map_cover_eq_iff y hproj hcov _ _).mpr hf
  rw [y.map_comp, y.map_comp, Category.assoc, Category.assoc] at k
  rw [← Category.assoc, ← h₁, ← Category.assoc e, ← h₂, Category.assoc, Category.assoc, k]

/-- A map which respects the relations descends to the quotients. -/
def descend {f : X.base ⟶ Y.base} (hf : Respects X Y f) :
    object y hcov X ⟶ object y hcov Y :=
  (quotient y hcov X).isCoequalizer.desc
    (Cofork.ofπ (y.map f ≫ cover y hcov Y) (cover_desc_condition y hproj hcov hf))

@[reassoc] theorem cover_descend {f : X.base ⟶ Y.base} (hf : Respects X Y f) :
    cover y hcov X ≫ descend y hproj hcov hf = y.map f ≫ cover y hcov Y :=
  Cofork.IsColimit.π_desc (quotient y hcov X).isCoequalizer

theorem descend_eq_iff {f g : X.base ⟶ Y.base} (hf : Respects X Y f) (hg : Respects X Y g) :
    descend y hproj hcov hf = descend y hproj hcov hg ↔ Y.Related f g := by
  rw [← map_cover_eq_iff y hproj hcov, ← cover_descend y hproj hcov hf,
    ← cover_descend y hproj hcov hg, cancel_epi]

/-- **The functor `𝒜_ex → E`** which takes the quotient of the presented relation. -/
def realize : ExactLex 𝒜 ⥤ E where
  obj X := object y hcov X
  map {X Y} φ := Quotient.lift (fun f => descend y hproj hcov f.property)
    (fun f g h => (descend_eq_iff y hproj hcov f.property g.property).mpr h) φ
  map_id X := by
    change descend y hproj hcov (f := 𝟙 X.base) _ = _
    rw [← cancel_epi (cover y hcov X), cover_descend, y.map_id, Category.id_comp]
    exact (Category.comp_id _).symm
  map_comp {X Y Z} φ ψ := by
    obtain ⟨f, hf, rfl⟩ := homMk_surjective φ
    obtain ⟨g, hg, rfl⟩ := homMk_surjective ψ
    change descend y hproj hcov (f := f ≫ g) _ =
      descend y hproj hcov hf ≫ descend y hproj hcov hg
    rw [← cancel_epi (cover y hcov X), cover_descend, cover_descend_assoc, cover_descend,
      y.map_comp, Category.assoc]

theorem realize_map_homMk {f : X.base ⟶ Y.base} (hf : Respects X Y f) :
    (realize y hproj hcov).map (homMk f hf) = descend y hproj hcov hf := rfl

theorem realize_faithful : (realize y hproj hcov).Faithful where
  map_injective {X Y φ ψ} h := by
    obtain ⟨f, hf, rfl⟩ := homMk_surjective φ
    obtain ⟨g, hg, rfl⟩ := homMk_surjective ψ
    exact (homMk_eq_iff hf hg).mpr ((descend_eq_iff y hproj hcov hf hg).mp h)

theorem realize_full : (realize y hproj hcov).Full where
  map_surjective {X Y} φ := by
    change object y hcov X ⟶ object y hcov Y at φ
    obtain ⟨f', hf'⟩ := hproj X.base (cover y hcov Y) (cover y hcov X ≫ φ)
    obtain ⟨f, rfl⟩ := y.map_surjective f'
    have hf : Respects X Y f := by
      have h : y.map X.fst ≫ cover y hcov X = y.map X.snd ≫ cover y hcov X :=
        (map_cover_eq_iff y hproj hcov _ _).mpr ⟨𝟙 _, Category.id_comp _, Category.id_comp _⟩
      refine (map_cover_eq_iff y hproj hcov _ _).mp ?_
      rw [y.map_comp, y.map_comp, Category.assoc, Category.assoc, hf', ← Category.assoc, h,
        Category.assoc]
    refine ⟨homMk f hf, ?_⟩
    change descend y hproj hcov hf = φ
    rw [← cancel_epi (cover y hcov X), cover_descend, hf']

/-- The pseudo-equivalence relation of a cover `q : y P ↠ Z`, whose relation covers the kernel
pair of `q`. -/
def ofCover {P R : 𝒜} {Z : E} (q : y.obj P ⟶ Z) (r : y.obj R ⟶ pullback q q)
    [IsRegularEpi r] : ExactLex 𝒜 :=
  have lifts : ∀ ⦃T : 𝒜⦄ (a b : T ⟶ P), y.map a ≫ q = y.map b ≫ q →
      ∃ h : T ⟶ R, h ≫ y.preimage (r ≫ pullback.fst q q) = a ∧
        h ≫ y.preimage (r ≫ pullback.snd q q) = b := fun T a b h => by
    obtain ⟨l, hl⟩ := hproj T r (pullback.lift (y.map a) (y.map b) h)
    refine ⟨y.preimage l, y.map_injective ?_, y.map_injective ?_⟩
    · rw [y.map_comp, y.map_preimage, y.map_preimage, ← Category.assoc, hl, pullback.lift_fst]
    · rw [y.map_comp, y.map_preimage, y.map_preimage, ← Category.assoc, hl, pullback.lift_snd]
  have eq : ∀ ⦃T : 𝒜⦄ (h : T ⟶ R), y.map (h ≫ y.preimage (r ≫ pullback.fst q q)) ≫ q =
      y.map (h ≫ y.preimage (r ≫ pullback.snd q q)) ≫ q := fun T h => by
    simp only [y.map_comp, y.map_preimage, Category.assoc, pullback.condition]
  { base := P
    rel := R
    fst := y.preimage (r ≫ pullback.fst q q)
    snd := y.preimage (r ≫ pullback.snd q q)
    refl := lifts _ _ rfl
    symm := lifts _ _ (by
      have h := eq (𝟙 R)
      rw [Category.id_comp, Category.id_comp] at h
      exact h.symm)
    trans := fun T a b h => lifts _ _ ((eq a).trans ((congrArg (y.map · ≫ q) h).trans (eq b))) }

theorem realize_essSurj : (realize y hproj hcov).EssSurj where
  mem_essImage Z := by
    obtain ⟨P, q, hq⟩ := hcov Z
    obtain ⟨R, r, hr⟩ := hcov (pullback q q)
    let X := ofCover y hproj q r
    have h₁ : y.map X.fst = r ≫ pullback.fst q q := y.map_preimage _
    have h₂ : y.map X.snd = r ≫ pullback.snd q q := y.map_preimage _
    -- the two covers of `y P` have the same kernel pair
    have key : ∀ {T : E} (a b : T ⟶ y.obj P), a ≫ q = b ≫ q ↔
        a ≫ cover y hcov X = b ≫ cover y hcov X := by
      intro T a b
      refine Iff.trans ?_ (comp_cover_eq_iff y hcov (X := X) a b).symm
      refine Iff.trans ?_ (factors_image y X a b).symm
      constructor
      · intro h
        let rep := localRepresentative r (pullback.lift a b h)
        refine ⟨rep.context, rep.cover, rep.isRegularEpi, rep.representative, ?_, ?_⟩
        · rw [h₁, ← Category.assoc, rep.comm, Category.assoc, pullback.lift_fst]
        · rw [h₂, ← Category.assoc, rep.comm, Category.assoc, pullback.lift_snd]
      · rintro ⟨S, e, he, c, hc, hc'⟩
        apply (cancel_epi e).mp
        rw [← Category.assoc, ← hc, ← Category.assoc, ← hc', h₁, h₂]
        simp only [Category.assoc, pullback.condition]
    obtain ⟨g, hg⟩ := Relative.exists_desc_of_regularEpi q (cover y hcov X) fun a b h =>
      (key a b).mp h
    obtain ⟨g', hg'⟩ := Relative.exists_desc_of_regularEpi (cover y hcov X) q fun a b h =>
      (key a b).mpr h
    exact ⟨X, ⟨{
      hom := g'
      inv := g
      hom_inv_id := by
        rw [← cancel_epi (cover y hcov X), ← Category.assoc, hg', hg]
        exact (Category.comp_id _).symm
      inv_hom_id := by
        rw [← cancel_epi q, ← Category.assoc, hg, hg']
        exact (Category.comp_id _).symm }⟩⟩

/-- **An exact category is the exact/lex completion of a full subcategory of regular-projective
objects which cover every object.** -/
def equivalence : ExactLex 𝒜 ≌ E :=
  have := realize_faithful y hproj hcov
  have := realize_full y hproj hcov
  have := realize_essSurj y hproj hcov
  have : (realize y hproj hcov).IsEquivalence := { }
  (realize y hproj hcov).asEquivalence

/-- The quotient of `y P` by its diagonal relation is `y P`. -/
theorem isIso_cover_diagonal (P : 𝒜) : IsIso (cover y hcov (diagonal P)) := by
  have : Mono (cover y hcov (diagonal P)) := ⟨fun {T} a b h => by
    have k := (factors_image y (diagonal P) a b).mp ((comp_cover_eq_iff y hcov _ _).mp h)
    obtain ⟨S, e, he, c, h₁, h₂⟩ := k
    apply (cancel_epi e).mp
    exact h₁.symm.trans h₂⟩
  exact isIso_of_mono_of_strongEpi _

/-- **The equivalence `𝒜_ex ≃ E` restricts to `y` on `𝒜`.** -/
def inclusionIso : inclusion 𝒜 ⋙ (equivalence y hproj hcov).functor ≅ y :=
  (NatIso.ofComponents
    (fun P => have := isIso_cover_diagonal y hcov P
      asIso (cover y hcov (diagonal P)))
    (fun {P Q} f =>
      (cover_descend y hproj hcov (X := diagonal P) (Y := diagonal Q) (f := f)
        (Related.of_eq rfl)).symm)).symm

end Comparison

end ExactLex

/-! ## Partitioned assemblies -/

namespace Relative

open EffectiveTopos.Computability EffectiveTopos.RealizabilityObject

variable {A : Type u} (p : RelativePCA A)

/-- The category `PAsm` of partitioned assemblies. -/
abbrev PAsm := ObjectProperty.FullSubcategory
  (fun X : Assembly.{u, max u v} p => Assembly.IsPartitioned X)

/-- The embedding of the partitioned assemblies in `RT(B, A)`. -/
abbrev partitionedEmbedding : PAsm.{u, v} p ⥤ RealizabilityObject.{u, max u v} p :=
  ObjectProperty.ι _ ⋙ Assembly.embedding

/-- **`RT(B, A)` is the exact/lex completion of its partitioned assemblies.** -/
def partitionedEquivalence : ExactLex (PAsm.{u, v} p) ≌ RealizabilityObject.{u, max u v} p :=
  ExactLex.equivalence (partitionedEmbedding.{u, v} p)
    (fun P => have := P.property; regularProjective_quotientObject P.obj)
    (fun Z => let P := partitionedPresentation Z
      ⟨⟨P.base, P.partitioned⟩, P.quotient, P.regularEpi⟩)

/-- The equivalence restricts to the embedding of the partitioned assemblies. -/
def partitionedEquivalence_inclusion :
    ExactLex.inclusion (PAsm.{u, v} p) ⋙ (partitionedEquivalence.{u, v} p).functor ≅
      partitionedEmbedding.{u, v} p :=
  ExactLex.inclusionIso _ _ _

end Relative

/-- **Definition 4.2**: `Eff ≃ PAsm(K₁)_ex`. On the partitioned assemblies it is their embedding in
`Eff` (`effPartitionedEquivalence_inclusion`). -/
def effPartitionedEquivalence :
    EffectiveTopos.NativeExactCompletion.{v} ≌
      ExactLex (Relative.PAsm.{0, v} Computability.TuringMachine.nativeAlgebra.absolute) :=
  (Relative.partitionedEquivalence.{0, v} _).symm

/-- The equivalence of Definition 4.2 sends a partitioned assembly, with its diagonal relation, to
the object of `Eff` which it presents. -/
def effPartitionedEquivalence_inclusion :
    ExactLex.inclusion (Relative.PAsm.{0, v} Computability.TuringMachine.nativeAlgebra.absolute) ⋙
        effPartitionedEquivalence.{v}.inverse ≅
      Relative.partitionedEmbedding.{0, v} Computability.TuringMachine.nativeAlgebra.absolute :=
  Relative.partitionedEquivalence_inclusion.{0, v} _

end EffectiveDomainTheory
