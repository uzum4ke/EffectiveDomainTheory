import EffectiveDomainTheory.Realizers.RelativeGeneralPresentation

/-!
# Descent of operations through equality covers (Lemma 25.7 and (25.2))

An equality presentation of an arbitrary carrier `X` consists of a partitioned cover
`q_X : P_X ↠ X` and a partitioned cover `e_X : E_X ↠ P_X ×_X P_X` of its kernel pair, with
endpoints `d₀, d₁ : E_X → P_X` (`EqualityPresentation`). Every carrier has one
(`EqualityPresentation.nonempty`), and finite products of equality presentations are equality
presentations (`EqualityPresentation.ofList`).

**Lemma 25.7.** For a finite list of input carriers `X_i` and a target `Y`, a tracked map
`f̂ : ∏ P_{X_i} → P_Y` descends to a unique `f : ∏ X_i → Y` with `f q = q_Y f̂` if and only if there
is a tracked map `f_E : ∏ E_{X_i} → E_Y` with `d_ε f_E = f̂ d_ε`
(`EqualityPresentation.operation_descent`).

Projectivity of the partitioned object `∏ E_{X_i}` is used only for the lift `f_E` on that fixed
carrier. Without it the pullback of `e_Y` along the comparison of outputs carries the same witness
map (`EqualityPresentation.exists_evidence_refinement`).
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v

namespace EffectiveDomainTheory.Relative

open EffectiveTopos EffectiveTopos.Computability EffectiveTopos.Realizability
open EffectiveTopos.RealizabilityObject
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory

variable {A : Type u} {p : RelativePCA A}

/-- §25.4: a partitioned cover `q_X : P_X ↠ X` with a partitioned cover `E_X` of its kernel pair. -/
structure EqualityPresentation (X : RealizabilityObject.{u, max u v} p) where
  /-- The names `P_X`. -/
  names : Assembly.{u, max u v} p
  [partitioned : Assembly.IsPartitioned names]
  /-- The cover `q_X : P_X ↠ X`. -/
  cover : Assembly.quotientObject names ⟶ X
  [regularEpi : IsRegularEpi cover]
  /-- The equality witnesses `E_X`. -/
  evidence : Assembly.{u, max u v} p
  [evidencePartitioned : Assembly.IsPartitioned evidence]
  /-- The endpoint `d₀`. -/
  left : evidence ⟶ names
  /-- The endpoint `d₁`. -/
  right : evidence ⟶ names
  comm : Assembly.quotientMap left ≫ cover = Assembly.quotientMap right ≫ cover
  /-- `e_X : E_X ↠ P_X ×_X P_X` is a regular epimorphism. -/
  [evidenceCover : IsRegularEpi (pullback.lift _ _ comm)]

attribute [instance] EqualityPresentation.partitioned EqualityPresentation.regularEpi
  EqualityPresentation.evidencePartitioned EqualityPresentation.evidenceCover

namespace EqualityPresentation

variable {X Y : RealizabilityObject.{u, max u v} p}

/-- `e_X : E_X ↠ P_X ×_X P_X`. -/
abbrev kernelCover (K : EqualityPresentation X) :
    Assembly.quotientObject K.evidence ⟶ pullback K.cover K.cover :=
  pullback.lift _ _ K.comm

/-- Two families of names denote the same elements exactly when tracked equality witnesses join
them. -/
theorem cover_eq_iff (K : EqualityPresentation X) {W : Assembly.{u, max u v} p}
    [Assembly.IsPartitioned W] (a b : W ⟶ K.names) :
    Assembly.quotientMap a ≫ K.cover = Assembly.quotientMap b ≫ K.cover ↔
      ∃ t : W ⟶ K.evidence, t ≫ K.left = a ∧ t ≫ K.right = b := by
  constructor
  · intro h
    obtain ⟨g, hg⟩ := regularProjective_quotientObject W K.kernelCover (pullback.lift _ _ h)
    obtain ⟨t, rfl⟩ := Assembly.embedding_full g
    refine ⟨t, Assembly.embedding.map_injective ?_, Assembly.embedding.map_injective ?_⟩
    · change Assembly.quotientMap (t ≫ K.left) = Assembly.quotientMap a
      have e := congrArg (· ≫ pullback.fst K.cover K.cover) hg
      simp only [Category.assoc, pullback.lift_fst] at e
      rw [quotientMap_comp]
      exact e
    · change Assembly.quotientMap (t ≫ K.right) = Assembly.quotientMap b
      have e := congrArg (· ≫ pullback.snd K.cover K.cover) hg
      simp only [Category.assoc, pullback.lift_snd] at e
      rw [quotientMap_comp]
      exact e
  · rintro ⟨t, rfl, rfl⟩
    rw [quotientMap_comp, quotientMap_comp, Category.assoc, Category.assoc, K.comm]

/-- A pair of endpoints covers the kernel pair when it joins every two tracked families with equal
denotations. -/
theorem isRegularEpi_kernelCover {P E : Assembly.{u, max u v} p}
    (q : Assembly.quotientObject P ⟶ X) (l r : E ⟶ P)
    (comm : Assembly.quotientMap l ≫ q = Assembly.quotientMap r ≫ q)
    (h : ∀ {W : Assembly.{u, max u v} p} [Assembly.IsPartitioned W] (a b : W ⟶ P),
      Assembly.quotientMap a ≫ q = Assembly.quotientMap b ≫ q →
        ∃ t : W ⟶ E, t ≫ l = a ∧ t ≫ r = b) :
    IsRegularEpi (pullback.lift _ _ comm) := by
  obtain ⟨c⟩ := CoverOf.nonempty (pullback q q)
  obtain ⟨a, ha⟩ := Assembly.embedding_full (c.cover ≫ pullback.fst q q)
  obtain ⟨b, hb⟩ := Assembly.embedding_full (c.cover ≫ pullback.snd q q)
  have ha' : Assembly.quotientMap a = c.cover ≫ pullback.fst q q := ha
  have hb' : Assembly.quotientMap b = c.cover ≫ pullback.snd q q := hb
  obtain ⟨t, hl, hr⟩ := h a b (by
    rw [ha', hb', Category.assoc, Category.assoc, pullback.condition])
  have e : Assembly.quotientMap t ≫ pullback.lift _ _ comm = c.cover := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, ← quotientMap_comp, hl, ha']
    · rw [Category.assoc, pullback.lift_snd, ← quotientMap_comp, hr, hb']
  have : IsRegularEpi (Assembly.quotientMap t ≫ pullback.lift _ _ comm) := by
    rw [e]
    infer_instance
  exact isRegularEpi_of_comp (Assembly.quotientMap t) _

/-- Every carrier has an equality presentation on any given partitioned cover. -/
theorem exists_of_cover (c : CoverOf X) :
    ∃ K : EqualityPresentation X, K.names = c.names ∧ HEq K.cover c.cover := by
  obtain ⟨E, h₁, h₂⟩ := exists_kernelCover c
  have := isRegularEpi_kernelCover c.cover E.left E.right h₁ h₂
  exact ⟨⟨c.names, c.cover, E.obj, E.left, E.right, h₁⟩, rfl, HEq.rfl⟩

theorem nonempty (X : RealizabilityObject.{u, max u v} p) :
    Nonempty (EqualityPresentation X) := by
  obtain ⟨c⟩ := CoverOf.nonempty X
  obtain ⟨K, -, -⟩ := exists_of_cover c
  exact ⟨K⟩

/-! ### Finite products -/

/-- The equality presentation of the empty product. -/
def unit : EqualityPresentation (𝟙_ (RealizabilityObject.{u, max u v} p)) :=
  have : IsIso (toUnit (Assembly.quotientObject (Assembly.partitionedUnit.{u, max u v} p))) :=
    ⟨⟨RealizabilityObject.globalOneIsTerminal.from _,
      RealizabilityObject.globalOneIsTerminal.hom_ext _ _, toUnit_unique _ _⟩⟩
  have : IsRegularEpi (pullback.lift
      (f := toUnit (Assembly.quotientObject (Assembly.partitionedUnit.{u, max u v} p)))
      (g := toUnit (Assembly.quotientObject (Assembly.partitionedUnit.{u, max u v} p)))
      (Assembly.quotientMap (𝟙 (Assembly.partitionedUnit.{u, max u v} p)))
      (Assembly.quotientMap (𝟙 (Assembly.partitionedUnit.{u, max u v} p))) rfl) :=
    isRegularEpi_kernelCover _ _ _ rfl fun a b _ =>
      ⟨a, Assembly.partitionedUnitIsTerminal.hom_ext _ _,
        Assembly.partitionedUnitIsTerminal.hom_ext _ _⟩
  { names := Assembly.partitionedUnit p
    cover := toUnit _
    evidence := Assembly.partitionedUnit p
    left := 𝟙 _
    right := 𝟙 _
    comm := rfl }

variable (K : EqualityPresentation X) (L : EqualityPresentation Y)

/-- `q_X × q_Y`. -/
def prodCover : Assembly.quotientObject (Assembly.product K.names L.names) ⟶ X ⊗ Y :=
  (Assembly.productComparisonIso K.names L.names).hom ≫ (K.cover ⊗ₘ L.cover)

instance : IsRegularEpi (prodCover K L) := by
  have : IsRegularEpi (K.cover ⊗ₘ L.cover) := by
    rw [tensorHom_def]
    exact isRegularEpi_comp (K.cover ▷ Assembly.quotientObject L.names) (X ◁ L.cover)
  exact isRegularEpi_comp (Assembly.productComparisonIso K.names L.names).hom _

theorem prodCover_fst : prodCover K L ≫ fst X Y =
    Assembly.quotientMap (Assembly.fst K.names L.names) ≫ K.cover := by
  rw [prodCover, Category.assoc, tensorHom_fst, ← Category.assoc, quotientMap_fst_eq]

theorem prodCover_snd : prodCover K L ≫ snd X Y =
    Assembly.quotientMap (Assembly.snd K.names L.names) ≫ L.cover := by
  rw [prodCover, Category.assoc, tensorHom_snd, ← Category.assoc, quotientMap_snd_eq]

theorem prodCover_eq_iff {W : Assembly.{u, max u v} p}
    (a b : W ⟶ Assembly.product K.names L.names) :
    Assembly.quotientMap a ≫ prodCover K L = Assembly.quotientMap b ≫ prodCover K L ↔
      Assembly.quotientMap (a ≫ Assembly.fst _ _) ≫ K.cover =
          Assembly.quotientMap (b ≫ Assembly.fst _ _) ≫ K.cover ∧
        Assembly.quotientMap (a ≫ Assembly.snd _ _) ≫ L.cover =
          Assembly.quotientMap (b ≫ Assembly.snd _ _) ≫ L.cover := by
  rw [quotientMap_comp, quotientMap_comp, quotientMap_comp, quotientMap_comp, Category.assoc,
    Category.assoc, Category.assoc, Category.assoc, ← prodCover_fst, ← prodCover_snd]
  constructor
  · intro h
    exact ⟨by rw [← Category.assoc, h, Category.assoc], by rw [← Category.assoc, h, Category.assoc]⟩
  · rintro ⟨h₁, h₂⟩
    apply CartesianMonoidalCategory.hom_ext
    · simpa only [Category.assoc] using h₁
    · simpa only [Category.assoc] using h₂

/-- `(d_ε^X × d_ε^Y) (q_X × q_Y)` agree for `ε = 0, 1`. -/
theorem prod_comm : Assembly.quotientMap (prodMap K.left L.left) ≫ prodCover K L =
    Assembly.quotientMap (prodMap K.right L.right) ≫ prodCover K L := by
  rw [prodCover_eq_iff]
  constructor
  · rw [show prodMap K.left L.left ≫ Assembly.fst _ _ = Assembly.fst _ _ ≫ K.left from
        Assembly.Hom.ext fun _ => rfl,
      show prodMap K.right L.right ≫ Assembly.fst _ _ = Assembly.fst _ _ ≫ K.right from
        Assembly.Hom.ext fun _ => rfl, quotientMap_comp, quotientMap_comp, Category.assoc,
      Category.assoc, K.comm]
  · rw [show prodMap K.left L.left ≫ Assembly.snd _ _ = Assembly.snd _ _ ≫ L.left from
        Assembly.Hom.ext fun _ => rfl,
      show prodMap K.right L.right ≫ Assembly.snd _ _ = Assembly.snd _ _ ≫ L.right from
        Assembly.Hom.ext fun _ => rfl, quotientMap_comp, quotientMap_comp, Category.assoc,
      Category.assoc, L.comm]

/-- The product of the covers of the kernel pairs covers the kernel pair of the product. -/
theorem prod_evidenceCover : IsRegularEpi (pullback.lift _ _ (prod_comm K L)) :=
  isRegularEpi_kernelCover _ _ _ _ fun {W} _ a b h => by
    obtain ⟨h₁, h₂⟩ := (prodCover_eq_iff K L a b).mp h
    obtain ⟨t₁, hl₁, hr₁⟩ := (K.cover_eq_iff _ _).mp h₁
    obtain ⟨t₂, hl₂, hr₂⟩ := (L.cover_eq_iff _ _).mp h₂
    exact ⟨Assembly.pairLift t₁ t₂, Assembly.Hom.ext fun w => Prod.ext
      (congrArg (fun f => f w) hl₁) (congrArg (fun f => f w) hl₂),
      Assembly.Hom.ext fun w => Prod.ext
      (congrArg (fun f => f w) hr₁) (congrArg (fun f => f w) hr₂)⟩

/-- The equality presentation of a binary product. -/
def prod : EqualityPresentation (X ⊗ Y) :=
  have := prod_evidenceCover K L
  { names := Assembly.product K.names L.names
    cover := prodCover K L
    evidence := Assembly.product K.evidence L.evidence
    left := prodMap K.left L.left
    right := prodMap K.right L.right
    comm := prod_comm K L }

/-- A finite list of carriers with equality presentations. -/
abbrev Presented (p : RelativePCA A) : Type _ :=
  Σ X : RealizabilityObject.{u, max u v} p, EqualityPresentation X

/-- `X = ∏_i X_i`. -/
def carrier : List (Presented.{u, v} p) → RealizabilityObject.{u, max u v} p
  | [] => 𝟙_ _
  | K :: l => carrier l ⊗ K.1

/-- `P = ∏_i P_{X_i}`, `q = ∏_i q_{X_i}`, `E = ∏_i E_{X_i}` and `d_ε = ∏_i d_ε^{X_i}`. -/
def ofList : (l : List (Presented.{u, v} p)) → EqualityPresentation (carrier l)
  | [] => unit
  | K :: l => (ofList l).prod K.2

/-! ### Lemma 25.7 -/

variable {K L}

/-- **Lemma 25.7** for one presented carrier. -/
theorem existsUnique_desc_iff (g : K.names ⟶ L.names) :
    (∃! f : X ⟶ Y, K.cover ≫ f = Assembly.quotientMap g ≫ L.cover) ↔
      ∃ g' : K.evidence ⟶ L.evidence, g' ≫ L.left = K.left ≫ g ∧ g' ≫ L.right = K.right ≫ g := by
  constructor
  · rintro ⟨f, hf, -⟩
    refine (L.cover_eq_iff _ _).mp ?_
    rw [quotientMap_comp, quotientMap_comp, Category.assoc, Category.assoc, ← hf,
      ← Category.assoc, K.comm, Category.assoc]
  · rintro ⟨g', hl, hr⟩
    have h : Assembly.quotientMap K.left ≫ Assembly.quotientMap g ≫ L.cover =
        Assembly.quotientMap K.right ≫ Assembly.quotientMap g ≫ L.cover := by
      have e := (L.cover_eq_iff _ _).mpr ⟨g', hl, hr⟩
      rw [quotientMap_comp, quotientMap_comp, Category.assoc, Category.assoc] at e
      exact e
    have hp : pullback.fst K.cover K.cover ≫ Assembly.quotientMap g ≫ L.cover =
        pullback.snd K.cover K.cover ≫ Assembly.quotientMap g ≫ L.cover := by
      rw [← cancel_epi K.kernelCover, pullback.lift_fst_assoc, pullback.lift_snd_assoc, h]
    obtain ⟨f, hf⟩ := exists_desc_of_regularEpi K.cover (Assembly.quotientMap g ≫ L.cover)
      fun a b hab => by
        have e := congrArg (pullback.lift a b hab ≫ ·) hp
        simpa only [pullback.lift_fst_assoc, pullback.lift_snd_assoc] using e
    exact ⟨f, hf, fun f' hf' => (cancel_epi K.cover).mp (hf'.trans hf.symm)⟩

/-- **Lemma 25.7 (descent of operations through equality covers).** For a finite list of input
carriers `X_i` and a target `Y`, a tracked map `f̂ : ∏ P_{X_i} → P_Y` descends to a unique
`f : ∏ X_i → Y` with `f q = q_Y f̂` if and only if it admits a tracked map on equality witnesses
`f_E : ∏ E_{X_i} → E_Y` with `d_ε f_E = f̂ d_ε`, (25.2). -/
theorem operation_descent (l : List (Presented.{u, v} p)) (L : EqualityPresentation Y)
    (g : (ofList l).names ⟶ L.names) :
    (∃! f : carrier l ⟶ Y, (ofList l).cover ≫ f = Assembly.quotientMap g ≫ L.cover) ↔
      ∃ g' : (ofList l).evidence ⟶ L.evidence,
        g' ≫ L.left = (ofList l).left ≫ g ∧ g' ≫ L.right = (ofList l).right ≫ g :=
  existsUnique_desc_iff g

/-- The remark after Lemma 25.7: without external projectivity, a descending operation has its
witness map on the refinement `E ×_{K_Y} E_Y ↠ E`. -/
theorem exists_evidence_refinement (g : K.names ⟶ L.names) (f : X ⟶ Y)
    (hf : K.cover ≫ f = Assembly.quotientMap g ≫ L.cover) :
    ∃ (E : RealizabilityObject.{u, max u v} p) (e : E ⟶ Assembly.quotientObject K.evidence)
      (_ : IsRegularEpi e) (w : E ⟶ Assembly.quotientObject L.evidence),
      w ≫ Assembly.quotientMap L.left = e ≫ Assembly.quotientMap (K.left ≫ g) ∧
        w ≫ Assembly.quotientMap L.right = e ≫ Assembly.quotientMap (K.right ≫ g) := by
  have h : Assembly.quotientMap (K.left ≫ g) ≫ L.cover =
      Assembly.quotientMap (K.right ≫ g) ≫ L.cover := by
    rw [quotientMap_comp, quotientMap_comp, Category.assoc, Category.assoc, ← hf,
      ← Category.assoc, K.comm, Category.assoc]
  let k : Assembly.quotientObject K.evidence ⟶ pullback L.cover L.cover := pullback.lift _ _ h
  refine ⟨pullback k L.kernelCover, pullback.fst _ _, inferInstance, pullback.snd _ _, ?_, ?_⟩
  · have e := congrArg (· ≫ pullback.fst L.cover L.cover)
      (pullback.condition (f := k) (g := L.kernelCover))
    simp only [Category.assoc, k, pullback.lift_fst] at e
    exact e.symm
  · have e := congrArg (· ≫ pullback.snd L.cover L.cover)
      (pullback.condition (f := k) (g := L.kernelCover))
    simp only [Category.assoc, k, pullback.lift_snd] at e
    exact e.symm

end EqualityPresentation

end EffectiveDomainTheory.Relative
