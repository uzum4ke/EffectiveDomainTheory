import EffectiveDomainTheory.RoundedMaps
import EffectiveDomainTheory.Signatures

/-!
# Approximation presentations and rounded relations as finitary models (§5.4.4, §5.4.5)

*Rounded relations.* A rounded relation `m(b, c)` from `(B, r)` to `(C, s)` satisfies the
sequents of §5.4.5: its rows are inhabited, lower and directed, it is monotone in the source,
and it is rounded, `m(b, c) ⊣⊢ ∃a, d [ρ(a, b) ∧ m(a, d) ∧ σ(c, d)]`
(`ApproximationPresentation.IsRoundedRelation`). Its rows form a rounded ideal-valued arrow
(`ofRelation`). A rounded `Σ`-classified relation is an arrow of the searchable presentation
category, and every arrow is determined by its relation (`SearchablePresentation.homOfRelation`,
`SearchablePresentation.hom_ext_relation`).

*The diagram theory.* `ApproximationTheory.apTheory src tgt` has a carrier sort for each `s : S`
with an ordinary order `≤` and a positive approximation relation `ρ`, and a positive relation
`m_e(b, c)` for each edge `e : src e → tgt e`. Its axioms are the sequents of §5.4.4 on every
sort (reflexivity and transitivity of order, lower closure, source monotonicity, inhabitedness,
directedness, refinement, and the two sequents of interpolation) and the sequents of §5.4.5 on
every edge. Every sort is searchable. With one sort and no edges it is the approximation
signature; with two sorts and one edge it is the rounded-map signature.

*The axioms at generalized elements.* A structure validates the axioms exactly when its
relations satisfy the sequents at every generalized element (`ApStructure.valid_iff`, with
`SortLaws` and `EdgeLaws`).

*Presentations and arrows of a model.* Each sort of a model is a searchable approximation
presentation whose approximation relation is the interpreted `ρ` (`ApModel.toSearchable`). Each
edge is an arrow of searchable presentations whose relation is the interpreted `m_e`
(`ApModel.edgeHom`). A homomorphism of structures preserves `≤`, `ρ` and `m_e`. An isomorphism
of models therefore gives isomorphic presentations (`ApModel.presentationIso`).

*Diagrams.* Conversely, a diagram of searchable presentations and arrows indexed by `src` and
`tgt` is a model (`ApModel.ofDiagram`), and its presentations are the given ones
(`ApModel.ofDiagramIso`).
-/

noncomputable section

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality IndexedLogic InternalLogic

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω Γ Δ : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}

omit [Regular C] [MonoidalClosed C] in
/-- A family is determined by when it holds. -/
theorem Family.eq_of_holds_iff {A J : C} {F G : Subobject (A ⊗ J)}
    (h : ∀ ⦃T : C⦄ (a : T ⟶ A) (j : T ⟶ J), Family.Holds F a j ↔ Family.Holds G a j) :
    F = G := by
  have key : ∀ {F G : Subobject (A ⊗ J)},
      (∀ ⦃T : C⦄ (a : T ⟶ A) (j : T ⟶ J), Family.Holds F a j → Family.Holds G a j) → F ≤ G := by
    intro F G h
    refine le_iff_holds.mpr fun T x hx => ?_
    have e : lift (x ≫ fst A J) (x ≫ snd A J) = x := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [← e] at hx ⊢
    exact h _ _ hx
  exact le_antisymm (key fun _ a j => (h a j).mp) (key fun _ a j => (h a j).mpr)

namespace ApproximationPresentation

variable (R S : ApproximationPresentation ρ)

/-! ## Rounded relations (§5.4.5) -/

/-- The sequents of a rounded relation `m(b, c)` from `(B, r)` to `(C, s)`, read as a family
of target elements `c` over source elements `b`. The rows are inhabited, lower and directed,
the relation is monotone in the source, and it is rounded. -/
structure IsRoundedRelation (F : Subobject (S.B.carrier ⊗ R.B.carrier)) : Prop where
  inhabited : ∀ ⦃T : C⦄ (b : T ⟶ R.B.carrier),
    Locally T (fun _ x => ∃ c : _ ⟶ S.B.carrier, Family.Holds F c (x ≫ b))
  lower : ∀ ⦃T : C⦄ {b : T ⟶ R.B.carrier} {c c' : T ⟶ S.B.carrier},
    Family.Holds F c b → S.B.relates c' c → Family.Holds F c' b
  directed : ∀ ⦃T : C⦄ {b : T ⟶ R.B.carrier} {c c' : T ⟶ S.B.carrier},
    Family.Holds F c b → Family.Holds F c' b →
      Locally T (fun _ x => ∃ d : _ ⟶ S.B.carrier, Family.Holds F d (x ≫ b) ∧
        S.B.relates (x ≫ c) d ∧ S.B.relates (x ≫ c') d)
  mono : ∀ ⦃T : C⦄ {b b' : T ⟶ R.B.carrier} {c : T ⟶ S.B.carrier},
    R.B.relates b b' → Family.Holds F c b → Family.Holds F c b'
  round : ∀ ⦃T : C⦄ {b : T ⟶ R.B.carrier} {c : T ⟶ S.B.carrier},
    Family.Holds F c b → Locally T (fun _ x => ∃ (a : _ ⟶ R.B.carrier) (d : _ ⟶ S.B.carrier),
      R.Approx a (x ≫ b) ∧ Family.Holds F d a ∧ S.Approx (x ≫ c) d)

variable {R S}

/-- The rows of a rounded relation are ideals. -/
theorem IsRoundedRelation.isIdeal {F : Subobject (S.B.carrier ⊗ R.B.carrier)}
    (h : R.IsRoundedRelation S F) : Ideal.IsIdeal S.B F where
  lower _ _ _ hab hb := h.lower hb hab
  inhabited j := h.inhabited j
  directed _ _ _ ha hb := h.directed ha hb

/-- The ideal-valued arrow `b ↦ {c | m(b, c)}` of a rounded relation. -/
def ofRelation {F : Subobject (S.B.carrier ⊗ R.B.carrier)} (h : R.IsRoundedRelation S F) :
    R.B ⟶ Ideal.obj S.B :=
  OmegaFunctor.ofArrow (Ideal.encode S.B F h.isIdeal) (by
    intro T x y hxy
    apply (Ideal.relates_iff ..).mpr
    intro V e c hc
    rw [← Category.assoc, Ideal.mem_encode] at hc ⊢
    exact h.mono (R.B.reindex e hxy) hc)

theorem mem_ofRelation {F : Subobject (S.B.carrier ⊗ R.B.carrier)}
    (h : R.IsRoundedRelation S F) (c : Γ ⟶ S.B.carrier) (b : Γ ⟶ R.B.carrier) :
    Ideal.Mem S.B c (b ≫ (ofRelation h).arrow) ↔ Family.Holds F c b :=
  Ideal.mem_encode S.B F h.isIdeal c b

/-- The arrow of a rounded relation is rounded (4.16). -/
theorem isRoundedArrow_ofRelation {F : Subobject (S.B.carrier ⊗ R.B.carrier)}
    (h : R.IsRoundedRelation S F) : R.IsRoundedArrow S (ofRelation h) := by
  rw [isRoundedArrow_iff]
  constructor
  · apply OmegaFunctor.ext
    apply Ideal.ext
    intro T b c
    rw [OmegaFunctor.arrow_comp, ← Category.assoc, Ideal.mem_extend, mem_ofRelation]
    constructor
    · rintro ⟨V, d, hd, p, hp, hcp⟩
      have hp' := (mem_ofRelation h p (d ≫ b)).mp (by simpa only [Category.assoc] using hp)
      exact Family.reflect d (h.lower hp' (Approx.le hcp))
    · intro hc
      refine (h.round hc).map fun V x ⟨a, d, hab, hda, hcd⟩ => ⟨d, ?_, hcd⟩
      have := h.mono (Approx.le hab) hda
      simpa only [Category.assoc] using (mem_ofRelation h d (x ≫ b)).mpr this
  · apply OmegaFunctor.ext
    apply Ideal.ext
    intro T b c
    rw [OmegaFunctor.arrow_comp, ← Category.assoc, Ideal.mem_extend, mem_ofRelation]
    constructor
    · rintro ⟨V, d, hd, a, hab, hca⟩
      have hca' := (mem_ofRelation h (d ≫ c) a).mp hca
      have hab' : R.Approx a (d ≫ b) := by simpa only [Approx, Category.assoc] using hab
      exact Family.reflect d (h.mono (Approx.le hab') hca')
    · intro hc
      refine (h.round hc).map fun V x ⟨a, d, hab, hda, hcd⟩ => ⟨a, ?_, ?_⟩
      · simpa only [Approx, Category.assoc] using hab
      · exact (mem_ofRelation h (x ≫ c) a).mpr (h.lower hda (Approx.le hcd))

/-- The membership matrix of the arrow of a rounded relation is the relation. -/
theorem kleisliMatrix_ofRelation {F : Subobject (S.B.carrier ⊗ R.B.carrier)}
    (h : R.IsRoundedRelation S F) : (Ideal.kleisliMatrix (ofRelation h)).relation = F :=
  Family.eq_of_holds_iff fun _ c b =>
    (Ideal.kleisliMatrix_holds _ c b).trans (mem_ofRelation h c b)

/-- The membership matrix of a rounded arrow is a rounded relation. -/
theorem isRoundedRelation_of_rounded {m : R.B ⟶ Ideal.obj S.B} (hm : R.IsRoundedArrow S m) :
    R.IsRoundedRelation S (Ideal.kleisliMatrix m).relation where
  inhabited T b := by
    refine (Ideal.inhabited S.B (b ≫ m.arrow)).map fun V x ⟨c, hc⟩ => ⟨c, ?_⟩
    exact (Ideal.kleisliMatrix_holds _ _ _).mpr (by simpa only [Category.assoc] using hc)
  lower T b c c' hc hcc := (Ideal.kleisliMatrix_holds _ _ _).mpr
    (Ideal.lower S.B hcc ((Ideal.kleisliMatrix_holds _ _ _).mp hc))
  directed T b c c' hc hc' := by
    refine (Ideal.directed S.B ((Ideal.kleisliMatrix_holds _ _ _).mp hc)
      ((Ideal.kleisliMatrix_holds _ _ _).mp hc')).map fun V x ⟨d, hd, h₁, h₂⟩ => ⟨d, ?_, h₁, h₂⟩
    exact (Ideal.kleisliMatrix_holds _ _ _).mpr (by simpa only [Category.assoc] using hd)
  mono T b b' c hbb hc := (Ideal.kleisliMatrix_holds _ _ _).mpr
    (Ideal.mem_mono (m.map_rel hbb) ((Ideal.kleisliMatrix_holds _ _ _).mp hc))
  round T b c hc := by
    have h₁ := ((isRoundedArrow_iff m).mp hm).1
    have h₂ := ((isRoundedArrow_iff m).mp hm).2
    have hc' : Ideal.Mem S.B c (b ≫ (m ≫ Ideal.extend S.r).arrow) := by
      rw [h₁]; exact (Ideal.kleisliMatrix_holds _ _ _).mp hc
    rw [OmegaFunctor.arrow_comp, ← Category.assoc, Ideal.mem_extend] at hc'
    refine hc'.bind fun V x ⟨d, hd, hcd⟩ => ?_
    have hd' : Ideal.Mem S.B d ((x ≫ b) ≫ (R.r ≫ Ideal.extend m).arrow) := by
      rw [h₂]; simpa only [Category.assoc] using hd
    rw [OmegaFunctor.arrow_comp, ← Category.assoc, Ideal.mem_extend] at hd'
    refine hd'.map fun W y ⟨a, hab, hda⟩ => ⟨a, y ≫ d, ?_, ?_, ?_⟩
    · simpa only [Approx, Category.assoc] using hab
    · exact (Ideal.kleisliMatrix_holds _ _ _).mpr hda
    · simpa only [Approx, Category.assoc] using Approx.reindex hcd y

/-- A rounded arrow is the arrow of its membership matrix. -/
theorem ofRelation_kleisliMatrix {m : R.B ⟶ Ideal.obj S.B} (hm : R.IsRoundedArrow S m) :
    ofRelation (isRoundedRelation_of_rounded hm) = m := by
  apply OmegaFunctor.ext
  apply Ideal.ext
  intro T b c
  rw [mem_ofRelation]
  exact Ideal.kleisliMatrix_holds m c b

end ApproximationPresentation

namespace SearchablePresentation

open ApproximationPresentation

variable {hD : IsDominance ρ σ} {P Q : SearchablePresentation hD}

/-- The `Σ`-classified relation `m(b, c)` of an arrow. -/
abbrev relation (m : P ⟶ Q) : Subobject (Q.pres.B.carrier ⊗ P.pres.B.carrier) :=
  (Ideal.kleisliMatrix m.1).relation

/-- The arrow of a rounded `Σ`-classified relation. -/
def homOfRelation {F : Subobject (Q.pres.B.carrier ⊗ P.pres.B.carrier)}
    (h : P.pres.IsRoundedRelation Q.pres F) (hF : Admissible ρ σ F) : P ⟶ Q :=
  ⟨ofRelation h, isRoundedArrow_ofRelation h, by rw [kleisliMatrix_ofRelation]; exact hF⟩

@[simp] theorem relation_homOfRelation {F : Subobject (Q.pres.B.carrier ⊗ P.pres.B.carrier)}
    (h : P.pres.IsRoundedRelation Q.pres F) (hF : Admissible ρ σ F) :
    relation (homOfRelation h hF) = F :=
  kleisliMatrix_ofRelation h

/-- The relation of an arrow is rounded. -/
theorem isRoundedRelation_relation (m : P ⟶ Q) : P.pres.IsRoundedRelation Q.pres (relation m) :=
  isRoundedRelation_of_rounded m.2.1

/-- Every arrow is the arrow of its relation. -/
theorem homOfRelation_relation (m : P ⟶ Q) :
    homOfRelation (isRoundedRelation_relation m) m.2.2 = m :=
  Subtype.ext (ofRelation_kleisliMatrix m.2.1)

/-- Arrows are determined by their relations. -/
theorem hom_ext_relation {m n : P ⟶ Q} (h : relation m = relation n) : m = n := by
  rw [← homOfRelation_relation m, ← homOfRelation_relation n]
  congr 1

/-- Composition of arrows is the relational composite `∃c [m(b, c) ∧ n(c, d)]`. -/
theorem holds_relation_comp {R : SearchablePresentation hD} (m : P ⟶ Q) (n : Q ⟶ R)
    (d : Γ ⟶ R.pres.B.carrier) (b : Γ ⟶ P.pres.B.carrier) :
    Family.Holds (relation (m ≫ n)) d b ↔ Locally Γ (fun T x => ∃ c : T ⟶ Q.pres.B.carrier,
      Family.Holds (relation m) c (x ≫ b) ∧ Family.Holds (relation n) (x ≫ d) c) := by
  change (Ideal.kleisliMatrix (m.val ≫ Ideal.extend n.val)).Holds d b ↔ _
  rw [Ideal.kleisliMatrix_comp, Distributor.comp_holds]

/-- The relation of an identity is the approximation relation. -/
theorem holds_relation_id (P : SearchablePresentation hD) (a b : Γ ⟶ P.pres.B.carrier) :
    Family.Holds (relation (𝟙 P)) a b ↔ P.pres.Approx a b :=
  P.pres.relation_holds a b

/-! ### Isomorphisms from carrier isomorphisms -/

section CarrierIso

variable (φ : P.pres.B.carrier ≅ Q.pres.B.carrier)

/-- The relation `σ(c, φ b)` of a carrier isomorphism. -/
def isoRelation : Subobject (Q.pres.B.carrier ⊗ P.pres.B.carrier) :=
  pull (lift (fst _ _) (snd _ _ ≫ φ.hom)) Q.pres.relation

theorem holds_isoRelation (c : Γ ⟶ Q.pres.B.carrier) (b : Γ ⟶ P.pres.B.carrier) :
    Family.Holds (isoRelation φ) c b ↔ Q.pres.Approx c (b ≫ φ.hom) := by
  refine (holds_pull _ _ _).trans ?_
  rw [comp_lift, lift_fst, lift_snd_assoc]
  exact Q.pres.relation_holds c (b ≫ φ.hom)

variable {φ}
variable (hle : ∀ ⦃T : C⦄ (a b : T ⟶ P.pres.B.carrier),
    P.pres.B.relates a b ↔ Q.pres.B.relates (a ≫ φ.hom) (b ≫ φ.hom))
  (hap : ∀ ⦃T : C⦄ (a b : T ⟶ P.pres.B.carrier),
    P.pres.Approx a b ↔ Q.pres.Approx (a ≫ φ.hom) (b ≫ φ.hom))

include hle hap in
theorem isRoundedRelation_isoRelation : P.pres.IsRoundedRelation Q.pres (isoRelation φ) where
  inhabited T b := (Q.pres.row_inhabited (b ≫ φ.hom)).map fun _ x ⟨c, hc⟩ =>
    ⟨c, (holds_isoRelation φ _ _).mpr (by simpa only [Category.assoc] using hc)⟩
  lower T b c c' hc hcc := (holds_isoRelation φ _ _).mpr
    (Approx.lower hcc ((holds_isoRelation φ _ _).mp hc))
  directed T b c c' hc hc' := (row_directed ((holds_isoRelation φ _ _).mp hc)
    ((holds_isoRelation φ _ _).mp hc')).map fun _ x ⟨d, hd, h₁, h₂⟩ =>
      ⟨d, (holds_isoRelation φ _ _).mpr (by simpa only [Category.assoc] using hd), h₁, h₂⟩
  mono T b b' c hbb hc := (holds_isoRelation φ _ _).mpr
    (Approx.upper ((holds_isoRelation φ _ _).mp hc) ((hle b b').mp hbb))
  round T b c hc := by
    have hc' := (holds_isoRelation φ _ _).mp hc
    refine hc'.interpolate.bind fun V x ⟨d, hcd, hdb⟩ => ?_
    refine hdb.interpolate.map fun W y ⟨e, hde, heb⟩ => ⟨e ≫ φ.inv, y ≫ d, ?_, ?_, ?_⟩
    · refine (hap _ _).mpr ?_
      simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using heb
    · refine (holds_isoRelation φ _ _).mpr ?_
      simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using hde
    · simpa only [Category.assoc] using hcd.reindex y

variable (φ) in
theorem isoRelation_admissible : Admissible ρ σ (isoRelation φ) :=
  admissible_pullback ρ σ _ Q.searchable.classified

/-- The arrow `b ↦ s(φ b)` of a carrier isomorphism preserving and reflecting order and
approximation. -/
def isoHom : P ⟶ Q :=
  homOfRelation (isRoundedRelation_isoRelation hle hap) (isoRelation_admissible φ)

@[simp] theorem relation_isoHom : relation (isoHom hle hap) = isoRelation φ :=
  relation_homOfRelation _ _

include hle in
theorem isoHom_relates_symm : ∀ ⦃T : C⦄ (a b : T ⟶ Q.pres.B.carrier),
    Q.pres.B.relates a b ↔ P.pres.B.relates (a ≫ φ.symm.hom) (b ≫ φ.symm.hom) := by
  intro T a b
  have h := hle (a ≫ φ.inv) (b ≫ φ.inv)
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id] at h
  simpa only [Iso.symm_hom] using h.symm

include hap in
theorem isoHom_approx_symm : ∀ ⦃T : C⦄ (a b : T ⟶ Q.pres.B.carrier),
    Q.pres.Approx a b ↔ P.pres.Approx (a ≫ φ.symm.hom) (b ≫ φ.symm.hom) := by
  intro T a b
  have h := hap (a ≫ φ.inv) (b ≫ φ.inv)
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id] at h
  simpa only [Iso.symm_hom] using h.symm

theorem isoHom_comp_isoHom :
    isoHom hle hap ≫ isoHom (isoHom_relates_symm hle) (isoHom_approx_symm hap) = 𝟙 P := by
  apply hom_ext_relation
  apply Family.eq_of_holds_iff
  intro T a b
  rw [holds_relation_comp, holds_relation_id, relation_isoHom, relation_isoHom, hap,
    Q.pres.approx_iff_interpolate]
  constructor
  · intro h
    refine h.map fun V x ⟨c, h₁, h₂⟩ => ⟨c, ?_, ?_⟩
    · have h₃ := (hap _ _).mp ((holds_isoRelation φ.symm _ _).mp h₂)
      simpa only [Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id] using h₃
    · simpa only [Category.assoc] using (holds_isoRelation φ _ _).mp h₁
  · intro h
    refine h.map fun V x ⟨c, h₁, h₂⟩ => ⟨c, ?_, ?_⟩
    · exact (holds_isoRelation φ _ _).mpr (by simpa only [Category.assoc] using h₂)
    · refine (holds_isoRelation φ.symm _ _).mpr ((hap _ _).mpr ?_)
      simpa only [Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id] using h₁

/-- A carrier isomorphism preserving and reflecting order and approximation is an isomorphism
of searchable presentations. -/
def isoOfCarrierIso : P ≅ Q where
  hom := isoHom hle hap
  inv := isoHom (isoHom_relates_symm hle) (isoHom_approx_symm hap)
  hom_inv_id := isoHom_comp_isoHom hle hap
  inv_hom_id := isoHom_comp_isoHom (isoHom_relates_symm hle) (isoHom_approx_symm hap)

end CarrierIso

end SearchablePresentation

/-! ## The approximation diagram theory -/

namespace ApproximationTheory

open PositiveGeometric

/-- The ordinary relations: the order `≤` of each carrier. -/
inductive ApRel (S : Type)
  | le (s : S)

/-- The positive relations: the approximation predicate `ρ(a, b)` of each carrier, and the
rounded relation `m_e(b, c)` of each edge. -/
inductive ApPos (S E : Type)
  | approx (s : S)
  | edge (e : E)

variable {S E : Type} (src tgt : E → S)

/-- The signature of approximation diagrams: a carrier for each sort, with an ordinary order
and a positive approximation relation, and a positive relation for each edge. Every carrier
is searchable. -/
@[reducible] def apSignature : Signature where
  Sorts := S
  Op := Empty
  opArity := Empty.elim
  opSort := Empty.elim
  Rel := ApRel S
  relArity
    | .le s => [s, s]
  PosRel := ApPos S E
  posArity
    | .approx s => [s, s]
    | .edge e => [tgt e, src e]
  searchable _ := True

variable {src tgt}

/-- The arguments `(a, b)` of a binary atom. The head of an arity is its last argument. -/
def args₂ {Γ : List S} {s₁ s₂ : S} (a : Term (apSignature src tgt) Γ s₁)
    (b : Term (apSignature src tgt) Γ s₂) : Args (apSignature src tgt) Γ [s₂, s₁]
  | _, .zero => b
  | _, .succ .zero => a

/-- `a ≤ b`. -/
def leF (s : S) {Γ : List S} (a b : Term (apSignature src tgt) Γ s) :
    Formula (apSignature src tgt) Γ :=
  Formula.rel (Sig := apSignature src tgt) (ApRel.le s) (args₂ a b)

/-- `ρ(a, b)`. -/
def apF (s : S) {Γ : List S} (a b : Term (apSignature src tgt) Γ s) :
    Formula (apSignature src tgt) Γ :=
  Formula.pos (Sig := apSignature src tgt) (ApPos.approx s) (args₂ a b)

/-- `m_e(b, c)`. -/
def edgeF (e : E) {Γ : List S} (b : Term (apSignature src tgt) Γ (src e))
    (c : Term (apSignature src tgt) Γ (tgt e)) : Formula (apSignature src tgt) Γ :=
  Formula.pos (Sig := apSignature src tgt) (ApPos.edge e) (args₂ b c)

/-- The variable at depth `0`, `1`, `2` or `3`. -/
abbrev v₀ {s : S} {Γ : List S} : Term (apSignature src tgt) (s :: Γ) s := .var .zero
abbrev v₁ {s t : S} {Γ : List S} : Term (apSignature src tgt) (t :: s :: Γ) s :=
  .var (.succ .zero)
abbrev v₂ {s t t' : S} {Γ : List S} : Term (apSignature src tgt) (t' :: t :: s :: Γ) s :=
  .var (.succ (.succ .zero))
abbrev v₃ {s t t' t'' : S} {Γ : List S} :
    Term (apSignature src tgt) (t'' :: t' :: t :: s :: Γ) s :=
  .var (.succ (.succ (.succ .zero)))

/-- The sequents of §5.4.4 on one sort. -/
inductive SortAxiom
  /-- `⊤ ⊢_a a ≤ a`. -/
  | refl
  /-- `a ≤ b ∧ b ≤ c ⊢ a ≤ c`. -/
  | trans
  /-- Lower closure, `a' ≤ a ∧ ρ(a, b) ⊢ ρ(a', b)`. -/
  | lower
  /-- Source monotonicity, `ρ(a, b) ∧ b ≤ b' ⊢ ρ(a, b')`. -/
  | upper
  /-- Inhabitedness, `⊤ ⊢_b ∃a ρ(a, b)`. -/
  | inhabited
  /-- Directedness, `ρ(a, b) ∧ ρ(a', b) ⊢ ∃c [ρ(c, b) ∧ a ≤ c ∧ a' ≤ c]`. -/
  | directed
  /-- Refinement, `ρ(a, b) ⊢ a ≤ b`. -/
  | refine
  /-- Interpolation, `ρ(a, b) ⊢ ∃c [ρ(a, c) ∧ ρ(c, b)]`. -/
  | interpolate
  /-- Interpolation, converse, `∃c [ρ(a, c) ∧ ρ(c, b)] ⊢ ρ(a, b)`. -/
  | compose

/-- The sequents of §5.4.5 on one edge. -/
inductive EdgeAxiom
  /-- `⊤ ⊢_b ∃c m(b, c)`. -/
  | inhabited
  /-- `m(b, c) ∧ c' ≤ c ⊢ m(b, c')`. -/
  | lower
  /-- `m(b, c) ∧ m(b, c') ⊢ ∃d [m(b, d) ∧ c ≤ d ∧ c' ≤ d]`. -/
  | directed
  /-- `b ≤ b' ∧ m(b, c) ⊢ m(b', c)`. -/
  | mono
  /-- `m(b, c) ⊢ ∃a, d [ρ(a, b) ∧ m(a, d) ∧ σ(c, d)]`. -/
  | round
  /-- `∃a, d [ρ(a, b) ∧ m(a, d) ∧ σ(c, d)] ⊢ m(b, c)`. -/
  | unround

/-- The axiom sequents: those of §5.4.4 on every sort, and those of §5.4.5 on every edge. -/
inductive ApAxiom (S E : Type)
  | sort (a : SortAxiom) (s : S)
  | edge (a : EdgeAxiom) (e : E)

variable (src tgt)

/-- The contexts of the axioms, head first. -/
def apCtx : ApAxiom S E → List S
  | .sort .refl s => [s]
  | .sort .trans s => [s, s, s]
  | .sort .lower s => [s, s, s]
  | .sort .upper s => [s, s, s]
  | .sort .inhabited s => [s]
  | .sort .directed s => [s, s, s]
  | .sort .refine s => [s, s]
  | .sort .interpolate s => [s, s]
  | .sort .compose s => [s, s]
  | .edge .inhabited e => [src e]
  | .edge .lower e => [tgt e, tgt e, src e]
  | .edge .directed e => [tgt e, tgt e, src e]
  | .edge .mono e => [tgt e, src e, src e]
  | .edge .round e => [tgt e, src e]
  | .edge .unround e => [tgt e, src e]

/-- The premises. In `trans`, `a, b, c` are `v₂, v₁, v₀`; in `lower`, `a', a, b`; in `upper`,
`a, b, b'`; in `directed`, `b, a, a'`; in `refine`, `interpolate` and `compose`, `a, b` are
`v₁, v₀`. On an edge, `b, c, c'` in `lower` and `directed`, `b, b', c` in `mono`,
and `b, c` in `round` and `unround`. -/
def apPremise : (a : ApAxiom S E) → Formula (apSignature src tgt) (apCtx src tgt a)
  | .sort .refl _ => .top
  | .sort .trans s => .conj (leF s v₂ v₁) (leF s v₁ v₀)
  | .sort .lower s => .conj (leF s v₂ v₁) (apF s v₁ v₀)
  | .sort .upper s => .conj (apF s v₂ v₁) (leF s v₁ v₀)
  | .sort .inhabited _ => .top
  | .sort .directed s => .conj (apF s v₁ v₂) (apF s v₀ v₂)
  | .sort .refine s => apF s v₁ v₀
  | .sort .interpolate s => apF s v₁ v₀
  | .sort .compose s => .ex s (.conj (apF s v₂ v₀) (apF s v₀ v₁))
  | .edge .inhabited _ => .top
  | .edge .lower e => .conj (edgeF e v₂ v₁) (leF (tgt e) v₀ v₁)
  | .edge .directed e => .conj (edgeF e v₂ v₁) (edgeF e v₂ v₀)
  | .edge .mono e => .conj (leF (src e) v₂ v₁) (edgeF e v₂ v₀)
  | .edge .round e => edgeF e v₁ v₀
  | .edge .unround e => .ex (src e) (.ex (tgt e)
      (.conj (apF (src e) v₁ v₃) (.conj (edgeF e v₁ v₀) (apF (tgt e) v₂ v₀))))

/-- The conclusions. Under `∃`, the bound variable is `v₀` and the others shift by one. -/
def apConclusion : (a : ApAxiom S E) → Formula (apSignature src tgt) (apCtx src tgt a)
  | .sort .refl s => leF s v₀ v₀
  | .sort .trans s => leF s v₂ v₀
  | .sort .lower s => apF s v₂ v₀
  | .sort .upper s => apF s v₂ v₀
  | .sort .inhabited s => .ex s (apF s v₀ v₁)
  | .sort .directed s => .ex s (.conj (apF s v₀ v₃) (.conj (leF s v₂ v₀) (leF s v₁ v₀)))
  | .sort .refine s => leF s v₁ v₀
  | .sort .interpolate s => .ex s (.conj (apF s v₂ v₀) (apF s v₀ v₁))
  | .sort .compose s => apF s v₁ v₀
  | .edge .inhabited e => .ex (tgt e) (edgeF e v₁ v₀)
  | .edge .lower e => edgeF e v₂ v₀
  | .edge .directed e => .ex (tgt e)
      (.conj (edgeF e v₃ v₀) (.conj (leF (tgt e) v₂ v₀) (leF (tgt e) v₁ v₀)))
  | .edge .mono e => edgeF e v₁ v₀
  | .edge .round e => .ex (src e) (.ex (tgt e)
      (.conj (apF (src e) v₁ v₃) (.conj (edgeF e v₁ v₀) (apF (tgt e) v₂ v₀))))
  | .edge .unround e => edgeF e v₁ v₀

/-- The approximation diagram theory. With one sort and no edges it is the approximation
signature of §5.4.4; with two sorts and one edge it is the rounded-map signature of §5.4.5. -/
@[reducible] def apTheory : Theory where
  toSignature := apSignature src tgt
  Axiom := ApAxiom S E
  axiomCtx := apCtx src tgt
  premise := apPremise src tgt
  conclusion := apConclusion src tgt

variable {src tgt}

/-! ## The axioms at generalized elements -/

section Semantics

omit [MonoidalClosed C]
variable [∀ X : C, Max (Subobject X)] [∀ X : C, Bot (Subobject X)]

namespace ApStructure

variable (M : Structure (apSignature src tgt) C)

/-- `a ≤ b`. -/
def Le (s : S) {T : C} (a b : T ⟶ M.carrier s) : Prop :=
  (M.rel (ApRel.le s)).Factors
    (show T ⟶ ctx M.carrier [s, s] from lift (lift (toUnit T) a) b)

/-- `ρ(a, b)`. -/
def Ap (s : S) {T : C} (a b : T ⟶ M.carrier s) : Prop :=
  (M.pos (ApPos.approx s)).Factors
    (show T ⟶ ctx M.carrier [s, s] from lift (lift (toUnit T) a) b)

/-- `m_e(b, c)`. -/
def Edge (e : E) {T : C} (b : T ⟶ M.carrier (src e)) (c : T ⟶ M.carrier (tgt e)) : Prop :=
  (M.pos (ApPos.edge e)).Factors
    (show T ⟶ ctx M.carrier [tgt e, src e] from lift (lift (toUnit T) b) c)

omit [Regular C] [∀ X : C, Max (Subobject X)] [∀ X : C, Bot (Subobject X)] in
@[simp] theorem interp_var {Γ : List S} {s : S} (v : Var Γ s) :
    (Term.var v : Term (apSignature src tgt) Γ s).interp M = v.proj := rfl

@[simp] theorem factors_leF (s : S) {Γ : List S} (a b : Term (apSignature src tgt) Γ s) {T : C}
    (w : T ⟶ ctx M.carrier Γ) :
    ((leF s a b).interp M).Factors w ↔ Le M s (w ≫ a.interp M) (w ≫ b.interp M) := by
  simp only [leF, Formula.interp, holds_pull]
  have e : (w ≫ lift (lift (toUnit _) (a.interp M)) (b.interp M) :
      T ⟶ (𝟙_ C ⊗ M.carrier s) ⊗ M.carrier s) =
      lift (lift (toUnit T) (w ≫ a.interp M)) (w ≫ b.interp M) := by
    rw [comp_lift, comp_lift, comp_toUnit]
  exact Iff.of_eq (congrArg (M.rel (ApRel.le s)).Factors e)

@[simp] theorem factors_apF (s : S) {Γ : List S} (a b : Term (apSignature src tgt) Γ s) {T : C}
    (w : T ⟶ ctx M.carrier Γ) :
    ((apF s a b).interp M).Factors w ↔ Ap M s (w ≫ a.interp M) (w ≫ b.interp M) := by
  simp only [apF, Formula.interp, holds_pull]
  have e : (w ≫ lift (lift (toUnit _) (a.interp M)) (b.interp M) :
      T ⟶ (𝟙_ C ⊗ M.carrier s) ⊗ M.carrier s) =
      lift (lift (toUnit T) (w ≫ a.interp M)) (w ≫ b.interp M) := by
    rw [comp_lift, comp_lift, comp_toUnit]
  exact Iff.of_eq (congrArg (M.pos (ApPos.approx s)).Factors e)

@[simp] theorem factors_edgeF (e : E) {Γ : List S} (b : Term (apSignature src tgt) Γ (src e))
    (c : Term (apSignature src tgt) Γ (tgt e)) {T : C} (w : T ⟶ ctx M.carrier Γ) :
    ((edgeF e b c).interp M).Factors w ↔ Edge M e (w ≫ b.interp M) (w ≫ c.interp M) := by
  simp only [edgeF, Formula.interp, holds_pull]
  have e' : (w ≫ lift (lift (toUnit _) (b.interp M)) (c.interp M) :
      T ⟶ (𝟙_ C ⊗ M.carrier (src e)) ⊗ M.carrier (tgt e)) =
      lift (lift (toUnit T) (w ≫ b.interp M)) (w ≫ c.interp M) := by
    rw [comp_lift, comp_lift, comp_toUnit]
  exact Iff.of_eq (congrArg (M.pos (ApPos.edge e)).Factors e')

@[simp] theorem factors_conj {Γ : List S} (φ ψ : Formula (apSignature src tgt) Γ) {T : C}
    (w : T ⟶ ctx M.carrier Γ) :
    ((Formula.conj φ ψ).interp M).Factors w ↔ (φ.interp M).Factors w ∧ (ψ.interp M).Factors w :=
  holds_inf ..

@[simp] theorem factors_top {Γ : List S} {T : C} (w : T ⟶ ctx M.carrier Γ) :
    ((Formula.top : Formula (apSignature src tgt) Γ).interp M).Factors w :=
  holds_top _

/-- The empty generalized element. -/
def nil (T : C) : T ⟶ ctx M.carrier [] := toUnit T

/-- Extension of a generalized element of `ctx Γ` by one of `X s`. -/
def cons {Γ : List S} {s : S} {T : C} (w : T ⟶ ctx M.carrier Γ) (x : T ⟶ M.carrier s) :
    T ⟶ ctx M.carrier (s :: Γ) := lift w x

omit [Regular C] [∀ X : C, Max (Subobject X)] [∀ X : C, Bot (Subobject X)] in
@[reassoc (attr := simp)] theorem cons_proj_zero {Γ : List S} {s : S} {T : C}
    (w : T ⟶ ctx M.carrier Γ) (x : T ⟶ M.carrier s) :
    cons M w x ≫ (Var.zero : Var (s :: Γ) s).proj = x :=
  lift_snd _ _

omit [Regular C] [∀ X : C, Max (Subobject X)] [∀ X : C, Bot (Subobject X)] in
@[reassoc (attr := simp)] theorem cons_proj_succ {Γ : List S} {s t : S} {T : C}
    (w : T ⟶ ctx M.carrier Γ) (x : T ⟶ M.carrier s) (v : Var Γ t) :
    cons M w x ≫ (Var.succ v : Var (s :: Γ) t).proj = w ≫ v.proj :=
  lift_fst_assoc _ _ _

theorem factors_ex {Γ : List S} {s : S} (φ : Formula (apSignature src tgt) (s :: Γ)) {T : C}
    (w : T ⟶ ctx M.carrier Γ) :
    ((Formula.ex s φ).interp M).Factors w ↔
      Locally T (fun _ e => ∃ r : _ ⟶ M.carrier s, (φ.interp M).Factors (cons M (e ≫ w) r)) := by
  simp only [Formula.interp]
  refine (holds_exists (fst _ _)
    (φ.interp M : Subobject (ctx M.carrier Γ ⊗ M.carrier s)) w).trans ?_
  constructor
  · intro h
    refine h.map fun S e ⟨a, ha, hφ⟩ => ⟨a ≫ snd _ _, ?_⟩
    have : cons M (e ≫ w) (a ≫ snd _ _) = a := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [cons, ha]
    rwa [this]
  · intro h
    exact h.map fun S e ⟨r, hr⟩ => ⟨lift (e ≫ w) r, lift_fst .., hr⟩

/-- The sequents of §5.4.4 at generalized elements. The converse sequent of interpolation is
read without its existential premise. -/
structure SortLaws : Prop where
  refl : ∀ (s : S) ⦃T : C⦄ (a : T ⟶ M.carrier s), Le M s a a
  trans : ∀ (s : S) ⦃T : C⦄ {a b c : T ⟶ M.carrier s}, Le M s a b → Le M s b c → Le M s a c
  lower : ∀ (s : S) ⦃T : C⦄ {a' a b : T ⟶ M.carrier s}, Le M s a' a → Ap M s a b → Ap M s a' b
  upper : ∀ (s : S) ⦃T : C⦄ {a b b' : T ⟶ M.carrier s}, Ap M s a b → Le M s b b' → Ap M s a b'
  inhabited : ∀ (s : S) ⦃T : C⦄ (b : T ⟶ M.carrier s),
    Locally T (fun _ x => ∃ a, Ap M s a (x ≫ b))
  directed : ∀ (s : S) ⦃T : C⦄ {a a' b : T ⟶ M.carrier s}, Ap M s a b → Ap M s a' b →
    Locally T (fun _ x => ∃ c, Ap M s c (x ≫ b) ∧ Le M s (x ≫ a) c ∧ Le M s (x ≫ a') c)
  refine : ∀ (s : S) ⦃T : C⦄ {a b : T ⟶ M.carrier s}, Ap M s a b → Le M s a b
  interpolate : ∀ (s : S) ⦃T : C⦄ {a b : T ⟶ M.carrier s}, Ap M s a b →
    Locally T (fun _ x => ∃ c, Ap M s (x ≫ a) c ∧ Ap M s c (x ≫ b))
  compose : ∀ (s : S) ⦃T : C⦄ {a b c : T ⟶ M.carrier s}, Ap M s a c → Ap M s c b → Ap M s a b

/-- The sequents of §5.4.5 at generalized elements. The converse sequent of roundedness is
read without its existential premise. -/
structure EdgeLaws : Prop where
  inhabited : ∀ (e : E) ⦃T : C⦄ (b : T ⟶ M.carrier (src e)),
    Locally T (fun _ x => ∃ c, Edge M e (x ≫ b) c)
  lower : ∀ (e : E) ⦃T : C⦄ {b : T ⟶ M.carrier (src e)} {c c' : T ⟶ M.carrier (tgt e)},
    Edge M e b c → Le M (tgt e) c' c → Edge M e b c'
  directed : ∀ (e : E) ⦃T : C⦄ {b : T ⟶ M.carrier (src e)} {c c' : T ⟶ M.carrier (tgt e)},
    Edge M e b c → Edge M e b c' → Locally T (fun _ x => ∃ d, Edge M e (x ≫ b) d ∧
      Le M (tgt e) (x ≫ c) d ∧ Le M (tgt e) (x ≫ c') d)
  mono : ∀ (e : E) ⦃T : C⦄ {b b' : T ⟶ M.carrier (src e)} {c : T ⟶ M.carrier (tgt e)},
    Le M (src e) b b' → Edge M e b c → Edge M e b' c
  round : ∀ (e : E) ⦃T : C⦄ {b : T ⟶ M.carrier (src e)} {c : T ⟶ M.carrier (tgt e)},
    Edge M e b c → Locally T (fun _ x => ∃ a d, Ap M (src e) a (x ≫ b) ∧ Edge M e a d ∧
      Ap M (tgt e) (x ≫ c) d)
  unround : ∀ (e : E) ⦃T : C⦄ {b a : T ⟶ M.carrier (src e)} {c d : T ⟶ M.carrier (tgt e)},
    Ap M (src e) a b → Edge M e a d → Ap M (tgt e) c d → Edge M e b c

/-- The axioms of `apTheory` at generalized elements. -/
structure Laws : Prop where
  sort : SortLaws M
  edge : EdgeLaws M

variable {M}

theorem sortLaws_of_valid
    (h : ∀ a s, (apPremise src tgt (.sort a s)).interp M ≤
      (apConclusion src tgt (.sort a s)).interp M) :
    SortLaws M := by
  refine ⟨fun s T a => ?_, fun s T a b c hab hbc => ?_, fun s T a' a b ha'a hab => ?_,
    fun s T a b b' hab hbb' => ?_, fun s T b => ?_, fun s T a a' b ha ha' => ?_,
    fun s T a b hab => ?_, fun s T a b hab => ?_, fun s T a b c hac hcb => ?_⟩
  · have H : (Formula.top : Formula (apSignature src tgt) [s]).interp M ≤
        (leF s v₀ v₀).interp M := h .refl s
    have := le_iff_holds.mp H (cons M (nil M T) a) (holds_top _)
    simpa only [factors_leF, interp_var, cons_proj_zero] using this
  · have H : (Formula.conj (leF s v₂ v₁) (leF s v₁ v₀) :
        Formula (apSignature src tgt) [s, s, s]).interp M ≤ (leF s v₂ v₀).interp M :=
      h .trans s
    have := le_iff_holds.mp H (cons M (cons M (cons M (nil M T) a) b) c)
      (by simpa only [factors_conj, factors_leF, interp_var, cons_proj_zero, cons_proj_succ]
        using And.intro hab hbc)
    simpa only [factors_leF, interp_var, cons_proj_zero, cons_proj_succ] using this
  · have H : (Formula.conj (leF s v₂ v₁) (apF s v₁ v₀) :
        Formula (apSignature src tgt) [s, s, s]).interp M ≤ (apF s v₂ v₀).interp M :=
      h .lower s
    have := le_iff_holds.mp H (cons M (cons M (cons M (nil M T) a') a) b)
      (by simpa only [factors_conj, factors_leF, factors_apF, interp_var, cons_proj_zero,
        cons_proj_succ] using And.intro ha'a hab)
    simpa only [factors_apF, interp_var, cons_proj_zero, cons_proj_succ] using this
  · have H : (Formula.conj (apF s v₂ v₁) (leF s v₁ v₀) :
        Formula (apSignature src tgt) [s, s, s]).interp M ≤ (apF s v₂ v₀).interp M :=
      h .upper s
    have := le_iff_holds.mp H (cons M (cons M (cons M (nil M T) a) b) b')
      (by simpa only [factors_conj, factors_leF, factors_apF, interp_var, cons_proj_zero,
        cons_proj_succ] using And.intro hab hbb')
    simpa only [factors_apF, interp_var, cons_proj_zero, cons_proj_succ] using this
  · have H : (Formula.top : Formula (apSignature src tgt) [s]).interp M ≤
        (Formula.ex s (apF s v₀ v₁)).interp M := h .inhabited s
    have := le_iff_holds.mp H (cons M (nil M T) b) (holds_top _)
    rw [factors_ex] at this
    refine this.map fun S x ⟨r, hr⟩ => ⟨r, ?_⟩
    simpa only [factors_apF, interp_var, cons_proj_zero, cons_proj_succ, Category.assoc]
      using hr
  · have H : (Formula.conj (apF s v₁ v₂) (apF s v₀ v₂) :
        Formula (apSignature src tgt) [s, s, s]).interp M ≤
        (Formula.ex s (.conj (apF s v₀ v₃) (.conj (leF s v₂ v₀) (leF s v₁ v₀)))).interp M :=
      h .directed s
    have := le_iff_holds.mp H (cons M (cons M (cons M (nil M T) b) a) a')
      (by simpa only [factors_conj, factors_apF, interp_var, cons_proj_zero, cons_proj_succ]
        using And.intro ha ha')
    rw [factors_ex] at this
    refine this.map fun S x ⟨r, hr⟩ => ⟨r, ?_⟩
    simpa only [factors_conj, factors_leF, factors_apF, interp_var, cons_proj_zero,
      cons_proj_succ, Category.assoc] using hr
  · have H : (apF s v₁ v₀ : Formula (apSignature src tgt) [s, s]).interp M ≤
        (leF s v₁ v₀).interp M := h .refine s
    have := le_iff_holds.mp H (cons M (cons M (nil M T) a) b)
      (by simpa only [factors_apF, interp_var, cons_proj_zero, cons_proj_succ] using hab)
    simpa only [factors_leF, interp_var, cons_proj_zero, cons_proj_succ] using this
  · have H : (apF s v₁ v₀ : Formula (apSignature src tgt) [s, s]).interp M ≤
        (Formula.ex s (.conj (apF s v₂ v₀) (apF s v₀ v₁))).interp M := h .interpolate s
    have := le_iff_holds.mp H (cons M (cons M (nil M T) a) b)
      (by simpa only [factors_apF, interp_var, cons_proj_zero, cons_proj_succ] using hab)
    rw [factors_ex] at this
    refine this.map fun S x ⟨r, hr⟩ => ⟨r, ?_⟩
    simpa only [factors_conj, factors_apF, interp_var, cons_proj_zero, cons_proj_succ,
      Category.assoc] using hr
  · have H : (Formula.ex s (.conj (apF s v₂ v₀) (apF s v₀ v₁)) :
        Formula (apSignature src tgt) [s, s]).interp M ≤ (apF s v₁ v₀).interp M :=
      h .compose s
    have := le_iff_holds.mp H (cons M (cons M (nil M T) a) b) (by
      rw [factors_ex]
      refine Locally.here ⟨c, ?_⟩
      simpa only [factors_conj, factors_apF, interp_var, cons_proj_zero, cons_proj_succ,
        Category.id_comp] using And.intro hac hcb)
    simpa only [factors_apF, interp_var, cons_proj_zero, cons_proj_succ] using this

theorem edgeLaws_of_valid
    (h : ∀ a e, (apPremise src tgt (.edge a e)).interp M ≤
      (apConclusion src tgt (.edge a e)).interp M) :
    EdgeLaws M := by
  refine ⟨fun e T b => ?_, fun e T b c c' hbc hc'c => ?_, fun e T b c c' hbc hbc' => ?_,
    fun e T b b' c hbb' hbc => ?_, fun e T b c hbc => ?_, fun e T b a c d hab had hcd => ?_⟩
  · have H : (Formula.top : Formula (apSignature src tgt) [src e]).interp M ≤
        (Formula.ex (tgt e) (edgeF e v₁ v₀)).interp M := h .inhabited e
    have := le_iff_holds.mp H (cons M (nil M T) b) (holds_top _)
    rw [factors_ex] at this
    refine this.map fun S x ⟨r, hr⟩ => ⟨r, ?_⟩
    simpa only [factors_edgeF, interp_var, cons_proj_zero, cons_proj_succ, Category.assoc]
      using hr
  · have H : (Formula.conj (edgeF e v₂ v₁) (leF (tgt e) v₀ v₁) :
        Formula (apSignature src tgt) [tgt e, tgt e, src e]).interp M ≤
        (edgeF e v₂ v₀).interp M := h .lower e
    have := le_iff_holds.mp H (cons M (cons M (cons M (nil M T) b) c) c')
      (by simpa only [factors_conj, factors_leF, factors_edgeF, interp_var, cons_proj_zero,
        cons_proj_succ] using And.intro hbc hc'c)
    simpa only [factors_edgeF, interp_var, cons_proj_zero, cons_proj_succ] using this
  · have H : (Formula.conj (edgeF e v₂ v₁) (edgeF e v₂ v₀) :
        Formula (apSignature src tgt) [tgt e, tgt e, src e]).interp M ≤
        (Formula.ex (tgt e)
          (.conj (edgeF e v₃ v₀) (.conj (leF (tgt e) v₂ v₀) (leF (tgt e) v₁ v₀)))).interp M :=
      h .directed e
    have := le_iff_holds.mp H (cons M (cons M (cons M (nil M T) b) c) c')
      (by simpa only [factors_conj, factors_edgeF, interp_var, cons_proj_zero, cons_proj_succ]
        using And.intro hbc hbc')
    rw [factors_ex] at this
    refine this.map fun S x ⟨r, hr⟩ => ⟨r, ?_⟩
    simpa only [factors_conj, factors_leF, factors_edgeF, interp_var, cons_proj_zero,
      cons_proj_succ, Category.assoc] using hr
  · have H : (Formula.conj (leF (src e) v₂ v₁) (edgeF e v₂ v₀) :
        Formula (apSignature src tgt) [tgt e, src e, src e]).interp M ≤
        (edgeF e v₁ v₀).interp M := h .mono e
    have := le_iff_holds.mp H (cons M (cons M (cons M (nil M T) b) b') c)
      (by simpa only [factors_conj, factors_leF, factors_edgeF, interp_var, cons_proj_zero,
        cons_proj_succ] using And.intro hbb' hbc)
    simpa only [factors_edgeF, interp_var, cons_proj_zero, cons_proj_succ] using this
  · have H : (edgeF e v₁ v₀ : Formula (apSignature src tgt) [tgt e, src e]).interp M ≤
        (Formula.ex (src e) (.ex (tgt e) (.conj (apF (src e) v₁ v₃)
          (.conj (edgeF e v₁ v₀) (apF (tgt e) v₂ v₀))))).interp M := h .round e
    have := le_iff_holds.mp H (cons M (cons M (nil M T) b) c)
      (by simpa only [factors_edgeF, interp_var, cons_proj_zero, cons_proj_succ] using hbc)
    rw [factors_ex] at this
    refine this.bind fun S x ⟨a, ha⟩ => ?_
    rw [factors_ex] at ha
    refine ha.map fun V y ⟨d, hd⟩ => ⟨y ≫ a, d, ?_⟩
    simpa only [factors_conj, factors_apF, factors_edgeF, interp_var, cons_proj_zero,
      cons_proj_succ, Category.assoc] using hd
  · have H : (Formula.ex (src e) (.ex (tgt e) (.conj (apF (src e) v₁ v₃)
          (.conj (edgeF e v₁ v₀) (apF (tgt e) v₂ v₀)))) :
        Formula (apSignature src tgt) [tgt e, src e]).interp M ≤
        (edgeF e v₁ v₀).interp M := h .unround e
    have := le_iff_holds.mp H (cons M (cons M (nil M T) b) c) (by
      rw [factors_ex]
      refine Locally.here ⟨a, ?_⟩
      rw [factors_ex]
      refine Locally.here ⟨d, ?_⟩
      simpa only [factors_conj, factors_apF, factors_edgeF, interp_var, cons_proj_zero,
        cons_proj_succ, Category.id_comp] using And.intro hab (And.intro had hcd))
    simpa only [factors_edgeF, interp_var, cons_proj_zero, cons_proj_succ] using this

theorem valid_of_sortLaws (L : SortLaws M) (a : SortAxiom) (s : S) :
    (apPremise src tgt (.sort a s)).interp M ≤ (apConclusion src tgt (.sort a s)).interp M := by
  cases a with
  | refl =>
    change (Formula.top : Formula (apSignature src tgt) [s]).interp M ≤ (leF s v₀ v₀).interp M
    refine le_iff_holds.mpr fun T w _ => ?_
    simpa only [factors_leF, interp_var] using L.refl s (w ≫ Var.zero.proj)
  | trans =>
    change (Formula.conj (leF s v₂ v₁) (leF s v₁ v₀) :
        Formula (apSignature src tgt) [s, s, s]).interp M ≤ (leF s v₂ v₀).interp M
    refine le_iff_holds.mpr fun T w hw => ?_
    simp only [factors_conj, factors_leF, interp_var] at hw ⊢
    exact L.trans s hw.1 hw.2
  | lower =>
    change (Formula.conj (leF s v₂ v₁) (apF s v₁ v₀) :
        Formula (apSignature src tgt) [s, s, s]).interp M ≤ (apF s v₂ v₀).interp M
    refine le_iff_holds.mpr fun T w hw => ?_
    simp only [factors_conj, factors_leF, factors_apF, interp_var] at hw ⊢
    exact L.lower s hw.1 hw.2
  | upper =>
    change (Formula.conj (apF s v₂ v₁) (leF s v₁ v₀) :
        Formula (apSignature src tgt) [s, s, s]).interp M ≤ (apF s v₂ v₀).interp M
    refine le_iff_holds.mpr fun T w hw => ?_
    simp only [factors_conj, factors_leF, factors_apF, interp_var] at hw ⊢
    exact L.upper s hw.1 hw.2
  | inhabited =>
    change (Formula.top : Formula (apSignature src tgt) [s]).interp M ≤
        (Formula.ex s (apF s v₀ v₁)).interp M
    refine le_iff_holds.mpr fun T w _ => ?_
    rw [factors_ex]
    refine (L.inhabited s (w ≫ Var.zero.proj)).map fun S x ⟨r, hr⟩ => ⟨r, ?_⟩
    simpa only [factors_apF, interp_var, cons_proj_zero, cons_proj_succ, Category.assoc]
      using hr
  | directed =>
    change (Formula.conj (apF s v₁ v₂) (apF s v₀ v₂) :
        Formula (apSignature src tgt) [s, s, s]).interp M ≤
        (Formula.ex s (.conj (apF s v₀ v₃) (.conj (leF s v₂ v₀) (leF s v₁ v₀)))).interp M
    refine le_iff_holds.mpr fun T w hw => ?_
    simp only [factors_conj, factors_apF, interp_var] at hw
    rw [factors_ex]
    refine (L.directed s hw.1 hw.2).map fun S x ⟨r, hr⟩ => ⟨r, ?_⟩
    simpa only [factors_conj, factors_leF, factors_apF, interp_var, cons_proj_zero,
      cons_proj_succ, Category.assoc] using hr
  | refine =>
    change (apF s v₁ v₀ : Formula (apSignature src tgt) [s, s]).interp M ≤
        (leF s v₁ v₀).interp M
    refine le_iff_holds.mpr fun T w hw => ?_
    simp only [factors_leF, factors_apF, interp_var] at hw ⊢
    exact L.refine s hw
  | interpolate =>
    change (apF s v₁ v₀ : Formula (apSignature src tgt) [s, s]).interp M ≤
        (Formula.ex s (.conj (apF s v₂ v₀) (apF s v₀ v₁))).interp M
    refine le_iff_holds.mpr fun T w hw => ?_
    simp only [factors_apF, interp_var] at hw
    rw [factors_ex]
    refine (L.interpolate s hw).map fun S x ⟨r, hr⟩ => ⟨r, ?_⟩
    simpa only [factors_conj, factors_apF, interp_var, cons_proj_zero, cons_proj_succ,
      Category.assoc] using hr
  | compose =>
    change (Formula.ex s (.conj (apF s v₂ v₀) (apF s v₀ v₁)) :
        Formula (apSignature src tgt) [s, s]).interp M ≤ (apF s v₁ v₀).interp M
    refine le_iff_holds.mpr fun T w hw => ?_
    rw [factors_ex] at hw
    refine (locally_holds_iff ((apF s v₁ v₀ : Formula (apSignature src tgt) [s, s]).interp M)
      w).mp (hw.map fun S x ⟨r, hr⟩ => ?_)
    simp only [factors_conj, factors_apF, interp_var, cons_proj_zero, cons_proj_succ,
      Category.assoc] at hr ⊢
    exact L.compose s hr.1 hr.2

theorem valid_of_edgeLaws (L : EdgeLaws M) (a : EdgeAxiom) (e : E) :
    (apPremise src tgt (.edge a e)).interp M ≤ (apConclusion src tgt (.edge a e)).interp M := by
  cases a with
  | inhabited =>
    change (Formula.top : Formula (apSignature src tgt) [src e]).interp M ≤
        (Formula.ex (tgt e) (edgeF e v₁ v₀)).interp M
    refine le_iff_holds.mpr fun T w _ => ?_
    rw [factors_ex]
    refine (L.inhabited e (w ≫ Var.zero.proj)).map fun S x ⟨r, hr⟩ => ⟨r, ?_⟩
    simpa only [factors_edgeF, interp_var, cons_proj_zero, cons_proj_succ, Category.assoc]
      using hr
  | lower =>
    change (Formula.conj (edgeF e v₂ v₁) (leF (tgt e) v₀ v₁) :
        Formula (apSignature src tgt) [tgt e, tgt e, src e]).interp M ≤
        (edgeF e v₂ v₀).interp M
    refine le_iff_holds.mpr fun T w hw => ?_
    simp only [factors_conj, factors_leF, factors_edgeF, interp_var] at hw ⊢
    exact L.lower e hw.1 hw.2
  | directed =>
    change (Formula.conj (edgeF e v₂ v₁) (edgeF e v₂ v₀) :
        Formula (apSignature src tgt) [tgt e, tgt e, src e]).interp M ≤
        (Formula.ex (tgt e)
          (.conj (edgeF e v₃ v₀) (.conj (leF (tgt e) v₂ v₀) (leF (tgt e) v₁ v₀)))).interp M
    refine le_iff_holds.mpr fun T w hw => ?_
    simp only [factors_conj, factors_edgeF, interp_var] at hw
    rw [factors_ex]
    refine (L.directed e hw.1 hw.2).map fun S x ⟨r, hr⟩ => ⟨r, ?_⟩
    simpa only [factors_conj, factors_leF, factors_edgeF, interp_var, cons_proj_zero,
      cons_proj_succ, Category.assoc] using hr
  | mono =>
    change (Formula.conj (leF (src e) v₂ v₁) (edgeF e v₂ v₀) :
        Formula (apSignature src tgt) [tgt e, src e, src e]).interp M ≤
        (edgeF e v₁ v₀).interp M
    refine le_iff_holds.mpr fun T w hw => ?_
    simp only [factors_conj, factors_leF, factors_edgeF, interp_var] at hw ⊢
    exact L.mono e hw.1 hw.2
  | round =>
    change (edgeF e v₁ v₀ : Formula (apSignature src tgt) [tgt e, src e]).interp M ≤
        (Formula.ex (src e) (.ex (tgt e) (.conj (apF (src e) v₁ v₃)
          (.conj (edgeF e v₁ v₀) (apF (tgt e) v₂ v₀))))).interp M
    refine le_iff_holds.mpr fun T w hw => ?_
    simp only [factors_edgeF, interp_var] at hw
    rw [factors_ex]
    refine (L.round e hw).map fun S x ⟨a, d, ha, had, hcd⟩ => ⟨a, ?_⟩
    rw [factors_ex]
    refine Locally.here ⟨d, ?_⟩
    simpa only [factors_conj, factors_apF, factors_edgeF, interp_var, cons_proj_zero,
      cons_proj_succ, Category.assoc, Category.id_comp] using And.intro ha (And.intro had hcd)
  | unround =>
    change (Formula.ex (src e) (.ex (tgt e) (.conj (apF (src e) v₁ v₃)
          (.conj (edgeF e v₁ v₀) (apF (tgt e) v₂ v₀)))) :
        Formula (apSignature src tgt) [tgt e, src e]).interp M ≤
        (edgeF e v₁ v₀).interp M
    refine le_iff_holds.mpr fun T w hw => ?_
    rw [factors_ex] at hw
    refine (locally_holds_iff ((edgeF e v₁ v₀ :
      Formula (apSignature src tgt) [tgt e, src e]).interp M) w).mp
      (hw.bind fun S x ⟨a, ha⟩ => ?_)
    rw [factors_ex] at ha
    refine ha.map fun V y ⟨d, hd⟩ => ?_
    simp only [factors_conj, factors_apF, factors_edgeF, interp_var, cons_proj_zero,
      cons_proj_succ, Category.assoc] at hd ⊢
    exact L.unround e hd.1 hd.2.1 hd.2.2

/-- The axioms of `apTheory` are valid exactly when their readings at generalized elements
hold. -/
theorem valid_iff :
    (∀ a, (apPremise src tgt a).interp M ≤ (apConclusion src tgt a).interp M) ↔ Laws M := by
  refine ⟨fun h => ⟨sortLaws_of_valid fun a s => h _, edgeLaws_of_valid fun a e => h _⟩,
    fun L a => ?_⟩
  cases a with
  | sort a s => exact valid_of_sortLaws L.sort a s
  | edge a e => exact valid_of_edgeLaws L.edge a e

end ApStructure

end Semantics

/-! ## The searchable presentations and arrows of a structure -/

section Presentations

namespace ApStructure

open ApproximationPresentation SearchablePresentation

variable (M : Structure (apSignature src tgt) C)

/-- The order matrix `{(a, b) | a ≤ b}` of a sort. -/
def leMatrix (s : S) : Subobject (M.carrier s ⊗ M.carrier s) :=
  pull (lift (lift (toUnit _) (fst _ _)) (snd _ _) : _ ⟶ ctx M.carrier [s, s])
    (M.rel (ApRel.le s))

/-- The approximation matrix `{(a, b) | ρ(a, b)}` of a sort, the approximant first. -/
def apMatrix (s : S) : Subobject (M.carrier s ⊗ M.carrier s) :=
  pull (lift (lift (toUnit _) (fst _ _)) (snd _ _) : _ ⟶ ctx M.carrier [s, s])
    (M.pos (ApPos.approx s))

/-- The matrix `{(c, b) | m_e(b, c)}` of an edge, a family of target elements over source
elements. -/
def edgeMatrix (e : E) : Subobject (M.carrier (tgt e) ⊗ M.carrier (src e)) :=
  pull (lift (lift (toUnit _) (snd _ _)) (fst _ _) : _ ⟶ ctx M.carrier [tgt e, src e])
    (M.pos (ApPos.edge e))

variable {M}

omit [MonoidalClosed C] in
theorem factors_leMatrix (s : S) {T : C} (a b : T ⟶ M.carrier s) :
    (leMatrix M s).Factors (lift a b) ↔ Le M s a b := by
  refine (holds_pull _ _ _).trans ?_
  have e : (lift a b ≫ lift (lift (toUnit _) (fst _ _)) (snd _ _) :
      T ⟶ (𝟙_ C ⊗ M.carrier s) ⊗ M.carrier s) = lift (lift (toUnit T) a) b := by
    simp
  exact Iff.of_eq (congrArg (M.rel (ApRel.le s)).Factors e)

omit [MonoidalClosed C] in
theorem factors_apMatrix (s : S) {T : C} (a b : T ⟶ M.carrier s) :
    (apMatrix M s).Factors (lift a b) ↔ Ap M s a b := by
  refine (holds_pull _ _ _).trans ?_
  have e : (lift a b ≫ lift (lift (toUnit _) (fst _ _)) (snd _ _) :
      T ⟶ (𝟙_ C ⊗ M.carrier s) ⊗ M.carrier s) = lift (lift (toUnit T) a) b := by
    simp
  exact Iff.of_eq (congrArg (M.pos (ApPos.approx s)).Factors e)

omit [MonoidalClosed C] in
theorem factors_edgeMatrix (e : E) {T : C} (c : T ⟶ M.carrier (tgt e))
    (b : T ⟶ M.carrier (src e)) :
    (edgeMatrix M e).Factors (lift c b) ↔ Edge M e b c := by
  refine (holds_pull _ _ _).trans ?_
  have e' : (lift c b ≫ lift (lift (toUnit _) (snd _ _)) (fst _ _) :
      T ⟶ (𝟙_ C ⊗ M.carrier (src e)) ⊗ M.carrier (tgt e)) = lift (lift (toUnit T) b) c := by
    simp
  exact Iff.of_eq (congrArg (M.pos (ApPos.edge e)).Factors e')

variable (L : SortLaws M)

variable (ρ) in
/-- The basis preorder `(B_s, ≤)` of a sort. -/
@[reducible] def base (s : S) : OmegaCat ρ :=
  OmegaCat.ofMatrix (leMatrix M s) (fun _ x => (factors_leMatrix s x x).mpr (L.refl s x))
    (fun _ _ _ _ h₁ h₂ => (factors_leMatrix s _ _).mpr
      (L.trans s ((factors_leMatrix s _ _).mp h₁) ((factors_leMatrix s _ _).mp h₂)))

omit [MonoidalClosed C] in
theorem relates_base (s : S) {T : C} (a b : T ⟶ M.carrier s) :
    (base ρ L s).relates a b ↔ Le M s a b := by
  simp only [base, OmegaCat.relates, OmegaCat.matrix_ofMatrix]
  exact factors_leMatrix s a b

omit [MonoidalClosed C] in
/-- The rows `{a | ρ(a, b)}` are ideals. -/
theorem isIdeal (s : S) : Ideal.IsIdeal (base ρ L s) (apMatrix M s) where
  lower _ _ _ hab hb := (factors_apMatrix s _ _).mpr
    (L.lower s ((relates_base L s _ _).mp hab) ((factors_apMatrix s _ _).mp hb))
  inhabited j := (L.inhabited s j).map fun _ _ ⟨a, ha⟩ => ⟨a, (factors_apMatrix s _ _).mpr ha⟩
  directed _ _ _ ha hb := (L.directed s ((factors_apMatrix s _ _).mp ha)
    ((factors_apMatrix s _ _).mp hb)).map fun _ _ ⟨c, hc, h₁, h₂⟩ =>
      ⟨c, (factors_apMatrix s _ _).mpr hc, (relates_base L s _ _).mpr h₁,
        (relates_base L s _ _).mpr h₂⟩

variable (ρ) in
/-- The approximation idempotent `r_s : b ↦ {a | ρ(a, b)}` of a sort. -/
def approxArrow (s : S) : base ρ L s ⟶ Ideal.obj (base ρ L s) :=
  OmegaFunctor.ofArrow (Ideal.encode (base ρ L s) (apMatrix M s) (isIdeal L s)) (by
    intro T x y h
    apply (Ideal.relates_iff ..).mpr
    intro V e a ha
    rw [← Category.assoc, Ideal.mem_encode] at ha ⊢
    exact (factors_apMatrix s _ _).mpr (L.upper s ((factors_apMatrix s _ _).mp ha)
      ((relates_base L s _ _).mp ((base ρ L s).reindex e h))))

theorem mem_approxArrow (s : S) {T : C} (a b : T ⟶ M.carrier s) :
    Ideal.Mem (base ρ L s) a (b ≫ (approxArrow ρ L s).arrow) ↔ Ap M s a b := by
  change Ideal.Mem _ a (b ≫ Ideal.encode (base ρ L s) (apMatrix M s) (isIdeal L s)) ↔ _
  exact (Ideal.mem_encode (base ρ L s) (apMatrix M s) (isIdeal L s) a b).trans
    (factors_apMatrix s a b)

theorem approxArrow_le_yoneda (s : S) : approxArrow ρ L s ≤ Ideal.yoneda (base ρ L s) := by
  intro T x
  apply (Ideal.relates_iff ..).mpr
  intro V e a ha
  rw [← Category.assoc, mem_approxArrow] at ha
  rw [← Category.assoc, Ideal.mem_yoneda, relates_base]
  exact L.refine s ha

/-- Interpolation makes `r_s` idempotent. -/
theorem approxArrow_idempotent (s : S) :
    approxArrow ρ L s ≫ Ideal.extend (approxArrow ρ L s) = approxArrow ρ L s := by
  apply OmegaFunctor.ext
  apply Ideal.ext
  intro T b a
  rw [OmegaFunctor.arrow_comp, ← Category.assoc, Ideal.mem_extend, mem_approxArrow]
  constructor
  · rintro ⟨V, d, hd, c, hc, hac⟩
    rw [← Category.assoc, mem_approxArrow] at hc
    rw [mem_approxArrow] at hac
    refine (mem_approxArrow L s a b).mp (Ideal.mem_reflect _ d ?_)
    rw [← Category.assoc, mem_approxArrow]
    exact L.compose s hac hc
  · intro h
    refine (L.interpolate s h).map fun V d ⟨c, hac, hcb⟩ => ⟨c, ?_, ?_⟩
    · rw [← Category.assoc, mem_approxArrow]
      exact hcb
    · rw [mem_approxArrow]
      exact hac

variable (ρ) in
/-- The approximation presentation `(B_s, r_s)` of a sort. -/
@[reducible] def toPresentation (s : S) : ApproximationPresentation ρ where
  B := base ρ L s
  r := approxArrow ρ L s
  le_yoneda := approxArrow_le_yoneda L s
  idempotent := approxArrow_idempotent L s

theorem approx_toPresentation (s : S) {T : C} (a b : T ⟶ M.carrier s) :
    (toPresentation ρ L s).Approx a b ↔ Ap M s a b :=
  mem_approxArrow L s a b

theorem relation_toPresentation (s : S) : (toPresentation ρ L s).relation = apMatrix M s :=
  Family.eq_of_holds_iff fun _ a b => ((toPresentation ρ L s).relation_holds a b).trans
    ((approx_toPresentation L s a b).trans (factors_apMatrix s a b).symm)

/-- The edge relation of a structure satisfying the sequents of §5.4.5 is rounded. The converse
roundedness sequent is not needed: it follows from monotonicity and lower closure. -/
theorem isRoundedRelation_edgeMatrix (EL : EdgeLaws M) (e : E) :
    (toPresentation ρ L (src e)).IsRoundedRelation (toPresentation ρ L (tgt e))
      (edgeMatrix M e) where
  inhabited _ b := (EL.inhabited e b).map fun _ _ ⟨c, hc⟩ =>
    ⟨c, (factors_edgeMatrix e _ _).mpr hc⟩
  lower _ _ _ _ hc hcc := (factors_edgeMatrix e _ _).mpr
    (EL.lower e ((factors_edgeMatrix e _ _).mp hc) ((relates_base L _ _ _).mp hcc))
  directed _ _ _ _ hc hc' := (EL.directed e ((factors_edgeMatrix e _ _).mp hc)
    ((factors_edgeMatrix e _ _).mp hc')).map fun _ _ ⟨d, hd, h₁, h₂⟩ =>
      ⟨d, (factors_edgeMatrix e _ _).mpr hd, (relates_base L _ _ _).mpr h₁,
        (relates_base L _ _ _).mpr h₂⟩
  mono _ _ _ _ hbb hc := (factors_edgeMatrix e _ _).mpr
    (EL.mono e ((relates_base L _ _ _).mp hbb) ((factors_edgeMatrix e _ _).mp hc))
  round _ _ _ hc := (EL.round e ((factors_edgeMatrix e _ _).mp hc)).map
    fun _ _ ⟨a, d, hab, had, hcd⟩ => ⟨a, d, (approx_toPresentation L _ _ _).mpr hab,
      (factors_edgeMatrix e _ _).mpr had, (approx_toPresentation L _ _ _).mpr hcd⟩

variable (ρ σ M) in
/-- A structure is searchable when it satisfies the sequents of §5.4.4, its carriers are
`Σ`-overt and its positive relations are `Σ`-classified. -/
structure IsSearchable : Prop where
  sortLaws : SortLaws M
  overt : ∀ s, Overt ρ σ (M.carrier s)
  admissible : ∀ R, Admissible ρ σ (M.pos R)

variable {L}

theorem IsSearchable.presentation (h : IsSearchable ρ σ M) (s : S) :
    (toPresentation ρ h.sortLaws s).IsSearchable σ where
  overt := h.overt s
  classified := by
    rw [relation_toPresentation]
    exact admissible_pullback ρ σ _ (h.admissible _)

/-- The searchable presentation of a sort. -/
@[reducible] def toSearchable (hD : IsDominance ρ σ) (h : IsSearchable ρ σ M) (s : S) :
    SearchablePresentation hD :=
  ⟨toPresentation ρ h.sortLaws s, h.presentation s⟩

/-- The arrow `m_e` of an edge. -/
def edgeHom (hD : IsDominance ρ σ) (h : IsSearchable ρ σ M) (EL : EdgeLaws M) (e : E) :
    toSearchable hD h (src e) ⟶ toSearchable hD h (tgt e) :=
  homOfRelation (isRoundedRelation_edgeMatrix h.sortLaws EL e)
    (admissible_pullback ρ σ _ (h.admissible _))

@[simp] theorem relation_edgeHom (hD : IsDominance ρ σ) (h : IsSearchable ρ σ M)
    (EL : EdgeLaws M) (e : E) : relation (edgeHom hD h EL e) = edgeMatrix M e :=
  relation_homOfRelation _ _

/-! ### Homomorphisms -/

section Homs

variable {N : Structure (apSignature src tgt) C}

omit [Regular C] [MonoidalClosed C] in
theorem nil_ctxMap (h : ∀ s, M.carrier s ⟶ N.carrier s) (T : C) :
    nil M T ≫ ctxMap h [] = nil N T :=
  toUnit_unique _ _

omit [Regular C] [MonoidalClosed C] in
theorem cons_ctxMap (h : ∀ s, M.carrier s ⟶ N.carrier s) {Γ : List S} {s : S} {T : C}
    (w : T ⟶ ctx M.carrier Γ) (x : T ⟶ M.carrier s) :
    cons M w x ≫ ctxMap h (s :: Γ) = cons N (w ≫ ctxMap h Γ) (x ≫ h s) := by
  refine ctx_hom_ext fun t v => ?_
  rw [Category.assoc, ctxMap_proj]
  cases v with
  | zero => rw [cons_proj_zero_assoc, cons_proj_zero]
  | succ v => rw [cons_proj_succ_assoc, cons_proj_succ, Category.assoc, ctxMap_proj]

omit [MonoidalClosed C] in
theorem le_map (f : M ⟶ N) {s : S} {T : C} {a b : T ⟶ M.carrier s} (h : Le M s a b) :
    Le N s (a ≫ f.map s) (b ≫ f.map s) := by
  have h' : (N.rel (ApRel.le s)).Factors
      (cons M (cons M (nil M T) a) b ≫ ctxMap f.map [s, s]) :=
    (holds_pull _ _ _).mp (Subobject.factors_of_le _ (f.rel (ApRel.le s)) h)
  rw [cons_ctxMap, cons_ctxMap, nil_ctxMap] at h'
  exact h'

omit [MonoidalClosed C] in
theorem ap_map (f : M ⟶ N) {s : S} {T : C} {a b : T ⟶ M.carrier s} (h : Ap M s a b) :
    Ap N s (a ≫ f.map s) (b ≫ f.map s) := by
  have h' : (N.pos (ApPos.approx s)).Factors
      (cons M (cons M (nil M T) a) b ≫ ctxMap f.map [s, s]) :=
    (holds_pull _ _ _).mp (Subobject.factors_of_le _ (f.pos (ApPos.approx s)) h)
  rw [cons_ctxMap, cons_ctxMap, nil_ctxMap] at h'
  exact h'

omit [MonoidalClosed C] in
theorem edge_map (f : M ⟶ N) {e : E} {T : C} {b : T ⟶ M.carrier (src e)}
    {c : T ⟶ M.carrier (tgt e)} (h : Edge M e b c) :
    Edge N e (b ≫ f.map (src e)) (c ≫ f.map (tgt e)) := by
  have h' : (N.pos (ApPos.edge e)).Factors
      (cons M (cons M (nil M T) b) c ≫ ctxMap f.map [tgt e, src e]) :=
    (holds_pull _ _ _).mp (Subobject.factors_of_le _ (f.pos (ApPos.edge e)) h)
  rw [cons_ctxMap, cons_ctxMap, nil_ctxMap] at h'
  exact h'

end Homs

end ApStructure

variable [∀ X : C, Max (Subobject X)] [∀ X : C, Bot (Subobject X)]

namespace ApModel

open ApStructure

variable (M : Model (C := C) ρ σ (apTheory src tgt))

omit [MonoidalClosed C] in
theorem laws : Laws M.toStructure := (valid_iff (M := M.toStructure)).mp M.valid

omit [MonoidalClosed C] in
theorem isSearchable : IsSearchable ρ σ M.toStructure where
  sortLaws := (laws M).sort
  overt s := M.overt s trivial
  admissible := M.pos_admissible

/-- The searchable presentation of a sort of a model. -/
@[reducible] def toSearchable (hD : IsDominance ρ σ) (s : S) : SearchablePresentation hD :=
  ApStructure.toSearchable hD (isSearchable M) s

/-- The arrow of an edge of a model. -/
def edgeHom (hD : IsDominance ρ σ) (e : E) :
    toSearchable M hD (src e) ⟶ toSearchable M hD (tgt e) :=
  ApStructure.edgeHom hD (isSearchable M) (laws M).edge e


/-! ### Isomorphisms of models -/

section Isos

variable {M N : Model (C := C) ρ σ (apTheory src tgt)}

omit [MonoidalClosed C] in
@[reassoc (attr := simp)] theorem map_hom_inv (φ : M ≅ N) (s : S) :
    φ.hom.map s ≫ φ.inv.map s = 𝟙 _ :=
  congrArg (fun f : M.toStructure ⟶ M.toStructure => f.map s) φ.hom_inv_id

omit [MonoidalClosed C] in
@[reassoc (attr := simp)] theorem map_inv_hom (φ : M ≅ N) (s : S) :
    φ.inv.map s ≫ φ.hom.map s = 𝟙 _ :=
  congrArg (fun f : N.toStructure ⟶ N.toStructure => f.map s) φ.inv_hom_id

/-- The carrier isomorphism of a sort. -/
@[simps] def carrierIso (φ : M ≅ N) (s : S) : M.carrier s ≅ N.carrier s where
  hom := φ.hom.map s
  inv := φ.inv.map s
  hom_inv_id := map_hom_inv φ s
  inv_hom_id := map_inv_hom φ s

omit [MonoidalClosed C] in
theorem le_iff_of_iso (φ : M ≅ N) {s : S} {T : C} (a b : T ⟶ M.carrier s) :
    Le M.toStructure s a b ↔ Le N.toStructure s (a ≫ φ.hom.map s) (b ≫ φ.hom.map s) := by
  refine ⟨le_map φ.hom, fun h => ?_⟩
  simpa only [Category.assoc, map_hom_inv, Category.comp_id] using le_map φ.inv h

omit [MonoidalClosed C] in
theorem ap_iff_of_iso (φ : M ≅ N) {s : S} {T : C} (a b : T ⟶ M.carrier s) :
    Ap M.toStructure s a b ↔ Ap N.toStructure s (a ≫ φ.hom.map s) (b ≫ φ.hom.map s) := by
  refine ⟨ap_map φ.hom, fun h => ?_⟩
  simpa only [Category.assoc, map_hom_inv, Category.comp_id] using ap_map φ.inv h

/-- Isomorphic models give isomorphic searchable presentations. -/
def presentationIso (hD : IsDominance ρ σ) (φ : M ≅ N) (s : S) :
    toSearchable M hD s ≅ toSearchable N hD s :=
  SearchablePresentation.isoOfCarrierIso (φ := carrierIso φ s)
    (fun _ a b => ((relates_base (isSearchable M).sortLaws s a b).trans
      ((le_iff_of_iso φ a b).trans (relates_base (isSearchable N).sortLaws s _ _).symm)))
    (fun _ a b => ((approx_toPresentation (isSearchable M).sortLaws s a b).trans
      ((ap_iff_of_iso φ a b).trans (approx_toPresentation (isSearchable N).sortLaws s _ _).symm)))

end Isos

end ApModel

/-! ## The model of a diagram of searchable presentations -/

section Diagrams

variable {hD : IsDominance ρ σ} (R : S → SearchablePresentation hD)
  (m : ∀ e, R (src e) ⟶ R (tgt e))

namespace ApStructure

open ApproximationPresentation SearchablePresentation

/-- The structure of a diagram of searchable presentations and arrows: the orders and
approximation relations of the presentations, and the relations `m_e(b, c)` of the arrows. -/
def ofDiagram : Structure (apSignature src tgt) C where
  carrier s := (R s).pres.B.carrier
  op ω := ω.elim
  rel
    | .le s => pull (lift (fst _ _ ≫ snd _ _) (snd _ _) :
        (𝟙_ C ⊗ (R s).pres.B.carrier) ⊗ (R s).pres.B.carrier ⟶ _) (R s).pres.B.matrix
  pos
    | .approx s => pull (lift (fst _ _ ≫ snd _ _) (snd _ _) :
        (𝟙_ C ⊗ (R s).pres.B.carrier) ⊗ (R s).pres.B.carrier ⟶ _) (R s).pres.relation
    | .edge e => pull (lift (snd _ _) (fst _ _ ≫ snd _ _) :
        (𝟙_ C ⊗ (R (src e)).pres.B.carrier) ⊗ (R (tgt e)).pres.B.carrier ⟶ _) (relation (m e))

omit [∀ X : C, Max (Subobject X)] [∀ X : C, Bot (Subobject X)] in
theorem le_ofDiagram {s : S} {T : C} (a b : T ⟶ (R s).pres.B.carrier) :
    Le (ofDiagram R m) s a b ↔ (R s).pres.B.relates a b := by
  have e : (lift (lift (toUnit T) a) b ≫ (lift (fst _ _ ≫ snd _ _) (snd _ _) :
      (𝟙_ C ⊗ (R s).pres.B.carrier) ⊗ (R s).pres.B.carrier ⟶ _)) = lift a b := by
    simp
  exact (holds_pull _ _ _).trans (Iff.of_eq (congrArg (R s).pres.B.matrix.Factors e))

omit [∀ X : C, Max (Subobject X)] [∀ X : C, Bot (Subobject X)] in
theorem ap_ofDiagram {s : S} {T : C} (a b : T ⟶ (R s).pres.B.carrier) :
    Ap (ofDiagram R m) s a b ↔ (R s).pres.Approx a b := by
  have e : (lift (lift (toUnit T) a) b ≫ (lift (fst _ _ ≫ snd _ _) (snd _ _) :
      (𝟙_ C ⊗ (R s).pres.B.carrier) ⊗ (R s).pres.B.carrier ⟶ _)) = lift a b := by
    simp
  exact (holds_pull _ _ _).trans ((Iff.of_eq (congrArg (R s).pres.relation.Factors e)).trans
    ((R s).pres.relation_holds a b))

omit [∀ X : C, Max (Subobject X)] [∀ X : C, Bot (Subobject X)] in
theorem edge_ofDiagram {e : E} {T : C} (b : T ⟶ (R (src e)).pres.B.carrier)
    (c : T ⟶ (R (tgt e)).pres.B.carrier) :
    Edge (ofDiagram R m) e b c ↔ Family.Holds (relation (m e)) c b := by
  have e' : (lift (lift (toUnit T) b) c ≫ (lift (snd _ _) (fst _ _ ≫ snd _ _) :
      (𝟙_ C ⊗ (R (src e)).pres.B.carrier) ⊗ (R (tgt e)).pres.B.carrier ⟶ _)) = lift c b := by
    simp
  exact (holds_pull _ _ _).trans (Iff.of_eq (congrArg (relation (m e)).Factors e'))

omit [∀ X : C, Max (Subobject X)] [∀ X : C, Bot (Subobject X)] in
/-- The presentations satisfy the sequents of §5.4.4 by (4.11). -/
theorem sortLaws_ofDiagram : SortLaws (ofDiagram R m) where
  refl s _ a := (le_ofDiagram R m a a).mpr ((R s).pres.B.refl a)
  trans s _ _ _ _ h₁ h₂ := (le_ofDiagram R m _ _).mpr
    ((R s).pres.B.trans ((le_ofDiagram R m _ _).mp h₁) ((le_ofDiagram R m _ _).mp h₂))
  lower _ _ _ _ _ h₁ h₂ := (ap_ofDiagram R m _ _).mpr
    (Approx.lower ((le_ofDiagram R m _ _).mp h₁) ((ap_ofDiagram R m _ _).mp h₂))
  upper _ _ _ _ _ h₁ h₂ := (ap_ofDiagram R m _ _).mpr
    (Approx.upper ((ap_ofDiagram R m _ _).mp h₁) ((le_ofDiagram R m _ _).mp h₂))
  inhabited s _ b := ((R s).pres.row_inhabited b).map fun _ _ ⟨a, ha⟩ =>
    ⟨a, (ap_ofDiagram R m _ _).mpr ha⟩
  directed _ _ _ _ _ h h' := (row_directed ((ap_ofDiagram R m _ _).mp h)
    ((ap_ofDiagram R m _ _).mp h')).map fun _ _ ⟨c, hc, h₁, h₂⟩ =>
      ⟨c, (ap_ofDiagram R m _ _).mpr hc, (le_ofDiagram R m _ _).mpr h₁,
        (le_ofDiagram R m _ _).mpr h₂⟩
  refine _ _ _ _ h := (le_ofDiagram R m _ _).mpr (Approx.le ((ap_ofDiagram R m _ _).mp h))
  interpolate _ _ _ _ h := (Approx.interpolate ((ap_ofDiagram R m _ _).mp h)).map
    fun _ _ ⟨c, h₁, h₂⟩ => ⟨c, (ap_ofDiagram R m _ _).mpr h₁, (ap_ofDiagram R m _ _).mpr h₂⟩
  compose _ _ _ _ _ h₁ h₂ := (ap_ofDiagram R m _ _).mpr
    (Approx.trans ((ap_ofDiagram R m _ _).mp h₁) ((ap_ofDiagram R m _ _).mp h₂))

omit [∀ X : C, Max (Subobject X)] [∀ X : C, Bot (Subobject X)] in
/-- The arrows satisfy the sequents of §5.4.5: their relations are rounded (4.16). -/
theorem edgeLaws_ofDiagram : EdgeLaws (ofDiagram R m) where
  inhabited e _ b := ((isRoundedRelation_relation (m e)).inhabited b).map fun _ _ ⟨c, hc⟩ =>
    ⟨c, (edge_ofDiagram R m _ _).mpr hc⟩
  lower e _ _ _ _ hc hcc := (edge_ofDiagram R m _ _).mpr
    ((isRoundedRelation_relation (m e)).lower ((edge_ofDiagram R m _ _).mp hc)
      ((le_ofDiagram R m _ _).mp hcc))
  directed e _ _ _ _ hc hc' := ((isRoundedRelation_relation (m e)).directed
    ((edge_ofDiagram R m _ _).mp hc) ((edge_ofDiagram R m _ _).mp hc')).map
      fun _ _ ⟨d, hd, h₁, h₂⟩ => ⟨d, (edge_ofDiagram R m _ _).mpr hd,
        (le_ofDiagram R m _ _).mpr h₁, (le_ofDiagram R m _ _).mpr h₂⟩
  mono e _ _ _ _ hbb hc := (edge_ofDiagram R m _ _).mpr
    ((isRoundedRelation_relation (m e)).mono ((le_ofDiagram R m _ _).mp hbb)
      ((edge_ofDiagram R m _ _).mp hc))
  round e _ _ _ hc := ((isRoundedRelation_relation (m e)).round
    ((edge_ofDiagram R m _ _).mp hc)).map fun _ _ ⟨a, d, hab, hda, hcd⟩ =>
      ⟨a, d, (ap_ofDiagram R m _ _).mpr hab, (edge_ofDiagram R m _ _).mpr hda,
        (ap_ofDiagram R m _ _).mpr hcd⟩
  unround e _ _ _ _ _ hab had hcd := (edge_ofDiagram R m _ _).mpr
    ((isRoundedRelation_relation (m e)).lower
      ((isRoundedRelation_relation (m e)).mono (Approx.le ((ap_ofDiagram R m _ _).mp hab))
        ((edge_ofDiagram R m _ _).mp had))
      (Approx.le ((ap_ofDiagram R m _ _).mp hcd)))

end ApStructure

namespace ApModel

open ApStructure SearchablePresentation

/-- **The model of a diagram** of searchable presentations and arrows. -/
def ofDiagram : Model (C := C) ρ σ (apTheory src tgt) where
  toStructure := ApStructure.ofDiagram R m
  pos_admissible
    | .approx s => admissible_pullback ρ σ _ (R s).searchable.classified
    | .edge e => admissible_pullback ρ σ _ (m e).property.2
  overt s _ := (R s).searchable.overt
  valid := (valid_iff (M := ApStructure.ofDiagram R m)).mpr
    ⟨sortLaws_ofDiagram R m, edgeLaws_ofDiagram R m⟩

/-- The presentations of the model of a diagram are the given ones. -/
def ofDiagramIso (s : S) : toSearchable (ofDiagram R m) hD s ≅ R s :=
  isoOfCarrierIso (φ := Iso.refl _)
    (fun _ a b => by
      erw [Category.comp_id, Category.comp_id]
      exact (relates_base (isSearchable (ofDiagram R m)).sortLaws s a b).trans
        (le_ofDiagram R m a b))
    (fun _ a b => by
      erw [Category.comp_id, Category.comp_id]
      exact (approx_toPresentation (isSearchable (ofDiagram R m)).sortLaws s a b).trans
        (ap_ofDiagram R m a b))

end ApModel

end Diagrams

end Presentations

end ApproximationTheory

end EffectiveDomainTheory
