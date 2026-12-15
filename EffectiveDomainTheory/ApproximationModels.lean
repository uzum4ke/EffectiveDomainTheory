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

end ApproximationTheory

end EffectiveDomainTheory
