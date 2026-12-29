import EffectiveDomainTheory.Programs.TermInterpretation

/-!
# Terms built from the operations of a signature (Theorem C(4))

A computational signature (Definition 38.20) has total and partial operations. Its terms are the
finite trees whose nodes are these operations, whose leaves are variables, and whose constants are
literals with supplied names. This file connects the implemented presentations of §38 with the term
interpretations of §40, for a family `ops` of operations of the signature.

* `ComputationalSignature.terms ops lits` is the signature of the trees, on the sorts of the
  computational signature.
* `SemanticModel.terms` interprets the terms on the elements. A total operation enters through the
  unit `η^L`, a partial one is itself, and a literal has the element that its name denotes.
* `ImplementedPresentation.terms` interprets the same terms on the names, by the implementations.
* `ImplementedPresentation.implements_terms`: the second interpretation implements the first over
  the name covers. Theorem 40.6 then applies to every term.
* `ImplementedPresentation.eval_terms`, `domainOf_eval_terms`, `eval_terms_value`: the value of a
  term on names denotes its value on the elements named, and the two are defined on the same
  parameters.
* `SemanticModel.total_node`, `SemanticModel.partial_node`: on defined arguments a node has the
  value of its operation.
-/

noncomputable section

universe u v w₁ w₂ w₃

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open CoherentSignature (Var ctx ctxMap ctxMap_proj ctxMap_comp)
open PartialMapClassifier (liftingFunctor)
open EffectiveTopos.Partiality
open Terms PartialSemantics

namespace ComputationalSignature

variable (S : ComputationalSignature.{w₁, w₂})

/-- The operations of a signature, total or partial. -/
abbrev Op := S.Total ⊕ S.Partial

/-- The argument sorts of an operation. -/
abbrev args : S.Op → List S.Sorts := Sum.elim S.totalArgs S.partialArgs

/-- The result sort of an operation. -/
abbrev res : S.Op → S.Sorts := Sum.elim S.totalRes S.partialRes

variable {S}

/-- The signature of the terms built from a family of operations, with constants of the given
sorts. -/
def terms {I : Type} {R : Type w₃} (ops : R → S.Op) (lits : I → S.Sorts) : TreeSignature I R where
  Srt := S.Sorts
  dom r := S.args (ops r)
  cod r := S.res (ops r)
  litSort := lits

end ComputationalSignature

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable {Ω : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}
variable {hD : IsDominance ρ σ} {L : ∀ A : C, PartialMapClassifier ρ σ A}
variable {S : ComputationalSignature.{w₁, w₂}}
variable {I : Type} {R : Type w₃} (ops : R → S.Op) (lits : I → S.Sorts) {Lit : I → C}

namespace SemanticModel

variable (M : SemanticModel L S)

/-- An operation with partial values. A total operation is followed by the unit `η^L`. -/
def opValue : ∀ ω : S.Op, ctx M.carrier (S.args ω) ⟶ (L (M.carrier (S.res ω))).obj
  | .inl ω => M.total ω ≫ (L _).defined
  | .inr ω => M.partialOp ω

/-- **The interpretation of terms on the elements.** -/
def terms (val : ∀ i, Lit i ⟶ M.carrier (lits i)) :
    PartialSemantics L (ComputationalSignature.terms ops lits) Lit where
  X := M.carrier
  op r := M.opValue (ops r)
  lit i := val i ≫ (L _).defined

variable {T : C}

/-- The components of a tuple of defined values. -/
theorem ctxMap_defined_proj {S' : Type} (X : S' → C) {Γ : List S'} (x : T ⟶ ctx X Γ) {t : S'}
    (w : Var Γ t) : (x ≫ ctxMap (fun s => (L (X s)).defined) Γ) ≫ w.proj =
      (x ≫ w.proj) ≫ (L (X t)).defined := by
  rw [Category.assoc, ctxMap_proj, ← Category.assoc]

variable (hD) in
/-- On defined arguments, a node labelled by a total operation has the value of the operation. -/
theorem total_node (ω : S.Total) (x : T ⟶ ctx M.carrier (S.totalArgs ω)) :
    (x ≫ ctxMap (fun s => (L (M.carrier s)).defined) _) ≫
        sharp hD L M.carrier (M.opValue (.inl ω)) =
      (x ≫ M.total ω) ≫ (L _).defined :=
  (sharp_value hD L M.carrier (M.opValue (.inl ω)) _ _).mpr
    ⟨x, fun _ k => ctxMap_defined_proj M.carrier x k, (Category.assoc _ _ _).symm⟩

variable (hD) in
/-- On defined arguments, a node labelled by a partial operation is defined where the operation is,
with its value. -/
theorem partial_node (ω : S.Partial) (x : T ⟶ ctx M.carrier (S.partialArgs ω))
    (y : T ⟶ M.carrier (S.partialRes ω)) :
    (x ≫ ctxMap (fun s => (L (M.carrier s)).defined) _) ≫
        sharp hD L M.carrier (M.opValue (.inr ω)) = y ≫ (L _).defined ↔
      x ≫ M.partialOp ω = y ≫ (L _).defined := by
  refine (sharp_value hD L M.carrier (M.opValue (.inr ω)) _ _).trans ⟨?_, fun h =>
    ⟨x, fun _ k => ctxMap_defined_proj M.carrier x k, h⟩⟩
  rintro ⟨w, hw, h⟩
  have e : w = x := CoherentSignature.ctx_hom_ext fun t k =>
    (cancel_mono (L (M.carrier t)).defined).mp
      ((hw t k).symm.trans (ctxMap_defined_proj M.carrier x k))
  rw [← e]
  exact h

end SemanticModel

namespace ImplementedPresentation

variable {M : SemanticModel L S} (P : ImplementedPresentation hD L M)

/-- The implementation of an operation, with partial values. -/
def opCode : ∀ ω : S.Op, ctx P.names (S.args ω) ⟶ (L (P.names (S.res ω))).obj
  | .inl ω => P.total ω ≫ (L _).defined
  | .inr ω => P.partialOp ω

/-- The implementation of an operation is adequate, for its value and its domain. -/
theorem opCode_adequate : ∀ ω : S.Op,
    Adequate hD L (ctxMap P.cover (S.args ω)) (P.cover (S.res ω)) (M.opValue ω) (P.opCode ω)
  | .inl ω => by
    change (P.total ω ≫ (L _).defined) ≫ (liftingFunctor hD L).map (P.cover _) =
      ctxMap P.cover _ ≫ M.total ω ≫ (L _).defined
    rw [Category.assoc, defined_map, ← Category.assoc, P.total_comm, Category.assoc]
  | .inr ω => P.partial_comm ω

/-- **The interpretation of terms on the names.** A literal has its supplied name. -/
def terms (val : ∀ i, Lit i ⟶ P.names (lits i)) :
    PartialSemantics L (ComputationalSignature.terms ops lits) Lit where
  X := P.names
  op r := P.opCode (ops r)
  lit i := val i ≫ (L _).defined

variable (val : ∀ i, Lit i ⟶ P.names (lits i))

/-- The interpretation on names implements the interpretation on the elements named. -/
theorem implements_terms : Implements hD (P.terms ops lits val)
    (M.terms ops lits fun i => val i ≫ P.cover (lits i)) P.cover where
  op r := P.opCode_adequate (ops r)
  lit i := by
    change (val i ≫ (L _).defined) ≫ (liftingFunctor hD L).map (P.cover _) =
      (val i ≫ P.cover _) ≫ (L _).defined
    rw [Category.assoc, defined_map, Category.assoc]

variable (T : TermAlgebra (ComputationalSignature.terms ops lits) Lit)
variable {W : S.Sorts → C} (w : ∀ s, W s ⟶ (L (P.names s)).obj) (s : S.Sorts)

/-- **Theorem C(4)**: interpreting a term on names, then taking the element named, is interpreting
it on the elements named by its parameters. -/
theorem eval_terms : (P.terms ops lits val).eval hD T w s ≫ (liftingFunctor hD L).map (P.cover s) =
    (M.terms ops lits fun i => val i ≫ P.cover (lits i)).eval hD T
      (fun s => w s ≫ (liftingFunctor hD L).map (P.cover s)) s :=
  (P.implements_terms ops lits val).eval_square T w s

/-- **Theorem C(4)**, "including its domain of definition". -/
theorem domainOf_eval_terms : domainOf L ((P.terms ops lits val).eval hD T w s) =
    domainOf L ((M.terms ops lits fun i => val i ≫ P.cover (lits i)).eval hD T
      (fun s => w s ≫ (liftingFunctor hD L).map (P.cover s)) s) :=
  (P.implements_terms ops lits val).domainOf_eval T w s

/-- The values: a term has the value `x` on the elements exactly when it has a value on the names
which denotes `x`. -/
theorem eval_terms_value {Z : C} (n : Z ⟶ T.obj W s) (x : Z ⟶ M.carrier s) :
    n ≫ (M.terms ops lits fun i => val i ≫ P.cover (lits i)).eval hD T
        (fun s => w s ≫ (liftingFunctor hD L).map (P.cover s)) s = x ≫ (L _).defined ↔
      ∃ c : Z ⟶ P.names s, n ≫ (P.terms ops lits val).eval hD T w s = c ≫ (L _).defined ∧
        c ≫ P.cover s = x :=
  (P.implements_terms ops lits val).eval_value T w n x

end ImplementedPresentation

end EffectiveDomainTheory
