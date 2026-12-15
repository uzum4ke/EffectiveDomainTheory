import EffectiveDomainTheory.RelativeEvaluator
import EffectiveDomainTheory.RelativePresentations
import EffectiveDomainTheory.RelativePartialElements
import EffectiveDomainTheory.Signatures
import EffectiveTopos.Topos.ConstantObjects

/-!
# The relative presentation theorem (Part I, §5.4: Theorem 5.14)

Fix a finitary positive-geometric theory `T` (`PositiveGeometric.Theory`). A split external
model in `RT(B, A)` consists of

* PER presentations `ρ_s` of the carriers;
* tracked operations: name maps `P_{ρ⃗} → P_{ρ_ω}` that are extensional for the PERs;
* proof-name presentations of the ordinary relations: a partitioned proof-name assembly over the
  context names, with a tracked equality-transport operation;
* saturated tracked streams for the positive relations;
* split search presentations (Proposition 5.13) for the designated searchable sorts;
* tracked proof transformations for the axioms, over the context names.

An arrow consists of tracked extensional carrier maps preserving the operations, with proof
transformations witnessing ordinary relation preservation and support inclusion for positive
relations. Equality of arrows is equality of the induced carrier maps; the witnesses are not
components of arrow equality (§5.4.1).

**Theorem 5.14**: internalization is an equivalence between split external models and internal
models (`PositiveGeometric.Model`) on modest carriers, with positive relations `Σ`-classified and
designated searchable carriers overt.

The context of a list of sorts is presented by the product of the PER name assemblies
(`ctxNames`), with the product cover `ctxCover`. The formulas of the theory are translated into
the formulas of §5.3.2 over these covers (`translate`), so that Lemma 5.11 and Corollary 5.12
apply to the axioms.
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
open IndexedLogic InternalLogic
open PositiveGeometric (Signature Theory Var ctx ctxMap tuple Structure Model)

variable {A : Type u} (p : RelativePCA A)

/-! ### Presented contexts -/

section Contexts

variable {S : Type} (per : S → PER A)

/-- The carrier `X_ρ` of a PER-presented sort. -/
abbrev perCarrier (s : S) : RealizabilityObject.{u, max u v} p :=
  Assembly.quotientObject (perAssembly.{u, v} (p := p) (per s))

/-- The names of a context: tuples of valid names. -/
def ctxNames : List S → Assembly.{u, max u v} p
  | [] => Assembly.partitionedUnit p
  | s :: Γ => Assembly.product (ctxNames Γ) (perCover (per s))

instance ctxNames_partitioned : (Γ : List S) → Assembly.IsPartitioned (ctxNames.{u, v} p per Γ)
  | [] => inferInstanceAs (Assembly.IsPartitioned (Assembly.partitionedUnit p))
  | _ :: Γ =>
    have := ctxNames_partitioned Γ
    inferInstanceAs (Assembly.IsPartitioned (Assembly.product _ _))

/-- The assembly of tuples of classes. -/
def ctxAsm : List S → Assembly.{u, max u v} p
  | [] => Assembly.partitionedUnit p
  | s :: Γ => Assembly.product (ctxAsm Γ) (perAssembly (per s))

/-- The quotient of tuples of names by the PERs. -/
def ctxQuot : (Γ : List S) → ctxNames.{u, v} p per Γ ⟶ ctxAsm p per Γ
  | [] => 𝟙 _
  | s :: Γ => prodMap (ctxQuot Γ) (perQuotient (per s))

/-- The context cover `P_{ρ⃗} ↠ X_{ρ⃗}`. -/
def ctxCover : (Γ : List S) →
    Assembly.quotientObject (ctxNames.{u, v} p per Γ) ⟶ ctx (perCarrier p per) Γ
  | [] => toUnit _
  | s :: Γ => (Assembly.productComparisonIso _ _).hom ≫
      (ctxCover Γ ⊗ₘ Assembly.quotientMap (perQuotient (per s)))

/-- The context of carriers is the quotient object of the tuples of classes. -/
def ctxIso : (Γ : List S) →
    Assembly.quotientObject (ctxAsm.{u, v} p per Γ) ≅ ctx (perCarrier p per) Γ
  | [] => (RealizabilityObject.globalOneIsTerminal.{u, v} (p := p)).uniqueUpToIso
      isTerminalTensorUnit
  | _ :: Γ => Assembly.productComparisonIso _ _ ≪≫ tensorIso (ctxIso Γ) (Iso.refl _)

theorem ctxCover_eq : (Γ : List S) →
    ctxCover.{u, v} p per Γ = Assembly.quotientMap (ctxQuot p per Γ) ≫ (ctxIso p per Γ).hom
  | [] => toUnit_unique _ _
  | s :: Γ => by
    have h := prodMap_comparison (ctxQuot.{u, v} p per Γ) (perQuotient.{u, v} (p := p) (per s))
    change (Assembly.productComparisonIso _ _).hom ≫ (ctxCover p per Γ ⊗ₘ _) =
      Assembly.quotientMap (prodMap _ _) ≫ (Assembly.productComparisonIso _ _).hom ≫
        ((ctxIso p per Γ).hom ⊗ₘ 𝟙 _)
    rw [← Category.assoc, h, Category.assoc, tensorHom_comp_tensorHom, ← ctxCover_eq Γ,
      Category.comp_id]

instance ctxCover_regularEpi : (Γ : List S) → IsRegularEpi (ctxCover.{u, v} p per Γ)
  | [] => by
    change IsRegularEpi (toUnit _)
    have : IsIso (toUnit (Assembly.quotientObject (ctxNames.{u, v} p per []))) :=
      ⟨⟨RealizabilityObject.globalOneIsTerminal.from _,
        RealizabilityObject.globalOneIsTerminal.hom_ext _ _, toUnit_unique _ _⟩⟩
    infer_instance
  | s :: Γ => by
    have := ctxCover_regularEpi Γ
    change IsRegularEpi ((Assembly.productComparisonIso _ _).hom ≫ (ctxCover p per Γ ⊗ₘ _))
    rw [tensorHom_def]
    have := isRegularEpi_comp (ctxCover p per Γ ▷
      Assembly.quotientObject (perCover.{u, v} (p := p) (per s)))
      (ctx (perCarrier p per) Γ ◁ Assembly.quotientMap (perQuotient (per s)))
    exact isRegularEpi_comp _ _

instance ctxQuot_regularEpi (Γ : List S) :
    IsRegularEpi (Assembly.quotientMap (ctxQuot.{u, v} p per Γ)) := by
  have h : Assembly.quotientMap (ctxQuot.{u, v} p per Γ) = ctxCover p per Γ ≫ (ctxIso p per Γ).inv := by
    rw [ctxCover_eq, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [h]
  exact isRegularEpi_comp _ _

/-- The presented context, as a context of §5.3.2. -/
def nameCtx (Γ : List S) : NameContext.{u, v} p where
  names := ctxNames p per Γ
  obj := ctx (perCarrier p per) Γ
  cover := ctxCover p per Γ

/-- A presented sort, as a one-variable context. -/
def sortCtx (s : S) : NameContext.{u, v} p where
  names := perCover (per s)
  obj := perCarrier p per s
  cover := Assembly.quotientMap (perQuotient (per s))

theorem nameCtx_cons (s : S) (Γ : List S) :
    nameCtx.{u, v} p per (s :: Γ) = (nameCtx p per Γ).extend (sortCtx p per s) := rfl

variable {p per}

/-- Two name tuples present the same element of the context iff they are PER-equivalent. -/
theorem ctxCover_eq_iff {Γ : List S} {W : Assembly.{u, max u v} p}
    (α β : W ⟶ ctxNames.{u, v} p per Γ) :
    Assembly.quotientMap α ≫ ctxCover p per Γ = Assembly.quotientMap β ≫ ctxCover p per Γ ↔
      ∀ w, ctxQuot p per Γ (α w) = ctxQuot p per Γ (β w) := by
  rw [ctxCover_eq, ← Category.assoc, ← Category.assoc, cancel_mono, ← quotientMap_comp,
    ← quotientMap_comp]
  constructor
  · intro h w
    have := Assembly.embedding.map_injective h
    exact congrArg (fun f => f w) this
  · intro h
    exact congrArg _ (Assembly.Hom.ext h)

/-- Descent of a tracked name map that is extensional for the PERs. -/
theorem exists_ctxDesc {Γ : List S} {Y : Assembly.{u, max u v} p}
    (g : ctxNames.{u, v} p per Γ ⟶ Y)
    (hg : ∀ a b, ctxQuot p per Γ a = ctxQuot p per Γ b → g a = g b) :
    ∃ f : ctx (perCarrier p per) Γ ⟶ Assembly.quotientObject Y,
      ctxCover p per Γ ≫ f = Assembly.quotientMap g := by
  refine exists_desc_of_regularEpi _ _ fun {K} a b hab => ?_
  obtain ⟨c⟩ := CoverOf.nonempty K
  obtain ⟨a', ha'⟩ := Assembly.embedding_full (c.cover ≫ a)
  obtain ⟨b', hb'⟩ := Assembly.embedding_full (c.cover ≫ b)
  have h : Assembly.quotientMap a' ≫ ctxCover p per Γ =
      Assembly.quotientMap b' ≫ ctxCover p per Γ := by
    rw [ha', hb', Category.assoc, Category.assoc, hab]
  have h' : a' ≫ g = b' ≫ g :=
    Assembly.Hom.ext fun w => hg _ _ ((ctxCover_eq_iff a' b').mp h w)
  rw [← cancel_epi c.cover, ← Category.assoc, ← Category.assoc]
  change _ = _
  rw [← ha', ← hb']
  change Assembly.quotientMap a' ≫ _ = Assembly.quotientMap b' ≫ _
  rw [← quotientMap_comp, ← quotientMap_comp, h']


variable (p per) in
/-- The name of a variable: projection of a tuple of names. -/
def ctxVar : {Γ : List S} → {s : S} → Var Γ s → (ctxNames.{u, v} p per Γ ⟶ perCover (per s))
  | _, _, .zero => Assembly.snd _ _
  | _ :: Γ, _, .succ v => Assembly.fst (ctxNames p per Γ) (perCover (per _)) ≫ ctxVar v

variable (p per) in
/-- Tupling of names. -/
def nameTuple {W : Assembly.{u, max u v} p} : (Δ : List S) →
    ((t : S) → Var Δ t → (W ⟶ perCover.{u, v} (p := p) (per t))) → (W ⟶ ctxNames p per Δ)
  | [], _ => Assembly.partitionedUnitIsTerminal.from W
  | s :: Δ, f => Assembly.pairLift (nameTuple Δ fun t v => f t v.succ) (f s .zero)

variable (p per) in
theorem nameTuple_var {W : Assembly.{u, max u v} p} :
    {Δ : List S} → (f : (t : S) → Var Δ t → (W ⟶ perCover.{u, v} (p := p) (per t))) →
      {t : S} → (v : Var Δ t) → nameTuple p per Δ f ≫ ctxVar p per v = f t v
  | _ :: _, _, _, .zero => Assembly.pairLift_snd _ _
  | s :: Δ, f, _, .succ v => by
    change nameTuple p per (s :: Δ) f ≫ Assembly.fst (ctxNames p per Δ) (perCover (per s)) ≫
      ctxVar p per v = _
    rw [← Category.assoc, nameTuple, Assembly.pairLift_fst]
    exact nameTuple_var (fun t v => f t v.succ) v

/-- The cover commutes with variable projections. -/
theorem ctxCover_var : {Γ : List S} → {s : S} → (v : Var Γ s) →
    ctxCover.{u, v} p per Γ ≫ v.proj =
      Assembly.quotientMap (ctxVar p per v ≫ perQuotient (per s))
  | _, _, .zero => by
    change ((Assembly.productComparisonIso _ _).hom ≫ (_ ⊗ₘ _)) ≫ snd _ _ = _
    rw [Category.assoc, tensorHom_snd, ← Category.assoc, quotientMap_snd_eq, quotientMap_comp]
    rfl
  | _, _, .succ v => by
    change ((Assembly.productComparisonIso _ _).hom ≫ (_ ⊗ₘ _)) ≫ fst _ _ ≫ v.proj = _
    rw [Category.assoc, tensorHom_fst_assoc, ← Category.assoc, quotientMap_fst_eq,
      ctxCover_var v, ← quotientMap_comp]
    rfl

/-- The cover commutes with tupling. -/
theorem nameTuple_ctxCover {W : Assembly.{u, max u v} p} {Δ : List S}
    (f : (t : S) → Var Δ t → (W ⟶ perCover.{u, v} (p := p) (per t)))
    (g : (t : S) → Var Δ t → (Assembly.quotientObject W ⟶ perCarrier p per t))
    (h : ∀ t v, Assembly.quotientMap (f t v ≫ perQuotient (per t)) = g t v) :
    Assembly.quotientMap (nameTuple p per Δ f) ≫ ctxCover p per Δ = tuple Δ g :=
  PositiveGeometric.ctx_hom_ext fun t v => by
    rw [Category.assoc, ctxCover_var, PositiveGeometric.tuple_proj, ← quotientMap_comp,
      ← Category.assoc, nameTuple_var, h]

end Contexts

/-! ### Images, transport and isomorphisms -/

theorem pullback_exists_comp_iso {C : Type*} [Category C] [HasPullbacks C] [HasImages C]
    {X Y Z : C} (q : X ⟶ Y) (e : Y ≅ Z) (S : Subobject X) :
    (Subobject.pullback (q ≫ e.hom)).obj ((Subobject.«exists» (q ≫ e.hom)).obj S) =
      (Subobject.pullback q).obj ((Subobject.«exists» q).obj S) := by
  rw [Subobject.exists_comp, Subobject.pullback_comp]
  rw [Subobject.exists_iso_map, Subobject.pullback_map_self]

variable {p} in
/-- **Proposition 5.9**, the image form: with tracked equality transport, the image of the
proof-name endpoint is the pulled-back regular image of the relation. -/
theorem imageSubobject_eq_of_transport {PR P X : Assembly.{u, max u v} p}
    [Assembly.IsPartitioned PR] [Assembly.IsPartitioned P] (q : P ⟶ X) (d : PR ⟶ P)
    (tr : EqualityTransport q d) :
    imageSubobject (Assembly.quotientMap d) = (Subobject.pullback (Assembly.quotientMap q)).obj
      (imageSubobject (Assembly.quotientMap d ≫ Assembly.quotientMap q)) := by
  have := (relative_extensional_cover_criterion q d).mpr ⟨tr⟩
  have h₁ : (Subobject.pullback (Assembly.quotientMap q)).obj
      (interpretedRelation (Assembly.quotientMap q) (Assembly.quotientMap d)) =
        Subobject.mk (pullback.fst (Assembly.quotientMap q) (interpretedRelation
          (Assembly.quotientMap q) (Assembly.quotientMap d)).arrow) := by
    conv_lhs => rw [← Subobject.mk_arrow (interpretedRelation _ _)]
    exact Subobject.pullback_obj_mk (IsPullback.of_hasPullback _ _).flip
  change _ = (Subobject.pullback _).obj (interpretedRelation _ _)
  rw [h₁, ← imageSubobject_mono, ← imageSubobject_comp_of_strongEpi
    (coverComparison (Assembly.quotientMap q) (Assembly.quotientMap d)), coverComparison,
    pullback.lift_fst]

/-! ### Split external models -/

instance subobjectJoins : PositiveGeometric.SubobjectJoins (RealizabilityObject.{u, max u v} p) where
  le_sup_left a b := le_sup_left (a := a) (b := b)
  le_sup_right a b := le_sup_right (a := a) (b := b)
  sup_le h k := sup_le h k
  bot_le a := bot_le (a := a)

section External

variable (T : Theory)

/-- The data of a split external model of `T` (§5.4), apart from the axiom transformations. -/
structure ExtData where
  /-- PER presentations of the carriers. -/
  per : T.Sorts → PER A
  /-- Tracked operations on names. -/
  opName : (ω : T.Op) → ctxNames.{u, v} p per (T.opArity ω) ⟶ perCover (per (T.opSort ω))
  /-- The operations are extensional for the PERs. -/
  op_ext : ∀ ω a b, ctxQuot p per (T.opArity ω) a = ctxQuot p per (T.opArity ω) b →
    perQuotient (per (T.opSort ω)) (opName ω a) = perQuotient (per (T.opSort ω)) (opName ω b)
  /-- Proof names of an ordinary relation. -/
  relNames : T.Rel → Assembly.{u, max u v} p
  [relNames_partitioned : ∀ R, Assembly.IsPartitioned (relNames R)]
  /-- The proof-name endpoint. -/
  relEndpoint : (R : T.Rel) → relNames R ⟶ ctxNames p per (T.relArity R)
  /-- Tracked equality transport of proof names. -/
  transport : ∀ R, EqualityTransport (ctxQuot p per (T.relArity R)) (relEndpoint R)
  /-- The stream of a positive relation. -/
  posStream : (R : T.PosRel) → ctxNames p per (T.posArity R) ⟶ streams.{u, v} p
  /-- The streams are saturated: their hits are closed under PER-equivalence. -/
  pos_saturated : ∀ R a b, ctxQuot p per (T.posArity R) a = ctxQuot p per (T.posArity R) b →
    a ∈ Hit (posStream R) → b ∈ Hit (posStream R)
  /-- Split search presentations of the designated searchable sorts. -/
  search : ∀ s, T.searchable s → SplitSearchPresentation.{u, v} (p := p) (per s)

attribute [instance] ExtData.relNames_partitioned

namespace ExtData

variable {p T} (D : ExtData.{u, v} p T)

/-- The carriers `X_{ρ_s}`. -/
abbrev carrier (s : T.Sorts) : RealizabilityObject.{u, max u v} p := perCarrier p D.per s

theorem exists_op (ω : T.Op) :
    ∃ f : ctx D.carrier (T.opArity ω) ⟶ D.carrier (T.opSort ω),
      ctxCover p D.per _ ≫ f = Assembly.quotientMap (D.opName ω ≫ perQuotient _) :=
  exists_ctxDesc _ fun a b h => D.op_ext ω a b h

/-- The operations, internalized by descent. -/
def op (ω : T.Op) : ctx D.carrier (T.opArity ω) ⟶ D.carrier (T.opSort ω) :=
  (D.exists_op ω).choose

theorem cover_op (ω : T.Op) :
    ctxCover p D.per _ ≫ D.op ω = Assembly.quotientMap (D.opName ω ≫ perQuotient _) :=
  (D.exists_op ω).choose_spec

/-- The ordinary relations, internalized by regular images. -/
def rel (R : T.Rel) : Subobject (ctx D.carrier (T.relArity R)) :=
  imageSubobject (Assembly.quotientMap (D.relEndpoint R) ≫ ctxCover p D.per _)

/-- The positive relations, internalized as the images of the stream classifiers. -/
def pos (R : T.PosRel) : Subobject (ctx D.carrier (T.posArity R)) :=
  (Subobject.«exists» (ctxCover p D.per _)).obj (streamClassifier (D.posStream R))

/-- The internal structure. -/
def toStructure : Structure T.toSignature (RealizabilityObject.{u, max u v} p) where
  carrier := D.carrier
  op := D.op
  rel := D.rel
  pos := D.pos

theorem pullback_rel (R : T.Rel) :
    (Subobject.pullback (ctxCover p D.per _)).obj (D.rel R) =
      imageSubobject (Assembly.quotientMap (D.relEndpoint R)) := by
  rw [rel, ← exists_imageSubobject, ctxCover_eq, pullback_exists_comp_iso,
    exists_imageSubobject]
  exact (imageSubobject_eq_of_transport _ _ (D.transport R)).symm

/-- The selected proof cover of an ordinary relation. -/
def relCover (R : T.Rel) : ProofCover (ctxCover p D.per (T.relArity R)) (D.rel R) :=
  ⟨D.relNames R, inferInstance, D.relEndpoint R, (D.pullback_rel R).symm⟩

theorem pullback_pos (R : T.PosRel) :
    (Subobject.pullback (ctxCover p D.per _)).obj (D.pos R) =
      streamClassifier (D.posStream R) := by
  rw [pos, ctxCover_eq, pullback_exists_comp_iso,
    pullback_exists_streamClassifier_of_invariant _ _ (D.pos_saturated R)]

/-- **Theorem 5.4**: a positive relation given by a saturated stream is `Σ`-classified. -/
theorem pos_semidecidable (R : T.PosRel) : Semidecidable p (D.pos R) :=
  semidecidable_of_cover (ctxCover p D.per _) _ (by
    rw [pullback_pos]
    exact streamClassifier_semidecidable _)

/-- **Proposition 5.13**: a sort with a split search presentation is overt. -/
theorem overt (s : T.Sorts) (hs : T.searchable s) :
    Overt truthRepresentation (sigmaTruth.{u, v} p) (D.carrier s) :=
  (overt_iff_splitSearchPresentation (D.per s)).mpr ⟨D.search s hs⟩

/-! ### Translation of formulas into formula covers -/

/-- The tracked evaluator of a term on names. -/
def nameEval {Γ : List T.Sorts} : {s : T.Sorts} → PositiveGeometric.Term T.toSignature Γ s →
    (ctxNames.{u, v} p D.per Γ ⟶ perCover (D.per s))
  | _, .var v => ctxVar p D.per v
  | _, .op ω args => nameTuple p D.per _ (fun t v => nameEval (args t v)) ≫ D.opName ω

/-- The tracked evaluator of an assignment of terms. -/
def nameArgs {Γ Δ : List T.Sorts} (args : PositiveGeometric.Args T.toSignature Γ Δ) :
    ctxNames.{u, v} p D.per Γ ⟶ ctxNames p D.per Δ :=
  nameTuple p D.per Δ fun t v => D.nameEval (args t v)

/-- The evaluator of a term tracks its interpretation. -/
theorem cover_term {Γ : List T.Sorts} : {s : T.Sorts} →
    (t : PositiveGeometric.Term T.toSignature Γ s) →
    ctxCover p D.per Γ ≫ t.interp D.toStructure =
      Assembly.quotientMap (D.nameEval t ≫ perQuotient (D.per s))
  | _, .var v => ctxCover_var v
  | _, .op ω args => by
    change ctxCover p D.per _ ≫ tuple _ (fun t v => (args t v).interp D.toStructure) ≫
      D.op ω = _
    rw [← Category.assoc, PositiveGeometric.comp_tuple, ← nameTuple_ctxCover
      (fun t v => D.nameEval (args t v)) _ (fun t v => (cover_term (args t v)).symm),
      Category.assoc, cover_op, ← quotientMap_comp]
    rfl

theorem cover_args {Γ Δ : List T.Sorts} (args : PositiveGeometric.Args T.toSignature Γ Δ) :
    Assembly.quotientMap (D.nameArgs args) ≫ ctxCover p D.per Δ =
      ctxCover p D.per Γ ≫ PositiveGeometric.Args.interp D.toStructure args := by
  rw [nameArgs, nameTuple_ctxCover _ _ (fun t v => (D.cover_term (args t v)).symm),
    PositiveGeometric.comp_tuple]

/-- The formula over the context cover with the selected atomic covers (§5.3.2). -/
def translate : {Γ : List T.Sorts} → PositiveGeometric.Formula T.toSignature Γ →
    Formula (nameCtx.{u, v} p D.per Γ)
  | _, .eq a b => .eq (a.interp D.toStructure) (b.interp D.toStructure)
      (D.nameEval a ≫ perQuotient _) (D.nameEval b ≫ perQuotient _) (D.cover_term a)
      (D.cover_term b)
  | _, .rel R args => .rel (Δ := nameCtx p D.per (T.relArity R)) (D.relCover R)
      (PositiveGeometric.Args.interp D.toStructure args) (D.nameArgs args) (D.cover_args args)
  | _, .pos R args => .pos (Δ := nameCtx p D.per (T.posArity R)) (D.posStream R)
      (D.pullback_pos R).symm (PositiveGeometric.Args.interp D.toStructure args)
      (D.nameArgs args) (D.cover_args args)
  | _, .top => .top
  | _, .bot => .bot
  | _, .conj φ ψ => .conj (translate φ) (translate ψ)
  | _, .disj φ ψ => .disj (translate φ) (translate ψ)
  | _, .ex s φ => .ex (sortCtx p D.per s) (translate φ)

theorem interp_translate : {Γ : List T.Sorts} → (φ : PositiveGeometric.Formula T.toSignature Γ) →
    (D.translate φ).interp = φ.interp D.toStructure
  | _, .eq _ _ => rfl
  | _, .rel _ _ => rfl
  | _, .pos _ _ => rfl
  | _, .top => rfl
  | _, .bot => rfl
  | _, .conj φ ψ => by
    change (D.translate φ).interp ⊓ (D.translate ψ).interp = _
    rw [interp_translate φ, interp_translate ψ]
    rfl
  | _, .disj φ ψ => by
    change (D.translate φ).interp ⊔ (D.translate ψ).interp = _
    rw [interp_translate φ, interp_translate ψ]
    rfl
  | _, .ex s φ => by
    change (Subobject.«exists» (fst _ _)).obj (D.translate φ).interp = _
    rw [interp_translate φ]
    rfl

end ExtData

/-- A split external model of `T` (§5.4): external data with tracked proof transformations
`P_φ → P_ψ` over the context names for the axioms `φ ⊢ ψ`. -/
structure ExtModel extends ExtData.{u, v} p T where
  axiomProof : ∀ a, (toExtData.translate (T.premise a)).proofCover.obj ⟶
    (toExtData.translate (T.conclusion a)).proofCover.obj
  axiomProof_endpoint : ∀ a, axiomProof a ≫
      (toExtData.translate (T.conclusion a)).proofCover.endpoint =
    (toExtData.translate (T.premise a)).proofCover.endpoint

/-- The internal models in `RT(B, A)`: positive relations `Σ`-classified, searchable sorts
overt. -/
abbrev InternalModel (T : Theory) :=
  Model (C := RealizabilityObject.{u, max u v} p) truthRepresentation (sigmaTruth.{u, v} p) T

/-- **Theorem 5.14**, objects: internalization of a split external model. Axiom
transformations give validity by Corollary 5.12. -/
def ExtModel.toModel (M : ExtModel.{u, v} p T) : InternalModel.{u, v} p T where
  toStructure := M.toExtData.toStructure
  pos_admissible R := M.pos_semidecidable R
  overt s hs := M.overt s hs
  valid a := by
    rw [← M.interp_translate, ← M.interp_translate]
    exact (Formula.sequent_valid_iff _ _).mpr ⟨M.axiomProof a, M.axiomProof_endpoint a⟩

end External

end EffectiveDomainTheory.Relative
