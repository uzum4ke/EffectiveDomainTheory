import EffectiveDomainTheory.Realizers.ModestSearch
import EffectiveDomainTheory.Realizers.RelativePresentationTheorem

/-!
# Constructed witnesses in the modest presentation theorem (Remark 26.2)

On the canonical PER support covers, the individual lifts used by the relative presentation
theorem (Theorem 26.1) are constructed without external choice, in a nondegenerate algebra:

* the names of a context are modest as well as partitioned (`ctxNames_isModest`);
* **operation lifts**: `ChoiceFree.exists_opName`, through the modest PER cover of the target
  sort by Lemma 4.6;
* **carrier homomorphisms**: `ChoiceFree.exists_carrierName` lifts an internal carrier map to the
  PER names; `ChoiceFree.exists_perLift` is the version with an arbitrary partitioned parameter;
* **ordinary proof covers**: `ChoiceFree.exists_relCover` is the PER support cover of
  Lemma 25.5, with its equality transport `ChoiceFree.ProofCover.transport_ctx`; the proof
  transformation of an internal homomorphism for one relation is
  `ChoiceFree.exists_relProof` (into a modest target cover, by Lemma 25.5), also for a change
  of carrier trackers (`ChoiceFree.ExtArrow.exists_relProof_of_name`);
* **semidecidable streams**: `ChoiceFree.exists_posStream`, through the modest stream object;
* **search witnesses**: `ChoiceFree.exists_search`, by Proposition 25.6;
* **axiom transformations**: for external data with modest proof covers every translated
  formula lies over modest names (`ExtData.translate_onModestNames`), and a valid axiom has its
  transformation by Lemma 25.5 (`ChoiceFree.ExtData.exists_axiomProof`).

The uniformly tracked parameter versions are the same lifts from an arbitrary partitioned
parameter assembly: `ChoiceFree.exists_perLift` for carrier maps and
`ChoiceFree.ProofCover.exists_lift` (Lemma 25.5) for proof covers; Lemma 4.6 itself
(`exists_modest_lift`) has an arbitrary partitioned source.

Each lemma constructs one witness. Assembling an external model or an arrow of external models
from them selects one witness for every member of the external families of sorts, operations and
relations of the theory. That simultaneous selection is the one the remark distinguishes from
the individual constructions, and it is the step `Relative.extData` and
`Relative.exists_arrow_of_names` perform.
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
open CoherentSignature (Signature Theory Var ctx ctxMap tuple Structure Model)

variable {A : Type u} {p : RelativePCA A}

/-! ## Modest context names -/

instance partitionedUnit_isModest : (Assembly.partitionedUnit.{u, v} p).IsModest where
  eq_of_realizes _ _ _ _ _ := Subsingleton.elim _ _

/-- The names of a PER-presented context are modest. -/
instance ctxNames_isModest {S : Type} (per : S → PER A) :
    (Γ : List S) → (ctxNames.{u, v} p per Γ).IsModest
  | [] => inferInstanceAs (Assembly.partitionedUnit p).IsModest
  | _ :: Γ =>
    have := ctxNames_isModest per Γ
    inferInstanceAs (Assembly.product _ _).IsModest

/-! ## Translated formulas over modest names -/

namespace ExtData

variable {T : Theory} (D : ExtData.{u, v} p T)

/-- With modest proof covers of the ordinary relations, every translated formula lies over modest
names. -/
theorem translate_onModestNames [∀ R, (D.relNames R).IsModest] :
    {Γ : List T.Sorts} → (φ : CoherentSignature.Formula T.toSignature Γ) →
      (D.translate φ).OnModestNames
  | Γ, .eq _ _ => ctxNames_isModest D.per Γ
  | Γ, .rel R _ => ⟨ctxNames_isModest D.per Γ, inferInstanceAs (D.relNames R).IsModest⟩
  | Γ, .pos _ _ => ctxNames_isModest D.per Γ
  | Γ, .top => ctxNames_isModest D.per Γ
  | Γ, .bot => ctxNames_isModest D.per Γ
  | _, .conj φ ψ => ⟨translate_onModestNames φ, translate_onModestNames ψ⟩
  | _, .disj φ ψ => ⟨translate_onModestNames φ, translate_onModestNames ψ⟩
  | _, .ex _ φ => translate_onModestNames φ

end ExtData

namespace ChoiceFree

variable [Nontrivial A]

section Individual

variable {T : Theory}

/-- **Remark 26.2**, axiom transformations: for external data with modest proof covers, a valid
axiom has a tracked transformation of its proof objects, constructed by Lemma 25.5. -/
theorem ExtData.exists_axiomProof (D : ExtData.{u, v} p T) [∀ R, (D.relNames R).IsModest]
    (a : T.Axiom)
    (h : (T.premise a).interp D.toStructure ≤ (T.conclusion a).interp D.toStructure) :
    ∃ t : (D.translate (T.premise a)).proofCover.obj ⟶
        (D.translate (T.conclusion a)).proofCover.obj,
      t ≫ (D.translate (T.conclusion a)).proofCover.endpoint =
        (D.translate (T.premise a)).proofCover.endpoint := by
  refine (Formula.sequent_valid_iff _ _ (D.translate_onModestNames _)).mp ?_
  rw [Relative.ExtData.interp_translate, Relative.ExtData.interp_translate]
  exact h

omit [Nontrivial A] in
/-- **Proposition 25.1**, the image form, without external choice. Tracked equality transport
makes the cover comparison regular epic by the transport direction of the extensional cover
criterion, which lifts nothing. The statement of `Relative.imageSubobject_eq_of_transport`, whose
proof passes through the whole criterion and so through projectivity. -/
theorem imageSubobject_eq_of_transport {PR P X : Assembly.{u, max u v} p}
    [Assembly.IsPartitioned PR] [Assembly.IsPartitioned P] (q : P ⟶ X) (d : PR ⟶ P)
    (tr : EqualityTransport q d) :
    imageSubobject (Assembly.quotientMap d) = (Subobject.pullback (Assembly.quotientMap q)).obj
      (imageSubobject (Assembly.quotientMap d ≫ Assembly.quotientMap q)) := by
  have : IsRegularEpi (coverComparison (Assembly.quotientMap q) (Assembly.quotientMap d)) :=
    coverComparison_regularEpi_of_transport _ _ (isPullback_quotientMap_fiber q q)
      (isPullback_quotientMap_fiber d (Assembly.fiberFst q q)) (Assembly.quotientMap tr.map) (by
        change Assembly.embedding.map tr.map ≫ Assembly.embedding.map d =
          Assembly.embedding.map _ ≫ Assembly.embedding.map _
        rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
        exact congrArg _ (Assembly.Hom.ext tr.endpoint))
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

omit [Nontrivial A] in
/-- **Theorem 26.1**, validity of the internalized model, without external choice: the axiom
transformations give validity by the transformation direction of Corollary 25.4
(`ProofCover.le_of_map`). The statement of the `valid` field of `ExtModel.toModel`, whose proof
passes through the whole of Corollary 25.4 and so through projective proof names. -/
theorem ExtModel.toModel_valid (M : ExtModel.{u, v} p T) (a : T.Axiom) :
    (T.premise a).interp M.toStructure ≤ (T.conclusion a).interp M.toStructure := by
  rw [← M.interp_translate, ← M.interp_translate]
  exact ProofCover.le_of_map _ _ (M.axiomProof a) (M.axiomProof_endpoint a)

omit [Nontrivial A] in
/-- **Remark 26.2**, carrier maps with a partitioned parameter: a map from a partitioned `Q`
into `X_τ` lifts to the modest PER names `P_τ`, by Lemma 4.6. -/
theorem exists_perLift {τ : PER A} {Q : Assembly.{u, max u v} p} [Assembly.IsPartitioned Q]
    (y : Assembly.quotientObject Q ⟶ Assembly.quotientObject (perAssembly.{u, v} (p := p) τ)) :
    ∃ w : Q ⟶ perCover.{u, v} (p := p) τ, Assembly.quotientMap (w ≫ perQuotient τ) = y := by
  obtain ⟨w, hw⟩ := exists_modest_lift (Assembly.quotientMap (perQuotient.{u, v} (p := p) τ)) y
  exact ⟨w, by rw [quotientMap_comp]; exact hw⟩

omit [Nontrivial A] in
/-- **Remark 26.2**, carrier homomorphisms: a map of PER carriers lifts to the PER names. -/
theorem exists_carrierName {ρ τ : PER A}
    (h : Assembly.quotientObject (perAssembly.{u, v} (p := p) ρ) ⟶
      Assembly.quotientObject (perAssembly.{u, v} (p := p) τ)) :
    ∃ name : perCover.{u, v} (p := p) ρ ⟶ perCover τ,
      Assembly.quotientMap (perQuotient ρ) ≫ h = Assembly.quotientMap (name ≫ perQuotient τ) := by
  obtain ⟨name, hname⟩ := exists_perLift (Assembly.quotientMap (perQuotient ρ) ≫ h)
  exact ⟨name, hname.symm⟩

omit [Nontrivial A] in
/-- **Remark 26.2**, ordinary proof transformations of an internal homomorphism, one relation at
a time. Into a modest target proof cover, the transformation is constructed by Lemma 25.5. The
algebra is nondegenerate: the internal models `M.toModel` are overt on overt sorts by the
choice-free Proposition 25.6, which is for a nondegenerate algebra. -/
theorem exists_relProof [Nontrivial A] {M N : ExtModel.{u, v} p T}
    (h : Structure.Hom M.toModel.toStructure N.toModel.toStructure)
    (name : ∀ s, perCover.{u, v} (p := p) (M.per s) ⟶ perCover (N.per s))
    (hq : ∀ s, Assembly.quotientMap (perQuotient (M.per s)) ≫ h.map s =
      Assembly.quotientMap (name s ≫ perQuotient (N.per s))) (R : T.Rel)
    [(N.relNames R).IsModest] :
    ∃ t : M.relNames R ⟶ N.relNames R,
      t ≫ N.relEndpoint R = M.relEndpoint R ≫ ctxNameMap p name _ := by
  have hcov := fun Γ => ctxCover_ctxMap name h.map hq Γ
  let NR := (N.relCover R).substitute (ctxMap h.map _) (ctxNameMap p name _) (hcov _).symm
  have : (N.relCover R).obj.IsModest := inferInstanceAs (N.relNames R).IsModest
  have : NR.obj.IsModest :=
    Assembly.IsModest.fiber (ctxNameMap p name _) (N.relCover R).endpoint
  obtain ⟨t, ht⟩ := (ProofCover.le_iff (M.relCover R) NR).mp (h.rel R)
  refine ⟨t ≫ Assembly.fiberSnd _ _, ?_⟩
  change t ≫ Assembly.fiberSnd (ctxNameMap p name _) (N.relEndpoint R) ≫ N.relEndpoint R = _
  rw [← Assembly.fiber_condition, ← Category.assoc]
  exact congrArg (· ≫ ctxNameMap p name _) ht

/-- **Remark 26.2** with §26.1, a change of carrier trackers: for tracked carrier maps with
PER-equivalent values to those of an arrow, the proof transformation of one relation into a
modest target cover is constructed by Lemma 25.5. -/
theorem ExtArrow.exists_relProof_of_name {M N : ExtModel.{u, v} p T} (f : ExtArrow M N)
    (name : ∀ s, perCover.{u, v} (p := p) (M.per s) ⟶ perCover (N.per s))
    (h : ∀ s a, perQuotient (N.per s) (name s a) = perQuotient (N.per s) (f.name s a))
    (R : T.Rel) [(N.relNames R).IsModest] :
    ∃ t : M.relNames R ⟶ N.relNames R,
      t ≫ N.relEndpoint R = M.relEndpoint R ≫ ctxNameMap p name _ :=
  exists_relProof f.toHom name (fun s => (f.quotient_map s).trans
    (congrArg _ (Assembly.Hom.ext fun a => (h s a).symm))) R

end Individual

section Externalize

variable {T : Theory} (per : T.Sorts → PER A) (K : InternalModel.{u, v} p T)
  (e : ∀ s, perCarrier p per s ≅ K.carrier s)

omit [Nontrivial A] in
/-- **Remark 26.2**, operation lifts: on the canonical PER covers, an operation lifts on the
product of the source names through the modest target names, by Lemma 4.6. -/
theorem exists_opName (ω : T.Op) :
    ∃ n : ctxNames.{u, v} p per (T.opArity ω) ⟶ perCover (per (T.opSort ω)),
      Assembly.quotientMap (n ≫ perQuotient _) = ctxCover p per _ ≫ (K.transport e).op ω :=
  exists_perLift _

omit [Nontrivial A] in
/-- **Remark 26.2**, ordinary proof covers: every ordinary relation has a modest partitioned
proof cover on the context names, its PER support cover (Lemma 25.5 (i)). -/
theorem exists_relCover (R : T.Rel) :
    ∃ N : ProofCover (ctxCover.{u, v} p per (T.relArity R)) ((K.transport e).rel R),
      N.obj.IsModest :=
  exists_modest_proofCover _ _

/-- **Remark 26.2**, semidecidable streams: each semidecidable classifier lifts to a stream on the
context names through the modest stream object. -/
theorem exists_posStream (R : T.PosRel) :
    ∃ θ : ctxNames.{u, v} p per (T.posArity R) ⟶ streams.{u, v} p,
      streamClassifier θ = (Subobject.pullback (ctxCover p per _)).obj ((K.transport e).pos R) :=
  exists_stream_of_semidecidable _ (semidecidable_pullback _ ((K.transport e).pos_admissible R))

include K e in
/-- **Remark 26.2**, search witnesses: a designated overt sort has a split search
presentation, constructed by Proposition 25.6. -/
theorem exists_search (s : T.Sorts) (hs : T.overtSort s) :
    Nonempty (SplitSearchPresentation.{u, v} (p := p) (per s)) :=
  (overt_iff_splitSearchPresentation (per s)).mp ((K.transport e).overt s hs)

end Externalize

omit [Nontrivial A] in
/-- **Lemma 25.5 (ii)** on a presented context: a modest proof cover has tracked equality
transport. -/
theorem ProofCover.transport_ctx {S : Type} {per : S → PER A} {Γ : List S}
    {R : Subobject (ctx (perCarrier p per) Γ)} (N : ProofCover (ctxCover.{u, v} p per Γ) R)
    [N.obj.IsModest] : Nonempty (EqualityTransport (ctxQuot p per Γ) N.endpoint) := by
  let N' : ProofCover (Assembly.quotientMap (ctxQuot.{u, v} p per Γ))
      ((Subobject.pullback (ctxIso p per Γ).hom).obj R) :=
    ⟨N.obj, N.partitioned, N.endpoint, by
      rw [N.image_eq, ctxCover_eq, Subobject.pullback_comp]⟩
  have : N'.obj.IsModest := inferInstanceAs N.obj.IsModest
  exact ProofCover.transport (ctxQuot p per Γ) N'

end ChoiceFree

end EffectiveDomainTheory.Relative
