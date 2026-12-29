import EffectiveDomainTheory.Programs.ExposedPresentations
import EffectiveDomainTheory.Programs.RefinementInvariance
import EffectiveDomainTheory.Realizers.ModestPartialMaps
import EffectiveDomainTheory.Realizers.RelativePartialElements

/-!
# The name returned by a partial operation (Definition 38.20)

"A partial operation retains a stream classifying the pulled-back domain and a tracked value on its
hit assembly." Let `P` be the product of the input names, `θ : P → 2ᴺ` its stream, `A ↪ P` the hit
support and `v : H_θ → C_t` its value.

* `Relative.HitPartial P W` is this data: a tracked stream and a tracked value on `H_θ`.
* **The section `s_θ`.** `HitPartial.leastHit : A → H_θ`, `a ↦ (a, min {n | θ_a(n) = 1})`. It is tracked
  by first-hit search, it is a section of the projection (`HitPartial.leastHit_section`), and it is
  determined by minimality (`HitPartial.leastHit_le`, `HitPartial.eq_leastHit`).
* **The map `ô : P → LC_t`.** `HitPartial.toPartial` classifies `P ↩ A → C_t` with value `v s_θ`. Its
  domain is exactly the hit support (`HitPartial.domainOf_toPartial`).
* **Interpretation.** `HitPartial.Implements q r o` says that the stream classifies the pulled-back
  domain of `o` and the value interprets its result. Then `q_t v` is constant on the fibres of
  `H_θ ↠ A` (`HitPartial.Implements.value_constant`), so each hit gives the same result as the least
  one (`HitPartial.Implements.value_leastHit`), and `L(q_t) ô = o(∏ q)`
  (`HitPartial.Implements.adequate`).
* **Changes.** Reindexing a stream preserves its least hit (`HitPartial.leastHit_reindex`,
  `HitPartial.toPartial_reindex`, `HitPartial.Implements.reindex`). Two implementations of one
  operation have the same domain and the same interpreted value (`HitPartial.Implements.change`).
* `Relative.HitImplementation` is the implemented presentation of a signature in this form,
  `HitImplementation.toTrackedImplementation` the presentation with values on the hit support, and
  `Relative.exists_hitImplementation` its existence on partitioned covers.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v

namespace EffectiveDomainTheory.Relative

open CategoryTheory CategoryTheory.Limits
open EffectiveTopos EffectiveTopos.Computability EffectiveTopos.Realizability
open EffectiveTopos.RealizabilityObject EffectiveTopos.Partiality
open Programs IndexedLogic
open PartialMapClassifier (liftingFunctor)

variable {A : Type u} {p : RelativePCA A}

/-- **Definition 38.20**: the data retained by a partial operation. A tracked stream on the input
names, and a tracked value on its hit assembly. -/
structure HitPartial (V W : Assembly.{u, max u v} p) where
  /-- The stream which classifies the domain. -/
  stream : TrArrow V (streams.{u, v} p)
  /-- The value on the hit assembly. -/
  value : TrArrow (hitAssembly stream.toHom) W

namespace HitPartial

variable {V V' W : Assembly.{u, max u v} p} (s : HitPartial V W)

/-- The hit support `A ↪ P`, with the names of `P`. -/
abbrev support : Assembly.{u, max u v} p :=
  Assembly.restrict V (fun a => a ∈ Hit s.stream.toHom)

/-! ## The section of least hits -/

/-- **The section `s_θ : A → H_θ`**, `a ↦ (a, min {n | θ_a(n) = 1})`, tracked by first-hit search. -/
def leastHit : TrArrow s.support (hitAssembly s.stream.toHom) where
  toFun a := ⟨(a.val, ULift.up (Nat.find a.property)), Nat.find_spec a.property⟩
  tracker := firstHitCode p s.stream.tracker p.identity
  tracker_mem := firstHitCode_mem s.stream.tracker_mem RelativePCA.identity_mem
  tracks n a ha := by
    obtain ⟨c, hc, hcs⟩ := s.stream.tracks n a.val ha
    refine ⟨p.pair n (numeral p (Nat.find a.property)), ?_, n, rfl, ha⟩
    rw [app_firstHitCode hc ((streams_realizes_iff c _).mp hcs) a.property]
    simp

/-- `s_θ` is a section of the projection of the hit assembly. -/
theorem leastHit_section : s.leastHit.toHom ≫ hitProj s.stream.toHom =
    Assembly.inclusion V (fun a => a ∈ Hit s.stream.toHom) :=
  Assembly.Hom.ext fun _ => rfl

/-- The stage of `s_θ a` is minimal: any witnessing hit bounds the search. -/
theorem leastHit_le (h : hitAssembly s.stream.toHom) :
    (s.leastHit ⟨h.val.1, h.val.2.down, h.property⟩).val.2.down ≤ h.val.2.down :=
  Nat.find_min' _ h.property

/-- **Uniqueness of the minimum**: a hit over `a` with minimal stage is `s_θ a`. -/
theorem eq_leastHit (h : hitAssembly s.stream.toHom)
    (hmin : ∀ h' : hitAssembly s.stream.toHom, h'.val.1 = h.val.1 →
      h.val.2.down ≤ h'.val.2.down) :
    h = s.leastHit ⟨h.val.1, h.val.2.down, h.property⟩ :=
  Subtype.ext (Prod.ext rfl (ULift.ext (le_antisymm (hmin _ rfl) (s.leastHit_le h))))

theorem mk_support : Subobject.mk (Assembly.quotientMap
    (Assembly.inclusion V (fun a => a ∈ Hit s.stream.toHom))) =
      streamClassifier s.stream.toHom := by
  rw [← imageSubobject_mono, ChoiceFree.imageSubobject_hitSupport]

/-- The value at the least hit, on exactly the hit support. -/
def toTrPartial : TrPartial V W where
  dom a := a ∈ Hit s.stream.toHom
  value := s.leastHit.comp s.value
  semidecidable := by
    rw [s.mk_support]
    exact streamClassifier_semidecidable _

variable (L : ∀ Y : RealizabilityObject.{u, max u v} p,
  PartialMapClassifier truthRepresentation (sigmaTruth.{u, v} p) Y)

/-- **The map `ô : P → L C_t`** classifying `P ↩ A → C_t` with value `v s_θ`. -/
def toPartial : Assembly.quotientObject V ⟶ (L (Assembly.quotientObject W)).obj :=
  s.toTrPartial.toPartial L

theorem toPartial_pullback : IsPullback (Assembly.quotientMap (s.leastHit.comp s.value).toHom)
    (Assembly.quotientMap (Assembly.inclusion V (fun a => a ∈ Hit s.stream.toHom)))
    (L _).defined (s.toPartial L) :=
  (L _).name_pullback _ _ s.toTrPartial.semidecidable

/-- **The domain of `ô` is exactly the hit support.** -/
theorem domainOf_toPartial : domainOf L (s.toPartial L) = streamClassifier s.stream.toHom :=
  (Subobject.pullback_obj_mk (s.toPartial_pullback L)).trans s.mk_support

/-! ## Interpretation -/

variable {X Y : RealizabilityObject.{u, max u v} p}

/-- **Definition 38.20**: the stream classifies the domain of `o` pulled back to the names, and the
value interprets the semantic result on every hit. -/
structure Implements (q : Assembly.quotientObject V ⟶ X) (r : Assembly.quotientObject W ⟶ Y)
    (o : X ⟶ (L Y).obj) : Prop where
  domain : streamClassifier s.stream.toHom = pull q (domainOf L o)
  value : Assembly.quotientMap (hitProj s.stream.toHom) ≫ q ≫ o =
    Assembly.quotientMap s.value.toHom ≫ r ≫ (L Y).defined

namespace Implements

variable {s L} {q : Assembly.quotientObject V ⟶ X} {r : Assembly.quotientObject W ⟶ Y}
variable {o : X ⟶ (L Y).obj}

/-- **On the fibres of `H_θ ↠ A` it is `q_t v` that is constant.** -/
theorem value_constant (h : s.Implements L q r o) :
    Assembly.quotientMap (Assembly.fiberFst (hitProj s.stream.toHom) (hitProj s.stream.toHom)) ≫
        Assembly.quotientMap s.value.toHom ≫ r =
      Assembly.quotientMap (Assembly.fiberSnd (hitProj s.stream.toHom) (hitProj s.stream.toHom)) ≫
        Assembly.quotientMap s.value.toHom ≫ r := by
  apply (cancel_mono (L Y).defined).mp
  simp only [Category.assoc]
  rw [← h.value, ← Category.assoc, ← Category.assoc (Assembly.quotientMap (Assembly.fiberSnd _ _)),
    ← quotientMap_comp, ← quotientMap_comp, PartialPresentation.fiber_hitProj]

/-- Every hit gives the interpreted value of the least hit. -/
theorem value_leastHit (h : s.Implements L q r o) :
    Assembly.quotientMap (ChoiceFree.hitToSupport s.stream.toHom) ≫
        Assembly.quotientMap (s.leastHit.comp s.value).toHom ≫ r =
      Assembly.quotientMap s.value.toHom ≫ r := by
  apply (cancel_mono (L Y).defined).mp
  simp only [Category.assoc]
  rw [← h.value, TrArrow.toHom_comp, quotientMap_comp, Category.assoc, ← h.value,
    ← Category.assoc (Assembly.quotientMap s.leastHit.toHom), ← quotientMap_comp,
    s.leastHit_section, ← Category.assoc, ← quotientMap_comp,
    ChoiceFree.hitToSupport_inclusion]

/-- **`L(q_t) ô = o (∏ q)`**: the implementation computes the operation, domains included. -/
theorem adequate (h : s.Implements L q r o) :
    Adequate rosoliniDominance L q r o (s.toPartial L) := by
  refine name_map_eq rosoliniDominance _ _ s.toTrPartial.semidecidable r (q ≫ o) ?_ ?_
  · refine Eq.trans ?_ s.mk_support.symm
    rw [h.domain]
    exact Subobject.pullback_comp q o _
  · change Assembly.quotientMap (Assembly.inclusion V (fun a => a ∈ Hit s.stream.toHom)) ≫ q ≫ o =
      (Assembly.quotientMap (s.leastHit.comp s.value).toHom ≫ r) ≫ (L Y).defined
    rw [← s.leastHit_section, quotientMap_comp, Category.assoc, h.value, TrArrow.toHom_comp,
      quotientMap_comp]
    simp only [Category.assoc]

/-- **Changing the implementation preserves the domain and the interpreted value.** -/
theorem change {W' : Assembly.{u, max u v} p} {s' : HitPartial V W'}
    {r' : Assembly.quotientObject W' ⟶ Y} (h : s.Implements L q r o)
    (h' : s'.Implements L q r' o) :
    domainOf L (s.toPartial L) = domainOf L (s'.toPartial L) ∧
      s.toPartial L ≫ (liftingFunctor rosoliniDominance L).map r =
        s'.toPartial L ≫ (liftingFunctor rosoliniDominance L).map r' :=
  ⟨by rw [domainOf_toPartial, domainOf_toPartial, h.domain, h'.domain],
    Eq.trans h.adequate (Eq.symm h'.adequate)⟩

end Implements

/-! ## Reindexing -/

/-- A change of input names acts on hits. -/
def hitReindex (f : TrArrow V' V) (θ : TrArrow V (streams.{u, v} p)) :
    TrArrow (hitAssembly (f.comp θ).toHom) (hitAssembly θ.toHom) where
  toFun h := ⟨(f h.val.1, h.val.2), h.property⟩
  tracker := p.fanout (p.compose f.tracker p.first) p.second
  tracker_mem := RelativePCA.fanout_mem
    (RelativePCA.compose_mem f.tracker_mem RelativePCA.first_mem) RelativePCA.second_mem
  tracks := by
    rintro _ h ⟨a, rfl, ha⟩
    refine ⟨p.pair (f.apply ha) (numeral p h.val.2.down), ?_, _, rfl, f.realizes_apply ha⟩
    simp only [p.app_fanout, p.app_compose, p.first_pair, p.second_pair, Part.bind_some,
      Part.map_some]
    exact Part.mem_bind (f.apply_mem ha) (Part.mem_some _)

/-- Substitution of a tracked change of input names. -/
def reindex (f : TrArrow V' V) : HitPartial V' W where
  stream := f.comp s.stream
  value := (hitReindex f s.stream).comp s.value

/-- The change of names on the hit supports. -/
def supportReindex (f : TrArrow V' V) : TrArrow (s.reindex f).support s.support where
  toFun a := ⟨f a.val, a.property⟩
  tracker := f.tracker
  tracker_mem := f.tracker_mem
  tracks a x h := f.tracks a x.val h

/-- **Reindexing a stream preserves its least hit.** -/
theorem leastHit_reindex (f : TrArrow V' V) :
    (s.reindex f).leastHit.comp (hitReindex f s.stream) ≈
      (s.supportReindex f).comp s.leastHit := rfl

variable {s L} in
/-- Implementations are stable under substitution. -/
theorem Implements.reindex {q : Assembly.quotientObject V ⟶ X} {r : Assembly.quotientObject W ⟶ Y}
    {o : X ⟶ (L Y).obj} (h : s.Implements L q r o) (f : TrArrow V' V) :
    (s.reindex f).Implements L (Assembly.quotientMap f.toHom ≫ q) r o where
  domain := by
    change streamClassifier (f.toHom ≫ s.stream.toHom) = _
    rw [streamClassifier_comp, h.domain]
    exact (Subobject.pullback_comp (Assembly.quotientMap f.toHom) q _).symm
  value := by
    have e : hitProj (s.reindex f).stream.toHom ≫ f.toHom =
        (hitReindex f s.stream).toHom ≫ hitProj s.stream.toHom := Assembly.Hom.ext fun _ => rfl
    have e' : Assembly.quotientMap (hitProj (s.reindex f).stream.toHom) ≫
        Assembly.quotientMap f.toHom = Assembly.quotientMap (hitReindex f s.stream).toHom ≫
          Assembly.quotientMap (hitProj s.stream.toHom) :=
      (quotientMap_comp _ _).symm.trans
        ((congrArg Assembly.quotientMap e).trans (quotientMap_comp _ _))
    refine (congrArg (Assembly.quotientMap (hitProj (s.reindex f).stream.toHom) ≫ ·)
      (Category.assoc _ _ _)).trans ?_
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ q ≫ o) e').trans ?_)
    refine (Category.assoc _ _ _).trans ((congrArg _ h.value).trans ?_)
    exact ((congrArg (· ≫ r ≫ (L Y).defined)
      (quotientMap_comp (hitReindex f s.stream).toHom s.value.toHom)).trans
        (Category.assoc _ _ _)).symm

/-- The partial map of a substituted implementation is the substituted partial map. -/
theorem toPartial_reindex (f : TrArrow V' V) :
    (s.reindex f).toPartial L = Assembly.quotientMap f.toHom ≫ s.toPartial L := by
  have k := name_map_eq rosoliniDominance (L := L)
    (Assembly.quotientMap (Assembly.inclusion V' (fun a => a ∈ Hit (s.reindex f).stream.toHom)))
    (Assembly.quotientMap ((s.reindex f).leastHit.comp (s.reindex f).value).toHom)
    (s.reindex f).toTrPartial.semidecidable (𝟙 _) (Assembly.quotientMap f.toHom ≫ s.toPartial L)
    ?_ ?_
  · rw [CategoryTheory.Functor.map_id] at k
    exact (Category.comp_id _).symm.trans k
  · rw [(s.reindex f).mk_support]
    refine (Subobject.pullback_comp (Assembly.quotientMap f.toHom) (s.toPartial L) _).trans ?_
    refine Eq.trans ?_ (streamClassifier_comp f.toHom s.stream.toHom).symm
    exact congrArg _ (s.domainOf_toPartial L)
  · have e₁ : Assembly.inclusion V' (fun a => a ∈ Hit (s.reindex f).stream.toHom) ≫ f.toHom =
        (s.supportReindex f).toHom ≫ Assembly.inclusion V (fun a => a ∈ Hit s.stream.toHom) :=
      Assembly.Hom.ext fun _ => rfl
    have e₂ : ((s.reindex f).leastHit.comp (s.reindex f).value).toHom =
        (s.supportReindex f).toHom ≫ (s.leastHit.comp s.value).toHom :=
      Assembly.Hom.ext fun _ => rfl
    rw [← Category.assoc, ← quotientMap_comp, e₁, quotientMap_comp, Category.assoc,
      ← (s.toPartial_pullback L).w, e₂, quotientMap_comp]
    simp only [Category.assoc, Category.comp_id]

end HitPartial

/-! ## Existence, and implemented signatures -/

variable (L : ∀ Y : RealizabilityObject.{u, max u v} p,
  PartialMapClassifier truthRepresentation (sigmaTruth.{u, v} p) Y)

/-- **Definition 38.20**: on partitioned input names, every partial operation has a stream which
classifies the pulled-back domain and a tracked value on its hit assembly. -/
theorem exists_hitPartial {V W : Assembly.{u, max u v} p} [V.IsPartitioned]
    {X Y : RealizabilityObject.{u, max u v} p} (q : Assembly.quotientObject V ⟶ X)
    (r : Assembly.quotientObject W ⟶ Y) [IsRegularEpi r] (o : X ⟶ (L Y).obj) :
    ∃ s : HitPartial V W, s.Implements L q r o := by
  have hdom : pull q (domainOf L o) = domainOf L (q ≫ o) := (Subobject.pullback_comp q o _).symm
  obtain ⟨θ, hθ⟩ := exists_stream_of_semidecidable (domainOf L (q ≫ o))
    (domainOf_admissible L (q ≫ o))
  obtain ⟨t, rfl⟩ := TrArrow.exists_of_hom θ
  have hfac : (domainOf L (q ≫ o)).Factors (Assembly.quotientMap (hitProj t.toHom)) := by
    rw [← hθ, ← hitProj_image]
    exact (Subobject.factors_iff _ _).mpr ⟨_, imageSubobject_arrow_comp _⟩
  obtain ⟨d, hd⟩ := (factors_domainOf L _ _).mp hfac
  obtain ⟨g, hg⟩ := regularProjective_quotientObject (hitAssembly t.toHom) r d
  obtain ⟨h, rfl⟩ := Assembly.embedding_full g
  obtain ⟨v, rfl⟩ := TrArrow.exists_of_hom h
  exact ⟨⟨t, v⟩, hθ.trans hdom.symm, by rw [hd, ← hg, Category.assoc]⟩

/-- **Definition 38.20**: an implemented presentation of a signature. A total operation retains its
map and tracker. A partial operation retains a stream classifying the pulled-back domain and a
tracked value on its hit assembly, which interprets the semantic result. -/
structure HitImplementation {S : ComputationalSignature} (M : SemanticModel L S) where
  /-- Names of a sort. -/
  names : S.Sorts → Assembly.{u, max u v} p
  /-- Interpretation of names. -/
  cover : ∀ s, Assembly.quotientObject (names s) ⟶ M.carrier s
  regular : ∀ s, IsRegularEpi (cover s)
  /-- Tracked implementations of total operations. -/
  total : ∀ ω, TrArrow (asmCtx names (S.totalArgs ω)) (names (S.totalRes ω))
  total_comm : ∀ ω, (total ω).Implements (asmCover cover _) (cover _) (M.total ω)
  /-- The stream and the value of a partial operation. -/
  partialOp : ∀ ω, HitPartial (asmCtx names (S.partialArgs ω)) (names (S.partialRes ω))
  partial_comm : ∀ ω, (partialOp ω).Implements L (asmCover cover _) (cover _) (M.partialOp ω)

variable {L} in
/-- Evaluation at the least hit gives a tracked implementation on exactly the pulled-back domains. -/
def HitImplementation.toTrackedImplementation {S : ComputationalSignature} {M : SemanticModel L S}
    (T : HitImplementation L M) : TrackedImplementation L M where
  names := T.names
  cover := T.cover
  regular := T.regular
  total := T.total
  total_comm := T.total_comm
  partialOp ω := (T.partialOp ω).toTrPartial
  partial_comm ω := (T.partial_comm ω).adequate

/-- **Definition 38.20**: every semantic model has such an implementation on any partitioned name
covers of its sorts. -/
theorem exists_hitImplementation {S : ComputationalSignature} (M : SemanticModel L S)
    (names : S.Sorts → Assembly.{u, max u v} p) [∀ s, (names s).IsPartitioned]
    (cover : ∀ s, Assembly.quotientObject (names s) ⟶ M.carrier s)
    (hc : ∀ s, IsRegularEpi (cover s)) :
    ∃ T : HitImplementation L M, ∃ h : T.names = names,
      ∀ s, T.cover s = eqToHom (congrArg Assembly.quotientObject (congrFun h s)) ≫ cover s := by
  have := hc
  have tot : ∀ ω : S.Total, ∃ t : TrArrow (asmCtx names (S.totalArgs ω)) (names (S.totalRes ω)),
      t.Implements (asmCover cover _) (cover _) (M.total ω) := fun ω => by
    obtain ⟨g, hg⟩ := regularProjective_quotientObject (asmCtx names (S.totalArgs ω))
      (cover (S.totalRes ω)) (asmCover cover _ ≫ M.total ω)
    obtain ⟨h, hh⟩ := Assembly.embedding_full g
    obtain ⟨t, ht⟩ := TrArrow.exists_of_hom h
    exact ⟨t, by unfold TrArrow.Implements; rw [ht, hh, hg]⟩
  choose t ht using tot
  choose e he using fun ω : S.Partial =>
    exists_hitPartial L (asmCover cover (S.partialArgs ω)) (cover (S.partialRes ω)) (M.partialOp ω)
  exact ⟨⟨names, cover, hc, t, ht, e, he⟩, rfl, fun s => (Category.id_comp _).symm⟩

end EffectiveDomainTheory.Relative
