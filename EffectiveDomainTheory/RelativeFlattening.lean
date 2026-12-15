import EffectiveDomainTheory.RelativePartialMaps

/-!
# Guarded flattening and the multiplication of `LΣ` (Part I, §5.5.1)

A nested partial element `P → LΣ LΣ X_τ` over a partitioned parameter `P` is presented by an
outer stream `α` on `P` and an inner presentation `(β, w)` over the hit assembly `H_α`
(`NestedPresentation`). The outer value `H_α → LΣ X_τ` must descend through the domain `D_α`
(`NestedPresentation.descends`). Externally this says that inner presentations at two outer
hits over the same parameter have equal supports and equivalent outputs
(`NestedPresentation.independent`, `independent_of_descends`).

* `NestedPresentation.toNested`: the presented map `P → LΣ LΣ X_τ`.
  `toNested_surjective`: every such map is presented (nested applications of §5.5.1).
* `flattenStream`: the guarded flattening
  `γ_p(⟨n, k⟩) = β_(p,n)(k)` if `α_p(n) = 1`, and `0` otherwise, built from `compositeCode`.
  `mem_hit_flatten` computes its support. `flattenIso : H_γ ≅ H_β`,
  `(p, ⟨n, k⟩) ↔ ((p, n), k)`, is a tracked isomorphism: its inverse `unflattenHits` runs the
  pairing program `Programs.encodeCode` (`app_encodeCode_pair`), inverse to the diagonal
  enumeration (`diagIndex_diag`, `diag_diagIndex`). `flatten` has value `w` after
  `flattenHits`.
* `toPartial_flatten`: **guarded flattening presents the multiplication** of `LΣ`. Any two hits
  of `γ` over `p` give `τ`-equivalent values, even through different outer hits; the
  intermediate lift is not assumed modest.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v

namespace EffectiveDomainTheory.Programs

open EffectiveTopos.Computability
open PartialCombinatoryAlgebra (Term)

/-! ### The pairing program, inverse to `diag` -/

/-- Triangular numbers. -/
def triangle : ℕ → ℕ
  | 0 => 0
  | d + 1 => triangle d + d + 1

/-- The index of a pair in the diagonal enumeration. -/
def diagIndex (x : ℕ × ℕ) : ℕ := triangle (x.1 + x.2) + x.1

theorem diagIndex_diag (m : ℕ) : diagIndex (diag m) = m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rcases h : diag m with ⟨a, _ | b⟩
    · rw [diag_succ_of_zero h]
      rw [h] at ih
      change triangle (a + 0) + a = m at ih
      change triangle (0 + (a + 1)) + 0 = m + 1
      rw [Nat.zero_add, triangle, ← ih]; rfl
    · rw [diag_succ_of_succ h]
      rw [h] at ih
      change triangle (a + (b + 1)) + a = m at ih
      change triangle (a + 1 + b) + (a + 1) = m + 1
      rw [show a + 1 + b = a + (b + 1) by omega, ← ih]
      omega

theorem diag_diagIndex (x : ℕ × ℕ) : diag (diagIndex x) = x := by
  obtain ⟨m, rfl⟩ := diag_surjective x
  rw [diagIndex_diag]

variable {A : Type u} (p : RelativePCA A)

/-- One step back along the diagonal enumeration, then recursion:
`λ f x. zero?(x₁) (zero?(x₂) 0 (succ (f ⟨pred x₂, 0⟩))) (succ (f ⟨pred x₁, succ x₂⟩))`. -/
def encodeTerm : Term A (Fin 3) :=
  let fstx : Term A (Fin 3) := .app (.atom p.first) (.var 1)
  let sndx : Term A (Fin 3) := .app (.atom p.second) (.var 1)
  let isZero : Term A (Fin 3) → Term A (Fin 3) := fun t => .app (.atom p.first) t
  let pred : Term A (Fin 3) → Term A (Fin 3) := fun t => .app (.atom p.second) t
  let succ : Term A (Fin 3) → Term A (Fin 3) := fun t => .app (.atom (succCode p)) t
  let call : Term A (Fin 3) → Term A (Fin 3) := fun t => .app (.var 0) t
  guardTerm p 2 (isZero fstx)
    (guardTerm p 2 (isZero sndx) (.atom (numeral p 0))
      (succ (call (Term.pair p.toPartialCombinatoryAlgebra (pred sndx) (.atom (numeral p 0))))))
    (succ (call (Term.pair p.toPartialCombinatoryAlgebra (pred fstx) (succ sndx))))

/-- The step functional of the pairing program. -/
def encodeStep : A := p.abstract 0 (fun _ => p.k) (p.abstractTerm 1 (encodeTerm p))

/-- `encodeStep · f`, a total first stage. -/
def encodeStepAt (f : A) : A := p.abstract 1 (Function.update (fun _ => p.k) 0 f) (encodeTerm p)

/-- The pairing program: `encodeCode · ⟨n, k⟩ = diagIndex (n, k)`. -/
def encodeCode : A := fixAt p (encodeStep p)

theorem app₂_encodeStep (f x : A) : app₂ p (encodeStep p) f x = p.app (encodeStepAt p f) x := by
  simp [app₂, encodeStep, encodeStepAt, p.app_abstract]

theorem app_encodeCode (x : A) :
    p.app (encodeCode p) x = p.evaluate
      (Function.update (Function.update (fun _ => p.k) 0 (encodeCode p)) 1 x) (encodeTerm p) := by
  rw [encodeCode, app_fixAt, app₂_encodeStep, encodeStepAt, p.app_abstract]

theorem app_encodeCode_diag (m : ℕ) :
    p.app (encodeCode p) (numeralPair p (diag m)) = Part.some (numeral p m) := by
  induction m with
  | zero =>
    rw [app_encodeCode, encodeTerm]
    dsimp only
    rw [evaluate_guardTerm p _ _ _ _ _ true (by
      simp [PartialCombinatoryAlgebra.evaluate, diag, numeralPair, app_first_numeral])]
    simp only [ite_true]
    rw [evaluate_guardTerm p _ _ _ _ _ true (by
      simp [PartialCombinatoryAlgebra.evaluate, diag, numeralPair, app_first_numeral])]
    simp [PartialCombinatoryAlgebra.evaluate]
  | succ m ih =>
    rcases h : diag m with ⟨a, _ | b⟩
    · rw [h] at ih
      rw [diag_succ_of_zero h, app_encodeCode, encodeTerm]
      dsimp only
      rw [evaluate_guardTerm p _ _ _ _ _ true (by
        simp [PartialCombinatoryAlgebra.evaluate, numeralPair, app_first_numeral])]
      simp only [ite_true]
      rw [evaluate_guardTerm p _ _ _ _ _ false (by
        simp [PartialCombinatoryAlgebra.evaluate, numeralPair, app_first_numeral])]
      simp only [numeralPair] at ih
      simp [PartialCombinatoryAlgebra.evaluate, numeralPair, app_second_numeral_succ, ih,
        app_succCode_numeral]
    · rw [h] at ih
      rw [diag_succ_of_succ h, app_encodeCode, encodeTerm]
      dsimp only
      rw [evaluate_guardTerm p _ _ _ _ _ false (by
        simp [PartialCombinatoryAlgebra.evaluate, numeralPair, app_first_numeral])]
      simp only [numeralPair] at ih
      simp [PartialCombinatoryAlgebra.evaluate, numeralPair, app_second_numeral_succ, ih,
        app_succCode_numeral]

theorem app_encodeCode_pair (x : ℕ × ℕ) :
    p.app (encodeCode p) (p.pair (numeral p x.1) (numeral p x.2)) =
      Part.some (numeral p (diagIndex x)) := by
  have h := app_encodeCode_diag p (diagIndex x)
  rwa [diag_diagIndex] at h

theorem atoms_encodeTerm : RelativePCA.AtomsIn p.permitted (encodeTerm p) := by
  simp only [encodeTerm]
  exact atoms_guardTerm p _ ⟨RelativePCA.first_mem, RelativePCA.first_mem, trivial⟩
    (atoms_guardTerm p _ ⟨RelativePCA.first_mem, RelativePCA.second_mem, trivial⟩
      (numeral_mem p 0)
      ⟨succCode_mem p, trivial, RelativePCA.AtomsIn.pair
        ⟨RelativePCA.second_mem, RelativePCA.second_mem, trivial⟩ (numeral_mem p 0)⟩)
    ⟨succCode_mem p, trivial, RelativePCA.AtomsIn.pair
      ⟨RelativePCA.second_mem, RelativePCA.first_mem, trivial⟩
      ⟨succCode_mem p, RelativePCA.second_mem, trivial⟩⟩

theorem encodeCode_mem : encodeCode p ∈ p.permitted :=
  fixAt_mem p (RelativePCA.abstract_mem _ (fun _ => p.k_mem)
    (RelativePCA_abstractTerm_atoms p _ (atoms_encodeTerm p)))

/-- `λ r. ⟨r₁₁, encode ⟨r₁₂, r₂⟩⟩`: the name of `(p, ⟨n, k⟩)` from that of `((p, n), k)`. -/
def unflattenCode : A :=
  p.abstract (0 : Fin 1) (fun _ => p.k)
    (Term.pair p.toPartialCombinatoryAlgebra
      (.app (.atom p.first) (.app (.atom p.first) (.var 0)))
      (.app (.atom (encodeCode p)) (Term.pair p.toPartialCombinatoryAlgebra
        (.app (.atom p.second) (.app (.atom p.first) (.var 0))) (.app (.atom p.second) (.var 0)))))

theorem unflattenCode_mem : unflattenCode p ∈ p.permitted :=
  RelativePCA.abstract_mem _ (fun _ => p.k_mem)
    (RelativePCA.AtomsIn.pair ⟨RelativePCA.first_mem, RelativePCA.first_mem, trivial⟩
      ⟨encodeCode_mem p, RelativePCA.AtomsIn.pair
        ⟨RelativePCA.second_mem, RelativePCA.first_mem, trivial⟩
        ⟨RelativePCA.second_mem, trivial⟩⟩)

theorem app_unflattenCode (a : A) (n k : ℕ) :
    p.app (unflattenCode p) (p.pair (p.pair a (numeral p n)) (numeral p k)) =
      Part.some (p.pair a (numeral p (diagIndex (n, k)))) := by
  simp [unflattenCode, p.app_abstract, PartialCombinatoryAlgebra.evaluate,
    app_encodeCode_pair p (n, k)]

end EffectiveDomainTheory.Programs

namespace EffectiveDomainTheory.Relative

open EffectiveTopos EffectiveTopos.Computability EffectiveTopos.Realizability
open EffectiveTopos.RealizabilityObject EffectiveTopos.Partiality
open CategoryTheory CategoryTheory.Limits
open Programs

variable {A : Type u} {p : RelativePCA A}

/-- The regular epic cover `H_θ ↠ D_θ` of the domain of a stream. -/
def hitCover {P : Assembly.{u, max u v} p} (θ : P ⟶ streams.{u, v} p) :
    Assembly.quotientObject (hitAssembly θ) ⟶ (streamClassifier θ : _) :=
  factorThruImageSubobject (Assembly.quotientMap (hitProj θ)) ≫
    (Subobject.isoOfEq _ _ (hitProj_image θ)).hom

instance {P : Assembly.{u, max u v} p} (θ : P ⟶ streams.{u, v} p) :
    IsRegularEpi (hitCover θ) :=
  isRegularEpi_comp _ _

@[reassoc]
theorem hitCover_arrow {P : Assembly.{u, max u v} p} (θ : P ⟶ streams.{u, v} p) :
    hitCover θ ≫ (streamClassifier θ).arrow = Assembly.quotientMap (hitProj θ) := by
  simp [hitCover, Subobject.isoOfEq]

/-- Pairs of hits over the same parameter: the kernel pair of the hit cover. -/
theorem kernel_lift {P : Assembly.{u, max u v} p} (θ : P ⟶ streams.{u, v} p)
    {K : RealizabilityObject.{u, max u v} p} (a b : K ⟶ Assembly.quotientObject (hitAssembly θ))
    (h : a ≫ hitCover θ = b ≫ hitCover θ) :
    ∃ k, k ≫ Assembly.quotientMap (Assembly.fiberFst (hitProj θ) (hitProj θ)) = a ∧
      k ≫ Assembly.quotientMap (Assembly.fiberSnd (hitProj θ) (hitProj θ)) = b := by
  have sq := isPullback_quotientMap_fiber (hitProj θ) (hitProj θ)
  have h' : a ≫ Assembly.quotientMap (hitProj θ) = b ≫ Assembly.quotientMap (hitProj θ) := by
    rw [← hitCover_arrow, reassoc_of% h]
  exact ⟨sq.lift a b h', sq.lift_fst _ _ _, sq.lift_snd _ _ _⟩

variable {τ : PER A} {P : Assembly.{u, max u v} p}

/-- §5.5.1: a presentation of a nested partial element `P → LΣ LΣ X_τ`. It is an outer stream
`α`, an inner presentation over the hit assembly `H_α`, and independence of the outer hit:
inner presentations at two outer hits over the same parameter have equal supports and
equivalent outputs. -/
structure NestedPresentation (τ : PER A) (P : Assembly.{u, max u v} p) where
  /-- The outer stream `α`. -/
  outer : P ⟶ streams.{u, v} p
  /-- The inner presentation `(β, w)` over `H_α`. -/
  inner : PartialPresentation τ (hitAssembly outer)
  independent : ∀ h h' : hitAssembly outer, h.val.1 = h'.val.1 →
    (h ∈ Hit inner.stream ↔ h' ∈ Hit inner.stream) ∧
      ∀ k k' : hitAssembly inner.stream, k.val.1 = h → k'.val.1 = h' →
        τ.rel (inner.value k).down.val (inner.value k').down.val

namespace NestedPresentation

section Classifier

variable (L : PartialMapClassifier truthRepresentation (sigmaTruth.{u, v} p)
  (Assembly.quotientObject (perAssembly.{u, v} (p := p) τ)))
variable [Assembly.IsPartitioned P]

/-- Independence is descent: the outer value `H_α → LΣ X_τ` is constant on `H_α ×_P H_α`. -/
theorem descends (N : NestedPresentation τ P) :
    Assembly.quotientMap (Assembly.fiberFst (hitProj N.outer) (hitProj N.outer)) ≫
        N.inner.toPartial L =
      Assembly.quotientMap (Assembly.fiberSnd (hitProj N.outer) (hitProj N.outer)) ≫
        N.inner.toPartial L := by
  rw [← PartialPresentation.toPartial_reindex, ← PartialPresentation.toPartial_reindex,
    PartialPresentation.toPartial_eq_iff]
  refine ⟨Set.ext fun z => N.independent z.val.1 z.val.2 z.property |>.1, ?_⟩
  rintro ⟨⟨z, n⟩, hn⟩ ⟨⟨z', m⟩, hm⟩ rfl
  exact (N.independent z.val.1 z.val.2 z.property).2 ⟨(z.val.1, n), hn⟩ ⟨(z.val.2, m), hm⟩
    rfl rfl

/-- Conversely, descent of the outer value gives independence of the outer hit. -/
theorem independent_of_descends (outer : P ⟶ streams.{u, v} p)
    (inner : PartialPresentation τ (hitAssembly outer))
    (h : Assembly.quotientMap (Assembly.fiberFst (hitProj outer) (hitProj outer)) ≫
        inner.toPartial L =
      Assembly.quotientMap (Assembly.fiberSnd (hitProj outer) (hitProj outer)) ≫
        inner.toPartial L) :
    ∀ h h' : hitAssembly outer, h.val.1 = h'.val.1 →
      (h ∈ Hit inner.stream ↔ h' ∈ Hit inner.stream) ∧
        ∀ k k' : hitAssembly inner.stream, k.val.1 = h → k'.val.1 = h' →
          τ.rel (inner.value k).down.val (inner.value k').down.val := by
  rw [← PartialPresentation.toPartial_reindex, ← PartialPresentation.toPartial_reindex,
    PartialPresentation.toPartial_eq_iff] at h
  obtain ⟨hHit, hval⟩ := h
  intro h₁ h₂ e
  let z : Assembly.fiber (hitProj outer) (hitProj outer) := ⟨(h₁, h₂), e⟩
  refine ⟨Set.ext_iff.mp hHit z, ?_⟩
  rintro ⟨⟨k, n⟩, hn⟩ ⟨⟨k', m⟩, hm⟩ rfl rfl
  exact hval ⟨(z, n), hn⟩ ⟨(z, m), hm⟩ rfl

theorem exists_outerValue (N : NestedPresentation τ P) :
    ∃ g : (streamClassifier N.outer : RealizabilityObject p) ⟶ L.obj,
      hitCover N.outer ≫ g = N.inner.toPartial L := by
  refine exists_desc_of_regularEpi _ _ fun a b h => ?_
  obtain ⟨k, rfl, rfl⟩ := kernel_lift N.outer a b h
  rw [Category.assoc, Category.assoc, N.descends]

/-- The outer value `D_α → LΣ X_τ`, descended from the hit names. -/
def outerValue (N : NestedPresentation τ P) :
    (streamClassifier N.outer : RealizabilityObject p) ⟶ L.obj :=
  (N.exists_outerValue L).choose

@[reassoc]
theorem hitCover_outerValue (N : NestedPresentation τ P) :
    hitCover N.outer ≫ N.outerValue L = N.inner.toPartial L :=
  (N.exists_outerValue L).choose_spec

variable (L' : PartialMapClassifier truthRepresentation (sigmaTruth.{u, v} p) L.obj)

/-- The nested partial element `P → LΣ LΣ X_τ` presented. -/
def toNested (N : NestedPresentation τ P) : Assembly.quotientObject P ⟶ L'.obj :=
  L'.name (streamClassifier N.outer).arrow (N.outerValue L) (by
    rw [Subobject.mk_arrow]
    exact streamClassifier_semidecidable _)

theorem toNested_test (N : NestedPresentation τ P) {T : RealizabilityObject p}
    (x : T ⟶ Assembly.quotientObject P) (y : T ⟶ L.obj) :
    x ≫ N.toNested L L' = y ≫ L'.defined ↔
      ∃ w : T ⟶ (streamClassifier N.outer : _),
        w ≫ (streamClassifier N.outer).arrow = x ∧ w ≫ N.outerValue L = y :=
  L'.value_iff (L'.name_pullback _ _ _) x y

/-- §5.5.1: every nested partial element over a partitioned parameter is presented. The proof
applies the classification of partial elements twice. -/
theorem toNested_surjective :
    Function.Surjective (toNested (τ := τ) (P := P) L L') := by
  intro z
  let m := pullback.snd L'.defined z
  let vm := pullback.fst L'.defined z
  have sq : IsPullback vm m L'.defined z := IsPullback.of_hasPullback L'.defined z
  have hD : Semidecidable p (Subobject.mk m) := L'.admissible_pullback_span sq
  obtain ⟨θ, hθ⟩ := exists_stream_of_semidecidable _ hD
  have hfac : (Subobject.mk m).Factors (Assembly.quotientMap (hitProj θ)) := by
    rw [← hθ, ← hitProj_image]
    exact (Subobject.factors_iff _ _).mpr ⟨_, imageSubobject_arrow_comp _⟩
  obtain ⟨e₀, he₀⟩ := (Subobject.mk_factors_iff m _).mp hfac
  replace he₀ : e₀ ≫ m = Assembly.quotientMap (hitProj θ) := he₀
  obtain ⟨I, hI⟩ := PartialPresentation.toPartial_surjective L (e₀ ≫ vm)
  have hdesc : Assembly.quotientMap (Assembly.fiberFst (hitProj θ) (hitProj θ)) ≫
      I.toPartial L =
      Assembly.quotientMap (Assembly.fiberSnd (hitProj θ) (hitProj θ)) ≫ I.toPartial L := by
    have h₁ : Assembly.quotientMap (Assembly.fiberFst (hitProj θ) (hitProj θ)) ≫ e₀ =
        Assembly.quotientMap (Assembly.fiberSnd (hitProj θ) (hitProj θ)) ≫ e₀ := by
      apply (cancel_mono m).mp
      rw [Category.assoc, Category.assoc, he₀, ← quotientMap_comp, ← quotientMap_comp,
        PartialPresentation.fiber_hitProj]
    rw [hI, reassoc_of% h₁]
  let N : NestedPresentation τ P := ⟨θ, I, independent_of_descends L θ I hdesc⟩
  refine ⟨N, ?_⟩
  let J := Subobject.isoOfEq _ _ hθ ≪≫ Subobject.underlyingIso m
  have hJm : J.hom ≫ m = (streamClassifier θ).arrow := by
    simp [J, Subobject.isoOfEq]
  have hde : hitCover θ ≫ J.hom = e₀ := by
    apply (cancel_mono m).mp
    rw [Category.assoc, hJm, he₀]
    exact hitCover_arrow θ
  have hJv : J.hom ≫ vm = N.outerValue L := by
    apply (cancel_epi (hitCover θ)).mp
    rw [reassoc_of% hde]
    exact (hI.symm.trans (N.hitCover_outerValue L).symm)
  apply L'.hom_ext
  intro T x y
  rw [toNested_test, L'.value_iff sq]
  constructor
  · rintro ⟨w, hw₁, hw₂⟩
    exact ⟨w ≫ J.hom, by rw [Category.assoc, hJm, hw₁], by rw [Category.assoc, hJv, hw₂]⟩
  · rintro ⟨w, hw₁, hw₂⟩
    refine ⟨w ≫ J.inv, ?_, ?_⟩
    · rw [Category.assoc, ← hJm, J.inv_hom_id_assoc, hw₁]
    · rw [Category.assoc, ← hJv, J.inv_hom_id_assoc, hw₂]

end Classifier

/-! ### Guarded flattening -/

/-- The guarded flattening `γ_p(⟨n, k⟩) = β_(p,n)(k)` if `α_p(n) = 1`, and `0` otherwise. -/
def flattenFun (N : NestedPresentation τ P) (x : P) (m : ℕ) : Bool :=
  if hi : streamBits p (N.outer x) (Programs.diag m).1 = true then
    streamBits p (N.inner.stream ⟨(x, ULift.up (Programs.diag m).1), hi⟩) (Programs.diag m).2
  else false

theorem exists_flattenStream (N : NestedPresentation τ P) :
    ∃ γ : P ⟶ streams.{u, v} p, ∀ x, streamBits p (γ x) = N.flattenFun x := by
  obtain ⟨tα, htα, hα⟩ := stream_family_name N.outer
  obtain ⟨tβ, htβ, hβ⟩ := stream_family_name N.inner.stream
  have spec (a : A) (x : P) (ha : P.realizes a x) :
      StreamName p (compositeAt p tα p.identity tβ a) (N.flattenFun x) := by
    obtain ⟨cα, hcα, hcαs⟩ := hα a x ha
    intro m
    by_cases hi : streamBits p (N.outer x) (Programs.diag m).1 = true
    · obtain ⟨e, he, hes⟩ := hβ _ ⟨(x, ULift.up (Programs.diag m).1), hi⟩ ⟨a, rfl, ha⟩
      rw [app_compositeAt_true p m (Part.eq_some_iff.mpr hcα) (by rw [hcαs, hi])
        (p.app_identity _) (Part.eq_some_iff.mpr he), hes]
      simp only [flattenFun, hi, ↓reduceDIte]
    · have hf : streamBits p (N.outer x) (Programs.diag m).1 = false := by simpa using hi
      rw [app_compositeAt_false p m (Part.eq_some_iff.mpr hcα) (by rw [hcαs, hf])]
      simp only [flattenFun, hf, Bool.false_eq_true, ↓reduceDIte]
  exact ⟨{ toFun := fun x => mkStream (N.flattenFun x)
             ⟨_, spec _ x (P.inhabited x).choose_spec⟩
           tracked := ⟨compositeCode p tα p.identity tβ,
             compositeCode_mem p htα RelativePCA.identity_mem htβ, by
               rintro a x ha
               exact ⟨_, by rw [app_compositeCode]; exact Part.mem_some _,
                 (streams_realizes_iff _ _).mpr (spec a x ha)⟩⟩ }, fun _ => rfl⟩

/-- The guarded flattened stream `γ`. -/
def flattenStream (N : NestedPresentation τ P) : P ⟶ streams.{u, v} p :=
  N.exists_flattenStream.choose

theorem flattenStream_bits (N : NestedPresentation τ P) (x : P) :
    streamBits p (N.flattenStream x) = N.flattenFun x :=
  N.exists_flattenStream.choose_spec x

theorem flatten_hit (N : NestedPresentation τ P) {x : P} {m : ℕ}
    (h : streamBits p (N.flattenStream x) m = true) :
    ∃ hi : streamBits p (N.outer x) (Programs.diag m).1 = true,
      streamBits p (N.inner.stream ⟨(x, ULift.up (Programs.diag m).1), hi⟩)
        (Programs.diag m).2 = true := by
  rw [flattenStream_bits] at h
  by_cases hi : streamBits p (N.outer x) (Programs.diag m).1 = true
  · simp only [flattenFun, hi, ↓reduceDIte] at h
    exact ⟨hi, h⟩
  · simp [flattenFun, hi] at h

/-- The support of the flattened stream: the parameters with an inner hit over an outer hit. -/
theorem mem_hit_flatten (N : NestedPresentation τ P) {x : P} :
    x ∈ Hit N.flattenStream ↔
      ∃ h : hitAssembly N.outer, h.val.1 = x ∧ h ∈ Hit N.inner.stream := by
  constructor
  · rintro ⟨m, hm⟩
    obtain ⟨hi, hj⟩ := N.flatten_hit hm
    exact ⟨⟨(x, ULift.up (Programs.diag m).1), hi⟩, rfl, _, hj⟩
  · rintro ⟨⟨⟨y, n⟩, hn⟩, rfl, j, hj⟩
    obtain ⟨m, hm⟩ := diag_surjective (n.down, j)
    refine ⟨m, ?_⟩
    rw [flattenStream_bits]
    have hi' : streamBits p (N.outer y) (Programs.diag m).1 = true := by rw [hm]; exact hn
    simp only [flattenFun, hi', ↓reduceDIte]
    have key : ∀ q : ℕ × ℕ, q = (n.down, j) → ∀ hq : streamBits p (N.outer y) q.1 = true,
        streamBits p (N.inner.stream ⟨(y, ULift.up q.1), hq⟩) q.2 = true := by
      rintro _ rfl _
      exact hj
    exact key _ hm hi'

/-- The tracked map of hit assemblies `H_γ → H_β`, `(p, ⟨n, k⟩) ↦ ((p, n), k)`. -/
def flattenHits (N : NestedPresentation τ P) :
    hitAssembly N.flattenStream ⟶ hitAssembly N.inner.stream where
  toFun h := ⟨(⟨(h.val.1, ULift.up (Programs.diag h.val.2.down).1),
      (N.flatten_hit h.property).1⟩, ULift.up (Programs.diag h.val.2.down).2),
    (N.flatten_hit h.property).2⟩
  tracked := ⟨compositeWitnessCode p p.identity p.identity,
    compositeWitnessCode_mem p RelativePCA.identity_mem RelativePCA.identity_mem, by
      rintro _ h ⟨a, rfl, ha⟩
      refine ⟨_, ?_, _, rfl, a, rfl, ha⟩
      rw [app_compositeWitnessCode p _ (p.app_identity _), p.app_identity]
      exact Part.mem_some _⟩

/-- Every inner hit `((p, n), k)` gives a hit of `γ` at `⟨n, k⟩`. -/
theorem flatten_diagIndex (N : NestedPresentation τ P) (h : hitAssembly N.inner.stream) :
    streamBits p (N.flattenStream h.val.1.val.1)
      (Programs.diagIndex (h.val.1.val.2.down, h.val.2.down)) = true := by
  obtain ⟨⟨⟨⟨x, ⟨n⟩⟩, hn⟩, ⟨k⟩⟩, hk⟩ := h
  rw [flattenStream_bits]
  have e := Programs.diag_diagIndex (n, k)
  have hi' : streamBits p (N.outer x) (Programs.diag (Programs.diagIndex (n, k))).1 = true := by
    rw [e]; exact hn
  simp only [flattenFun, hi', ↓reduceDIte]
  have key : ∀ q : ℕ × ℕ, q = (n, k) → ∀ hq : streamBits p (N.outer x) q.1 = true,
      streamBits p (N.inner.stream ⟨(x, ULift.up q.1), hq⟩) q.2 = true := by
    rintro _ rfl _
    exact hk
  exact key _ e hi'

/-- The tracked inverse `H_β → H_γ`, `((p, n), k) ↦ (p, ⟨n, k⟩)`, computed by the pairing
program `Programs.encodeCode`. -/
def unflattenHits (N : NestedPresentation τ P) :
    hitAssembly N.inner.stream ⟶ hitAssembly N.flattenStream where
  toFun h := ⟨(h.val.1.val.1, ULift.up (Programs.diagIndex (h.val.1.val.2.down, h.val.2.down))),
    N.flatten_diagIndex h⟩
  tracked := ⟨Programs.unflattenCode p, Programs.unflattenCode_mem p, by
    rintro _ h ⟨_, rfl, a, rfl, ha⟩
    exact ⟨_, by rw [Programs.app_unflattenCode]; exact Part.mem_some _, a, rfl, ha⟩⟩

/-- **§5.5.1**: the tracked isomorphism of hit assemblies `H_γ ≅ H_β`,
`(p, ⟨n, k⟩) ↔ ((p, n), k)`. -/
def flattenIso (N : NestedPresentation τ P) :
    hitAssembly N.flattenStream ≅ hitAssembly N.inner.stream where
  hom := N.flattenHits
  inv := N.unflattenHits
  hom_inv_id := Assembly.Hom.ext fun h => by
    obtain ⟨⟨x, ⟨m⟩⟩, hm⟩ := h
    apply Subtype.ext
    change (x, ULift.up (Programs.diagIndex ((Programs.diag m).1, (Programs.diag m).2))) =
      (x, ULift.up m)
    rw [Prod.mk.eta, Programs.diagIndex_diag]
  inv_hom_id := Assembly.Hom.ext fun h => by
    obtain ⟨⟨⟨⟨x, ⟨n⟩⟩, hn⟩, ⟨k⟩⟩, hk⟩ := h
    have e := Programs.diag_diagIndex (n, k)
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      change (x, ULift.up (Programs.diag (Programs.diagIndex (n, k))).1) = (x, ULift.up n)
      rw [e]
    · change ULift.up (Programs.diag (Programs.diagIndex (n, k))).2 = ULift.up k
      rw [e]

theorem flattenIso_hom (N : NestedPresentation τ P) : N.flattenIso.hom = N.flattenHits := rfl

/-- The flattened presentation: the guarded stream, with value `w` after `H_γ → H_β`. -/
def flatten (N : NestedPresentation τ P) : PartialPresentation τ P where
  stream := N.flattenStream
  value := N.flattenHits ≫ N.inner.value
  extensional h h' hh := (N.independent (N.flattenHits h).val.1 (N.flattenHits h').val.1 hh).2
    _ _ rfl rfl

variable (Lf : ∀ Y : RealizabilityObject.{u, max u v} p,
  PartialMapClassifier truthRepresentation (sigmaTruth.{u, v} p) Y)

/-- **§5.5.1**: guarded flattening presents the multiplication `μ` of `LΣ`. -/
theorem toPartial_flatten [Assembly.IsPartitioned P] (N : NestedPresentation τ P) :
    N.flatten.toPartial (Lf _) = N.toNested (Lf _) (Lf _) ≫
      PartialMapClassifier.bind rosoliniDominance Lf (𝟙 (Lf _).obj) := by
  apply hom_ext_partitioned
  intro Q _ x y
  obtain ⟨x', rfl⟩ := Assembly.embedding_full x
  obtain ⟨w, rfl⟩ := ExtPartialMap.exists_perLift y
  rw [PartialPresentation.test_iff, ← Category.assoc, PartialMapClassifier.bind_value]
  constructor
  · rintro ⟨hγ, hval⟩
    -- an outer hit with an inner hit, found by tracked search along `γ`
    let s : Q ⟶ hitAssembly N.outer := trueHit Q ≫ hitSearch (trueStreams Q)
      (x' ≫ N.flattenStream) (fun q _ => hγ q) ≫ PartialPresentation.hitReindex x' _ ≫
        N.flattenHits ≫ hitProj _
    have hs₁ : s ≫ hitProj N.outer = x' := Assembly.Hom.ext fun _ => rfl
    have hs₂ (q : Q) : s q ∈ Hit N.inner.stream :=
      ⟨_, ((trueHit Q ≫ hitSearch (trueStreams Q) (x' ≫ N.flattenStream) (fun q _ => hγ q) ≫
        PartialPresentation.hitReindex x' _ ≫ N.flattenHits) q).property⟩
    refine ⟨Assembly.quotientMap (w ≫ perQuotient τ) ≫ (Lf _).defined, ?_, by simp⟩
    rw [toNested_test]
    refine ⟨Assembly.quotientMap s ≫ hitCover N.outer, ?_, ?_⟩
    · rw [Category.assoc, hitCover_arrow, ← quotientMap_comp, hs₁]
    · rw [Category.assoc, hitCover_outerValue, ← PartialPresentation.toPartial_reindex,
        ← PartialPresentation.toPartial_total, PartialPresentation.toPartial_eq_iff]
      refine ⟨Set.ext fun q => ⟨fun _ => mem_hit_trueStreams q, fun _ => hs₂ q⟩, ?_⟩
      rintro ⟨⟨q, j⟩, hj⟩ ⟨⟨q', n⟩, hn⟩ rfl
      let h₀ := ExtPartialMap.firstHit _ (hγ q)
      exact τ.trans ((N.independent _ _ rfl).2 ⟨(s q, j), hj⟩ (N.flattenHits h₀) rfl rfl)
        (hval h₀ q rfl)
  · rintro ⟨z, hz, hz'⟩
    rw [Category.comp_id] at hz'
    subst hz'
    rw [toNested_test] at hz
    obtain ⟨u, hu₁, hu₂⟩ := hz
    obtain ⟨u₀, hu₀⟩ := exists_lift_of_partitioned (hitCover N.outer) u
    obtain ⟨s, rfl⟩ := Assembly.embedding_full u₀
    have hs₁ : s ≫ hitProj N.outer = x' := by
      apply Assembly.embedding.map_injective
      change Assembly.quotientMap _ = Assembly.quotientMap _
      rw [quotientMap_comp, ← hitCover_arrow, ← Category.assoc, hu₀, hu₁]
    have hs₁' (q : Q) : (s q).val.1 = x' q := congrArg (fun k => Assembly.Hom.toFun k q) hs₁
    rw [← hu₀, Category.assoc, hitCover_outerValue, PartialPresentation.test_iff] at hu₂
    obtain ⟨hβ, hval⟩ := hu₂
    have hγ (q : Q) : x' q ∈ Hit N.flattenStream :=
      N.mem_hit_flatten.mpr ⟨s q, hs₁' q, hβ q⟩
    refine ⟨hγ, ?_⟩
    rintro h q hq
    let k₀ := ExtPartialMap.firstHit _ (hβ q)
    exact τ.trans ((N.independent _ _ (hq.trans (hs₁' q).symm)).2 (N.flattenHits h) k₀ rfl rfl)
      (hval k₀ q rfl)

end NestedPresentation

end EffectiveDomainTheory.Relative
