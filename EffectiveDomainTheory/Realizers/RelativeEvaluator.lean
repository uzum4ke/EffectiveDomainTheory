import EffectiveDomainTheory.Realizers.RelativeFormulas

/-!
# The universal evaluator and split search presentations (§25.3, Proposition 25.6)

For a PER `ρ` with modest object `X_ρ` and names `P_ρ ↠ X_ρ`, the universal evaluator `C_ρ`
(`evaluators ρ`) is the partitioned assembly of triples `(σ, t, a)` with `t ∈ B`, `a ∈ A` and
`t⟨a, x, n⟩ = σ(x, n) ∈ {0, 1}` for `x ∈ |ρ|`, whose finite-hit support is `ρ`-invariant. The
triple is named by `⟨t, a⟩`.

* `evaluation ρ : P_ρ × C_ρ → 2ᴺ`: evaluation, tracked by a fixed combinator.
* `specialize`: a tracked family with partitioned parameter `Q` specializes the evaluator by
  `q ↦ (σ_q, t, ε_Q q)` (`specialize_evaluation`).
* `evaluator ρ : C_ρ ↠ Σ^{X_ρ}`: the evaluation descends along the PER cover
  (`pullback_exists_streamClassifier_of_invariant`, saturation for arbitrary assembly covers)
  and is regular epic by universality. It presents the pulled-back evaluation
  (`evaluator_presentsEvaluation`).
* `SplitSearchPresentation ρ`: a tracked stream `S : C_ρ → 2ᴺ` with tracked maps
  `W_ρ → H_S` and `H_S → W_ρ` over `C_ρ` (25.1), where `W_ρ` is the hit assembly of evaluation:
  triples of an evaluator, a valid `ρ`-name and a hit stage.
* **Proposition 25.6** (`overt_iff_splitSearchPresentation`): `X_ρ` is Σ-overt iff it admits a
  split search presentation.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v

namespace EffectiveDomainTheory.Relative

open EffectiveTopos EffectiveTopos.Computability EffectiveTopos.Realizability
open EffectiveTopos.RealizabilityObject EffectiveTopos.Partiality
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory
open PartialCombinatoryAlgebra (Term)
open Programs InternalLogic

variable {A : Type u} {p : RelativePCA A}

/-! ### Finite-hit supports on arbitrary assemblies -/

/-- The hit support of a stream family whose classifier is a pulled-back predicate. -/
theorem hit_iff_of_streamClassifier_eq {P Y : Assembly.{u, max u v} p}
    (θ : P ⟶ streams.{u, v} p) (f : P ⟶ Y) (Q : Predicate (A := A) Y)
    (h : streamClassifier θ = denoteRaw (fun c a => Q c (f a))) (a : P) :
    a ∈ Hit θ ↔ ∃ c, Q c (f a) := by
  obtain ⟨a₀, ha₀⟩ := P.inhabited a
  rw [streamClassifier_eq] at h
  constructor
  · rintro ⟨n, hn⟩
    obtain ⟨r, -, hr⟩ := (denoteRaw_le_iff _ _).mp h.le
    obtain ⟨c, -, hc⟩ := hr _ a ⟨a₀, numeral p n, rfl, ha₀, n, rfl, hn⟩
    exact ⟨c, hc⟩
  · rintro ⟨c, hc⟩
    obtain ⟨r, -, hr⟩ := (denoteRaw_le_iff _ _).mp h.ge
    obtain ⟨b, -, n, -, hn⟩ := hr _ a ⟨a₀, c, rfl, ha₀, hc⟩
    exact ⟨n, hn⟩

/-- A hit support classified by a pullback along `π` is constant on the fibres of `π`. -/
theorem hit_invariant_of_pullback {P Y : Assembly.{u, max u v} p} (θ : P ⟶ streams.{u, v} p)
    (π : P ⟶ Y) (S : Subobject (Assembly.quotientObject Y))
    (h : streamClassifier θ = (Subobject.pullback (Assembly.quotientMap π)).obj S) {a b : P}
    (hab : π a = π b) (ha : a ∈ Hit θ) : b ∈ Hit θ := by
  obtain ⟨Q, hQe, hQ⟩ := rawPresentation S
  have hS : denoteRaw Q = S := hQ
  have h' : streamClassifier θ = denoteRaw (fun c x => Q c (π x)) := by
    rw [← denoteRaw_pullback, hS, h]
  rw [hit_iff_of_streamClassifier_eq θ π Q h'] at ha ⊢
  rwa [← hab]

/-- Saturation along an arbitrary assembly cover: a hit support constant on the fibres of `q`
is the pullback of its own image. First-hit search transports hits along the fibres. -/
theorem pullback_exists_streamClassifier_of_invariant {P X : Assembly.{u, max u v} p}
    (q : P ⟶ X) (θ : P ⟶ streams.{u, v} p)
    (hθ : ∀ a b : P, q a = q b → a ∈ Hit θ → b ∈ Hit θ) :
    (Subobject.pullback (Assembly.quotientMap q)).obj
      ((Subobject.«exists» (Assembly.quotientMap q)).obj (streamClassifier θ)) =
      streamClassifier θ := by
  rw [streamClassifier_eq, ← denoteRaw_meet_realizes, denoteRaw_exists _ _ (meet_left p _ _),
    denoteRaw_pullback, denoteRaw_meet_realizes]
  apply le_antisymm
  · apply (denoteRaw_le_iff _ _).mpr
    obtain ⟨t, htB, ht⟩ := stream_family_name θ
    refine ⟨coverSearchCode p t, coverSearchCode_mem htB, ?_⟩
    rintro _ b ⟨b₀, c, rfl, hb₀, a, hab, _, _, rfl, -, n, rfl, hn⟩
    have hit := hθ a b hab ⟨n, hn⟩
    obtain ⟨d, hd, hds⟩ := ht _ b hb₀
    exact ⟨_, app_coverSearchCode hd hds hit, _, rfl, Nat.find_spec hit⟩
  · apply (denoteRaw_le_iff _ _).mpr
    refine ⟨p.identity, RelativePCA.identity_mem, ?_⟩
    rintro _ b ⟨b₀, c, rfl, hb₀, hc⟩
    exact ⟨_, by simp, b, rfl, b₀, c, rfl, hb₀, hc⟩

/-! ### Products of assembly maps -/

/-- The product of two assembly maps. -/
def prodMap {X X' Y Y' : Assembly.{u, max u v} p} (f : X ⟶ X') (g : Y ⟶ Y') :
    Assembly.product X Y ⟶ Assembly.product X' Y' :=
  Assembly.pairLift (Assembly.fst X Y ≫ f) (Assembly.snd X Y ≫ g)

theorem prodMap_comparison {X X' Y Y' : Assembly.{u, max u v} p} (f : X ⟶ X') (g : Y ⟶ Y') :
    Assembly.quotientMap (prodMap f g) ≫ (Assembly.productComparisonIso X' Y').hom =
      (Assembly.productComparisonIso X Y).hom ≫
        (Assembly.quotientMap f ⊗ₘ Assembly.quotientMap g) := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, quotientMap_fst_eq, ← quotientMap_comp, prodMap, Assembly.pairLift_fst,
      Category.assoc, tensorHom_fst, ← Category.assoc, quotientMap_fst_eq, quotientMap_comp]
  · rw [Category.assoc, quotientMap_snd_eq, ← quotientMap_comp, prodMap, Assembly.pairLift_snd,
      Category.assoc, tensorHom_snd, ← Category.assoc, quotientMap_snd_eq, quotientMap_comp]

theorem prodMap_comparison_right {X X' : Assembly.{u, max u v} p} (f : X ⟶ X')
    (Y : Assembly.{u, max u v} p) :
    Assembly.quotientMap (prodMap f (𝟙 Y)) ≫ (Assembly.productComparisonIso X' Y).hom =
      (Assembly.productComparisonIso X Y).hom ≫
        (Assembly.quotientMap f ▷ Assembly.quotientObject Y) := by
  rw [prodMap_comparison, show Assembly.quotientMap (𝟙 Y) = 𝟙 _ from
    Assembly.embedding.map_id Y, tensorHom_id]

theorem prodMap_comparison_left (X : Assembly.{u, max u v} p) {Y Y' : Assembly.{u, max u v} p}
    (g : Y ⟶ Y') :
    Assembly.quotientMap (prodMap (𝟙 X) g) ≫ (Assembly.productComparisonIso X Y').hom =
      (Assembly.productComparisonIso X Y).hom ≫
        (Assembly.quotientObject X ◁ Assembly.quotientMap g) := by
  rw [prodMap_comparison, show Assembly.quotientMap (𝟙 X) = 𝟙 _ from
    Assembly.embedding.map_id X, id_tensorHom]

instance isRegularEpi_quotientMap_prodMap {X X' : Assembly.{u, max u v} p} (f : X ⟶ X')
    [IsRegularEpi (Assembly.quotientMap f)] (Y : Assembly.{u, max u v} p) :
    IsRegularEpi (Assembly.quotientMap (prodMap f (𝟙 Y))) := by
  rw [(Iso.eq_comp_inv _).mpr (prodMap_comparison_right f Y)]
  have := isRegularEpi_comp (Assembly.productComparisonIso X Y).hom
    (Assembly.quotientMap f ▷ Assembly.quotientObject Y)
  exact isRegularEpi_comp _ _

/-! ### The universal evaluator -/

section Evaluator

variable (ρ : PER A)

variable (p) in
/-- An element `(σ, t, a)` of `C_ρ`: a total stream family `σ` on the names `|ρ|`, computed by a
permitted code `t` from an ambient parameter `a`, with `ρ`-invariant finite-hit support. -/
structure Evaluator where
  /-- The stream family `σ`. -/
  stream : ρ.support → ℕ → Bool
  /-- The permitted code `t`. -/
  code : A
  /-- The ambient parameter `a`. -/
  param : A
  code_mem : code ∈ p.permitted
  spec : ∀ (x : ρ.support) (n : ℕ),
    p.app code (p.pair param (p.pair x.val (numeral p n))) = Part.some (bit p (stream x n))
  invariant : ∀ x y : ρ.support, ρ.rel x.val y.val → (∃ n, stream x n = true) →
    ∃ n, stream y n = true

/-- The universal evaluator `C_ρ`: evaluators named by `⟨t, a⟩`. -/
abbrev evaluators : Assembly.{u, max u v} p where
  Carrier := ULift.{max u v} (Evaluator p ρ)
  realizes r c := r = p.pair c.down.code c.down.param
  inhabited _ := ⟨_, rfl⟩

instance : Assembly.IsPartitioned (evaluators.{u, v} (p := p) ρ) where
  unique_realizer _ _ _ h k := h.trans k.symm

variable (p) in
/-- The evaluation program `⟨x, ⟨t, a⟩⟩ ↦ λn. t ⟨a, ⟨x, n⟩⟩`. -/
def evalTerm : Term A (Fin 2) :=
  let u : Term A (Fin 2) := .var 0
  let fst : Term A (Fin 2) → Term A (Fin 2) := fun t => .app (.atom p.first) t
  let snd : Term A (Fin 2) → Term A (Fin 2) := fun t => .app (.atom p.second) t
  .app (fst (snd u)) (Term.pair p.toPartialCombinatoryAlgebra (snd (snd u))
    (Term.pair p.toPartialCombinatoryAlgebra (fst u) (.var 1)))

theorem evalTerm_atoms : RelativePCA.AtomsIn p.permitted (evalTerm p) :=
  ⟨⟨RelativePCA.first_mem, RelativePCA.second_mem, trivial⟩,
    RelativePCA.AtomsIn.pair ⟨RelativePCA.second_mem, RelativePCA.second_mem, trivial⟩
      (RelativePCA.AtomsIn.pair ⟨RelativePCA.first_mem, trivial⟩ trivial)⟩

variable {ρ} in
theorem app_evalTerm (x : A) (c : Evaluator p ρ) (n : ℕ) :
    p.app (p.lambda₂At (evalTerm p) (p.pair x (p.pair c.code c.param))) (numeral p n) =
      p.app c.code (p.pair c.param (p.pair x (numeral p n))) := by
  simp [p.app_lambda₂At, evalTerm, PartialCombinatoryAlgebra.evaluate]

/-- Evaluation `P_ρ × C_ρ → 2ᴺ`, `(x, (σ, t, a)) ↦ σ(x, -)`, tracked by a fixed combinator. -/
def evaluation :
    Assembly.product (perCover.{u, v} (p := p) ρ) (evaluators.{u, v} ρ) ⟶ streams.{u, v} p where
  toFun z := mkStream (z.2.down.stream z.1.down)
    ⟨p.lambda₂At (evalTerm p) (p.pair z.1.down.val (p.pair z.2.down.code z.2.down.param)),
      fun n => by rw [app_evalTerm]; exact z.2.down.spec z.1.down n⟩
  tracked := ⟨p.lambda₂ (evalTerm p), RelativePCA.lambda₂_mem evalTerm_atoms, by
    rintro _ z ⟨_, _, rfl, rfl, rfl⟩
    refine ⟨p.lambda₂At (evalTerm p) (p.pair z.1.down.val (p.pair z.2.down.code
      z.2.down.param)), by simp, ?_⟩
    rw [streams_realizes_iff, streamBits_mkStream]
    intro n
    rw [app_evalTerm]
    exact z.2.down.spec _ n⟩

variable (p) in
/-- The PER cover in the carrier coordinate. -/
abbrev evalCover : Assembly.product (perCover.{u, v} (p := p) ρ) (evaluators.{u, v} ρ) ⟶
    Assembly.product (perAssembly ρ) (evaluators ρ) :=
  prodMap (perQuotient ρ) (𝟙 _)

theorem evaluation_invariant : ∀ a b, evalCover p ρ a = evalCover p ρ b →
    a ∈ Hit (evaluation ρ) → b ∈ Hit (evaluation ρ) := by
  rintro ⟨x, c⟩ ⟨y, c'⟩ h ⟨n, hn⟩
  have h₁ : perQuotient ρ x = perQuotient ρ y := congrArg Prod.fst h
  have h₂ : c = c' := congrArg Prod.snd h
  subst h₂
  exact c.down.invariant x.down y.down ((perQuotient_eq_iff ρ x y).mp h₁) ⟨n, hn⟩

/-- The evaluation classifier descends along the PER cover. -/
theorem exists_evaluationMap : ∃ f₀ : Assembly.quotientObject
      (Assembly.product (perAssembly.{u, v} (p := p) ρ) (evaluators.{u, v} ρ)) ⟶
        sigmaObject.{u, v} p,
    classifiedSubobject (Assembly.quotientMap (evalCover p ρ) ≫ f₀ ≫ (sigmaTruth p).arrow) =
      streamClassifier (evaluation ρ) := by
  have hsat := pullback_exists_streamClassifier_of_invariant _ _
    (evaluation_invariant (p := p) ρ)
  have hS : Semidecidable p ((Subobject.«exists» (Assembly.quotientMap (evalCover p ρ))).obj
      (streamClassifier (evaluation ρ))) := by
    apply semidecidable_of_cover (Assembly.quotientMap (evalCover p ρ))
    rw [hsat]
    exact streamClassifier_semidecidable _
  obtain ⟨f₀, hf₀⟩ := hS
  refine ⟨f₀, ?_⟩
  rw [classifiedSubobject_comp]
  change (Subobject.pullback _).obj (truthRepresentation.homEquiv _) = _
  rw [hf₀, hsat]

/-- The descended evaluation `X_ρ × C_ρ → Σ`, on the product assembly. -/
def evaluationMap : Assembly.quotientObject
    (Assembly.product (perAssembly.{u, v} (p := p) ρ) (evaluators.{u, v} ρ)) ⟶
      sigmaObject.{u, v} p :=
  (exists_evaluationMap ρ).choose

theorem evaluationMap_spec :
    classifiedSubobject (Assembly.quotientMap (evalCover p ρ) ≫ evaluationMap ρ ≫
      (sigmaTruth p).arrow) = streamClassifier (evaluation ρ) :=
  (exists_evaluationMap ρ).choose_spec

/-- The universal evaluator `C_ρ → Σ^{X_ρ}`. -/
def evaluator : Assembly.quotientObject (evaluators.{u, v} (p := p) ρ) ⟶
    (ihom (Assembly.quotientObject (perAssembly.{u, v} (p := p) ρ))).obj (sigmaObject.{u, v} p) :=
  MonoidalClosed.curry
    ((Assembly.productComparisonIso (perAssembly ρ) (evaluators ρ)).inv ≫ evaluationMap ρ)

theorem coverEvaluation_evaluator :
    coverEvaluation (evaluator ρ) (Assembly.quotientMap (perQuotient.{u, v} (p := p) ρ)) =
      Assembly.quotientMap (evalCover p ρ) ≫ evaluationMap ρ := by
  unfold coverEvaluation
  rw [tensorHom_def, Category.assoc, ← MonoidalClosed.uncurry_eq, evaluator,
    MonoidalClosed.uncurry_curry, ← reassoc_of% (prodMap_comparison_right (perQuotient ρ) _),
    Iso.hom_inv_id_assoc]

/-- The evaluation stream presents the evaluation pulled back to `P_ρ × C_ρ`. -/
theorem evaluator_presentsEvaluation :
    PresentsEvaluation (evaluator ρ) (Assembly.quotientMap (perQuotient.{u, v} (p := p) ρ))
      (evaluation ρ) := by
  unfold PresentsEvaluation
  rw [coverEvaluation_evaluator, Category.assoc, evaluationMap_spec]

/-! #### Specialization -/

variable (p) in
/-- The specialization program `⟨a, ⟨x, n⟩⟩ ↦ r ⟨x, a⟩ n`. -/
def specCode (r : A) : A :=
  let u : Term A (Fin 1) := .var 0
  let fst : Term A (Fin 1) → Term A (Fin 1) := fun t => .app (.atom p.first) t
  let snd : Term A (Fin 1) → Term A (Fin 1) := fun t => .app (.atom p.second) t
  p.abstract 0 (fun _ => p.k) (.app (.app (.atom r)
    (Term.pair p.toPartialCombinatoryAlgebra (fst (snd u)) (fst u))) (snd (snd u)))

theorem specCode_mem {r : A} (hr : r ∈ p.permitted) : specCode p r ∈ p.permitted :=
  RelativePCA.abstract_mem _ (fun _ => p.k_mem)
    ⟨⟨hr, RelativePCA.AtomsIn.pair ⟨RelativePCA.first_mem, RelativePCA.second_mem, trivial⟩
      ⟨RelativePCA.first_mem, trivial⟩⟩, RelativePCA.second_mem, RelativePCA.second_mem,
      trivial⟩

theorem app_specCode (r a x m : A) :
    p.app (specCode p r) (p.pair a (p.pair x m)) = (p.app r (p.pair x a)).bind
      (fun c => p.app c m) := by
  simp [specCode, p.app_abstract, PartialCombinatoryAlgebra.evaluate]

variable {ρ}
variable {Q : Assembly.{u, max u v} p} [Assembly.IsPartitioned Q]

/-- A tracked family `β` on `P_ρ × Q`, `Q` partitioned, with `ρ`-invariant hit support
specializes the universal evaluator: `q ↦ (β(-, q), t, ε_Q q)`. -/
def specialize (β : Assembly.product (perCover.{u, v} (p := p) ρ) Q ⟶ streams.{u, v} p)
    (hβ : ∀ (x y : ρ.support) (q : Q), ρ.rel x.val y.val →
      (ULift.up x, q) ∈ Hit β → (ULift.up y, q) ∈ Hit β) :
    Q ⟶ evaluators.{u, v} ρ where
  toFun q := ULift.up
    { stream := fun x n => streamBits p (β (ULift.up x, q)) n
      code := specCode p (stream_family_name β).choose
      param := Assembly.realizer Q q
      code_mem := specCode_mem (stream_family_name β).choose_spec.1
      spec := fun x n => by
        obtain ⟨c, hc, hcs⟩ := (stream_family_name β).choose_spec.2
          (p.pair x.val (Assembly.realizer Q q)) (ULift.up x, q)
          ⟨x.val, _, rfl, rfl, Assembly.realizer_spec Q q⟩
        rw [app_specCode, Part.eq_some_iff.mpr hc, Part.bind_some]
        exact hcs n
      invariant := fun x y hxy hx => hβ x y q hxy hx }
  tracked := ⟨p.fanout (p.kApply (specCode p (stream_family_name β).choose)) p.identity,
    RelativePCA.fanout_mem (RelativePCA.kApply_mem
      (specCode_mem (stream_family_name β).choose_spec.1)) RelativePCA.identity_mem,
    fun a q ha => ⟨p.pair (specCode p (stream_family_name β).choose) a,
      by simp [p.app_fanout, p.app_kApply],
      congrArg (p.pair _) (Assembly.IsPartitioned.unique_realizer q a _ ha
        (Assembly.realizer_spec Q q))⟩⟩

/-- Specialization recovers the family: `(1 × specialize) ; evaluation = β`. -/
theorem specialize_evaluation (β : Assembly.product (perCover.{u, v} (p := p) ρ) Q ⟶
    streams.{u, v} p) (hβ) :
    prodMap (𝟙 _) (specialize β hβ) ≫ evaluation ρ = β :=
  Assembly.Hom.ext fun _ => Assembly.AmbientHom.ext fun _ => rfl

variable (ρ)

/-- The universal evaluator covers `Σ^{X_ρ}`: every map from a partitioned parameter object
factors through it by specialization. -/
theorem exists_specialize_eq (c : Assembly.quotientObject Q ⟶
    (ihom (Assembly.quotientObject (perAssembly.{u, v} (p := p) ρ))).obj
      (sigmaObject.{u, v} p)) :
    ∃ s : Q ⟶ evaluators.{u, v} ρ, Assembly.quotientMap s ≫ evaluator ρ = c := by
  let qρ := Assembly.quotientMap (perQuotient.{u, v} (p := p) ρ)
  let πQ := prodMap (perQuotient.{u, v} (p := p) ρ) (𝟙 Q)
  let g₀ := (Assembly.productComparisonIso (perAssembly.{u, v} (p := p) ρ) Q).hom ≫
    MonoidalClosed.uncurry c
  have hT : Semidecidable p (classifiedSubobject (Assembly.quotientMap πQ ≫ g₀ ≫
      (sigmaTruth p).arrow)) := ⟨Assembly.quotientMap πQ ≫ g₀, by rw [Category.assoc]; rfl⟩
  obtain ⟨β, hβ⟩ := exists_stream_of_semidecidable _ hT
  have hβ' : streamClassifier β = (Subobject.pullback (Assembly.quotientMap πQ)).obj
      (classifiedSubobject (g₀ ≫ (sigmaTruth p).arrow)) := by
    rw [hβ, classifiedSubobject_comp]
  have hinv : ∀ (x y : ρ.support) (q : Q), ρ.rel x.val y.val →
      (ULift.up x, q) ∈ Hit β → (ULift.up y, q) ∈ Hit β := fun x y q hxy =>
    hit_invariant_of_pullback β πQ _ hβ' (Prod.ext
      ((perQuotient_eq_iff ρ (ULift.up x) (ULift.up y)).mpr hxy) rfl)
  refine ⟨specialize β hinv, ?_⟩
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_left, evaluator, MonoidalClosed.uncurry_curry]
  apply (cancel_mono (sigmaTruth p).arrow).mp
  apply truthRepresentation.homEquiv.injective
  change classifiedSubobject _ = classifiedSubobject _
  let E := (Assembly.productComparisonIso (perCover.{u, v} (p := p) ρ) Q).hom ≫
    (qρ ▷ Assembly.quotientObject Q)
  have : IsRegularEpi E := isRegularEpi_comp _ _
  rw [← exists_pullback_cover E (classifiedSubobject _),
    ← exists_pullback_cover E (classifiedSubobject (MonoidalClosed.uncurry c ≫ _)),
    ← classifiedSubobject_comp, ← classifiedSubobject_comp]
  congr 1
  have hL : E ≫ ((Assembly.quotientObject (perAssembly ρ) ◁
      Assembly.quotientMap (specialize β hinv)) ≫
        (Assembly.productComparisonIso (perAssembly ρ) (evaluators ρ)).inv ≫ evaluationMap ρ) ≫
          (sigmaTruth p).arrow =
      Assembly.quotientMap (prodMap (𝟙 _) (specialize β hinv)) ≫
        Assembly.quotientMap (evalCover p ρ) ≫ evaluationMap ρ ≫ (sigmaTruth p).arrow := by
    simp only [E, qρ, Category.assoc]
    rw [← whisker_exchange_assoc,
      ← reassoc_of% (prodMap_comparison_left (perCover ρ) (specialize β hinv)),
      ← reassoc_of% (prodMap_comparison_right (perQuotient ρ) (evaluators ρ)),
      Iso.hom_inv_id_assoc]
  have hR : E ≫ MonoidalClosed.uncurry c ≫ (sigmaTruth p).arrow =
      Assembly.quotientMap πQ ≫ g₀ ≫ (sigmaTruth p).arrow := by
    simp only [E, qρ, g₀, Category.assoc]
    rw [← reassoc_of% (prodMap_comparison_right (perQuotient ρ) Q)]
  rw [hL, hR, classifiedSubobject_comp, evaluationMap_spec, ← streamClassifier_comp,
    specialize_evaluation, hβ]

instance : IsRegularEpi (evaluator.{u, v} (p := p) ρ) := by
  obtain ⟨c⟩ := exists_partitionedPresentation
    ((ihom (Assembly.quotientObject (perAssembly.{u, v} (p := p) ρ))).obj (sigmaObject.{u, v} p))
  obtain ⟨s, hs⟩ := exists_specialize_eq ρ c.quotient
  have : IsRegularEpi (Assembly.quotientMap s ≫ evaluator ρ) := by rw [hs]; exact c.regularEpi
  exact isRegularEpi_of_comp (Assembly.quotientMap s) (evaluator ρ)

/-! ### Proposition 25.6 -/

/-- A split search presentation (25.1) of `X_ρ`: a tracked stream `S` on `C_ρ` with tracked maps
over `C_ρ` from `W_ρ` to the hit assembly `H_S` and back. `W_ρ` is the hit assembly of
evaluation: triples of an evaluator, a valid `ρ`-name and a hit stage. The maps need not be
inverse. -/
structure SplitSearchPresentation where
  /-- The search stream `S : C_ρ → 2ᴺ`. -/
  stream : evaluators.{u, v} (p := p) ρ ⟶ streams.{u, v} p
  /-- Witness to hit. -/
  toHits : hitAssembly (evaluation ρ) ⟶ hitAssembly stream
  toHits_proj : toHits ≫ hitProj stream = witnessProj (evaluation ρ)
  /-- Hit to witness. -/
  ofHits : hitAssembly stream ⟶ hitAssembly (evaluation ρ)
  ofHits_proj : ofHits ≫ witnessProj (evaluation ρ) = hitProj stream

/-- **Proposition 25.6**. A modest object `X_ρ` is Σ-overt iff it admits a split search
presentation. -/
theorem overt_iff_splitSearchPresentation :
    Overt truthRepresentation (sigmaTruth p)
        (Assembly.quotientObject (perAssembly.{u, v} (p := p) ρ)) ↔
      Nonempty (SplitSearchPresentation.{u, v} (p := p) ρ) := by
  rw [search_on_general_carrier (evaluator ρ) (Assembly.quotientMap (perQuotient ρ))
    (evaluation ρ) (evaluator_presentsEvaluation ρ)]
  constructor
  · rintro ⟨S, ⟨f, hf⟩, g, hg⟩
    exact ⟨⟨S, f, hf, g, hg⟩⟩
  · rintro ⟨⟨S, f, hf, g, hg⟩⟩
    exact ⟨S, ⟨f, hf⟩, g, hg⟩

end Evaluator

end EffectiveDomainTheory.Relative
