import EffectiveDomainTheory.RelativeEnhancement
import EffectiveDomainTheory.RelativeGeneralPresentation

/-!
# The canonical names of effective rounded ideals (Part I, Theorem 5.8 and §7.2.1)

Let `X` be a tracked searchable approximation presentation with basis names `P_ρ`. A *valid name* of
an effective rounded ideal consists of

* a tracker `s` of a saturated family of binary streams on the basis names,
* a name `i` of a member, with a hit stage,
* a realizer `l` of lower closure, on proof names of the order,
* a realizer `d` of directedness, returning two proof names of the order with a common upper end,
* a realizer `r` of rounding.

Two valid names are equivalent when their hit supports agree. This is the PER `idealPER X`.

* `idealPoint X`: every valid name denotes an effective rounded ideal, `P ⟶ PtΣ(D_r)`.
* `exists_idealName`: over a partitioned context every effective rounded ideal has a valid name.
  The realizers are extracted by projectivity of the hit assemblies.
* `idealPoint_regularEpi`, `idealPoint_eq_iff`: the interpretation is regular epic and its kernel
  is the equality of supports.
* `idealNamesIso`: `X_{idealPER} ≅ PtΣ(D_r)`.

The statements hold for every relative PCA, the one-element algebra included.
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
open EffectiveTopos.Partiality IndexedLogic InternalLogic Programs
open ApproximationTheory PositiveGeometric

variable {A : Type u} {p : RelativePCA A}

/-! ## Programs -/

theorem pair_eq_iff {a b c d : A} : p.pair a b = p.pair c d ↔ a = c ∧ b = d := by
  constructor
  · intro h
    have h₁ := congrArg (fun x => p.app p.first x) h
    have h₂ := congrArg (fun x => p.app p.second x) h
    simp only [PartialCombinatoryAlgebra.first_pair, PartialCombinatoryAlgebra.second_pair]
      at h₁ h₂
    exact ⟨Part.some_injective h₁, Part.some_injective h₂⟩
  · rintro ⟨rfl, rfl⟩
    rfl

variable (p) in
/-- The program `⟨m, x⟩ ↦ (π m) x`: run the component `π` of a name. -/
def componentCode (π : A) : A :=
  p.abstract (0 : Fin 1) (fun _ => p.k)
    (.app (.app (.atom π) (.app (.atom p.first) (.var 0))) (.app (.atom p.second) (.var 0)))

@[permitted_rule] theorem componentCode_mem {π : A} (hπ : π ∈ p.permitted) :
    componentCode p π ∈ p.permitted :=
  RelativePCA.abstract_mem _ (fun _ => p.k_mem)
    ⟨⟨hπ, RelativePCA.first_mem, trivial⟩, RelativePCA.second_mem, trivial⟩

theorem app_componentCode (π m x : A) :
    p.app (componentCode p π) (p.pair m x) = (p.app π m).bind fun c => p.app c x := by
  simp [componentCode, p.app_abstract, PartialCombinatoryAlgebra.evaluate]

/-! ## Partitioned contexts -/

section Contexts

variable {V U C W : Assembly.{u, max u v} p}

/-- A tracked map may be chosen whenever one permitted program returns realizers of admissible
values. -/
theorem exists_hom_through [Assembly.IsPartitioned V] (u : V ⟶ U) {t : A} (ht : t ∈ p.permitted)
    {P : V → C → Prop}
    (h : ∀ v a, U.realizes a (u v) → ∃ c x, c ∈ p.app t a ∧ C.realizes c x ∧ P v x) :
    ∃ f : V ⟶ C, ∀ v, P v (f v) := by
  obtain ⟨r, hr, hu⟩ := u.tracked
  have k : ∀ v, ∃ x, P v x ∧ ∃ c, c ∈ p.app (p.compose t r) (Assembly.realizer V v) ∧
      C.realizes c x := by
    intro v
    obtain ⟨b, hb, hbu⟩ := hu _ v (Assembly.realizer_spec V v)
    obtain ⟨c, x, hc, hcx, hP⟩ := h v b hbu
    refine ⟨x, hP, c, ?_, hcx⟩
    rw [p.app_compose]
    exact Part.mem_bind_iff.mpr ⟨b, hb, hc⟩
  choose f hf using k
  refine ⟨⟨f, p.compose t r, by permitted, fun a v ha => ?_⟩, fun v => (hf v).1⟩
  rw [Assembly.IsPartitioned.unique_realizer v a _ ha (Assembly.realizer_spec V v)]
  exact (hf v).2

/-- First-hit search: a family of streams with hits everywhere has a tracked family of hit
stages. -/
theorem exists_hit_index [Assembly.IsPartitioned V] (θ : V ⟶ streams.{u, v} p)
    (h : ∀ v, v ∈ Hit θ) :
    ∃ ν : V ⟶ numerals.{u, v} p, ∀ v, streamBits p (θ v) (ν v).down = true := by
  obtain ⟨t, ht, hts⟩ := stream_family_name θ
  refine exists_hom_through (𝟙 V) (t := p.compose (searchCode p) t) (by permitted)
    (P := fun v (n : numerals.{u, v} p) => streamBits p (θ v) n.down = true) fun v a ha => ?_
  obtain ⟨c, hc, hcs⟩ := hts a v ha
  refine ⟨_, ULift.up (Nat.find (h v)), ?_, rfl, Nat.find_spec (h v)⟩
  rw [p.app_compose]
  exact Part.mem_bind_iff.mpr ⟨c, hc, by rw [search_spec p hcs (h v)]; exact Part.mem_some _⟩

/-- Over a partitioned context every element of `X_ρ` has a family of names. -/
theorem exists_name [Assembly.IsPartitioned V] {ρ : PER A}
    (b : Assembly.quotientObject V ⟶ Assembly.quotientObject (perAssembly.{u, v} (p := p) ρ)) :
    ∃ β : V ⟶ perCover.{u, v} (p := p) ρ,
      Assembly.quotientMap β ≫ Assembly.quotientMap (perQuotient ρ) = b := by
  obtain ⟨g, hg⟩ := regularProjective_quotientObject V (Assembly.quotientMap (perQuotient ρ)) b
  obtain ⟨β, rfl⟩ := Assembly.embedding_full g
  exact ⟨β, hg⟩

/-- Every generalized element of an assembly is, on a cover, a tracked family over a partitioned
context. -/
theorem exists_context {T : RealizabilityObject.{u, max u v} p}
    (t : T ⟶ Assembly.quotientObject W) :
    ∃ (V : Assembly.{u, max u v} p) (_ : Assembly.IsPartitioned V)
      (e : Assembly.quotientObject V ⟶ T) (_ : IsRegularEpi e) (τ : V ⟶ W),
        Assembly.quotientMap τ = e ≫ t := by
  obtain ⟨V, hV, e, he⟩ := exists_partitioned_cover T
  obtain ⟨τ, hτ⟩ := Assembly.embedding_full (e ≫ t)
  exact ⟨V, hV, e, he, τ, hτ⟩

end Contexts

/-! ## Families of streams on names -/

section Families

variable (W : Assembly.{u, max u v} p) (ρ : PER A)

/-- The comparison `X_ρ × W ⟶ Q(W × X_ρ)`. -/
def swapCompare : Assembly.quotientObject (perAssembly.{u, v} (p := p) ρ) ⊗
    Assembly.quotientObject W ⟶ Assembly.quotientObject (Assembly.product W (perAssembly ρ)) :=
  lift (snd _ _) (fst _ _) ≫ (Assembly.productComparisonIso W (perAssembly ρ)).inv

/-- The cover of `Q(W × X_ρ)` by names. -/
abbrev namesCover : Assembly.quotientObject (Assembly.product W (perCover.{u, v} (p := p) ρ)) ⟶
    Assembly.quotientObject (Assembly.product W (perAssembly ρ)) :=
  Assembly.quotientMap (prodMap (𝟙 W) (perQuotient ρ))

variable {W ρ}

theorem lift_swapCompare {V : Assembly.{u, max u v} p} (τ : V ⟶ W)
    (β : V ⟶ perCover.{u, v} (p := p) ρ) :
    lift (Assembly.quotientMap β ≫ Assembly.quotientMap (perQuotient ρ))
        (Assembly.quotientMap τ) ≫ swapCompare W ρ =
      Assembly.quotientMap (Assembly.pairLift τ β) ≫ namesCover W ρ := by
  have h₁ := quotientMap_fst_eq W (perAssembly.{u, v} (p := p) ρ)
  have h₂ := quotientMap_snd_eq W (perAssembly.{u, v} (p := p) ρ)
  rw [swapCompare, ← Category.assoc, Iso.comp_inv_eq]
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, Category.assoc, Category.assoc, lift_fst, lift_snd, h₁, namesCover,
      ← quotientMap_comp, ← quotientMap_comp]
    rfl
  · rw [Category.assoc, Category.assoc, Category.assoc, lift_snd, lift_fst, h₂, namesCover,
      ← quotientMap_comp, ← quotientMap_comp, ← quotientMap_comp]
    rfl

/-- The stream family `θ` presents the predicate `G` on `X_ρ × W`. -/
def PresentsFamily (θ : Assembly.product W (perCover.{u, v} (p := p) ρ) ⟶ streams.{u, v} p)
    (G : Subobject (Assembly.quotientObject (perAssembly.{u, v} (p := p) ρ) ⊗
      Assembly.quotientObject W)) : Prop :=
  ∀ (V : Assembly.{u, max u v} p) [Assembly.IsPartitioned V] (τ : V ⟶ W)
    (β : V ⟶ perCover.{u, v} (p := p) ρ),
    Family.Holds G (Assembly.quotientMap β ≫ Assembly.quotientMap (perQuotient ρ))
      (Assembly.quotientMap τ) ↔ ∀ v, ((τ v, β v) : Assembly.product W (perCover ρ)) ∈ Hit θ

theorem factors_streamClassifier_iff {V Z : Assembly.{u, max u v} p} (θ : Z ⟶ streams.{u, v} p)
    (x : V ⟶ Z) : (streamClassifier θ).Factors (Assembly.quotientMap x) ↔ ∀ v, x v ∈ Hit θ := by
  have h : (streamClassifier θ).Factors (Assembly.quotientMap x) ↔
      ⊤ ≤ (Subobject.pullback (Assembly.quotientMap x)).obj (streamClassifier θ) := by
    constructor
    · intro h
      refine le_iff_holds.mpr fun T y _ => ?_
      exact (holds_pull _ _ _).mpr (holds_precomp h y)
    · intro h
      have k := le_iff_holds.mp h (𝟙 _) (Subobject.top_factors _)
      exact (Category.id_comp (Assembly.quotientMap x)) ▸ (holds_pull _ _ _).mp k
  rw [h, ← streamClassifier_comp, top_le_streamClassifier_iff]
  rfl

/-- Every semidecidable predicate on `X_ρ × W`, `W` partitioned, has a stream presentation. -/
theorem exists_presentsFamily [Assembly.IsPartitioned W]
    (G : Subobject (Assembly.quotientObject (perAssembly.{u, v} (p := p) ρ) ⊗
      Assembly.quotientObject W)) (hG : Semidecidable p G) :
    ∃ θ : Assembly.product W (perCover.{u, v} (p := p) ρ) ⟶ streams.{u, v} p,
      PresentsFamily θ G := by
  let c : Assembly.quotientObject (Assembly.product W (perCover.{u, v} (p := p) ρ)) ⟶
      Assembly.quotientObject (perAssembly.{u, v} (p := p) ρ) ⊗ Assembly.quotientObject W :=
    lift (Assembly.quotientMap (Assembly.snd _ _) ≫ Assembly.quotientMap (perQuotient ρ))
      (Assembly.quotientMap (Assembly.fst _ _))
  obtain ⟨θ, hθ⟩ := exists_stream_of_semidecidable (pull c G) (semidecidable_pullback c hG)
  refine ⟨θ, fun V _ τ β => ?_⟩
  refine Iff.trans ?_ (factors_streamClassifier_iff θ (Assembly.pairLift τ β))
  rw [hθ, holds_pull]
  have e : Assembly.quotientMap (Assembly.pairLift τ β) ≫ c =
      lift (Assembly.quotientMap β ≫ Assembly.quotientMap (perQuotient ρ))
        (Assembly.quotientMap τ) := by
    rw [comp_lift, ← Category.assoc, ← quotientMap_comp, Assembly.pairLift_snd,
      ← quotientMap_comp (Assembly.pairLift τ β) (Assembly.fst _ _), Assembly.pairLift_fst]
  rw [e]

/-- A stream family is saturated when its hits are closed under `ρ`. -/
def SaturatedFamily
    (θ : Assembly.product W (perCover.{u, v} (p := p) ρ) ⟶ streams.{u, v} p) : Prop :=
  ∀ w (b b' : perCover.{u, v} (p := p) ρ), ρ.rel b.down.val b'.down.val →
    ((w, b) : Assembly.product W (perCover ρ)) ∈ Hit θ →
      ((w, b') : Assembly.product W (perCover ρ)) ∈ Hit θ

instance namesCover_regularEpi : IsRegularEpi (namesCover.{u, v} W ρ) := by
  have h := prodMap_comparison_left W (perQuotient.{u, v} (p := p) ρ)
  rw [namesCover, (Iso.eq_comp_inv _).mpr h]
  have := isRegularEpi_comp (Assembly.productComparisonIso W (perCover ρ)).hom
    (Assembly.quotientObject W ◁ Assembly.quotientMap (perQuotient ρ))
  exact isRegularEpi_comp _ _

/-- The predicate on `X_ρ × W` presented by a saturated stream family. -/
def nameFamily (θ : Assembly.product W (perCover.{u, v} (p := p) ρ) ⟶ streams.{u, v} p) :
    Subobject (Assembly.quotientObject (perAssembly.{u, v} (p := p) ρ) ⊗
      Assembly.quotientObject W) :=
  pull (swapCompare W ρ) ((Subobject.«exists» (namesCover W ρ)).obj (streamClassifier θ))

variable {θ : Assembly.product W (perCover.{u, v} (p := p) ρ) ⟶ streams.{u, v} p}

theorem pullback_namesCover (hθ : SaturatedFamily θ) :
    (Subobject.pullback (namesCover W ρ)).obj
      ((Subobject.«exists» (namesCover W ρ)).obj (streamClassifier θ)) = streamClassifier θ :=
  pullback_exists_streamClassifier_of_invariant _ θ fun a b hab ha => by
    obtain ⟨w, b₁⟩ := a
    obtain ⟨w', b₂⟩ := b
    have h₁ : w = w' := congrArg Prod.fst hab
    have h₂ : perQuotient ρ b₁ = perQuotient ρ b₂ := congrArg Prod.snd hab
    subst h₁
    exact hθ w b₁ b₂ ((perQuotient_eq_iff ρ b₁ b₂).mp h₂) ha

theorem nameFamily_presents (hθ : SaturatedFamily θ) : PresentsFamily θ (nameFamily θ) := by
  intro V _ τ β
  refine Iff.trans ?_ (factors_streamClassifier_iff θ (Assembly.pairLift τ β))
  rw [Family.Holds, nameFamily,
    holds_pull, lift_swapCompare, ← holds_pull, pull, pullback_namesCover hθ]

theorem nameFamily_semidecidable (hθ : SaturatedFamily θ) :
    Semidecidable p (nameFamily θ) := by
  refine semidecidable_pullback _ (semidecidable_of_cover (namesCover W ρ) _ ?_)
  rw [pullback_namesCover hθ]
  exact streamClassifier_semidecidable θ

end Families

/-! ## Order and approximation on names -/

section Basis

variable (X : TrackedApprox.{u, v} p)

/-- The proof names of the order. -/
abbrev orderNames : Assembly.{u, max u v} p := X.relNames (.le ())

/-- The basis names `P_ρ`. -/
abbrev basisNames : Assembly.{u, max u v} p := perCover.{u, v} (p := p) (X.per ())

/-- The cover `P_ρ ↠ B`. -/
abbrev basisCover : Assembly.quotientObject (basisNames X) ⟶ (interpretAp p X).pres.B.carrier :=
  Assembly.quotientMap (perQuotient.{u, v} (p := p) (X.per ()))

/-- The lower end of a proof name of `a ≤ b`. -/
def lowerEnd : orderNames X ⟶ basisNames X :=
  X.relEndpoint (.le ()) ≫
    ctxVar p X.per (show Var (approxTheory.relArity (.le ())) () from .succ .zero)

/-- The upper end of a proof name of `a ≤ b`. -/
def upperEnd : orderNames X ⟶ basisNames X :=
  X.relEndpoint (.le ()) ≫
    ctxVar p X.per (show Var (approxTheory.relArity (.le ())) () from .zero)

/-- Two basis names as a name of the context `a, b`. -/
def pairNames {V : Assembly.{u, max u v} p} (α β : V ⟶ basisNames X) :
    V ⟶ ctxNames.{u, v} p X.per [(), ()] :=
  Assembly.pairLift (Assembly.pairLift (Assembly.partitionedUnitIsTerminal.from V) α) β

theorem pairNames_cover {V : Assembly.{u, max u v} p} (α β : V ⟶ basisNames X) :
    Assembly.quotientMap (pairNames X α β) ≫ ctxCover p X.per [(), ()] =
      lift (lift (toUnit _) (Assembly.quotientMap α ≫ basisCover X))
        (Assembly.quotientMap β ≫ basisCover X) := by
  have h₀ := ctxCover_var (p := p) (per := X.per) (Γ := [(), ()]) (s := ()) .zero
  have h₁ := ctxCover_var (p := p) (per := X.per) (Γ := [(), ()]) (s := ()) (.succ .zero)
  apply CartesianMonoidalCategory.hom_ext
  · apply CartesianMonoidalCategory.hom_ext
    · exact toUnit_unique _ _
    · rw [Category.assoc, Category.assoc]
      refine (congrArg (Assembly.quotientMap (pairNames X α β) ≫ ·) h₁).trans ?_
      rw [← quotientMap_comp]
      refine Eq.trans ?_ (congrArg (· ≫ snd _ _) (lift_fst _ _)).symm
      refine Eq.trans ?_ (lift_snd _ _).symm
      rw [← quotientMap_comp]
      rfl
  · rw [Category.assoc]
    refine (congrArg (Assembly.quotientMap (pairNames X α β) ≫ ·) h₀).trans ?_
    rw [← quotientMap_comp]
    refine Eq.trans ?_ (lift_snd _ _).symm
    rw [← quotientMap_comp]
    rfl

/-- Over a partitioned context the order of the basis holds exactly when it has a family of proof
names with the given ends. -/
theorem relates_names {V : Assembly.{u, max u v} p} [Assembly.IsPartitioned V]
    (α β : V ⟶ basisNames X) :
    (interpretAp p X).pres.B.relates (Assembly.quotientMap α ≫ basisCover X)
        (Assembly.quotientMap β ≫ basisCover X) ↔
      ∃ ω : V ⟶ orderNames X, ω ≫ lowerEnd X = α ∧ ω ≫ upperEnd X = β := by
  refine (ApStructure.relates_base (ApModel.isSearchable X.toModel).sortLaws () _ _).trans ?_
  change (X.rel (.le ())).Factors (lift (lift (toUnit _) (Assembly.quotientMap α ≫ basisCover X))
        (Assembly.quotientMap β ≫ basisCover X)) ↔ _
  rw [← pairNames_cover]
  have h : (X.rel (.le ())).Factors
        (Assembly.quotientMap (pairNames X α β) ≫ ctxCover p X.per [(), ()]) ↔
      ⊤ ≤ (Subobject.pullback (Assembly.quotientMap (pairNames X α β))).obj
        (imageSubobject (Assembly.quotientMap (X.relEndpoint (.le ())))) := by
    rw [← X.pullback_rel]
    constructor
    · intro h
      refine le_iff_holds.mpr fun T y _ => ?_
      refine (holds_pull _ _ _).mpr ((holds_pull _ _ _).mpr ?_)
      rw [Category.assoc]
      exact holds_precomp h y
    · intro h
      have k := (holds_pull _ _ _).mp ((holds_pull _ _ _).mp
        (le_iff_holds.mp h (𝟙 _) (Subobject.top_factors _)))
      rwa [Category.id_comp] at k
  rw [h, top_le_pullback_image_iff]
  constructor
  · rintro ⟨ω, hω⟩
    refine ⟨ω, ?_, ?_⟩
    · exact congrArg (fun k => k ≫ ctxVar p X.per (Γ := [(), ()]) (s := ()) (.succ .zero)) hω
    · exact congrArg (fun k => k ≫ ctxVar p X.per (Γ := [(), ()]) (s := ()) .zero) hω
  · rintro ⟨ω, rfl, rfl⟩
    exact ⟨ω, Assembly.Hom.ext fun _ => rfl⟩

/-- The stream of the approximation relation on pairs of basis names `(b, c)`. -/
def approxStream : Assembly.product (basisNames X) (basisNames X) ⟶ streams.{u, v} p :=
  pairNames X (Assembly.fst _ _) (Assembly.snd _ _) ≫ X.posStream (.approx ())

/-- Over a partitioned context approximation holds exactly when its stream has hits. -/
theorem approx_names {V : Assembly.{u, max u v} p} (α β : V ⟶ basisNames X) :
    (interpretAp p X).pres.Approx (Assembly.quotientMap α ≫ basisCover X)
        (Assembly.quotientMap β ≫ basisCover X) ↔
      ∀ v, ((α v, β v) : Assembly.product (basisNames X) (basisNames X)) ∈
        Hit (approxStream X) := by
  refine (ApStructure.approx_toPresentation
    (ApModel.isSearchable X.toModel).sortLaws () _ _).trans ?_
  change (X.pos (.approx ())).Factors
    (lift (lift (toUnit _) (Assembly.quotientMap α ≫ basisCover X))
        (Assembly.quotientMap β ≫ basisCover X)) ↔ _
  rw [← pairNames_cover]
  refine (holds_pull _ _ _).symm.trans ?_
  rw [pull, show ctxCover p X.per [(), ()] =
    ctxCover p X.per (approxTheory.posArity (.approx ())) from rfl, X.pullback_pos,
    factors_streamClassifier_iff]
  rfl

end Basis

/-! ## Valid names -/

section Names

variable (p) in
/-- `s · b` is defined and has the value `1` at stage `n`. -/
def HitAt (s b : A) (n : ℕ) : Prop :=
  ∃ c, c ∈ p.app s b ∧ p.app c (numeral p n) = Part.some (bit p true)

open Classical in
theorem streamName_decide {s b c : A} (hc : c ∈ p.app s b) {f : ℕ → Bool}
    (h : StreamName p c f) : StreamName p c (fun n => decide (HitAt p s b n)) := by
  intro n
  change p.app c (numeral p n) = Part.some (bit p (decide (HitAt p s b n)))
  by_cases hn : HitAt p s b n
  · rw [decide_eq_true hn]
    obtain ⟨c', hc', h'⟩ := hn
    rwa [Part.mem_unique hc' hc] at h'
  · rw [decide_eq_false hn, h n]
    cases hf : f n with
    | false => rfl
    | true => exact (hn ⟨c, hc, by rw [h n, hf]⟩).elim

variable (X : TrackedApprox.{u, v} p)

/-- **§7.2.1**: the components of a valid name of an effective rounded ideal. -/
structure ValidName (s i l d r : A) : Prop where
  /-- `s` tracks a family of binary streams on the basis names. -/
  total : ∀ b : basisNames X, ∃ c, c ∈ p.app s b.down.val ∧ ∃ f, StreamName p c f
  /-- The family is saturated: its hit support is closed under equality of basis names. -/
  saturated : ∀ b b' : basisNames X, (X.per ()).rel b.down.val b'.down.val →
    (∃ n, HitAt p s b.down.val n) → ∃ n, HitAt p s b'.down.val n
  /-- `i` names a member and a hit stage. -/
  inhabited : ∃ (b : basisNames X) (n : ℕ), i = p.pair b.down.val (numeral p n) ∧
    HitAt p s b.down.val n
  /-- `l` realizes lower closure: from a proof name of `a ≤ b` and a hit at `b` it computes a hit
  at `a`. -/
  lower : ∀ (w : orderNames X) (e : A) (n : ℕ), (orderNames X).realizes e w →
    HitAt p s (upperEnd X w).down.val n →
      ∃ m, numeral p m ∈ p.app l (p.pair e (numeral p n)) ∧
        HitAt p s (lowerEnd X w).down.val m
  /-- `d` realizes directedness: from hits at `b` and `b'` it computes proof names of `b ≤ c` and
  `b' ≤ c` and a hit at `c`. -/
  directed : ∀ (b b' : basisNames X) (n n' : ℕ), HitAt p s b.down.val n →
    HitAt p s b'.down.val n' → ∃ (w w' : orderNames X) (e e' : A) (m : ℕ),
      p.pair (p.pair e e') (numeral p m) ∈ p.app d (p.pair (p.pair b.down.val (numeral p n))
        (p.pair b'.down.val (numeral p n'))) ∧
      (orderNames X).realizes e w ∧ (orderNames X).realizes e' w' ∧
      lowerEnd X w = b ∧ lowerEnd X w' = b' ∧ upperEnd X w = upperEnd X w' ∧
      HitAt p s (upperEnd X w).down.val m
  /-- `r` realizes rounding: from a hit at `b` it computes a member `c`, with a hit, and a hit of
  the approximation stream at `(b, c)`. -/
  rounded : ∀ (b : basisNames X) (n : ℕ), HitAt p s b.down.val n →
    ∃ (c : basisNames X) (m k : ℕ),
      p.pair (p.pair c.down.val (numeral p m)) (numeral p k) ∈
        p.app r (p.pair b.down.val (numeral p n)) ∧
      HitAt p s c.down.val m ∧ streamBits p (approxStream X (b, c)) k = true

/-- A valid name of an effective rounded ideal. -/
@[ext] structure IdealName where
  stream : A
  member : A
  lower : A
  directed : A
  rounded : A
  valid : ValidName X stream member lower directed rounded

variable {X}

/-- The complete name, a nested pair. -/
def IdealName.code (N : IdealName X) : A :=
  p.pair N.stream (p.pair N.member (p.pair N.lower (p.pair N.directed N.rounded)))

theorem IdealName.code_injective : Function.Injective (IdealName.code (X := X)) := by
  intro N N' h
  simp only [IdealName.code, pair_eq_iff] at h
  exact IdealName.ext h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2

/-- Two valid names are equivalent when their hit supports agree. -/
def IdealName.SameSupport (N N' : IdealName X) : Prop :=
  ∀ b : basisNames X, (∃ n, HitAt p N.stream b.down.val n) ↔ ∃ n, HitAt p N'.stream b.down.val n

variable (X)

/-- **§7.2.1**: the canonical PER of the effective rounded ideals of `X`. -/
def idealPER : PER A where
  rel a a' := ∃ N N' : IdealName X, N.code = a ∧ N'.code = a' ∧ N.SameSupport N'
  symm := fun ⟨N, N', h, h', hs⟩ => ⟨N', N, h', h, fun b => (hs b).symm⟩
  trans := by
    rintro a b c ⟨N, N', h, h', hs⟩ ⟨M, M', k, k', ks⟩
    obtain rfl := IdealName.code_injective (h'.trans k.symm)
    exact ⟨N, M', h, k', fun b => (hs b).trans (ks b)⟩

theorem mem_support_idealPER {a : A} :
    a ∈ (idealPER X).support ↔ ∃ N : IdealName X, N.code = a :=
  ⟨fun ⟨N, _, h, _, _⟩ => ⟨N, h⟩, fun ⟨N, h⟩ => ⟨N, N, h, h, fun _ => Iff.rfl⟩⟩

/-- The support assembly of the canonical PER. -/
abbrev idealNames : Assembly.{u, max u v} p := perCover.{u, v} (p := p) (idealPER X)

variable {X}

/-- The components of a name. -/
def nameOf (m : idealNames X) : IdealName X :=
  ((mem_support_idealPER X).mp m.down.property).choose

@[simp] theorem nameOf_code (m : idealNames X) : (nameOf m).code = m.down.val :=
  ((mem_support_idealPER X).mp m.down.property).choose_spec

/-- A valid name as an element of the support assembly. -/
def IdealName.toNames (N : IdealName X) : idealNames X :=
  ULift.up ⟨N.code, (mem_support_idealPER X).mpr ⟨N, rfl⟩⟩

@[simp] theorem nameOf_toNames (N : IdealName X) : nameOf N.toNames = N :=
  IdealName.code_injective (nameOf_code _)

theorem idealPER_rel_iff (m m' : idealNames X) :
    (idealPER X).rel m.down.val m'.down.val ↔ (nameOf m).SameSupport (nameOf m') := by
  constructor
  · rintro ⟨N, N', h, h', hs⟩
    rwa [IdealName.code_injective (h.trans (nameOf_code m).symm),
      IdealName.code_injective (h'.trans (nameOf_code m').symm)] at hs
  · exact fun h => ⟨_, _, nameOf_code m, nameOf_code m', h⟩

variable (p) in
/-- The components `i`, `l`, `d`, `r` of a name. -/
def memberPart : A := p.compose p.first p.second

variable (p) in
@[inherit_doc memberPart]
def lowerPart : A := p.compose p.first (p.compose p.second p.second)

variable (p) in
@[inherit_doc memberPart]
def directedPart : A := p.compose p.first (p.compose p.second (p.compose p.second p.second))

variable (p) in
@[inherit_doc memberPart]
def roundedPart : A := p.compose p.second (p.compose p.second (p.compose p.second p.second))

@[permitted_rule] theorem memberPart_mem : memberPart p ∈ p.permitted := by
  unfold memberPart; permitted

@[permitted_rule] theorem directedPart_mem : directedPart p ∈ p.permitted := by
  unfold directedPart; permitted

@[permitted_rule] theorem roundedPart_mem : roundedPart p ∈ p.permitted := by
  unfold roundedPart; permitted

theorem app_first_code (N : IdealName X) : p.app p.first N.code = Part.some N.stream := by
  simp [IdealName.code]

theorem app_memberPart (N : IdealName X) : p.app (memberPart p) N.code = Part.some N.member := by
  simp [IdealName.code, memberPart, p.app_compose]

theorem app_directedPart (N : IdealName X) :
    p.app (directedPart p) N.code = Part.some N.directed := by
  simp [IdealName.code, directedPart, p.app_compose]

theorem app_roundedPart (N : IdealName X) :
    p.app (roundedPart p) N.code = Part.some N.rounded := by
  simp [IdealName.code, roundedPart, p.app_compose]

variable (X)

open Classical in
/-- The membership streams `(m, b) ↦ s_m · b`. -/
def nameStream : Assembly.product (idealNames X) (basisNames X) ⟶ streams.{u, v} p where
  toFun z := mkStream (fun n => decide (HitAt p (nameOf z.1).stream z.2.down.val n))
    (by
      obtain ⟨c, hc, f, hf⟩ := (nameOf z.1).valid.total z.2
      exact ⟨c, streamName_decide hc hf⟩)
  tracked := by
    refine ⟨componentCode p p.first, by permitted, ?_⟩
    rintro _ ⟨m, b⟩ ⟨_, _, rfl, rfl, rfl⟩
    obtain ⟨c, hc, f, hf⟩ := (nameOf m).valid.total b
    refine ⟨c, ?_, (streams_realizes_iff _ _).mpr (streamName_decide hc hf)⟩
    rw [app_componentCode, ← nameOf_code m, app_first_code, Part.bind_some]
    exact hc

variable {X}

theorem streamBits_nameStream (m : idealNames X) (b : basisNames X) (n : ℕ) :
    streamBits p (nameStream X (m, b)) n = true ↔ HitAt p (nameOf m).stream b.down.val n := by
  classical
  exact decide_eq_true_iff

theorem mem_hit_nameStream (m : idealNames X) (b : basisNames X) :
    ((m, b) : Assembly.product (idealNames X) (basisNames X)) ∈ Hit (nameStream X) ↔
      ∃ n, HitAt p (nameOf m).stream b.down.val n :=
  exists_congr fun n => streamBits_nameStream m b n

variable (X)

theorem nameStream_saturated : SaturatedFamily (nameStream X) := fun m b b' h hb =>
  (mem_hit_nameStream m b').mpr ((nameOf m).valid.saturated b b' h ((mem_hit_nameStream m b).mp hb))

/-- The family of subobjects of the basis denoted by the names. -/
abbrev idealFamily : Subobject ((interpretAp p X).pres.B.carrier ⊗
    Assembly.quotientObject (idealNames X)) := nameFamily (nameStream X)

variable {X}

/-- Membership in the denoted family, over a partitioned context. -/
theorem holds_idealFamily {V : Assembly.{u, max u v} p} [Assembly.IsPartitioned V]
    (τ : V ⟶ idealNames X) (β : V ⟶ basisNames X) :
    Family.Holds (idealFamily X) (Assembly.quotientMap β ≫ basisCover X)
        (Assembly.quotientMap τ) ↔
      ∀ v, ∃ n, HitAt p (nameOf (τ v)).stream (β v).down.val n :=
  (nameFamily_presents (nameStream_saturated X) V τ β).trans
    (forall_congr' fun v => mem_hit_nameStream (τ v) (β v))

/-- A tracked family of hit stages. -/
theorem exists_stage {V : Assembly.{u, max u v} p} [Assembly.IsPartitioned V]
    (τ : V ⟶ idealNames X) (β : V ⟶ basisNames X)
    (h : ∀ v, ∃ n, HitAt p (nameOf (τ v)).stream (β v).down.val n) :
    ∃ ν : V ⟶ numerals.{u, v} p, ∀ v,
      HitAt p (nameOf (τ v)).stream (β v).down.val (ν v).down := by
  obtain ⟨ν, hν⟩ := exists_hit_index (Assembly.pairLift τ β ≫ nameStream X)
    fun v => (mem_hit_nameStream (τ v) (β v)).mpr (h v)
  exact ⟨ν, fun v => (streamBits_nameStream (τ v) (β v) _).mp (hν v)⟩

/-! ## The interpretation of names -/

variable (X)

/-- The carrier of the basis. -/
abbrev basisObj : RealizabilityObject.{u, max u v} p := (interpretAp p X).pres.B.carrier

variable {X}

/-- A tracked map whose values are read off the component `π` of a name, applied to supplied
arguments. -/
theorem exists_component {V D C : Assembly.{u, max u v} p} [Assembly.IsPartitioned V]
    (τ : V ⟶ idealNames X) (δ : V ⟶ D) {π : A} (hπ : π ∈ p.permitted)
    (part : IdealName X → A) (hpart : ∀ N : IdealName X, p.app π N.code = Part.some (part N))
    {P : V → C → Prop}
    (h : ∀ v a, D.realizes a (δ v) → ∃ c x, c ∈ p.app (part (nameOf (τ v))) a ∧
      C.realizes c x ∧ P v x) : ∃ f : V ⟶ C, ∀ v, P v (f v) := by
  refine exists_hom_through (Assembly.pairLift τ δ) (t := componentCode p π) (by permitted) ?_
  rintro v _ ⟨_, a, rfl, rfl, ha⟩
  obtain ⟨c, x, hc, hx, hP⟩ := h v a ha
  refine ⟨c, x, ?_, hx, hP⟩
  rw [app_componentCode, ← nameOf_code, hpart, Part.bind_some]
  exact hc

/-- The denoted family satisfies the laws of an ideal. -/
theorem idealFamily_isIdeal :
    Ideal.IsIdeal (interpretAp p X).pres.B (idealFamily X) where
  lower {T} j a b hab hb := by
    obtain ⟨V, _, e, _, τ, hτ⟩ := exists_context j
    obtain ⟨α, hα⟩ := exists_name (e ≫ a)
    obtain ⟨β, hβ⟩ := exists_name (e ≫ b)
    refine Family.reflect e ?_
    have h₁ := (interpretAp p X).pres.B.reindex e hab
    have h₂ := Family.reindex e hb
    rw [← hα, ← hβ] at h₁
    rw [← hβ, ← hτ] at h₂
    rw [← hα, ← hτ]
    obtain ⟨ω, rfl, rfl⟩ := (relates_names X α β).mp h₁
    refine (holds_idealFamily τ _).mpr fun v => ?_
    obtain ⟨n, hn⟩ := (holds_idealFamily τ _).mp h₂ v
    obtain ⟨m, _, hm⟩ := (nameOf (τ v)).valid.lower (ω v) _ n
      (Assembly.realizer_spec (orderNames X) (ω v)) hn
    exact ⟨m, hm⟩
  inhabited {T} j := by
    obtain ⟨β, hβ⟩ : ∃ β : idealNames X ⟶ basisNames X, ∀ m,
        ∃ n, HitAt p (nameOf m).stream (β m).down.val n := by
      refine exists_hom_through (𝟙 _) (t := p.compose p.first (memberPart p)) (by permitted)
        (P := fun m (b : basisNames X) => ∃ n, HitAt p (nameOf m).stream b.down.val n) ?_
      rintro m _ rfl
      obtain ⟨b, n, hi, hn⟩ := (nameOf m).valid.inhabited
      refine ⟨b.down.val, b, ?_, rfl, n, hn⟩
      change _ ∈ p.app _ m.down.val
      rw [← nameOf_code m, p.app_compose, app_memberPart, Part.bind_some, hi,
        PartialCombinatoryAlgebra.first_pair]
      exact Part.mem_some _
    have h := (holds_idealFamily (𝟙 (idealNames X)) β).mpr hβ
    refine Locally.here ⟨j ≫ Assembly.quotientMap β ≫ basisCover X, ?_⟩
    have k := Family.reindex j h
    rw [show Assembly.quotientMap (𝟙 (idealNames X)) = 𝟙 _ from Assembly.embedding.map_id _,
      Category.comp_id] at k
    rwa [Category.id_comp]
  directed {T} j a b ha hb := by
    obtain ⟨V, _, e, he, τ, hτ⟩ := exists_context j
    obtain ⟨α, hα⟩ := exists_name (e ≫ a)
    obtain ⟨β, hβ⟩ := exists_name (e ≫ b)
    have h₁ := Family.reindex e ha
    have h₂ := Family.reindex e hb
    rw [← hα, ← hτ] at h₁
    rw [← hβ, ← hτ] at h₂
    obtain ⟨ν, hν⟩ := exists_stage τ α ((holds_idealFamily τ α).mp h₁)
    obtain ⟨μ, hμ⟩ := exists_stage τ β ((holds_idealFamily τ β).mp h₂)
    obtain ⟨f, hf⟩ : ∃ f : V ⟶ Assembly.product (Assembly.product (orderNames X) (orderNames X))
        (numerals.{u, v} p), ∀ v, lowerEnd X (f v).1.1 = α v ∧ lowerEnd X (f v).1.2 = β v ∧
          upperEnd X (f v).1.1 = upperEnd X (f v).1.2 ∧
          HitAt p (nameOf (τ v)).stream (upperEnd X (f v).1.1).down.val (f v).2.down := by
      refine exists_component τ
        (Assembly.pairLift (Assembly.pairLift α ν) (Assembly.pairLift β μ))
        directedPart_mem IdealName.directed app_directedPart
        (P := fun v (z : Assembly.product (Assembly.product (orderNames X) (orderNames X))
          (numerals.{u, v} p)) => lowerEnd X z.1.1 = α v ∧ lowerEnd X z.1.2 = β v ∧
            upperEnd X z.1.1 = upperEnd X z.1.2 ∧
            HitAt p (nameOf (τ v)).stream (upperEnd X z.1.1).down.val z.2.down) ?_
      rintro v _ ⟨_, _, rfl, ⟨_, _, rfl, rfl, rfl⟩, ⟨_, _, rfl, rfl, rfl⟩⟩
      obtain ⟨w, w', x, x', m, hm, hw, hw', k₁, k₂, k₃, k₄⟩ :=
        (nameOf (τ v)).valid.directed (α v) (β v) _ _ (hν v) (hμ v)
      exact ⟨_, ((w, w'), ULift.up m), hm, ⟨_, _, rfl, ⟨_, _, rfl, hw, hw'⟩, rfl⟩,
        k₁, k₂, k₃, k₄⟩
    let ω : V ⟶ orderNames X := f ≫ Assembly.fst _ _ ≫ Assembly.fst _ _
    let ω' : V ⟶ orderNames X := f ≫ Assembly.fst _ _ ≫ Assembly.snd _ _
    have hω : ω ≫ upperEnd X = ω' ≫ upperEnd X := Assembly.Hom.ext fun v => (hf v).2.2.1
    refine ⟨_, e, he, Assembly.quotientMap (ω ≫ upperEnd X) ≫ basisCover X, ?_, ?_, ?_⟩
    · rw [← hτ]
      exact (holds_idealFamily τ _).mpr fun v => ⟨_, (hf v).2.2.2⟩
    · rw [← hα]
      exact (relates_names X _ _).mpr ⟨ω, Assembly.Hom.ext fun v => (hf v).1, rfl⟩
    · rw [← hβ, hω]
      exact (relates_names X _ _).mpr ⟨ω', Assembly.Hom.ext fun v => (hf v).2.1, rfl⟩

/-- The denoted family is rounded. -/
theorem idealFamily_rounded {T : RealizabilityObject.{u, max u v} p}
    (j : T ⟶ Assembly.quotientObject (idealNames X)) (b : T ⟶ basisObj X)
    (hb : Family.Holds (idealFamily X) b j) : Locally T (fun V d =>
      ∃ a : V ⟶ basisObj X, Family.Holds (idealFamily X) a (d ≫ j) ∧
        (interpretAp p X).pres.Approx (d ≫ b) a) := by
  obtain ⟨V, _, e, he, τ, hτ⟩ := exists_context j
  obtain ⟨β, hβ⟩ := exists_name (e ≫ b)
  have h₂ := Family.reindex e hb
  rw [← hβ, ← hτ] at h₂
  obtain ⟨ν, hν⟩ := exists_stage τ β ((holds_idealFamily τ β).mp h₂)
  obtain ⟨f, hf⟩ : ∃ f : V ⟶ Assembly.product (Assembly.product (basisNames X)
      (numerals.{u, v} p)) (numerals.{u, v} p), ∀ v,
        HitAt p (nameOf (τ v)).stream (f v).1.1.down.val (f v).1.2.down ∧
          streamBits p (approxStream X (β v, (f v).1.1)) (f v).2.down = true := by
    refine exists_component τ (Assembly.pairLift β ν) roundedPart_mem IdealName.rounded
      app_roundedPart (P := fun v (z : Assembly.product (Assembly.product (basisNames X)
        (numerals.{u, v} p)) (numerals.{u, v} p)) =>
          HitAt p (nameOf (τ v)).stream z.1.1.down.val z.1.2.down ∧
            streamBits p (approxStream X (β v, z.1.1)) z.2.down = true) ?_
    rintro v _ ⟨_, _, rfl, rfl, rfl⟩
    obtain ⟨c, m, k, h, hm, hk⟩ := (nameOf (τ v)).valid.rounded (β v) _ (hν v)
    exact ⟨_, ((c, ULift.up m), ULift.up k), h, ⟨_, _, rfl, ⟨_, _, rfl, rfl, rfl⟩, rfl⟩, hm, hk⟩
  let γ : V ⟶ basisNames X := f ≫ Assembly.fst _ _ ≫ Assembly.fst _ _
  refine ⟨_, e, he, Assembly.quotientMap γ ≫ basisCover X, ?_, ?_⟩
  · rw [← hτ]
    exact (holds_idealFamily τ γ).mpr fun v => ⟨_, (hf v).1⟩
  · rw [← hβ]
    exact (approx_names X β γ).mpr fun v => ⟨_, (hf v).2⟩

variable (X)

/-- The effective rounded ideals of `X`, as an object of `RT(B, A)`. -/
abbrev idealPoints : RealizabilityObject.{u, max u v} p := roundedPoints (interpretAp p X).pres

/-- The inclusion of the effective rounded ideals in all rounded ideals. -/
abbrev idealPointsArrow : idealPoints X ⟶ (interpretAp p X).pres.rounded.carrier :=
  (Points.points (sigmaTruth.{u, v} p) (interpretAp p X).pres.rounded
    ((interpretAp p X).pres.obs (sigmaTruth.{u, v} p))).arrow

/-- **Theorem 4.41** for `X`: a rounded ideal is an effective point exactly when its membership
predicate is semidecidable. -/
theorem factors_idealPoints_iff {T : RealizabilityObject.{u, max u v} p}
    (J : T ⟶ (interpretAp p X).pres.rounded.carrier) :
    (Points.points (sigmaTruth.{u, v} p) (interpretAp p X).pres.rounded
      ((interpretAp p X).pres.obs (sigmaTruth.{u, v} p))).Factors J ↔
        Semidecidable p ((interpretAp p X).pres.memberFamily J) := by
  rw [ApproximationPresentation.points_eq rosoliniDominance (interpretAp p X).searchable]
  exact ApproximationPresentation.factors_sigmaRounded_iff _ J

/-- The rounded ideal denoted by a name. -/
def nameRounded : Assembly.quotientObject (idealNames X) ⟶
    (interpretAp p X).pres.rounded.carrier :=
  (interpretAp p X).pres.locus.factorThru
    (Ideal.encode (interpretAp p X).pres.B (idealFamily X) idealFamily_isIdeal)
    ((ApproximationPresentation.factors_locus_iff_rounded _).mpr fun T e b hb => by
      refine (idealFamily_rounded e b ((Ideal.mem_encode _ _ _ _ _).mp hb)).map
        fun V d ⟨a, ha, hba⟩ => ⟨a, ?_, hba⟩
      rw [← Category.assoc]
      exact (Ideal.mem_encode _ _ _ _ _).mpr ha)

theorem mem_nameRounded {T : RealizabilityObject.{u, max u v} p} (b : T ⟶ basisObj X)
    (t : T ⟶ Assembly.quotientObject (idealNames X)) :
    (interpretAp p X).pres.Mem b (t ≫ nameRounded X) ↔ Family.Holds (idealFamily X) b t := by
  change Ideal.Mem _ b ((t ≫ nameRounded X) ≫ _) ↔ _
  rw [Category.assoc, nameRounded, Subobject.factorThru_arrow]
  exact Ideal.mem_encode _ _ _ _ _

/-- **Theorem 5.8**, **§7.2.1**: every valid name denotes an effective rounded ideal. -/
def idealPoint : Assembly.quotientObject (idealNames X) ⟶ idealPoints X :=
  Subobject.factorThru _ (nameRounded X) (by
    rw [factors_idealPoints_iff]
    have h : (interpretAp p X).pres.memberFamily (nameRounded X) = idealFamily X :=
      Family.eq_of_holds_iff fun T b t =>
        ((interpretAp p X).pres.holds_memberFamily _ b t).trans (mem_nameRounded X b t)
    rw [h]
    exact nameFamily_semidecidable (nameStream_saturated X))

@[reassoc (attr := simp)] theorem idealPoint_arrow :
    idealPoint X ≫ idealPointsArrow X = nameRounded X :=
  Subobject.factorThru_arrow _ _ _

variable {X}

/-- Membership in the ideal denoted by a name is the existence of a hit. -/
theorem mem_idealPoint {V : Assembly.{u, max u v} p} [Assembly.IsPartitioned V]
    (τ : V ⟶ idealNames X) (β : V ⟶ basisNames X) :
    (interpretAp p X).pres.Mem (Assembly.quotientMap β ≫ basisCover X)
        ((Assembly.quotientMap τ ≫ idealPoint X) ≫ idealPointsArrow X) ↔
      ∀ v, ∃ n, HitAt p (nameOf (τ v)).stream (β v).down.val n := by
  rw [Category.assoc, idealPoint_arrow, mem_nameRounded, holds_idealFamily]

/-! ## Extraction of names -/

/-- A family of effective rounded ideals over a partitioned context has a membership stream whose
hits can be read off its names. Over the one-element algebra the basis is subterminal and the
constant stream serves. -/
theorem exists_membership_stream {W : Assembly.{u, max u v} p} [Assembly.IsPartitioned W]
    (I : Assembly.quotientObject W ⟶ idealPoints X) :
    ∃ θ : Assembly.product W (basisNames X) ⟶ streams.{u, v} p,
      PresentsFamily θ ((interpretAp p X).pres.memberFamily (I ≫ idealPointsArrow X)) ∧
      ∀ c x n, StreamName p c (streamBits p (θ x)) →
        p.app c (numeral p n) = Part.some (bit p true) → streamBits p (θ x) n = true := by
  rcases subsingleton_or_nontrivial A with _ | _
  · refine ⟨trueStreams _, fun V _ τ β => ?_, fun _ _ _ _ _ => rfl⟩
    refine iff_of_true ?_ fun v => mem_hit_trueStreams _
    rw [ApproximationPresentation.holds_memberFamily]
    obtain ⟨T, e, he, a, ha⟩ := Ideal.inhabited (interpretAp p X).pres.B
      ((Assembly.quotientMap τ ≫ I ≫ idealPointsArrow X) ≫
        (interpretAp p X).pres.locus.arrow)
    refine ApproximationPresentation.Mem.reflect e ?_
    rw [(perCarrier_modest X.per ()).subterminal (e ≫ Assembly.quotientMap β ≫ basisCover X) a]
    change Ideal.Mem _ a ((e ≫ _) ≫ _)
    rwa [Category.assoc]
  · obtain ⟨θ, hθ⟩ := exists_presentsFamily
      ((interpretAp p X).pres.memberFamily (I ≫ idealPointsArrow X))
      ((factors_idealPoints_iff X _).mp (Subobject.factors_comp_arrow I))
    refine ⟨θ, hθ, fun c x n hc h => ?_⟩
    exact bit_injective (Part.some_injective ((hc n).symm.trans h))

/-- Over a partitioned context a local existence statement has a global witness. -/
theorem locally_partitioned {V : Assembly.{u, max u v} p} [Assembly.IsPartitioned V]
    {P : ∀ ⦃S : RealizabilityObject.{u, max u v} p⦄, (S ⟶ Assembly.quotientObject V) → Prop}
    (h : Locally (Assembly.quotientObject V) P) :
    ∃ (S : RealizabilityObject.{u, max u v} p) (e : S ⟶ Assembly.quotientObject V)
      (s : Assembly.quotientObject V ⟶ S), s ≫ e = 𝟙 _ ∧ P e := by
  obtain ⟨S, e, he, hP⟩ := h
  obtain ⟨s, hs⟩ := (regularProjective_quotientObject V).exists_section e
  exact ⟨S, e, s, hs, hP⟩

section Extraction

variable {W : Assembly.{u, max u v} p} [Assembly.IsPartitioned W]
  {J : Assembly.quotientObject W ⟶ (interpretAp p X).pres.rounded.carrier}
  {θ : Assembly.product W (basisNames X) ⟶ streams.{u, v} p}

omit [Assembly.IsPartitioned W] in
/-- Membership in a presented family of rounded ideals, over a partitioned context. -/
theorem mem_presented (hθ : PresentsFamily θ ((interpretAp p X).pres.memberFamily J))
    {V : Assembly.{u, max u v} p} [Assembly.IsPartitioned V] (τ : V ⟶ W)
    (β : V ⟶ basisNames X) :
    (interpretAp p X).pres.Mem (Assembly.quotientMap β ≫ basisCover X)
        (Assembly.quotientMap τ ≫ J) ↔
      ∀ v, ((τ v, β v) : Assembly.product W (basisNames X)) ∈ Hit θ :=
  ((interpretAp p X).pres.holds_memberFamily J _ _).symm.trans (hθ V τ β)

/-- Hits of a presented family are closed under equality of basis names. -/
theorem presented_saturated (hθ : PresentsFamily θ ((interpretAp p X).pres.memberFamily J)) :
    SaturatedFamily θ := by
  intro w b b' h hb
  let V := Assembly.restrict (Assembly.product W (Assembly.product (basisNames X) (basisNames X)))
    fun z => (X.per ()).rel z.2.1.down.val z.2.2.down.val ∧
      ((z.1, z.2.1) : Assembly.product W (basisNames X)) ∈ Hit θ
  let τ : V ⟶ W := Assembly.inclusion _ _ ≫ Assembly.fst _ _
  let β : V ⟶ basisNames X := Assembly.inclusion _ _ ≫ Assembly.snd _ _ ≫ Assembly.fst _ _
  let β' : V ⟶ basisNames X := Assembly.inclusion _ _ ≫ Assembly.snd _ _ ≫ Assembly.snd _ _
  have e : Assembly.quotientMap β ≫ basisCover X = Assembly.quotientMap β' ≫ basisCover X := by
    rw [← quotientMap_comp, ← quotientMap_comp]
    exact congrArg _ (Assembly.Hom.ext fun v => (perQuotient_eq_iff _ _ _).mpr v.property.1)
  have k := (mem_presented hθ τ β).mpr fun v => v.property.2
  rw [e] at k
  exact (mem_presented hθ τ β').mp k ⟨(w, b, b'), h, hb⟩

/-- Extraction of a member with a hit stage. -/
theorem exists_member (hθ : PresentsFamily θ ((interpretAp p X).pres.memberFamily J)) :
    ∃ f : W ⟶ Assembly.product (basisNames X) (numerals.{u, v} p), ∀ w,
      streamBits p (θ (w, (f w).1)) (f w).2.down = true := by
  obtain ⟨S, e, s, hs, a, ha⟩ := locally_partitioned (Ideal.inhabited (interpretAp p X).pres.B
    (J ≫ (interpretAp p X).pres.locus.arrow))
  obtain ⟨β, hβ⟩ := exists_name (s ≫ a)
  have k := Ideal.mem_reindex _ ha s
  rw [← Category.assoc s e, hs, Category.id_comp, ← hβ,
    ← Category.id_comp (J ≫ _), ← Category.assoc] at k
  have k' := (mem_presented hθ (𝟙 W) β).mp (by
    rw [show Assembly.quotientMap (𝟙 W) = 𝟙 _ from Assembly.embedding.map_id _]
    exact k)
  obtain ⟨ν, hν⟩ := exists_hit_index (Assembly.pairLift (𝟙 W) β ≫ θ) k'
  exact ⟨Assembly.pairLift β ν, hν⟩

/-- Extraction of lower closure. -/
theorem exists_lower (hθ : PresentsFamily θ ((interpretAp p X).pres.memberFamily J)) :
    ∃ t ∈ p.permitted, ∀ (w : W) (z : orderNames X) (a e : A) (n : ℕ), W.realizes a w →
      (orderNames X).realizes e z → streamBits p (θ (w, upperEnd X z)) n = true →
        ∃ m, numeral p m ∈ p.app t (p.pair a (p.pair e (numeral p n))) ∧
          streamBits p (θ (w, lowerEnd X z)) m = true := by
  let V := Assembly.restrict (Assembly.product W (Assembly.product (orderNames X)
    (numerals.{u, v} p))) fun z => streamBits p (θ (z.1, upperEnd X z.2.1)) z.2.2.down = true
  let τ : V ⟶ W := Assembly.inclusion _ _ ≫ Assembly.fst _ _
  let ω : V ⟶ orderNames X := Assembly.inclusion _ _ ≫ Assembly.snd _ _ ≫ Assembly.fst _ _
  have h₁ := (relates_names X _ _).mpr ⟨ω, rfl, rfl⟩
  have h₂ := (mem_presented hθ τ (ω ≫ upperEnd X)).mpr fun v => ⟨_, v.property⟩
  have h₃ := (mem_presented hθ τ (ω ≫ lowerEnd X)).mp (Ideal.lower _ h₁ h₂)
  obtain ⟨ν, hν⟩ := exists_hit_index (Assembly.pairLift τ (ω ≫ lowerEnd X) ≫ θ) h₃
  obtain ⟨t, ht, hts⟩ := ν.tracked
  refine ⟨t, ht, fun w z a e n ha he hn => ?_⟩
  obtain ⟨c, hc, hcv⟩ := hts _ (⟨(w, z, ULift.up n), hn⟩ : V) ⟨a, _, rfl, ha, e, _, rfl, he, rfl⟩
  exact ⟨_, (show c = _ from hcv) ▸ hc, hν ⟨(w, z, ULift.up n), hn⟩⟩

set_option maxHeartbeats 1000000 in
/-- Extraction of directedness. -/
theorem exists_directed (hθ : PresentsFamily θ ((interpretAp p X).pres.memberFamily J)) :
    ∃ t ∈ p.permitted, ∀ (w : W) (b b' : basisNames X) (a : A) (n n' : ℕ), W.realizes a w →
      streamBits p (θ (w, b)) n = true → streamBits p (θ (w, b')) n' = true →
        ∃ (z z' : orderNames X) (e e' : A) (m : ℕ), p.pair (p.pair e e') (numeral p m) ∈
            p.app t (p.pair a (p.pair (p.pair b.down.val (numeral p n))
              (p.pair b'.down.val (numeral p n')))) ∧
          (orderNames X).realizes e z ∧ (orderNames X).realizes e' z' ∧
          lowerEnd X z = b ∧ lowerEnd X z' = b' ∧ upperEnd X z = upperEnd X z' ∧
          streamBits p (θ (w, upperEnd X z)) m = true := by
  let N := Assembly.product (basisNames X) (numerals.{u, v} p)
  let V := Assembly.restrict (Assembly.product W (Assembly.product N N)) fun z =>
    streamBits p (θ (z.1, z.2.1.1)) z.2.1.2.down = true ∧
      streamBits p (θ (z.1, z.2.2.1)) z.2.2.2.down = true
  let τ : V ⟶ W := Assembly.inclusion _ _ ≫ Assembly.fst _ _
  let β : V ⟶ basisNames X :=
    Assembly.inclusion _ _ ≫ Assembly.snd _ _ ≫ Assembly.fst _ _ ≫ Assembly.fst _ _
  let β' : V ⟶ basisNames X :=
    Assembly.inclusion _ _ ≫ Assembly.snd _ _ ≫ Assembly.snd _ _ ≫ Assembly.fst _ _
  have h₁ := (mem_presented hθ τ β).mpr fun v => ⟨_, v.property.1⟩
  have h₂ := (mem_presented hθ τ β').mpr fun v => ⟨_, v.property.2⟩
  obtain ⟨S, e, s, hs, c, hc, k₁, k₂⟩ := locally_partitioned (Ideal.directed _ h₁ h₂)
  obtain ⟨γ, hγ⟩ := exists_name (s ≫ c)
  have hc' := Ideal.mem_reindex _ hc s
  have k₁' := OmegaCat.reindex _ s k₁
  have k₂' := OmegaCat.reindex _ s k₂
  rw [reassoc_of% hs, ← hγ] at hc' k₁' k₂'
  obtain ⟨ω, hω, hω'⟩ := (relates_names X β γ).mp k₁'
  obtain ⟨π, hπ, hπ'⟩ := (relates_names X β' γ).mp k₂'
  obtain ⟨ν, hν⟩ := exists_hit_index (Assembly.pairLift τ γ ≫ θ) ((mem_presented hθ τ γ).mp hc')
  obtain ⟨t, ht, hts⟩ := (Assembly.pairLift (Assembly.pairLift ω π) ν).tracked
  refine ⟨t, ht, fun w b b' a n n' ha hb hb' => ?_⟩
  let v : V := ⟨(w, (b, ULift.up n), (b', ULift.up n')), hb, hb'⟩
  obtain ⟨_, hc, _, _, rfl, ⟨_, _, rfl, he, he'⟩, rfl⟩ := hts _ v
    ⟨a, _, rfl, ha, _, _, rfl, ⟨_, _, rfl, rfl, rfl⟩, ⟨_, _, rfl, rfl, rfl⟩⟩
  have ev (f g : V ⟶ basisNames X) (h : f = g) : f v = g v := by rw [h]
  refine ⟨ω v, π v, _, _, _, hc, he, he', ev _ _ hω, ev _ _ hπ,
    (ev _ _ hω').trans (ev _ _ hπ').symm, ?_⟩
  have := hν v
  change streamBits p (θ (w, γ v)) _ = true at this
  rwa [← ev _ _ hω'] at this

set_option maxHeartbeats 1000000 in
/-- Extraction of rounding. -/
theorem exists_rounded (hθ : PresentsFamily θ ((interpretAp p X).pres.memberFamily J)) :
    ∃ t ∈ p.permitted, ∀ (w : W) (b : basisNames X) (a : A) (n : ℕ), W.realizes a w →
      streamBits p (θ (w, b)) n = true → ∃ (c : basisNames X) (m k : ℕ),
        p.pair (p.pair c.down.val (numeral p m)) (numeral p k) ∈
          p.app t (p.pair a (p.pair b.down.val (numeral p n))) ∧
        streamBits p (θ (w, c)) m = true ∧ streamBits p (approxStream X (b, c)) k = true := by
  let V := Assembly.restrict (Assembly.product W (Assembly.product (basisNames X)
    (numerals.{u, v} p))) fun z => streamBits p (θ (z.1, z.2.1)) z.2.2.down = true
  let τ : V ⟶ W := Assembly.inclusion _ _ ≫ Assembly.fst _ _
  let β : V ⟶ basisNames X := Assembly.inclusion _ _ ≫ Assembly.snd _ _ ≫ Assembly.fst _ _
  have h₁ := (mem_presented hθ τ β).mpr fun v => ⟨_, v.property⟩
  obtain ⟨S, e, s, hs, c, hc, k⟩ := locally_partitioned
    ((ApproximationPresentation.mem_iff_rounded _ _).mp h₁)
  obtain ⟨γ, hγ⟩ := exists_name (s ≫ c)
  have hc' := hc.reindex s
  have k' := k.reindex s
  rw [reassoc_of% hs, ← hγ] at hc' k'
  obtain ⟨ν, hν⟩ := exists_hit_index (Assembly.pairLift τ γ ≫ θ) ((mem_presented hθ τ γ).mp hc')
  obtain ⟨κ, hκ⟩ := exists_hit_index (Assembly.pairLift β γ ≫ approxStream X)
    ((approx_names X β γ).mp k')
  obtain ⟨t, ht, hts⟩ := (Assembly.pairLift (Assembly.pairLift γ ν) κ).tracked
  refine ⟨t, ht, fun w b a n ha hb => ?_⟩
  let v : V := ⟨(w, (b, ULift.up n)), hb⟩
  obtain ⟨_, hc, _, _, rfl, ⟨_, _, rfl, rfl, rfl⟩, rfl⟩ := hts _ v
    ⟨a, _, rfl, ha, _, _, rfl, rfl, rfl⟩
  exact ⟨γ v, _, _, hc, hν v, hκ v⟩

end Extraction

/-- The hits of the abstracted membership program are the hits of the stream. -/
theorem hitAt_curry {W : Assembly.{u, max u v} p}
    {θ : Assembly.product W (basisNames X) ⟶ streams.{u, v} p} {t : A}
    (ht : ∀ a x, (Assembly.product W (basisNames X)).realizes a x →
      ∃ c, c ∈ p.app t a ∧ StreamName p c (streamBits p (θ x)))
    (hf : ∀ c x n, StreamName p c (streamBits p (θ x)) →
      p.app c (numeral p n) = Part.some (bit p true) → streamBits p (θ x) n = true)
    {a : A} {w : W} (ha : W.realizes a w) (b : basisNames X) (n : ℕ) :
    HitAt p (p.curryPairAt t a) b.down.val n ↔ streamBits p (θ (w, b)) n = true := by
  obtain ⟨c, hc, hcs⟩ := ht (p.pair a b.down.val) (w, b) ⟨_, _, rfl, ha, rfl⟩
  constructor
  · rintro ⟨c', hc', h⟩
    rw [p.app_curryPairAt] at hc'
    rw [Part.mem_unique hc' hc] at h
    exact hf c (w, b) n hcs h
  · intro h
    exact ⟨c, by rwa [p.app_curryPairAt], by rw [hcs n, h]⟩

/-- **Theorem 5.8**, **§7.2.1**, local names: over a partitioned context every family of effective
rounded ideals has a tracked family of valid names. The stream is the abstracted membership
classifier; the four realizers are extracted by projectivity. -/
theorem exists_idealName {W : Assembly.{u, max u v} p} [Assembly.IsPartitioned W]
    (I : Assembly.quotientObject W ⟶ idealPoints X) :
    ∃ n : W ⟶ idealNames X, Assembly.quotientMap n ≫ idealPoint X = I := by
  obtain ⟨θ, hθ, hf⟩ := exists_membership_stream I
  obtain ⟨tθ, htθ, hs⟩ := stream_family_name θ
  obtain ⟨g, hg⟩ := exists_member hθ
  obtain ⟨ti, hti, hi⟩ := g.tracked
  obtain ⟨tl, htl, hl⟩ := exists_lower hθ
  obtain ⟨td, htd, hd⟩ := exists_directed hθ
  obtain ⟨tr, htr, hr⟩ := exists_rounded hθ
  have key {a : A} {w : W} (ha : W.realizes a w) (b : basisNames X) (n : ℕ) :=
    hitAt_curry hs hf ha b n
  have valid (w : W) (a : A) (ha : W.realizes a w) : ValidName X (p.curryPairAt tθ a)
      (p.pair (g w).1.down.val (numeral p (g w).2.down)) (p.curryPairAt tl a)
      (p.curryPairAt td a) (p.curryPairAt tr a) :=
    { total := fun b => by
        obtain ⟨c, hc, hcs⟩ := hs (p.pair a b.down.val) (w, b) ⟨_, _, rfl, ha, rfl⟩
        exact ⟨c, by rwa [p.app_curryPairAt], _, hcs⟩
      saturated := fun b b' h ⟨n, hn⟩ => by
        obtain ⟨m, hm⟩ := presented_saturated hθ w b b' h ⟨n, (key ha b n).mp hn⟩
        exact ⟨m, (key ha b' m).mpr hm⟩
      inhabited := ⟨_, _, rfl, (key ha _ _).mpr (hg w)⟩
      lower := fun z e n he hn => by
        obtain ⟨m, hm, hm'⟩ := hl w z a e n ha he ((key ha _ _).mp hn)
        exact ⟨m, by rwa [p.app_curryPairAt], (key ha _ _).mpr hm'⟩
      directed := fun b b' n n' hn hn' => by
        obtain ⟨z, z', e, e', m, hm, he, he', k₁, k₂, k₃, k₄⟩ :=
          hd w b b' a n n' ha ((key ha _ _).mp hn) ((key ha _ _).mp hn')
        exact ⟨z, z', e, e', m, by rwa [p.app_curryPairAt], he, he', k₁, k₂, k₃,
          (key ha _ _).mpr k₄⟩
      rounded := fun b n hn => by
        obtain ⟨c, m, k, hm, hc, hk⟩ := hr w b a n ha ((key ha _ _).mp hn)
        exact ⟨c, m, k, by rwa [p.app_curryPairAt], (key ha _ _).mpr hc, hk⟩ }
  let N (w : W) : IdealName X := ⟨_, _, _, _, _, valid w _ (Assembly.realizer_spec W w)⟩
  let n : W ⟶ idealNames X :=
    { toFun := fun w => (N w).toNames
      tracked := by
        refine ⟨p.fanout (p.curryPair tθ) (p.fanout ti (p.fanout (p.curryPair tl)
          (p.fanout (p.curryPair td) (p.curryPair tr)))), by permitted, fun a w ha => ?_⟩
        obtain rfl := Assembly.IsPartitioned.unique_realizer w a _ ha (Assembly.realizer_spec W w)
        obtain ⟨_, hc, _, _, rfl, rfl, rfl⟩ := hi _ w ha
        refine ⟨_, ?_, rfl⟩
        simp only [p.app_fanout, p.app_curryPair, Part.eq_some_iff.mpr hc, Part.bind_some,
          Part.map_some]
        exact Part.mem_some _ }
  have hn (w : W) (b : basisNames X) : (∃ k, HitAt p (nameOf (n w)).stream b.down.val k) ↔
      ((w, b) : Assembly.product W (basisNames X)) ∈ Hit θ := by
    have e : nameOf (n w) = N w := nameOf_toNames (N w)
    rw [e]
    exact exists_congr fun k => key (Assembly.realizer_spec W w) b k
  refine ⟨n, (cancel_mono (idealPointsArrow X)).mp (ApproximationPresentation.rounded_ext ?_)⟩
  intro T e b
  obtain ⟨V, _, d, _, τ, hτ⟩ := exists_context e
  obtain ⟨β, hβ⟩ := exists_name (d ≫ b)
  have reduce (J : Assembly.quotientObject W ⟶ (interpretAp p X).pres.rounded.carrier) :
      (interpretAp p X).pres.Mem b (e ≫ J) ↔ (interpretAp p X).pres.Mem
        (Assembly.quotientMap β ≫ basisCover X) (Assembly.quotientMap τ ≫ J) := by
    rw [hβ, hτ, Category.assoc]
    exact ⟨fun h => h.reindex d, fun h => h.reflect d⟩
  rw [reduce, reduce, mem_presented hθ τ β, ← Category.assoc, ← Category.assoc,
    ← quotientMap_comp τ n, mem_idealPoint]
  exact forall_congr' fun v => hn (τ v) (β v)

variable (X)

/-- **Theorem 5.8**, **§7.2.1**: the canonical support cover is regular epic. -/
instance idealPoint_regularEpi : IsRegularEpi (idealPoint X) := by
  obtain ⟨W, _, q, _⟩ := exists_partitioned_cover (idealPoints X)
  obtain ⟨n, hn⟩ := exists_idealName q
  have : IsRegularEpi (Assembly.quotientMap n ≫ idealPoint X) := by rwa [hn]
  exact isRegularEpi_of_comp (Assembly.quotientMap n) _

variable {X}

/-- **Theorem 5.8**, **§7.2.1**: two families of names denote the same ideals exactly when they are
equivalent for the canonical PER. -/
theorem idealPoint_eq_iff {V : Assembly.{u, max u v} p} [Assembly.IsPartitioned V]
    (m m' : V ⟶ idealNames X) :
    Assembly.quotientMap m ≫ idealPoint X = Assembly.quotientMap m' ≫ idealPoint X ↔
      ∀ v, (idealPER X).rel (m v).down.val (m' v).down.val := by
  constructor
  · intro h
    have half (k k' : V ⟶ idealNames X)
        (h : Assembly.quotientMap k ≫ idealPoint X = Assembly.quotientMap k' ≫ idealPoint X)
        (v : V) (b : basisNames X) (hb : ∃ n, HitAt p (nameOf (k v)).stream b.down.val n) :
        ∃ n, HitAt p (nameOf (k' v)).stream b.down.val n := by
      let U := Assembly.restrict (Assembly.product V (basisNames X)) fun z =>
        ∃ n, HitAt p (nameOf (k z.1)).stream z.2.down.val n
      let π : U ⟶ V := Assembly.inclusion _ _ ≫ Assembly.fst _ _
      let β : U ⟶ basisNames X := Assembly.inclusion _ _ ≫ Assembly.snd _ _
      have h₁ := (mem_idealPoint (π ≫ k) β).mpr fun u => u.property
      rw [quotientMap_comp π k, Category.assoc (Assembly.quotientMap π), h, ← Category.assoc,
        ← quotientMap_comp π k'] at h₁
      exact (mem_idealPoint (π ≫ k') β).mp h₁ ⟨(v, b), hb⟩
    exact fun v => (idealPER_rel_iff _ _).mpr fun b =>
      ⟨half m m' h v b, half m' m h.symm v b⟩
  · intro h
    refine (cancel_mono (idealPointsArrow X)).mp (ApproximationPresentation.rounded_ext ?_)
    intro T e b
    obtain ⟨U, _, d, _, τ, hτ⟩ := exists_context e
    obtain ⟨β, hβ⟩ := exists_name (d ≫ b)
    have reduce (k : V ⟶ idealNames X) : (interpretAp p X).pres.Mem b
        (e ≫ (Assembly.quotientMap k ≫ idealPoint X) ≫ idealPointsArrow X) ↔
          ∀ u, ∃ n, HitAt p (nameOf (k (τ u))).stream (β u).down.val n := by
      refine Iff.trans ?_ (mem_idealPoint (τ ≫ k) β)
      rw [hβ, quotientMap_comp τ k, hτ]
      simp only [Category.assoc]
      exact ⟨fun h => h.reindex d, fun h => h.reflect d⟩
    rw [reduce, reduce]
    exact forall_congr' fun u => (idealPER_rel_iff _ _).mp (h (τ u)) (β u)

/-- Parallel families of names are identified in `X_ρ` exactly when they are pointwise related. -/
theorem perQuotient_map_eq_iff {ρ : PER A} {V : Assembly.{u, max u v} p}
    (m m' : V ⟶ perCover.{u, v} (p := p) ρ) :
    Assembly.quotientMap m ≫ Assembly.quotientMap (perQuotient ρ) =
        Assembly.quotientMap m' ≫ Assembly.quotientMap (perQuotient ρ) ↔
      ∀ v, ρ.rel (m v).down.val (m' v).down.val := by
  rw [← quotientMap_comp, ← quotientMap_comp]
  constructor
  · intro h v
    have k : m ≫ perQuotient ρ = m' ≫ perQuotient ρ := Assembly.embedding.map_injective h
    exact (perQuotient_eq_iff ρ _ _).mp (congrArg (fun f => f v) k)
  · exact fun h => congrArg _ (Assembly.Hom.ext fun v => (perQuotient_eq_iff ρ _ _).mpr (h v))

/-- Two covers of the same assembly with the same equality on names present isomorphic objects. -/
theorem exists_iso_of_same_names {N : Assembly.{u, max u v} p}
    {Y Z : RealizabilityObject.{u, max u v} p} (q : Assembly.quotientObject N ⟶ Y)
    (r : Assembly.quotientObject N ⟶ Z) [IsRegularEpi q] [IsRegularEpi r]
    (h : ∀ (V : Assembly.{u, max u v} p) [Assembly.IsPartitioned V] (m m' : V ⟶ N),
      Assembly.quotientMap m ≫ q = Assembly.quotientMap m' ≫ q ↔
        Assembly.quotientMap m ≫ r = Assembly.quotientMap m' ≫ r) :
    ∃ e : Y ≅ Z, q ≫ e.hom = r := by
  have k {K : RealizabilityObject.{u, max u v} p} (a b : K ⟶ Assembly.quotientObject N) :
      a ≫ q = b ≫ q ↔ a ≫ r = b ≫ r := by
    obtain ⟨V, _, c, _⟩ := exists_partitioned_cover K
    obtain ⟨m, hm⟩ := Assembly.embedding_full (c ≫ a)
    obtain ⟨m', hm'⟩ := Assembly.embedding_full (c ≫ b)
    have hk := h V m m'
    rw [hm, hm', Category.assoc, Category.assoc, Category.assoc, Category.assoc, cancel_epi,
      cancel_epi] at hk
    exact hk
  obtain ⟨f, hf⟩ := exists_desc_of_regularEpi q r fun a b h => (k a b).mp h
  obtain ⟨g, hg⟩ := exists_desc_of_regularEpi r q fun a b h => (k a b).mpr h
  exact ⟨⟨f, g, by rw [← cancel_epi q, reassoc_of% hf, hg, Category.comp_id],
    by rw [← cancel_epi r, reassoc_of% hg, hf, Category.comp_id]⟩, hf⟩

variable (X)

theorem exists_idealNamesIso : ∃ e : Assembly.quotientObject
      (perAssembly.{u, v} (p := p) (idealPER X)) ≅ idealPoints X,
    Assembly.quotientMap (perQuotient (idealPER X)) ≫ e.hom = idealPoint X :=
  exists_iso_of_same_names _ _ fun _ _ m m' =>
    (perQuotient_map_eq_iff m m').trans (idealPoint_eq_iff m m').symm

/-- **Theorem 5.8**, **§7.2.1**: the quotient of the canonical PER is the object of effective
rounded ideals. -/
def idealNamesIso : Assembly.quotientObject (perAssembly.{u, v} (p := p) (idealPER X)) ≅
    idealPoints X := (exists_idealNamesIso X).choose

@[reassoc (attr := simp)] theorem perQuotient_idealNamesIso :
    Assembly.quotientMap (perQuotient (idealPER X)) ≫ (idealNamesIso X).hom = idealPoint X :=
  (exists_idealNamesIso X).choose_spec

end Names

end EffectiveDomainTheory.Relative
