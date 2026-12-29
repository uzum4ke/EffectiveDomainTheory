import EffectiveDomainTheory.Semidecidability.ModestLift
import EffectiveDomainTheory.Realizers.RelativeFormulas
import EffectiveDomainTheory.Realizers.RelativeCountable

/-!
# Canonical modest proof-name covers (Lemma 25.5)

On PER-presented carriers the names `P⃗x` of a context form a modest partitioned assembly.

* **(i) Support cover of a relation.** For `R ≤ X⃗x`, the pullback `Q_R = P⃗x ×_X R` is a
  subobject of the modest object `P⃗x`, presented by a modest assembly `Z` with a mono `Z → P⃗x`
  (`ProofCover.exists_supportPresentation`). Its PER support cover `perCover (kernelPER Z) ↠ Z`
  (`supportMap`) is partitioned and modest. It retains every support name and sends a name to
  the element it realizes by unique-value comprehension. `ProofCover.ofSupport` is the resulting
  proof cover, with endpoint the composite into `P⃗x`; `exists_modest_proofCover` packages it.
* **(ii) Equality transport.** `ChoiceFree.ProofCover.transport`: the transport domain `T` is
  partitioned and the comparison `P_R → Q_R` is a regular epimorphism out of a modest
  assembly, so Lemma 4.6 lifts the transport comparison `T → Q_R` to `tr : T → P_R`.
* **(iii) Formula induction and sequents.** Restrictions, fibres, tagged sums and hit
  assemblies of modest assemblies are modest (the instances below; sums and hit assemblies use a
  nondegenerate algebra, so that tags and numerals are distinct). Hence every formula over modest
  names with modest atomic covers has a modest proof object (`Formula.proofCover_isModest`). A
  valid sequent lifts through the modest target cover (`ChoiceFree.ProofCover.le_iff`,
  `ChoiceFree.Formula.sequent_valid_iff`), and substitution covers are compared in both
  directions (`ChoiceFree.ProofCover.compare`, `ChoiceFree.Formula.substitute_compare`). The
  lift applies to any partitioned source over the names (`ChoiceFree.ProofCover.exists_lift`),
  hence uniformly in a tracked parameter family.

None of these constructions uses `Assembly.realizer` or `exists_lift_of_partitioned`. The
canonical comparison `ProofCover.comparison` is defined directly from the image factorization,
without the projectivity witness carried by `ProofCover.toProofNames`.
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
open IndexedLogic InternalLogic Programs

variable {A : Type u} {p : RelativePCA A}

/-! ## Modesty of the formula constructions -/

/-- A subset of a modest assembly, with the same names, is modest. -/
instance Assembly.IsModest.restrict (X : Assembly.{u, v} p) [X.IsModest] (P : X → Prop) :
    (Assembly.restrict X P).IsModest where
  eq_of_realizes a x y hx hy :=
    Subtype.ext (Assembly.IsModest.eq_of_realizes (X := X) a x.val y.val hx hy)

/-- A fibre product of modest assemblies is modest. -/
instance Assembly.IsModest.fiber {X Y Z : Assembly.{u, v} p} [X.IsModest] [Y.IsModest]
    (f : X ⟶ Z) (g : Y ⟶ Z) : (Assembly.fiber f g).IsModest :=
  inferInstanceAs (Assembly.restrict (Assembly.product X Y) _).IsModest

/-- In a nondegenerate algebra the tagged sum of modest assemblies is modest: the tag separates
the summands. -/
instance Assembly.IsModest.sumAssembly [Nontrivial A] (X Y : Assembly.{u, v} p) [X.IsModest]
    [Y.IsModest] : (sumAssembly X Y).IsModest where
  eq_of_realizes := by
    rintro r (x | y) (x' | y') hx hy
    · obtain ⟨a, rfl, ha⟩ := hx
      obtain ⟨a', he, ha'⟩ := hy
      obtain rfl : a = a' := Part.some_injective
        ((p.second_pair _ a).symm.trans (he ▸ p.second_pair _ a'))
      exact congrArg Sum.inl (Assembly.IsModest.eq_of_realizes _ _ _ ha ha')
    · obtain ⟨a, rfl, -⟩ := hx
      obtain ⟨b, he, -⟩ := hy
      have := bit_injective (p := p) (Part.some_injective
        ((p.first_pair _ a).symm.trans (he ▸ p.first_pair _ b)))
      exact absurd this (by decide)
    · obtain ⟨b, rfl, -⟩ := hx
      obtain ⟨a, he, -⟩ := hy
      have := bit_injective (p := p) (Part.some_injective
        ((p.first_pair _ b).symm.trans (he ▸ p.first_pair _ a)))
      exact absurd this (by decide)
    · obtain ⟨b, rfl, hb⟩ := hx
      obtain ⟨b', he, hb'⟩ := hy
      obtain rfl : b = b' := Part.some_injective
        ((p.second_pair _ b).symm.trans (he ▸ p.second_pair _ b'))
      exact congrArg Sum.inr (Assembly.IsModest.eq_of_realizes _ _ _ hb hb')

/-- In a nondegenerate algebra the hit assembly of a stream family on a modest assembly is
modest: a name `⟨a, n⟩` determines the element named by `a` and the stage `n`. -/
instance Assembly.IsModest.hitAssembly [Nontrivial A] {X : Assembly.{u, max u v} p} [X.IsModest]
    (θ : X ⟶ streams.{u, v} p) : (hitAssembly θ).IsModest where
  eq_of_realizes := by
    rintro r ⟨⟨x, ⟨n⟩⟩, hx⟩ ⟨⟨y, ⟨m⟩⟩, hy⟩ ⟨a, rfl, ha⟩ ⟨b, he, hb⟩
    obtain rfl : a = b := Part.some_injective
      ((p.first_pair a _).symm.trans (he ▸ p.first_pair b _))
    obtain rfl : n = m := numeral_injective p (Part.some_injective
      ((p.second_pair a _).symm.trans (he ▸ p.second_pair a _)))
    obtain rfl := Assembly.IsModest.eq_of_realizes _ _ _ ha hb
    rfl

/-- In a nondegenerate algebra the numeral assembly is modest. -/
instance numerals_isModest [Nontrivial A] : (numerals.{u, v} p).IsModest where
  eq_of_realizes _ _ _ hx hy :=
    ULift.ext (numeral_injective p ((show _ = _ from hx).symm.trans hy))

/-! ## (i) The PER support cover of a relation -/

theorem existsUnique_realized (Z : Assembly.{u, max u v} p) [Z.IsModest]
    (a : (kernelPER Z).support) : ∃! z, Z.realizes a.val z := by
  obtain ⟨z, hz, -⟩ := a.property
  exact ⟨z, hz, fun z' hz' => Assembly.IsModest.eq_of_realizes _ _ _ hz' hz⟩

/-- The PER support map `P_Z ↠ Z` of a modest assembly: a valid name goes to the element it
realizes, which modesty makes unique. Tracked by the identity. -/
def supportMap (Z : Assembly.{u, max u v} p) [Z.IsModest] :
    perCover.{u, v} (p := p) (kernelPER Z) ⟶ Z where
  toFun a := uniqueChoice (existsUnique_realized Z a.down)
  tracked := ⟨p.identity, RelativePCA.identity_mem, by
    rintro _ a rfl
    exact ⟨a.down.val, by simp, uniqueChoice_spec (existsUnique_realized Z a.down)⟩⟩

theorem supportMap_cover (Z : Assembly.{u, max u v} p) [Z.IsModest] :
    Assembly.Cover (supportMap Z) := by
  refine ⟨p.identity, RelativePCA.identity_mem, fun b z hb => ?_⟩
  refine ⟨ULift.up ⟨b, z, hb, hb⟩, b,
    uniqueChoice_eq (existsUnique_realized Z ⟨b, z, hb, hb⟩) hb, by simp, rfl⟩

instance (Z : Assembly.{u, max u v} p) [Z.IsModest] : IsRegularEpi (supportMap Z) :=
  Assembly.isRegularEpi_of_cover _ (supportMap_cover Z)

instance (Z : Assembly.{u, max u v} p) [Z.IsModest] :
    IsRegularEpi (Assembly.quotientMap (supportMap Z)) := by
  change IsRegularEpi (Assembly.embedding.map _)
  infer_instance

/-- The image of a composite with a regular epimorphism. -/
theorem imageSubobject_regularEpi_comp' {C : Type*} [Category C] [Regular C] {X Y Z : C}
    (e : X ⟶ Y) [IsRegularEpi e] (g : Y ⟶ Z) :
    imageSubobject (e ≫ g) = imageSubobject g := by
  rw [← exists_imageSubobject, imageSubobject_eq_exists_top e, ← Subobject.pullback_top e,
    exists_pullback_cover, ← imageSubobject_eq_exists_top]

section Support

variable {P : Assembly.{u, max u v} p} {X : RealizabilityObject.{u, max u v} p}
  {q : Assembly.quotientObject P ⟶ X}

/-- **Lemma 25.5 (i)**. The PER support cover of a relation presented on the names by a modest
assembly `Z` with endpoint `m : Z → P`: the partitioned modest assembly of support names of `Z`,
with endpoint `supportMap Z ≫ m`. -/
def ProofCover.ofSupport {R : Subobject X} (Z : Assembly.{u, max u v} p) [Z.IsModest]
    (m : Z ⟶ P) (hm : imageSubobject (Assembly.quotientMap m) = (Subobject.pullback q).obj R) :
    ProofCover q R where
  obj := perCover.{u, v} (p := p) (kernelPER Z)
  partitioned := inferInstance
  endpoint := supportMap Z ≫ m
  image_eq := by rw [quotientMap_comp, imageSubobject_regularEpi_comp', hm]

instance {R : Subobject X} (Z : Assembly.{u, max u v} p) [Z.IsModest] (m : Z ⟶ P)
    (hm : imageSubobject (Assembly.quotientMap m) = (Subobject.pullback q).obj R) :
    (ProofCover.ofSupport Z m hm).obj.IsModest :=
  inferInstanceAs (perCover.{u, v} (p := p) (kernelPER Z)).IsModest

/-- **Lemma 25.5 (i)**. On modest names, `Q_R = P ×_X R` is presented by a modest assembly with a
mono into the names. -/
theorem ProofCover.exists_supportPresentation [P.IsModest] (q : Assembly.quotientObject P ⟶ X)
    (R : Subobject X) : ∃ (Z : Assembly.{u, max u v} p) (_ : Z.IsModest) (m : Z ⟶ P),
      imageSubobject (Assembly.quotientMap m) = (Subobject.pullback q).obj R := by
  obtain ⟨Z, i, m, hm⟩ := exists_assembly_subobject ((Subobject.pullback q).obj R).arrow
  have : Mono (Assembly.quotientMap m) := by rw [← hm]; infer_instance
  have : Mono m := Assembly.embedding.mono_of_mono_map this
  refine ⟨Z, Assembly.IsModest.of_mono m, m, ?_⟩
  rw [← hm, imageSubobject_iso_comp, imageSubobject_mono, Subobject.mk_arrow]

/-- **Lemma 25.5 (i)**. On modest partitioned names every relation has a modest partitioned
proof cover, its PER support cover. -/
theorem exists_modest_proofCover [Assembly.IsPartitioned P] [P.IsModest]
    (q : Assembly.quotientObject P ⟶ X) (R : Subobject X) :
    ∃ N : ProofCover q R, N.obj.IsModest := by
  obtain ⟨Z, _, m, hm⟩ := ProofCover.exists_supportPresentation q R
  exact ⟨ProofCover.ofSupport Z m hm, inferInstance⟩

end Support

/-! ## The canonical comparison of a proof cover -/

section Comparison

variable {P : Assembly.{u, max u v} p} {X : RealizabilityObject.{u, max u v} p}
  {q : Assembly.quotientObject P ⟶ X}

/-- The canonical comparison `P_R → Q_R` of a proof cover, from the image factorization of its
endpoint. -/
def ProofCover.comparison {R : Subobject X} (N : ProofCover q R) :
    Assembly.quotientObject N.obj ⟶
      ((Subobject.pullback q).obj R : RealizabilityObject.{u, max u v} p) :=
  factorThruImageSubobject (Assembly.quotientMap N.endpoint) ≫
    (Subobject.isoOfEq _ _ N.image_eq).hom

instance {R : Subobject X} (N : ProofCover q R) : IsRegularEpi N.comparison :=
  isRegularEpi_comp _ _

@[reassoc (attr := simp)]
theorem ProofCover.comparison_arrow {R : Subobject X} (N : ProofCover q R) :
    N.comparison ≫ ((Subobject.pullback q).obj R).arrow = Assembly.quotientMap N.endpoint := by
  simp [ProofCover.comparison, Subobject.isoOfEq]

end Comparison

/-! ## (ii)–(iii) Lifts into modest proof covers -/

namespace ChoiceFree

section Lifts

variable {P : Assembly.{u, max u v} p} {X : RealizabilityObject.{u, max u v} p}
  {q : Assembly.quotientObject P ⟶ X}

/-- **Lemma 25.5 (iii)**, lifting into a modest proof cover. A map `a` from a partitioned
assembly to the names whose image lies in `Q_S` lifts to `P_S` over the names, by Lemma 4.6. The
source may carry any tracked parameter. -/
theorem ProofCover.exists_lift {S : Subobject X} (M : ProofCover q S) [M.obj.IsModest]
    {W : Assembly.{u, max u v} p} [Assembly.IsPartitioned W] (a : W ⟶ P)
    (h : imageSubobject (Assembly.quotientMap a) ≤ (Subobject.pullback q).obj S) :
    ∃ t : W ⟶ M.obj, t ≫ M.endpoint = a := by
  obtain ⟨t, ht⟩ := exists_modest_lift M.comparison
    (factorThruImageSubobject (Assembly.quotientMap a) ≫ Subobject.ofLE _ _ h)
  refine ⟨t, Assembly.embedding.map_injective ?_⟩
  change Assembly.quotientMap (t ≫ M.endpoint) = Assembly.quotientMap a
  rw [quotientMap_comp, ← M.comparison_arrow, reassoc_of% ht, Subobject.ofLE_arrow,
    imageSubobject_arrow_comp]

/-- **Lemma 25.5 (iii)** with Corollary 25.4. Into a modest proof cover, `R ≤ S` iff there is a
tracked map `P_R → P_S` over the names; the map is constructed by Lemma 4.6. -/
theorem ProofCover.le_iff [IsRegularEpi q] {R S : Subobject X} (N : ProofCover q R)
    (M : ProofCover q S) [M.obj.IsModest] :
    R ≤ S ↔ ∃ t : N.obj ⟶ M.obj, t ≫ M.endpoint = N.endpoint := by
  constructor
  · intro h
    refine ProofCover.exists_lift M N.endpoint ?_
    rw [N.image_eq]
    exact (Subobject.pullback q).monotone h
  · rintro ⟨t, ht⟩
    have h : (Subobject.pullback q).obj R ≤ (Subobject.pullback q).obj S := by
      rw [← N.image_eq, ← M.image_eq, ← ht, quotientMap_comp]
      exact imageSubobject_comp_le _ _
    rw [← exists_pullback_cover q R, ← exists_pullback_cover q S]
    exact (Subobject.exists q).monotone h

/-- **Corollary 25.4**, the transformation direction, for any proof covers: a tracked map
`P_R → P_S` over the names gives `R ≤ S`. Nothing is lifted. -/
theorem ProofCover.le_of_map [IsRegularEpi q] {R S : Subobject X} (N : ProofCover q R)
    (M : ProofCover q S) (t : N.obj ⟶ M.obj) (ht : t ≫ M.endpoint = N.endpoint) : R ≤ S := by
  have h : (Subobject.pullback q).obj R ≤ (Subobject.pullback q).obj S := by
    rw [← N.image_eq, ← M.image_eq, ← ht, quotientMap_comp]
    exact imageSubobject_comp_le _ _
  rw [← exists_pullback_cover q R, ← exists_pullback_cover q S]
  exact (Subobject.exists q).monotone h

/-- **Lemma 25.5 (iii)**: modest covers of the same relation are compared by tracked maps over
the names in both directions. -/
theorem ProofCover.compare [IsRegularEpi q] {R : Subobject X} (N M : ProofCover q R)
    [N.obj.IsModest] [M.obj.IsModest] :
    (∃ t : N.obj ⟶ M.obj, t ≫ M.endpoint = N.endpoint) ∧
      ∃ t : M.obj ⟶ N.obj, t ≫ N.endpoint = M.endpoint :=
  ⟨(ProofCover.le_iff N M).mp le_rfl, (ProofCover.le_iff M N).mp le_rfl⟩

end Lifts

/-- **Lemma 25.5 (ii)**, equality transport. For a context presented by an assembly cover
`q : P ↠ X`, a modest proof cover admits a tracked equality-transport operation. The transport
domain `T` is partitioned, and the comparison `P_R → Q_R` is a regular epimorphism out of a
modest assembly, so Lemma 4.6 lifts the transport comparison `T → Q_R` through it. -/
theorem ProofCover.transport {P X : Assembly.{u, max u v} p} [Assembly.IsPartitioned P]
    (q : P ⟶ X) [IsRegularEpi (Assembly.quotientMap q)]
    {R : Subobject (Assembly.quotientObject X)}
    (N : ProofCover (Assembly.quotientMap q) R) [N.obj.IsModest] :
    Nonempty (EqualityTransport q N.endpoint) := by
  have hE := isPullback_quotientMap_fiber q q
  have hT := isPullback_quotientMap_fiber N.endpoint (Assembly.fiberFst q q)
  have hR : interpretedRelation (Assembly.quotientMap q) (Assembly.quotientMap N.endpoint) = R := by
    rw [interpretedRelation, ← exists_imageSubobject, N.image_eq, exists_pullback_cover]
  have h₁ : (Subobject.pullback (Assembly.quotientMap q)).obj
      (interpretedRelation (Assembly.quotientMap q) (Assembly.quotientMap N.endpoint)) =
        Subobject.mk (pullback.fst (Assembly.quotientMap q) (interpretedRelation
          (Assembly.quotientMap q) (Assembly.quotientMap N.endpoint)).arrow) := by
    conv_lhs => rw [← Subobject.mk_arrow (interpretedRelation _ _)]
    exact Subobject.pullback_obj_mk (IsPullback.of_hasPullback _ _).flip
  have : IsRegularEpi (coverComparison (Assembly.quotientMap q)
      (Assembly.quotientMap N.endpoint)) := by
    apply isRegularEpi_of_imageSubobject_eq _ (pullback.fst _ _)
    rw [coverComparison, pullback.lift_fst, ← h₁, hR, N.image_eq]
  obtain ⟨m, hm⟩ := exists_modest_lift
    (coverComparison (Assembly.quotientMap q) (Assembly.quotientMap N.endpoint))
    (transportComparison (Assembly.quotientMap q) (Assembly.quotientMap N.endpoint) hE hT)
  have hm' := congrArg (· ≫ pullback.fst _ _) hm
  simp only [Category.assoc, coverComparison, transportComparison, pullback.lift_fst] at hm'
  have key : m ≫ N.endpoint = Assembly.fiberSnd N.endpoint (Assembly.fiberFst q q) ≫
      Assembly.fiberSnd q q :=
    Assembly.embedding.map_injective (by rw [Functor.map_comp, Functor.map_comp]; exact hm')
  exact ⟨⟨m, fun t => congrArg (fun k => k t) key⟩⟩

end ChoiceFree

/-! ## Formulas over modest names -/

/-- A formula over modest names: every context occurring in it is named by a modest assembly,
and every ordinary relation carries a modest proof cover. -/
def Formula.OnModestNames : {Γ : NameContext.{u, v} p} → Formula Γ → Prop
  | Γ, .eq _ _ _ _ _ _ => Γ.names.IsModest
  | Γ, .rel N _ _ _ => Γ.names.IsModest ∧ N.obj.IsModest
  | Γ, .pos _ _ _ _ _ => Γ.names.IsModest
  | Γ, .top => Γ.names.IsModest
  | Γ, .bot => Γ.names.IsModest
  | _, .conj φ ψ => φ.OnModestNames ∧ ψ.OnModestNames
  | _, .disj φ ψ => φ.OnModestNames ∧ ψ.OnModestNames
  | _, .ex _ φ => φ.OnModestNames

/-- **Lemma 25.5 (iii)**, formula induction. Over modest names with modest atomic covers, the
proof object of every formula is modest, in a nondegenerate algebra. -/
theorem Formula.proofCover_isModest [Nontrivial A] :
    {Γ : NameContext.{u, v} p} → (φ : Formula Γ) → φ.OnModestNames → φ.proofCover.obj.IsModest
  | Γ, .eq a b f g hf hg, h => by
    have : Γ.names.IsModest := h
    exact Assembly.IsModest.restrict Γ.names _
  | Γ, .rel N t t' ht, h => by
    have : Γ.names.IsModest := h.1
    have : N.obj.IsModest := h.2
    exact Assembly.IsModest.fiber t' N.endpoint
  | Γ, .pos θ hθ t t' ht, h => by
    have : Γ.names.IsModest := h
    exact Assembly.IsModest.hitAssembly (t' ≫ θ)
  | Γ, .top, h => h
  | Γ, .bot, h => by
    have : Γ.names.IsModest := h
    exact Assembly.IsModest.restrict Γ.names _
  | _, .conj φ ψ, h => by
    have := φ.proofCover_isModest h.1
    have := ψ.proofCover_isModest h.2
    exact Assembly.IsModest.fiber φ.proofCover.endpoint ψ.proofCover.endpoint
  | _, .disj φ ψ, h => by
    have := φ.proofCover_isModest h.1
    have := ψ.proofCover_isModest h.2
    exact Assembly.IsModest.sumAssembly φ.proofCover.obj ψ.proofCover.obj
  | _, .ex _ φ, h => φ.proofCover_isModest h

namespace ChoiceFree

variable [Nontrivial A]

/-- **Lemma 25.5 (iii)** with Corollary 25.4. For a target over modest names, `φ ⊢ ψ` is valid
iff there is a tracked map `P_φ → P_ψ` over the names, constructed by Lemma 4.6. -/
theorem Formula.sequent_valid_iff {Γ : NameContext.{u, v} p} (φ ψ : Formula Γ)
    (hψ : ψ.OnModestNames) :
    φ.interp ≤ ψ.interp ↔ ∃ t : φ.proofCover.obj ⟶ ψ.proofCover.obj,
      t ≫ ψ.proofCover.endpoint = φ.proofCover.endpoint :=
  haveI := ψ.proofCover_isModest hψ
  ProofCover.le_iff φ.proofCover ψ.proofCover

/-- **Lemma 25.5 (iii)**, substitution. Over modest names, the substituted cover of `φ` and any
modest cover of the substituted relation are compared by tracked maps over the names, in both
directions. -/
theorem Formula.substitute_compare {Γ Δ : NameContext.{u, v} p} [Γ.names.IsModest]
    (φ : Formula Δ) (hφ : φ.OnModestNames) (t : Γ.obj ⟶ Δ.obj) (t' : Γ.names ⟶ Δ.names)
    (ht : Assembly.quotientMap t' ≫ Δ.cover = Γ.cover ≫ t)
    (M : ProofCover Γ.cover ((Subobject.pullback t).obj φ.interp)) [M.obj.IsModest] :
    (∃ s : (φ.proofCover.substitute t t' ht).obj ⟶ M.obj,
        s ≫ M.endpoint = (φ.proofCover.substitute t t' ht).endpoint) ∧
      ∃ s : M.obj ⟶ (φ.proofCover.substitute t t' ht).obj,
        s ≫ (φ.proofCover.substitute t t' ht).endpoint = M.endpoint := by
  have := φ.proofCover_isModest hφ
  have : (φ.proofCover.substitute t t' ht).obj.IsModest :=
    Assembly.IsModest.fiber t' φ.proofCover.endpoint
  exact ProofCover.compare _ M

end ChoiceFree

end EffectiveDomainTheory.Relative
