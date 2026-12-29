import EffectiveDomainTheory.Realizers.RelativePartialElements
import EffectiveDomainTheory.Realizers.ProjectiveExtraction
import EffectiveDomainTheory.Semidecidability.ModestLift
import EffectiveDomainTheory.Semidecidability.RelativeDominance

/-!
# The object of partial elements of a modest object is modest (§27.1)

Let `τ` be a partial equivalence relation on names, `X_τ` the modest object it presents, and `L` a
classifier of `Σ`-partial maps into `X_τ`.

* `Relative.liftPER τ`: a name is a pair of an index `e` of a binary stream and an index `f` of a
  value on its hits. Two names are related when the supports of the streams agree and the outputs
  are `τ`-related on all pairs of hits. It is a partial equivalence relation, since a hit on either
  outer stream supplies a hit on the middle one in the transitivity check.
* `Relative.liftEvaluation τ`: evaluation on valid pairs, a map onto `L X_τ`. It is a regular
  epimorphism (`Relative.liftEvaluation_isRegularEpi`), since every family over a partitioned `P`
  lifts by abstracting the parameter name into both indices (`Relative.exists_liftName`).
* `Relative.liftEvaluation_eq_iff`: over a partitioned parameter object two evaluations agree
  exactly when the names are related, so the related pairs form the kernel pair.
* `Relative.liftPERIso`, `Relative.partialElements_modest`: **`L X_τ` is the modest object presented
  by `liftPER τ`.**
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v

namespace EffectiveDomainTheory.Relative

open EffectiveTopos EffectiveTopos.Computability EffectiveTopos.Realizability
open EffectiveTopos.RealizabilityObject EffectiveTopos.Partiality
open CategoryTheory CategoryTheory.Limits
open Programs

variable {A : Type u} {p : RelativePCA A} (τ : PER A)

variable (p) in
/-- The data of a name of a partial element: `c` is the pair of an index of the stream `b` and an
index `f` of the values. -/
def LiftName (c : A) (b : ℕ → Bool) (f : A) : Prop := ∃ e, c = p.pair e f ∧ StreamName p e b

section PER

variable [Nontrivial A]

theorem LiftName.unique {c f f' : A} {b b' : ℕ → Bool} (h : LiftName p c b f)
    (h' : LiftName p c b' f') : b = b' ∧ f = f' := by
  obtain ⟨e, rfl, he⟩ := h
  obtain ⟨e', hc, he'⟩ := h'
  have h₁ : e = e' := Part.some_injective
    ((p.first_pair e f).symm.trans ((congrArg (p.app p.first) hc).trans (p.first_pair e' f')))
  have h₂ : f = f' := Part.some_injective
    ((p.second_pair e f).symm.trans ((congrArg (p.app p.second) hc).trans (p.second_pair e' f')))
  subst h₁
  refine ⟨funext fun n => bit_injective (p := p) ?_, h₂⟩
  exact Part.some_injective ((he n).symm.trans (he' n))

variable (p) in
/-- **The partial equivalence relation of `L X_τ`.** The supports of the two streams agree, and the
outputs are `τ`-related on all pairs of hits. -/
def liftPER : PER A where
  rel c c' := ∃ b f b' f', LiftName p c b f ∧ LiftName p c' b' f' ∧
    ((∃ n, b n = true) ↔ ∃ n, b' n = true) ∧
    ∀ n m, b n = true → b' m = true →
      ∃ x y, x ∈ p.app f (numeral p n) ∧ y ∈ p.app f' (numeral p m) ∧ τ.rel x y
  symm := by
    rintro c c' ⟨b, f, b', f', hc, hc', hs, h⟩
    refine ⟨b', f', b, f, hc', hc, hs.symm, fun n m hn hm => ?_⟩
    obtain ⟨x, y, hx, hy, hxy⟩ := h m n hm hn
    exact ⟨y, x, hy, hx, τ.symm hxy⟩
  trans := by
    rintro c c' c'' ⟨b, f, b', f', hc, hc', hs, h⟩ ⟨b₁, f₁, b₂, f₂, hc₁, hc₂, hs', h'⟩
    obtain ⟨rfl, rfl⟩ := hc'.unique hc₁
    refine ⟨b, f, b₂, f₂, hc, hc₂, hs.trans hs', fun n m hn hm => ?_⟩
    obtain ⟨k, hk⟩ := hs.mp ⟨n, hn⟩
    obtain ⟨x, y, hx, hy, hxy⟩ := h n k hn hk
    obtain ⟨y', z, hy', hz, hyz⟩ := h' k m hk hm
    rw [Part.mem_unique hy' hy] at hyz
    exact ⟨x, z, hx, hz, τ.trans hxy hyz⟩

end PER

/-! ## Evaluation on valid pairs -/

section Evaluation

variable [Nontrivial A]

/-- The data of a valid name. -/
theorem exists_liftName (c : perCover.{u, v} (p := p) (liftPER p τ)) :
    ∃ d : (ℕ → Bool) × A, LiftName p c.down.val d.1 d.2 ∧ ∀ n m, d.1 n = true → d.1 m = true →
      ∃ x y, x ∈ p.app d.2 (numeral p n) ∧ y ∈ p.app d.2 (numeral p m) ∧ τ.rel x y := by
  obtain ⟨b, f, b', f', hc, hc', -, h⟩ := c.down.property
  obtain ⟨rfl, rfl⟩ := hc.unique hc'
  exact ⟨(b, f), hc, h⟩

/-- The bits of the stream of a valid name. -/
def liftBits (c : perCover.{u, v} (p := p) (liftPER p τ)) : ℕ → Bool :=
  (exists_liftName τ c).choose.1

/-- The index of the values of a valid name. -/
def liftIndex (c : perCover.{u, v} (p := p) (liftPER p τ)) : A := (exists_liftName τ c).choose.2

theorem liftName_spec (c : perCover.{u, v} (p := p) (liftPER p τ)) :
    LiftName p c.down.val (liftBits τ c) (liftIndex τ c) := (exists_liftName τ c).choose_spec.1

theorem liftIndex_spec (c : perCover.{u, v} (p := p) (liftPER p τ)) {n m : ℕ}
    (hn : liftBits τ c n = true) (hm : liftBits τ c m = true) :
    ∃ x y, x ∈ p.app (liftIndex τ c) (numeral p n) ∧ y ∈ p.app (liftIndex τ c) (numeral p m) ∧
      τ.rel x y :=
  (exists_liftName τ c).choose_spec.2 n m hn hm

/-- The domain stream over the valid names. -/
def liftStream : perCover.{u, v} (p := p) (liftPER p τ) ⟶ streams.{u, v} p where
  toFun c := mkStream (liftBits τ c) ((liftName_spec τ c).imp fun _ h => h.2)
  tracked := by
    refine ⟨p.first, by permitted, fun a c ha => ?_⟩
    obtain ⟨e, he, hs⟩ := liftName_spec τ c
    refine ⟨e, ?_, (streams_realizes_iff _ _).mpr hs⟩
    rw [show a = c.down.val from ha, he, p.first_pair]
    exact Part.mem_some _

theorem streamBits_liftStream (c : perCover.{u, v} (p := p) (liftPER p τ)) :
    streamBits p (liftStream τ c) = liftBits τ c := rfl

/-- The value of a valid name at a hit. -/
theorem exists_hitValue (h : hitAssembly (liftStream.{u, v} (p := p) τ)) :
    ∃ x, x ∈ p.app (liftIndex τ h.val.1) (numeral p h.val.2.down) ∧ x ∈ τ.support := by
  obtain ⟨x, y, hx, hy, hxy⟩ := liftIndex_spec τ h.val.1 h.property h.property
  exact ⟨x, hx, τ.left_mem hxy⟩

/-- `(c, n) ↦ f · n`, for the index `f` of the values in `c`. -/
def liftValue : hitAssembly (liftStream.{u, v} (p := p) τ) ⟶ perCover.{u, v} (p := p) τ where
  toFun h := ULift.up ⟨(exists_hitValue τ h).choose, (exists_hitValue τ h).choose_spec.2⟩
  tracked := by
    let code := p.abstract (0 : Fin 1) (fun _ => p.k)
      (.app (.app (.atom p.second) (.app (.atom p.first) (.var 0)))
        (.app (.atom p.second) (.var 0)))
    have key (e f n : A) : p.app code (p.pair (p.pair e f) n) = p.app f n := by
      simp [code, p.app_abstract, PartialCombinatoryAlgebra.evaluate]
    have hf : p.first ∈ p.permitted := by permitted
    have hs : p.second ∈ p.permitted := by permitted
    refine ⟨code, RelativePCA.abstract_mem _ (fun _ => p.k_mem)
      ⟨⟨hs, hf, trivial⟩, hs, trivial⟩, ?_⟩
    rintro _ h ⟨a, rfl, ha⟩
    obtain ⟨e, he, -⟩ := liftName_spec τ h.val.1
    refine ⟨_, ?_, rfl⟩
    rw [show a = h.val.1.down.val from ha, he, key]
    exact (exists_hitValue τ h).choose_spec.1

theorem liftValue_mem (c : perCover.{u, v} (p := p) (liftPER p τ)) (n : ULift.{max u v} ℕ)
    (h : streamBits p (liftStream τ c) n.down = true) :
    (liftValue τ ⟨(c, n), h⟩).down.val ∈ p.app (liftIndex τ c) (numeral p n.down) :=
  (exists_hitValue τ ⟨(c, n), h⟩).choose_spec.1

/-- The tautological presentation over the valid names. -/
def liftPresentation : PartialPresentation τ (perCover.{u, v} (p := p) (liftPER p τ)) where
  stream := liftStream τ
  value := liftValue τ
  extensional h h' hh := by
    obtain ⟨x, y, hx, hy, hxy⟩ := liftIndex_spec τ h.val.1 h.property (hh ▸ h'.property)
    have h₁ := (exists_hitValue τ h).choose_spec.1
    have h₂ := (exists_hitValue τ h').choose_spec.1
    have hy' : y ∈ p.app (liftIndex τ h'.val.1) (numeral p h'.val.2.down) := by
      rw [← hh]
      exact hy
    have e₁ := Part.mem_unique hx h₁
    have e₂ := Part.mem_unique hy' h₂
    rw [e₁, e₂] at hxy
    exact hxy

/-- **Every family over a partitioned `P` lifts to valid names**, by abstracting the parameter name
into both indices. -/
theorem exists_liftReindex {P : Assembly.{u, max u v} p} [P.IsPartitioned]
    (R : PartialPresentation τ P) :
    ∃ g : P ⟶ perCover.{u, v} (p := p) (liftPER p τ),
      (∀ x, liftBits τ (g x) = streamBits p (R.stream x)) ∧
      ∀ x n (h : streamBits p (R.stream x) n = true),
        (R.value ⟨(x, ULift.up n), h⟩).down.val ∈ p.app (liftIndex τ (g x)) (numeral p n) := by
  obtain ⟨t, ht, htR⟩ := stream_family_name R.stream
  obtain ⟨r, hr, hrR⟩ := R.value.tracked
  have hval (a : A) (x : P) (ha : P.realizes a x) (n : ℕ)
      (h : streamBits p (R.stream x) n = true) :
      (R.value ⟨(x, ULift.up n), h⟩).down.val ∈ p.app (p.curryPairAt r a) (numeral p n) := by
    obtain ⟨c, hc, hcv⟩ := hrR (p.pair a (numeral p n)) ⟨(x, ULift.up n), h⟩ ⟨a, rfl, ha⟩
    rw [p.app_curryPairAt, show (R.value ⟨(x, ULift.up n), h⟩).down.val = c from hcv.symm]
    exact hc
  have hname (x : P) : ∃ c : perCover.{u, v} (p := p) (liftPER p τ), ∃ a e, P.realizes a x ∧
      e ∈ p.app t a ∧ StreamName p e (streamBits p (R.stream x)) ∧
        c.down.val = p.pair e (p.curryPairAt r a) := by
    obtain ⟨a, ha⟩ := P.inhabited x
    obtain ⟨e, he, hs⟩ := htR a x ha
    have hn : LiftName p (p.pair e (p.curryPairAt r a)) (streamBits p (R.stream x))
      (p.curryPairAt r a) := ⟨e, rfl, hs⟩
    refine ⟨ULift.up ⟨p.pair e (p.curryPairAt r a), _, _, _, _, hn, hn, Iff.rfl,
      fun n m hn hm => ⟨_, _, hval a x ha n hn, hval a x ha m hm, R.extensional _ _ rfl⟩⟩,
      a, e, ha, he, hs, rfl⟩
  choose g a e ha he hs hg using hname
  have hspec (x : P) : liftBits τ (g x) = streamBits p (R.stream x) ∧
      liftIndex τ (g x) = p.curryPairAt r (a x) :=
    (liftName_spec τ (g x)).unique ⟨e x, hg x, hs x⟩
  refine ⟨⟨g, p.fanout t (p.curryPair r), by permitted, fun b x hb => ?_⟩, fun x => (hspec x).1,
    fun x n h => ?_⟩
  · obtain rfl := Assembly.IsPartitioned.unique_realizer x _ _ hb (ha x)
    refine ⟨p.pair (e x) (p.curryPairAt r (a x)), ?_, (hg x).symm⟩
    rw [p.app_fanout, p.app_curryPair]
    exact Part.mem_bind (he x) (Part.mem_map _ (Part.mem_some _))
  · change _ ∈ p.app (liftIndex τ (g x)) _
    rw [(hspec x).2]
    exact hval _ x (ha x) n h

variable (L : PartialMapClassifier truthRepresentation (sigmaTruth.{u, v} p)
  (Assembly.quotientObject (perAssembly.{u, v} (p := p) τ)))

/-- **Evaluation on valid pairs.** -/
def liftEvaluation : Assembly.quotientObject (perCover.{u, v} (p := p) (liftPER p τ)) ⟶ L.obj :=
  (liftPresentation τ).toPartial L

/-- Every map from a partitioned object to `L X_τ` factors through the evaluation. -/
theorem exists_liftEvaluation {P : Assembly.{u, max u v} p} [P.IsPartitioned]
    (a : Assembly.quotientObject P ⟶ L.obj) :
    ∃ g : P ⟶ perCover.{u, v} (p := p) (liftPER p τ),
      Assembly.quotientMap g ≫ liftEvaluation τ L = a := by
  obtain ⟨R, rfl⟩ := PartialPresentation.toPartial_surjective L a
  obtain ⟨g, hg, hv⟩ := exists_liftReindex τ R
  refine ⟨g, ?_⟩
  rw [liftEvaluation, ← PartialPresentation.toPartial_reindex,
    PartialPresentation.toPartial_eq_iff]
  have hb (x : P) : streamBits p (((liftPresentation τ).reindex g).stream x) =
      streamBits p (R.stream x) := hg x
  refine ⟨Set.ext fun x => exists_congr fun n => by rw [hb], fun h h' hh => ?_⟩
  obtain ⟨⟨x, n⟩, hn⟩ := h
  have hn' : streamBits p (R.stream x) n.down = true := (congrFun (hb x) n.down).symm.trans hn
  have h₁ := liftValue_mem τ (g x) n hn
  have h₂ := hv x n.down hn'
  have h₃ : (((liftPresentation τ).reindex g).value ⟨(x, n), hn⟩).down.val =
      (R.value ⟨(x, n), hn'⟩).down.val := Part.mem_unique h₁ h₂
  rw [h₃]
  exact R.extensional _ _ hh

/-- **Evaluation is a regular epimorphism.** -/
theorem liftEvaluation_isRegularEpi : IsRegularEpi (liftEvaluation τ L) := by
  obtain ⟨W⟩ := RealizabilityObject.exists_partitionedPresentation L.obj
  obtain ⟨g, hg⟩ := exists_liftEvaluation τ L W.quotient
  have : IsRegularEpi (Assembly.quotientMap g ≫ liftEvaluation τ L) := by
    rw [hg]
    infer_instance
  exact isRegularEpi_of_comp (Assembly.quotientMap g) _

/-- **Two evaluations over a partitioned parameter object agree exactly when the names are
related.** -/
theorem liftEvaluation_eq_iff {P : Assembly.{u, max u v} p} [P.IsPartitioned]
    (g h : P ⟶ perCover.{u, v} (p := p) (liftPER p τ)) :
    Assembly.quotientMap g ≫ liftEvaluation τ L = Assembly.quotientMap h ≫ liftEvaluation τ L ↔
      ∀ x, (liftPER p τ).rel (g x).down.val (h x).down.val := by
  rw [liftEvaluation, ← PartialPresentation.toPartial_reindex,
    ← PartialPresentation.toPartial_reindex, PartialPresentation.toPartial_eq_iff]
  constructor
  · rintro ⟨hs, hv⟩ x
    refine ⟨_, _, _, _, liftName_spec τ (g x), liftName_spec τ (h x), Set.ext_iff.mp hs x,
      fun n m hn hm => ⟨_, _, liftValue_mem τ (g x) (ULift.up n) hn,
        liftValue_mem τ (h x) (ULift.up m) hm, hv ⟨(x, ULift.up n), hn⟩ ⟨(x, ULift.up m), hm⟩ rfl⟩⟩
  · intro hr
    have key (x : P) : ((∃ n, liftBits τ (g x) n = true) ↔ ∃ n, liftBits τ (h x) n = true) ∧
        ∀ n m, liftBits τ (g x) n = true → liftBits τ (h x) m = true →
          ∃ y z, y ∈ p.app (liftIndex τ (g x)) (numeral p n) ∧
            z ∈ p.app (liftIndex τ (h x)) (numeral p m) ∧ τ.rel y z := by
      obtain ⟨b, f, b', f', hc, hc', hs, hv⟩ := hr x
      obtain ⟨rfl, rfl⟩ := hc.unique (liftName_spec τ (g x))
      obtain ⟨rfl, rfl⟩ := hc'.unique (liftName_spec τ (h x))
      exact ⟨hs, hv⟩
    refine ⟨Set.ext fun x => (key x).1, ?_⟩
    rintro ⟨⟨x, n⟩, hn⟩ ⟨⟨x', m⟩, hm⟩ hh
    obtain rfl : x = x' := hh
    obtain ⟨y, z, hy, hz, hyz⟩ := (key x).2 n.down m.down hn hm
    have h₁ := Part.mem_unique hy (liftValue_mem τ (g x) n hn)
    have h₂ := Part.mem_unique hz (liftValue_mem τ (h x) m hm)
    rw [h₁, h₂] at hyz
    exact hyz

/-! ## The modest object -/

/-- The comparison of the object presented by `liftPER τ` with `L X_τ`. -/
theorem exists_liftComparison :
    ∃ f : Assembly.quotientObject (perAssembly.{u, v} (p := p) (liftPER p τ)) ⟶ L.obj,
      Assembly.quotientMap (perQuotient (liftPER p τ)) ≫ f = liftEvaluation τ L ∧ IsIso f := by
  have rel_iff {P : Assembly.{u, max u v} p} [P.IsPartitioned]
      (g h : P ⟶ perCover.{u, v} (p := p) (liftPER p τ)) :
      Assembly.quotientMap g ≫ Assembly.quotientMap (perQuotient (liftPER p τ)) =
        Assembly.quotientMap h ≫ Assembly.quotientMap (perQuotient (liftPER p τ)) ↔
      Assembly.quotientMap g ≫ liftEvaluation τ L =
        Assembly.quotientMap h ≫ liftEvaluation τ L := by
    rw [liftEvaluation_eq_iff, ← quotientMap_comp, ← quotientMap_comp]
    constructor
    · intro e x
      exact (perQuotient_eq_iff _ _ _).mp
        (congrArg (fun k => Assembly.Hom.toFun k x) (Assembly.embedding.map_injective e))
    · intro e
      exact congrArg _ (Assembly.Hom.ext fun x => (perQuotient_eq_iff _ _ _).mpr (e x))
  obtain ⟨f, hf⟩ := exists_desc_of_regularEpi
    (Assembly.quotientMap (perQuotient.{u, v} (p := p) (liftPER p τ))) (liftEvaluation τ L)
    (fun {K} a b hab => by
      obtain ⟨W⟩ := RealizabilityObject.exists_partitionedPresentation K
      obtain ⟨a₀, ha₀⟩ := Assembly.embedding.map_surjective (W.quotient ≫ a)
      obtain ⟨b₀, hb₀⟩ := Assembly.embedding.map_surjective (W.quotient ≫ b)
      have ha₁ : Assembly.quotientMap a₀ = W.quotient ≫ a := ha₀
      have hb₁ : Assembly.quotientMap b₀ = W.quotient ≫ b := hb₀
      have k := (rel_iff a₀ b₀).mp (by rw [ha₁, hb₁, Category.assoc, Category.assoc, hab])
      rw [ha₁, hb₁, Category.assoc, Category.assoc] at k
      exact (cancel_epi W.quotient).mp k)
  refine ⟨f, hf, ?_⟩
  have he : IsRegularEpi f := by
    have : IsRegularEpi (Assembly.quotientMap (perQuotient (liftPER p τ)) ≫ f) := by
      rw [hf]
      exact liftEvaluation_isRegularEpi τ L
    exact isRegularEpi_of_comp (Assembly.quotientMap (perQuotient (liftPER p τ))) f
  have hm : Mono f := ⟨fun {K} a b hab => by
    obtain ⟨W⟩ := RealizabilityObject.exists_partitionedPresentation K
    obtain ⟨a₀, ha₀⟩ := exists_modest_lift
      (Assembly.quotientMap (perQuotient.{u, v} (p := p) (liftPER p τ))) (W.quotient ≫ a)
    obtain ⟨b₀, hb₀⟩ := exists_modest_lift
      (Assembly.quotientMap (perQuotient.{u, v} (p := p) (liftPER p τ))) (W.quotient ≫ b)
    have k := (rel_iff a₀ b₀).mpr (by
      rw [← hf, ← Category.assoc, ha₀, ← Category.assoc, hb₀, Category.assoc, Category.assoc, hab])
    rw [ha₀, hb₀] at k
    exact (cancel_epi W.quotient).mp k⟩
  exact isIso_of_mono_of_strongEpi f

/-- **`L X_τ` is presented by `liftPER τ`.** -/
def liftPERIso :
    Assembly.quotientObject (perAssembly.{u, v} (p := p) (liftPER p τ)) ≅ L.obj :=
  have := (exists_liftComparison τ L).choose_spec.2
  asIso (exists_liftComparison τ L).choose

/-- The isomorphism is evaluation on the valid names. -/
theorem perQuotient_liftPERIso :
    Assembly.quotientMap (perQuotient (liftPER p τ)) ≫ (liftPERIso τ L).hom = liftEvaluation τ L :=
  (exists_liftComparison τ L).choose_spec.1

/-- **`L X_τ` is modest.** -/
theorem partialElements_modest : IsModestObject L.obj :=
  ⟨perAssembly.{u, v} (liftPER p τ), inferInstance, ⟨liftPERIso τ L⟩⟩

end Evaluation

end EffectiveDomainTheory.Relative
