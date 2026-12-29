import EffectiveDomainTheory.Semidecidability.ModestLift
import EffectiveDomainTheory.Foundations.IndexedLogic
import EffectiveTopos.ExactCompletion.Refinements
import EffectiveTopos.Topos.CartesianClosed

/-!
# Witnesses in a modest object (Lemma 35.4)

"Let `C` be a partitioned assembly and `M` a modest assembly. If `R ↪ C × M` projects
epimorphically to `C`, there is a map `m : C → M` with `(id, m)` factoring through `R`."

The proof is the one of the manuscript. A partitioned cover `T ↠ R` has the projections
`v : T → C` and `w : T → M`, and realized totality gives a program `b` which takes the name of `c`
to a name of some `t` with `v(t) = c`.

* `ModestWitness.names` is the partitioned assembly
  `V = {(c, t) | v(t) = c, ε_T(t) = b ε_C(c)}`, and `ModestWitness.base_cover` its cover of `C`.
* Two elements of a fibre have the same `T`-name, hence the same `M`-value by modesty
  (`ModestWitness.existsUnique_value`). The value descends to `m : C → M` (`ModestWitness.value`,
  `ModestWitness.names_value`).
* `Relative.exists_modest_witness` is the lemma, for the relative realizability topos of any
  relative PCA. No realizer and no witness is selected: the choice operator is applied only to a
  uniquely determined value.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v

namespace EffectiveDomainTheory.Relative

open EffectiveTopos EffectiveTopos.Computability EffectiveTopos.Realizability
open EffectiveTopos.RealizabilityObject EffectiveTopos.Partiality
open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory

variable {A : Type u} {p : RelativePCA A}

namespace ModestWitness

variable {T C M : Assembly.{u, v} p} [T.IsPartitioned] [C.IsPartitioned] [M.IsModest]
variable (v : T ⟶ C) (w : T ⟶ M) (b : A)

/-- `V = {(c, t) | v(t) = c, ε_T(t) = b ε_C(c)}`, named by the name of `c`. The name of `t` is
computed from it by `b`. -/
def names : Assembly.{u, v} p where
  Carrier := {ct : C.Carrier × T.Carrier //
    v ct.2 = ct.1 ∧ ∃ a n, C.realizes a ct.1 ∧ n ∈ p.app b a ∧ T.realizes n ct.2}
  realizes a ct := C.realizes a ct.val.1
  inhabited ct := C.inhabited ct.val.1

instance : (names v b).IsPartitioned where
  unique_realizer ct a a' h h' := Assembly.IsPartitioned.unique_realizer ct.val.1 a a' h h'

/-- The projection `V → C`. -/
def base : names v b ⟶ C where
  toFun ct := ct.val.1
  tracked := ⟨p.identity, by permitted, fun a _ h => ⟨a, by simp, h⟩⟩

variable {b}

/-- The projection `V → T`, tracked by `b`. -/
def witness (hb : b ∈ p.permitted) : names v b ⟶ T where
  toFun ct := ct.val.2
  tracked := ⟨b, hb, fun a ct h => by
    obtain ⟨-, a', n, ha', hn, hnt⟩ := ct.property
    obtain rfl := Assembly.IsPartitioned.unique_realizer ct.val.1 a a' h ha'
    exact ⟨n, hn, hnt⟩⟩

variable (hb : b ∈ p.permitted)
variable (hv : ∀ a c, C.realizes a c → ∃ t n, v t = c ∧ n ∈ p.app b a ∧ T.realizes n t)

omit [T.IsPartitioned] [C.IsPartitioned] in
include hv in
/-- The projection onto `C` is a cover, since the name of `c` lifts. -/
theorem base_cover : Assembly.Cover (base v b) :=
  ⟨p.identity, by permitted, fun a c h => by
    obtain ⟨t, n, ht, hn, hnt⟩ := hv a c h
    exact ⟨⟨(c, t), ht, a, n, h, hn, hnt⟩, a, rfl, by simp, h⟩⟩

omit [T.IsPartitioned] in
include hv in
/-- The `M`-value of the elements of `V` over `c` is unique. -/
theorem existsUnique_value (c : C) :
    ∃! m : M, ∃ ct : names v b, ct.val.1 = c ∧ w ct.val.2 = m := by
  obtain ⟨a, ha⟩ := C.inhabited c
  obtain ⟨t, n, ht, hn, hnt⟩ := hv a c ha
  refine ⟨w t, ⟨⟨(c, t), ht, a, n, ha, hn, hnt⟩, rfl, rfl⟩, ?_⟩
  rintro _ ⟨⟨⟨c', t'⟩, ht', a', n', ha', hn', hnt'⟩, hc, rfl⟩
  have hc : c' = c := hc
  subst hc
  obtain rfl := Assembly.IsPartitioned.unique_realizer c' a a' ha ha'
  obtain rfl := Part.mem_unique hn hn'
  obtain ⟨k, -, hk⟩ := w.tracked
  obtain ⟨m, hm, hmt⟩ := hk n t hnt
  obtain ⟨m', hm', hmt'⟩ := hk n t' hnt'
  obtain rfl := Part.mem_unique hm hm'
  exact Assembly.IsModest.eq_of_realizes m _ _ hmt' hmt

/-- **The descended value** `m : C → M`. -/
def value : C ⟶ M where
  toFun c := uniqueChoice (existsUnique_value v w hv c)
  tracked := by
    obtain ⟨k, hkB, hk⟩ := w.tracked
    refine ⟨p.compose k b, by permitted, fun a c ha => ?_⟩
    obtain ⟨t, n, ht, hn, hnt⟩ := hv a c ha
    obtain ⟨m, hm, hmt⟩ := hk n t hnt
    refine ⟨m, by rw [p.app_compose]; exact Part.mem_bind hn hm, ?_⟩
    change M.realizes m (uniqueChoice (existsUnique_value v w hv c))
    rwa [uniqueChoice_eq (existsUnique_value v w hv c)
      ⟨⟨(c, t), ht, a, n, ha, hn, hnt⟩, rfl, rfl⟩]

omit [T.IsPartitioned] in
/-- On `V` the descended value is the value of the witness. -/
theorem names_value : base v b ≫ value v w hb hv = witness v hb ≫ w := by
  refine Assembly.Hom.ext fun ct => ?_
  exact uniqueChoice_eq (existsUnique_value v w hv ct.val.1) ⟨ct, rfl, rfl⟩

omit [T.IsPartitioned] in
theorem witness_base : witness v hb ≫ v = base v b :=
  Assembly.Hom.ext fun ct => ct.property.1

end ModestWitness

/-- Quotient maps compose. -/
private theorem quotientMap_comp {X Y Z : Assembly.{u, max u v} p} (f : X ⟶ Y) (g : Y ⟶ Z) :
    Assembly.quotientMap (f ≫ g) = Assembly.quotientMap f ≫ Assembly.quotientMap g :=
  Assembly.embedding.map_comp f g

open IndexedLogic in
/-- **Lemma 35.4** (witnesses in a modest object). Let `C` be partitioned and `M` modest. If
`R ↪ C × M` projects epimorphically to `C`, there is a map `m : C → M` with `(id, m)` factoring
through `R`. -/
theorem exists_modest_witness {C M : Assembly.{u, max u v} p} [C.IsPartitioned] [M.IsModest]
    (R : Subobject (Assembly.quotientObject C ⊗ Assembly.quotientObject M))
    [IsRegularEpi (R.arrow ≫ fst _ _)] :
    ∃ m : C ⟶ M, R.Factors (lift (𝟙 _) (Assembly.quotientMap m)) := by
  obtain ⟨E⟩ := nonempty_equalityPrograms (R : RealizabilityObject.{u, max u v} p)
  let π := equalityCoverMap (R : RealizabilityObject.{u, max u v} p) E
  have : IsRegularEpi π := isRegularEpi_equalityCoverMap _ E
  obtain ⟨v, hv⟩ := Assembly.embedding_full (π ≫ R.arrow ≫ fst _ _)
  obtain ⟨w, hw⟩ := Assembly.embedding_full (π ≫ R.arrow ≫ snd _ _)
  replace hv : Assembly.quotientMap v = π ≫ R.arrow ≫ fst _ _ := hv
  replace hw : Assembly.quotientMap w = π ≫ R.arrow ≫ snd _ _ := hw
  have : IsRegularEpi (Assembly.quotientMap v) := by rw [hv]; infer_instance
  obtain ⟨b, hb, hcov⟩ := Assembly.cover_of_quotientMap_regularEpi v
  have hcov' : ∀ a c, C.realizes a c →
      ∃ t n, v t = c ∧ n ∈ p.app b a ∧ (equalityCover _ E).realizes n t := hcov
  have : IsRegularEpi (Assembly.quotientMap (ModestWitness.base v b)) := by
    have : IsRegularEpi (ModestWitness.base v b) :=
      Assembly.isRegularEpi_of_cover _ (ModestWitness.base_cover v hcov')
    change IsRegularEpi (Assembly.embedding.map _)
    infer_instance
  refine ⟨ModestWitness.value v w hb hcov', holds_of_cover
    (Assembly.quotientMap (ModestWitness.base v b)) ?_⟩
  have h₁ : Assembly.quotientMap (ModestWitness.base v b) =
      Assembly.quotientMap (ModestWitness.witness v hb) ≫ π ≫ R.arrow ≫ fst _ _ := by
    rw [← hv, ← quotientMap_comp, ModestWitness.witness_base]
  have h₂ : Assembly.quotientMap (ModestWitness.base v b) ≫
      Assembly.quotientMap (ModestWitness.value v w hb hcov') =
      Assembly.quotientMap (ModestWitness.witness v hb) ≫ π ≫ R.arrow ≫ snd _ _ := by
    rw [← hw, ← quotientMap_comp, ← quotientMap_comp, ModestWitness.names_value v w hb hcov']
  rw [comp_lift, Category.comp_id, h₂, h₁, ← comp_lift, ← comp_lift, ← comp_lift, lift_fst_snd,
    Category.comp_id, ← Category.assoc]
  exact Subobject.factors_comp_arrow _

end EffectiveDomainTheory.Relative
