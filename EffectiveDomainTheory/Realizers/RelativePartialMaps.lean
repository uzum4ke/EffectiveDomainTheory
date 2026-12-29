import EffectiveDomainTheory.Realizers.RelativePartialElements
import EffectiveDomainTheory.Realizers.RelativePresentations
import EffectiveDomainTheory.Semidecidability.RelativeDominance
import EffectiveDomainTheory.Semidecidability.Restriction

/-!
# Partial-map adequacy (Theorem 27.1)

An external partial map `X_ρ ⇀ X_τ` (`ExtPartialMap ρ τ`) is a saturated stream `θ` on `P_ρ`
together with a tracker `f ∈ B` that is defined on `Hit(θ)`, has values in `|τ|`, and is
extensional there. Its domain is the hit support of `θ`, whatever else `f` does. Two
representatives are equal (`ExtPartialMap.Equiv`) when their hit supports agree and their
outputs are `τ`-equivalent on that support.

* `PartialPresentation.test_iff`: the elementwise test of a presented partial element on a
  partitioned context. `hom_ext_partitioned`: maps into a classifier are determined by these
  tests.
* `ExtPartialMap.toPartial`: the internal partial map `X_ρ → LΣ X_τ`. Saturation and
  extensionality are exactly descent of the §27.1 presentation along `P_ρ ↠ X_ρ`.
  `pullback_domain`: its domain is the hit support. `toPartial_eq_iff`: equality is support
  equality and `τ`-equivalence of outputs. `toPartial_surjective`: every internal partial map is
  represented, with a tracker that searches for a first hit (`firstHitCode`).
* `ExtPartialMap.id` (constantly true stream, identity tracker), `ExtPartialMap.comp` (the
  guarded stream `γ_a(⟨n, k⟩) = β_(f a)(k)` if `α_a(n) = 1` and `0` otherwise, built from
  `compositeCode`, with value tracker `g ∘ f`), `ExtPartialMap.restrict` (original stream, identity
  on names). `toPartial_id`, `toPartial_comp`, `toPartial_restrict`: they present the unit, the
  Kleisli composition and the restriction of `LΣ`.
* `ExternalPartial`: the category of external partial maps on PERs, with
  `ExternalPartial.restriction` its restriction structure. `ExternalPartial.realize` into `ParΣ(R)`
  (`SigmaPartial`) is full, faithful and preserves restriction (`realize_bar`).
  `realizeModest` onto the modest objects is an equivalence: **Theorem 27.1**.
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
open PartialCombinatoryAlgebra (Term)

variable {A : Type u} {p : RelativePCA A}

/-! ### Tests on partitioned contexts -/

/-- The constantly true stream on `Q`. -/
abbrev trueStreams (Q : Assembly.{u, max u v} p) : Q ⟶ streams.{u, v} p :=
  Assembly.const Q (trueStream p) trueStream_permitted

theorem mem_hit_trueStreams {Q : Assembly.{u, max u v} p} (q : Q) : q ∈ Hit (trueStreams Q) :=
  ⟨0, rfl⟩

/-- The zeroth hit of the constantly true stream. -/
def trueHit (Q : Assembly.{u, max u v} p) : Q ⟶ hitAssembly (trueStreams Q) where
  toFun q := ⟨(q, ULift.up 0), rfl⟩
  tracked := ⟨p.fanout p.identity (p.kApply (numeral p 0)), by permitted, by
    rintro a q ha
    exact ⟨_, by simp [p.app_fanout, p.app_kApply], a, rfl, ha⟩⟩

@[reassoc]
theorem trueHit_proj (Q : Assembly.{u, max u v} p) : trueHit Q ≫ hitProj _ = 𝟙 Q :=
  Assembly.Hom.ext fun _ => rfl

/-- Maps into a partial-map classifier are determined by their tests on partitioned contexts. -/
theorem hom_ext_partitioned {Y X : RealizabilityObject.{u, max u v} p}
    (L : PartialMapClassifier truthRepresentation (sigmaTruth.{u, v} p) Y) {a b : X ⟶ L.obj}
    (h : ∀ (Q : Assembly.{u, max u v} p) [Assembly.IsPartitioned Q]
      (x : Assembly.quotientObject Q ⟶ X) (y : Assembly.quotientObject Q ⟶ Y),
        x ≫ a = y ≫ L.defined ↔ x ≫ b = y ≫ L.defined) : a = b := by
  have key : ∀ {a b : X ⟶ L.obj}, (∀ (Q : Assembly.{u, max u v} p) [Assembly.IsPartitioned Q]
      (x : Assembly.quotientObject Q ⟶ X) (y : Assembly.quotientObject Q ⟶ Y),
        x ≫ a = y ≫ L.defined → x ≫ b = y ≫ L.defined) →
      ∀ {T : RealizabilityObject.{u, max u v} p} (x : T ⟶ X) (y : T ⟶ Y),
        x ≫ a = y ≫ L.defined → x ≫ b = y ≫ L.defined := by
    intro a b h T x y e
    obtain ⟨C⟩ := CoverOf.nonempty T
    have := C.partitioned
    have := C.regularEpi
    apply (cancel_epi C.cover).mp
    rw [← Category.assoc, ← Category.assoc]
    exact h _ _ _ (by rw [Category.assoc, Category.assoc, e])
  exact L.hom_ext fun x y =>
    ⟨key (fun Q _ x y => (h Q x y).mp) x y, key (fun Q _ x y => (h Q x y).mpr) x y⟩

namespace PartialPresentation

variable {τ : PER A} {P Q : Assembly.{u, max u v} p}
variable (L : PartialMapClassifier truthRepresentation (sigmaTruth.{u, v} p)
  (Assembly.quotientObject (perAssembly.{u, v} (p := p) τ)))

/-- The total presentation of a tracked value `w : Q → P_τ`: the constantly true stream. -/
def total (w : Q ⟶ perCover.{u, v} (p := p) τ) : PartialPresentation τ Q where
  stream := trueStreams Q
  value := hitProj _ ≫ w
  extensional h h' hh := by
    change τ.rel (w h.val.1).down.val (w h'.val.1).down.val
    rw [hh]
    exact (w h'.val.1).down.property

/-- A total presentation presents the total map `q ↦ [w q]`. -/
theorem toPartial_total (w : Q ⟶ perCover.{u, v} (p := p) τ) :
    (total w).toPartial L = Assembly.quotientMap (w ≫ perQuotient τ) ≫ L.defined := by
  have hv : (total w).domValue =
      (streamClassifier (total w).stream).arrow ≫ Assembly.quotientMap (w ≫ perQuotient τ) := by
    apply (cancel_epi (total w).domCover).mp
    rw [domCover_domValue, domCover_arrow_assoc, hitValue, ← quotientMap_comp]
    rfl
  have hs : Assembly.quotientMap (trueHit Q) ≫ (total w).domCover ≫
      (streamClassifier (total w).stream).arrow = 𝟙 _ := by
    rw [domCover_arrow, ← quotientMap_comp]
    exact (congrArg Assembly.quotientMap (trueHit_proj Q)).trans (Assembly.embedding.map_id Q)
  apply L.hom_ext
  intro T x y
  rw [toPartial_test]
  constructor
  · rintro ⟨u, rfl, rfl⟩
    rw [hv]
    simp only [Category.assoc]
  · intro e
    have e' : x ≫ Assembly.quotientMap (w ≫ perQuotient τ) = y :=
      (cancel_mono L.defined).mp (by rw [Category.assoc]; exact e)
    refine ⟨x ≫ Assembly.quotientMap (trueHit Q) ≫ (total w).domCover, ?_, ?_⟩
    · rw [Category.assoc, Category.assoc, hs, Category.comp_id]
    · rw [hv, Category.assoc, Category.assoc, ← Category.assoc (total w).domCover,
        ← Category.assoc (Assembly.quotientMap _), hs, Category.id_comp, e']

/-- **The elementwise test.** For a partitioned context `Q`, a parameter `x : Q → P` and a value
`w : Q → P_τ`, the composite `x ; R` is defined with value `w` iff every `x q` is a hit and the
value at each hit over `x q` is `τ`-equivalent to `w q`. -/
theorem test_iff [Assembly.IsPartitioned Q] (R : PartialPresentation τ P) (x : Q ⟶ P)
    (w : Q ⟶ perCover.{u, v} (p := p) τ) :
    Assembly.quotientMap x ≫ R.toPartial L =
        Assembly.quotientMap (w ≫ perQuotient τ) ≫ L.defined ↔
      (∀ q, x q ∈ Hit R.stream) ∧ ∀ (h : hitAssembly R.stream) (q : Q), h.val.1 = x q →
        τ.rel (R.value h).down.val (w q).down.val := by
  rw [← toPartial_reindex, ← toPartial_total, toPartial_eq_iff]
  constructor
  · rintro ⟨hHit, hval⟩
    refine ⟨fun q => ?_, ?_⟩
    · have hq : q ∈ Hit (R.reindex x).stream := hHit ▸ mem_hit_trueStreams q
      exact hq
    · rintro ⟨⟨y, n⟩, hn⟩ q rfl
      exact hval ⟨(q, n), hn⟩ ⟨(q, ULift.up 0), rfl⟩ rfl
  · rintro ⟨hHit, hval⟩
    refine ⟨Set.ext fun q => ⟨fun _ => mem_hit_trueStreams q, fun _ => hHit q⟩, ?_⟩
    rintro ⟨⟨q, n⟩, hn⟩ ⟨⟨q', n'⟩, hn'⟩ rfl
    exact hval ⟨(x q, n), hn⟩ q rfl

end PartialPresentation

/-! ### First-hit evaluation -/

variable (p) in
/-- `λ a. v ⟨a, search (t a)⟩`: the value at the first hit of the stream named by `t a`. -/
def firstHitCode (t w : A) : A :=
  p.abstract (0 : Fin 1) (fun _ => p.k)
    (.app (.atom w) (Term.pair p.toPartialCombinatoryAlgebra (.var 0)
      (.app (.atom (searchCode p)) (.app (.atom t) (.var 0)))))

theorem firstHitCode_mem {t w : A} (ht : t ∈ p.permitted) (hw : w ∈ p.permitted) :
    firstHitCode p t w ∈ p.permitted :=
  RelativePCA.abstract_mem _ (fun _ => p.k_mem)
    ⟨hw, RelativePCA.AtomsIn.pair trivial ⟨searchCode_mem p, ht, trivial⟩⟩

theorem app_firstHitCode {t w a c : A} {s : ℕ → Bool} (hc : c ∈ p.app t a)
    (hs : StreamName p c s) (h : ∃ n, s n = true) :
    p.app (firstHitCode p t w) a = p.app w (p.pair a (numeral p (Nat.find h))) := by
  simp [firstHitCode, p.app_abstract, PartialCombinatoryAlgebra.evaluate,
    Part.eq_some_iff.mpr hc, search_spec p hs h]

/-! ### External partial maps -/

variable (p) in
/-- §27: an external partial map `X_ρ ⇀ X_τ`. It is a saturated stream `θ` on `P_ρ` and a
tracker `f ∈ B`, defined on `Hit(θ)` with values in `|τ|` and extensional there. -/
structure ExtPartialMap (ρ τ : PER A) where
  /-- The domain stream `θ` on `P_ρ`. -/
  stream : perCover.{u, v} (p := p) ρ ⟶ streams.{u, v} p
  saturated : ∀ a a' : perCover.{u, v} (p := p) ρ, ρ.rel a.down.val a'.down.val →
    a ∈ Hit stream → a' ∈ Hit stream
  /-- The value tracker `f`. -/
  tracker : A
  tracker_mem : tracker ∈ p.permitted
  defined : ∀ a ∈ Hit stream, ∃ b ∈ p.app tracker a.down.val, b ∈ τ.support
  extensional : ∀ a a' : perCover.{u, v} (p := p) ρ, a ∈ Hit stream → a' ∈ Hit stream →
    ρ.rel a.down.val a'.down.val →
      ∀ b ∈ p.app tracker a.down.val, ∀ b' ∈ p.app tracker a'.down.val, τ.rel b b'

namespace ExtPartialMap

variable {ρ τ π : PER A}

/-- Equality of representatives: equal hit supports and `τ`-equivalent outputs there. -/
def Equiv (F G : ExtPartialMap p ρ τ) : Prop :=
  Hit F.stream = Hit G.stream ∧ ∀ a ∈ Hit F.stream, ∀ b ∈ p.app F.tracker a.down.val,
    ∀ b' ∈ p.app G.tracker a.down.val, τ.rel b b'

/-- The output at a hit name. -/
def value (F : ExtPartialMap p ρ τ) (a : perCover.{u, v} (p := p) ρ) (ha : a ∈ Hit F.stream) :
    perCover.{u, v} (p := p) τ :=
  ULift.up ⟨(F.defined a ha).choose, (F.defined a ha).choose_spec.2⟩

theorem value_mem (F : ExtPartialMap p ρ τ) (a : perCover.{u, v} (p := p) ρ)
    (ha : a ∈ Hit F.stream) : (F.value a ha).down.val ∈ p.app F.tracker a.down.val :=
  (F.defined a ha).choose_spec.1

theorem value_eq (F : ExtPartialMap p ρ τ) {a : perCover.{u, v} (p := p) ρ}
    (ha : a ∈ Hit F.stream) {b : A} (hb : b ∈ p.app F.tracker a.down.val) :
    (F.value a ha).down.val = b :=
  Part.mem_unique (F.value_mem a ha) hb

theorem value_rel (F : ExtPartialMap p ρ τ) {a a' : perCover.{u, v} (p := p) ρ}
    (ha : a ∈ Hit F.stream) (ha' : a' ∈ Hit F.stream) (h : ρ.rel a.down.val a'.down.val) :
    τ.rel (F.value a ha).down.val (F.value a' ha').down.val :=
  F.extensional a a' ha ha' h _ (F.value_mem a ha) _ (F.value_mem a' ha')

theorem Equiv.refl (F : ExtPartialMap p ρ τ) : F.Equiv F :=
  ⟨rfl, fun a ha _ hb _ hb' => F.extensional a a ha ha a.down.property _ hb _ hb'⟩

theorem Equiv.symm {F G : ExtPartialMap p ρ τ} (h : F.Equiv G) : G.Equiv F :=
  ⟨h.1.symm, fun a ha b hb b' hb' => τ.symm (h.2 a (h.1 ▸ ha) b' hb' b hb)⟩

theorem Equiv.trans {F G H : ExtPartialMap p ρ τ} (h : F.Equiv G) (k : G.Equiv H) :
    F.Equiv H :=
  ⟨h.1.trans k.1, fun a ha b hb b'' hb'' =>
    τ.trans (h.2 a ha b hb _ (G.value_mem a (h.1 ▸ ha)))
      (k.2 a (h.1 ▸ ha) _ (G.value_mem a (h.1 ▸ ha)) b'' hb'')⟩

variable (p ρ τ) in
/-- Representatives modulo `ExtPartialMap.Equiv`. -/
instance setoid : Setoid (ExtPartialMap p ρ τ) where
  r := Equiv
  iseqv := ⟨Equiv.refl, Equiv.symm, Equiv.trans⟩

/-- The presentation over `P_ρ` with value `(a, n) ↦ f a`. -/
def toPresentation (F : ExtPartialMap p ρ τ) :
    PartialPresentation τ (perCover.{u, v} (p := p) ρ) where
  stream := F.stream
  value :=
    { toFun := fun h => F.value h.val.1 ⟨h.val.2.down, h.property⟩
      tracked := ⟨p.compose F.tracker p.first, by have := F.tracker_mem; permitted, by
        rintro _ h ⟨a, rfl, rfl⟩
        refine ⟨_, ?_, rfl⟩
        rw [p.app_compose, p.first_pair, Part.bind_some]
        exact F.value_mem _ _⟩ }
  extensional h h' hh := F.value_rel ⟨h.val.2.down, h.property⟩ ⟨h'.val.2.down, h'.property⟩
    (by rw [hh]; exact h'.val.1.down.property)

theorem rel_of_kernel (z : Assembly.fiber (perQuotient.{u, v} (p := p) ρ) (perQuotient ρ)) :
    ρ.rel z.val.1.down.val z.val.2.down.val :=
  (perQuotient_eq_iff ρ _ _).mp z.property

theorem kernel_condition (ρ : PER A) :
    Assembly.fiberFst (perQuotient.{u, v} (p := p) ρ) (perQuotient ρ) ≫ perQuotient ρ =
      Assembly.fiberSnd (perQuotient ρ) (perQuotient ρ) ≫ perQuotient ρ :=
  Assembly.Hom.ext fun z => z.property

section Classifier

variable (L : PartialMapClassifier truthRepresentation (sigmaTruth.{u, v} p)
  (Assembly.quotientObject (perAssembly.{u, v} (p := p) τ)))

/-- The presented map is constant on the kernel pair of `P_ρ ↠ X_ρ`: saturation and
extensionality are exactly descent. -/
theorem toPresentation_descends (F : ExtPartialMap p ρ τ) :
    Assembly.quotientMap (Assembly.fiberFst (perQuotient ρ) (perQuotient ρ)) ≫
        F.toPresentation.toPartial L =
      Assembly.quotientMap (Assembly.fiberSnd (perQuotient ρ) (perQuotient ρ)) ≫
        F.toPresentation.toPartial L := by
  rw [← PartialPresentation.toPartial_reindex, ← PartialPresentation.toPartial_reindex,
    PartialPresentation.toPartial_eq_iff]
  refine ⟨Set.ext fun z => ⟨F.saturated z.val.1 z.val.2 (rel_of_kernel z),
    F.saturated z.val.2 z.val.1 (ρ.symm (rel_of_kernel z))⟩, ?_⟩
  rintro ⟨⟨z, n⟩, hn⟩ ⟨⟨z', m⟩, hm⟩ rfl
  exact F.value_rel ⟨n.down, hn⟩ ⟨m.down, hm⟩ (rel_of_kernel z)

theorem exists_toPartial (F : ExtPartialMap p ρ τ) :
    ∃ g : Assembly.quotientObject (perAssembly.{u, v} (p := p) ρ) ⟶ L.obj,
      Assembly.quotientMap (perQuotient ρ) ≫ g = F.toPresentation.toPartial L := by
  refine exists_desc_of_regularEpi _ _ fun a b h => ?_
  have sq := isPullback_quotientMap_fiber (perQuotient.{u, v} (p := p) ρ) (perQuotient ρ)
  obtain ⟨k, rfl, rfl⟩ : ∃ k, k ≫ Assembly.quotientMap
      (Assembly.fiberFst (perQuotient ρ) (perQuotient ρ)) = a ∧
      k ≫ Assembly.quotientMap (Assembly.fiberSnd (perQuotient ρ) (perQuotient ρ)) = b :=
    ⟨sq.lift a b h, sq.lift_fst _ _ _, sq.lift_snd _ _ _⟩
  rw [Category.assoc, Category.assoc, F.toPresentation_descends]

/-- The internal partial map `X_ρ → LΣ X_τ` represented by `F`. -/
def toPartial (F : ExtPartialMap p ρ τ) :
    Assembly.quotientObject (perAssembly.{u, v} (p := p) ρ) ⟶ L.obj :=
  (F.exists_toPartial L).choose

@[reassoc]
theorem toPartial_spec (F : ExtPartialMap p ρ τ) :
    Assembly.quotientMap (perQuotient ρ) ≫ F.toPartial L = F.toPresentation.toPartial L :=
  (F.exists_toPartial L).choose_spec

/-- The domain of the represented partial map, pulled back to `P_ρ`, is the hit support of the
stream, whatever else the tracker does. -/
theorem pullback_domain (F : ExtPartialMap p ρ τ) :
    (Subobject.pullback (Assembly.quotientMap (perQuotient ρ))).obj
        ((Subobject.pullback (F.toPartial L)).obj (Subobject.mk L.defined)) =
      streamClassifier F.stream := by
  rw [← Subobject.pullback_comp, toPartial_spec, PartialPresentation.pullback_toPartial]
  rfl

/-- **Theorem 27.1**, equality: two representatives give the same internal partial map iff their
hit supports agree and their outputs are `τ`-equivalent there. -/
theorem toPartial_eq_iff (F G : ExtPartialMap p ρ τ) :
    F.toPartial L = G.toPartial L ↔ F.Equiv G := by
  rw [← cancel_epi (Assembly.quotientMap (perQuotient ρ)), toPartial_spec, toPartial_spec,
    PartialPresentation.toPartial_eq_iff]
  constructor
  · rintro ⟨hHit, hval⟩
    refine ⟨hHit, fun a ha b hb b' hb' => ?_⟩
    have ha' : a ∈ Hit G.stream := hHit ▸ ha
    rw [← F.value_eq ha hb, ← G.value_eq ha' hb']
    exact hval ⟨(a, ULift.up (Nat.find ha)), Nat.find_spec ha⟩
      ⟨(a, ULift.up (Nat.find ha')), Nat.find_spec ha'⟩ rfl
  · rintro ⟨hHit, hval⟩
    refine ⟨hHit, ?_⟩
    rintro ⟨⟨a, n⟩, hn⟩ ⟨⟨a', m⟩, hm⟩ rfl
    exact hval a ⟨n.down, hn⟩ _ (F.value_mem a ⟨n.down, hn⟩) _ (G.value_mem a ⟨m.down, hm⟩)

/-- **Theorem 27.1**, externalization: every internal partial map `X_ρ → LΣ X_τ` is represented.
The tracker searches for a first hit and outputs the lifted value there. -/
theorem toPartial_surjective : Function.Surjective (toPartial (p := p) (ρ := ρ) L) := by
  intro z
  obtain ⟨R, hR⟩ := PartialPresentation.toPartial_surjective L
    (Assembly.quotientMap (perQuotient.{u, v} (p := p) ρ) ≫ z)
  have hker : (R.reindex (Assembly.fiberFst (perQuotient ρ) (perQuotient ρ))).toPartial L =
      (R.reindex (Assembly.fiberSnd (perQuotient ρ) (perQuotient ρ))).toPartial L := by
    rw [PartialPresentation.toPartial_reindex, PartialPresentation.toPartial_reindex, hR,
      ← Category.assoc, ← Category.assoc, ← quotientMap_comp, ← quotientMap_comp,
      kernel_condition]
  obtain ⟨hHit, hval⟩ := (PartialPresentation.toPartial_eq_iff L _ _).mp hker
  have hsat : ∀ a a' : perCover.{u, v} (p := p) ρ, ρ.rel a.down.val a'.down.val →
      a ∈ Hit R.stream → a' ∈ Hit R.stream := by
    intro a a' h ha
    have hz : (⟨(a, a'), (perQuotient_eq_iff ρ a a').mpr h⟩ :
        Assembly.fiber (perQuotient.{u, v} (p := p) ρ) (perQuotient ρ)) ∈
          Hit (R.reindex (Assembly.fiberFst (perQuotient ρ) (perQuotient ρ))).stream := ha
    rw [hHit] at hz
    exact hz
  obtain ⟨t, ht, hts⟩ := stream_family_name R.stream
  obtain ⟨s, hs, hsv⟩ := R.value.tracked
  have happ : ∀ (a : perCover.{u, v} (p := p) ρ) (ha : a ∈ Hit R.stream),
      (R.value ⟨(a, ULift.up (Nat.find ha)), Nat.find_spec ha⟩).down.val ∈
        p.app (firstHitCode p t s) a.down.val := by
    intro a ha
    obtain ⟨c, hc, hcs⟩ := hts a.down.val a rfl
    rw [app_firstHitCode hc hcs ha]
    obtain ⟨b, hb, hbv⟩ := hsv _ ⟨(a, ULift.up (Nat.find ha)), Nat.find_spec ha⟩
      ⟨a.down.val, rfl, rfl⟩
    subst hbv
    exact hb
  let F : ExtPartialMap p ρ τ :=
    { stream := R.stream
      saturated := hsat
      tracker := firstHitCode p t s
      tracker_mem := firstHitCode_mem ht hs
      defined := fun a ha => ⟨_, happ a ha,
        (R.value ⟨(a, ULift.up (Nat.find ha)), Nat.find_spec ha⟩).down.property⟩
      extensional := fun a a' ha ha' h b hb b' hb' => by
        rw [← Part.mem_unique (happ a ha) hb, ← Part.mem_unique (happ a' ha') hb']
        exact hval ⟨(⟨(a, a'), (perQuotient_eq_iff ρ a a').mpr h⟩, ULift.up (Nat.find ha)),
          Nat.find_spec ha⟩ ⟨(⟨(a, a'), (perQuotient_eq_iff ρ a a').mpr h⟩,
            ULift.up (Nat.find ha')), Nat.find_spec ha'⟩ rfl }
  refine ⟨F, ?_⟩
  apply (cancel_epi (Assembly.quotientMap (perQuotient ρ))).mp
  rw [toPartial_spec, ← hR, PartialPresentation.toPartial_eq_iff]
  refine ⟨rfl, ?_⟩
  rintro ⟨⟨a, n⟩, hn⟩ ⟨⟨a', m⟩, hm⟩ rfl
  change τ.rel (F.value a ⟨n.down, hn⟩).down.val _
  rw [F.value_eq ⟨n.down, hn⟩ (happ a ⟨n.down, hn⟩)]
  exact R.extensional _ _ rfl

end Classifier

/-! ### Identity, guarded composition and restriction -/

/-- Apply the tracker of `F` to a tracked family of hits. -/
def applyFamily (F : ExtPartialMap p ρ τ) {Q : Assembly.{u, max u v} p}
    (x : Q ⟶ perCover.{u, v} (p := p) ρ) (hx : ∀ q, x q ∈ Hit F.stream) :
    Q ⟶ perCover.{u, v} (p := p) τ where
  toFun q := F.value (x q) (hx q)
  tracked := by
    obtain ⟨t, ht, htx⟩ := x.tracked
    refine ⟨p.compose F.tracker t, by have := F.tracker_mem; permitted, fun r q hr => ?_⟩
    obtain ⟨c, hc, rfl⟩ := htx r q hr
    exact ⟨_, by rw [p.app_compose]; exact Part.mem_bind_iff.mpr ⟨_, hc, F.value_mem _ _⟩, rfl⟩

variable (ρ) in
/-- The identity: the constantly true stream and the identity tracker. -/
protected def id : ExtPartialMap p ρ ρ where
  stream := trueStreams _
  saturated _ a' _ _ := mem_hit_trueStreams a'
  tracker := p.identity
  tracker_mem := RelativePCA.identity_mem
  defined a _ := ⟨a.down.val, by simp [p.app_identity], a.down.property⟩
  extensional a a' _ _ h b hb b' hb' := by
    rw [p.app_identity, Part.mem_some_iff] at hb hb'
    rw [hb, hb']
    exact h

/-- The restriction: the original stream and the identity on names. -/
def restrict (F : ExtPartialMap p ρ τ) : ExtPartialMap p ρ ρ where
  stream := F.stream
  saturated := F.saturated
  tracker := p.identity
  tracker_mem := RelativePCA.identity_mem
  defined a _ := ⟨a.down.val, by simp [p.app_identity], a.down.property⟩
  extensional a a' _ _ h b hb b' hb' := by
    rw [p.app_identity, Part.mem_some_iff] at hb hb'
    rw [hb, hb']
    exact h

/-- The guarded composite stream `γ_a(⟨n, k⟩) = β_(f a)(k)` if `α_a(n) = 1`, and `0`
otherwise. The second stream is only consulted after a hit of the first. -/
def compStreamFun (F : ExtPartialMap p ρ τ) (G : ExtPartialMap p τ π)
    (a : perCover.{u, v} (p := p) ρ) (k : ℕ) : Bool :=
  if hi : streamBits p (F.stream a) (Programs.diag k).1 = true then
    streamBits p (G.stream (F.value a ⟨_, hi⟩)) (Programs.diag k).2
  else false

/-- The guarded composite is tracked by `compositeCode` of Theorem 4.15. -/
theorem exists_compStream (F : ExtPartialMap p ρ τ) (G : ExtPartialMap p τ π) :
    ∃ γ : perCover.{u, v} (p := p) ρ ⟶ streams.{u, v} p,
      ∀ a, streamBits p (γ a) = compStreamFun F G a := by
  obtain ⟨tα, htα, hα⟩ := stream_family_name F.stream
  obtain ⟨tβ, htβ, hβ⟩ := stream_family_name G.stream
  have spec (a : perCover.{u, v} (p := p) ρ) :
      StreamName p (compositeAt p tα (p.compose F.tracker p.first) tβ a.down.val)
        (compStreamFun F G a) := by
    obtain ⟨cα, hcα, hcαs⟩ := hα a.down.val a rfl
    intro k
    by_cases hi : streamBits p (F.stream a) (Programs.diag k).1 = true
    · obtain ⟨e, he, hes⟩ := hβ _ (F.value a ⟨_, hi⟩) rfl
      rw [app_compositeAt_true p k (Part.eq_some_iff.mpr hcα) (by rw [hcαs, hi])
        (by rw [p.app_compose, p.first_pair, Part.bind_some]
            exact Part.eq_some_iff.mpr (F.value_mem a ⟨_, hi⟩))
        (Part.eq_some_iff.mpr he), hes]
      simp only [compStreamFun, hi, ↓reduceDIte]
    · have hf : streamBits p (F.stream a) (Programs.diag k).1 = false := by simpa using hi
      rw [app_compositeAt_false p k (Part.eq_some_iff.mpr hcα) (by rw [hcαs, hf])]
      simp only [compStreamFun, hf, Bool.false_eq_true, ↓reduceDIte]
  have hf := F.tracker_mem
  exact ⟨{ toFun := fun a => mkStream (compStreamFun F G a) ⟨_, spec a⟩
           tracked := ⟨compositeCode p tα (p.compose F.tracker p.first) tβ,
             compositeCode_mem p htα (by permitted) htβ, by
               rintro _ a rfl
               exact ⟨_, by rw [app_compositeCode]; exact Part.mem_some _,
                 (streams_realizes_iff _ _).mpr (spec a)⟩⟩ }, fun _ => rfl⟩

/-- The guarded composite stream. -/
def compStream (F : ExtPartialMap p ρ τ) (G : ExtPartialMap p τ π) :
    perCover.{u, v} (p := p) ρ ⟶ streams.{u, v} p :=
  (exists_compStream F G).choose

theorem compStream_bits (F : ExtPartialMap p ρ τ) (G : ExtPartialMap p τ π)
    (a : perCover.{u, v} (p := p) ρ) : streamBits p (compStream F G a) = compStreamFun F G a :=
  (exists_compStream F G).choose_spec a

/-- The support of the guarded composite is the sequential domain. -/
theorem mem_hit_compStream {F : ExtPartialMap p ρ τ} {G : ExtPartialMap p τ π}
    {a : perCover.{u, v} (p := p) ρ} :
    a ∈ Hit (compStream F G) ↔ ∃ ha : a ∈ Hit F.stream, F.value a ha ∈ Hit G.stream := by
  constructor
  · rintro ⟨k, hk⟩
    rw [compStream_bits] at hk
    by_cases hi : streamBits p (F.stream a) (Programs.diag k).1 = true
    · simp only [compStreamFun, hi, ↓reduceDIte] at hk
      exact ⟨⟨_, hi⟩, _, hk⟩
    · simp [compStreamFun, hi] at hk
  · rintro ⟨⟨i, hi⟩, j, hj⟩
    obtain ⟨k, hk⟩ := diag_surjective (i, j)
    refine ⟨k, ?_⟩
    rw [compStream_bits]
    have hi' : streamBits p (F.stream a) (Programs.diag k).1 = true := by rw [hk]; exact hi
    simp only [compStreamFun, hi', ↓reduceDIte]
    change streamBits p (G.stream (F.value a ⟨i, hi⟩)) (Programs.diag k).2 = true
    rw [hk]
    exact hj

theorem comp_value_mem (F : ExtPartialMap p ρ τ) (G : ExtPartialMap p τ π)
    {a : perCover.{u, v} (p := p) ρ} (ha : a ∈ Hit F.stream)
    (hb : F.value a ha ∈ Hit G.stream) :
    (G.value (F.value a ha) hb).down.val ∈ p.app (p.compose G.tracker F.tracker) a.down.val := by
  rw [p.app_compose]
  exact Part.mem_bind_iff.mpr ⟨_, F.value_mem a ha, G.value_mem _ hb⟩

/-- Composition: the guarded composite stream and the value tracker `g ∘ f`. -/
def comp (F : ExtPartialMap p ρ τ) (G : ExtPartialMap p τ π) : ExtPartialMap p ρ π where
  stream := compStream F G
  saturated a a' h ha := by
    obtain ⟨ha₁, ha₂⟩ := mem_hit_compStream.mp ha
    have ha₁' := F.saturated a a' h ha₁
    exact mem_hit_compStream.mpr ⟨ha₁', G.saturated _ _ (F.value_rel ha₁ ha₁' h) ha₂⟩
  tracker := p.compose G.tracker F.tracker
  tracker_mem := by have := F.tracker_mem; have := G.tracker_mem; permitted
  defined a ha := by
    obtain ⟨ha₁, ha₂⟩ := mem_hit_compStream.mp ha
    exact ⟨_, comp_value_mem F G ha₁ ha₂, (G.value _ ha₂).down.property⟩
  extensional a a' ha ha' h b hb b' hb' := by
    obtain ⟨ha₁, ha₂⟩ := mem_hit_compStream.mp ha
    obtain ⟨ha₁', ha₂'⟩ := mem_hit_compStream.mp ha'
    rw [← Part.mem_unique (comp_value_mem F G ha₁ ha₂) hb,
      ← Part.mem_unique (comp_value_mem F G ha₁' ha₂') hb']
    exact G.value_rel ha₂ ha₂' (F.value_rel ha₁ ha₁' h)

theorem comp_value (F : ExtPartialMap p ρ τ) (G : ExtPartialMap p τ π)
    {a : perCover.{u, v} (p := p) ρ} (ha : a ∈ Hit (F.comp G).stream) (ha₁ : a ∈ Hit F.stream)
    (ha₂ : F.value a ha₁ ∈ Hit G.stream) :
    ((F.comp G).value a ha).down.val = (G.value (F.value a ha₁) ha₂).down.val :=
  (F.comp G).value_eq ha (comp_value_mem F G ha₁ ha₂)

/-- The first hit over a parameter. -/
abbrev firstHit {X : Assembly.{u, max u v} p} (θ : X ⟶ streams.{u, v} p) {x : X}
    (hx : x ∈ Hit θ) : hitAssembly θ :=
  ⟨(x, ULift.up (Nat.find hx)), Nat.find_spec hx⟩

section Classifiers

variable (L : ∀ Y : RealizabilityObject.{u, max u v} p,
  PartialMapClassifier truthRepresentation (sigmaTruth.{u, v} p) Y)

/-- Lifts of maps out of partitioned contexts into `X_τ`. -/
theorem exists_perLift {Q : Assembly.{u, max u v} p} [Assembly.IsPartitioned Q]
    (y : Assembly.quotientObject Q ⟶ Assembly.quotientObject (perAssembly.{u, v} (p := p) τ)) :
    ∃ w : Q ⟶ perCover.{u, v} (p := p) τ, Assembly.quotientMap (w ≫ perQuotient τ) = y := by
  obtain ⟨y₀, hy₀⟩ := exists_lift_of_partitioned (Assembly.quotientMap (perQuotient τ)) y
  obtain ⟨w, rfl⟩ := Assembly.embedding_full y₀
  exact ⟨w, by rw [quotientMap_comp, hy₀]⟩

/-- **Theorem 27.1**, unit: the identity presents the unit of `LΣ`. -/
theorem toPartial_id : (ExtPartialMap.id ρ).toPartial (L _) = (L _).defined := by
  apply (cancel_epi (Assembly.quotientMap (perQuotient ρ))).mp
  rw [toPartial_spec]
  have e : (ExtPartialMap.id ρ).toPresentation.toPartial (L _) =
      (PartialPresentation.total (𝟙 (perCover.{u, v} (p := p) ρ))).toPartial (L _) := by
    rw [PartialPresentation.toPartial_eq_iff]
    refine ⟨rfl, ?_⟩
    rintro ⟨⟨a, n⟩, hn⟩ ⟨⟨a', m⟩, hm⟩ rfl
    change ρ.rel ((ExtPartialMap.id ρ).value a ⟨n.down, hn⟩).down.val a.down.val
    rw [(ExtPartialMap.id ρ).value_eq _ (show a.down.val ∈ p.app p.identity a.down.val by
      simp [p.app_identity])]
    exact a.down.property
  rw [e, PartialPresentation.toPartial_total, Category.id_comp]

/-- **Theorem 27.1**, composition: the guarded composite presents Kleisli composition. -/
theorem toPartial_comp (F : ExtPartialMap p ρ τ) (G : ExtPartialMap p τ π) :
    (F.comp G).toPartial (L _) =
      F.toPartial (L _) ≫ PartialMapClassifier.bind (rosoliniDominance (p := p)) L
        (G.toPartial (L _)) := by
  apply (cancel_epi (Assembly.quotientMap (perQuotient ρ))).mp
  rw [toPartial_spec, toPartial_spec_assoc]
  apply hom_ext_partitioned
  intro Q _ x y
  obtain ⟨x', rfl⟩ := Assembly.embedding_full x
  obtain ⟨w, rfl⟩ := exists_perLift y
  rw [PartialPresentation.test_iff, ← Category.assoc, PartialMapClassifier.bind_value]
  constructor
  · rintro ⟨hHit, hval⟩
    have hα (q : Q) : x' q ∈ Hit F.stream := (mem_hit_compStream.mp (hHit q)).1
    have hβ (q : Q) : F.value (x' q) (hα q) ∈ Hit G.stream := (mem_hit_compStream.mp (hHit q)).2
    refine ⟨Assembly.quotientMap (F.applyFamily x' hα ≫ perQuotient τ), ?_, ?_⟩
    · refine (PartialPresentation.test_iff (L _) F.toPresentation x' (F.applyFamily x' hα)).mpr
        ⟨hα, ?_⟩
      rintro ⟨⟨a, n⟩, hn⟩ q rfl
      exact (F.value (x' q) (hα q)).down.property
    · rw [quotientMap_comp, Category.assoc, toPartial_spec, PartialPresentation.test_iff]
      refine ⟨hβ, ?_⟩
      rintro ⟨⟨b, n⟩, hn⟩ q rfl
      have key := hval (firstHit _ (hHit q)) q rfl
      change π.rel ((F.comp G).value (x' q) (hHit q)).down.val _ at key
      rw [comp_value F G (hHit q) (hα q) (hβ q)] at key
      exact key
  · rintro ⟨y₁, h₁, h₂⟩
    obtain ⟨w₁, rfl⟩ := exists_perLift y₁
    obtain ⟨hα, hval₁⟩ := (PartialPresentation.test_iff (L _) F.toPresentation x' w₁).mp h₁
    rw [quotientMap_comp, Category.assoc, toPartial_spec, PartialPresentation.test_iff] at h₂
    obtain ⟨hβ, hval₂⟩ := h₂
    have hrel (q : Q) : τ.rel (F.value (x' q) (hα q)).down.val (w₁ q).down.val :=
      hval₁ (firstHit _ (hα q)) q rfl
    have hβ' (q : Q) : F.value (x' q) (hα q) ∈ Hit G.stream :=
      G.saturated _ _ (τ.symm (hrel q)) (hβ q)
    have hγ (q : Q) : x' q ∈ Hit (F.comp G).stream := mem_hit_compStream.mpr ⟨hα q, hβ' q⟩
    refine ⟨hγ, ?_⟩
    rintro ⟨⟨a, n⟩, hn⟩ q rfl
    change π.rel ((F.comp G).value (x' q) ⟨n.down, hn⟩).down.val _
    rw [comp_value F G _ (hα q) (hβ' q)]
    exact π.trans (G.value_rel (hβ' q) (hβ q) (hrel q)) (hval₂ (firstHit _ (hβ q)) q rfl)

/-- **Theorem 27.1**, restriction: the restriction presents the restriction to the domain. -/
theorem toPartial_restrict (F : ExtPartialMap p ρ τ) :
    F.restrict.toPartial (L _) = PartialMapClassifier.restrictToDomain L (F.toPartial (L _)) := by
  apply (cancel_epi (Assembly.quotientMap (perQuotient ρ))).mp
  rw [toPartial_spec]
  apply hom_ext_partitioned
  intro Q _ x y
  obtain ⟨x', rfl⟩ := Assembly.embedding_full x
  obtain ⟨w, rfl⟩ := exists_perLift y
  rw [PartialPresentation.test_iff, ← Category.assoc, PartialMapClassifier.restrict_value,
    ← quotientMap_comp]
  have hres (a : perCover.{u, v} (p := p) ρ) (ha : a ∈ Hit F.stream) :
      (F.restrict.value a ha).down.val = a.down.val :=
    F.restrict.value_eq ha (show a.down.val ∈ p.app p.identity a.down.val by
      simp [p.app_identity])
  constructor
  · rintro ⟨hα, hval⟩
    refine ⟨congrArg Assembly.quotientMap (Assembly.Hom.ext fun q => ?_), ?_⟩
    · have key := hval (firstHit _ (hα q)) q rfl
      change ρ.rel (F.restrict.value (x' q) (hα q)).down.val _ at key
      rw [hres] at key
      exact (perQuotient_eq_iff ρ _ _).mpr key
    · refine ⟨Assembly.quotientMap (F.applyFamily x' hα ≫ perQuotient τ), ?_⟩
      rw [quotientMap_comp, Category.assoc, toPartial_spec, PartialPresentation.test_iff]
      refine ⟨hα, ?_⟩
      rintro ⟨⟨a, n⟩, hn⟩ q rfl
      exact (F.value (x' q) (hα q)).down.property
  · rintro ⟨heq, z, hz⟩
    obtain ⟨w₁, rfl⟩ := exists_perLift z
    rw [quotientMap_comp, Category.assoc, toPartial_spec, PartialPresentation.test_iff] at hz
    refine ⟨hz.1, ?_⟩
    rintro ⟨⟨a, n⟩, hn⟩ q rfl
    change ρ.rel (F.restrict.value (x' q) ⟨n.down, hn⟩).down.val _
    rw [hres]
    exact (perQuotient_eq_iff ρ _ _).mp
      (congrArg (fun k => Assembly.Hom.toFun k q) (Assembly.embedding.map_injective heq))

end Classifiers

end ExtPartialMap

/-! ### The restriction category of external partial maps -/

/-- The `Σ`-partial-map classifiers of `RT(B, A)`. -/
abbrev sigmaLift (Y : RealizabilityObject.{u, max u v} p) :
    PartialMapClassifier truthRepresentation (sigmaTruth.{u, v} p) Y :=
  PartialSingleton.classifier rosoliniDominance Y

variable (p) in
/-- `ParΣ(R)`: the Kleisli category of the lifting monad, whose arrows are the `Σ`-classified
partial maps (Proposition 5.2). -/
abbrev SigmaPartial :=
  PartialMapClassifier.PartialCategory (rosoliniDominance.{u, v} (p := p)) sigmaLift

theorem sigmaPartial_comp_of {X Y Z : SigmaPartial.{u, v} p} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).of = f.of ≫ PartialMapClassifier.bind rosoliniDominance sigmaLift g.of := by
  change f.of ≫ PartialMapClassifier.bind rosoliniDominance sigmaLift
    (g.of ≫ (sigmaLift _).defined) ≫ PartialMapClassifier.bind rosoliniDominance sigmaLift (𝟙 _) = _
  rw [PartialMapClassifier.bind_assoc, Category.assoc, PartialMapClassifier.unit_bind,
    Category.comp_id]

/-- The objects of the category of external partial maps: PERs on `A`. -/
structure ExternalPartial (p : RelativePCA A) : Type (max u v) where
  /-- The underlying PER. -/
  per : PER A

namespace ExtPartialMap

variable {ρ τ π : PER A}

theorem equiv_iff (F G : ExtPartialMap p ρ τ) :
    F.Equiv G ↔ F.toPartial (sigmaLift _) = G.toPartial (sigmaLift _) :=
  (toPartial_eq_iff _ F G).symm

theorem comp_equiv {F F' : ExtPartialMap p ρ τ} {G G' : ExtPartialMap p τ π}
    (hF : F.Equiv F') (hG : G.Equiv G') : (F.comp G).Equiv (F'.comp G') := by
  rw [equiv_iff] at hF hG ⊢
  rw [toPartial_comp, toPartial_comp, hF, hG]

theorem restrict_equiv {F G : ExtPartialMap p ρ τ} (h : F.Equiv G) :
    F.restrict.Equiv G.restrict := by
  rw [equiv_iff] at h ⊢
  rw [toPartial_restrict, toPartial_restrict, h]

end ExtPartialMap

namespace ExternalPartial

open ExtPartialMap

instance : Category.{max u v} (ExternalPartial.{u, v} p) where
  Hom X Y := Quotient (ExtPartialMap.setoid.{u, v} p X.per Y.per)
  id X := ⟦ExtPartialMap.id X.per⟧
  comp f g := Quotient.map₂ ExtPartialMap.comp (fun _ _ hF _ _ hG => comp_equiv hF hG) f g
  id_comp f := Quotient.inductionOn f fun F => Quotient.sound (by
    change (ExtPartialMap.comp (ExtPartialMap.id _) F).Equiv F
    rw [equiv_iff, toPartial_comp, toPartial_id, PartialMapClassifier.unit_bind])
  comp_id f := Quotient.inductionOn f fun F => Quotient.sound (by
    change (F.comp (ExtPartialMap.id _)).Equiv F
    rw [equiv_iff, toPartial_comp, toPartial_id, PartialMapClassifier.bind_unit,
      Category.comp_id])
  assoc f g h := Quotient.inductionOn₃ f g h fun F G H => Quotient.sound (by
    change ((F.comp G).comp H).Equiv (F.comp (G.comp H))
    rw [equiv_iff, toPartial_comp, toPartial_comp, toPartial_comp, toPartial_comp,
      Category.assoc, PartialMapClassifier.bind_assoc])

theorem mk_comp {X Y Z : ExternalPartial.{u, v} p} (F : ExtPartialMap p X.per Y.per)
    (G : ExtPartialMap p Y.per Z.per) :
    (⟦F⟧ ≫ ⟦G⟧ : X ⟶ Z) = ⟦F.comp G⟧ := rfl

theorem mk_id (X : ExternalPartial.{u, v} p) : (𝟙 X : X ⟶ X) = ⟦ExtPartialMap.id X.per⟧ := rfl

/-- The restriction `f̄`: the original stream and the identity on names. -/
def bar {X Y : ExternalPartial.{u, v} p} (f : X ⟶ Y) : X ⟶ X :=
  Quotient.map ExtPartialMap.restrict (fun _ _ h => restrict_equiv h) f


/-- **Theorem 27.1**: internalization, `X_ρ` on objects and the represented `Σ`-partial map on
arrows. -/
def realize : ExternalPartial.{u, v} p ⥤ SigmaPartial.{u, v} p where
  obj X := Kleisli.mk _ (Assembly.quotientObject (perAssembly.{u, v} (p := p) X.per))
  map {X Y} f := Quotient.lift
    (fun F : ExtPartialMap p X.per Y.per => Kleisli.Hom.mk (F.toPartial (sigmaLift _)))
    (fun F G h => Kleisli.hom_ext ((equiv_iff F G).mp h)) f
  map_id X := Kleisli.hom_ext (toPartial_id sigmaLift)
  map_comp f g := Quotient.inductionOn₂ f g fun F G => Kleisli.hom_ext (by
    rw [sigmaPartial_comp_of]
    exact toPartial_comp sigmaLift F G)

theorem realize_map_mk {X Y : ExternalPartial.{u, v} p} (F : ExtPartialMap p X.per Y.per) :
    (realize.map ⟦F⟧).of = F.toPartial (sigmaLift _) := rfl

instance : (realize (p := p)).Faithful where
  map_injective {X Y} f g h := by
    induction f using Quotient.inductionOn
    induction g using Quotient.inductionOn
    exact Quotient.sound ((equiv_iff _ _).mpr (congrArg Kleisli.Hom.of h))

instance : (realize (p := p)).Full where
  map_surjective {X Y} φ := by
    obtain ⟨F, hF⟩ := toPartial_surjective (sigmaLift _) φ.of
    exact ⟨⟦F⟧, Kleisli.hom_ext hF⟩

/-- **Theorem 27.1**, restriction: internalization sends `f̄` to the restriction of `ParΣ(R)`. -/
theorem realize_bar {X Y : ExternalPartial.{u, v} p} (f : X ⟶ Y) :
    realize.map (bar f) =
      (PartialMapClassifier.restriction rosoliniDominance sigmaLift).bar (realize.map f) := by
  induction f using Quotient.inductionOn with
  | h F => exact Kleisli.hom_ext (toPartial_restrict sigmaLift F)

/-- **Theorem 27.1**: external partial maps form a restriction category. -/
def restriction : Restriction (ExternalPartial.{u, v} p) where
  bar := bar
  defined f := realize.map_injective (by
    rw [Functor.map_comp, realize_bar]
    exact (PartialMapClassifier.restriction _ _).defined _)
  commute f g := realize.map_injective (by
    rw [Functor.map_comp, Functor.map_comp, realize_bar, realize_bar]
    exact (PartialMapClassifier.restriction _ _).commute _ _)
  restrict f g := realize.map_injective (by
    rw [realize_bar, Functor.map_comp, Functor.map_comp, realize_bar, realize_bar]
    exact (PartialMapClassifier.restriction _ _).restrict _ _)
  compose f g := realize.map_injective (by
    rw [Functor.map_comp, Functor.map_comp, realize_bar, realize_bar, Functor.map_comp]
    exact (PartialMapClassifier.restriction _ _).compose _ _)

variable (p) in
/-- The modest objects of `ParΣ(R)`. -/
abbrev modestObjects : ObjectProperty (SigmaPartial.{u, v} p) := fun X => IsModestObject X.of

/-- Internalization lands in the modest objects. -/
abbrev realizeModest : ExternalPartial.{u, v} p ⥤ (modestObjects.{u, v} p).FullSubcategory :=
  ObjectProperty.lift _ realize fun X => ⟨perAssembly X.per, inferInstance, ⟨Iso.refl _⟩⟩

instance : (realizeModest (p := p)).EssSurj where
  mem_essImage Y := by
    obtain ⟨X, hX, ⟨e⟩⟩ := Y.property
    have := hX
    refine ⟨⟨kernelPER X⟩, ⟨ObjectProperty.isoMk _ ((Kleisli.Adjunction.toKleisli _).mapIso
      ((Assembly.embedding.mapIso (modest_iso_perAssembly X)).symm ≪≫ e))⟩⟩

/-- **Theorem 27.1** (partial-map adequacy): external partial maps are equivalent to the full
subcategory of `ParΣ(R)` on modest objects. -/
instance isEquivalence_realizeModest : (realizeModest (p := p)).IsEquivalence where

end ExternalPartial

end EffectiveDomainTheory.Relative
