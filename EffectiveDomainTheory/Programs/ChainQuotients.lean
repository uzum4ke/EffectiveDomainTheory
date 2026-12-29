import EffectiveDomainTheory.Programs.TreeInterpretation
import EffectiveTopos.Topos.CartesianClosed

/-!
# Quotients by chains of tracked steps (proof of Proposition 40.3)

Proposition 40.3: "It also gives a monad on families in `Eff`, agreeing on the presented trees."
Its proof constructs the trees of a family in `Eff` by the same clauses as on presented carriers.
A family in `RT(B, A)` is presented by names, and two names of trees present the same tree when a
chain of tracked steps joins them. This module supplies that quotient for any tracked step
relation on a named carrier.

* `Steps p X`: tracked steps on a named carrier `X`. A step `k` goes from `l k` to `r k`, and `sw`
  reverses a step.
* `Steps.Linked x ch y`: the chain `ch` of steps joins `x` to `y`. Chains compose by concatenation
  (`linked_append`) and reverse by reversal and `sw` (`linked_reverse`).
* `Steps.chainAssembly`: the joined pairs, realized by the names of the pair and of a joining chain.
  With reflexivity by the empty chain, symmetry by reversal and transitivity by concatenation, it
  is an internal equivalence relation of assemblies (`Steps.equivalence`), with its quotient in
  `RT(B, A)` and the projection `proj : Names(X) → X/~`, a regular epimorphism.
* `Steps.condition`: the projection does not distinguish the two ends of a step.
* `Steps.desc`, `Steps.proj_desc`: **the quotient is the coequalizer of the steps**. An arrow that
  does not distinguish the two ends of a step descends. The realizer runs back along a joining
  chain, one step at a time, with the code supplied by the hypothesis (`Steps.saturated`).
* `Steps.descIn`, `Steps.whisker_descIn`, `Steps.descIn_ext`: the same in a context `Γ ⊗ -`,
  through the exponential.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v

namespace EffectiveDomainTheory.Relative

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open EffectiveTopos EffectiveTopos.Computability EffectiveTopos.Realizability
open EffectiveTopos.RealizabilityObject
open Programs

variable {A : Type u} {p : RelativePCA A}

/-- List reversal is tracked. -/
theorem tracked_reverse {Y : Type*} [Named p Y] : Tracked p (fun l : List Y => l.reverse) := by
  have hc : Tracked p (fun w : (Unit × Y) × List Y => w.2 ++ [w.1.2]) :=
    Tracked.append.comp ((Tracked.cons (Tracked.snd.comp Tracked.fst) tracked_nil).pair
      Tracked.snd)
  have h := Tracked.listRec (F := fun z : Unit × List Y => z.2.reverse) (z := fun _ => [])
    (c := fun w => w.2 ++ [w.1.2]) (d := fun w => w.1) tracked_nil hc Tracked.fst
    (fun _ => rfl) fun _ a l => List.reverse_cons
  exact h.comp ((Tracked.const (y := ()) p.k_mem).pair Tracked.id)

/-- Mapping a tracked function over a list is tracked. -/
theorem tracked_listMap {Y Z : Type*} [Named p Y] [Named p Z] {f : Y → Z} (hf : Tracked p f) :
    Tracked p (fun l : List Y => l.map f) :=
  (Tracked.listMap (f := fun z : Unit × Y => f z.2) (hf.comp Tracked.snd)).comp
    ((Tracked.const (y := ()) p.k_mem).pair Tracked.id)

variable (p) in
/-- **Tracked steps** on a named carrier: a step `k` goes from `l k` to `r k`, and `sw` reverses
it. -/
structure Steps (X : Type (max u v)) [Named p X] where
  /-- The steps. -/
  K : Type (max u v)
  namedK : Named p K
  /-- The start of a step. -/
  l : K → X
  /-- The end of a step. -/
  r : K → X
  /-- The reversed step. -/
  sw : K → K
  l_tracked : Tracked p l
  r_tracked : Tracked p r
  sw_tracked : Tracked p sw
  l_sw : ∀ k, l (sw k) = r k
  r_sw : ∀ k, r (sw k) = l k

attribute [instance] Steps.namedK

namespace Steps

variable {X : Type (max u v)} [Named p X] (S : Steps.{u, v} p X)

/-- The chain `ch` of steps joins `x` to `y`. -/
def Linked : X → List S.K → X → Prop
  | x, [], y => x = y
  | x, k :: ch, y => S.l k = x ∧ Linked (S.r k) ch y

theorem linked_append {ch ch' : List S.K} :
    ∀ {x y z : X}, S.Linked x ch y → S.Linked y ch' z → S.Linked x (ch ++ ch') z := by
  induction ch with
  | nil =>
    intro x y z h h'
    change x = y at h
    subst h
    exact h'
  | cons k ch ih =>
    intro x y z h h'
    exact ⟨h.1, ih h.2 h'⟩

theorem linked_reverse {ch : List S.K} :
    ∀ {x y : X}, S.Linked x ch y → S.Linked y (ch.map S.sw).reverse x := by
  induction ch with
  | nil =>
    intro x y h
    change x = y at h
    subst h
    exact rfl
  | cons k ch ih =>
    intro x y h
    rw [List.map_cons, List.reverse_cons]
    exact S.linked_append (ih h.2) ⟨S.l_sw k, (S.r_sw k).trans h.1⟩

/-! ### The assembly of joined pairs -/

/-- The pairs joined by a chain, realized by the names of the pair and of a joining chain. -/
def chainAssembly : Assembly.{u, max u v} p where
  Carrier := {xy : X × X // ∃ ch, S.Linked xy.1 ch xy.2}
  realizes a w := ∃ ch, S.Linked w.val.1 ch w.val.2 ∧ a = name p (w.val, ch)
  inhabited w := by
    obtain ⟨ch, h⟩ := w.property
    exact ⟨_, ch, h, rfl⟩

/-- A map out of the joined pairs, computed from a pair and a joining chain. -/
def chainOut {Z : Type (max u v)} [Named p Z] (f : S.chainAssembly → Z)
    (F : (X × X) × List S.K → Z) (hF : Tracked p F)
    (h : ∀ (w : S.chainAssembly) ch, S.Linked w.val.1 ch w.val.2 → F (w.val, ch) = f w) :
    S.chainAssembly ⟶ assemblyOf p Z where
  toFun := f
  tracked := by
    obtain ⟨t, ht, e⟩ := hF
    refine ⟨t, ht, ?_⟩
    rintro a w ⟨ch, hch, rfl⟩
    refine ⟨name p (F (w.val, ch)), ?_, ?_⟩
    · rw [e]; exact Part.mem_some _
    · change name p (F (w.val, ch)) = name p (f w)
      rw [h w ch hch]

/-- A map into the joined pairs, computed with a joining chain. -/
def chainIn {Z : Type (max u v)} [Named p Z] (f : Z → S.chainAssembly)
    (F : Z → (X × X) × List S.K) (hF : Tracked p F)
    (h : ∀ z, (F z).1 = (f z).val ∧ S.Linked (f z).val.1 (F z).2 (f z).val.2) :
    assemblyOf p Z ⟶ S.chainAssembly where
  toFun := f
  tracked := by
    obtain ⟨t, ht, e⟩ := hF
    refine ⟨t, ht, ?_⟩
    rintro a z rfl
    refine ⟨name p (F z), by rw [e]; exact Part.mem_some _, (F z).2, (h z).2, ?_⟩
    rw [← (h z).1]

/-- The start of a joined pair. -/
def chainLeft : S.chainAssembly ⟶ assemblyOf p X :=
  S.chainOut (fun w => w.val.1) (fun z => z.1.1) (Tracked.fst.comp Tracked.fst) fun _ _ _ => rfl

/-- The end of a joined pair. -/
def chainRight : S.chainAssembly ⟶ assemblyOf p X :=
  S.chainOut (fun w => w.val.2) (fun z => z.1.2) (Tracked.snd.comp Tracked.fst) fun _ _ _ => rfl

/-- Reflexivity: the empty chain. -/
def chainRefl : assemblyOf p X ⟶ S.chainAssembly :=
  S.chainIn (fun x => ⟨(x, x), [], rfl⟩) (fun x => ((x, x), []))
    ((Tracked.id.pair Tracked.id).pair tracked_nil) fun _ => ⟨rfl, rfl⟩

/-- Symmetry: the reversed chain of reversed steps. -/
def chainSymm : S.chainAssembly ⟶ S.chainAssembly where
  toFun w := ⟨(w.val.2, w.val.1), by
    obtain ⟨ch, h⟩ := w.property
    exact ⟨_, S.linked_reverse h⟩⟩
  tracked := by
    have hF : Tracked p (fun z : (X × X) × List S.K =>
        ((z.1.2, z.1.1), (z.2.map S.sw).reverse)) :=
      ((Tracked.snd.comp Tracked.fst).pair (Tracked.fst.comp Tracked.fst)).pair
        (tracked_reverse.comp ((tracked_listMap S.sw_tracked).comp Tracked.snd))
    obtain ⟨t, ht, e⟩ := hF
    refine ⟨t, ht, ?_⟩
    rintro a w ⟨ch, hch, rfl⟩
    exact ⟨_, by rw [e]; exact Part.mem_some _, _, S.linked_reverse hch, rfl⟩

/-- Transitivity: the concatenated chain. -/
def chainTrans : Assembly.fiber S.chainRight S.chainLeft ⟶ S.chainAssembly where
  toFun x := ⟨(x.val.1.val.1, x.val.2.val.2), by
    obtain ⟨ch, h⟩ := x.val.1.property
    obtain ⟨ch', h'⟩ := x.val.2.property
    have e : x.val.1.val.2 = x.val.2.val.1 := x.property
    rw [e] at h
    exact ⟨_, S.linked_append h h'⟩⟩
  tracked := by
    have hF : Tracked p (fun z : ((X × X) × List S.K) × ((X × X) × List S.K) =>
        ((z.1.1.1, z.2.1.2), z.1.2 ++ z.2.2)) :=
      (((Tracked.fst.comp Tracked.fst).comp Tracked.fst).pair
        ((Tracked.snd.comp Tracked.fst).comp Tracked.snd)).pair
          (Tracked.append.comp ((Tracked.snd.comp Tracked.snd).pair
            (Tracked.snd.comp Tracked.fst)))
    obtain ⟨t, ht, e⟩ := hF
    refine ⟨t, ht, ?_⟩
    rintro _ x ⟨a₁, a₂, rfl, ⟨ch, hch, rfl⟩, ⟨ch', hch', rfl⟩⟩
    have e' : x.val.1.val.2 = x.val.2.val.1 := x.property
    rw [e'] at hch
    exact ⟨_, by rw [show p.pair (name p (x.val.1.val, ch)) (name p (x.val.2.val, ch')) =
      name p ((x.val.1.val, ch), (x.val.2.val, ch')) from rfl, e]; exact Part.mem_some _,
      _, S.linked_append hch hch', rfl⟩

/-- **The joined pairs form an internal equivalence relation of assemblies.** -/
def laws : EquivalenceRelation S.chainLeft S.chainRight where
  right_cancellation _ _ _ h₁ h₂ := Assembly.Hom.ext fun y => Subtype.ext
    (Prod.ext (congrArg (fun k => k y) h₁) (congrArg (fun k => k y) h₂))
  r := S.chainRefl
  reflexivity₁ := Assembly.Hom.ext fun _ => rfl
  reflexivity₂ := Assembly.Hom.ext fun _ => rfl
  s := S.chainSymm
  symmetry₁ := Assembly.Hom.ext fun _ => rfl
  symmetry₂ := Assembly.Hom.ext fun _ => rfl
  c := PullbackCone.mk (Assembly.fiberFst S.chainRight S.chainLeft)
    (Assembly.fiberSnd S.chainRight S.chainLeft) (Assembly.fiber_condition _ _)
  isLimit := Assembly.fiberIsLimit _ _
  t := S.chainTrans
  transitivity₁ := Assembly.Hom.ext fun _ => rfl
  transitivity₂ := Assembly.Hom.ext fun _ => rfl

/-- The internal equivalence relation of the chains. -/
def equivalence : Assembly.InternalEquivalence (assemblyOf p X) :=
  ⟨S.chainAssembly, S.chainLeft, S.chainRight, S.laws⟩

/-- **The quotient by the chains of steps.** -/
abbrev quotient : RealizabilityObject.{u, max u v} p := S.equivalence.quotient

/-- The projection onto the quotient. -/
def proj : Names.{u, v} p X ⟶ S.quotient := S.equivalence.projection

instance : IsRegularEpi S.proj :=
  inferInstanceAs (IsRegularEpi S.equivalence.projection)

instance : Epi S.proj := inferInstance

/-- A single step joins its two ends. -/
def stepHom : assemblyOf p S.K ⟶ S.chainAssembly :=
  S.chainIn (fun k => ⟨(S.l k, S.r k), [k], rfl, rfl⟩) (fun k => ((S.l k, S.r k), [k]))
    ((S.l_tracked.pair S.r_tracked).pair (Tracked.cons Tracked.id tracked_nil))
    fun _ => ⟨rfl, rfl, rfl⟩

/-- **The projection does not distinguish the two ends of a step.** -/
theorem condition : mapNames.{u, v} S.l S.l_tracked ≫ S.proj =
    mapNames.{u, v} S.r S.r_tracked ≫ S.proj := by
  have e₁ : mapNames.{u, v} S.l S.l_tracked =
      Assembly.quotientMap S.stepHom ≫ Assembly.quotientMap S.chainLeft := by
    rw [← quotientMap_comp]
    rfl
  have e₂ : mapNames.{u, v} S.r S.r_tracked =
      Assembly.quotientMap S.stepHom ≫ Assembly.quotientMap S.chainRight := by
    rw [← quotientMap_comp]
    rfl
  rw [e₁, e₂, Category.assoc, Category.assoc]
  exact congrArg (Assembly.quotientMap S.stepHom ≫ ·) S.equivalence.condition

/-- **An arrow that does not distinguish the two ends of a step respects the chains.** The
realizer runs back along a joining chain, one step at a time, with the code supplied by the
hypothesis. -/
theorem saturated {Z : RealizabilityObject.{u, max u v} p} (f : Names.{u, v} p X ⟶ Z)
    (hf : mapNames.{u, v} S.l S.l_tracked ≫ f = mapNames.{u, v} S.r S.r_tracked ≫ f) :
    S.equivalence.relation.comp f.relation = f.relation := by
  apply le_antisymm
  · rcases f with ⟨F, hL, hR, hT, hS⟩
    induction F using Quotient.inductionOn with | _ Pf => ?_
    have he := congrArg RealizabilityObject.Hom.relation hf
    obtain ⟨ρ, hρ, hρs⟩ := (Quotient.eq.mp he).2
    -- one step back: from a value at the end of a step to a value at its start
    have hstep : ∀ (k : S.K) (z : Z.Carrier) (c : A), Pf c (S.r k, z) →
        ∃ d, d ∈ p.app (p.compose p.second ρ) (p.pair (name p k) c) ∧ Pf d (S.l k, z) := by
      intro k z c hc
      obtain ⟨b, hb, y, a₁, a₂, rfl, ⟨hy, -⟩, ha₂⟩ := hρs (p.pair (name p k) c) (k, z)
        ⟨S.r k, name p k, c, rfl, ⟨rfl, rfl⟩, hc⟩
      have hy' : S.l k = y := hy
      subst hy'
      refine ⟨a₂, ?_, ha₂⟩
      rw [p.app_compose]
      exact Part.mem_bind hb (by rw [p.second_pair]; exact Part.mem_some _)
    -- the program running back along a chain
    obtain ⟨back, hback, eback₀, eback₁⟩ : ∃ back ∈ p.permitted,
        (∀ c : Raw p, p.app back (name p (c, ([] : List S.K))) = Part.some c) ∧
        ∀ (c : Raw p) (k : S.K) (ch : List S.K), p.app back (name p (c, k :: ch)) =
          (p.app back (name p (c, ch))).bind fun c' =>
            p.app (p.compose p.second ρ) (p.pair (name p k) c') := by
      have h₁ : Realized p fun w : (Raw p × Raw p) × (S.K × List S.K) =>
          (p.app w.1.1 (name p (w.1.2, w.2.2))).bind fun c' =>
            p.app (p.compose p.second ρ) (p.pair (name p w.2.1) c') :=
        (Realized.call (Tracked.fst.comp Tracked.fst)
          ((Tracked.snd.comp Tracked.fst).pair (Tracked.snd.comp Tracked.snd))).bindCode
            (Tracked.fst.comp Tracked.snd) (by permitted)
      have h₀ : Realized p fun w : Raw p × Raw p => Part.some (w.2 : A) := Tracked.snd
      obtain ⟨b, hb, e⟩ := ((Realized.listCases h₀ h₁).comp
        (X := Raw p × (Raw p × List S.K)) (f := fun w => ((w.1, w.2.1), w.2.2))
        ((Tracked.fst.pair (Tracked.fst.comp Tracked.snd)).pair
          (Tracked.snd.comp Tracked.snd))).fix
      exact ⟨b, hb, fun c => e (c, []), fun c k ch => e (c, k :: ch)⟩
    have hrun : ∀ (ch : List S.K) (x y : X) (z : Z.Carrier) (c : A), S.Linked x ch y →
        Pf c (y, z) → ∃ d, d ∈ p.app back (name p (X := Raw p × List S.K) (c, ch)) ∧
          Pf d (x, z) := by
      intro ch
      induction ch with
      | nil =>
        intro x y z c h hc
        change x = y at h
        subst h
        exact ⟨c, by rw [eback₀]; exact Part.mem_some _, hc⟩
      | cons k ch ih =>
        intro x y z c h hc
        obtain ⟨c₁, hc₁, hP₁⟩ := ih (S.r k) y z c h.2 hc
        obtain ⟨d, hd, hPd⟩ := hstep k z c₁ hP₁
        refine ⟨d, ?_, h.1 ▸ hPd⟩
        rw [eback₁]
        exact Part.mem_bind hc₁ hd
    change (Relation.mk S.equivalence.predicate).comp (Relation.mk Pf) ≤ Relation.mk Pf
    rw [Relation.comp_mk, Relation.mk_le_mk]
    refine ⟨p.compose back (p.fanout p.second (p.compose p.second p.first)), by permitted, ?_⟩
    rintro _ ⟨x, z⟩ ⟨y, a₁, a₂, rfl, ⟨w, ⟨ch, hch, rfl⟩, rfl, rfl⟩, ha₂⟩
    obtain ⟨d, hd, hPd⟩ := hrun ch _ _ z a₂ hch ha₂
    refine ⟨d, ?_, hPd⟩
    rw [show name p (w.val, ch) = p.pair (name p w.val) (name p ch) from rfl]
    simp only [p.app_compose, p.app_fanout, p.first_pair, p.second_pair, Part.bind_some,
      Part.map_some]
    exact hd
  · calc
      f.relation = (Assembly.diagonal _).comp f.relation := f.left.symm
      _ ≤ S.equivalence.relation.comp f.relation :=
        Realizability.Relation.comp_mono S.equivalence.relation_reflexive le_rfl

variable {Z : RealizabilityObject.{u, max u v} p}

/-- **Descent to the quotient**: an arrow that does not distinguish the two ends of a step. -/
def desc (f : Names.{u, v} p X ⟶ Z)
    (hf : mapNames.{u, v} S.l S.l_tracked ≫ f = mapNames.{u, v} S.r S.r_tracked ≫ f) :
    S.quotient ⟶ Z :=
  S.equivalence.congruence.desc f (S.saturated f hf)

@[reassoc (attr := simp)]
theorem proj_desc (f : Names.{u, v} p X ⟶ Z)
    (hf : mapNames.{u, v} S.l S.l_tracked ≫ f = mapNames.{u, v} S.r S.r_tracked ≫ f) :
    S.proj ≫ S.desc f hf = f :=
  S.equivalence.congruence.projection_desc _ _

/-! ### Descent in a context -/

variable (Γ : RealizabilityObject.{u, max u v} p)

/-- **Descent in a context** `Γ ⊗ -`, through the exponential. -/
def descIn (f : Γ ⊗ Names.{u, v} p X ⟶ Z)
    (hf : (Γ ◁ mapNames.{u, v} S.l S.l_tracked) ≫ f = (Γ ◁ mapNames.{u, v} S.r S.r_tracked) ≫ f) :
    Γ ⊗ S.quotient ⟶ Z :=
  MonoidalClosed.uncurry (S.desc (MonoidalClosed.curry f) (by
    rw [← MonoidalClosed.curry_natural_left, ← MonoidalClosed.curry_natural_left, hf]))

@[reassoc (attr := simp)]
theorem whisker_descIn (f : Γ ⊗ Names.{u, v} p X ⟶ Z)
    (hf : (Γ ◁ mapNames.{u, v} S.l S.l_tracked) ≫ f = (Γ ◁ mapNames.{u, v} S.r S.r_tracked) ≫ f) :
    (Γ ◁ S.proj) ≫ S.descIn Γ f hf = f := by
  rw [descIn, ← MonoidalClosed.uncurry_natural_left, S.proj_desc, MonoidalClosed.uncurry_curry]

/-- Arrows out of `Γ ⊗ X/~` are determined on names. -/
theorem descIn_ext {g g' : Γ ⊗ S.quotient ⟶ Z} (h : (Γ ◁ S.proj) ≫ g = (Γ ◁ S.proj) ≫ g') :
    g = g' := by
  rw [← MonoidalClosed.uncurry_curry g, ← MonoidalClosed.uncurry_curry g']
  congr 1
  apply (cancel_epi S.proj).mp
  rw [← MonoidalClosed.curry_natural_left, ← MonoidalClosed.curry_natural_left, h]

end Steps

end EffectiveDomainTheory.Relative
