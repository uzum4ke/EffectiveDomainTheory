import EffectiveDomainTheory.RelativeCompilers

/-!
# Tracked functions and finite structural recursion (Part I, §7.3.2)

A partitioned assembly is a carrier `X` with a naming map `ε : X → A`. `Named p X` is this data and
`Tracked p f` says that a permitted `t ∈ B` satisfies `t ε(x) = ε(f x)` on all names. The carriers
and their labels are arbitrary: nothing is enumerated, and distinct labels may have the same name.

* `Realized p φ`: one permitted code computes the partial function `φ : X → A` on names, with its
  exact domain. `Realized.app`, `Realized.pair`, `Realized.ite` are closure under application,
  pairing and Boolean case distinction. `Realized.natCases`, `Realized.listCases` are case
  distinction on numerals and on lists.
* `Realized.fix`: recursion with the exact equation `r x ≃ σ (r, x)`, from Theorem 7.15.
* `Tracked.natRec`, `Tracked.listRec`: finite structural recursion, in which the parameter may
  change at the recursive call.
* `assemblyOf p X`: the partitioned assembly. `homOfTracked`, `tracked_of_hom`: its maps are the
  tracked functions.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u w w₁ w₂ w₃

namespace EffectiveDomainTheory.Programs

open EffectiveTopos.Computability
open PartialCombinatoryAlgebra (Term)

/-- A naming map `ε : X → A`. With it `X` is the carrier of a partitioned assembly. -/
class Named {A : Type u} (p : RelativePCA A) (X : Type w) where
  /-- The name of an element. -/
  name : X → A

variable {A : Type u} (p : RelativePCA A)

/-- The name of an element. -/
def name {X : Type w} [Named p X] (x : X) : A := Named.name p x

/-! ### The basic carriers -/

/-- The algebra itself, with the identity naming map. -/
def Raw (_ : RelativePCA A) : Type u := A

instance : Named p (Raw p) := ⟨id⟩

instance : Named p Bool := ⟨bit p⟩

instance : Named p ℕ := ⟨numeral p⟩

instance : Named p Unit := ⟨fun _ => p.k⟩

instance {X : Type w₁} {Y : Type w₂} [Named p X] [Named p Y] : Named p (X × Y) :=
  ⟨fun z => p.pair (name p z.1) (name p z.2)⟩

/-- The tagged coproduct `∐ᵢ Pᵢ`, with names `⟨i, ε(x)⟩`. -/
instance {I : Type w₁} {P : I → Type w₂} [Named p I] [∀ i, Named p (P i)] :
    Named p (Σ i, P i) :=
  ⟨fun z => p.pair (name p z.1) (name p z.2)⟩

instance {X : Type w} [Named p X] (P : X → Prop) : Named p {x : X // P x} := ⟨fun x => name p x.1⟩

/-- The name of a finite list of names. -/
def listName : List A → A
  | [] => p.pair p.k p.k
  | a :: l => p.pair p.falsehood (p.pair a (listName l))

instance {X : Type w} [Named p X] : Named p (List X) := ⟨fun l => listName p (l.map (name p))⟩

section

variable {X : Type w₁} {Y : Type w₂} [Named p X] [Named p Y]

@[simp] theorem name_raw (a : Raw p) : name p a = a := rfl

@[simp] theorem name_bool (b : Bool) : name p b = bit p b := rfl

@[simp] theorem name_nat (n : ℕ) : name p n = numeral p n := rfl

@[simp] theorem name_pair (x : X) (y : Y) : name p (x, y) = p.pair (name p x) (name p y) := rfl

@[simp] theorem name_sigma {I : Type w₁} {P : I → Type w₂} [Named p I] [∀ i, Named p (P i)]
    (i : I) (x : P i) : name p (⟨i, x⟩ : Σ i, P i) = p.pair (name p i) (name p x) := rfl

@[simp] theorem name_nil : name p ([] : List X) = p.pair p.k p.k := rfl

@[simp] theorem name_cons (x : X) (l : List X) :
    name p (x :: l) = p.pair p.falsehood (p.pair (name p x) (name p l)) := rfl

end

/-! ### Realized partial functions -/

/-- One permitted code computes `φ` on names, with its exact domain. -/
def Realized {X : Type w} [Named p X] (φ : X → Part A) : Prop :=
  ∃ t ∈ p.permitted, ∀ x, p.app t (name p x) = φ x

/-- A tracked function of named carriers. -/
def Tracked {X : Type w₁} {Y : Type w₂} [Named p X] [Named p Y] (f : X → Y) : Prop :=
  Realized p fun x => Part.some (name p (f x))

variable {p}

section

variable {X : Type w₁} {Y : Type w₂} {Z : Type w₃} [Named p X] [Named p Y] [Named p Z]
variable {φ ψ : X → Part A}

theorem Realized.congr (h : Realized p φ) (e : ∀ x, φ x = ψ x) : Realized p ψ := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨t, ht, fun x => (h x).trans (e x)⟩

theorem Realized.const {c : A} (hc : c ∈ p.permitted) : Realized p fun _ : X => Part.some c :=
  ⟨p.kApply c, by permitted, fun _ => p.app_kApply _ _⟩

theorem Realized.name : Realized p fun x : X => Part.some (name p x) :=
  ⟨p.identity, by permitted, fun _ => p.app_identity _⟩

theorem Realized.app (hφ : Realized p φ) (hψ : Realized p ψ) :
    Realized p fun x => (φ x).bind fun f => (ψ x).bind fun a => p.app f a := by
  obtain ⟨s, hs, h⟩ := hφ
  obtain ⟨t, ht, k⟩ := hψ
  exact ⟨p.sApply s t, by permitted, fun x => by rw [p.app_sApply, h, k]⟩

theorem Realized.pair (hφ : Realized p φ) (hψ : Realized p ψ) :
    Realized p fun x => (φ x).bind fun a => (ψ x).map (p.pair a) := by
  obtain ⟨s, hs, h⟩ := hφ
  obtain ⟨t, ht, k⟩ := hψ
  exact ⟨p.fanout s t, by permitted, fun x => by rw [p.app_fanout, h, k]⟩

/-- Boolean case distinction. The branches are delayed, so only the selected one is evaluated. -/
theorem Realized.ite {b : X → Bool} (hb : Realized p fun x => Part.some (bit p (b x)))
    (hφ : Realized p φ) (hψ : Realized p ψ) :
    Realized p fun x => if b x then φ x else ψ x := by
  obtain ⟨r, hr, e⟩ := hb
  obtain ⟨s, hs, h⟩ := hφ
  obtain ⟨t, ht, k⟩ := hψ
  let body : Term A (Fin 2) :=
    .app (.app (.app (.app (.atom r) (.var 0)) (p.abstractTerm 1 (.app (.atom s) (.var 0))))
      (p.abstractTerm 1 (.app (.atom t) (.var 0)))) (.atom p.k)
  refine ⟨p.abstract 0 (fun _ => p.k) body, RelativePCA.abstract_mem _ (fun _ => p.k_mem)
    ⟨⟨⟨⟨hr, trivial⟩, RelativePCA_abstractTerm_atoms p _ ⟨hs, trivial⟩⟩,
      RelativePCA_abstractTerm_atoms p _ ⟨ht, trivial⟩⟩, p.k_mem⟩, fun x => ?_⟩
  rw [p.app_abstract]
  cases hx : b x
  · simp [body, PartialCombinatoryAlgebra.evaluate, PartialCombinatoryAlgebra.abstract, e, hx,
      p.app_kApply, p.app_sApply, p.falsehood_rule, k]
  · simp [body, PartialCombinatoryAlgebra.evaluate, PartialCombinatoryAlgebra.abstract, e, hx,
      p.kApply_spec, p.app_kApply, p.app_sApply, h]

theorem Realized.comp {φ : Y → Part A} (hφ : Realized p φ) {f : X → Y} (hf : Tracked p f) :
    Realized p fun x => φ (f x) := by
  obtain ⟨s, hs, h⟩ := hφ
  obtain ⟨t, ht, k⟩ := hf
  exact ⟨p.compose s t, by permitted, fun x => by rw [p.app_compose, k, Part.bind_some, h]⟩

/-! ### Tracked functions -/

theorem Tracked.of_code {f : X → Y} {t : A} (ht : t ∈ p.permitted)
    (h : ∀ x, p.app t (Programs.name p x) = Part.some (Programs.name p (f x))) : Tracked p f :=
  ⟨t, ht, h⟩

theorem Tracked.congr {f g : X → Y} (h : Tracked p f) (e : ∀ x, f x = g x) : Tracked p g :=
  Realized.congr h fun x => by rw [e]

theorem Tracked.id : Tracked p (fun x : X => x) := Realized.name

theorem Tracked.const {y : Y} (hy : Programs.name p y ∈ p.permitted) :
    Tracked p (fun _ : X => y) := Realized.const hy

theorem Tracked.comp {g : Y → Z} (hg : Tracked p g) {f : X → Y} (hf : Tracked p f) :
    Tracked p fun x => g (f x) :=
  Realized.comp (φ := fun y => Part.some (Programs.name p (g y))) hg hf

theorem Tracked.pair {f : X → Y} {g : X → Z} (hf : Tracked p f) (hg : Tracked p g) :
    Tracked p fun x => (f x, g x) :=
  (Realized.pair hf hg).congr fun x => by simp

theorem Tracked.fst : Tracked p (fun z : X × Y => z.1) :=
  ⟨p.first, by permitted, fun z => p.first_pair _ _⟩

theorem Tracked.snd : Tracked p (fun z : X × Y => z.2) :=
  ⟨p.second, by permitted, fun z => p.second_pair _ _⟩

/-- The name of an element is tracked as an element of the algebra. -/
theorem Tracked.raw : Tracked p (fun x : X => (Programs.name p x : Raw p)) := Realized.name

theorem Tracked.ite {b : X → Bool} {f g : X → Y} (hb : Tracked p b) (hf : Tracked p f)
    (hg : Tracked p g) : Tracked p fun x => if b x then f x else g x :=
  (Realized.ite hb hf hg).congr fun x => by by_cases h : b x = true <;> simp [h]

theorem Tracked.subtypeVal {P : X → Prop} : Tracked p (fun x : {x : X // P x} => x.1) :=
  Realized.name (X := {x : X // P x})

theorem Tracked.subtypeMk {P : Y → Prop} {f : X → Y} (hf : Tracked p f) (h : ∀ x, P (f x)) :
    Tracked p (fun x => (⟨f x, h x⟩ : {y : Y // P y})) := hf

/-- Application of a supplied element of the algebra. -/
theorem Realized.call {f : X → Raw p} {g : X → Y} (hf : Tracked p f) (hg : Tracked p g) :
    Realized p fun x => p.app (f x) (Programs.name p (g x)) :=
  (Realized.app hf hg).congr fun x => by rw [Part.bind_some, Part.bind_some]; rfl

/-- Application of a permitted code to a tracked argument and a partial value. -/
theorem Realized.bindCode (hφ : Realized p φ) {g : X → Y} (hg : Tracked p g) {t : A}
    (ht : t ∈ p.permitted) :
    Realized p fun x => (φ x).bind fun y => p.app t (p.pair (Programs.name p (g x)) y) :=
  (Realized.app (Realized.const ht) (Realized.pair hg hφ)).congr fun x => by
    simp only [Part.bind_some, ← Part.bind_some_eq_map, Part.bind_assoc]

/-! ### Case distinction on numerals and lists -/

theorem tracked_isZero : Tracked p (fun n : ℕ => n == 0) :=
  ⟨p.first, by permitted, fun n => app_first_numeral p n⟩

theorem Tracked.succ : Tracked p Nat.succ :=
  ⟨succCode p, by permitted, fun n => app_succCode_numeral p n⟩

/-- Case distinction on a numeral. -/
theorem Realized.natCases {φ₀ : X → Part A} {φ₁ : X × ℕ → Part A} (h₀ : Realized p φ₀)
    (h₁ : Realized p φ₁) : Realized p fun z : X × ℕ =>
      match z.2 with
      | 0 => φ₀ z.1
      | n + 1 => φ₁ (z.1, n) := by
  obtain ⟨t, ht, h⟩ := h₁
  have hp : Realized p fun z : X × ℕ => p.app p.second (Programs.name p z.2) :=
    (Realized.call (f := fun _ => (p.second : Raw p)) (Realized.const RelativePCA.second_mem)
      Tracked.snd)
  refine (Realized.ite (tracked_isZero.comp Tracked.snd) (h₀.comp Tracked.fst)
    (hp.bindCode Tracked.fst ht)).congr fun z => ?_
  obtain ⟨x, _ | n⟩ := z
  · simp
  · simpa [app_second_numeral_succ] using h (x, n)

theorem tracked_isNil : Tracked p (fun l : List X => l.isEmpty) :=
  ⟨p.first, by permitted, fun l => by cases l <;> exact p.first_pair _ _⟩

/-- Case distinction on a list. -/
theorem Realized.listCases {φ₀ : X → Part A} {φ₁ : X × (Y × List Y) → Part A}
    (h₀ : Realized p φ₀) (h₁ : Realized p φ₁) : Realized p fun z : X × List Y =>
      match z.2 with
      | [] => φ₀ z.1
      | y :: l => φ₁ (z.1, (y, l)) := by
  obtain ⟨t, ht, h⟩ := h₁
  have hp : Realized p fun z : X × List Y => p.app p.second (Programs.name p z.2) :=
    (Realized.call (f := fun _ => (p.second : Raw p)) (Realized.const RelativePCA.second_mem)
      Tracked.snd)
  refine (Realized.ite (tracked_isNil.comp Tracked.snd) (h₀.comp Tracked.fst)
    (hp.bindCode Tracked.fst ht)).congr fun z => ?_
  obtain ⟨x, _ | ⟨y, l⟩⟩ := z
  · simp
  · simpa using h (x, (y, l))

/-- A tracked head and a tracked tail give a tracked list. -/
theorem Tracked.cons {f : X → Y} {g : X → List Y} (hf : Tracked p f) (hg : Tracked p g) :
    Tracked p (fun x => f x :: g x) :=
  (Realized.pair (Realized.const RelativePCA.falsehood_mem) (hf.pair hg)).congr fun x => by
    simp

theorem tracked_nil : Tracked p (fun _ : X => ([] : List Y)) :=
  Tracked.const (y := ([] : List Y)) (RelativePCA.pair_mem p.k_mem p.k_mem)

/-! ### Recursion -/

/-- **Recursion with the exact equation** `r x ≃ σ(r, x)`, by the compiler of Theorem 7.15. -/
theorem Realized.fix {σ : Raw p × X → Part A} (h : Realized p σ) :
    ∃ r ∈ p.permitted, ∀ x, p.app r (Programs.name p x) = σ (r, x) := by
  obtain ⟨t, ht, h⟩ := h
  refine ⟨Compilers.recAt p (p.curryPair t), by permitted, fun x => ?_⟩
  rw [Compilers.app_recAt, p.app_curryPair, Part.bind_some, p.app_curryPairAt]
  exact h (_, x)

/-- **Primitive recursion** with a parameter that may change at the recursive call. -/
theorem Tracked.natRec {F : X × ℕ → Y} {z : X → Y} {c : (X × ℕ) × Y → Y} {d : X × ℕ → X}
    (hz : Tracked p z) (hc : Tracked p c) (hd : Tracked p d) (h₀ : ∀ x, F (x, 0) = z x)
    (h₁ : ∀ x n, F (x, n + 1) = c ((x, n), F (d (x, n), n))) : Tracked p F := by
  obtain ⟨t, ht, k⟩ := hc
  have hs : Realized p fun w : (Raw p × X) × ℕ => (p.app w.1.1
      (Programs.name p (d (w.1.2, w.2), w.2))).bind fun y =>
        p.app t (p.pair (Programs.name p (w.1.2, w.2)) y) :=
    (Realized.call (Tracked.fst.comp Tracked.fst) ((hd.comp
      ((Tracked.snd.comp Tracked.fst).pair Tracked.snd)).pair Tracked.snd)).bindCode
        ((Tracked.snd.comp Tracked.fst).pair Tracked.snd) ht
  obtain ⟨r, hr, e⟩ := ((Realized.natCases (hz.comp Tracked.snd) hs).comp
    (X := Raw p × (X × ℕ)) (f := fun w => ((w.1, w.2.1), w.2.2))
    ((Tracked.fst.pair (Tracked.fst.comp Tracked.snd)).pair
      (Tracked.snd.comp Tracked.snd))).fix
  refine ⟨r, hr, fun ⟨x, n⟩ => ?_⟩
  induction n generalizing x with
  | zero => exact (e (x, 0)).trans (congrArg (fun y => Part.some (Programs.name p y)) (h₀ x).symm)
  | succ n ih =>
    refine (e (x, n + 1)).trans ?_
    change (p.app r (Programs.name p (d (x, n), n))).bind
      (fun y => p.app t (p.pair (Programs.name p (x, n)) y)) = _
    refine (congrArg (fun o => Part.bind o _) (ih _)).trans ((Part.bind_some _ _).trans ?_)
    exact (k ((x, n), F (d (x, n), n))).trans
      (congrArg (fun y => Part.some (Programs.name p y)) (h₁ x n).symm)

/-- **List recursion** with a parameter that may change at the recursive call. -/
theorem Tracked.listRec {F : X × List Z → Y} {z : X → Y} {c : (X × Z) × Y → Y} {d : X × Z → X}
    (hz : Tracked p z) (hc : Tracked p c) (hd : Tracked p d) (h₀ : ∀ x, F (x, []) = z x)
    (h₁ : ∀ x a l, F (x, a :: l) = c ((x, a), F (d (x, a), l))) : Tracked p F := by
  obtain ⟨t, ht, k⟩ := hc
  have hs : Realized p fun w : (Raw p × X) × (Z × List Z) => (p.app w.1.1
      (Programs.name p (d (w.1.2, w.2.1), w.2.2))).bind fun y =>
        p.app t (p.pair (Programs.name p (w.1.2, w.2.1)) y) :=
    (Realized.call (Tracked.fst.comp Tracked.fst) ((hd.comp
      ((Tracked.snd.comp Tracked.fst).pair (Tracked.fst.comp Tracked.snd))).pair
        (Tracked.snd.comp Tracked.snd))).bindCode
          ((Tracked.snd.comp Tracked.fst).pair (Tracked.fst.comp Tracked.snd)) ht
  obtain ⟨r, hr, e⟩ := ((Realized.listCases (hz.comp Tracked.snd) hs).comp
    (X := Raw p × (X × List Z)) (f := fun w => ((w.1, w.2.1), w.2.2))
    ((Tracked.fst.pair (Tracked.fst.comp Tracked.snd)).pair
      (Tracked.snd.comp Tracked.snd))).fix
  refine ⟨r, hr, fun ⟨x, l⟩ => ?_⟩
  induction l generalizing x with
  | nil => exact (e (x, [])).trans (congrArg (fun y => Part.some (Programs.name p y)) (h₀ x).symm)
  | cons a l ih =>
    refine (e (x, a :: l)).trans ?_
    change (p.app r (Programs.name p (d (x, a), l))).bind
      (fun y => p.app t (p.pair (Programs.name p (x, a)) y)) = _
    refine (congrArg (fun o => Part.bind o _) (ih _)).trans ((Part.bind_some _ _).trans ?_)
    exact (k ((x, a), F (d (x, a), l))).trans
      (congrArg (fun y => Part.some (Programs.name p y)) (h₁ x a l).symm)

/-! ### Arithmetic and list operations -/

theorem Tracked.pred : Tracked p Nat.pred :=
  ((Tracked.natRec (p := p) (X := Unit) (F := fun z => z.2.pred) (z := fun _ => 0)
    (c := fun w => w.1.2) (d := fun w => w.1) (Tracked.const (numeral_mem p 0))
    (Tracked.snd.comp Tracked.fst) Tracked.fst (fun _ => rfl) fun _ _ => rfl).comp
      ((Tracked.const (y := ()) p.k_mem).pair Tracked.id))

theorem Tracked.add : Tracked p (fun z : ℕ × ℕ => z.1 + z.2) :=
  Tracked.natRec (z := fun m => m) (c := fun w => w.2.succ) (d := fun w => w.1) Tracked.id
    (Tracked.succ.comp Tracked.snd) Tracked.fst (fun _ => rfl) fun _ _ => rfl

/-- The comparison `n < d` of numerals, for a pair `(d, n)`. -/
theorem Tracked.lt : Tracked p (fun z : ℕ × ℕ => decide (z.2 < z.1)) := by
  have hz : Tracked p (fun d : ℕ => if (d == 0) then false else true) :=
    tracked_isZero.ite (Tracked.const (bit_mem p false)) (Tracked.const (bit_mem p true))
  refine Tracked.natRec (z := fun d : ℕ => if (d == 0) then false else true)
    (c := fun w : (ℕ × ℕ) × Bool => if (w.1.1 == 0) then false else w.2) (d := fun w => w.1.pred)
    hz ((tracked_isZero.comp (Tracked.fst.comp Tracked.fst)).ite
      (Tracked.const (bit_mem p false)) Tracked.snd) (Tracked.pred.comp Tracked.fst) ?_ ?_
  · rintro (_ | d) <;> simp
  · rintro (_ | d) n <;> simp

theorem Tracked.append : Tracked p (fun z : List X × List X => z.2 ++ z.1) := by
  have hc : Tracked p (fun w : (List X × X) × List X => w.1.2 :: w.2) :=
    Tracked.cons (Tracked.snd.comp Tracked.fst) Tracked.snd
  exact Tracked.listRec (z := fun l => l) (c := fun w => w.1.2 :: w.2) (d := fun w => w.1)
    Tracked.id hc Tracked.fst (fun _ => rfl) fun _ _ _ => rfl

/-- Map a tracked function with a parameter over a list. -/
theorem Tracked.listMap {f : X × Y → Z} (hf : Tracked p f) :
    Tracked p (fun z : X × List Y => z.2.map fun y => f (z.1, y)) := by
  have hc : Tracked p (fun w : (X × Y) × List Z => f w.1 :: w.2) :=
    Tracked.cons (hf.comp Tracked.fst) Tracked.snd
  exact Tracked.listRec (z := fun _ => []) (c := fun w => f w.1 :: w.2) (d := fun w => w.1)
    tracked_nil hc Tracked.fst (fun _ => rfl) fun _ _ _ => rfl

theorem Tracked.tail : Tracked p (fun l : List X => l.tail) :=
  ((Realized.listCases (X := Unit) (φ₀ := fun _ => Part.some (Programs.name p ([] : List X)))
    (φ₁ := fun w => Part.some (Programs.name p w.2.2)) tracked_nil
    (Tracked.snd.comp Tracked.snd)).comp (f := fun l : List X => ((), l))
      ((Tracked.const (y := ()) p.k_mem).pair Tracked.id)).congr fun l => by cases l <;> rfl

end

/-! ### Partitioned assemblies -/

section Assembly

open EffectiveTopos CategoryTheory

variable (p) in
/-- The partitioned assembly of a naming map. -/
def assemblyOf (X : Type w) [Named p X] : Assembly.{u, w} p where
  Carrier := X
  realizes a x := a = Programs.name p x
  inhabited _ := ⟨_, rfl⟩

instance (X : Type w) [Named p X] : Assembly.IsPartitioned (assemblyOf p X) :=
  ⟨fun _ _ _ h k => h.trans k.symm⟩

variable {X Y : Type w} [Named p X] [Named p Y]

/-- A tracked function is a map of partitioned assemblies. -/
def homOfTracked (f : X → Y) (h : Tracked p f) : assemblyOf p X ⟶ assemblyOf p Y where
  toFun := f
  tracked := by
    obtain ⟨t, ht, h⟩ := h
    refine ⟨t, ht, fun a x ha => ⟨_, ?_, rfl⟩⟩
    subst ha
    exact Part.eq_some_iff.mp (h x)

theorem tracked_of_hom (f : assemblyOf p X ⟶ assemblyOf p Y) :
    Tracked (X := X) (Y := Y) p f.toFun := by
  obtain ⟨t, ht, h⟩ := f.tracked
  refine ⟨t, ht, fun x => ?_⟩
  obtain ⟨b, hb, e⟩ := h (Programs.name (X := X) p x) x rfl
  subst e
  exact Part.eq_some_iff.mpr hb

/-- The naming map of a partitioned assembly. -/
abbrev namedOf (V : Assembly.{u, w} p) : Named p V.Carrier := ⟨Assembly.realizer V⟩

end Assembly

end EffectiveDomainTheory.Programs
