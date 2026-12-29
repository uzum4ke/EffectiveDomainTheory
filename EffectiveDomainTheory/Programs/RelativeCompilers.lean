import EffectiveDomainTheory.Programs.RelativeEnhancement
import EffectiveDomainTheory.Realizers.RelativeCountable

/-!
# Delayed abstraction, uniform compilers and delayed recursion (§40.1 and §40.3)

Names range over the ambient algebra `A` and permitted trackers over `B = p.permitted`. Nothing here
enumerates `A`.

* **Lemma 38.11.** Bracket abstraction `p.abstract x env t` is an element of `A` at every
  assignment. `abstract_self`, `abstract_atom`, `abstract_other`, `abstract_application` are its
  clauses. `abstraction_mem`: it belongs to `B` when the constants and the remaining parameters do.
  `compiler` abstracts over a list of remaining parameters as well. `appList_compiler`: on ambient
  parameter values it returns the abstraction at those values. `compiler_mem`: it lies in `B`.
  `delayed_abstraction` collects the statement.
* **Proposition 40.1.** `constCode`, `compCode`, `specCode`, their values `constAt`, `compAt`,
  `specAt` on ambient arguments, and the equations. `Relative.ImplementedMap` is an implemented map
  with its tracker. Every map has one (`nonempty_implementedMap`), they compose by `compAt`, and
  equality of denotations is witnessed in the kernel pair of the target (`denotes_eq_iff`,
  `exists_kernel_witness`).
* **Theorem 40.8.** `recAt t` is `d g_t` with `d = [z][x](zz)x` and `g_t = [z]t(dz)`. `app_recAt` is
  the exact equation, `app_recCode` the uniform compiler, `recAt_mem` the closure of `B`, and
  `app_recParamAt` the form with an ambient parameter.
* **Remark 40.9.** `exists_not_mem_app_recAt`: in every algebra with an undefined application the
  raw equation `r = t r` fails for some `t`. `recAt_succ_ne_numeral`: for the tracker of the
  successor, `r` is not a name of a number, in any algebra with more than one element.
* **The weak convention.** `WeakRelativePCA` has only the one-directional law. The same terms give
  `WeakRelativePCA.le_app_recAt`: if `(t r) x` is defined then `r x` is defined and equal to it.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v

namespace EffectiveDomainTheory

open EffectiveTopos.Computability
open PartialCombinatoryAlgebra (Term)

/-! ## Lemma 38.11: delayed abstraction -/

namespace Compilers

variable {A : Type u} (p : RelativePCA A) {V : Type v}

/-- Successive application to a list of arguments. -/
def appList (f : A) : List A → Part A
  | [] => Part.some f
  | a :: as => (p.app f a).bind fun g => appList g as

/-- The variables that occur in an expression. -/
def Occurs (y : V) : Term A V → Prop
  | .atom _ => False
  | .var z => z = y
  | .app f a => Occurs y f ∨ Occurs y a

section

variable [DecidableEq V] (x : V) (env : V → A)

/-- The first clause: `[x]x = i`. -/
theorem abstract_self : p.abstract x env (.var x) = p.identity := by
  simp [PartialCombinatoryAlgebra.abstract]

/-- The second clause at a constant: `[x]a = k a`. -/
theorem abstract_atom (a : A) : p.abstract x env (.atom a) = p.kApply a := rfl

/-- The second clause at another variable, with its ambient value. -/
theorem abstract_other {y : V} (h : y ≠ x) : p.abstract x env (.var y) = p.kApply (env y) := by
  simp [PartialCombinatoryAlgebra.abstract, h]

/-- The third clause: `[x](u v) = s ([x]u) ([x]v)`. It is defined even when `u v` is not. -/
theorem abstract_application (t t' : Term A V) :
    p.abstract x env (.app t t') = p.sApply (p.abstract x env t) (p.abstract x env t') := rfl

/-- If the constants and the remaining parameters that occur belong to `B`, so does `[x]t`. -/
theorem abstraction_mem {t : Term A V} (ht : RelativePCA.AtomsIn p.permitted t)
    (henv : ∀ y, y ≠ x → Occurs y t → env y ∈ p.permitted) :
    p.abstract x env t ∈ p.permitted := by
  induction t with
  | atom a => exact RelativePCA.kApply_mem ht
  | var y =>
    by_cases h : y = x
    · rw [h, abstract_self]; exact RelativePCA.identity_mem
    · rw [abstract_other p x env h]; exact RelativePCA.kApply_mem (henv y h rfl)
  | app f a hf ha =>
    exact RelativePCA.sApply_mem (hf ht.1 fun y h o => henv y h (Or.inl o))
      (ha ht.2 fun y h o => henv y h (Or.inr o))

end

variable [DecidableEq V]

/-- Assign a list of values to a list of variables. -/
def setList (env : V → A) : List V → List A → V → A
  | y :: ys, a :: as => setList (Function.update env y a) ys as
  | _, _ => env

/-- Abstraction over a list of parameters, as an expression. -/
def abstractList : List V → Term A V → Term A V
  | [], t => t
  | y :: ys, t => p.abstractTerm y (abstractList ys t)

/-- The element `[y₁]⋯[yₙ][x]t`. -/
def compiler (x : V) (t : Term A V) : List V → (V → A) → A
  | [], env => p.abstract x env t
  | y :: ys, env => p.abstract y env (abstractList p ys (p.abstractTerm x t))

theorem evaluate_abstractList (x : V) (t : Term A V) (ys : List V) (env : V → A) :
    p.evaluate env (abstractList p ys (p.abstractTerm x t)) =
      Part.some (compiler p x t ys env) := by
  cases ys <;> exact p.evaluate_abstractTerm _ _ _

/-- The compiler returns a value after each supplied parameter. -/
theorem app_compiler (x : V) (t : Term A V) (y : V) (ys : List V) (env : V → A) (a : A) :
    p.app (compiler p x t (y :: ys) env) a =
      Part.some (compiler p x t ys (Function.update env y a)) :=
  (p.app_abstract _ _ _ _).trans (evaluate_abstractList p x t ys _)

/-- On ambient parameter values the compiler returns the abstraction at those values. -/
theorem appList_compiler (x : V) (t : Term A V) (ys : List V) (env : V → A) (as : List A)
    (h : as.length = ys.length) :
    appList p (compiler p x t ys env) as = Part.some (p.abstract x (setList env ys as) t) := by
  induction ys generalizing env as with
  | nil => rw [List.length_eq_zero_iff.mp h]; rfl
  | cons y ys ih =>
    obtain _ | ⟨a, as⟩ := as
    · cases h
    · rw [appList, app_compiler, Part.bind_some]
      exact ih _ _ (Nat.succ.inj h)

theorem occurs_abstractTerm {x y : V} {t : Term A V} (h : Occurs y (p.abstractTerm x t)) :
    y ≠ x ∧ Occurs y t := by
  induction t with
  | atom a => rcases h with h | h <;> exact h.elim
  | var z =>
    by_cases hz : z = x
    · simp only [PartialCombinatoryAlgebra.abstractTerm, hz, ite_true] at h
      exact h.elim
    · simp only [PartialCombinatoryAlgebra.abstractTerm, hz, ite_false] at h
      rcases h with h | h
      · exact h.elim
      · exact ⟨fun e => hz (Eq.trans h e), h⟩
  | app f a hf ha =>
    rcases h with (h | h) | h
    · exact h.elim
    · exact ⟨(hf h).1, Or.inl (hf h).2⟩
    · exact ⟨(ha h).1, Or.inr (ha h).2⟩

theorem occurs_abstractList {y : V} {ys : List V} {t : Term A V}
    (h : Occurs y (abstractList p ys t)) : y ∉ ys ∧ Occurs y t := by
  induction ys with
  | nil => exact ⟨List.not_mem_nil, h⟩
  | cons z ys ih =>
    obtain ⟨hz, h⟩ := occurs_abstractTerm p h
    exact ⟨fun k => (List.mem_cons.mp k).elim hz (ih h).1, (ih h).2⟩

theorem atoms_abstractTerm (x : V) {t : Term A V} (ht : RelativePCA.AtomsIn p.permitted t) :
    RelativePCA.AtomsIn p.permitted (p.abstractTerm x t) :=
  Programs.RelativePCA_abstractTerm_atoms p x ht

theorem atoms_abstractList (ys : List V) {t : Term A V}
    (ht : RelativePCA.AtomsIn p.permitted t) :
    RelativePCA.AtomsIn p.permitted (abstractList p ys t) := by
  induction ys with
  | nil => exact ht
  | cons y ys ih => exact atoms_abstractTerm p y ih

/-- **The compiler is permitted**, when the constants of the expression are and every variable is
abstracted or has a permitted value. -/
theorem compiler_mem {x : V} {t : Term A V} (ht : RelativePCA.AtomsIn p.permitted t)
    (ys : List V) {env : V → A}
    (henv : ∀ y, y ≠ x → y ∉ ys → Occurs y t → env y ∈ p.permitted) :
    compiler p x t ys env ∈ p.permitted := by
  cases ys with
  | nil => exact abstraction_mem p x env ht fun y h o => henv y h List.not_mem_nil o
  | cons z ys =>
    refine abstraction_mem p z env (atoms_abstractList p ys (atoms_abstractTerm p x ht))
      fun y h o => ?_
    obtain ⟨hy, o⟩ := occurs_abstractList p o
    obtain ⟨hx, o⟩ := occurs_abstractTerm p o
    exact henv y hx (fun k => (List.mem_cons.mp k).elim h hy) o

/-- **Lemma 38.11** (delayed abstraction). For an expression `t(x, a⃗)` the element `[x]t` exists at
every assignment of ambient elements and satisfies `([x]t) b ≃ t[b/x]`. It belongs to `B` when the
constants and remaining parameters do. Abstraction over the remaining parameters is an element of
`B`, which returns `[x]t` on ambient parameter values. -/
theorem delayed_abstraction (x : V) (t : Term A V) :
    (∀ env b, p.app (p.abstract x env t) b = p.evaluate (Function.update env x b) t) ∧
    (∀ env, RelativePCA.AtomsIn p.permitted t →
      (∀ y, y ≠ x → Occurs y t → env y ∈ p.permitted) → p.abstract x env t ∈ p.permitted) ∧
    ∀ ys : List V, (∀ y, y ≠ x → Occurs y t → y ∈ ys) → ∀ env, ∃ c : A,
      (RelativePCA.AtomsIn p.permitted t → c ∈ p.permitted) ∧
      ∀ as : List A, as.length = ys.length →
        appList p c as = Part.some (p.abstract x (setList env ys as) t) :=
  ⟨fun env b => p.app_abstract x env t b, fun env ht h => abstraction_mem p x env ht h,
    fun ys hys env => ⟨compiler p x t ys env,
      fun ht => compiler_mem p ht ys fun y h h' o => (h' (hys y h o)).elim,
      fun as h => appList_compiler p x t ys env as h⟩⟩

/-! ## Proposition 40.1: constant data, composition and specialization -/

/-- The compiler of constant data is `k`. -/
def constCode : A := p.k

/-- `const(a) = k a`. -/
def constAt (a : A) : A := p.kApply a

/-- The body `b (a x)` of composition. -/
def compTerm : Term A (Fin 3) := .app (.var 0) (.app (.var 1) (.var 2))

/-- The compiler `[b][a][x] b (a x)`. -/
def compCode : A := compiler p 2 compTerm [0, 1] fun _ => p.k

/-- `comp(b, a) = [x] b (a x)`. -/
def compAt (b a : A) : A := p.abstract 2 (setList (fun _ => p.k) [0, 1] [b, a]) compTerm

/-- The body `t ⟨a, x⟩` of specialization. -/
def specTerm : Term A (Fin 3) :=
  .app (.var 0) (Term.pair p.toPartialCombinatoryAlgebra (.var 1) (.var 2))

/-- The compiler `[t][a][x] t ⟨a, x⟩`. -/
def specCode : A := compiler p 2 (specTerm p) [0, 1] fun _ => p.k

/-- `spec(t, a) = [x] t ⟨a, x⟩`. -/
def specAt (t a : A) : A := p.abstract 2 (setList (fun _ => p.k) [0, 1] [t, a]) (specTerm p)

theorem app_constCode (a : A) : p.app (constCode p) a = Part.some (constAt p a) := p.kApply_spec a

@[simp] theorem app_constAt (a x : A) : p.app (constAt p a) x = Part.some a := p.app_kApply a x

theorem app_compCode (b a : A) : appList p (compCode p) [b, a] = Part.some (compAt p b a) :=
  appList_compiler p 2 compTerm [0, 1] _ [b, a] rfl

@[simp] theorem app_compAt (b a x : A) :
    p.app (compAt p b a) x = (p.app a x).bind fun y => p.app b y := by
  simp [compAt, p.app_abstract, compTerm, setList, PartialCombinatoryAlgebra.evaluate]

theorem app_specCode (t a : A) : appList p (specCode p) [t, a] = Part.some (specAt p t a) :=
  appList_compiler p 2 (specTerm p) [0, 1] _ [t, a] rfl

@[simp] theorem app_specAt (t a x : A) : p.app (specAt p t a) x = p.app t (p.pair a x) := by
  simp [specAt, p.app_abstract, specTerm, setList, PartialCombinatoryAlgebra.evaluate]

private theorem three : ∀ {y : Fin 3}, y ≠ 2 → y ∈ [(0 : Fin 3), 1] := by decide

private theorem two : ∀ {y : Fin 2}, y ≠ 1 → y ∈ [(0 : Fin 2)] := by decide

theorem atoms_compTerm : RelativePCA.AtomsIn p.permitted (compTerm (A := A)) :=
  ⟨trivial, trivial, trivial⟩

theorem atoms_specTerm : RelativePCA.AtomsIn p.permitted (specTerm p) :=
  ⟨trivial, RelativePCA.AtomsIn.pair trivial trivial⟩

@[permitted_rule] theorem constCode_mem : constCode p ∈ p.permitted := p.k_mem

@[permitted_rule] theorem compCode_mem : compCode p ∈ p.permitted :=
  compiler_mem p (atoms_compTerm p) _ fun _ h h' _ => (h' (three h)).elim

@[permitted_rule] theorem specCode_mem : specCode p ∈ p.permitted :=
  compiler_mem p (atoms_specTerm p) _ fun _ h h' _ => (h' (three h)).elim

variable {p} in
/-- Values of permitted programs on permitted arguments are permitted. -/
theorem appList_mem {f c : A} {as : List A} (hf : f ∈ p.permitted)
    (has : ∀ a ∈ as, a ∈ p.permitted) (h : c ∈ appList p f as) : c ∈ p.permitted := by
  induction as generalizing f with
  | nil => exact (Part.mem_some_iff.mp h) ▸ hf
  | cons a as ih =>
    obtain ⟨g, hg, h⟩ := Part.mem_bind_iff.mp h
    exact ih (p.app_mem hf (has a List.mem_cons_self) hg)
      (fun b hb => has b (List.mem_cons_of_mem _ hb)) h

@[permitted_rule] theorem constAt_mem {a : A} (ha : a ∈ p.permitted) : constAt p a ∈ p.permitted :=
  RelativePCA.kApply_mem ha

@[permitted_rule] theorem compAt_mem {b a : A} (hb : b ∈ p.permitted) (ha : a ∈ p.permitted) :
    compAt p b a ∈ p.permitted :=
  appList_mem (compCode_mem p) (by simpa using ⟨hb, ha⟩) (app_compCode p b a ▸ Part.mem_some _)

@[permitted_rule] theorem specAt_mem {t a : A} (ht : t ∈ p.permitted) (ha : a ∈ p.permitted) :
    specAt p t a ∈ p.permitted :=
  appList_mem (specCode_mem p) (by simpa using ⟨ht, ha⟩) (app_specCode p t a ▸ Part.mem_some _)

/-- **Proposition 40.1** (uniform relative compilers). -/
theorem uniform_compilers :
    (constCode p ∈ p.permitted ∧ compCode p ∈ p.permitted ∧ specCode p ∈ p.permitted) ∧
    (∀ a, p.app (constCode p) a = Part.some (constAt p a) ∧ constAt p a = p.kApply a ∧
      ∀ x, p.app (constAt p a) x = Part.some a) ∧
    (∀ b a, appList p (compCode p) [b, a] = Part.some (compAt p b a) ∧
      ∀ x, p.app (compAt p b a) x = (p.app a x).bind fun y => p.app b y) ∧
    (∀ t a, appList p (specCode p) [t, a] = Part.some (specAt p t a) ∧
      ∀ x, p.app (specAt p t a) x = p.app t (p.pair a x)) ∧
    ∀ b ∈ p.permitted, ∀ a ∈ p.permitted,
      constAt p a ∈ p.permitted ∧ compAt p b a ∈ p.permitted ∧ specAt p b a ∈ p.permitted :=
  ⟨⟨constCode_mem p, compCode_mem p, specCode_mem p⟩,
    fun a => ⟨app_constCode p a, rfl, app_constAt p a⟩,
    fun b a => ⟨app_compCode p b a, app_compAt p b a⟩,
    fun t a => ⟨app_specCode p t a, app_specAt p t a⟩,
    fun _ hb _ ha => ⟨constAt_mem p ha, compAt_mem p hb ha, specAt_mem p hb ha⟩⟩

/-! ## Theorem 40.8: delayed relative recursion -/

/-- The body `(z z) x`. -/
def delayTerm : Term A (Fin 2) := .app (.app (.var 0) (.var 0)) (.var 1)

/-- `d = [z][x] (z z) x`. -/
def delay : A := compiler p 1 delayTerm [0] fun _ => p.k

/-- `d z = [x] (z z) x`, defined even when `z z` is not. -/
def delayAt (z : A) : A := p.abstract 1 (setList (fun _ => p.k) [0] [z]) delayTerm

theorem app_delay (z : A) : p.app (delay p) z = Part.some (delayAt p z) :=
  app_compiler p 1 delayTerm 0 [] _ z

theorem app_delayAt (z x : A) : p.app (delayAt p z) x = (p.app z z).bind fun f => p.app f x := by
  simp [delayAt, p.app_abstract, setList, delayTerm, PartialCombinatoryAlgebra.evaluate]

theorem atoms_delayTerm : RelativePCA.AtomsIn p.permitted (delayTerm (A := A)) :=
  ⟨⟨trivial, trivial⟩, trivial⟩

@[permitted_rule] theorem delay_mem : delay p ∈ p.permitted :=
  compiler_mem p (atoms_delayTerm p) _ fun _ h h' _ => (h' (two h)).elim

/-- The body `t (d z)`, with `t` the variable `0` and `z` the variable `1`. -/
def stepTerm : Term A (Fin 2) := .app (.var 0) (.app (.atom (delay p)) (.var 1))

/-- `g_t = [z] t (d z)`. -/
def stepAt (t : A) : A := p.abstract 1 (Function.update (fun _ => p.k) 0 t) (stepTerm p)

theorem app_stepAt (t z : A) : p.app (stepAt p t) z = p.app t (delayAt p z) := by
  simp [stepAt, p.app_abstract, stepTerm, PartialCombinatoryAlgebra.evaluate, app_delay]

/-- `rec(t) = d g_t`. -/
def recAt (t : A) : A := delayAt p (stepAt p t)

/-- `rec(t)` is the defined value of the application `d g_t`. -/
theorem app_delay_stepAt (t : A) : p.app (delay p) (stepAt p t) = Part.some (recAt p t) :=
  app_delay p _

/-- **The recursion equation** `r x ≃ (t r) x`, with the exact domain. -/
theorem app_recAt (t x : A) :
    p.app (recAt p t) x = (p.app t (recAt p t)).bind fun f => p.app f x := by
  rw [recAt, app_delayAt, app_stepAt]

/-- The recursion compiler `[t] d ([z] t (d z))`. -/
def recCode : A :=
  p.abstract 0 (fun _ => p.k) (.app (.atom (delay p)) (p.abstractTerm 1 (stepTerm p)))

theorem app_recCode (t : A) : p.app (recCode p) t = Part.some (recAt p t) := by
  rw [recCode, p.app_abstract, PartialCombinatoryAlgebra.evaluate, p.evaluate_abstractTerm]
  simp only [PartialCombinatoryAlgebra.evaluate, Part.bind_some]
  exact app_delay_stepAt p t

theorem atoms_stepTerm : RelativePCA.AtomsIn p.permitted (stepTerm p) :=
  ⟨trivial, delay_mem p, trivial⟩

@[permitted_rule] theorem recCode_mem : recCode p ∈ p.permitted :=
  RelativePCA.abstract_mem _ (fun _ => p.k_mem)
    ⟨delay_mem p, atoms_abstractTerm p 1 (atoms_stepTerm p)⟩

@[permitted_rule] theorem recAt_mem {t : A} (ht : t ∈ p.permitted) : recAt p t ∈ p.permitted :=
  p.app_mem (recCode_mem p) ht (app_recCode p t ▸ Part.mem_some _)

/-- `r_z`, for `t_z = [r] h ⟨z, r⟩`. -/
def recParamAt (h z : A) : A := recAt p (specAt p h z)

/-- The parametrized compiler `[h][z] rec ([r] h ⟨z, r⟩)`. -/
def recParamCode : A :=
  p.abstract 0 (fun _ => p.k) (p.abstractTerm 1
    (.app (.atom (recCode p)) (.app (.app (.atom (specCode p)) (.var 0)) (.var 1)) :
      Term A (Fin 2)))

theorem app_recParamCode (h z : A) :
    appList p (recParamCode p) [h, z] = Part.some (recParamAt p h z) := by
  have e := app_specCode p h z
  simp only [appList, Part.bind_some_right] at e
  simp [appList, recParamCode, p.app_abstract, PartialCombinatoryAlgebra.evaluate, e,
    app_recCode, recParamAt]

/-- **The parametrized equation** `r_z x ≃ (h ⟨z, r_z⟩) x`. The parameter `z` is ambient data. -/
theorem app_recParamAt (h z x : A) :
    p.app (recParamAt p h z) x =
      (p.app h (p.pair z (recParamAt p h z))).bind fun f => p.app f x := by
  rw [recParamAt, app_recAt, app_specAt]

@[permitted_rule] theorem recParamCode_mem : recParamCode p ∈ p.permitted :=
  RelativePCA.abstract_mem _ (fun _ => p.k_mem) (atoms_abstractTerm p 1
    ⟨recCode_mem p, ⟨specCode_mem p, trivial⟩, trivial⟩)

/-- **Theorem 40.8** (delayed relative recursion). -/
theorem delayed_recursion :
    (∃ c ∈ p.permitted, ∀ t : A, p.app c t = Part.some (recAt p t)) ∧
    (∀ t x, p.app (recAt p t) x = (p.app t (recAt p t)).bind fun f => p.app f x) ∧
    (∀ t ∈ p.permitted, recAt p t ∈ p.permitted) ∧
    ∃ c ∈ p.permitted, ∀ h z, ∃ r, appList p c [h, z] = Part.some r ∧
      ∀ x, p.app r x = (p.app h (p.pair z r)).bind fun f => p.app f x :=
  ⟨⟨_, recCode_mem p, app_recCode p⟩, app_recAt p, fun _ => recAt_mem p,
    ⟨_, recParamCode_mem p, fun h z => ⟨_, app_recParamCode p h z, app_recParamAt p h z⟩⟩⟩

/-! ### Remark 40.9 -/

/-- **Remark 40.9.** The raw equation `r = t r` does not follow. In an algebra with an undefined
application there is `t` with `t r` undefined. -/
theorem exists_not_mem_app_recAt {a b : A} (h : p.app a b = Part.none) :
    ∃ t, p.app t (recAt p t) = Part.none ∧ ∀ x, p.app (recAt p t) x = Part.none := by
  let t := p.abstract () (fun _ => p.k) (.app (.atom a) (.atom b))
  have ht (x : A) : p.app t x = Part.none := by
    simp [t, p.app_abstract, PartialCombinatoryAlgebra.evaluate, h]
  exact ⟨t, ht _, fun x => by rw [app_recAt, ht, Part.bind_none]⟩

/-- **Remark 40.9.** `r` need not name an element of a given presentation. The successor program
tracks the successor of the natural numbers, and its recursion `r` names no number. -/
theorem recAt_succ_ne_numeral [Nontrivial A] (n : ℕ) :
    recAt p (Programs.succCode p) ≠ Programs.numeral p n := by
  intro h
  have k (x : A) : p.app (Programs.numeral p n) x = p.app (Programs.numeral p (n + 1)) x := by
    rw [← h, app_recAt, Programs.app_succCode, Part.bind_some, h]
    rfl
  cases n with
  | zero =>
    have e := k p.k
    rw [← Programs.app_first, ← Programs.app_first, Programs.app_first_numeral,
      Programs.app_first_numeral] at e
    have e' := congrArg (fun a => Programs.app₂ p a (Programs.numeral p 0) (Programs.numeral p 1))
      (Part.some_injective e)
    simp only [Programs.app₂_bit] at e'
    exact absurd (Programs.numeral_injective p (Part.some_injective e')) (by decide)
  | succ m =>
    have e := k p.falsehood
    rw [← Programs.app_second, ← Programs.app_second, Programs.app_second_numeral_succ,
      Programs.app_second_numeral_succ] at e
    exact absurd (Programs.numeral_injective p (Part.some_injective e)) (by omega)

end Compilers

/-! ## The optional weak convention -/

/-- A relative partial combinatory algebra with the one-directional application law: if `ac(bc)` is
defined then `sabc` is defined and equal to it. Here `≤` is the order on partial elements. -/
structure WeakRelativePCA (A : Type u) where
  /-- Partial application. -/
  app : A → A → Part A
  /-- The constant combinator. -/
  k : A
  /-- The distributing combinator. -/
  s : A
  k_total : ∀ a, (app k a).Dom
  s_total : ∀ a b, ((app s a).bind fun sa => app sa b).Dom
  k_rule : ∀ a b, (app k a).bind (fun ka => app ka b) = Part.some a
  s_rule : ∀ a b c, ((app a c).bind fun ac => (app b c).bind fun bc => app ac bc) ≤
    ((app s a).bind fun sa => app sa b).bind fun sab => app sab c
  /-- The permitted trackers. -/
  permitted : Set A
  k_mem : k ∈ permitted
  s_mem : s ∈ permitted
  app_mem : ∀ {a b c : A}, a ∈ permitted → b ∈ permitted → c ∈ app a b → c ∈ permitted

/-- The primary convention implies the weak one. -/
def Compilers.weak {A : Type u} (p : RelativePCA A) : WeakRelativePCA A where
  app := p.app
  k := p.k
  s := p.s
  k_total := p.k_total
  s_total := p.s_total₂
  k_rule := p.k_rule
  s_rule a b c := (p.s_rule a b c).ge
  permitted := p.permitted
  k_mem := p.k_mem
  s_mem := p.s_mem
  app_mem := p.app_mem

namespace WeakRelativePCA

variable {A : Type u} (p : WeakRelativePCA A) {V : Type v}

theorem eq_some_of_le {o : Part A} {a : A} (h : Part.some a ≤ o) : o = Part.some a :=
  Part.eq_some_iff.mpr (h a (Part.mem_some a))

/-- The value `k a`. -/
def kApply (a : A) : A := (p.app p.k a).get (p.k_total a)

theorem app_k (a : A) : p.app p.k a = Part.some (p.kApply a) := (Part.some_get _).symm

@[simp] theorem app_kApply (a b : A) : p.app (p.kApply a) b = Part.some a := by
  have h := p.k_rule a b
  rwa [app_k, Part.bind_some] at h

/-- The value `s a b`. -/
def sApply (a b : A) : A := ((p.app p.s a).bind fun sa => p.app sa b).get (p.s_total a b)

theorem app_s (a b : A) :
    ((p.app p.s a).bind fun sa => p.app sa b) = Part.some (p.sApply a b) := (Part.some_get _).symm

theorem le_app_sApply (a b c : A) :
    ((p.app a c).bind fun ac => (p.app b c).bind fun bc => p.app ac bc) ≤
      p.app (p.sApply a b) c := by
  have h := p.s_rule a b c
  rwa [app_s, Part.bind_some] at h

/-- The identity `s k k`. -/
def identity : A := p.sApply p.k p.k

@[simp] theorem app_identity (a : A) : p.app p.identity a = Part.some a := by
  refine eq_some_of_le (le_trans (le_of_eq ?_) (p.le_app_sApply p.k p.k a))
  simp [app_k]

/-- Strict evaluation of an expression. -/
def evaluate (env : V → A) : Term A V → Part A
  | .atom a => .some a
  | .var x => .some (env x)
  | .app f x => (evaluate env f).bind fun f => (evaluate env x).bind (p.app f)

section

variable [DecidableEq V]

/-- Bracket abstraction, with the clauses of Lemma 38.11. -/
def abstract (x : V) (env : V → A) : Term A V → A
  | .atom a => p.kApply a
  | .var y => if y = x then p.identity else p.kApply (env y)
  | .app f a => p.sApply (abstract x env f) (abstract x env a)

/-- Bracket abstraction as an expression. -/
def abstractTerm (x : V) : Term A V → Term A V
  | .atom a => .app (.atom p.k) (.atom a)
  | .var y => if y = x then .atom p.identity else .app (.atom p.k) (.var y)
  | .app f a => .app (.app (.atom p.s) (abstractTerm x f)) (abstractTerm x a)

@[simp] theorem evaluate_abstractTerm (x : V) (env : V → A) (t : Term A V) :
    p.evaluate env (p.abstractTerm x t) = Part.some (p.abstract x env t) := by
  induction t with
  | atom a => simp [abstractTerm, evaluate, abstract, app_k]
  | var y => by_cases h : y = x <;> simp [abstractTerm, abstract, evaluate, h, app_k]
  | app f a hf ha => simpa [abstractTerm, abstract, evaluate, hf, ha] using p.app_s _ _

/-- **Abstraction under the weak law**: if `t[b/x]` is defined, then `([x]t) b` is defined and equal
to it. -/
theorem evaluate_le_app_abstract (x : V) (env : V → A) (t : Term A V) (b : A) :
    p.evaluate (Function.update env x b) t ≤ p.app (p.abstract x env t) b := by
  induction t with
  | atom a => simp [evaluate, abstract]
  | var y => by_cases h : y = x <;> simp [evaluate, abstract, h]
  | app f a hf ha =>
    refine le_trans (fun d hd => ?_) (p.le_app_sApply _ _ b)
    obtain ⟨g, hg, hd⟩ := Part.mem_bind_iff.mp hd
    obtain ⟨c, hc, hd⟩ := Part.mem_bind_iff.mp hd
    exact Part.mem_bind_iff.mpr ⟨g, hf g hg, Part.mem_bind_iff.mpr ⟨c, ha c hc, hd⟩⟩

theorem app_abstract_of_evaluate {x : V} {env : V → A} {t : Term A V} {b c : A}
    (h : p.evaluate (Function.update env x b) t = Part.some c) :
    p.app (p.abstract x env t) b = Part.some c :=
  eq_some_of_le (h ▸ p.evaluate_le_app_abstract x env t b)

theorem kApply_mem {a : A} (ha : a ∈ p.permitted) : p.kApply a ∈ p.permitted :=
  p.app_mem p.k_mem ha (Part.get_mem _)

theorem sApply_mem {a b : A} (ha : a ∈ p.permitted) (hb : b ∈ p.permitted) :
    p.sApply a b ∈ p.permitted := by
  obtain ⟨c, hc, h⟩ := Part.mem_bind_iff.mp (Part.get_mem (p.s_total a b))
  exact p.app_mem (p.app_mem p.s_mem ha hc) hb h

theorem identity_mem : p.identity ∈ p.permitted := p.sApply_mem p.k_mem p.k_mem

theorem abstract_mem (x : V) {env : V → A} (henv : ∀ y, env y ∈ p.permitted) {t : Term A V}
    (ht : RelativePCA.AtomsIn p.permitted t) : p.abstract x env t ∈ p.permitted := by
  induction t with
  | atom a => exact p.kApply_mem ht
  | var y =>
    by_cases h : y = x
    · simp only [abstract, h, ite_true]; exact p.identity_mem
    · simp only [abstract, h, ite_false]; exact p.kApply_mem (henv y)
  | app f a ihf iha => exact p.sApply_mem (ihf ht.1) (iha ht.2)

theorem atoms_abstractTerm (x : V) {t : Term A V} (ht : RelativePCA.AtomsIn p.permitted t) :
    RelativePCA.AtomsIn p.permitted (p.abstractTerm x t) := by
  induction t with
  | atom a => exact ⟨p.k_mem, ht⟩
  | var y =>
    by_cases h : y = x
    · simp only [abstractTerm, h, ite_true]; exact p.identity_mem
    · simp only [abstractTerm, h, ite_false]; exact ⟨p.k_mem, trivial⟩
  | app f a ihf iha => exact ⟨⟨p.s_mem, ihf ht.1⟩, iha ht.2⟩

end

/-! ### Compilers and recursion under the weak law -/

/-- `comp(b, a) = [x] b (a x)`. -/
def compAt (b a : A) : A :=
  p.abstract () (fun _ => p.k) (.app (.atom b) (.app (.atom a) (.var ())))

/-- The composition equation from right-hand definedness. -/
theorem le_app_compAt (b a x : A) :
    ((p.app a x).bind fun y => p.app b y) ≤ p.app (p.compAt b a) x := by
  refine le_trans (le_of_eq ?_) (p.evaluate_le_app_abstract _ _ _ _)
  simp [evaluate]

/-- `d = [z][x] (z z) x`. -/
def delay : A := p.abstract 0 (fun _ => p.k) (p.abstractTerm 1
  (.app (.app (.var 0) (.var 0)) (.var 1) : Term A (Fin 2)))

/-- `d z`. -/
def delayAt (z : A) : A := p.abstract 1 (Function.update (fun _ => p.k) 0 z)
  (.app (.app (.var 0) (.var 0)) (.var 1) : Term A (Fin 2))

/-- `d z` is defined for every `z`. -/
theorem app_delay (z : A) : p.app p.delay z = Part.some (p.delayAt z) :=
  p.app_abstract_of_evaluate (p.evaluate_abstractTerm _ _ _)

theorem le_app_delayAt (z x : A) :
    ((p.app z z).bind fun f => p.app f x) ≤ p.app (p.delayAt z) x := by
  refine le_trans (le_of_eq ?_) (p.evaluate_le_app_abstract _ _ _ _)
  simp [evaluate]

theorem delay_mem : p.delay ∈ p.permitted :=
  p.abstract_mem _ (fun _ => p.k_mem) (p.atoms_abstractTerm 1 ⟨⟨trivial, trivial⟩, trivial⟩)

/-- The body `t (d z)`. -/
def stepTerm : Term A (Fin 2) := .app (.var 0) (.app (.atom p.delay) (.var 1))

/-- `g_t = [z] t (d z)`. -/
def stepAt (t : A) : A := p.abstract 1 (Function.update (fun _ => p.k) 0 t) p.stepTerm

theorem le_app_stepAt (t z : A) : p.app t (p.delayAt z) ≤ p.app (p.stepAt t) z := by
  refine le_trans (le_of_eq ?_) (p.evaluate_le_app_abstract _ _ _ _)
  simp [evaluate, stepTerm, app_delay]

/-- `rec(t) = d g_t`. -/
def recAt (t : A) : A := p.delayAt (p.stepAt t)

/-- **Exactness under the optional weak convention.** If `(t r) x` is defined, then `r x` is defined
and equal to it. The converse definedness implication is not asserted. -/
theorem le_app_recAt (t x : A) :
    ((p.app t (p.recAt t)).bind fun f => p.app f x) ≤ p.app (p.recAt t) x := by
  refine le_trans (fun d hd => ?_) (p.le_app_delayAt (p.stepAt t) x)
  obtain ⟨f, hf, hd⟩ := Part.mem_bind_iff.mp hd
  exact Part.mem_bind_iff.mpr ⟨f, p.le_app_stepAt t _ f hf, hd⟩

/-- The recursion compiler. -/
def recCode : A :=
  p.abstract 0 (fun _ => p.k) (.app (.atom p.delay) (p.abstractTerm 1 p.stepTerm))

/-- The compiler is total on ambient inputs. -/
theorem app_recCode (t : A) : p.app p.recCode t = Part.some (p.recAt t) := by
  refine p.app_abstract_of_evaluate ?_
  rw [evaluate, evaluate_abstractTerm]
  simp only [evaluate, Part.bind_some]
  exact p.app_delay _

theorem recCode_mem : p.recCode ∈ p.permitted :=
  p.abstract_mem _ (fun _ => p.k_mem)
    ⟨p.delay_mem, p.atoms_abstractTerm 1 ⟨trivial, p.delay_mem, trivial⟩⟩

theorem recAt_mem {t : A} (ht : t ∈ p.permitted) : p.recAt t ∈ p.permitted :=
  p.app_mem p.recCode_mem ht (p.app_recCode t ▸ Part.mem_some _)

end WeakRelativePCA

/-! ## Implemented maps with their trackers -/

namespace Relative

open CategoryTheory CategoryTheory.Limits
open EffectiveTopos EffectiveTopos.RealizabilityObject EffectiveTopos.Assembly
open IndexedLogic InternalLogic

variable {A : Type u} {p : RelativePCA A}

/-- An implemented map between presentations `q_X : P_X ↠ X` and `q_Y : P_Y ↠ Y`. It retains the
name transformation `f̂ : P_X → P_Y` and its permitted tracker `t`, with `q_Y f̂ = f q_X` and
`t ε_X(x) = ε_Y(f̂ x)`. -/
structure ImplementedMap {V W : Assembly.{u, max u v} p} {X Y : RealizabilityObject.{u, max u v} p}
    (qX : quotientObject V ⟶ X) (qY : quotientObject W ⟶ Y) (f : X ⟶ Y) where
  /-- The transformation of names. -/
  map : V ⟶ W
  /-- The tracker. -/
  code : A
  code_mem : code ∈ p.permitted
  app_code : ∀ x, p.app code (realizer V x) = Part.some (realizer W (map x))
  square : quotientMap map ≫ qY = qX ≫ f

/-- A map of partitioned assemblies has a permitted tracker on the naming maps. -/
theorem exists_tracker {V W : Assembly.{u, max u v} p} [IsPartitioned W] (f : V ⟶ W) :
    ∃ t ∈ p.permitted, ∀ x, p.app t (realizer V x) = Part.some (realizer W (f x)) := by
  obtain ⟨t, ht, h⟩ := f.tracked
  refine ⟨t, ht, fun x => ?_⟩
  obtain ⟨b, hb, hx⟩ := h _ x (realizer_spec V x)
  exact Part.eq_some_iff.mpr ((realizer_eq hx) ▸ hb)

/-- A function with a tracker on the naming maps is a map of partitioned assemblies. -/
def homOfTracker {V W : Assembly.{u, max u v} p} [IsPartitioned V] (f : V → W)
    (h : ∃ t ∈ p.permitted, ∀ x, p.app t (realizer V x) = Part.some (realizer W (f x))) :
    V ⟶ W where
  toFun := f
  tracked := by
    obtain ⟨t, ht, h⟩ := h
    exact ⟨t, ht, fun a x ha => ⟨_, by rw [realizer_eq ha, h]; exact Part.mem_some _,
      realizer_spec W _⟩⟩

namespace ImplementedMap

variable {V W U : Assembly.{u, max u v} p} {X Y Z : RealizabilityObject.{u, max u v} p}
variable {qX : quotientObject V ⟶ X} {qY : quotientObject W ⟶ Y} {qZ : quotientObject U ⟶ Z}

/-- A lift of names extends to an implemented map. -/
theorem exists_of_map [IsPartitioned W] {f : X ⟶ Y} (h : V ⟶ W)
    (hh : quotientMap h ≫ qY = qX ≫ f) : ∃ F : ImplementedMap qX qY f, F.map = h := by
  obtain ⟨t, ht, k⟩ := exists_tracker h
  exact ⟨⟨h, t, ht, k, hh⟩, rfl⟩

/-- Every map has an implementation between partitioned presentations. -/
theorem nonempty_implementedMap [IsPartitioned V] [IsPartitioned W] [IsRegularEpi qY]
    (f : X ⟶ Y) : Nonempty (ImplementedMap qX qY f) := by
  obtain ⟨u, hu⟩ := regularProjective_quotientObject V qY (qX ≫ f)
  obtain ⟨h, rfl⟩ := embedding_full u
  exact ⟨(exists_of_map h hu).choose⟩

/-- The identity, with tracker `i`. -/
def refl : ImplementedMap qX qX (𝟙 X) where
  map := 𝟙 V
  code := p.identity
  code_mem := RelativePCA.identity_mem
  app_code _ := p.app_identity _
  square := (congrArg (· ≫ qX) (embedding.map_id V)).trans
    ((Category.id_comp _).trans (Category.comp_id _).symm)

/-- **Composition of implementations uses the compiler of Proposition 40.1.** -/
def comp {f : X ⟶ Y} {g : Y ⟶ Z} (F : ImplementedMap qX qY f) (G : ImplementedMap qY qZ g) :
    ImplementedMap qX qZ (f ≫ g) where
  map := F.map ≫ G.map
  code := Compilers.compAt p G.code F.code
  code_mem := Compilers.compAt_mem p G.code_mem F.code_mem
  app_code x := by
    rw [Compilers.app_compAt, F.app_code, Part.bind_some, G.app_code]
    rfl
  square := by
    rw [quotientMap_comp, Category.assoc, G.square, ← Category.assoc, F.square, Category.assoc]

/-- The names determine the denotation. -/
theorem denotes_unique [Epi qX] {f g : X ⟶ Y} (F : ImplementedMap qX qY f)
    (G : ImplementedMap qX qY g) (h : F.map = G.map) : f = g :=
  (cancel_epi qX).mp (by rw [← F.square, ← G.square, h])

/-- **Equality of denotations is witnessed through the kernel pair of the target.** -/
theorem denotes_eq_iff [Epi qX] {f g : X ⟶ Y} (F : ImplementedMap qX qY f)
    (G : ImplementedMap qX qY g) : f = g ↔ ∃ w : quotientObject V ⟶ pullback qY qY,
      w ≫ pullback.fst qY qY = quotientMap F.map ∧ w ≫ pullback.snd qY qY = quotientMap G.map := by
  constructor
  · rintro rfl
    exact ⟨pullback.lift _ _ (F.square.trans G.square.symm), pullback.lift_fst _ _ _,
      pullback.lift_snd _ _ _⟩
  · rintro ⟨w, h₁, h₂⟩
    refine (cancel_epi qX).mp ?_
    rw [← F.square, ← G.square, ← h₁, ← h₂, Category.assoc, Category.assoc, pullback.condition]

/-- The witness is a tracked transformation into the names of any partitioned presentation of the
kernel pair. -/
theorem exists_kernel_witness [IsPartitioned V] {f : X ⟶ Y} (F G : ImplementedMap qX qY f)
    {K : Assembly.{u, max u v} p} [IsPartitioned K] (c : quotientObject K ⟶ pullback qY qY)
    [IsRegularEpi c] : ∃ (w : V ⟶ K) (t : A), t ∈ p.permitted ∧
      (∀ x, p.app t (realizer V x) = Part.some (realizer K (w x))) ∧
      quotientMap w ≫ c ≫ pullback.fst qY qY = quotientMap F.map ∧
      quotientMap w ≫ c ≫ pullback.snd qY qY = quotientMap G.map := by
  obtain ⟨l, hl⟩ := regularProjective_quotientObject V c
    (pullback.lift _ _ (F.square.trans G.square.symm))
  obtain ⟨w, rfl⟩ := embedding_full l
  obtain ⟨t, ht, k⟩ := exists_tracker w
  refine ⟨w, t, ht, k, ?_, ?_⟩ <;> rw [← Category.assoc, hl]
  · exact pullback.lift_fst _ _ _
  · exact pullback.lift_snd _ _ _

end ImplementedMap

end Relative

end EffectiveDomainTheory
