import EffectiveDomainTheory.Overtness
import EffectiveDomainTheory.IndexedLogic
import EffectiveTopos.Topos.QuantifierSubstitution

/-!
# Finitary positive-geometric signatures and their internal models (Part I, §5.4)

§5.4 fixes "a finitary positive-geometric signature with specified carrier sorts, total
operations, ordinary relations, and positive relations. Some carrier sorts may be designated
searchable. A positive relation is interpreted by a Σ-classifier."

This file gives the syntax and the internal semantics in any regular category `C` with chosen
finite products and finite joins of subobjects (`SubobjectJoins`). `Σ` is a subobject `σ` of an
object `Ω` representing subobjects. The joins are only required to be least upper bounds for
the order of subobjects. In `RT(B, A)` they are the Heyting joins of EffectiveTopos, and no
coproduct structure is chosen.

* `Signature`: sorts, operations with their arities, ordinary relations, positive relations,
  and the designated searchable sorts. Arities are finite lists of sorts.
* `Var`, `Term`, `Formula`: positive-geometric formulas, built from equality of terms,
  ordinary and positive atoms, `⊤`, `⊥`, `∧`, `∨` and `∃`. `Theory` adds axiom sequents.
* `ctx X Γ`: the context `X_{s₁} × ⋯ × X_{sₙ}`, with the head of the list as the last factor,
  so that `∃` over the head variable is the existential along the first projection.
  `tuple`, `ctxMap`.
* `Structure`, `Term.interp`, `Formula.interp`: the interpretation. Equality is the equalizer;
  atoms are pulled back along the tuple of their arguments.
* `Model T ρ σ`: an internal model, with positive relations Σ-classified, designated
  searchable carriers overt and every axiom valid. `Structure.Hom`: carrier maps preserving
  the operations and both kinds of relations. `Model.category`.
* `Structure.transport`, `Formula.interp_transport`, `Model.transport`, `Model.transportIso`:
  a model can be moved along isomorphisms of its carriers.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v

namespace EffectiveDomainTheory.PositiveGeometric

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory EffectiveTopos.Partiality IndexedLogic

/-! ## Syntax -/

/-- A finitary positive-geometric signature (§5.4). -/
structure Signature where
  /-- The carrier sorts. -/
  Sorts : Type
  /-- The total operations. -/
  Op : Type
  opArity : Op → List Sorts
  opSort : Op → Sorts
  /-- The ordinary relations, interpreted with proof names. -/
  Rel : Type
  relArity : Rel → List Sorts
  /-- The positive relations, interpreted by Σ-classifiers. -/
  PosRel : Type
  posArity : PosRel → List Sorts
  /-- The designated searchable sorts. -/
  searchable : Sorts → Prop

/-- A variable of sort `s` in the context `Γ`. -/
inductive Var {S : Type} : List S → S → Type
  | zero {Γ : List S} {s : S} : Var (s :: Γ) s
  | succ {Γ : List S} {s t : S} : Var Γ s → Var (t :: Γ) s

variable (Sig : Signature)

/-- Terms in the context `Γ`. -/
inductive Term (Γ : List Sig.Sorts) : Sig.Sorts → Type
  | var {s : Sig.Sorts} : Var Γ s → Term Γ s
  | op (ω : Sig.Op) : ((t : Sig.Sorts) → Var (Sig.opArity ω) t → Term Γ t) →
      Term Γ (Sig.opSort ω)

/-- An assignment of terms to the variables of `Δ`, in the context `Γ`. -/
abbrev Args (Γ Δ : List Sig.Sorts) := (t : Sig.Sorts) → Var Δ t → Term Sig Γ t

/-- Positive-geometric formulas in the context `Γ`. -/
inductive Formula : List Sig.Sorts → Type
  | eq {Γ : List Sig.Sorts} {s : Sig.Sorts} : Term Sig Γ s → Term Sig Γ s → Formula Γ
  | rel {Γ : List Sig.Sorts} (R : Sig.Rel) : Args Sig Γ (Sig.relArity R) → Formula Γ
  | pos {Γ : List Sig.Sorts} (R : Sig.PosRel) : Args Sig Γ (Sig.posArity R) → Formula Γ
  | top {Γ : List Sig.Sorts} : Formula Γ
  | bot {Γ : List Sig.Sorts} : Formula Γ
  | conj {Γ : List Sig.Sorts} : Formula Γ → Formula Γ → Formula Γ
  | disj {Γ : List Sig.Sorts} : Formula Γ → Formula Γ → Formula Γ
  /-- `∃ x : s. φ`, binding the head variable. -/
  | ex {Γ : List Sig.Sorts} (s : Sig.Sorts) : Formula (s :: Γ) → Formula Γ

/-- A theory: a signature with finitely presented axiom sequents `φ ⊢_Γ ψ`. -/
structure Theory extends Signature where
  Axiom : Type
  axiomCtx : Axiom → List Sorts
  premise : (a : Axiom) → Formula toSignature (axiomCtx a)
  conclusion : (a : Axiom) → Formula toSignature (axiomCtx a)

/-! ## Contexts as products -/

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
variable {S : Type}

/-- `ctx X Γ = X_{sₙ} × ⋯ × X_{s₁}` for `Γ = [s₁, …, sₙ]`, the head as the last factor. -/
def ctx (X : S → C) : List S → C
  | [] => 𝟙_ C
  | s :: Γ => ctx X Γ ⊗ X s

@[simp] theorem ctx_nil (X : S → C) : ctx X [] = 𝟙_ C := rfl

@[simp] theorem ctx_cons (X : S → C) (s : S) (Γ : List S) : ctx X (s :: Γ) = ctx X Γ ⊗ X s := rfl

/-- The projection to a variable. -/
def Var.proj {X : S → C} : {Γ : List S} → {s : S} → Var Γ s → (ctx X Γ ⟶ X s)
  | _, _, .zero => snd _ _
  | _, _, .succ v => fst _ _ ≫ v.proj

@[simp] theorem Var.proj_zero {X : S → C} {Γ : List S} {s : S} :
    (Var.zero : Var (s :: Γ) s).proj (X := X) = snd _ _ := rfl

@[simp] theorem Var.proj_succ {X : S → C} {Γ : List S} {s t : S} (v : Var Γ s) :
    (Var.succ v : Var (t :: Γ) s).proj (X := X) = fst _ _ ≫ v.proj := rfl

/-- Pairing into a context. -/
def tuple {X : S → C} {Z : C} : (Δ : List S) → ((t : S) → Var Δ t → (Z ⟶ X t)) →
    (Z ⟶ ctx X Δ)
  | [], _ => toUnit Z
  | s :: Δ, f => lift (tuple Δ fun t v => f t v.succ) (f s .zero)

@[reassoc (attr := simp)]
theorem tuple_proj {X : S → C} {Z : C} :
    {Δ : List S} → (f : (t : S) → Var Δ t → (Z ⟶ X t)) → {t : S} → (v : Var Δ t) →
      tuple Δ f ≫ v.proj = f t v
  | _ :: _, _, _, .zero => lift_snd _ _
  | _ :: _, f, _, .succ v => by
    rw [Var.proj_succ, tuple, lift_fst_assoc]
    exact tuple_proj (fun t v => f t v.succ) v

theorem ctx_hom_ext {X : S → C} {Z : C} :
    {Δ : List S} → {f g : Z ⟶ ctx X Δ} → (∀ t (v : Var Δ t), f ≫ v.proj = g ≫ v.proj) → f = g
  | [], _, _, _ => toUnit_unique _ _
  | _ :: _, _, _, h => CartesianMonoidalCategory.hom_ext _ _
      (ctx_hom_ext fun t v => by simpa only [Var.proj_succ, Category.assoc] using h t v.succ)
      (h _ .zero)

theorem comp_tuple {X : S → C} {Z Z' : C} (g : Z' ⟶ Z) {Δ : List S}
    (f : (t : S) → Var Δ t → (Z ⟶ X t)) :
    g ≫ tuple Δ f = tuple Δ fun t v => g ≫ f t v :=
  ctx_hom_ext fun t v => by simp

/-- The map of contexts induced by carrier maps. -/
def ctxMap {X Y : S → C} (h : ∀ s, X s ⟶ Y s) (Γ : List S) : ctx X Γ ⟶ ctx Y Γ :=
  tuple Γ fun t v => v.proj ≫ h t

@[reassoc (attr := simp)]
theorem ctxMap_proj {X Y : S → C} (h : ∀ s, X s ⟶ Y s) {Γ : List S} {t : S} (v : Var Γ t) :
    ctxMap h Γ ≫ v.proj = v.proj ≫ h t :=
  tuple_proj _ v

theorem ctxMap_id (X : S → C) (Γ : List S) : ctxMap (fun s => 𝟙 (X s)) Γ = 𝟙 _ :=
  ctx_hom_ext fun t v => by simp

theorem ctxMap_comp {X Y Z : S → C} (h : ∀ s, X s ⟶ Y s) (k : ∀ s, Y s ⟶ Z s) (Γ : List S) :
    ctxMap (fun s => h s ≫ k s) Γ = ctxMap h Γ ≫ ctxMap k Γ :=
  ctx_hom_ext fun t v => by simp

theorem ctxMap_cons {X Y : S → C} (h : ∀ s, X s ⟶ Y s) (s : S) (Γ : List S) :
    ctxMap h (s :: Γ) = ctxMap h Γ ⊗ₘ h s := by
  refine ctx_hom_ext fun t v => ?_
  rw [ctxMap_proj]
  cases v with
  | zero => simp
  | succ v => simp

theorem tuple_ctxMap {X Y : S → C} {Z : C} (h : ∀ s, X s ⟶ Y s) {Δ : List S}
    (f : (t : S) → Var Δ t → (Z ⟶ X t)) :
    tuple Δ f ≫ ctxMap h Δ = tuple Δ fun t v => f t v ≫ h t :=
  ctx_hom_ext fun t v => by simp

instance {X Y : S → C} (h : ∀ s, X s ⟶ Y s) [∀ s, IsIso (h s)] (Γ : List S) :
    IsIso (ctxMap h Γ) :=
  ⟨ctxMap (fun s => inv (h s)) Γ, by rw [← ctxMap_comp]; simp [ctxMap_id],
    by rw [← ctxMap_comp]; simp [ctxMap_id]⟩

/-! ## Structures and interpretation -/

/-- Finite joins of subobjects: least upper bounds for the order of subobjects. -/
class SubobjectJoins (C : Type u) [Category.{v} C] [∀ X : C, Max (Subobject X)]
    [∀ X : C, Bot (Subobject X)] : Prop where
  le_sup_left : ∀ {X : C} (a b : Subobject X), a ≤ a ⊔ b
  le_sup_right : ∀ {X : C} (a b : Subobject X), b ≤ a ⊔ b
  sup_le : ∀ {X : C} {a b c : Subobject X}, a ≤ c → b ≤ c → a ⊔ b ≤ c
  bot_le : ∀ {X : C} (a : Subobject X), ⊥ ≤ a

variable [Regular C] [∀ X : C, Max (Subobject X)] [∀ X : C, Bot (Subobject X)]
  [SubobjectJoins C]

omit [CartesianMonoidalCategory C] [Regular C] in
/-- Order isomorphisms of subobjects preserve the joins. -/
theorem SubobjectJoins.map_sup {X Y : C} (e : Subobject X ≃o Subobject Y) (a b : Subobject X) :
    e (a ⊔ b) = e a ⊔ e b := by
  refine le_antisymm ?_ (SubobjectJoins.sup_le (e.monotone (SubobjectJoins.le_sup_left a b))
    (e.monotone (SubobjectJoins.le_sup_right a b)))
  rw [← e.le_symm_apply]
  exact SubobjectJoins.sup_le ((e.le_symm_apply).mpr (SubobjectJoins.le_sup_left _ _))
    ((e.le_symm_apply).mpr (SubobjectJoins.le_sup_right _ _))

omit [CartesianMonoidalCategory C] [Regular C] in
/-- Order isomorphisms of subobjects preserve the bottom. -/
theorem SubobjectJoins.map_bot {X Y : C} (e : Subobject X ≃o Subobject Y) :
    e ⊥ = ⊥ := by
  refine le_antisymm ?_ (SubobjectJoins.bot_le _)
  rw [← e.le_symm_apply]
  exact SubobjectJoins.bot_le _

/-- An interpretation of a signature in `C`. -/
structure Structure (Sig : Signature) (C : Type u) [Category.{v} C]
    [CartesianMonoidalCategory C] where
  carrier : Sig.Sorts → C
  op : (ω : Sig.Op) → ctx carrier (Sig.opArity ω) ⟶ carrier (Sig.opSort ω)
  rel : (R : Sig.Rel) → Subobject (ctx carrier (Sig.relArity R))
  pos : (R : Sig.PosRel) → Subobject (ctx carrier (Sig.posArity R))

variable {Sig}

/-- The interpretation of a term. -/
def Term.interp (M : Structure Sig C) {Γ : List Sig.Sorts} : {s : Sig.Sorts} →
    Term Sig Γ s → (ctx M.carrier Γ ⟶ M.carrier s)
  | _, .var v => v.proj
  | _, .op ω args => tuple _ (fun t v => (args t v).interp M) ≫ M.op ω

/-- The interpretation of an assignment of terms. -/
abbrev Args.interp (M : Structure Sig C) {Γ Δ : List Sig.Sorts} (args : Args Sig Γ Δ) :
    ctx M.carrier Γ ⟶ ctx M.carrier Δ :=
  tuple Δ fun t v => (args t v).interp M

/-- The interpretation `⟦φ⟧ ≤ ctx X Γ` of a formula. -/
def Formula.interp (M : Structure Sig C) : {Γ : List Sig.Sorts} → Formula Sig Γ →
    Subobject (ctx M.carrier Γ)
  | _, .eq a b => equalizerSubobject (a.interp M) (b.interp M)
  | _, .rel R args => (Subobject.pullback (Args.interp M args)).obj (M.rel R)
  | _, .pos R args => (Subobject.pullback (Args.interp M args)).obj (M.pos R)
  | _, .top => ⊤
  | _, .bot => ⊥
  | _, .conj φ ψ => φ.interp M ⊓ ψ.interp M
  | _, .disj φ ψ => φ.interp M ⊔ ψ.interp M
  | _, .ex s φ => (Subobject.«exists» (fst _ (M.carrier s))).obj (φ.interp M)

/-! ## Internal models and homomorphisms -/

variable {Ω : C} (ρ : SubobjectRepresentableBy Ω) (σ : Subobject Ω)

/-- An internal model of a theory: positive relations are Σ-classified, designated searchable
carriers are overt, and every axiom is valid. -/
structure Model (T : Theory) extends Structure T.toSignature C where
  pos_admissible : ∀ R, Admissible ρ σ (toStructure.pos R)
  overt : ∀ s, T.searchable s → Overt ρ σ (toStructure.carrier s)
  valid : ∀ a, (T.premise a).interp toStructure ≤ (T.conclusion a).interp toStructure

/-- A homomorphism: carrier maps preserving the operations and both kinds of relations. -/
@[ext]
structure Structure.Hom (M N : Structure Sig C) where
  map : ∀ s, M.carrier s ⟶ N.carrier s
  op : ∀ ω, M.op ω ≫ map _ = ctxMap map _ ≫ N.op ω
  rel : ∀ R, M.rel R ≤ (Subobject.pullback (ctxMap map _)).obj (N.rel R)
  pos : ∀ R, M.pos R ≤ (Subobject.pullback (ctxMap map _)).obj (N.pos R)

namespace Structure.Hom

/-- The identity homomorphism. -/
def id (M : Structure Sig C) : Structure.Hom M M where
  map s := 𝟙 _
  op ω := by rw [ctxMap_id]; simp
  rel R := by rw [ctxMap_id, Subobject.pullback_id]
  pos R := by rw [ctxMap_id, Subobject.pullback_id]

/-- Composition of homomorphisms. -/
def comp {M N K : Structure Sig C} (f : Structure.Hom M N) (g : Structure.Hom N K) :
    Structure.Hom M K where
  map s := f.map s ≫ g.map s
  op ω := by rw [ctxMap_comp, ← Category.assoc, f.op, Category.assoc, g.op, Category.assoc]
  rel R := by
    rw [ctxMap_comp, Subobject.pullback_comp]
    exact (f.rel R).trans ((Subobject.pullback _).monotone (g.rel R))
  pos R := by
    rw [ctxMap_comp, Subobject.pullback_comp]
    exact (f.pos R).trans ((Subobject.pullback _).monotone (g.pos R))

end Structure.Hom

instance Structure.category : Category (Structure Sig C) where
  Hom := Structure.Hom
  id := Structure.Hom.id
  comp := Structure.Hom.comp
  id_comp _ := Structure.Hom.ext (funext fun _ => Category.id_comp _)
  comp_id _ := Structure.Hom.ext (funext fun _ => Category.comp_id _)
  assoc _ _ _ := Structure.Hom.ext (funext fun _ => Category.assoc _ _ _)

omit [∀ X : C, Max (Subobject X)] [∀ X : C, Bot (Subobject X)] [SubobjectJoins C] in
@[simp] theorem Structure.id_map (M : Structure Sig C) (s : Sig.Sorts) :
    Structure.Hom.map (𝟙 M) s = 𝟙 _ := rfl

omit [∀ X : C, Max (Subobject X)] [∀ X : C, Bot (Subobject X)] [SubobjectJoins C] in
@[simp] theorem Structure.comp_map {M N K : Structure Sig C} (f : M ⟶ N) (g : N ⟶ K)
    (s : Sig.Sorts) : Structure.Hom.map (f ≫ g) s = f.map s ≫ g.map s := rfl

omit [∀ X : C, Max (Subobject X)] [∀ X : C, Bot (Subobject X)] [SubobjectJoins C] in
theorem Structure.hom_ext {M N : Structure Sig C} {f g : M ⟶ N}
    (h : ∀ s, f.map s = g.map s) : f = g :=
  Structure.Hom.ext (funext h)

/-- The category of internal models: a full subcategory of structures. -/
instance Model.category (T : Theory) : Category (Model (C := C) ρ σ T) where
  Hom M N := M.toStructure ⟶ N.toStructure
  id M := 𝟙 M.toStructure
  comp f g := f ≫ g
  id_comp _ := Structure.hom_ext fun _ => Category.id_comp _
  comp_id _ := Structure.hom_ext fun _ => Category.comp_id _
  assoc _ _ _ := Structure.hom_ext fun _ => Category.assoc _ _ _

variable {ρ σ}

omit [SubobjectJoins C] in
@[simp] theorem Model.id_map {T : Theory} (M : Model (C := C) ρ σ T) (s : T.Sorts) :
    Structure.Hom.map (𝟙 M) s = 𝟙 _ := rfl

omit [SubobjectJoins C] in
@[simp] theorem Model.comp_map {T : Theory} {M N K : Model (C := C) ρ σ T} (f : M ⟶ N)
    (g : N ⟶ K) (s : T.Sorts) : Structure.Hom.map (f ≫ g) s = f.map s ≫ g.map s := rfl

/-! ## Transport along isomorphisms of carriers -/

/-- Pullback along an isomorphism is an order isomorphism of subobjects. -/
def pullIso {X Y : C} (e : X ≅ Y) : Subobject Y ≃o Subobject X where
  toFun := (Subobject.pullback e.hom).obj
  invFun := (Subobject.pullback e.inv).obj
  left_inv P := by
    change (Subobject.pullback e.inv).obj ((Subobject.pullback e.hom).obj P) = P
    rw [← Subobject.pullback_comp, e.inv_hom_id, Subobject.pullback_id]
  right_inv P := by
    change (Subobject.pullback e.hom).obj ((Subobject.pullback e.inv).obj P) = P
    rw [← Subobject.pullback_comp, e.hom_inv_id, Subobject.pullback_id]
  map_rel_iff' {P Q} := by
    constructor
    · intro h
      have h' := (Subobject.pullback e.inv).monotone h
      change (Subobject.pullback e.inv).obj ((Subobject.pullback e.hom).obj P) ≤
        (Subobject.pullback e.inv).obj ((Subobject.pullback e.hom).obj Q) at h'
      rwa [← Subobject.pullback_comp, ← Subobject.pullback_comp, e.inv_hom_id,
        Subobject.pullback_id, Subobject.pullback_id] at h'
    · intro h
      exact (Subobject.pullback e.hom).monotone h

/-- Transport a structure along isomorphisms `Y s ≅ M.carrier s`. -/
def Structure.transport (M : Structure Sig C) {Y : Sig.Sorts → C} (e : ∀ s, Y s ≅ M.carrier s) :
    Structure Sig C where
  carrier := Y
  op ω := ctxMap (fun s => (e s).hom) _ ≫ M.op ω ≫ (e _).inv
  rel R := (Subobject.pullback (ctxMap (fun s => (e s).hom) _)).obj (M.rel R)
  pos R := (Subobject.pullback (ctxMap (fun s => (e s).hom) _)).obj (M.pos R)

section Transport

variable (M : Structure Sig C) {Y : Sig.Sorts → C} (e : ∀ s, Y s ≅ M.carrier s)

omit [∀ X : C, Max (Subobject X)] [∀ X : C, Bot (Subobject X)] [SubobjectJoins C] in
theorem Term.interp_transport {Γ : List Sig.Sorts} : {s : Sig.Sorts} → (t : Term Sig Γ s) →
    t.interp (M.transport e) = ctxMap (fun s => (e s).hom) Γ ≫ t.interp M ≫ (e s).inv
  | _, .var v => by simp [Term.interp, Structure.transport]
  | _, .op ω args => by
    have h : tuple _ (fun t v => (args t v).interp (M.transport e)) ≫
        ctxMap (fun s => (e s).hom) _ =
          ctxMap (fun s => (e s).hom) Γ ≫ tuple _ (fun t v => (args t v).interp M) := by
      rw [tuple_ctxMap, comp_tuple]
      congr 1
      funext t v
      rw [Term.interp_transport (args t v)]
      simp
    change tuple _ (fun t v => (args t v).interp (M.transport e)) ≫
        (ctxMap (fun s => (e s).hom) _ ≫ M.op ω ≫ (e _).inv) = _
    rw [← Category.assoc, h, Term.interp, Category.assoc, Category.assoc]

omit [∀ X : C, Max (Subobject X)] [∀ X : C, Bot (Subobject X)] [SubobjectJoins C] in
theorem Args.interp_transport {Γ Δ : List Sig.Sorts} (args : Args Sig Γ Δ) :
    Args.interp (M.transport e) args ≫ ctxMap (fun s => (e s).hom) Δ =
      ctxMap (fun s => (e s).hom) Γ ≫ Args.interp M args := by
  rw [tuple_ctxMap, comp_tuple]
  congr 1
  funext t v
  rw [Term.interp_transport]
  simp

theorem Formula.interp_transport : {Γ : List Sig.Sorts} → (φ : Formula Sig Γ) →
    φ.interp (M.transport e) =
      (Subobject.pullback (ctxMap (fun s => (e s).hom) Γ)).obj (φ.interp M)
  | _, .eq a b => by
    refine eq_of_holds fun T x => ?_
    rw [holds_pull, Formula.interp, Formula.interp, equalizerSubobject_factors_iff,
      equalizerSubobject_factors_iff, Term.interp_transport, Term.interp_transport]
    constructor
    · intro h
      simpa using h =≫ (e _).hom
    · intro h
      simp only [← Category.assoc] at h ⊢
      rw [h]
  | _, .rel R args => by
    change (Subobject.pullback _).obj ((Subobject.pullback _).obj (M.rel R)) =
      (Subobject.pullback _).obj ((Subobject.pullback _).obj (M.rel R))
    rw [← Subobject.pullback_comp, ← Subobject.pullback_comp, Args.interp_transport]
  | _, .pos R args => by
    change (Subobject.pullback _).obj ((Subobject.pullback _).obj (M.pos R)) =
      (Subobject.pullback _).obj ((Subobject.pullback _).obj (M.pos R))
    rw [← Subobject.pullback_comp, ← Subobject.pullback_comp, Args.interp_transport]
  | _, .top => (Subobject.pullback_top _).symm
  | Γ, .bot => (SubobjectJoins.map_bot (pullIso (asIso (ctxMap (fun s => (e s).hom) Γ)))).symm
  | Γ, .conj φ ψ => by
    rw [Formula.interp, Formula.interp, Formula.interp_transport φ,
      Formula.interp_transport ψ]
    exact ((pullIso (asIso (ctxMap (fun s => (e s).hom) Γ))).map_inf _ _).symm
  | Γ, .disj φ ψ => by
    rw [Formula.interp, Formula.interp, Formula.interp_transport φ,
      Formula.interp_transport ψ]
    exact (SubobjectJoins.map_sup (pullIso (asIso (ctxMap (fun s => (e s).hom) Γ))) _ _).symm
  | Γ, .ex s φ => by
    rw [Formula.interp, Formula.interp, Formula.interp_transport φ]
    refine (EffectiveTopos.subobject_exists_beckChevalley
      (IsPullback.of_horiz_isIso (fst := ctxMap (fun s => (e s).hom) (s :: Γ))
        (snd := fst (ctx Y Γ) (Y s)) ⟨?_⟩) _).symm
    rw [ctxMap_cons]
    exact tensorHom_fst _ _

end Transport

/-- Transport a model along isomorphisms of its carriers. -/
def Model.transport {T : Theory} (M : Model (C := C) ρ σ T) {Y : T.Sorts → C}
    (e : ∀ s, Y s ≅ M.carrier s) : Model (C := C) ρ σ T where
  toStructure := M.toStructure.transport e
  pos_admissible R := admissible_pullback ρ σ _ (M.pos_admissible R)
  overt s hs := (M.overt s hs).of_cover (e s).inv
  valid a := by
    rw [Formula.interp_transport, Formula.interp_transport]
    exact (Subobject.pullback _).monotone (M.valid a)

/-- The transported model is isomorphic to the original. -/
def Model.transportIso {T : Theory} (M : Model (C := C) ρ σ T) {Y : T.Sorts → C}
    (e : ∀ s, Y s ≅ M.carrier s) : M.transport e ≅ M where
  hom :=
    { map := fun s => (e s).hom
      op := fun ω => by
        change (ctxMap _ _ ≫ M.op ω ≫ (e _).inv) ≫ (e _).hom = _
        simp
      rel := fun R => le_rfl
      pos := fun R => le_rfl }
  inv :=
    { map := fun s => (e s).inv
      op := fun ω => by
        change _ = ctxMap _ _ ≫ ctxMap _ _ ≫ M.op ω ≫ (e _).inv
        rw [← Category.assoc, ← ctxMap_comp]
        simp [ctxMap_id]
      rel := fun R => by
        change _ ≤ (Subobject.pullback _).obj ((Subobject.pullback _).obj _)
        rw [← Subobject.pullback_comp, ← ctxMap_comp]
        simp [ctxMap_id, Subobject.pullback_id]
      pos := fun R => by
        change _ ≤ (Subobject.pullback _).obj ((Subobject.pullback _).obj _)
        rw [← Subobject.pullback_comp, ← ctxMap_comp]
        simp [ctxMap_id, Subobject.pullback_id] }
  hom_inv_id := Structure.hom_ext fun s => (e s).hom_inv_id
  inv_hom_id := Structure.hom_ext fun s => (e s).inv_hom_id

end EffectiveDomainTheory.PositiveGeometric
