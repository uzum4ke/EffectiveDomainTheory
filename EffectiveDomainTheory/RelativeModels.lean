import EffectiveDomainTheory.RelativeRoundedPoints

/-!
# A proper relative model, and global elements of the ambient names

This file is an extension: the standalone manuscript, *Synthetic Computability via Effective Domain
Theory*, has no counterpart (see the Extensions section of `docs/standalone-index.md`). Its numbers
refer to the earlier manuscript *Synthetic Algorithmic Information and Randomness*.

§5 allows ambient names in `A` but restricts uniform transformations to permitted trackers in an
elementary sub-PCA `B ⊆ A`. This file exhibits a model in which the restriction is proper, and
computes the global elements of the canonical assembly of ambient names in any relative model.
This is the general form of the global-section calculation of §C.2.1.

* `ambientNames`: the canonical assembly on `A`, each element named by itself.
* `ambientNames_globalElements`: in `RT(B, A)`, global elements of the ambient-name assembly
  correspond exactly to the permitted elements `B`. In the function-realizability pair
  `(K₂rec, K₂)` this is `Γ(B) = {total recursive sequences}`.
* `prodPCA`: the product of two PCAs, with componentwise application.
* `diagonalPCA`: the relative PCA `(Δ_A, A × A)`. The trackers are the diagonal pairs.
* `diagonalPCA_proper`: for a nontrivial `A` the tracker sub-PCA is proper.
* `diagonalPCA_not_isAbsolute`: in this model, not every ambient name supplies a global element.

Of the named models of Appendix C, the oracle Kleene algebras `K₁^Z` are constructed in
`EffectiveDomainTheory.OracleAlgebra`, and the function algebras `K₂rec ⊆ K₂` in
`EffectiveDomainTheory.FunctionAlgebra`.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v

namespace EffectiveDomainTheory.Relative

open EffectiveTopos EffectiveTopos.Computability EffectiveTopos.Realizability
open EffectiveTopos.RealizabilityObject
open CategoryTheory

/-! ### Global elements of the ambient names -/

section Ambient

variable {A : Type u} (p : RelativePCA A)

/-- The canonical assembly of ambient names: an element of `A` is named exactly by itself. -/
abbrev ambientNames : Assembly.{u, max u v} p where
  Carrier := ULift.{v} A
  realizes a x := a = x.down
  inhabited x := ⟨x.down, rfl⟩

/-- An ambient name supplies a global element exactly when it is permitted. -/
theorem ambientNames_point_iff (x : ambientNames.{u, v} p) :
    (∃ b ∈ p.permitted, (ambientNames.{u, v} p).realizes b x) ↔ x.down ∈ p.permitted :=
  ⟨fun ⟨_, hb, h⟩ => h ▸ hb, fun h => ⟨x.down, h, rfl⟩⟩

/-- Global elements of the ambient-name assembly in `RT(B, A)` are the permitted elements. -/
def ambientNames_globalElements :
    (globalOne.{u, v} p ⟶ Assembly.quotientObject (ambientNames.{u, v} p)) ≃ p.permitted :=
  (Assembly.embeddedElementEquiv (ambientNames.{u, v} p)).trans
    { toFun := fun x => ⟨x.val.down, (ambientNames_point_iff p x.val).mp x.property⟩
      invFun := fun b => ⟨ULift.up b.val, (ambientNames_point_iff p _).mpr b.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

end Ambient

/-! ### Product algebras -/

section Product

variable {α β γ δ : Type*}

/-- The product of two partial values, defined when both are. -/
def prodPart (x : Part α) (y : Part β) : Part (α × β) :=
  ⟨x.Dom ∧ y.Dom, fun h => (x.get h.1, y.get h.2)⟩

@[simp] theorem mem_prodPart {x : Part α} {y : Part β} {c : α × β} :
    c ∈ prodPart x y ↔ c.1 ∈ x ∧ c.2 ∈ y := by
  constructor
  · rintro ⟨h, rfl⟩
    exact ⟨⟨h.1, rfl⟩, ⟨h.2, rfl⟩⟩
  · rintro ⟨⟨h₁, e₁⟩, ⟨h₂, e₂⟩⟩
    exact ⟨⟨h₁, h₂⟩, Prod.ext e₁ e₂⟩

theorem prodPart_bind (x : Part α) (y : Part β) (f : α → Part γ) (g : β → Part δ) :
    (prodPart x y).bind (fun c => prodPart (f c.1) (g c.2)) =
      prodPart (x.bind f) (y.bind g) := by
  ext c
  simp only [Part.mem_bind_iff, mem_prodPart, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨ha, hb⟩, hc₁, hc₂⟩
    exact ⟨⟨a, ha, hc₁⟩, ⟨b, hb, hc₂⟩⟩
  · rintro ⟨⟨a, ha, hc₁⟩, ⟨b, hb, hc₂⟩⟩
    exact ⟨a, b, ⟨ha, hb⟩, hc₁, hc₂⟩

theorem prodPart_some (a : α) (b : β) :
    prodPart (Part.some a) (Part.some b) = Part.some (a, b) := by
  ext c
  simp only [mem_prodPart, Part.mem_some_iff]
  exact ⟨fun ⟨h₁, h₂⟩ => Prod.ext h₁ h₂, fun h => h ▸ ⟨rfl, rfl⟩⟩

section Rules

variable (p : PartialCombinatoryAlgebra α) (q : PartialCombinatoryAlgebra β)

theorem prodPart_bind_app (x : Part α) (y : Part β) (a : α) (b : β) :
    (prodPart x y).bind (fun c => prodPart (p.app c.1 a) (q.app c.2 b)) =
      prodPart (x.bind fun c => p.app c a) (y.bind fun c => q.app c b) :=
  prodPart_bind x y (fun c => p.app c a) (fun c => q.app c b)

theorem prodPart_bind_app' (x : Part α) (y : Part β) (a : α) (b : β) :
    (prodPart x y).bind (fun c => prodPart (p.app a c.1) (q.app b c.2)) =
      prodPart (x.bind (p.app a)) (y.bind (q.app b)) :=
  prodPart_bind x y (p.app a) (q.app b)

theorem prodPart_bind_bind (x : Part α) (y : Part β) (z : Part α) (w : Part β) :
    (prodPart x y).bind (fun c => prodPart (z.bind (p.app c.1)) (w.bind (q.app c.2))) =
      prodPart (x.bind fun c => z.bind (p.app c)) (y.bind fun c => w.bind (q.app c)) :=
  prodPart_bind x y (fun c => z.bind (p.app c)) (fun c => w.bind (q.app c))

end Rules

/-- The product of two PCAs, with componentwise application. -/
def prodPCA (p : PartialCombinatoryAlgebra α) (q : PartialCombinatoryAlgebra β) :
    PartialCombinatoryAlgebra (α × β) where
  app a b := prodPart (p.app a.1 b.1) (q.app a.2 b.2)
  k := (p.k, q.k)
  s := (p.s, q.s)
  k_total a := ⟨p.k_total a.1, q.k_total a.2⟩
  s_total₁ a := ⟨p.s_total₁ a.1, q.s_total₁ a.2⟩
  s_total₂ a b := by
    simp only [prodPart_bind_app]
    exact ⟨p.s_total₂ a.1 b.1, q.s_total₂ a.2 b.2⟩
  k_rule a b := by
    simp only [prodPart_bind_app]
    rw [p.k_rule, q.k_rule, prodPart_some]
  s_rule a b c := by
    simp only [prodPart_bind_app, prodPart_bind_app', prodPart_bind_bind]
    rw [p.s_rule, q.s_rule]

end Product

/-! ### The diagonal relative model -/

section Diagonal

variable {A : Type u} (p : PartialCombinatoryAlgebra A)

/-- The relative PCA `(Δ_A, A × A)`. Ambient names are arbitrary pairs, but trackers are the
diagonal pairs. -/
def diagonalPCA : RelativePCA (A × A) where
  toPartialCombinatoryAlgebra := prodPCA p p
  permitted := {c | c.1 = c.2}
  k_mem := rfl
  s_mem := rfl
  app_mem := by
    rintro ⟨a, a'⟩ ⟨b, b'⟩ c (ha : a = a') (hb : b = b') hc
    subst ha hb
    obtain ⟨h₁, h₂⟩ := mem_prodPart.mp hc
    exact Part.mem_unique h₁ h₂

/-- For a nontrivial `A` the tracker sub-PCA of the diagonal model is proper. -/
theorem diagonalPCA_proper [Nontrivial A] :
    ∃ c : A × A, c ∉ (diagonalPCA p).permitted := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne A
  exact ⟨(a, b), hab⟩

/-- In the diagonal model, some element of an assembly has no global element: the ambient
name `(a, b)` with `a ≠ b` is a valid input name but not a permitted one. -/
theorem diagonalPCA_not_isAbsolute [Nontrivial A] : ¬ (diagonalPCA p).IsAbsolute := by
  intro h
  obtain ⟨c, hc⟩ := diagonalPCA_proper p
  exact hc (RelativePCA.IsAbsolute.mem_permitted c)

/-- Global elements of the ambient names in the diagonal model are the diagonal pairs. -/
def diagonal_globalElements :
    (globalOne.{u, v} (diagonalPCA p) ⟶
        Assembly.quotientObject (ambientNames.{u, v} (diagonalPCA p))) ≃
      {c : A × A // c.1 = c.2} :=
  ambientNames_globalElements (diagonalPCA p)

end Diagonal

end EffectiveDomainTheory.Relative
