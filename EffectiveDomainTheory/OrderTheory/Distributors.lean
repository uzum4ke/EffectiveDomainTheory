import EffectiveDomainTheory.OrderTheory.OmegaEnrichment

/-!
# Ω-distributors (§7)

The matrix of Φ : P ↛ Q takes its target coordinate first: Φ(q,p).
Composition is the regular existential image of the tensor of the two
matrices. Right extension is the corresponding universal residual.
-/

noncomputable section

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open IndexedLogic InternalLogic

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable {Ω Γ Δ A B D : C} {ρ : SubobjectRepresentableBy Ω}

namespace Matrix

/-- Composition before imposing either distributor action. This is also used
for parametrized weights, where the parameter is not a global element. -/
def convolve (F : Subobject (B ⊗ A)) (G : Subobject (D ⊗ B)) : Subobject (D ⊗ A) :=
  let b := fst B (D ⊗ A)
  let da := snd B (D ⊗ A)
  existsOn B (pull (lift b (da ≫ snd D A)) F ⊓ pull (lift (da ≫ fst D A) b) G)

theorem holds_convolve (F : Subobject (B ⊗ A)) (G : Subobject (D ⊗ B))
    (d : Γ ⟶ D) (a : Γ ⟶ A) :
    (convolve F G).Factors (lift d a) ↔ Locally Γ (fun T e => ∃ b : T ⟶ B,
      F.Factors (lift b (e ≫ a)) ∧ G.Factors (lift (e ≫ d) b)) := by
  unfold convolve
  rw [holds_existsOn]
  simp only [holds_inf, holds_pull, comp_lift, lift_fst, lift_snd, lift_snd_assoc]

omit [Regular C] in
theorem le_iff_pairs {F G : Subobject (B ⊗ A)} :
    F ≤ G ↔ ∀ ⦃T : C⦄ (b : T ⟶ B) (a : T ⟶ A),
      F.Factors (lift b a) → G.Factors (lift b a) := by
  rw [le_iff_holds]
  exact ⟨fun h _ b a => h (lift b a), fun h _ k => by
    simpa only [lift_comp_fst_snd] using h (k ≫ fst _ _) (k ≫ snd _ _)⟩

omit [Regular C] in
theorem eq_of_pairs {F G : Subobject (B ⊗ A)}
    (h : ∀ ⦃T : C⦄ (b : T ⟶ B) (a : T ⟶ A),
      F.Factors (lift b a) ↔ G.Factors (lift b a)) : F = G :=
  le_antisymm (le_iff_pairs.mpr fun _ b a => (h b a).mp)
    (le_iff_pairs.mpr fun _ b a => (h b a).mpr)

end Matrix

/-- An Ω-valued matrix with its target-lower and source-upper actions.
The subobject is its represented Ω-value in the two-variable context. -/
structure Distributor (P Q : OmegaCat ρ) where
  relation : Subobject (Q.carrier ⊗ P.carrier)
  action {Γ : C} {q' q : Γ ⟶ Q.carrier} {p p' : Γ ⟶ P.carrier} :
    Q.relates q' q → relation.Factors (lift q p) → P.relates p p' →
      relation.Factors (lift q' p')

namespace Distributor

variable {P Q R S : OmegaCat ρ}

abbrev matrix (Φ : Distributor P Q) : Q.carrier ⊗ P.carrier ⟶ Ω :=
  ρ.homEquiv.symm Φ.relation

abbrev Holds (Φ : Distributor P Q) (q : Γ ⟶ Q.carrier) (p : Γ ⟶ P.carrier) : Prop :=
  Φ.relation.Factors (lift q p)

theorem lower (Φ : Distributor P Q) {q' q : Γ ⟶ Q.carrier} {p : Γ ⟶ P.carrier}
    (h : Q.relates q' q) (hx : Φ.Holds q p) : Φ.Holds q' p :=
  Φ.action h hx (P.refl p)

theorem upper (Φ : Distributor P Q) {q : Γ ⟶ Q.carrier} {p p' : Γ ⟶ P.carrier}
    (h : Φ.Holds q p) (hx : P.relates p p') : Φ.Holds q p' :=
  Φ.action (Q.refl q) h hx

theorem reindex (Φ : Distributor P Q) {q : Γ ⟶ Q.carrier} {p : Γ ⟶ P.carrier}
    (h : Φ.Holds q p) (e : Δ ⟶ Γ) : Φ.Holds (e ≫ q) (e ≫ p) := by
  change Φ.relation.Factors (lift (e ≫ q) (e ≫ p))
  rw [← comp_lift]
  exact holds_precomp h e

theorem reflect (Φ : Distributor P Q) {q : Γ ⟶ Q.carrier} {p : Γ ⟶ P.carrier}
    (e : Δ ⟶ Γ) [IsRegularEpi e] (h : Φ.Holds (e ≫ q) (e ≫ p)) : Φ.Holds q p := by
  change Φ.relation.Factors (lift (e ≫ q) (e ≫ p)) at h
  rw [← comp_lift] at h
  exact holds_of_cover e h

@[ext] theorem ext {Φ Ψ : Distributor P Q} (h : Φ.relation = Ψ.relation) : Φ = Ψ := by
  cases Φ
  cases Ψ
  cases h
  rfl

theorem ext_holds {Φ Ψ : Distributor P Q}
    (h : ∀ ⦃T : C⦄ (q : T ⟶ Q.carrier) (p : T ⟶ P.carrier), Φ.Holds q p ↔ Ψ.Holds q p) :
    Φ = Ψ := ext (Matrix.eq_of_pairs h)

instance : PartialOrder (Distributor P Q) := PartialOrder.lift relation (fun _ _ => ext)

theorem le_iff {Φ Ψ : Distributor P Q} :
    Φ ≤ Ψ ↔ ∀ ⦃T : C⦄ (q : T ⟶ Q.carrier) (p : T ⟶ P.carrier), Φ.Holds q p → Ψ.Holds q p :=
  Matrix.le_iff_pairs

def id (P : OmegaCat ρ) : Distributor P P where
  relation := P.matrix
  action h hx hy := P.trans h (P.trans hx hy)

def comp (Φ : Distributor P Q) (Ψ : Distributor Q R) : Distributor P R where
  relation := Matrix.convolve Φ.relation Ψ.relation
  action h hx hy := by
    rw [Matrix.holds_convolve] at hx ⊢
    exact hx.map fun _ e ⟨q, hΦ, hΨ⟩ => ⟨q,
      Φ.upper hΦ (P.reindex e hy), Ψ.lower (R.reindex e h) hΨ⟩

theorem comp_holds (Φ : Distributor P Q) (Ψ : Distributor Q R)
    (r : Γ ⟶ R.carrier) (p : Γ ⟶ P.carrier) :
    (Φ.comp Ψ).Holds r p ↔ Locally Γ (fun T e => ∃ q : T ⟶ Q.carrier,
      Φ.Holds q (e ≫ p) ∧ Ψ.Holds (e ≫ r) q) :=
  Matrix.holds_convolve _ _ r p

theorem comp_intro {Φ : Distributor P Q} {Ψ : Distributor Q R}
    {r : Γ ⟶ R.carrier} {q : Γ ⟶ Q.carrier} {p : Γ ⟶ P.carrier}
    (hΦ : Φ.Holds q p) (hΨ : Ψ.Holds r q) : (Φ.comp Ψ).Holds r p :=
  (comp_holds ..).mpr (Locally.here ⟨q, by simpa only [Category.id_comp] using And.intro hΦ hΨ⟩)

@[simp] theorem id_comp (Φ : Distributor P Q) : (id P).comp Φ = Φ := by
  apply ext_holds
  intro T q p
  constructor
  · intro h
    obtain ⟨V, e, he, p', hp, hΦ⟩ := (comp_holds ..).mp h
    exact Φ.reflect e (Φ.upper hΦ hp)
  · intro h
    exact comp_intro (P.refl p) h

@[simp] theorem comp_id (Φ : Distributor P Q) : Φ.comp (id Q) = Φ := by
  apply ext_holds
  intro T q p
  constructor
  · intro h
    obtain ⟨V, e, he, q', hΦ, hq⟩ := (comp_holds ..).mp h
    exact Φ.reflect e (Φ.lower hq hΦ)
  · intro h
    exact comp_intro h (Q.refl q)

theorem assoc (Φ : Distributor P Q) (Ψ : Distributor Q R) (Θ : Distributor R S) :
    (Φ.comp Ψ).comp Θ = Φ.comp (Ψ.comp Θ) := by
  apply ext_holds
  intro T s p
  constructor
  · intro h
    obtain ⟨V, e, he, r, hr, hΘ⟩ := (comp_holds ..).mp h
    obtain ⟨W, d, hd, q, hΦ, hΨ⟩ := (comp_holds ..).mp hr
    apply (comp_holds ..).mpr
    exact ⟨W, d ≫ e, inferInstance, q, by simpa only [Category.assoc] using hΦ,
      comp_intro hΨ (by simpa only [Category.assoc] using Θ.reindex hΘ d)⟩
  · intro h
    obtain ⟨V, e, he, q, hΦ, hq⟩ := (comp_holds ..).mp h
    obtain ⟨W, d, hd, r, hΨ, hΘ⟩ := (comp_holds ..).mp hq
    apply (comp_holds ..).mpr
    exact ⟨W, d ≫ e, inferInstance, r,
      comp_intro (by simpa only [Category.assoc] using Φ.reindex hΦ d) hΨ,
      by simpa only [Category.assoc] using hΘ⟩

theorem comp_mono {Φ Φ' : Distributor P Q} {Ψ Ψ' : Distributor Q R}
    (hΦ : Φ ≤ Φ') (hΨ : Ψ ≤ Ψ') : Φ.comp Ψ ≤ Φ'.comp Ψ' := by
  apply le_iff.mpr
  intro T r p h
  apply (comp_holds ..).mpr
  exact ((comp_holds ..).mp h).map fun _ _ ⟨q, hx, hy⟩ =>
    ⟨q, le_iff.mp hΦ _ _ hx, le_iff.mp hΨ _ _ hy⟩

def companion (f : OmegaFunctor P Q) : Distributor P Q where
  relation := pull (lift (fst _ _) (snd _ _ ≫ f.arrow)) Q.matrix
  action h hx hy := by
    simp only [holds_pull, comp_lift, lift_fst, lift_snd_assoc] at hx ⊢
    exact Q.trans h (Q.trans hx (f.map_rel hy))

def conjoint (f : OmegaFunctor P Q) : Distributor Q P where
  relation := pull (lift (fst _ _ ≫ f.arrow) (snd _ _)) Q.matrix
  action h hx hy := by
    simp only [holds_pull, comp_lift, lift_snd, lift_fst_assoc] at hx ⊢
    exact Q.trans (f.map_rel h) (Q.trans hx hy)

@[simp] theorem companion_holds (f : OmegaFunctor P Q) (q : Γ ⟶ Q.carrier) (p : Γ ⟶ P.carrier) :
    (companion f).Holds q p ↔ Q.relates q (p ≫ f.arrow) := by
  simp only [Holds, companion, holds_pull, comp_lift, lift_fst, lift_snd_assoc]

@[simp] theorem conjoint_holds (f : OmegaFunctor P Q) (p : Γ ⟶ P.carrier) (q : Γ ⟶ Q.carrier) :
    (conjoint f).Holds p q ↔ Q.relates (p ≫ f.arrow) q := by
  simp only [Holds, conjoint, holds_pull, comp_lift, lift_snd, lift_fst_assoc]

theorem companion_unit (f : OmegaFunctor P Q) : id P ≤ (companion f).comp (conjoint f) := by
  apply le_iff.mpr
  intro T p' p h
  exact comp_intro ((companion_holds ..).mpr (f.map_rel h)) ((conjoint_holds ..).mpr (Q.refl _))

theorem companion_counit (f : OmegaFunctor P Q) : (conjoint f).comp (companion f) ≤ id Q := by
  apply le_iff.mpr
  intro T q' q h
  obtain ⟨V, e, he, p, hp, hq⟩ := (comp_holds ..).mp h
  exact Q.reflect e (Q.trans ((companion_holds ..).mp hq) ((conjoint_holds ..).mp hp))

variable [MonoidalClosed C]

private def extensionMatrix (Φ : Distributor P Q) (Ψ : Distributor P R) :
    Subobject (R.carrier ⊗ Q.carrier) :=
  let p := fst P.carrier (R.carrier ⊗ Q.carrier)
  let rq := snd P.carrier (R.carrier ⊗ Q.carrier)
  forallOn ρ P.carrier (implies ρ
    (pull (lift (rq ≫ snd R.carrier Q.carrier) p) Φ.relation)
    (pull (lift (rq ≫ fst R.carrier Q.carrier) p) Ψ.relation))

private theorem extensionMatrix_holds (Φ : Distributor P Q) (Ψ : Distributor P R)
    (r : Γ ⟶ R.carrier) (q : Γ ⟶ Q.carrier) :
    (extensionMatrix Φ Ψ).Factors (lift r q) ↔ ∀ ⦃T : C⦄ (e : T ⟶ Γ) (p : T ⟶ P.carrier),
      Φ.Holds (e ≫ q) p → Ψ.Holds (e ≫ r) p := by
  unfold extensionMatrix
  rw [holds_forallOn]
  constructor
  · intro h T e p hp
    have hh := (holds_implies ..).mp (h e p) (𝟙 T)
    simp only [holds_pull, Category.id_comp, comp_lift, lift_fst, lift_snd, lift_snd_assoc] at hh
    exact hh hp
  · intro h T e p
    apply (holds_implies ..).mpr
    intro V d hp
    simp only [holds_pull, comp_lift, lift_fst, lift_snd, lift_snd_assoc] at hp ⊢
    simpa only [Holds, Category.assoc] using h (d ≫ e) (d ≫ p)
      (by simpa only [Holds, Category.assoc] using hp)

def rightExtension (Φ : Distributor P Q) (Ψ : Distributor P R) : Distributor Q R where
  relation := extensionMatrix Φ Ψ
  action h hx hy := by
    rw [extensionMatrix_holds] at hx ⊢
    intro T e p hp
    exact Ψ.lower (R.reindex e h) (hx e p (Φ.lower (Q.reindex e hy) hp))

theorem rightExtension_holds (Φ : Distributor P Q) (Ψ : Distributor P R)
    (r : Γ ⟶ R.carrier) (q : Γ ⟶ Q.carrier) :
    (rightExtension Φ Ψ).Holds r q ↔ ∀ ⦃T : C⦄ (e : T ⟶ Γ) (p : T ⟶ P.carrier),
      Φ.Holds (e ≫ q) p → Ψ.Holds (e ≫ r) p :=
  extensionMatrix_holds Φ Ψ r q

theorem rightExtension_adj (Φ : Distributor P Q) (Ψ : Distributor P R) (Θ : Distributor Q R) :
    Φ.comp Θ ≤ Ψ ↔ Θ ≤ rightExtension Φ Ψ := by
  constructor
  · intro h
    apply le_iff.mpr
    intro T r q hΘ
    apply (rightExtension_holds ..).mpr
    intro V e p hp
    exact le_iff.mp h _ _ (comp_intro hp (Θ.reindex hΘ e))
  · intro h
    apply le_iff.mpr
    intro T r p hp
    obtain ⟨V, e, he, q, hΦ, hΘ⟩ := (comp_holds ..).mp hp
    have hh := (rightExtension_holds ..).mp (le_iff.mp h _ _ hΘ) (𝟙 V) (e ≫ p)
    simp only [Category.id_comp] at hh
    exact Ψ.reflect e (hh hΦ)

end Distributor

end EffectiveDomainTheory
