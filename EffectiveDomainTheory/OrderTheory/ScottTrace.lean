import EffectiveDomainTheory.OrderTheory.Dcpo
import EffectiveDomainTheory.OrderTheory.IdealPairing

/-!
# The Scott trace on the free completion (§8.3)

Upper predicates and Scott opens are families in a variable context.
Restriction is substitution along enriched Yoneda. Extension is the
flat pairing, so the Scott-open family functor of a free completion is
represented by the object of upper presheaves.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v

namespace EffectiveDomainTheory.Scott

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open IndexedLogic

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω Γ Δ : C} {ρ : SubobjectRepresentableBy Ω}

structure IsOpen (D : Ideal.Algebra ρ) (F : Subobject (D.A.carrier ⊗ Γ)) : Prop where
  upper : Upper.IsUpper D.A F
  inaccessible {T : C} (j : T ⟶ Γ) (I : T ⟶ (Ideal.obj D.A).carrier) :
    Family.Holds F (I ≫ D.a.arrow) j → Locally T (fun V e =>
      ∃ p : V ⟶ D.A.carrier, Ideal.Mem D.A p (e ≫ I) ∧ Family.Holds F p (e ≫ j))

variable (P : OmegaCat ρ)

abbrev free := Ideal.completionMonad.free.obj P

def trace (G : Subobject ((Ideal.obj P).carrier ⊗ Γ)) : Subobject (P.carrier ⊗ Γ) :=
  pull ((Ideal.yoneda P).arrow ▷ Γ) G

@[simp] theorem holds_trace (G : Subobject ((Ideal.obj P).carrier ⊗ Γ))
    (p : Δ ⟶ P.carrier) (j : Δ ⟶ Γ) :
    Family.Holds (trace P G) p j ↔ Family.Holds G (p ≫ (Ideal.yoneda P).arrow) j := by
  simp only [Family.Holds, trace, holds_pull, lift_whiskerRight]

def extension (F : Subobject (P.carrier ⊗ Γ)) : Subobject ((Ideal.obj P).carrier ⊗ Γ) :=
  let A := (Ideal.obj P).carrier
  existsOn P.carrier
    (Family.changeParam (Ideal.family P) (fst A Γ) ⊓ Family.changeParam F (snd A Γ))

theorem holds_extension (F : Subobject (P.carrier ⊗ Γ))
    (I : Δ ⟶ (Ideal.obj P).carrier) (j : Δ ⟶ Γ) :
    Family.Holds (extension P F) I j ↔ Locally Δ (fun T e =>
      ∃ p : T ⟶ P.carrier, Ideal.Mem P p (e ≫ I) ∧ Family.Holds F p (e ≫ j)) := by
  change (extension P F).Factors (lift I j) ↔ _
  rw [extension, holds_existsOn]
  simp only [holds_inf, Family.changeParam, holds_pull, lift_whiskerLeft,
    comp_lift, lift_fst, lift_snd]

theorem extension_intro {F : Subobject (P.carrier ⊗ Γ)}
    {I : Δ ⟶ (Ideal.obj P).carrier} {j : Δ ⟶ Γ} {p : Δ ⟶ P.carrier}
    (hI : Ideal.Mem P p I) (h : Family.Holds F p j) :
    Family.Holds (extension P F) I j :=
  (holds_extension ..).mpr (Locally.here ⟨p, by simpa only [Category.id_comp] using And.intro hI h⟩)

theorem extension_open (F : Subobject (P.carrier ⊗ Γ)) : IsOpen (free P) (extension P F) where
  upper := by
    intro T j I K h hk
    apply (holds_extension ..).mpr
    exact ((holds_extension ..).mp hk).map fun _ e ⟨p, hp, hs⟩ =>
      ⟨p, Ideal.mem_mono ((Ideal.obj P).reindex e h) hp, hs⟩
  inaccessible := by
    intro T j I h
    obtain ⟨U, e, he, p, hp, hF⟩ := (holds_extension ..).mp h
    change Ideal.Mem P p (e ≫ I ≫ (Ideal.completionMonad.μ.app P).arrow) at hp
    rw [← Category.assoc, Ideal.mem_union] at hp
    obtain ⟨V, d, hd, K, hK, hKP⟩ := hp
    have hk : Ideal.Mem (Ideal.obj P) K ((d ≫ e) ≫ I) := by
      simpa only [Category.assoc] using hK
    exact ⟨V, d ≫ e, inferInstance, K, hk,
      extension_intro P hKP (by simpa only [Category.assoc] using Family.reindex d hF)⟩

theorem trace_upper {G : Subobject ((Ideal.obj P).carrier ⊗ Γ)} (h : IsOpen (free P) G) :
    Upper.IsUpper P (trace P G) := by
  intro T j p q hp hG
  rw [holds_trace] at hG ⊢
  exact h.upper j _ _ ((Ideal.yoneda P).map_rel hp) hG

theorem trace_extension {F : Subobject (P.carrier ⊗ Γ)} (h : Upper.IsUpper P F) :
    trace P (extension P F) = F := by
  apply Matrix.eq_of_pairs
  intro T p j
  change Family.Holds (trace P (extension P F)) p j ↔ _
  rw [holds_trace, holds_extension]
  constructor
  · intro hs
    obtain ⟨V, e, he, q, hq, hF⟩ := hs
    rw [← Category.assoc, Ideal.mem_yoneda] at hq
    exact Family.reflect e (h (e ≫ j) q (e ≫ p) hq hF)
  · intro hp
    exact Locally.here ⟨p, by
      simp only [Category.id_comp, Ideal.mem_yoneda]
      exact ⟨P.refl p, hp⟩⟩

theorem extension_trace {G : Subobject ((Ideal.obj P).carrier ⊗ Γ)} (h : IsOpen (free P) G) :
    extension P (trace P G) = G := by
  apply Matrix.eq_of_pairs
  intro T I j
  change Family.Holds (extension P (trace P G)) I j ↔ Family.Holds G I j
  rw [holds_extension]
  constructor
  · intro hI
    obtain ⟨V, e, he, p, hp, hpG⟩ := hI
    apply Family.reflect e
    exact h.upper (e ≫ j) _ _ ((Ideal.yoneda_relates ..).mpr hp) ((holds_trace ..).mp hpG)
  · intro hI
    let v : Ideal.obj P ⟶ Ideal.obj (Ideal.obj P) :=
      Ideal.extend (Ideal.yoneda P ≫ Ideal.yoneda (Ideal.obj P))
    let u : Ideal.obj (Ideal.obj P) ⟶ Ideal.obj P := Ideal.extend (𝟙 (Ideal.obj P))
    let J := I ≫ v.arrow
    have hvu : v ≫ u = 𝟙 (Ideal.obj P) := (Ideal.completionMonad (ρ := ρ)).right_unit P
    have hvo : v.arrow ≫ u.arrow = 𝟙 (Ideal.obj P).carrier := congrArg OmegaFunctor.arrow hvu
    have hJ : J ≫ u.arrow = I := by
      change (I ≫ v.arrow) ≫ u.arrow = I
      rw [Category.assoc, hvo, Category.comp_id]
    have hh := h.inaccessible j J (by
      change Family.Holds G (J ≫ u.arrow) j
      rw [hJ]
      exact hI)
    refine hh.bind ?_
    intro V e ⟨K, hK, hG⟩
    have hk : Ideal.Mem (Ideal.obj P) K ((e ≫ I) ≫ v.arrow) := by
      change Ideal.Mem (Ideal.obj P) K (e ≫ I ≫ v.arrow) at hK
      simpa only [Category.assoc] using hK
    refine ((Ideal.mem_extend (Ideal.yoneda P ≫ Ideal.yoneda (Ideal.obj P)) (e ≫ I) K).mp hk).map
      fun _ d ⟨p, hp, hsub⟩ => ⟨p, by
      simpa only [Category.assoc] using hp, ?_⟩
    have hle : (Ideal.obj P).relates (d ≫ K) (p ≫ (Ideal.yoneda P).arrow) := by
      simpa only [OmegaFunctor.arrow_comp, ← Category.assoc p, Ideal.mem_yoneda] using hsub
    exact (holds_trace ..).mpr (by
      simpa only [Category.assoc] using h.upper (d ≫ e ≫ j) _ _ hle (Family.reindex d hG))

theorem extension_substitute (F : Subobject (P.carrier ⊗ Γ)) (g : Δ ⟶ Γ) :
    Family.changeParam (extension P F) g = extension P (Family.changeParam F g) := by
  apply Matrix.eq_of_pairs
  intro T I j
  change Family.Holds (Family.changeParam (extension P F) g) I j ↔
    Family.Holds (extension P (Family.changeParam F g)) I j
  simp only [Family.holds_changeParam, holds_extension, Category.assoc]

theorem trace_substitute (G : Subobject ((Ideal.obj P).carrier ⊗ Γ)) (g : Δ ⟶ Γ) :
    Family.changeParam (trace P G) g = trace P (Family.changeParam G g) := by
  apply Matrix.eq_of_pairs
  intro T p j
  change Family.Holds (Family.changeParam (trace P G) g) p j ↔
    Family.Holds (trace P (Family.changeParam G g)) p j
  simp only [Family.holds_changeParam, holds_trace]

/-- The trace isomorphism on generalized families, natural by substitution. -/
def traceOrderIso :
    {G : Subobject ((Ideal.obj P).carrier ⊗ Γ) // IsOpen (free P) G} ≃o
      {F : Subobject (P.carrier ⊗ Γ) // Upper.IsUpper P F} where
  toFun G := ⟨trace P G.val, trace_upper P G.property⟩
  invFun F := ⟨extension P F.val, extension_open P F.val⟩
  left_inv G := Subtype.ext (extension_trace P G.property)
  right_inv F := Subtype.ext (trace_extension P F.property)
  map_rel_iff' := by
    intro G H
    change trace P G.val ≤ trace P H.val ↔ G.val ≤ H.val
    constructor
    · intro h
      rw [← extension_trace P G.property, ← extension_trace P H.property]
      apply Matrix.le_iff_pairs.mpr
      intro T I j hi
      apply (holds_extension ..).mpr
      exact ((holds_extension ..).mp hi).map fun _ e ⟨p, hp, hg⟩ =>
        ⟨p, hp, Matrix.le_iff_pairs.mp h _ _ hg⟩
    · intro h
      exact leOfHom ((Subobject.pullback ((Ideal.yoneda P).arrow ▷ Γ)).map (homOfLE h))

end EffectiveDomainTheory.Scott
