import EffectiveDomainTheory.Realizers.RelativeEvaluator
import EffectiveDomainTheory.Realizers.RelativePresentations
import EffectiveDomainTheory.Realizers.RelativePartialElements
import EffectiveDomainTheory.Realizers.Signatures
import EffectiveTopos.Topos.ConstantObjects

/-!
# The relative presentation theorem (§26: Theorem 26.1)

Fix a finitary coherent theory `T` (`CoherentSignature.Theory`). A split external
model in `RT(B, A)` consists of

* PER presentations `ρ_s` of the carriers;
* tracked operations: name maps `P_{ρ⃗} → P_{ρ_ω}` that are extensional for the PERs;
* proof-name presentations of the ordinary relations: a partitioned proof-name assembly over the
  context names, with a tracked equality-transport operation;
* saturated tracked streams for the semidecidable relations;
* split search presentations (Proposition 25.6) for the designated overt sorts;
* tracked proof transformations for the axioms, over the context names.

An arrow consists of tracked extensional carrier maps preserving the operations, with proof
transformations witnessing ordinary relation preservation and support inclusion for semidecidable
relations. Equality of arrows is equality of the induced carrier maps; the witnesses are not
components of arrow equality (§26.1).

**Theorem 26.1**: internalization is an equivalence between split external models and internal
models (`CoherentSignature.Model`) on modest carriers, with semidecidable relations `Σ`-classified
and designated overt carriers overt.

The context of a list of sorts is presented by the product of the PER name assemblies
(`ctxNames`), with the product cover `ctxCover`. The formulas of the theory are translated into
the formulas of §25.2 over these covers (`translate`), so that Lemma 25.3 and Corollary 25.4
apply to the axioms.

* Contexts: `ctxNames`, `ctxAsm`, `ctxQuot`, `ctxCover`, `ctxIso`, `ctxCover_eq`,
  `ctxCover_eq_iff`, `exists_ctxDesc` (descent of extensional name maps), `nameCtx`,
  `nameCtx_cons` (context extension is §25.2's `NameContext.extend`), `ctxVar`, `nameTuple`.
* Objects: `ExtData`, `ExtModel`; the internalization `ExtData.toStructure` (operations by
  descent, ordinary relations by regular images, semidecidable relations by Theorem 4.14,
  `ExtData.pos_semidecidable`, search by Proposition 25.6, `ExtData.overt`), with the selected
  proof covers `ExtData.relCover` (Proposition 25.1, `imageSubobject_eq_of_transport`),
  `ExtData.translate`, `ExtData.interp_translate` and `ExtModel.toModel` (validity by
  Corollary 25.4).
* Arrows: `ExtArrow`, `ExtArrow.map`, `ExtArrow.toHom`, `ExtArrow.setoid` (equality of
  interpreted carrier maps), `ExtModel.category`, `ExtArrow.exists_of_name` (§26.1:
  preservation is independent of the carrier trackers).
* The equivalence: `internalize`, `internalize_faithful`, `internalize_full`
  (`exists_arrow_of_hom`), `internalize_essSurj` (`exists_extModel`, `extModel`,
  `extModelIso`), `internalize_isEquivalence`.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v

namespace EffectiveDomainTheory.Relative

open EffectiveTopos EffectiveTopos.Computability EffectiveTopos.Realizability
open EffectiveTopos.RealizabilityObject
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory
open IndexedLogic InternalLogic
open CoherentSignature (Signature Theory Var ctx ctxMap tuple Structure Model)

variable {A : Type u} (p : RelativePCA A)

/-! ### Presented contexts -/

section Contexts

variable {S : Type} (per : S → PER A)

/-- The carrier `X_ρ` of a PER-presented sort. -/
abbrev perCarrier (s : S) : RealizabilityObject.{u, max u v} p :=
  Assembly.quotientObject (perAssembly.{u, v} (p := p) (per s))

/-- The names of a context: tuples of valid names. -/
def ctxNames : List S → Assembly.{u, max u v} p
  | [] => Assembly.partitionedUnit p
  | s :: Γ => Assembly.product (ctxNames Γ) (perCover (per s))

instance ctxNames_partitioned : (Γ : List S) → Assembly.IsPartitioned (ctxNames.{u, v} p per Γ)
  | [] => inferInstanceAs (Assembly.IsPartitioned (Assembly.partitionedUnit p))
  | _ :: Γ =>
    have := ctxNames_partitioned Γ
    inferInstanceAs (Assembly.IsPartitioned (Assembly.product _ _))

/-- The assembly of tuples of classes. -/
def ctxAsm : List S → Assembly.{u, max u v} p
  | [] => Assembly.partitionedUnit p
  | s :: Γ => Assembly.product (ctxAsm Γ) (perAssembly (per s))

/-- The quotient of tuples of names by the PERs. -/
def ctxQuot : (Γ : List S) → ctxNames.{u, v} p per Γ ⟶ ctxAsm p per Γ
  | [] => 𝟙 _
  | s :: Γ => prodMap (ctxQuot Γ) (perQuotient (per s))

/-- The context cover `P_{ρ⃗} ↠ X_{ρ⃗}`. -/
def ctxCover : (Γ : List S) →
    Assembly.quotientObject (ctxNames.{u, v} p per Γ) ⟶ ctx (perCarrier p per) Γ
  | [] => toUnit _
  | s :: Γ => (Assembly.productComparisonIso _ _).hom ≫
      (ctxCover Γ ⊗ₘ Assembly.quotientMap (perQuotient (per s)))

/-- The context of carriers is the quotient object of the tuples of classes. -/
def ctxIso : (Γ : List S) →
    Assembly.quotientObject (ctxAsm.{u, v} p per Γ) ≅ ctx (perCarrier p per) Γ
  | [] => (RealizabilityObject.globalOneIsTerminal.{u, v} (p := p)).uniqueUpToIso
      isTerminalTensorUnit
  | _ :: Γ => Assembly.productComparisonIso _ _ ≪≫ tensorIso (ctxIso Γ) (Iso.refl _)

theorem ctxCover_eq : (Γ : List S) →
    ctxCover.{u, v} p per Γ = Assembly.quotientMap (ctxQuot p per Γ) ≫ (ctxIso p per Γ).hom
  | [] => toUnit_unique _ _
  | s :: Γ => by
    have h := prodMap_comparison (ctxQuot.{u, v} p per Γ) (perQuotient.{u, v} (p := p) (per s))
    change (Assembly.productComparisonIso _ _).hom ≫ (ctxCover p per Γ ⊗ₘ _) =
      Assembly.quotientMap (prodMap _ _) ≫ (Assembly.productComparisonIso _ _).hom ≫
        ((ctxIso p per Γ).hom ⊗ₘ 𝟙 _)
    rw [← Category.assoc, h, Category.assoc, tensorHom_comp_tensorHom, ← ctxCover_eq Γ,
      Category.comp_id]

instance ctxCover_regularEpi : (Γ : List S) → IsRegularEpi (ctxCover.{u, v} p per Γ)
  | [] => by
    change IsRegularEpi (toUnit _)
    have : IsIso (toUnit (Assembly.quotientObject (ctxNames.{u, v} p per []))) :=
      ⟨⟨RealizabilityObject.globalOneIsTerminal.from _,
        RealizabilityObject.globalOneIsTerminal.hom_ext _ _, toUnit_unique _ _⟩⟩
    infer_instance
  | s :: Γ => by
    have := ctxCover_regularEpi Γ
    change IsRegularEpi ((Assembly.productComparisonIso _ _).hom ≫ (ctxCover p per Γ ⊗ₘ _))
    rw [tensorHom_def]
    have := isRegularEpi_comp (ctxCover p per Γ ▷
      Assembly.quotientObject (perCover.{u, v} (p := p) (per s)))
      (ctx (perCarrier p per) Γ ◁ Assembly.quotientMap (perQuotient (per s)))
    exact isRegularEpi_comp _ _

instance ctxQuot_regularEpi (Γ : List S) :
    IsRegularEpi (Assembly.quotientMap (ctxQuot.{u, v} p per Γ)) := by
  have h : Assembly.quotientMap (ctxQuot.{u, v} p per Γ) =
      ctxCover p per Γ ≫ (ctxIso p per Γ).inv := by
    rw [ctxCover_eq, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [h]
  exact isRegularEpi_comp _ _

/-- The presented context, as a context of §25.2. -/
def nameCtx (Γ : List S) : NameContext.{u, v} p where
  names := ctxNames p per Γ
  obj := ctx (perCarrier p per) Γ
  cover := ctxCover p per Γ

/-- A presented sort, as a one-variable context. -/
def sortCtx (s : S) : NameContext.{u, v} p where
  names := perCover (per s)
  obj := perCarrier p per s
  cover := Assembly.quotientMap (perQuotient (per s))

theorem nameCtx_cons (s : S) (Γ : List S) :
    nameCtx.{u, v} p per (s :: Γ) = (nameCtx p per Γ).extend (sortCtx p per s) := rfl

variable {p per}

/-- Two name tuples present the same element of the context iff they are PER-equivalent. -/
theorem ctxCover_eq_iff {Γ : List S} {W : Assembly.{u, max u v} p}
    (α β : W ⟶ ctxNames.{u, v} p per Γ) :
    Assembly.quotientMap α ≫ ctxCover p per Γ = Assembly.quotientMap β ≫ ctxCover p per Γ ↔
      ∀ w, ctxQuot p per Γ (α w) = ctxQuot p per Γ (β w) := by
  rw [ctxCover_eq, ← Category.assoc, ← Category.assoc, cancel_mono, ← quotientMap_comp,
    ← quotientMap_comp]
  constructor
  · intro h w
    have := Assembly.embedding.map_injective h
    exact congrArg (fun f => f w) this
  · intro h
    exact congrArg _ (Assembly.Hom.ext h)

/-- Descent of a tracked name map that is extensional for the PERs. -/
theorem exists_ctxDesc {Γ : List S} {Y : Assembly.{u, max u v} p}
    (g : ctxNames.{u, v} p per Γ ⟶ Y)
    (hg : ∀ a b, ctxQuot p per Γ a = ctxQuot p per Γ b → g a = g b) :
    ∃ f : ctx (perCarrier p per) Γ ⟶ Assembly.quotientObject Y,
      ctxCover p per Γ ≫ f = Assembly.quotientMap g := by
  refine exists_desc_of_regularEpi _ _ fun {K} a b hab => ?_
  obtain ⟨c⟩ := CoverOf.nonempty K
  obtain ⟨a', ha'⟩ := Assembly.embedding_full (c.cover ≫ a)
  obtain ⟨b', hb'⟩ := Assembly.embedding_full (c.cover ≫ b)
  have h : Assembly.quotientMap a' ≫ ctxCover p per Γ =
      Assembly.quotientMap b' ≫ ctxCover p per Γ := by
    rw [ha', hb', Category.assoc, Category.assoc, hab]
  have h' : a' ≫ g = b' ≫ g :=
    Assembly.Hom.ext fun w => hg _ _ ((ctxCover_eq_iff a' b').mp h w)
  rw [← cancel_epi c.cover, ← Category.assoc, ← Category.assoc]
  change _ = _
  rw [← ha', ← hb']
  change Assembly.quotientMap a' ≫ _ = Assembly.quotientMap b' ≫ _
  rw [← quotientMap_comp, ← quotientMap_comp, h']


variable (p per) in
/-- The name of a variable: projection of a tuple of names. -/
def ctxVar : {Γ : List S} → {s : S} → Var Γ s → (ctxNames.{u, v} p per Γ ⟶ perCover (per s))
  | _, _, .zero => Assembly.snd _ _
  | _ :: Γ, _, .succ v => Assembly.fst (ctxNames p per Γ) (perCover (per _)) ≫ ctxVar v

variable (p per) in
/-- Tupling of names. -/
def nameTuple {W : Assembly.{u, max u v} p} : (Δ : List S) →
    ((t : S) → Var Δ t → (W ⟶ perCover.{u, v} (p := p) (per t))) → (W ⟶ ctxNames p per Δ)
  | [], _ => Assembly.partitionedUnitIsTerminal.from W
  | s :: Δ, f => Assembly.pairLift (nameTuple Δ fun t v => f t v.succ) (f s .zero)

variable (p per) in
theorem nameTuple_var {W : Assembly.{u, max u v} p} :
    {Δ : List S} → (f : (t : S) → Var Δ t → (W ⟶ perCover.{u, v} (p := p) (per t))) →
      {t : S} → (v : Var Δ t) → nameTuple p per Δ f ≫ ctxVar p per v = f t v
  | _ :: _, _, _, .zero => Assembly.pairLift_snd _ _
  | s :: Δ, f, _, .succ v => by
    change nameTuple p per (s :: Δ) f ≫ Assembly.fst (ctxNames p per Δ) (perCover (per s)) ≫
      ctxVar p per v = _
    rw [← Category.assoc, nameTuple, Assembly.pairLift_fst]
    exact nameTuple_var (fun t v => f t v.succ) v

/-- The cover commutes with variable projections. -/
theorem ctxCover_var : {Γ : List S} → {s : S} → (v : Var Γ s) →
    ctxCover.{u, v} p per Γ ≫ v.proj =
      Assembly.quotientMap (ctxVar p per v ≫ perQuotient (per s))
  | _, _, .zero => by
    change ((Assembly.productComparisonIso _ _).hom ≫ (_ ⊗ₘ _)) ≫ snd _ _ = _
    rw [Category.assoc, tensorHom_snd, ← Category.assoc, quotientMap_snd_eq, quotientMap_comp]
    rfl
  | _, _, .succ v => by
    change ((Assembly.productComparisonIso _ _).hom ≫ (_ ⊗ₘ _)) ≫ fst _ _ ≫ v.proj = _
    rw [Category.assoc, tensorHom_fst_assoc, ← Category.assoc, quotientMap_fst_eq,
      ctxCover_var v, ← quotientMap_comp]
    rfl

/-- The cover commutes with tupling. -/
theorem nameTuple_ctxCover {W : Assembly.{u, max u v} p} {Δ : List S}
    (f : (t : S) → Var Δ t → (W ⟶ perCover.{u, v} (p := p) (per t)))
    (g : (t : S) → Var Δ t → (Assembly.quotientObject W ⟶ perCarrier p per t))
    (h : ∀ t v, Assembly.quotientMap (f t v ≫ perQuotient (per t)) = g t v) :
    Assembly.quotientMap (nameTuple p per Δ f) ≫ ctxCover p per Δ = tuple Δ g :=
  CoherentSignature.ctx_hom_ext fun t v => by
    rw [Category.assoc, ctxCover_var, CoherentSignature.tuple_proj, ← quotientMap_comp,
      ← Category.assoc, nameTuple_var, h]

end Contexts

/-! ### Maps of presented contexts -/

section NameMaps

variable {p}

/-- Descent of an extensional name map along `P_ρ ↠ X_ρ`. -/
def perDesc {ρ : PER A} {Y : Assembly.{u, max u v} p} (f : perCover.{u, v} (p := p) ρ ⟶ Y)
    (hf : ∀ a b, perQuotient ρ a = perQuotient ρ b → f a = f b) :
    perAssembly.{u, v} (p := p) ρ ⟶ Y where
  toFun x := Quotient.lift (s := ρ.setoid) (fun a => f (ULift.up a))
    (fun a b h => hf _ _ ((perQuotient_eq_iff ρ (ULift.up a) (ULift.up b)).mpr h)) x.down
  tracked := by
    obtain ⟨r, hr, H⟩ := f.tracked
    refine ⟨r, hr, ?_⟩
    rintro a ⟨x⟩ ⟨ha, rfl⟩
    exact H a (ULift.up ⟨a, ha⟩) rfl

@[simp] theorem perQuotient_perDesc {ρ : PER A} {Y : Assembly.{u, max u v} p}
    (f : perCover.{u, v} (p := p) ρ ⟶ Y)
    (hf : ∀ a b, perQuotient ρ a = perQuotient ρ b → f a = f b) :
    perQuotient ρ ≫ perDesc f hf = f :=
  Assembly.Hom.ext fun _ => rfl

variable {S : Type} {per₁ per₂ per₃ : S → PER A}

variable (p) in
/-- The map of name tuples induced by name maps of the sorts. -/
def ctxNameMap (name : ∀ s, perCover.{u, v} (p := p) (per₁ s) ⟶ perCover (per₂ s)) :
    (Γ : List S) → ctxNames p per₁ Γ ⟶ ctxNames p per₂ Γ
  | [] => 𝟙 _
  | s :: Γ => prodMap (ctxNameMap name Γ) (name s)

theorem ctxNameMap_var (name : ∀ s, perCover.{u, v} (p := p) (per₁ s) ⟶ perCover (per₂ s)) :
    {Γ : List S} → {t : S} → (v : Var Γ t) →
      ctxNameMap p name Γ ≫ ctxVar p per₂ v = ctxVar p per₁ v ≫ name t
  | _, _, .zero => Assembly.pairLift_snd _ _
  | s :: Γ, _, .succ v => by
    change prodMap (ctxNameMap p name Γ) (name s) ≫ Assembly.fst (ctxNames p per₂ Γ)
      (perCover (per₂ s)) ≫ ctxVar p per₂ v =
        (Assembly.fst (ctxNames p per₁ Γ) (perCover (per₁ s)) ≫ ctxVar p per₁ v) ≫ _
    rw [← Category.assoc, prodMap, Assembly.pairLift_fst, Category.assoc, Category.assoc,
      ctxNameMap_var name v]

theorem ctxNameMap_id_apply : (Γ : List S) → (x : ctxNames.{u, v} p per₁ Γ) →
    ctxNameMap p (fun s => 𝟙 (perCover.{u, v} (p := p) (per₁ s))) Γ x = x
  | [], _ => rfl
  | _ :: Γ, x => Prod.ext (ctxNameMap_id_apply Γ x.1) rfl

theorem ctxNameMap_id (Γ : List S) :
    ctxNameMap p (fun s => 𝟙 (perCover.{u, v} (p := p) (per₁ s))) Γ = 𝟙 _ :=
  Assembly.Hom.ext (ctxNameMap_id_apply Γ)

theorem ctxNameMap_comp_apply (f : ∀ s, perCover.{u, v} (p := p) (per₁ s) ⟶ perCover (per₂ s))
    (g : ∀ s, perCover.{u, v} (p := p) (per₂ s) ⟶ perCover (per₃ s)) :
    (Γ : List S) → (x : ctxNames.{u, v} p per₁ Γ) →
      ctxNameMap p (fun s => f s ≫ g s) Γ x = ctxNameMap p g Γ (ctxNameMap p f Γ x)
  | [], _ => rfl
  | _ :: Γ, x => Prod.ext (ctxNameMap_comp_apply f g Γ x.1) rfl

theorem ctxNameMap_comp (f : ∀ s, perCover.{u, v} (p := p) (per₁ s) ⟶ perCover (per₂ s))
    (g : ∀ s, perCover.{u, v} (p := p) (per₂ s) ⟶ perCover (per₃ s)) (Γ : List S) :
    ctxNameMap p (fun s => f s ≫ g s) Γ = ctxNameMap p f Γ ≫ ctxNameMap p g Γ :=
  Assembly.Hom.ext (ctxNameMap_comp_apply f g Γ)

/-- Carrier maps presented by name maps commute with the context covers. -/
theorem ctxCover_ctxMap (name : ∀ s, perCover.{u, v} (p := p) (per₁ s) ⟶ perCover (per₂ s))
    (g : ∀ s, perCarrier p per₁ s ⟶ perCarrier p per₂ s)
    (hg : ∀ s, Assembly.quotientMap (perQuotient (per₁ s)) ≫ g s =
      Assembly.quotientMap (name s ≫ perQuotient (per₂ s))) (Γ : List S) :
    ctxCover p per₁ Γ ≫ ctxMap g Γ =
      Assembly.quotientMap (ctxNameMap p name Γ) ≫ ctxCover p per₂ Γ :=
  CoherentSignature.ctx_hom_ext fun t v => by
    rw [Category.assoc, CoherentSignature.ctxMap_proj, ← Category.assoc, ctxCover_var,
      quotientMap_comp, Category.assoc, hg, Category.assoc, ctxCover_var, ← quotientMap_comp,
      ← quotientMap_comp, ← Category.assoc (ctxNameMap p name Γ), ctxNameMap_var,
      Category.assoc]

end NameMaps

/-! ### Images, transport and isomorphisms -/

theorem pullback_exists_comp_iso {C : Type*} [Category C] [HasPullbacks C] [HasImages C]
    {X Y Z : C} (q : X ⟶ Y) (e : Y ≅ Z) (S : Subobject X) :
    (Subobject.pullback (q ≫ e.hom)).obj ((Subobject.«exists» (q ≫ e.hom)).obj S) =
      (Subobject.pullback q).obj ((Subobject.«exists» q).obj S) := by
  rw [Subobject.exists_comp, Subobject.pullback_comp]
  rw [Subobject.exists_iso_map, Subobject.pullback_map_self]

variable {p} in
/-- **Proposition 25.1**, the image form: with tracked equality transport, the image of the
proof-name endpoint is the pulled-back regular image of the relation. -/
theorem imageSubobject_eq_of_transport {PR P X : Assembly.{u, max u v} p}
    [Assembly.IsPartitioned PR] [Assembly.IsPartitioned P] (q : P ⟶ X) (d : PR ⟶ P)
    (tr : EqualityTransport q d) :
    imageSubobject (Assembly.quotientMap d) = (Subobject.pullback (Assembly.quotientMap q)).obj
      (imageSubobject (Assembly.quotientMap d ≫ Assembly.quotientMap q)) := by
  have := (relative_extensional_cover_criterion q d).mpr ⟨tr⟩
  have h₁ : (Subobject.pullback (Assembly.quotientMap q)).obj
      (interpretedRelation (Assembly.quotientMap q) (Assembly.quotientMap d)) =
        Subobject.mk (pullback.fst (Assembly.quotientMap q) (interpretedRelation
          (Assembly.quotientMap q) (Assembly.quotientMap d)).arrow) := by
    conv_lhs => rw [← Subobject.mk_arrow (interpretedRelation _ _)]
    exact Subobject.pullback_obj_mk (IsPullback.of_hasPullback _ _).flip
  change _ = (Subobject.pullback _).obj (interpretedRelation _ _)
  rw [h₁, ← imageSubobject_mono, ← imageSubobject_comp_of_strongEpi
    (coverComparison (Assembly.quotientMap q) (Assembly.quotientMap d)), coverComparison,
    pullback.lift_fst]

/-! ### Split external models -/

instance subobjectJoins :
    CoherentSignature.SubobjectJoins (RealizabilityObject.{u, max u v} p) where
  le_sup_left a b := le_sup_left (a := a) (b := b)
  le_sup_right a b := le_sup_right (a := a) (b := b)
  sup_le h k := sup_le h k
  bot_le a := bot_le (a := a)

section External

variable (T : Theory)

/-- The data of a split external model of `T` (§26), apart from the axiom transformations. -/
structure ExtData where
  /-- PER presentations of the carriers. -/
  per : T.Sorts → PER A
  /-- Tracked operations on names. -/
  opName : (ω : T.Op) → ctxNames.{u, v} p per (T.opArity ω) ⟶ perCover (per (T.opSort ω))
  /-- The operations are extensional for the PERs. -/
  op_ext : ∀ ω a b, ctxQuot p per (T.opArity ω) a = ctxQuot p per (T.opArity ω) b →
    perQuotient (per (T.opSort ω)) (opName ω a) = perQuotient (per (T.opSort ω)) (opName ω b)
  /-- Proof names of an ordinary relation. -/
  relNames : T.Rel → Assembly.{u, max u v} p
  [relNames_partitioned : ∀ R, Assembly.IsPartitioned (relNames R)]
  /-- The proof-name endpoint. -/
  relEndpoint : (R : T.Rel) → relNames R ⟶ ctxNames p per (T.relArity R)
  /-- Tracked equality transport of proof names. -/
  transport : ∀ R, EqualityTransport (ctxQuot p per (T.relArity R)) (relEndpoint R)
  /-- The stream of a semidecidable relation. -/
  posStream : (R : T.PosRel) → ctxNames p per (T.posArity R) ⟶ streams.{u, v} p
  /-- The streams are saturated: their hits are closed under PER-equivalence. -/
  pos_saturated : ∀ R a b, ctxQuot p per (T.posArity R) a = ctxQuot p per (T.posArity R) b →
    a ∈ Hit (posStream R) → b ∈ Hit (posStream R)
  /-- Split search presentations of the designated overt sorts. -/
  search : ∀ s, T.overtSort s → SplitSearchPresentation.{u, v} (p := p) (per s)

attribute [instance] ExtData.relNames_partitioned

namespace ExtData

variable {p T} (D : ExtData.{u, v} p T)

/-- The carriers `X_{ρ_s}`. -/
abbrev carrier (s : T.Sorts) : RealizabilityObject.{u, max u v} p := perCarrier p D.per s

theorem exists_op (ω : T.Op) :
    ∃ f : ctx D.carrier (T.opArity ω) ⟶ D.carrier (T.opSort ω),
      ctxCover p D.per _ ≫ f = Assembly.quotientMap (D.opName ω ≫ perQuotient _) :=
  exists_ctxDesc _ fun a b h => D.op_ext ω a b h

/-- The operations, internalized by descent. -/
def op (ω : T.Op) : ctx D.carrier (T.opArity ω) ⟶ D.carrier (T.opSort ω) :=
  (D.exists_op ω).choose

theorem cover_op (ω : T.Op) :
    ctxCover p D.per _ ≫ D.op ω = Assembly.quotientMap (D.opName ω ≫ perQuotient _) :=
  (D.exists_op ω).choose_spec

/-- The ordinary relations, internalized by regular images. -/
def rel (R : T.Rel) : Subobject (ctx D.carrier (T.relArity R)) :=
  imageSubobject (Assembly.quotientMap (D.relEndpoint R) ≫ ctxCover p D.per _)

/-- The semidecidable relations, internalized as the images of the stream classifiers. -/
def pos (R : T.PosRel) : Subobject (ctx D.carrier (T.posArity R)) :=
  (Subobject.«exists» (ctxCover p D.per _)).obj (streamClassifier (D.posStream R))

/-- The internal structure. -/
def toStructure : Structure T.toSignature (RealizabilityObject.{u, max u v} p) where
  carrier := D.carrier
  op := D.op
  rel := D.rel
  pos := D.pos

theorem pullback_rel (R : T.Rel) :
    (Subobject.pullback (ctxCover p D.per _)).obj (D.rel R) =
      imageSubobject (Assembly.quotientMap (D.relEndpoint R)) := by
  rw [rel, ← exists_imageSubobject, ctxCover_eq, pullback_exists_comp_iso,
    exists_imageSubobject]
  exact (imageSubobject_eq_of_transport _ _ (D.transport R)).symm

/-- The selected proof cover of an ordinary relation. -/
def relCover (R : T.Rel) : ProofCover (ctxCover p D.per (T.relArity R)) (D.rel R) :=
  ⟨D.relNames R, inferInstance, D.relEndpoint R, (D.pullback_rel R).symm⟩

theorem pullback_pos (R : T.PosRel) :
    (Subobject.pullback (ctxCover p D.per _)).obj (D.pos R) =
      streamClassifier (D.posStream R) := by
  rw [pos, ctxCover_eq, pullback_exists_comp_iso,
    pullback_exists_streamClassifier_of_invariant _ _ (D.pos_saturated R)]

/-- **Theorem 4.14**: a semidecidable relation given by a saturated stream is `Σ`-classified. -/
theorem pos_semidecidable (R : T.PosRel) : Semidecidable p (D.pos R) :=
  semidecidable_of_cover (ctxCover p D.per _) _ (by
    rw [pullback_pos]
    exact streamClassifier_semidecidable _)

/-- **Proposition 25.6**: a sort with a split search presentation is overt. -/
theorem overt (s : T.Sorts) (hs : T.overtSort s) :
    Overt truthRepresentation (sigmaTruth.{u, v} p) (D.carrier s) :=
  (overt_iff_splitSearchPresentation (D.per s)).mpr ⟨D.search s hs⟩

/-! ### Translation of formulas into formula covers -/

/-- The tracked evaluator of a term on names. -/
def nameEval {Γ : List T.Sorts} : {s : T.Sorts} → CoherentSignature.Term T.toSignature Γ s →
    (ctxNames.{u, v} p D.per Γ ⟶ perCover (D.per s))
  | _, .var v => ctxVar p D.per v
  | _, .op ω args => nameTuple p D.per _ (fun t v => nameEval (args t v)) ≫ D.opName ω

/-- The tracked evaluator of an assignment of terms. -/
def nameArgs {Γ Δ : List T.Sorts} (args : CoherentSignature.Args T.toSignature Γ Δ) :
    ctxNames.{u, v} p D.per Γ ⟶ ctxNames p D.per Δ :=
  nameTuple p D.per Δ fun t v => D.nameEval (args t v)

/-- The evaluator of a term tracks its interpretation. -/
theorem cover_term {Γ : List T.Sorts} : {s : T.Sorts} →
    (t : CoherentSignature.Term T.toSignature Γ s) →
    ctxCover p D.per Γ ≫ t.interp D.toStructure =
      Assembly.quotientMap (D.nameEval t ≫ perQuotient (D.per s))
  | _, .var v => ctxCover_var v
  | _, .op ω args => by
    change ctxCover p D.per _ ≫ tuple _ (fun t v => (args t v).interp D.toStructure) ≫
      D.op ω = _
    rw [← Category.assoc, CoherentSignature.comp_tuple, ← nameTuple_ctxCover
      (fun t v => D.nameEval (args t v)) _ (fun t v => (cover_term (args t v)).symm),
      Category.assoc, cover_op, ← quotientMap_comp]
    rfl

theorem cover_args {Γ Δ : List T.Sorts} (args : CoherentSignature.Args T.toSignature Γ Δ) :
    Assembly.quotientMap (D.nameArgs args) ≫ ctxCover p D.per Δ =
      ctxCover p D.per Γ ≫ CoherentSignature.Args.interp D.toStructure args := by
  rw [nameArgs, nameTuple_ctxCover _ _ (fun t v => (D.cover_term (args t v)).symm),
    CoherentSignature.comp_tuple]

/-- The formula over the context cover with the selected atomic covers (§25.2). -/
def translate : {Γ : List T.Sorts} → CoherentSignature.Formula T.toSignature Γ →
    Formula (nameCtx.{u, v} p D.per Γ)
  | _, .eq a b => .eq (a.interp D.toStructure) (b.interp D.toStructure)
      (D.nameEval a ≫ perQuotient _) (D.nameEval b ≫ perQuotient _) (D.cover_term a)
      (D.cover_term b)
  | _, .rel R args => .rel (Δ := nameCtx p D.per (T.relArity R)) (D.relCover R)
      (CoherentSignature.Args.interp D.toStructure args) (D.nameArgs args) (D.cover_args args)
  | _, .pos R args => .pos (Δ := nameCtx p D.per (T.posArity R)) (D.posStream R)
      (D.pullback_pos R).symm (CoherentSignature.Args.interp D.toStructure args)
      (D.nameArgs args) (D.cover_args args)
  | _, .top => .top
  | _, .bot => .bot
  | _, .conj φ ψ => .conj (translate φ) (translate ψ)
  | _, .disj φ ψ => .disj (translate φ) (translate ψ)
  | _, .ex s φ => .ex (sortCtx p D.per s) (translate φ)

theorem interp_translate : {Γ : List T.Sorts} → (φ : CoherentSignature.Formula T.toSignature Γ) →
    (D.translate φ).interp = φ.interp D.toStructure
  | _, .eq _ _ => rfl
  | _, .rel _ _ => rfl
  | _, .pos _ _ => rfl
  | _, .top => rfl
  | _, .bot => rfl
  | _, .conj φ ψ => by
    change (D.translate φ).interp ⊓ (D.translate ψ).interp = _
    rw [interp_translate φ, interp_translate ψ]
    rfl
  | _, .disj φ ψ => by
    change (D.translate φ).interp ⊔ (D.translate ψ).interp = _
    rw [interp_translate φ, interp_translate ψ]
    rfl
  | _, .ex s φ => by
    change (Subobject.«exists» (fst _ _)).obj (D.translate φ).interp = _
    rw [interp_translate φ]
    rfl

end ExtData

/-- A split external model of `T` (§26): external data with tracked proof transformations
`P_φ → P_ψ` over the context names for the axioms `φ ⊢ ψ`. -/
structure ExtModel extends ExtData.{u, v} p T where
  axiomProof : ∀ a, (toExtData.translate (T.premise a)).proofCover.obj ⟶
    (toExtData.translate (T.conclusion a)).proofCover.obj
  axiomProof_endpoint : ∀ a, axiomProof a ≫
      (toExtData.translate (T.conclusion a)).proofCover.endpoint =
    (toExtData.translate (T.premise a)).proofCover.endpoint

/-- The internal models in `RT(B, A)`: semidecidable relations `Σ`-classified, overt sorts
overt. -/
abbrev InternalModel (T : Theory) :=
  Model (C := RealizabilityObject.{u, max u v} p) truthRepresentation (sigmaTruth.{u, v} p) T

/-- **Theorem 26.1**, objects: internalization of a split external model. Axiom
transformations give validity by Corollary 25.4. -/
def ExtModel.toModel (M : ExtModel.{u, v} p T) : InternalModel.{u, v} p T where
  toStructure := M.toExtData.toStructure
  pos_admissible R := M.pos_semidecidable R
  overt s hs := M.overt s hs
  valid a := by
    rw [← M.interp_translate, ← M.interp_translate]
    exact (Formula.sequent_valid_iff _ _).mpr ⟨M.axiomProof a, M.axiomProof_endpoint a⟩

/-! ### Arrows of split external models (§26.1) -/

section Arrows

variable {p T}

/-- The tracked data of an arrow of split external models: tracked extensional carrier maps on
names, preserving the operations up to the target PERs, with proof transformations for the
ordinary relations and support inclusion for the semidecidable relations. -/
structure ExtArrow (M N : ExtModel.{u, v} p T) where
  /-- The tracked carrier maps on names. -/
  name : ∀ s, perCover.{u, v} (p := p) (M.per s) ⟶ perCover (N.per s)
  name_ext : ∀ s a b, perQuotient (M.per s) a = perQuotient (M.per s) b →
    perQuotient (N.per s) (name s a) = perQuotient (N.per s) (name s b)
  op : ∀ ω a, perQuotient (N.per (T.opSort ω)) (name _ (M.opName ω a)) =
    perQuotient (N.per (T.opSort ω)) (N.opName ω (ctxNameMap p name _ a))
  /-- The proof transformations of the ordinary relations. -/
  relProof : ∀ R, M.relNames R ⟶ N.relNames R
  relProof_endpoint : ∀ R,
    relProof R ≫ N.relEndpoint R = M.relEndpoint R ≫ ctxNameMap p name _
  pos : ∀ R a, a ∈ Hit (M.posStream R) → ctxNameMap p name _ a ∈ Hit (N.posStream R)

namespace ExtArrow

variable {M N K : ExtModel.{u, v} p T}

/-- The interpreted carrier maps `X_{ρ_s} → X_{τ_s}`. -/
def map (f : ExtArrow M N) (s : T.Sorts) : M.carrier s ⟶ N.carrier s :=
  Assembly.quotientMap (perDesc (f.name s ≫ perQuotient _) (f.name_ext s))

theorem quotient_map (f : ExtArrow M N) (s : T.Sorts) :
    Assembly.quotientMap (perQuotient (M.per s)) ≫ f.map s =
      Assembly.quotientMap (f.name s ≫ perQuotient (N.per s)) := by
  rw [map, ← quotientMap_comp, perQuotient_perDesc]

theorem map_eq_iff (f g : ExtArrow M N) (s : T.Sorts) :
    f.map s = g.map s ↔ ∀ a, perQuotient (N.per s) (f.name s a) =
      perQuotient (N.per s) (g.name s a) := by
  rw [← cancel_epi (Assembly.quotientMap (perQuotient (M.per s))), quotient_map, quotient_map]
  constructor
  · intro h a
    exact congrArg (fun k => k a) (Assembly.embedding.map_injective h)
  · intro h
    exact congrArg _ (Assembly.Hom.ext h)

/-- **Theorem 26.1**, arrows: the internal homomorphism of an arrow. -/
def toHom (f : ExtArrow M N) : Structure.Hom M.toModel.toStructure N.toModel.toStructure where
  map := f.map
  op ω := by
    rw [← cancel_epi (ctxCover p M.per _)]
    change ctxCover p M.per _ ≫ M.op ω ≫ f.map _ = ctxCover p M.per _ ≫ ctxMap f.map _ ≫ N.op ω
    rw [← Category.assoc, M.cover_op, ← Category.assoc,
      ctxCover_ctxMap f.name f.map f.quotient_map, Category.assoc, N.cover_op, quotientMap_comp,
      Category.assoc, quotient_map, ← quotientMap_comp, ← quotientMap_comp]
    exact congrArg _ (Assembly.Hom.ext fun a => f.op ω a)
  rel R := by
    change imageSubobject (Assembly.quotientMap (M.relEndpoint R) ≫ ctxCover p M.per _) ≤
      (Subobject.pullback (ctxMap f.map _)).obj
        (imageSubobject (Assembly.quotientMap (N.relEndpoint R) ≫ ctxCover p N.per _))
    rw [imageSubobject_le_iff_top_le, ← Subobject.pullback_comp, Category.assoc,
      ctxCover_ctxMap f.name f.map f.quotient_map, ← Category.assoc, ← quotientMap_comp,
      ← f.relProof_endpoint R, quotientMap_comp, Category.assoc, Subobject.pullback_comp,
      ← Subobject.pullback_top (Assembly.quotientMap (f.relProof R))]
    exact (Subobject.pullback _).monotone (top_le_pullback_imageSubobject _)
  pos R := by
    change (Subobject.«exists» (ctxCover p M.per _)).obj (streamClassifier (M.posStream R)) ≤
      (Subobject.pullback (ctxMap f.map _)).obj (N.pos R)
    refine ((Subobject.existsPullbackAdj _).gc _ _).mpr ?_
    rw [← Subobject.pullback_comp, ctxCover_ctxMap f.name f.map f.quotient_map,
      Subobject.pullback_comp, N.pullback_pos, ← streamClassifier_comp, support_order]
    exact f.pos R

/-- The identity arrow. -/
def id (M : ExtModel.{u, v} p T) : ExtArrow M M where
  name s := 𝟙 _
  name_ext _ _ _ h := h
  op ω a := by
    change _ = perQuotient _ (M.opName ω (ctxNameMap p (fun s => 𝟙 _) _ a))
    rw [ctxNameMap_id_apply]
    rfl
  relProof R := 𝟙 _
  relProof_endpoint R := by
    rw [ctxNameMap_id, Category.id_comp, Category.comp_id]
  pos R a ha := by
    change ctxNameMap p (fun s => 𝟙 _) _ a ∈ _
    rwa [ctxNameMap_id_apply]

/-- Composition of arrows. -/
def comp (f : ExtArrow M N) (g : ExtArrow N K) : ExtArrow M K where
  name s := f.name s ≫ g.name s
  name_ext s a b h := g.name_ext s _ _ (f.name_ext s a b h)
  op ω a := by
    change perQuotient _ (g.name _ (f.name _ (M.opName ω a))) = perQuotient _
      (K.opName ω (ctxNameMap p (fun s => f.name s ≫ g.name s) _ a))
    rw [g.name_ext _ _ _ (f.op ω a), g.op ω, ctxNameMap_comp_apply]
  relProof R := f.relProof R ≫ g.relProof R
  relProof_endpoint R := by
    rw [Category.assoc, g.relProof_endpoint, ← Category.assoc, f.relProof_endpoint,
      Category.assoc, ctxNameMap_comp]
  pos R a ha := by
    change ctxNameMap p (fun s => f.name s ≫ g.name s) _ a ∈ _
    rw [ctxNameMap_comp_apply]
    exact g.pos R _ (f.pos R a ha)

theorem id_map (M : ExtModel.{u, v} p T) (s : T.Sorts) : (ExtArrow.id M).map s = 𝟙 _ := by
  rw [← cancel_epi (Assembly.quotientMap (perQuotient (M.per s))), quotient_map,
    Category.comp_id]
  rfl

theorem comp_map (f : ExtArrow M N) (g : ExtArrow N K) (s : T.Sorts) :
    (f.comp g).map s = f.map s ≫ g.map s := by
  rw [← cancel_epi (Assembly.quotientMap (perQuotient (M.per s))), quotient_map,
    ← Category.assoc, quotient_map, quotientMap_comp (f.name s), Category.assoc, quotient_map,
    ← quotientMap_comp]
  rfl

/-- Equality of arrows is equality of the interpreted carrier maps. -/
instance setoid (M N : ExtModel.{u, v} p T) : Setoid (ExtArrow M N) :=
  Setoid.ker fun f => f.map

end ExtArrow

/-- The category of split external models: arrows are tracked data modulo equality of the
interpreted carrier maps. -/
instance ExtModel.category : Category (ExtModel.{u, v} p T) where
  Hom M N := Quotient (ExtArrow.setoid M N)
  id M := ⟦ExtArrow.id M⟧
  comp := Quotient.map₂ ExtArrow.comp fun f f' hf g g' hg => funext fun s => by
    have hf' : f.map = f'.map := hf
    have hg' : g.map = g'.map := hg
    change (f.comp g).map s = (f'.comp g').map s
    rw [ExtArrow.comp_map, ExtArrow.comp_map, hf', hg']
  id_comp := by
    rintro M N ⟨f⟩
    exact Quotient.sound (funext fun s => by
      change ((ExtArrow.id M).comp f).map s = f.map s
      rw [ExtArrow.comp_map, ExtArrow.id_map, Category.id_comp])
  comp_id := by
    rintro M N ⟨f⟩
    exact Quotient.sound (funext fun s => by
      change (f.comp (ExtArrow.id N)).map s = f.map s
      rw [ExtArrow.comp_map, ExtArrow.id_map, Category.comp_id])
  assoc := by
    rintro M N K L ⟨f⟩ ⟨g⟩ ⟨h⟩
    exact Quotient.sound (funext fun s => by
      change ((f.comp g).comp h).map s = (f.comp (g.comp h)).map s
      rw [ExtArrow.comp_map, ExtArrow.comp_map, ExtArrow.comp_map, ExtArrow.comp_map,
        Category.assoc])

variable (p T) in
/-- The internal models on modest carriers. -/
abbrev modestModels : ObjectProperty (InternalModel.{u, v} p T) :=
  fun K => ∀ s, IsModestObject (K.carrier s)

theorem perCarrier_modest {S : Type} (per : S → PER A) (s : S) :
    IsModestObject (perCarrier.{u, v} p per s) :=
  ⟨perAssembly (per s), inferInstance, ⟨Iso.refl _⟩⟩

variable (p T) in
/-- **Theorem 26.1**, the internalization functor. -/
def internalize : ExtModel.{u, v} p T ⥤ (modestModels p T).FullSubcategory where
  obj M := ⟨M.toModel, perCarrier_modest M.per⟩
  map {M N} := Quotient.lift (fun f => ObjectProperty.homMk f.toHom) fun f g h =>
    ObjectProperty.hom_ext _ (CoherentSignature.Structure.hom_ext fun s => congrFun h s)
  map_id M := ObjectProperty.hom_ext _
    (CoherentSignature.Structure.hom_ext fun s => ExtArrow.id_map M s)
  map_comp := by
    rintro M N K ⟨f⟩ ⟨g⟩
    exact ObjectProperty.hom_ext _
      (CoherentSignature.Structure.hom_ext fun s => ExtArrow.comp_map f g s)

end Arrows

/-! ### Faithfulness and fullness -/

section Equivalence

variable {p T}

instance internalize_faithful : (internalize p T).Faithful where
  map_injective {M N} := by
    rintro ⟨f⟩ ⟨g⟩ h
    exact Quotient.sound (funext fun s =>
      congrArg (fun k => CoherentSignature.Structure.Hom.map (InducedCategory.Hom.hom k) s) h)

/-- Fullness: an internal homomorphism lifts on the carrier covers. Operation preservation is
equality after interpretation, ordinary relation preservation splits the pulled-back target
proof cover (Corollary 25.4), and semidecidable preservation is support inclusion (Lemma 4.12). -/
theorem exists_arrow_of_names {M N : ExtModel.{u, v} p T}
    (h : Structure.Hom M.toModel.toStructure N.toModel.toStructure)
    (name : ∀ s, perCover.{u, v} (p := p) (M.per s) ⟶ perCover (N.per s))
    (hq : ∀ s, Assembly.quotientMap (perQuotient (M.per s)) ≫ h.map s =
      Assembly.quotientMap (name s ≫ perQuotient (N.per s))) :
    ∃ f : ExtArrow M N, f.name = name ∧ ∀ s, f.map s = h.map s := by
  choose g hg using fun s => Assembly.embedding_full (h.map s)
  have hname : ∀ s, name s ≫ perQuotient (N.per s) = perQuotient (M.per s) ≫ g s := fun s =>
    Assembly.embedding.map_injective (by
      change Assembly.quotientMap _ = Assembly.quotientMap _
      rw [quotientMap_comp (perQuotient _), hg, hq])
  have hpt : ∀ s a, perQuotient (N.per s) (name s a) = g s (perQuotient (M.per s) a) :=
    fun s a => congrArg (fun k => k a) (hname s)
  have hcov := fun Γ => ctxCover_ctxMap name h.map hq Γ
  have hrel : ∀ R, ∃ t : M.relNames R ⟶ N.relNames R,
      t ≫ N.relEndpoint R = M.relEndpoint R ≫ ctxNameMap p name _ := by
    intro R
    obtain ⟨t, ht⟩ := ((M.relCover R).le_iff ((N.relCover R).substitute (ctxMap h.map _)
      (ctxNameMap p name _) (hcov _).symm)).mp (h.rel R)
    refine ⟨t ≫ Assembly.fiberSnd _ _, ?_⟩
    change t ≫ Assembly.fiberSnd (ctxNameMap p name _) (N.relEndpoint R) ≫ N.relEndpoint R = _
    rw [← Assembly.fiber_condition, ← Category.assoc]
    exact congrArg (· ≫ ctxNameMap p name _) ht
  choose relProof hrelProof using hrel
  refine ⟨⟨name, fun s a b hab => by rw [hpt, hpt, hab], fun ω a => ?_, relProof, hrelProof,
    fun R a ha => ?_⟩, rfl, fun s => ?_⟩
  · have hop : M.op ω ≫ h.map _ = ctxMap h.map _ ≫ N.op ω := h.op ω
    have e : Assembly.quotientMap (M.opName ω ≫ name _ ≫ perQuotient _) =
        Assembly.quotientMap (ctxNameMap p name _ ≫ N.opName ω ≫ perQuotient _) := by
      rw [quotientMap_comp (M.opName ω), ← hq, ← Category.assoc, ← quotientMap_comp,
        ← M.cover_op, Category.assoc, hop, ← Category.assoc, hcov, Category.assoc, N.cover_op,
        ← quotientMap_comp]
    exact congrArg (fun k => k a) (Assembly.embedding.map_injective e)
  · have hle : streamClassifier (M.posStream R) ≤
        streamClassifier (ctxNameMap p name _ ≫ N.posStream R) := by
      rw [← M.pullback_pos, streamClassifier_comp, ← N.pullback_pos, ← Subobject.pullback_comp,
        ← hcov, Subobject.pullback_comp]
      exact (Subobject.pullback _).monotone (h.pos R)
    exact (support_order _ _).mp hle ha
  · rw [← cancel_epi (Assembly.quotientMap (perQuotient (M.per s))), ExtArrow.quotient_map, hq]

theorem exists_arrow_of_hom {M N : ExtModel.{u, v} p T}
    (h : Structure.Hom M.toModel.toStructure N.toModel.toStructure) :
    ∃ f : ExtArrow M N, ∀ s, f.map s = h.map s := by
  choose g hg using fun s => Assembly.embedding_full (h.map s)
  choose name hname using fun s => Assembly.exists_lift_of_partitioned
    (perQuotient (N.per s)) (perQuotient_cover _) (perQuotient (M.per s) ≫ g s)
  obtain ⟨f, -, hf⟩ := exists_arrow_of_names h name fun s => by
    rw [← hg s, ← quotientMap_comp, hname s]
  exact ⟨f, hf⟩

/-- §26.1: preservation is independent of the chosen carrier trackers. Tracked carrier maps
with PER-equivalent values to those of an arrow carry the preservation witnesses of an arrow
with the same interpreted carrier maps. -/
theorem ExtArrow.exists_of_name {M N : ExtModel.{u, v} p T} (f : ExtArrow M N)
    (name : ∀ s, perCover.{u, v} (p := p) (M.per s) ⟶ perCover (N.per s))
    (h : ∀ s a, perQuotient (N.per s) (name s a) = perQuotient (N.per s) (f.name s a)) :
    ∃ g : ExtArrow M N, g.name = name ∧ ∀ s, g.map s = f.map s :=
  exists_arrow_of_names f.toHom name fun s => (f.quotient_map s).trans
    (congrArg _ (Assembly.Hom.ext fun a => (h s a).symm))

instance internalize_full : (internalize p T).Full where
  map_surjective {M N} h := by
    obtain ⟨f, hf⟩ := exists_arrow_of_hom h.hom
    exact ⟨⟦f⟧, ObjectProperty.hom_ext _ (CoherentSignature.Structure.hom_ext hf)⟩

end Equivalence

/-! ### Essential surjectivity -/

section Externalize

variable {p T}

/-- Every relation has a partitioned proof cover. -/
theorem ProofCover.nonempty {P : Assembly.{u, max u v} p} {X : RealizabilityObject.{u, max u v} p}
    (q : Assembly.quotientObject P ⟶ X) (R : Subobject X) : Nonempty (ProofCover q R) := by
  obtain ⟨c⟩ := CoverOf.nonempty ((Subobject.pullback q).obj R : RealizabilityObject.{u, max u v} p)
  obtain ⟨d, hd⟩ := Assembly.embedding_full (c.cover ≫ ((Subobject.pullback q).obj R).arrow)
  exact ⟨⟨c.names, inferInstance, d, by
    rw [hd, imageSubobject_comp_of_strongEpi, imageSubobject_mono, Subobject.mk_arrow]⟩⟩

/-- Proof covers over a presented context have tracked equality transport (Lemma 25.3). -/
theorem ProofCover.transport_ctx {S : Type} {per : S → PER A} {Γ : List S}
    {R : Subobject (ctx (perCarrier p per) Γ)} (N : ProofCover (ctxCover.{u, v} p per Γ) R) :
    Nonempty (EqualityTransport (ctxQuot p per Γ) N.endpoint) := by
  let N' : ProofCover (Assembly.quotientMap (ctxQuot.{u, v} p per Γ))
      ((Subobject.pullback (ctxIso p per Γ).hom).obj R) :=
    ⟨N.obj, N.partitioned, N.endpoint, by
      rw [N.image_eq, ctxCover_eq, Subobject.pullback_comp]⟩
  exact ProofCover.transport (ctxQuot p per Γ) N'

/-- A stream classifying a pulled-back relation is saturated for the cover. -/
theorem hit_saturated_of_eq {P X : Assembly.{u, max u v} p} (q : P ⟶ X)
    (θ : P ⟶ streams.{u, v} p) (S : Subobject (Assembly.quotientObject X))
    (h : streamClassifier θ = (Subobject.pullback (Assembly.quotientMap q)).obj S)
    (a b : P) (hab : q a = q b) (ha : a ∈ Hit θ) : b ∈ Hit θ := by
  have key : ∀ π : Assembly.fiber q q ⟶ P, π ≫ q = Assembly.fiberFst q q ≫ q →
      streamClassifier (π ≫ θ) = (Subobject.pullback
        (Assembly.quotientMap (Assembly.fiberFst q q ≫ q))).obj S := by
    intro π hπ
    rw [streamClassifier_comp, h, ← Subobject.pullback_comp, ← quotientMap_comp, hπ]
  have hle : streamClassifier (Assembly.fiberFst q q ≫ θ) ≤
      streamClassifier (Assembly.fiberSnd q q ≫ θ) := by
    rw [key _ rfl, key _ (Assembly.fiber_condition q q).symm]
  exact (support_order _ _).mp hle
    (show (⟨(a, b), hab⟩ : Assembly.fiber q q) ∈ Hit (Assembly.fiberFst q q ≫ θ) from ha)

/-- A name map whose quotient factors through the context cover is PER-extensional. -/
theorem ctxQuot_ext_of_cover {S : Type} {per : S → PER A} {Γ : List S}
    {Y : Assembly.{u, max u v} p} (F : ctxNames.{u, v} p per Γ ⟶ Y)
    (G : ctx (perCarrier p per) Γ ⟶ Assembly.quotientObject Y)
    (h : Assembly.quotientMap F = ctxCover p per Γ ≫ G) (a b : ctxNames.{u, v} p per Γ)
    (hab : ctxQuot p per Γ a = ctxQuot p per Γ b) : F a = F b := by
  obtain ⟨g, hg⟩ := Assembly.embedding_full ((ctxIso p per Γ).hom ≫ G)
  have : F = ctxQuot p per Γ ≫ g := Assembly.embedding.map_injective (by
    change Assembly.quotientMap F = Assembly.quotientMap (ctxQuot p per Γ ≫ g)
    rw [h, ctxCover_eq, quotientMap_comp, hg, Category.assoc])
  rw [this]
  exact congrArg g hab

variable (per : T.Sorts → PER A) (K : InternalModel.{u, v} p T)
  (e : ∀ s, perCarrier p per s ≅ K.carrier s)

theorem exists_opName (ω : T.Op) :
    ∃ n : ctxNames.{u, v} p per (T.opArity ω) ⟶ perCover (per (T.opSort ω)),
      Assembly.quotientMap (n ≫ perQuotient _) = ctxCover p per _ ≫ (K.transport e).op ω := by
  obtain ⟨G, hG⟩ := Assembly.embedding_full (ctxCover p per _ ≫ (K.transport e).op ω)
  obtain ⟨n, hn⟩ := Assembly.exists_lift_of_partitioned (perQuotient (per (T.opSort ω)))
    (perQuotient_cover _) G
  exact ⟨n, by rw [hn]; exact hG⟩

/-- The selected proof cover of a pulled-back ordinary relation. -/
def relCoverOf (R : T.Rel) :
    ProofCover (ctxCover.{u, v} p per (T.relArity R)) ((K.transport e).rel R) :=
  (ProofCover.nonempty _ _).some

theorem exists_posStream (R : T.PosRel) :
    ∃ θ : ctxNames.{u, v} p per (T.posArity R) ⟶ streams.{u, v} p,
      streamClassifier θ = (Subobject.pullback (ctxCover p per _)).obj ((K.transport e).pos R) :=
  exists_stream_of_semidecidable _ (semidecidable_pullback _ ((K.transport e).pos_admissible R))

/-- The external data of an internal model on PER carriers: operations lifted on the
projective product of the source covers, projective proof covers of the ordinary relations
with their equality transport, classifiers lifted to streams, and split search presentations
(Proposition 25.6). -/
def extData : ExtData.{u, v} p T where
  per := per
  opName ω := (exists_opName per K e ω).choose
  op_ext ω a b h := ctxQuot_ext_of_cover ((exists_opName per K e ω).choose ≫ perQuotient _) _
    (exists_opName per K e ω).choose_spec a b h
  relNames R := (relCoverOf per K e R).obj
  relNames_partitioned R := (relCoverOf per K e R).partitioned
  relEndpoint R := (relCoverOf per K e R).endpoint
  transport R := (ProofCover.transport_ctx (relCoverOf per K e R)).some
  posStream R := (exists_posStream per K e R).choose
  pos_saturated R := hit_saturated_of_eq (ctxQuot p per _) _ _ (by
    rw [(exists_posStream per K e R).choose_spec, ctxCover_eq, Subobject.pullback_comp])
  search s hs := ((overt_iff_splitSearchPresentation (per s)).mp
    ((K.transport e).overt s hs)).some

theorem extData_toStructure : (extData per K e).toStructure = (K.transport e).toStructure := by
  have hop : (extData per K e).op = (K.transport e).op := funext fun ω => by
    rw [← cancel_epi (ctxCover p per _)]
    exact ((extData per K e).cover_op ω).trans (exists_opName per K e ω).choose_spec
  have hrel : (extData per K e).rel = (K.transport e).rel := funext fun R => by
    change imageSubobject (Assembly.quotientMap (relCoverOf per K e R).endpoint ≫
      ctxCover p per _) = _
    rw [← exists_imageSubobject, (relCoverOf per K e R).image_eq, exists_pullback_cover]
  have hpos : (extData per K e).pos = (K.transport e).pos := funext fun R => by
    change (Subobject.«exists» (ctxCover p per _)).obj
      (streamClassifier (exists_posStream per K e R).choose) = _
    rw [(exists_posStream per K e R).choose_spec, exists_pullback_cover]
  change Structure.mk _ (extData per K e).op (extData per K e).rel (extData per K e).pos =
    Structure.mk _ (K.transport e).op (K.transport e).rel (K.transport e).pos
  rw [hop, hrel, hpos]
  rfl

theorem exists_axiomProof (a : T.Axiom) :
    ∃ t : ((extData per K e).translate (T.premise a)).proofCover.obj ⟶
        ((extData per K e).translate (T.conclusion a)).proofCover.obj,
      t ≫ ((extData per K e).translate (T.conclusion a)).proofCover.endpoint =
        ((extData per K e).translate (T.premise a)).proofCover.endpoint := by
  rw [← Formula.sequent_valid_iff, ExtData.interp_translate, ExtData.interp_translate]
  have hv := (K.transport e).valid a
  rw [← extData_toStructure] at hv
  exact hv

/-- The split external model of an internal model on PER carriers. The axiom transformations
are extracted from validity by Corollary 25.4. -/
def extModel : ExtModel.{u, v} p T where
  toExtData := extData per K e
  axiomProof a := (exists_axiomProof per K e a).choose
  axiomProof_endpoint a := (exists_axiomProof per K e a).choose_spec

/-- Models with equal structures are isomorphic. -/
def modelIsoOfEq {K₁ K₂ : InternalModel.{u, v} p T} (h : K₁.toStructure = K₂.toStructure) :
    K₁ ≅ K₂ where
  hom := show K₁.toStructure ⟶ K₂.toStructure from eqToHom h
  inv := show K₂.toStructure ⟶ K₁.toStructure from eqToHom h.symm
  hom_inv_id := (eqToHom_trans h h.symm).trans (eqToHom_refl _ _)
  inv_hom_id := (eqToHom_trans h.symm h).trans (eqToHom_refl _ _)

/-- The externalized model internalizes back to the given model. -/
def extModelIso : (extModel per K e).toModel ≅ K :=
  modelIsoOfEq (extData_toStructure per K e) ≪≫ K.transportIso e

/-- Every internal model on modest carriers is the internalization of a split external model:
select PER covers of the carriers (Proposition 4.8). -/
theorem exists_extModel (K : InternalModel.{u, v} p T) (hK : ∀ s, IsModestObject (K.carrier s)) :
    ∃ M : ExtModel.{u, v} p T, Nonempty (M.toModel ≅ K) := by
  choose X hX e using hK
  let per : T.Sorts → PER A := fun s => @kernelPER A p (X s) (hX s)
  let eK : ∀ s, perCarrier p per s ≅ K.carrier s := fun s =>
    (Assembly.embedding.mapIso (@modest_iso_perAssembly A p (X s) (hX s))).symm ≪≫ (e s).some
  exact ⟨extModel per K eK, ⟨extModelIso per K eK⟩⟩

end Externalize

instance internalize_essSurj : (internalize p T).EssSurj where
  mem_essImage K := by
    obtain ⟨M, ⟨i⟩⟩ := exists_extModel K.obj K.property
    exact ⟨M, ⟨ObjectProperty.isoMk _ i⟩⟩

/-- **Theorem 26.1** (Relative presentation theorem). Internalization is an equivalence between
split external models and internal models on modest carriers, with semidecidable relations
`Σ`-classified and designated overt carriers overt. -/
instance internalize_isEquivalence : (internalize p T).IsEquivalence where

end External

end EffectiveDomainTheory.Relative
