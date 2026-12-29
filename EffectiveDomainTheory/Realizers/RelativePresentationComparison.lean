import EffectiveDomainTheory.Realizers.RelativeGeneralPresentation

/-!
# Theorem 26.4 extends Theorem 26.1 (§26.2)

Theorem 26.4 ends with the remark that it "extends Theorem 26.1 beyond modest carriers". This
module makes the extension explicit.

A PER presentation is a partitioned carrier presentation whose equality proof cover is the
object `E_P` of pairs of valid names with equal classes: the kernel pair of `P_ρ ↠ X_ρ`
(`perEquality`, `perSort`). Its effective quotient is `X_ρ`, compatibly with the covers
(`perEquality_exists_iso`, `perCarrierIso`).

* `ExtData.toGenData`, `ExtModel.toGenModel`: a split external model is a general external
  model on these sorts. It keeps the tracked operations, the proof names of the ordinary
  relations and the streams of the semidecidable relations. Equality transport along PER-equivalent
  name tuples becomes transport along context evidence (`genEqPairs`). A designated sort has
  witnessed search (Lemma 26.3), since its carrier is overt (Proposition 25.6). The axiom
  transformations over the general formula covers are extracted from validity
  (Corollary 25.4).
* `ExtData.toGenData_toStructure`: the general model internalizes to the transport of the
  split model along `perCarrierIso`. `ExtModel.genModelIso` is the resulting isomorphism of
  internal models; its carrier maps are `perCarrierIso`.
* `ExtArrow.toGenArrow`: an arrow keeps its carrier trackers, proof transformations and support
  inclusions. Equality of names is carried pairwise, and operation preservation is witnessed
  by the pair of output names. `ExtArrow.toGenArrow_map`: it interprets the same carrier maps.
* `extToGen`: the comparison functor. `extToGenIso`: it is compatible with internalization,
  `extToGen ⋙ internalizeGen ≅ internalize ⋙ ι`.
* `extToGen_faithful`, `extToGen_full`, `extToGen_essImage_iff`: the comparison is fully
  faithful. Its essential image is exactly the general external models whose internal
  carriers are modest. So Theorem 26.4, restricted to modest carriers, is Theorem 26.1.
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

variable {A : Type u} {p : RelativePCA A}

/-! ### PER sorts as general sorts -/

section PerSorts

/-- The equality proof cover of a PER-presented sort: the equality names `E_P` of §25
(`equalityNames`), pairs of valid names with equal classes, i.e. the kernel pair of
`P_ρ ↠ X_ρ`. Reflexivity, symmetry and transitivity act on the pairs. -/
def perEquality (ρ : PER A) : EqualityCover (perCover.{u, v} (p := p) ρ) where
  obj := Assembly.fiber (perQuotient ρ) (perQuotient ρ)
  partitioned := Assembly.isPartitioned_fiber _ _
  left := Assembly.fiberFst (perQuotient ρ) (perQuotient ρ)
  right := Assembly.fiberSnd (perQuotient ρ) (perQuotient ρ)
  refl := Assembly.fiberLift (𝟙 _) (𝟙 _) rfl
  refl_left := Assembly.Hom.ext fun _ => rfl
  refl_right := Assembly.Hom.ext fun _ => rfl
  symm := Assembly.fiberLift (Assembly.fiberSnd (perQuotient ρ) (perQuotient ρ))
    (Assembly.fiberFst (perQuotient ρ) (perQuotient ρ)) (Assembly.fiber_condition _ _).symm
  symm_left := Assembly.Hom.ext fun _ => rfl
  symm_right := Assembly.Hom.ext fun _ => rfl
  trans := Assembly.fiberLift
    (Assembly.fiberFst (Assembly.fiberSnd (perQuotient ρ) (perQuotient ρ))
      (Assembly.fiberFst (perQuotient ρ) (perQuotient ρ)) ≫
        Assembly.fiberFst (perQuotient ρ) (perQuotient ρ))
    (Assembly.fiberSnd (Assembly.fiberSnd (perQuotient ρ) (perQuotient ρ))
      (Assembly.fiberFst (perQuotient ρ) (perQuotient ρ)) ≫
        Assembly.fiberSnd (perQuotient ρ) (perQuotient ρ))
    (Assembly.Hom.ext fun w =>
      w.val.1.property.trans ((congrArg (perQuotient ρ) w.property).trans w.val.2.property))
  trans_left := Assembly.Hom.ext fun _ => rfl
  trans_right := Assembly.Hom.ext fun _ => rfl

/-- The two endpoints of PER equality evidence have the same class. -/
theorem perEquality_quotient (ρ : PER A) (w : (perEquality.{u, v} (p := p) ρ).obj) :
    perQuotient ρ ((perEquality ρ).left w) = perQuotient ρ ((perEquality ρ).right w) :=
  w.property

variable (p) in
/-- A PER-presented sort as a presented sort on an arbitrary carrier (§26.2): the valid names
`P_ρ` with the equality proof cover `E_P`. -/
abbrev perSort (ρ : PER A) : GenSort.{u, v} p where
  names := perCover ρ
  eq := perEquality ρ

/-- The effective quotient of the PER equality cover is `X_ρ`, compatibly with the covers. -/
theorem perEquality_exists_iso (ρ : PER A) :
    ∃ e : (perSort p ρ).eq.quotient ≅ Assembly.quotientObject (perAssembly.{u, v} (p := p) ρ),
      (perSort p ρ).eq.projection ≫ e.hom = Assembly.quotientMap (perQuotient ρ) := by
  obtain ⟨d, hd⟩ := (perSort p ρ).eq.exists_desc (Assembly.quotientMap (perQuotient ρ)) (by
    rw [← quotientMap_comp, ← quotientMap_comp]
    exact congrArg Assembly.quotientMap (Assembly.fiber_condition (perQuotient ρ) (perQuotient ρ)))
  have : IsRegularEpi ((perSort p ρ).eq.projection ≫ d) := by
    rw [hd]
    infer_instance
  have : IsRegularEpi d := isRegularEpi_of_comp (perSort p ρ).eq.projection d
  have : Mono d := ⟨fun {K} a b hab => by
    obtain ⟨c⟩ := CoverOf.nonempty K
    obtain ⟨ga, hga⟩ := regularProjective_quotientObject c.names (perSort p ρ).eq.projection
      (c.cover ≫ a)
    obtain ⟨gb, hgb⟩ := regularProjective_quotientObject c.names (perSort p ρ).eq.projection
      (c.cover ≫ b)
    obtain ⟨a', rfl⟩ := Assembly.embedding_full ga
    obtain ⟨b', rfl⟩ := Assembly.embedding_full gb
    have h : a' ≫ perQuotient ρ = b' ≫ perQuotient ρ := Assembly.embedding.map_injective (by
      change Assembly.quotientMap (a' ≫ perQuotient ρ) = Assembly.quotientMap (b' ≫ perQuotient ρ)
      rw [quotientMap_comp, quotientMap_comp, ← hd, ← Category.assoc, hga, ← Category.assoc, hgb,
        Category.assoc, Category.assoc, hab])
    rw [← cancel_epi c.cover, ← hga, ← hgb]
    exact ((perSort p ρ).eq.projection_eq_iff _ _).mpr
      ⟨Assembly.fiberLift a' b' h, fiberLift_fst_eq _ _ _, fiberLift_snd_eq _ _ _⟩⟩
  have := isIso_of_mono_of_strongEpi d
  exact ⟨asIso d, hd⟩

variable {S : Type} (per : S → PER A)

variable (p) in
/-- The PER sorts of a family of PERs. -/
abbrev perSorts (s : S) : GenSort.{u, v} p := perSort p (per s)

/-- The carrier isomorphisms `X_{E_ρ} ≅ X_ρ`, over the covers. -/
def perCarrierIso (s : S) : genCarrier (perSorts p per) s ≅ perCarrier.{u, v} p per s :=
  (perEquality_exists_iso (per s)).choose

theorem projection_perCarrierIso (s : S) :
    (perSorts p per s).eq.projection ≫ (perCarrierIso.{u, v} per s).hom =
      Assembly.quotientMap (perQuotient (per s)) :=
  (perEquality_exists_iso (per s)).choose_spec

/-! ### Name tuples -/

/-- Name tuples of a context of PER sorts as general name tuples. -/
def toGenNames : (Γ : List S) → ctxNames.{u, v} p per Γ ⟶ genNames (perSorts p per) Γ
  | [] => 𝟙 _
  | s :: Γ => prodMap (toGenNames Γ) (𝟙 (perCover (per s)))

/-- General name tuples of a context of PER sorts as name tuples. -/
def ofGenNames : (Γ : List S) → genNames (perSorts p per) Γ ⟶ ctxNames.{u, v} p per Γ
  | [] => 𝟙 _
  | s :: Γ => prodMap (ofGenNames Γ) (𝟙 (perCover (per s)))

theorem ofGenNames_toGenNames_apply : (Γ : List S) → (x : ctxNames.{u, v} p per Γ) →
    ofGenNames per Γ (toGenNames per Γ x) = x
  | [], _ => rfl
  | _ :: Γ, x => Prod.ext (ofGenNames_toGenNames_apply Γ x.1) rfl

theorem toGenNames_ofGenNames_apply : (Γ : List S) → (x : genNames (perSorts p per) Γ) →
    toGenNames.{u, v} per Γ (ofGenNames per Γ x) = x
  | [], _ => rfl
  | _ :: Γ, x => Prod.ext (toGenNames_ofGenNames_apply Γ x.1) rfl

/-- The two kinds of name tuples are isomorphic. -/
def genNamesIso (Γ : List S) : ctxNames.{u, v} p per Γ ≅ genNames (perSorts p per) Γ where
  hom := toGenNames per Γ
  inv := ofGenNames per Γ
  hom_inv_id := Assembly.Hom.ext fun x => ofGenNames_toGenNames_apply per Γ x
  inv_hom_id := Assembly.Hom.ext fun x => toGenNames_ofGenNames_apply per Γ x

/-- Variables agree on the two kinds of name tuples. -/
theorem ofGenNames_ctxVar : {Γ : List S} → {t : S} → (v : Var Γ t) →
    ofGenNames.{u, v} per Γ ≫ ctxVar p per v = genVar (perSorts p per) v
  | _, _, .zero => Assembly.Hom.ext fun _ => rfl
  | _ :: _, _, .succ v => Assembly.Hom.ext fun x => congrArg (fun g => g x.1)
      (ofGenNames_ctxVar v)

/-- The two endpoints of context evidence have equal classes of name tuples. -/
theorem ctxQuot_ofGenNames : (Γ : List S) → (w : genEq (perSorts p per) Γ) →
    ctxQuot p per Γ (ofGenNames.{u, v} per Γ (genLeft (perSorts p per) Γ w)) =
      ctxQuot p per Γ (ofGenNames per Γ (genRight (perSorts p per) Γ w))
  | [], _ => rfl
  | s :: Γ, w => Prod.ext (ctxQuot_ofGenNames Γ w.1) (perEquality_quotient (per s) w.2)

/-- Context evidence as pairs of name tuples with equal classes. -/
def genEqPairs (Γ : List S) :
    genEq (perSorts p per) Γ ⟶ Assembly.fiber (ctxQuot.{u, v} p per Γ) (ctxQuot p per Γ) :=
  Assembly.fiberLift (genLeft (perSorts p per) Γ ≫ ofGenNames per Γ)
    (genRight (perSorts p per) Γ ≫ ofGenNames per Γ)
    (Assembly.Hom.ext (ctxQuot_ofGenNames per Γ))

/-- The context covers agree, up to the carrier isomorphisms. -/
theorem genCover_ctxMap_perCarrierIso (Γ : List S) :
    genCover (perSorts p per) Γ ≫ ctxMap (fun s => (perCarrierIso.{u, v} per s).hom) Γ =
      Assembly.quotientMap (ofGenNames per Γ) ≫ ctxCover p per Γ :=
  CoherentSignature.ctx_hom_ext fun t v => by
    rw [Category.assoc, CoherentSignature.ctxMap_proj, ← Category.assoc, genCover_var,
      Category.assoc, projection_perCarrierIso, Category.assoc, ctxCover_var,
      ← quotientMap_comp, ← quotientMap_comp, ← Category.assoc, ofGenNames_ctxVar]

variable {per} {per₂ : S → PER A}

theorem ofGenNames_genNameMap (name : ∀ s, perCover.{u, v} (p := p) (per s) ⟶ perCover (per₂ s)) :
    (Γ : List S) → (x : genNames (perSorts p per) Γ) →
      ofGenNames per₂ Γ (genNameMap (sorts₁ := perSorts p per) (sorts₂ := perSorts p per₂)
        name Γ x) = ctxNameMap p name Γ (ofGenNames per Γ x)
  | [], _ => rfl
  | _ :: Γ, x => Prod.ext (ofGenNames_genNameMap name Γ x.1) rfl

theorem genNameMap_toGenNames (name : ∀ s, perCover.{u, v} (p := p) (per s) ⟶ perCover (per₂ s)) :
    (Γ : List S) → (x : ctxNames.{u, v} p per Γ) →
      genNameMap (sorts₁ := perSorts p per) (sorts₂ := perSorts p per₂) name Γ
        (toGenNames per Γ x) = toGenNames per₂ Γ (ctxNameMap p name Γ x)
  | [], _ => rfl
  | _ :: Γ, x => Prod.ext (genNameMap_toGenNames name Γ x.1) rfl

end PerSorts

/-! ### Images along isomorphisms -/

theorem imageSubobject_comp_iso_hom {X Y Z : RealizabilityObject.{u, max u v} p} (f : X ⟶ Y)
    (g : Y ≅ Z) :
    imageSubobject (f ≫ g.hom) = (Subobject.pullback g.inv).obj (imageSubobject f) := by
  conv_rhs => rw [show f = (f ≫ g.hom) ≫ g.inv by simp, ← exists_imageSubobject,
    Subobject.exists_iso_map, Subobject.pullback_map_self]

theorem eq_of_pullback_cover_eq {X Y : RealizabilityObject.{u, max u v} p} (q : X ⟶ Y)
    [IsRegularEpi q] {P Q : Subobject Y}
    (h : (Subobject.pullback q).obj P = (Subobject.pullback q).obj Q) : P = Q := by
  rw [← exists_pullback_cover q P, h, exists_pullback_cover]

/-! ### Split external models as general external models -/

section Comparison

variable {T : Theory}

/-- §26.2: the general external data of split external data. The sorts are the PER sorts; the
tracked operations, the proof names of the ordinary relations and the streams of the semidecidable
relations are kept. Equality transport along PER-equivalent name tuples is transport along
context evidence. A designated sort is overt (Proposition 25.6), so it has witnessed search
(Lemma 26.3). -/
def ExtData.toGenData (D : ExtData.{u, v} p T) : GenData.{u, v} p T where
  sorts := perSorts p D.per
  opName ω := ofGenNames D.per _ ≫ D.opName ω
  op_ext ω := ⟨Assembly.fiberLift
      (genLeft (perSorts p D.per) _ ≫ ofGenNames D.per _ ≫ D.opName ω)
      (genRight (perSorts p D.per) _ ≫ ofGenNames D.per _ ≫ D.opName ω)
      (Assembly.Hom.ext fun w => D.op_ext ω _ _ (ctxQuot_ofGenNames D.per _ w)),
    Assembly.Hom.ext fun _ => rfl, Assembly.Hom.ext fun _ => rfl⟩
  relNames := D.relNames
  relEndpoint R := D.relEndpoint R ≫ toGenNames D.per _
  relTransport R := Assembly.fiberLift
      (Assembly.fiberFst (D.relEndpoint R ≫ toGenNames D.per _)
        (genLeft (perSorts p D.per) (T.relArity R)))
      (Assembly.fiberSnd (D.relEndpoint R ≫ toGenNames D.per _)
        (genLeft (perSorts p D.per) (T.relArity R)) ≫ genEqPairs D.per _)
      (Assembly.Hom.ext fun x => (ofGenNames_toGenNames_apply D.per _ _).symm.trans
        (congrArg (ofGenNames D.per _) x.property)) ≫ (D.transport R).map
  relTransport_endpoint R := Assembly.Hom.ext fun _ =>
    (congrArg (toGenNames D.per _) ((D.transport R).endpoint _)).trans
      (toGenNames_ofGenNames_apply D.per _ _)
  posStream R := ofGenNames D.per _ ≫ D.posStream R
  pos_saturated R w hw := D.pos_saturated R _ _ (ctxQuot_ofGenNames D.per _ w) hw
  search s hs := (WitnessedSearch.nonempty_of_overt (perSorts p D.per s)
    ((D.overt s hs).of_cover (perCarrierIso D.per s).inv)).some

namespace ExtData

variable (D : ExtData.{u, v} p T)

/-- The operations agree, up to the carrier isomorphisms. -/
theorem toGenData_op (ω : T.Op) :
    D.toGenData.op ω ≫ (perCarrierIso D.per _).hom =
      ctxMap (fun s => (perCarrierIso D.per s).hom) _ ≫ D.op ω := by
  have h₁ : genCover (perSorts p D.per) _ ≫ D.toGenData.op ω =
      Assembly.quotientMap (ofGenNames D.per _ ≫ D.opName ω) ≫
        (perSorts p D.per (T.opSort ω)).eq.projection :=
    D.toGenData.cover_op ω
  rw [← cancel_epi (genCover (perSorts p D.per) _), ← Category.assoc, h₁, Category.assoc,
    projection_perCarrierIso, ← Category.assoc, genCover_ctxMap_perCarrierIso, Category.assoc,
    D.cover_op, ← quotientMap_comp, ← quotientMap_comp, Category.assoc]

/-- The ordinary relations agree after pullback along the context cover. -/
theorem pullback_toGenData_rel (R : T.Rel) :
    (Subobject.pullback (genCover (perSorts p D.per) _)).obj (D.toGenData.rel R) =
      (Subobject.pullback (genCover (perSorts p D.per) _)).obj
        ((Subobject.pullback (ctxMap (fun s => (perCarrierIso D.per s).hom) _)).obj
          (D.rel R)) := by
  have h₁ : (Subobject.pullback (genCover (perSorts p D.per) _)).obj (D.toGenData.rel R) =
      imageSubobject (Assembly.quotientMap (D.relEndpoint R) ≫
        (Assembly.embedding.mapIso (genNamesIso D.per (T.relArity R))).hom) :=
    (D.toGenData.pullback_rel R).trans (by
      change imageSubobject (Assembly.quotientMap (D.relEndpoint R ≫ toGenNames D.per _)) =
        imageSubobject (Assembly.quotientMap (D.relEndpoint R) ≫
          Assembly.quotientMap (toGenNames D.per (T.relArity R)))
      rw [quotientMap_comp])
  rw [h₁, imageSubobject_comp_iso_hom, ← Subobject.pullback_comp,
    genCover_ctxMap_perCarrierIso, Subobject.pullback_comp, D.pullback_rel R]
  rfl

/-- The semidecidable relations agree after pullback along the context cover. -/
theorem pullback_toGenData_pos (R : T.PosRel) :
    (Subobject.pullback (genCover (perSorts p D.per) _)).obj (D.toGenData.pos R) =
      (Subobject.pullback (genCover (perSorts p D.per) _)).obj
        ((Subobject.pullback (ctxMap (fun s => (perCarrierIso D.per s).hom) _)).obj
          (D.pos R)) := by
  have h₁ : (Subobject.pullback (genCover (perSorts p D.per) _)).obj (D.toGenData.pos R) =
      streamClassifier (ofGenNames D.per _ ≫ D.posStream R) :=
    D.toGenData.pullback_pos R
  rw [h₁, streamClassifier_comp, ← D.pullback_pos R, ← Subobject.pullback_comp,
    ← Subobject.pullback_comp, genCover_ctxMap_perCarrierIso]

/-- **Theorem 26.4 extends Theorem 26.1**, objects: the general data internalize to the
transport of the split data along the carrier isomorphisms. -/
theorem toGenData_toStructure :
    D.toGenData.toStructure = D.toStructure.transport (perCarrierIso D.per) := by
  have hop : D.toGenData.op = (D.toStructure.transport (perCarrierIso D.per)).op :=
    funext fun ω => by
      change _ = ctxMap _ _ ≫ D.op ω ≫ (perCarrierIso D.per _).inv
      rw [← Category.assoc, Iso.eq_comp_inv]
      exact D.toGenData_op ω
  have hrel : D.toGenData.rel = (D.toStructure.transport (perCarrierIso D.per)).rel :=
    funext fun R => eq_of_pullback_cover_eq (genCover (perSorts p D.per) _)
      (D.pullback_toGenData_rel R)
  have hpos : D.toGenData.pos = (D.toStructure.transport (perCarrierIso D.per)).pos :=
    funext fun R => eq_of_pullback_cover_eq (genCover (perSorts p D.per) _)
      (D.pullback_toGenData_pos R)
  change Structure.mk _ D.toGenData.op D.toGenData.rel D.toGenData.pos =
    Structure.mk _ (D.toStructure.transport (perCarrierIso D.per)).op
      (D.toStructure.transport (perCarrierIso D.per)).rel
      (D.toStructure.transport (perCarrierIso D.per)).pos
  rw [hop, hrel, hpos]
  rfl

end ExtData

namespace ExtModel

variable (M : ExtModel.{u, v} p T)

theorem toGenData_toStructure' :
    M.toGenData.toStructure = (M.toModel.transport (perCarrierIso M.per)).toStructure :=
  M.toExtData.toGenData_toStructure

/-- The axiom transformations over the general formula covers, extracted from validity by
Corollary 25.4. -/
theorem exists_genAxiomProof (a : T.Axiom) :
    ∃ t : (M.toGenData.proofCover (T.premise a)).obj ⟶
        (M.toGenData.proofCover (T.conclusion a)).obj,
      t ≫ (M.toGenData.proofCover (T.conclusion a)).endpoint =
        (M.toGenData.proofCover (T.premise a)).endpoint := by
  refine ((M.toGenData.proofCover (T.premise a)).le_iff
    (M.toGenData.proofCover (T.conclusion a))).mp ?_
  have hv := (M.toModel.transport (perCarrierIso M.per)).valid a
  rw [← M.toGenData_toStructure'] at hv
  exact hv

/-- §26.2: a split external model as a general external model. -/
def toGenModel : GenModel.{u, v} p T where
  toGenData := M.toGenData
  axiomProof a := (M.exists_genAxiomProof a).choose
  axiomProof_endpoint a := (M.exists_genAxiomProof a).choose_spec

/-- The general model internalizes to the split model. -/
def genModelIso : M.toGenModel.toModel ≅ M.toModel :=
  modelIsoOfEq (K₁ := M.toGenModel.toModel) (K₂ := M.toModel.transport (perCarrierIso M.per))
    M.toGenData_toStructure' ≪≫ M.toModel.transportIso (perCarrierIso M.per)

theorem structure_eqToHom_map {S₁ S₂ : Structure T.toSignature (RealizabilityObject.{u, max u v} p)}
    (h : S₁ = S₂) (s : T.Sorts) :
    Structure.Hom.map (eqToHom h) s = eqToHom (congrArg (fun S => S.carrier s) h) := by
  subst h
  rfl

/-- The carrier maps of `genModelIso` are the carrier isomorphisms. -/
theorem genModelIso_hom_map (s : T.Sorts) :
    M.genModelIso.hom.map s = (perCarrierIso M.per s).hom := by
  change Structure.Hom.map (eqToHom M.toGenData_toStructure') s ≫
    (perCarrierIso M.per s).hom = _
  rw [structure_eqToHom_map]
  exact Category.id_comp _

end ExtModel

namespace ExtArrow

variable {M N K : ExtModel.{u, v} p T}

/-- **Theorem 26.4 extends Theorem 26.1**, arrows: an arrow of split external models as an arrow
of general external models. The carrier trackers, proof transformations and support inclusions
are kept; equality of names is carried pairwise, and operation preservation is witnessed by the
pair of output names. -/
def toGenArrow (f : ExtArrow M N) : GenArrow M.toGenModel N.toGenModel where
  name := f.name
  name_ext s := ⟨Assembly.fiberLift
      (Assembly.fiberFst (perQuotient (M.per s)) (perQuotient (M.per s)) ≫ f.name s)
      (Assembly.fiberSnd (perQuotient (M.per s)) (perQuotient (M.per s)) ≫ f.name s)
      (Assembly.Hom.ext fun w => f.name_ext s _ _ w.property),
    Assembly.Hom.ext fun _ => rfl, Assembly.Hom.ext fun _ => rfl⟩
  op ω := ⟨Assembly.fiberLift (ofGenNames M.per _ ≫ M.opName ω ≫ f.name _)
      (genNameMap (sorts₁ := perSorts p M.per) (sorts₂ := perSorts p N.per) f.name _ ≫
        ofGenNames N.per _ ≫ N.opName ω)
      (Assembly.Hom.ext fun x => by
        change perQuotient _ (f.name _ (M.opName ω (ofGenNames M.per _ x))) =
          perQuotient _ (N.opName ω (ofGenNames N.per _ (genNameMap (sorts₁ := perSorts p M.per)
            (sorts₂ := perSorts p N.per) f.name _ x)))
        rw [ofGenNames_genNameMap]
        exact f.op ω _),
    Assembly.Hom.ext fun _ => rfl, Assembly.Hom.ext fun _ => rfl⟩
  relProof := f.relProof
  relProof_endpoint R := Assembly.Hom.ext fun x => by
    change toGenNames N.per _ (N.relEndpoint R (f.relProof R x)) =
      genNameMap (sorts₁ := perSorts p M.per) (sorts₂ := perSorts p N.per) f.name _
        (toGenNames M.per _ (M.relEndpoint R x))
    rw [genNameMap_toGenNames]
    exact congrArg (toGenNames N.per _) (congrArg (fun g => g x) (f.relProof_endpoint R))
  pos R w hw := by
    change ofGenNames N.per _ (genNameMap (sorts₁ := perSorts p M.per)
      (sorts₂ := perSorts p N.per) f.name _ w) ∈ Hit (N.posStream R)
    rw [ofGenNames_genNameMap]
    exact f.pos R (ofGenNames M.per _ w) hw

/-- The general arrow interprets the same carrier maps. -/
theorem toGenArrow_map (f : ExtArrow M N) (s : T.Sorts) :
    f.toGenArrow.map s ≫ (perCarrierIso N.per s).hom = (perCarrierIso M.per s).hom ≫ f.map s := by
  have h₁ : (perSorts p M.per s).eq.projection ≫ f.toGenArrow.map s =
      Assembly.quotientMap (f.name s) ≫ (perSorts p N.per s).eq.projection :=
    f.toGenArrow.quotient_map s
  rw [← cancel_epi (perSorts p M.per s).eq.projection, ← Category.assoc, h₁, Category.assoc,
    projection_perCarrierIso, ← Category.assoc, projection_perCarrierIso, f.quotient_map,
    quotientMap_comp]

end ExtArrow

variable (p T) in
/-- **Theorem 26.4 extends Theorem 26.1**: the comparison functor from split external models to
general external models. -/
def extToGen : ExtModel.{u, v} p T ⥤ GenModel.{u, v} p T where
  obj M := M.toGenModel
  map {M N} := Quotient.map ExtArrow.toGenArrow fun f g h => funext fun s => by
    have h' : f.map = g.map := h
    change f.toGenArrow.map s = g.toGenArrow.map s
    rw [← cancel_mono (perCarrierIso N.per s).hom, ExtArrow.toGenArrow_map,
      ExtArrow.toGenArrow_map, h']
  map_id M := Quotient.sound (funext fun s => by
    change (ExtArrow.id M).toGenArrow.map s = (GenArrow.id M.toGenModel).map s
    rw [← cancel_mono (perCarrierIso M.per s).hom, ExtArrow.toGenArrow_map, ExtArrow.id_map,
      GenArrow.id_map, Category.id_comp, Category.comp_id])
  map_comp := by
    rintro M N K ⟨f⟩ ⟨g⟩
    exact Quotient.sound (funext fun s => by
      change (f.comp g).toGenArrow.map s = (f.toGenArrow.comp g.toGenArrow).map s
      rw [← cancel_mono (perCarrierIso K.per s).hom, ExtArrow.toGenArrow_map, ExtArrow.comp_map,
        GenArrow.comp_map, Category.assoc, ExtArrow.toGenArrow_map,
        ← Category.assoc (f.toGenArrow.map s), ExtArrow.toGenArrow_map, Category.assoc])

variable (p T) in
/-- **Theorem 26.4 extends Theorem 26.1**: the comparison is compatible with internalization. -/
def extToGenIso : extToGen p T ⋙ internalizeGen p T ≅ internalize p T ⋙ (modestModels p T).ι :=
  NatIso.ofComponents (fun M => M.genModelIso) (by
    rintro M N ⟨f⟩
    exact Structure.hom_ext fun s => by
      change f.toGenArrow.map s ≫ N.genModelIso.hom.map s = M.genModelIso.hom.map s ≫ f.map s
      rw [ExtModel.genModelIso_hom_map, ExtModel.genModelIso_hom_map, ExtArrow.toGenArrow_map])

instance extToGen_faithful : (extToGen p T).Faithful :=
  Functor.Faithful.of_comp_iso (extToGenIso p T)

instance extToGen_full : (extToGen p T).Full :=
  Functor.Full.of_comp_faithful_iso (extToGenIso p T)

/-- An isomorphism of internal models gives isomorphisms of their carriers. -/
def internalModelCarrierIso {K₁ K₂ : InternalModel.{u, v} p T} (j : K₁ ≅ K₂) (s : T.Sorts) :
    K₁.carrier s ≅ K₂.carrier s where
  hom := j.hom.map s
  inv := j.inv.map s
  hom_inv_id := congrArg (fun φ => Structure.Hom.map φ s) j.hom_inv_id
  inv_hom_id := congrArg (fun φ => Structure.Hom.map φ s) j.inv_hom_id

/-- **Theorem 26.4 extends Theorem 26.1**: the general external models isomorphic to split ones
are exactly those whose internal carriers are modest. -/
theorem extToGen_essImage_iff (M : GenModel.{u, v} p T) :
    (extToGen p T).essImage M ↔ ∀ s, IsModestObject (M.toModel.carrier s) := by
  constructor
  · rintro ⟨N, ⟨i⟩⟩ s
    exact (perCarrier_modest N.per s).of_iso
      (internalModelCarrierIso (((extToGenIso p T).app N).symm ≪≫ (internalizeGen p T).mapIso i) s)
  · intro h
    obtain ⟨N, ⟨i⟩⟩ := Functor.EssSurj.mem_essImage (F := internalize p T) ⟨M.toModel, h⟩
    exact ⟨N, ⟨(internalizeGen p T).preimageIso
      ((extToGenIso p T).app N ≪≫ (modestModels p T).ι.mapIso i)⟩⟩

end Comparison

end EffectiveDomainTheory.Relative
