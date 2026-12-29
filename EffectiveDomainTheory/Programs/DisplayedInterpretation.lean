import EffectiveDomainTheory.Programs.DisplayedTerms
import EffectiveDomainTheory.Programs.RefinementInvariance
import EffectiveDomainTheory.Semidecidability.Compactness

/-!
# Interpretation on partial values over a family of sorts (40.4–40.7)

Constructions 40.4 to 40.7 for a signature whose sorts, constructor names and argument positions
are objects of the category (`TermSignature`). "Universal application therefore evaluates the
supplied implementation uniformly in the operation name": a primitive is one operation on
constructors `r : T → Op` and tuples of arguments, natural in the stage `T`.

* `partialFamily L X`: the family of partial values `L X_s`: over a sort `b`, the partial elements
  whose value, where defined, has sort `b`. `partialMk`, `partialVal`: its elements.
  `partialUnit`, `partialMap`: the unit and the functor `L` on families.
* `PartialModel`: the primitives `o : ∏ₖ X_{sₖ} → L X_t` and the partial values of the literals.
* `PartialModel.sharp` is `o♯`. The signature is finitary: the argument positions `Pos → Op` form a
  relatively `Σ`-compact family, as the initial segments of the numerals do. So the conjunction of
  the extents of the arguments is an extent. `sharp_value`: `o♯` is defined exactly where all the
  arguments are defined and `o` is defined at their values, with the value of `o` there.
* `PartialModel.interp : Syn(LX) → LX` is **Construction 40.4**. The equations (40.2) and (40.3) are
  `PartialModel.var_interp`, `PartialModel.join_interp` and `PartialModel.eval_bind`.
* `PartialModel.Implements q`: exact implementations. `Implements.isHom`: `L q` is a map of the
  algebras of partial values. `Implements.eval_square`, `Implements.domainOf_eval`,
  `Implements.eval_value`: **Theorem 40.6**, with a parameter in `Implements.peval_square`.
* `Refinement`: a common refinement. `Refinement.eval_eq` is **(40.5)**, `Refinement.domainOf_eval`
  its domains, `Refinement.bind_eq` the substitution, `Refinement.further` and
  `Refinement.peval_reindex` the coherence. `Refinement.labels_eq` is the form with the projections
  `R_V`, `R^X_V`, `R'_V` of common literal labels, with `Refinement.labels_domainOf`,
  `Refinement.labels_bind_eq`, `Refinement.labels_further`, `Refinement.labels_peval_eq` and
  `Refinement.labels_peval_reindex`.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open PartialMapClassifier (liftingFunctor strength bind)
open EffectiveTopos.Partiality IndexedLogic InternalLogic TermSignature

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable {Ω : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}
variable (D : IsDominance ρ σ) (L : ∀ A : C, PartialMapClassifier ρ σ A)

/-! ## The family of partial values -/

section Family

variable {B : C} {S T : C} {X X' X'' : Over B}

/-- The sorts `b`, restricted to the extent of a partial value. -/
def restrictSort (X : Over B) : B ⊗ (L X.left).obj ⟶ (L B).obj :=
  strength L B X.left ≫ (liftingFunctor D L).map (fst B X.left)

/-- **The family of partial values** `L X_s`: pairs of a sort and a partial element whose value,
where it is defined, has this sort. -/
def partialFamily (X : Over B) : Over B :=
  Over.mk (equalizer.ι (restrictSort D L X)
    (snd B (L X.left).obj ≫ (liftingFunctor D L).map X.hom) ≫ fst B (L X.left).obj)

/-- The partial element of a member of `L X`. -/
def partialVal (x : T ⟶ (partialFamily D L X).left) : T ⟶ (L X.left).obj :=
  x ≫ equalizer.ι _ _ ≫ snd B (L X.left).obj

/-- A partial element has the sort `b` where it is defined. -/
def HasPartialSort (b : T ⟶ B) (ξ : T ⟶ (L X.left).obj) : Prop :=
  ∀ ⦃S : C⦄ (e : S ⟶ T) (x : S ⟶ X.left), e ≫ ξ = x ≫ (L X.left).defined → x ≫ X.hom = e ≫ b

theorem hasPartialSort_iff (b : T ⟶ B) (ξ : T ⟶ (L X.left).obj) : HasPartialSort L (X := X) b ξ ↔
    lift b ξ ≫ restrictSort D L X =
      lift b ξ ≫ snd B (L X.left).obj ≫ (liftingFunctor D L).map X.hom := by
  have h₁ : ∀ {S : C} (e : S ⟶ T) (y : S ⟶ B),
      e ≫ lift b ξ ≫ restrictSort D L X = y ≫ (L B).defined ↔
        y = e ≫ b ∧ ∃ x : S ⟶ X.left, e ≫ ξ = x ≫ (L X.left).defined := by
    intro S e y
    have a : e ≫ lift b ξ ≫ restrictSort D L X = ((e ≫ lift b ξ) ≫ strength L B X.left) ≫
        (liftingFunctor D L).map (fst B X.left) := by simp only [restrictSort, Category.assoc]
    rw [a, Partial.map_value]
    simp only [Partial.strength_value]
    simp only [Category.assoc, lift_fst, lift_snd]
    constructor
    · rintro ⟨w, ⟨h, h'⟩, rfl⟩
      exact ⟨h.symm, _, h'.trans (Category.assoc ..).symm⟩
    · rintro ⟨rfl, x, hx⟩
      exact ⟨lift (e ≫ b) x, ⟨by rw [lift_fst], by rw [lift_snd_assoc, hx]⟩, by rw [lift_fst]⟩
  have h₂ : ∀ {S : C} (e : S ⟶ T) (y : S ⟶ B),
      e ≫ lift b ξ ≫ snd B (L X.left).obj ≫ (liftingFunctor D L).map X.hom = y ≫ (L B).defined ↔
        ∃ x : S ⟶ X.left, e ≫ ξ = x ≫ (L X.left).defined ∧ y = x ≫ X.hom := by
    intro S e y
    rw [lift_snd_assoc, ← Category.assoc, Partial.map_value]
  constructor
  · intro h
    refine (L B).hom_ext fun e y => ?_
    rw [h₁, h₂]
    constructor
    · rintro ⟨rfl, x, hx⟩
      exact ⟨x, hx, (h e x hx).symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨h e x hx, x, hx⟩
  · intro h S e x hx
    have k := (h₂ e (x ≫ X.hom)).mpr ⟨x, hx, rfl⟩
    rw [← h] at k
    exact ((h₁ e _).mp k).1

/-- A member of `L X` from its sort and its partial element. -/
def partialMk (b : T ⟶ B) (ξ : T ⟶ (L X.left).obj) (h : HasPartialSort L (X := X) b ξ) :
    T ⟶ (partialFamily D L X).left :=
  equalizer.lift (lift b ξ) ((hasPartialSort_iff D L b ξ).mp h)

variable {D L}

@[simp] theorem partialVal_mk (b : T ⟶ B) (ξ : T ⟶ (L X.left).obj)
    (h : HasPartialSort L (X := X) b ξ) : partialVal D L (partialMk D L b ξ h) = ξ := by
  rw [partialVal, partialMk, equalizer.lift_ι_assoc, lift_snd]

@[simp] theorem partialMk_sort (b : T ⟶ B) (ξ : T ⟶ (L X.left).obj)
    (h : HasPartialSort L (X := X) b ξ) : partialMk D L b ξ h ≫ (partialFamily D L X).hom = b := by
  change equalizer.lift _ _ ≫ equalizer.ι _ _ ≫ fst _ _ = b
  rw [equalizer.lift_ι_assoc, lift_fst]

theorem partialVal_comp (e : S ⟶ T) (x : T ⟶ (partialFamily D L X).left) :
    partialVal D L (e ≫ x) = e ≫ partialVal D L x := Category.assoc ..

theorem partial_ext {x y : T ⟶ (partialFamily D L X).left}
    (h : x ≫ (partialFamily D L X).hom = y ≫ (partialFamily D L X).hom)
    (h' : partialVal D L x = partialVal D L y) : x = y := by
  refine (cancel_mono (equalizer.ι _ _)).mp (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
  · rw [Category.assoc, Category.assoc]; exact h
  · rw [Category.assoc, Category.assoc]; exact h'

/-- The value of a member of `L X` has its sort. -/
theorem hasPartialSort_partialVal (x : T ⟶ (partialFamily D L X).left) :
    HasPartialSort L (X := X) (x ≫ (partialFamily D L X).hom) (partialVal D L x) := by
  rw [hasPartialSort_iff D L]
  have e : lift (x ≫ (partialFamily D L X).hom) (partialVal D L x) = x ≫ equalizer.ι _ _ := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [lift_fst, Category.assoc]; rfl
    · rw [lift_snd, Category.assoc]; rfl
  rw [e, Category.assoc, equalizer.condition, Category.assoc]

theorem partialVal_sort (x : T ⟶ (partialFamily D L X).left) (e : S ⟶ T) (y : S ⟶ X.left)
    (h : e ≫ partialVal D L x = y ≫ (L X.left).defined) :
    y ≫ X.hom = e ≫ x ≫ (partialFamily D L X).hom := hasPartialSort_partialVal x e y h

omit [CartesianMonoidalCategory C] in
theorem hasPartialSort_defined : HasPartialSort L (X := X) X.hom (L X.left).defined :=
  fun S e x h => by rw [(cancel_mono _).mp h]

variable (D L) in
/-- The unit `η^L` on families. -/
def partialUnit (X : Over B) : X ⟶ partialFamily D L X :=
  Over.homMk (partialMk D L X.hom (L X.left).defined hasPartialSort_defined) (partialMk_sort _ _ _)

@[simp] theorem partialVal_unit (x : T ⟶ X.left) :
    partialVal D L (x ≫ (partialUnit D L X).left) = x ≫ (L X.left).defined := by
  rw [partialVal_comp]
  exact congrArg (x ≫ ·) (partialVal_mk _ _ hasPartialSort_defined)

theorem hasPartialSort_map (q : X ⟶ X') : HasPartialSort L (X := X') (partialFamily D L X).hom
    (partialVal D L (𝟙 (partialFamily D L X).left) ≫ (liftingFunctor D L).map q.left) :=
  fun S e y h => by
    rw [← Category.assoc, Partial.map_value] at h
    obtain ⟨x, hx, rfl⟩ := h
    rw [Category.assoc, Over.w q, partialVal_sort _ e x hx, Category.id_comp]

variable (D L) in
/-- The functor `L` on maps of families. -/
def partialMap (q : X ⟶ X') : partialFamily D L X ⟶ partialFamily D L X' :=
  Over.homMk (partialMk D L (partialFamily D L X).hom _ (hasPartialSort_map q))
    (partialMk_sort _ _ _)

@[simp] theorem partialVal_map (q : X ⟶ X') (x : T ⟶ (partialFamily D L X).left) :
    partialVal D L (x ≫ (partialMap D L q).left) =
      partialVal D L x ≫ (liftingFunctor D L).map q.left := by
  rw [partialVal_comp]
  change x ≫ partialVal D L (partialMk D L _ _ (hasPartialSort_map q)) = _
  rw [partialVal_mk, ← Category.assoc, ← partialVal_comp, Category.comp_id]

theorem partialMap_comp (q : X ⟶ X') (q' : X' ⟶ X'') :
    partialMap D L (q ≫ q') = partialMap D L q ≫ partialMap D L q' := by
  refine Over.OverMorphism.ext (partial_ext (by rw [Over.w, Over.w]) ?_)
  have h := partialVal_map (D := D) (L := L) (q ≫ q') (𝟙 _)
  have h₁ := partialVal_map (D := D) (L := L) q (𝟙 _)
  have h₂ := partialVal_map (D := D) (L := L) q' (partialMap D L q).left
  rw [Category.id_comp] at h h₁
  exact h.trans (by
    rw [Over.comp_left, CategoryTheory.Functor.map_comp, ← Category.assoc, ← h₁, ← h₂]; rfl)

theorem partialMap_id (X : Over B) : partialMap D L (𝟙 X) = 𝟙 _ := by
  refine Over.OverMorphism.ext (partial_ext (by rw [Over.w, Over.w]) ?_)
  have h := partialVal_map (D := D) (L := L) (𝟙 X) (𝟙 _)
  rw [Category.id_comp] at h
  exact h.trans (by rw [Over.id_left, CategoryTheory.Functor.map_id, Category.comp_id]; rfl)

end Family

/-! ## Primitives with partial values -/

section Models

variable {B : C} (S : TermSignature B) (Λ X : Over B)

/-- **The semantic data of Construction 40.4** over a family of sorts: the supplied partial values
of the literals, and primitives `o : ∏ₖ X_{sₖ} → L X_t`, natural in the stage. -/
structure PartialModel where
  /-- The supplied partial values of the literals. -/
  lit : Λ ⟶ partialFamily D L X
  /-- The primitives. -/
  op : ∀ {T : C} (r : T ⟶ S.Op) (a : S.children r ⟶ X.left), a ≫ X.hom = S.childSort r →
    (T ⟶ (partialFamily D L X).left)
  op_sort : ∀ {T : C} (r : T ⟶ S.Op) (a : S.children r ⟶ X.left) (h : a ≫ X.hom = S.childSort r),
    op r a h ≫ (partialFamily D L X).hom = r ≫ S.cod
  op_comp : ∀ {T T' : C} (e : T' ⟶ T) (r : T ⟶ S.Op) (r' : T' ⟶ S.Op) (hr : r' = e ≫ r)
    (a : S.children r ⟶ X.left) (h : a ≫ X.hom = S.childSort r)
    (h' : (S.childMap e hr ≫ a) ≫ X.hom = S.childSort r'),
    e ≫ op r a h = op r' (S.childMap e hr ≫ a) h'

end Models

namespace PartialModel

variable {D L} {B : C} {S : TermSignature B} {Λ Λ' : Over B} {X : Over B} {T T' : C}

theorem op_congr (𝒳 : PartialModel D L S Λ X) {r : T ⟶ S.Op} {a a' : S.children r ⟶ X.left}
    (e : a = a') (h : a ≫ X.hom = S.childSort r) (h' : a' ≫ X.hom = S.childSort r) :
    𝒳.op r a h = 𝒳.op r a' h' := by subst e; rfl

/-- A total algebra has the total primitives `η^L ∘ o`. -/
def ofTotal (A : Alg S Λ X) : PartialModel D L S Λ X where
  lit := A.lit ≫ partialUnit D L X
  op r a h := A.node r a h ≫ (partialUnit D L X).left
  op_sort r a h := by rw [Category.assoc, Over.w, A.node_sort]
  op_comp e r r' hr a h h' := by rw [← Category.assoc, A.node_comp e r r' hr a h h']

/-- The model with relabelled literals. -/
def relabel (g : Λ' ⟶ Λ) (𝒳 : PartialModel D L S Λ X) : PartialModel D L S Λ' X :=
  { 𝒳 with lit := g ≫ 𝒳.lit }

variable [MonoidalClosed C] (hS : RelativelyCompact ρ σ S.ar) (𝒳 : PartialModel D L S Λ X)

section Sharp

variable (r : T ⟶ S.Op) (ξ : S.children r ⟶ (partialFamily D L X).left)

/-- The conjunction of the extents of the arguments. -/
def argumentsDefined : Subobject T :=
  forallAlong ρ (pullback.fst r S.ar) (domainOf L (partialVal D L ξ))

variable {r ξ} in
/-- All arguments are defined exactly where there is a tuple of values. -/
theorem factors_argumentsDefined (e : T' ⟶ T) {r' : T' ⟶ S.Op} (hr : r' = e ≫ r) :
    (argumentsDefined r ξ).Factors e ↔ ∃ a : S.children r' ⟶ X.left,
      S.childMap e hr ≫ partialVal D L ξ = a ≫ (L X.left).defined := by
  have sq := S.childMap_isPullback e hr
  have h₀ : (argumentsDefined r ξ).Factors e ↔
      (domainOf L (partialVal D L ξ)).Factors (S.childMap e hr) := by
    conv_lhs => rw [argumentsDefined, ← Category.id_comp e, ← holds_pull, pull,
      forallAlong_substitute ρ sq, holds_forall]
    constructor
    · intro h
      have k := h (pullback.fst r' S.ar) (𝟙 _) (by rw [Category.id_comp, Category.comp_id])
      rwa [← pull, holds_pull, Category.id_comp] at k
    · intro h W w b _
      rw [← pull, holds_pull]
      exact holds_precomp h b
  rw [h₀, factors_domainOf]

include hS in
theorem argumentsDefined_admissible : Admissible ρ σ (argumentsDefined r ξ) :=
  hS (IsPullback.of_hasPullback r S.ar).flip _ (domainOf_admissible L _)

/-- The values of the arguments, where all of them are defined. -/
theorem exists_arguments : ∃ a : S.children ((argumentsDefined r ξ).arrow ≫ r) ⟶ X.left,
    S.childMap (argumentsDefined r ξ).arrow rfl ≫ partialVal D L ξ = a ≫ (L X.left).defined :=
  (factors_argumentsDefined _ rfl).mp (by
    simpa using Subobject.factors_comp_arrow (𝟙 ((argumentsDefined r ξ : Subobject T) : C)))

omit [MonoidalClosed C] in
variable {r ξ} in
theorem arguments_sort (h : ξ ≫ (partialFamily D L X).hom = S.childSort r) {e : T' ⟶ T}
    {r' : T' ⟶ S.Op} (hr : r' = e ≫ r) {a : S.children r' ⟶ X.left}
    (ha : S.childMap e hr ≫ partialVal D L ξ = a ≫ (L X.left).defined) :
    a ≫ X.hom = S.childSort r' := by
  rw [partialVal_sort ξ _ a ha, h, childMap_sort]

variable (h : ξ ≫ (partialFamily D L X).hom = S.childSort r)

/-- The partial element of `o♯(r, ξ)`: `μ^L` applied to the partial map which is defined where all
the arguments are, with the value of the primitive there. -/
def sharpVal : T ⟶ (L X.left).obj :=
  (L (L X.left).obj).name (argumentsDefined r ξ).arrow
      (partialVal D L (𝒳.op _ (exists_arguments r ξ).choose
        (arguments_sort h rfl (exists_arguments r ξ).choose_spec)))
      (by rw [Subobject.mk_arrow]; exact argumentsDefined_admissible hS r ξ) ≫
    bind D L (𝟙 (L X.left).obj)

/-- **The extent and the values of `o♯`**: it is defined exactly where every argument is defined
and `o` is defined at their values, with the value of `o` there. -/
theorem sharpVal_value (e : T' ⟶ T) {r' : T' ⟶ S.Op} (hr : r' = e ≫ r) (y : T' ⟶ X.left) :
    e ≫ 𝒳.sharpVal hS r ξ h = y ≫ (L X.left).defined ↔
      ∃ (a : S.children r' ⟶ X.left)
        (ha : S.childMap e hr ≫ partialVal D L ξ = a ≫ (L X.left).defined),
        partialVal D L (𝒳.op r' a (arguments_sort h hr ha)) = y ≫ (L X.left).defined := by
  have hv := (exists_arguments r ξ).choose_spec
  have key : ∀ (c : T' ⟶ ((argumentsDefined r ξ : Subobject T) : C))
      (hc : c ≫ (argumentsDefined r ξ).arrow = e), ∃ (a : S.children r' ⟶ X.left)
        (ha : S.childMap e hr ≫ partialVal D L ξ = a ≫ (L X.left).defined),
        c ≫ partialVal D L (𝒳.op _ (exists_arguments r ξ).choose (arguments_sort h rfl hv)) =
          partialVal D L (𝒳.op r' a (arguments_sort h hr ha)) := by
    intro c hc
    have hr' : r' = c ≫ (argumentsDefined r ξ).arrow ≫ r := by rw [hr, ← hc, Category.assoc]
    refine ⟨S.childMap c hr' ≫ (exists_arguments r ξ).choose, ?_, ?_⟩
    · subst hc
      rw [Category.assoc, ← hv, ← S.childMap_comp _ c rfl hr' hr, Category.assoc]
    · rw [← partialVal_comp, 𝒳.op_comp c _ r' hr' _ _ (by
        rw [Category.assoc, arguments_sort h rfl hv, childMap_sort])]
  rw [sharpVal, ← Category.assoc, Partial.mult_value]
  simp only [(L (L X.left).obj).value_iff ((L (L X.left).obj).name_pullback _ _ _)]
  constructor
  · rintro ⟨b, ⟨c, hc, rfl⟩, hb⟩
    obtain ⟨a, ha, k⟩ := key c hc
    exact ⟨a, ha, k ▸ hb⟩
  · rintro ⟨a, ha, hy⟩
    obtain ⟨c, hc⟩ := (factors_iff_arrow _ _).mp ((factors_argumentsDefined e hr).mpr ⟨a, ha⟩)
    obtain ⟨a', ha', k⟩ := key c hc
    obtain rfl : a = a' := (cancel_mono (L X.left).defined).mp (ha.symm.trans ha')
    exact ⟨_, ⟨c, hc, rfl⟩, k.trans hy⟩

/-- **`o♯`** as a member of `L X`. -/
def sharp : T ⟶ (partialFamily D L X).left :=
  partialMk D L (r ≫ S.cod) (𝒳.sharpVal hS r ξ h) fun S' e y hy => by
    obtain ⟨a, ha, k⟩ := (𝒳.sharpVal_value hS r ξ h e rfl y).mp hy
    have k' := partialVal_sort (𝒳.op (e ≫ r) a (arguments_sort h rfl ha)) (𝟙 S') y
      (by rw [Category.id_comp]; exact k)
    rw [k', 𝒳.op_sort, Category.id_comp, Category.assoc]

theorem sharp_value (e : T' ⟶ T) {r' : T' ⟶ S.Op} (hr : r' = e ≫ r) (y : T' ⟶ X.left) :
    e ≫ partialVal D L (𝒳.sharp hS r ξ h) = y ≫ (L X.left).defined ↔
      ∃ (a : S.children r' ⟶ X.left)
        (ha : S.childMap e hr ≫ partialVal D L ξ = a ≫ (L X.left).defined),
        partialVal D L (𝒳.op r' a (arguments_sort h hr ha)) = y ≫ (L X.left).defined := by
  rw [sharp, partialVal_mk]
  exact 𝒳.sharpVal_value hS r ξ h e hr y

end Sharp

/-- **The algebra of partial values**: a literal has its supplied value and a constructor applies
`o♯` to the results of its children. -/
def algebra : Alg S Λ (partialFamily D L X) where
  lit := 𝒳.lit
  node r ξ h := 𝒳.sharp hS r ξ h
  node_sort _ _ _ := partialMk_sort _ _ _
  node_comp {T T'} e r r' hr ξ h h' := by
    refine partial_ext ?_ ((L X.left).hom_ext fun w y => ?_)
    · rw [Category.assoc, sharp, sharp, partialMk_sort, partialMk_sort, hr, Category.assoc]
    · have hw : w ≫ r' = (w ≫ e) ≫ r := by rw [hr, Category.assoc]
      rw [partialVal_comp, ← Category.assoc, 𝒳.sharp_value hS r ξ h _ hw,
        𝒳.sharp_value hS r' _ h' w rfl]
      simp only [partialVal_comp, ← Category.assoc, S.childMap_comp e w hr rfl hw]

/-- On defined arguments `o♯` is `o`. -/
theorem node_defined (r : T ⟶ S.Op) (a : S.children r ⟶ X.left) (h : a ≫ X.hom = S.childSort r) :
    (𝒳.algebra hS).node r (a ≫ (partialUnit D L X).left) (sort_comp (partialUnit D L X) h) =
      𝒳.op r a h := by
  refine partial_ext ?_ ((L X.left).hom_ext fun w y => ?_)
  · rw [Alg.node_sort, 𝒳.op_sort]
  · refine (𝒳.sharp_value hS r _ _ w rfl y).trans ?_
    have e : ∀ b : S.children (w ≫ r) ⟶ X.left,
        S.childMap w rfl ≫ partialVal D L (a ≫ (partialUnit D L X).left) =
          b ≫ (L X.left).defined ↔ b = S.childMap w rfl ≫ a := fun b => by
      rw [partialVal_unit, ← Category.assoc]
      exact ⟨fun k => ((cancel_mono _).mp k).symm, fun k => by rw [k]⟩
    have hv : w ≫ partialVal D L (𝒳.op r a h) = partialVal D L (𝒳.op (w ≫ r)
        (S.childMap w rfl ≫ a) (by rw [Category.assoc, h, childMap_sort])) := by
      rw [← partialVal_comp, 𝒳.op_comp w r _ rfl a h]
    refine Iff.trans ?_ (Eq.congr_left hv.symm)
    constructor
    · rintro ⟨b, hb, k⟩
      rw [← k, 𝒳.op_congr ((e b).mp hb)]
    · intro k
      exact ⟨_, (e _).mpr rfl, k⟩

/-! ## Construction 40.4 and Proposition 40.5 -/

variable (𝕋 : Terms S Λ) {U V W : Over B}

/-- **The interpretation `α_X : Syn(LX) → LX`** of Construction 40.4. -/
def interp : 𝕋.obj (partialFamily D L X) ⟶ partialFamily D L X := 𝕋.interp (𝒳.algebra hS)

/-- `eval_v = α_X ∘ Syn(v)` for `v : V → LX`. -/
def eval (v : V ⟶ partialFamily D L X) : 𝕋.obj V ⟶ partialFamily D L X :=
  𝕋.eval (𝒳.algebra hS) v

theorem eval_eq (v : V ⟶ partialFamily D L X) :
    𝒳.eval hS 𝕋 v = 𝕋.map v ≫ 𝒳.interp hS 𝕋 := 𝕋.eval_eq_map_interp _ v

/-- **(40.2)**, the unit equation. -/
theorem var_interp : 𝕋.var _ ≫ 𝒳.interp hS 𝕋 = 𝟙 _ := 𝕋.var_interp _

/-- **(40.2)**, the multiplication equation. -/
theorem join_interp : 𝕋.join _ ≫ 𝒳.interp hS 𝕋 = 𝕋.map (𝒳.interp hS 𝕋) ≫ 𝒳.interp hS 𝕋 :=
  𝕋.join_interp _

/-- **(40.3)**: `eval_v σ^# = eval_{eval_v σ}`, as an equality of partial values. -/
theorem eval_bind (s : U ⟶ 𝕋.obj V) (v : V ⟶ partialFamily D L X) :
    𝕋.bind s ≫ 𝒳.eval hS 𝕋 v = 𝒳.eval hS 𝕋 (s ≫ 𝒳.eval hS 𝕋 v) := 𝕋.eval_bind _ s v

theorem relabel_algebra (g : Λ' ⟶ Λ) : (𝒳.relabel g).algebra hS = (𝒳.algebra hS).relabel g := rfl

/-- Evaluation after the change of labels is evaluation with the relabelled literals. -/
theorem relabel_eval (𝕋' : Terms S Λ') (g : Λ' ⟶ Λ) (v : V ⟶ partialFamily D L X) :
    𝕋'.relabel 𝕋 g V ≫ 𝒳.eval hS 𝕋 v = (𝒳.relabel g).eval hS 𝕋' v :=
  𝕋'.relabel_eval 𝕋 g (𝒳.algebra hS) v

/-! ## Theorem 40.6: names and values -/

/-- An **exact implementation** along `q : C → X`: the primitives on `C` and on `X` have the same
extent and `q` carries the values, and the same holds for the literals. -/
structure Implements {Y : Over B} (𝒞 : PartialModel D L S Λ Y) (𝒳 : PartialModel D L S Λ X)
    (q : Y ⟶ X) : Prop where
  lit : 𝒞.lit ≫ partialMap D L q = 𝒳.lit
  op : ∀ {T : C} (r : T ⟶ S.Op) (a : S.children r ⟶ Y.left) (h : a ≫ Y.hom = S.childSort r),
    𝒞.op r a h ≫ (partialMap D L q).left = 𝒳.op r (a ≫ q.left) (sort_comp q h)

namespace Implements

variable {𝒳} {Y Z : Over B} {𝒞 : PartialModel D L S Λ Y} {q : Y ⟶ X}

omit [MonoidalClosed C] in
theorem comp {𝒜 : PartialModel D L S Λ Z} {p : Z ⟶ Y} (hp : Implements 𝒜 𝒞 p)
    (hq : Implements 𝒞 𝒳 q) : Implements 𝒜 𝒳 (p ≫ q) where
  lit := by rw [partialMap_comp, ← Category.assoc, hp.lit, hq.lit]
  op r a h := by
    rw [partialMap_comp, Over.comp_left, ← Category.assoc, hp.op, hq.op]
    exact 𝒳.op_congr (Category.assoc ..) _ _

omit [MonoidalClosed C] in
theorem relabel (hq : Implements 𝒞 𝒳 q) (g : Λ' ⟶ Λ) :
    Implements (𝒞.relabel g) (𝒳.relabel g) q where
  lit := (Category.assoc ..).trans (congrArg (g ≫ ·) hq.lit)
  op := hq.op

/-- **`L q` is a map of the algebras of partial values.** -/
theorem isHom (hq : Implements 𝒞 𝒳 q) :
    IsHom (𝒞.algebra hS) (𝒳.algebra hS) (partialMap D L q) where
  lit := hq.lit
  node {T} r ξ h := by
    refine partial_ext (by rw [Category.assoc, Over.w, Alg.node_sort, Alg.node_sort])
      ((L X.left).hom_ext fun w y => ?_)
    rw [partialVal_map, ← Category.assoc, Partial.map_value]
    refine Iff.trans ?_ (𝒳.sharp_value hS r _ (sort_comp _ h) w rfl y).symm
    have val : ∀ (a : S.children (w ≫ r) ⟶ Y.left) (ha : a ≫ Y.hom = S.childSort (w ≫ r)),
        partialVal D L (𝒳.op (w ≫ r) (a ≫ q.left) (sort_comp q ha)) =
          partialVal D L (𝒞.op (w ≫ r) a ha) ≫ (liftingFunctor D L).map q.left := fun a ha => by
      rw [← hq.op, partialVal_map]
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨a, ha, k⟩ := (𝒞.sharp_value hS r ξ h w rfl x).mp hx
      refine ⟨a ≫ q.left, ?_, ?_⟩
      · rw [partialVal_map, ← Category.assoc, Partial.map_value]
        exact ⟨a, ha, rfl⟩
      · rw [val a (arguments_sort h rfl ha), Partial.map_value]
        exact ⟨x, k, rfl⟩
    · rintro ⟨b, hb, k⟩
      have hb' := hb
      rw [partialVal_map, ← Category.assoc, Partial.map_value] at hb'
      obtain ⟨a, ha, rfl⟩ := hb'
      rw [val a (arguments_sort h rfl ha), Partial.map_value] at k
      obtain ⟨x, hx, rfl⟩ := k
      exact ⟨x, (𝒞.sharp_value hS r ξ h w rfl x).mpr ⟨a, ha, hx⟩, rfl⟩

/-- **Theorem 40.6**, the square of the interpretations: `L q ∘ α_C = α_X ∘ Syn(L q)`. -/
theorem interp_square (hq : Implements 𝒞 𝒳 q) : 𝒞.interp hS 𝕋 ≫ partialMap D L q =
    𝕋.map (partialMap D L q) ≫ 𝒳.interp hS 𝕋 := by
  rw [← 𝒳.eval_eq hS 𝕋]
  exact (𝕋.eval_hom (hq.isHom hS) (𝟙 _)).trans (congrArg _ (Category.id_comp _))

/-- **Theorem 40.6**: `L q ∘ eval^C_v = eval^X_{L q ∘ v}`. -/
theorem eval_square (hq : Implements 𝒞 𝒳 q) (v : V ⟶ partialFamily D L Y) :
    𝒞.eval hS 𝕋 v ≫ partialMap D L q = 𝒳.eval hS 𝕋 (v ≫ partialMap D L q) :=
  𝕋.eval_hom (hq.isHom hS) v

/-- The two evaluations have the same domain. -/
theorem domainOf_eval (hq : Implements 𝒞 𝒳 q) (v : V ⟶ partialFamily D L Y) :
    domainOf L (partialVal D L (𝒞.eval hS 𝕋 v).left) =
      domainOf L (partialVal D L (𝒳.eval hS 𝕋 (v ≫ partialMap D L q)).left) := by
  rw [← hq.eval_square hS 𝕋 v, Over.comp_left, partialVal_map, domainOf_map]

/-- A term is defined on names exactly when it is defined on the elements named, and the value on
names is a name of the value. -/
theorem eval_value (hq : Implements 𝒞 𝒳 q) (v : V ⟶ partialFamily D L Y)
    (n : T ⟶ (𝕋.obj V).left) (x : T ⟶ X.left) :
    n ≫ partialVal D L (𝒳.eval hS 𝕋 (v ≫ partialMap D L q)).left = x ≫ (L X.left).defined ↔
      ∃ c : T ⟶ Y.left, n ≫ partialVal D L (𝒞.eval hS 𝕋 v).left = c ≫ (L Y.left).defined ∧
        c ≫ q.left = x := by
  rw [← hq.eval_square hS 𝕋 v, Over.comp_left, partialVal_map, ← Category.assoc, Partial.map_value]
  exact exists_congr fun c => and_congr Iff.rfl eq_comm

/-- Theorem 40.6 in a parameter context. -/
theorem peval_square {Γ : C} (hq : Implements 𝒞 𝒳 q) (v : inContext Γ V ⟶ partialFamily D L Y) :
    𝕋.peval (𝒞.algebra hS) v ≫ partialMap D L q =
      𝕋.peval (𝒳.algebra hS) (v ≫ partialMap D L q) := 𝕋.peval_hom (hq.isHom hS) v

end Implements

/-! ## Theorem 40.7: common refinements -/

/-- **A common refinement** of two maps `q : C → X`, `q' : C' → X` of families: `p : P → C`,
`p' : P → C'` with `q p = q' p'`. -/
structure Refinement {Y Y' : Over B} (q : Y ⟶ X) (q' : Y' ⟶ X) where
  /-- The refining family. -/
  P : Over B
  /-- The first projection. -/
  p : P ⟶ Y
  /-- The second projection. -/
  p' : P ⟶ Y'
  comm : p ≫ q = p' ≫ q'

namespace Refinement

variable {𝒳} {Y Y' : Over B} {𝒞 : PartialModel D L S Λ Y} {𝒞' : PartialModel D L S Λ Y'}
variable {q : Y ⟶ X} {q' : Y' ⟶ X} (𝔓 : Refinement q q')

/-- `q̄ = q p = q' p'`. -/
def qbar : 𝔓.P ⟶ X := 𝔓.p ≫ q

section Shared

variable (hq : Implements 𝒞 𝒳 q) (hq' : Implements 𝒞' 𝒳 q')
include hq hq'

/-- **(40.5)**: `L q eval^C_{L p v} = eval^X_{L q̄ v} = L q' eval^{C'}_{L p' v}`. -/
theorem eval_eq (v : V ⟶ partialFamily D L 𝔓.P) :
    𝒞.eval hS 𝕋 (v ≫ partialMap D L 𝔓.p) ≫ partialMap D L q =
        𝒳.eval hS 𝕋 (v ≫ partialMap D L 𝔓.qbar) ∧
      𝒳.eval hS 𝕋 (v ≫ partialMap D L 𝔓.qbar) =
        𝒞'.eval hS 𝕋 (v ≫ partialMap D L 𝔓.p') ≫ partialMap D L q' := by
  rw [hq.eval_square, hq'.eval_square, Category.assoc, Category.assoc, ← partialMap_comp,
    ← partialMap_comp, ← 𝔓.comm]
  exact ⟨rfl, rfl⟩

/-- (40.5) includes the domains. -/
theorem domainOf_eval (v : V ⟶ partialFamily D L 𝔓.P) :
    domainOf L (partialVal D L (𝒞.eval hS 𝕋 (v ≫ partialMap D L 𝔓.p)).left) =
        domainOf L (partialVal D L (𝒳.eval hS 𝕋 (v ≫ partialMap D L 𝔓.qbar)).left) ∧
      domainOf L (partialVal D L (𝒳.eval hS 𝕋 (v ≫ partialMap D L 𝔓.qbar)).left) =
        domainOf L (partialVal D L (𝒞'.eval hS 𝕋 (v ≫ partialMap D L 𝔓.p')).left) := by
  have h := 𝔓.eval_eq hS 𝕋 hq hq' v
  rw [← h.1]
  refine ⟨by rw [Over.comp_left, partialVal_map, domainOf_map], ?_⟩
  rw [h.1, h.2, Over.comp_left, partialVal_map, domainOf_map]

/-- (40.5) respects substitution of terms. -/
theorem bind_eq (s : U ⟶ 𝕋.obj V) (v : V ⟶ partialFamily D L 𝔓.P) :
    𝕋.bind s ≫ 𝒞.eval hS 𝕋 (v ≫ partialMap D L 𝔓.p) ≫ partialMap D L q =
      𝒳.eval hS 𝕋 (s ≫ 𝒳.eval hS 𝕋 (v ≫ partialMap D L 𝔓.qbar)) := by
  rw [(𝔓.eval_eq hS 𝕋 hq hq' v).1, eval_bind]

/-- (40.5) is coherent under further refinement: along `e : P₂ → P` the middle evaluation is that
of the composite. -/
theorem further {P₂ : Over B} (e : P₂ ⟶ 𝔓.P) (v : V ⟶ partialFamily D L P₂) :
    𝒞.eval hS 𝕋 (v ≫ partialMap D L (e ≫ 𝔓.p)) ≫ partialMap D L q =
        𝒳.eval hS 𝕋 ((v ≫ partialMap D L e) ≫ partialMap D L 𝔓.qbar) ∧
      𝒳.eval hS 𝕋 ((v ≫ partialMap D L e) ≫ partialMap D L 𝔓.qbar) =
        𝒞'.eval hS 𝕋 (v ≫ partialMap D L (e ≫ 𝔓.p')) ≫ partialMap D L q' := by
  have h := 𝔓.eval_eq hS 𝕋 hq hq' (v ≫ partialMap D L e)
  rw [partialMap_comp, partialMap_comp, ← Category.assoc, ← Category.assoc]
  exact h

/-- (40.5) in a parameter context. -/
theorem peval_eq {Γ : C} (v : inContext Γ V ⟶ partialFamily D L 𝔓.P) :
    𝕋.peval (𝒞.algebra hS) (v ≫ partialMap D L 𝔓.p) ≫ partialMap D L q =
        𝕋.peval (𝒳.algebra hS) (v ≫ partialMap D L 𝔓.qbar) ∧
      𝕋.peval (𝒳.algebra hS) (v ≫ partialMap D L 𝔓.qbar) =
        𝕋.peval (𝒞'.algebra hS) (v ≫ partialMap D L 𝔓.p') ≫ partialMap D L q' := by
  rw [hq.peval_square, hq'.peval_square, Category.assoc, Category.assoc, ← partialMap_comp,
    ← partialMap_comp, ← 𝔓.comm]
  exact ⟨rfl, rfl⟩

/-- (40.5) is coherent under the change of parameter. -/
theorem peval_reindex {Γ Γ' : C} (h : Γ' ⟶ Γ) (v : inContext Γ V ⟶ partialFamily D L 𝔓.P) :
    reindexContext h (𝕋.obj V) ≫ 𝕋.peval (𝒞.algebra hS) (v ≫ partialMap D L 𝔓.p) ≫
        partialMap D L q =
      𝕋.peval (𝒳.algebra hS) ((reindexContext h V ≫ v) ≫ partialMap D L 𝔓.qbar) := by
  rw [(𝔓.peval_eq hS 𝕋 hq hq' v).1, 𝕋.peval_reindex, Category.assoc]

end Shared

/-! ### Common labels of the literals -/

section Labels

variable {ΛC ΛC' ΛX M M₂ : Over B} {𝒳 : PartialModel D L S ΛX X}
variable {𝒞 : PartialModel D L S ΛC Y} {𝒞' : PartialModel D L S ΛC' Y'}
variable {l : ΛC ⟶ ΛX} {l' : ΛC' ⟶ ΛX}
variable (hq : Implements 𝒞 (𝒳.relabel l) q) (hq' : Implements 𝒞' (𝒳.relabel l') q')
variable (m : M ⟶ ΛC) (m' : M ⟶ ΛC') (hm : m ≫ l = m' ≫ l')

omit [MonoidalClosed C] in
include hq in
/-- An implementation with its own names of the literals implements the relabelled semantics. -/
theorem implements_labels {n : M ⟶ ΛX} (hn : n = m ≫ l) :
    Implements (𝒞.relabel m) (𝒳.relabel n) q where
  lit := by
    subst hn
    exact (Category.assoc ..).trans ((congrArg (m ≫ ·) hq.lit).trans (Category.assoc ..).symm)
  op := hq.op

variable (𝕋 : Terms S M) (𝕋C : Terms S ΛC) (𝕋C' : Terms S ΛC') (𝕋X : Terms S ΛX)
include hq hq' hm

/-- **(40.5) with common literal labels.** The two implementations name the literals by
`Λ_C → Λ_X` and `Λ_{C'} → Λ_X`, and `M` is a common family of labels. On the terms over the common
labels the projections `R_V`, `R^X_V`, `R'_V` give the same partial value. -/
theorem labels_eq (v : V ⟶ partialFamily D L 𝔓.P) :
    𝕋.relabel 𝕋C m V ≫ 𝒞.eval hS 𝕋C (v ≫ partialMap D L 𝔓.p) ≫ partialMap D L q =
        𝕋.relabel 𝕋X (m ≫ l) V ≫ 𝒳.eval hS 𝕋X (v ≫ partialMap D L 𝔓.qbar) ∧
      𝕋.relabel 𝕋X (m ≫ l) V ≫ 𝒳.eval hS 𝕋X (v ≫ partialMap D L 𝔓.qbar) =
        𝕋.relabel 𝕋C' m' V ≫ 𝒞'.eval hS 𝕋C' (v ≫ partialMap D L 𝔓.p') ≫ partialMap D L q' := by
  rw [relabel_eval, ← Category.assoc, ← Category.assoc, relabel_eval, relabel_eval]
  exact 𝔓.eval_eq hS 𝕋 (implements_labels hq m rfl) (implements_labels hq' m' hm) v

/-- (40.5) with common labels includes the domains. -/
theorem labels_domainOf (v : V ⟶ partialFamily D L 𝔓.P) :
    domainOf L (partialVal D L (𝕋.relabel 𝕋C m V ≫
          𝒞.eval hS 𝕋C (v ≫ partialMap D L 𝔓.p)).left) =
        domainOf L (partialVal D L (𝕋.relabel 𝕋X (m ≫ l) V ≫
          𝒳.eval hS 𝕋X (v ≫ partialMap D L 𝔓.qbar)).left) ∧
      domainOf L (partialVal D L (𝕋.relabel 𝕋X (m ≫ l) V ≫
          𝒳.eval hS 𝕋X (v ≫ partialMap D L 𝔓.qbar)).left) =
        domainOf L (partialVal D L (𝕋.relabel 𝕋C' m' V ≫
          𝒞'.eval hS 𝕋C' (v ≫ partialMap D L 𝔓.p')).left) := by
  rw [relabel_eval, relabel_eval, relabel_eval]
  exact 𝔓.domainOf_eval hS 𝕋 (implements_labels hq m rfl) (implements_labels hq' m' hm) v

/-- (40.5) with common labels respects substitution: for `σ : U → Syn_*(V)` the three evaluations of
`σ^#` are the evaluation of the substituted semantic terms. -/
theorem labels_bind_eq (s : U ⟶ 𝕋.obj V) (v : V ⟶ partialFamily D L 𝔓.P) :
    𝕋.bind s ≫ 𝕋.relabel 𝕋C m V ≫ 𝒞.eval hS 𝕋C (v ≫ partialMap D L 𝔓.p) ≫ partialMap D L q =
        𝕋.relabel 𝕋X (m ≫ l) U ≫ 𝒳.eval hS 𝕋X (s ≫ 𝕋.relabel 𝕋X (m ≫ l) V ≫
          𝒳.eval hS 𝕋X (v ≫ partialMap D L 𝔓.qbar)) ∧
      𝕋.bind s ≫ 𝕋.relabel 𝕋C' m' V ≫ 𝒞'.eval hS 𝕋C' (v ≫ partialMap D L 𝔓.p') ≫
          partialMap D L q' =
        𝕋.relabel 𝕋X (m ≫ l) U ≫ 𝒳.eval hS 𝕋X (s ≫ 𝕋.relabel 𝕋X (m ≫ l) V ≫
          𝒳.eval hS 𝕋X (v ≫ partialMap D L 𝔓.qbar)) := by
  have h := 𝔓.labels_eq hS hq hq' m m' hm 𝕋 𝕋C 𝕋C' 𝕋X v
  rw [← h.2, h.1, relabel_eval, relabel_eval, eval_bind]
  exact ⟨rfl, rfl⟩

/-- (40.5) with common labels is coherent under a further refinement of the sorts and of the
labels. -/
theorem labels_further {P₂ : Over B} (e : P₂ ⟶ 𝔓.P) (d : M₂ ⟶ M) (𝕋₂ : Terms S M₂)
    (v : V ⟶ partialFamily D L P₂) :
    𝕋₂.relabel 𝕋C (d ≫ m) V ≫ 𝒞.eval hS 𝕋C (v ≫ partialMap D L (e ≫ 𝔓.p)) ≫ partialMap D L q =
        𝕋₂.relabel 𝕋 d V ≫ 𝕋.relabel 𝕋X (m ≫ l) V ≫
          𝒳.eval hS 𝕋X ((v ≫ partialMap D L e) ≫ partialMap D L 𝔓.qbar) ∧
      𝕋₂.relabel 𝕋 d V ≫ 𝕋.relabel 𝕋X (m ≫ l) V ≫
          𝒳.eval hS 𝕋X ((v ≫ partialMap D L e) ≫ partialMap D L 𝔓.qbar) =
        𝕋₂.relabel 𝕋C' (d ≫ m') V ≫ 𝒞'.eval hS 𝕋C' (v ≫ partialMap D L (e ≫ 𝔓.p')) ≫
          partialMap D L q' := by
  have h := 𝔓.labels_eq hS hq hq' m m' hm 𝕋 𝕋C 𝕋C' 𝕋X (v ≫ partialMap D L e)
  constructor
  · rw [← 𝕋₂.relabel_comp 𝕋 𝕋C d m V, Category.assoc, partialMap_comp, ← Category.assoc v]
    exact congrArg (𝕋₂.relabel 𝕋 d V ≫ ·) h.1
  · rw [← 𝕋₂.relabel_comp 𝕋 𝕋C' d m' V, Category.assoc (𝕋₂.relabel 𝕋 d V), partialMap_comp,
      ← Category.assoc v]
    exact congrArg (𝕋₂.relabel 𝕋 d V ≫ ·) h.2

/-- (40.5) with common labels in a parameter context. -/
theorem labels_peval_eq {Γ : C} (v : inContext Γ V ⟶ partialFamily D L 𝔓.P) :
    withContext (contextProj Γ _ ≫ 𝕋.relabel 𝕋C m V) ≫
          𝕋C.peval (𝒞.algebra hS) (v ≫ partialMap D L 𝔓.p) ≫ partialMap D L q =
        withContext (contextProj Γ _ ≫ 𝕋.relabel 𝕋X (m ≫ l) V) ≫
          𝕋X.peval (𝒳.algebra hS) (v ≫ partialMap D L 𝔓.qbar) ∧
      withContext (contextProj Γ _ ≫ 𝕋.relabel 𝕋X (m ≫ l) V) ≫
          𝕋X.peval (𝒳.algebra hS) (v ≫ partialMap D L 𝔓.qbar) =
        withContext (contextProj Γ _ ≫ 𝕋.relabel 𝕋C' m' V) ≫
          𝕋C'.peval (𝒞'.algebra hS) (v ≫ partialMap D L 𝔓.p') ≫ partialMap D L q' := by
  rw [← Category.assoc, ← Category.assoc (withContext (contextProj Γ _ ≫ 𝕋.relabel 𝕋C' m' V)),
    Terms.relabel_peval, Terms.relabel_peval, Terms.relabel_peval]
  exact 𝔓.peval_eq hS 𝕋 (implements_labels hq m rfl) (implements_labels hq' m' hm) v

/-- (40.5) with common labels is coherent under the change of parameter. -/
theorem labels_peval_reindex {Γ Γ' : C} (h : Γ' ⟶ Γ)
    (v : inContext Γ V ⟶ partialFamily D L 𝔓.P) :
    reindexContext h (𝕋.obj V) ≫ withContext (contextProj Γ _ ≫ 𝕋.relabel 𝕋C m V) ≫
          𝕋C.peval (𝒞.algebra hS) (v ≫ partialMap D L 𝔓.p) ≫ partialMap D L q =
        withContext (contextProj Γ' _ ≫ 𝕋.relabel 𝕋X (m ≫ l) V) ≫
          𝕋X.peval (𝒳.algebra hS) ((reindexContext h V ≫ v) ≫ partialMap D L 𝔓.qbar) ∧
      reindexContext h (𝕋.obj V) ≫ withContext (contextProj Γ _ ≫ 𝕋.relabel 𝕋C' m' V) ≫
          𝕋C'.peval (𝒞'.algebra hS) (v ≫ partialMap D L 𝔓.p') ≫ partialMap D L q' =
        withContext (contextProj Γ' _ ≫ 𝕋.relabel 𝕋X (m ≫ l) V) ≫
          𝕋X.peval (𝒳.algebra hS) ((reindexContext h V ≫ v) ≫ partialMap D L 𝔓.qbar) := by
  have k := 𝔓.labels_peval_eq hS hq hq' m m' hm 𝕋 𝕋C 𝕋C' 𝕋X v
  rw [← k.2, k.1, Terms.relabel_peval, Terms.relabel_peval, 𝕋.peval_reindex, Category.assoc]
  exact ⟨rfl, rfl⟩

end Labels

end Refinement

end PartialModel

end EffectiveDomainTheory
