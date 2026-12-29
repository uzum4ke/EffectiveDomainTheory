import EffectiveDomainTheory.OrderTheory.PowerDcpos
import EffectiveDomainTheory.DomainTheory.ObservedCovers

/-!
# Internal hom-objects of observed preorders and effective dcpos (Part III, §31.1)

For effective dcpos `X, Y` the conditions that a code `X → Y` preserve ideal suprema and
pull observations back to observations define a subobject

  `C(X, Y) ↪ Y^X`

of the internal Scott function object. The observation condition is internal: it quantifies
over observations in an arbitrary context, so a generalized element `Γ → C(X, Y)` is a family
of effective maps that pulls observations back uniformly in the parameter. The order on
`C(X, Y)` is the pointwise order. The same construction without the Scott condition gives
the hom-object `OPreΣ(X, Y)` of observed preorders.

A family of effective maps over `Γ` is the same as one effective map `X → Y^Γ` into the
power, observed through the evaluations `f ↦ V(f(γ))` with `V ∈ O_Y`. This bijection
preserves and reflects the order. It is how the external universal properties of Part III give
isomorphisms of hom-objects.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open IndexedLogic OmegaCat Ideal

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω Γ Δ T : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}

/-! ## Inverse image along a code -/

namespace Upper

variable (P Q : OmegaCat ρ)

private def comapFamily :
    Subobject (P.carrier ⊗ ((obj Q).carrier ⊗ (functorLocus P Q : C))) :=
  pull (lift (evalAt (fst _ _) (snd _ _ ≫ snd _ _ ≫ (functorLocus P Q).arrow))
    (snd _ _ ≫ fst _ _)) (family Q)

private theorem comapFamily_holds (p : Γ ⟶ P.carrier)
    (j : Γ ⟶ (obj Q).carrier ⊗ (functorLocus P Q : C)) :
    Family.Holds (comapFamily P Q) p j ↔
      Mem Q (evalAt p (j ≫ snd _ _ ≫ (functorLocus P Q).arrow)) (j ≫ fst _ _) := by
  simp only [Family.Holds, comapFamily, holds_pull, comp_lift, comp_evalAt, lift_fst,
    lift_snd_assoc]

private theorem comapFamily_upper : IsUpper P (comapFamily P Q) := by
  intro T j p q hpq hp
  rw [comapFamily_holds] at hp ⊢
  have hm := (functorLocus_holds (j ≫ snd _ _ ≫ (functorLocus P Q).arrow)).mp
    (by rw [← Category.assoc]; exact Subobject.factors_comp_arrow _) (𝟙 T) p q hpq
  simp only [Category.id_comp] at hm
  exact upper Q hm hp

/-- Inverse image along a monotone code, `(V, f) ↦ V ∘ f`, as an arrow. -/
def comapCode : (obj Q).carrier ⊗ (functorLocus P Q : C) ⟶ (obj P).carrier :=
  encode P (comapFamily P Q) (comapFamily_upper P Q)

variable {P Q}

@[simp] theorem mem_comapCode (p : Γ ⟶ P.carrier) (V : Γ ⟶ (obj Q).carrier)
    (f : Γ ⟶ (functorLocus P Q : C)) :
    Mem P p (lift V f ≫ comapCode P Q) ↔ Mem Q (evalAt p (f ≫ (functorLocus P Q).arrow)) V := by
  rw [comapCode, mem_encode, comapFamily_holds, lift_fst, lift_snd_assoc]

theorem comp_comapCode (d : Δ ⟶ Γ) (V : Γ ⟶ (obj Q).carrier) (f : Γ ⟶ (functorLocus P Q : C)) :
    d ≫ lift V f ≫ comapCode P Q = lift (d ≫ V) (d ≫ f) ≫ comapCode P Q := by
  rw [comp_lift_assoc]

end Upper

/-! ## Hom-objects of observed preorders -/

namespace ObservedPreorder

variable (X Y : ObservedPreorder ρ σ)

/-- The monotone codes `f` with `V ∘ f ∈ O_X` for every `V ∈ O_Y`, in every context. -/
def homLocus : Subobject (functorLocus X.carrier Y.carrier : C) :=
  includesOn ρ (Upper.obj Y.carrier).carrier (pull (fst _ _) Y.obs)
    (pull (Upper.comapCode X.carrier Y.carrier) X.obs)

variable {X Y}

theorem homLocus_holds (f : Γ ⟶ (functorLocus X.carrier Y.carrier : C)) :
    (homLocus X Y).Factors f ↔ ∀ ⦃T : C⦄ (e : T ⟶ Γ) (V : T ⟶ (Upper.obj Y.carrier).carrier),
      Y.obs.Factors V → X.obs.Factors (lift V (e ≫ f) ≫ Upper.comapCode X.carrier Y.carrier) := by
  rw [homLocus, holds_includesOn]
  simp only [holds_pull, lift_fst]

variable (X Y)

/-- The code of a member of the hom-object. -/
abbrev homCode : (homLocus X Y : C) ⟶ FunctionSpace X.carrier Y.carrier :=
  (homLocus X Y).arrow ≫ (functorLocus X.carrier Y.carrier).arrow

/-- The hom-object `OPreΣ(X, Y)` of maps of observed preorders, ordered pointwise. -/
abbrev homObject : OmegaCat ρ := pointwise (homCode X Y)

/-- The value `F(x)` of a family of maps of observed preorders. -/
abbrev valueAt (F : Γ ⟶ (homObject X Y).carrier) (x : Γ ⟶ X.carrier.carrier) :
    Γ ⟶ Y.carrier.carrier :=
  evalAt x (F ≫ homCode X Y)

variable {X Y}

theorem comp_valueAt (d : Δ ⟶ Γ) (F : Γ ⟶ (homObject X Y).carrier) (x : Γ ⟶ X.carrier.carrier) :
    d ≫ valueAt X Y F x = valueAt X Y (d ≫ F) (d ≫ x) := by
  simp only [valueAt, comp_evalAt, Category.assoc]

theorem homObject_relates (F G : Γ ⟶ (homObject X Y).carrier) :
    (homObject X Y).relates F G ↔ ∀ ⦃T : C⦄ (e : T ⟶ Γ) (x : T ⟶ X.carrier.carrier),
      Y.carrier.relates (valueAt X Y (e ≫ F) x) (valueAt X Y (e ≫ G) x) := by
  rw [pointwise_relates]
  simp only [valueAt, Category.assoc]

theorem homObject_ext {F G : Γ ⟶ (homObject X Y).carrier}
    (h : ∀ ⦃T : C⦄ (e : T ⟶ Γ) (x : T ⟶ X.carrier.carrier),
      valueAt X Y (e ≫ F) x = valueAt X Y (e ≫ G) x) : F = G :=
  pointwise_ext fun _ e x => by simpa only [valueAt, Category.assoc] using h e x

theorem homCode_monotone (F : Γ ⟶ (homObject X Y).carrier) :
    (functorLocus X.carrier Y.carrier).Factors (F ≫ homCode X Y) := by
  rw [homCode, ← Category.assoc]
  exact Subobject.factors_comp_arrow _

/-- Members of the hom-object are monotone. -/
theorem valueAt_monotone (F : Γ ⟶ (homObject X Y).carrier) {x y : Γ ⟶ X.carrier.carrier}
    (h : X.carrier.relates x y) : Y.carrier.relates (valueAt X Y F x) (valueAt X Y F y) := by
  simpa only [Category.id_comp] using
    (functorLocus_holds _).mp (homCode_monotone F) (𝟙 Γ) x y h

/-- The inverse image `x ↦ V(F(x))` of an observation along a member of the hom-object. -/
abbrev comapAt (F : Γ ⟶ (homObject X Y).carrier) (V : Γ ⟶ (Upper.obj Y.carrier).carrier) :
    Γ ⟶ (Upper.obj X.carrier).carrier :=
  lift V (F ≫ (homLocus X Y).arrow) ≫ Upper.comapCode X.carrier Y.carrier

theorem mem_comapAt (F : Γ ⟶ (homObject X Y).carrier) (V : Γ ⟶ (Upper.obj Y.carrier).carrier)
    (x : Γ ⟶ X.carrier.carrier) :
    Upper.Mem X.carrier x (comapAt F V) ↔ Upper.Mem Y.carrier (valueAt X Y F x) V := by
  rw [comapAt, Upper.mem_comapCode, valueAt, Category.assoc]

theorem comp_comapAt (d : Δ ⟶ Γ) (F : Γ ⟶ (homObject X Y).carrier)
    (V : Γ ⟶ (Upper.obj Y.carrier).carrier) : d ≫ comapAt F V = comapAt (d ≫ F) (d ≫ V) := by
  simp only [comapAt, comp_lift_assoc, Category.assoc]

/-- Members of the hom-object pull observations back to observations. -/
theorem comapAt_mem (F : Γ ⟶ (homObject X Y).carrier) {V : Γ ⟶ (Upper.obj Y.carrier).carrier}
    (hV : Y.obs.Factors V) : X.obs.Factors (comapAt F V) := by
  simpa only [Category.id_comp] using
    (homLocus_holds _).mp (Subobject.factors_comp_arrow F) (𝟙 Γ) V hV

/-- A family of monotone codes pulling observations back uniformly is a member of the
hom-object. -/
def homLift (f : Γ ⟶ FunctionSpace X.carrier Y.carrier)
    (hf : (functorLocus X.carrier Y.carrier).Factors f)
    (hobs : ∀ ⦃T : C⦄ (e : T ⟶ Γ) (V : T ⟶ (Upper.obj Y.carrier).carrier), Y.obs.Factors V →
      ∀ (U : T ⟶ (Upper.obj X.carrier).carrier),
        (∀ ⦃S : C⦄ (d : S ⟶ T) (x : S ⟶ X.carrier.carrier),
          Upper.Mem X.carrier x (d ≫ U) ↔
            Upper.Mem Y.carrier (evalAt x (d ≫ e ≫ f)) (d ≫ V)) → X.obs.Factors U) :
    Γ ⟶ (homObject X Y).carrier :=
  (homLocus X Y).factorThru ((functorLocus X.carrier Y.carrier).factorThru f hf)
    ((homLocus_holds _).mpr fun T e V hV => hobs e V hV _ fun S d x => by
      rw [Upper.comp_comapCode, Upper.mem_comapCode, Category.assoc, Category.assoc,
        Subobject.factorThru_arrow])

@[simp] theorem homLift_code (f : Γ ⟶ FunctionSpace X.carrier Y.carrier)
    (hf : (functorLocus X.carrier Y.carrier).Factors f) (hobs) :
    homLift f hf hobs ≫ homCode X Y = f := by
  rw [homLift, homCode, ← Category.assoc, Subobject.factorThru_arrow,
    Subobject.factorThru_arrow]

theorem valueAt_homLift (f : Γ ⟶ FunctionSpace X.carrier Y.carrier)
    (hf : (functorLocus X.carrier Y.carrier).Factors f) (hobs) (d : Δ ⟶ Γ)
    (x : Δ ⟶ X.carrier.carrier) : valueAt X Y (d ≫ homLift f hf hobs) x = evalAt x (d ≫ f) := by
  rw [valueAt, Category.assoc, homLift_code]

/-! ### Composition with maps of observed preorders -/

section Composition

variable {X' Y' : ObservedPreorder ρ σ}

theorem evalAt_post (k : Y ⟶ Y') (F : Γ ⟶ (homObject X Y).carrier) (x : Γ ⟶ X.carrier.carrier) :
    evalAt x (F ≫ homCode X Y ≫ Code.post k.map.arrow) = valueAt X Y F x ≫ k.map.arrow := by
  rw [← Category.assoc, OmegaCat.evalAt_post]

theorem evalAt_pre (m : X' ⟶ X) (F : Γ ⟶ (homObject X Y).carrier) (x : Γ ⟶ X'.carrier.carrier) :
    evalAt x (F ≫ homCode X Y ≫ Code.pre m.map.arrow) = valueAt X Y F (x ≫ m.map.arrow) := by
  rw [← Category.assoc, OmegaCat.evalAt_pre]

private def homPostArrow (k : Y ⟶ Y') : (homObject X Y).carrier ⟶ (homObject X Y').carrier :=
  homLift (homCode X Y ≫ Code.post k.map.arrow)
    ((functorLocus_holds _).mpr fun T e x y hxy => by
      rw [evalAt_post, evalAt_post]
      exact k.map.map_rel (valueAt_monotone _ hxy))
    (fun T e V hV U hU => by
      have hUe : U = comapAt e (V ≫ Upper.comap k.map) := Upper.ext _ fun S d x => by
        rw [hU, comp_comapAt, mem_comapAt, ← Category.assoc, evalAt_post, ← Category.assoc,
          Upper.mem_comap]
      rw [hUe]
      exact comapAt_mem e (k.preserves V hV))

private theorem valueAt_homPostArrow (k : Y ⟶ Y') (F : Γ ⟶ (homObject X Y).carrier)
    (x : Γ ⟶ X.carrier.carrier) :
    valueAt X Y' (F ≫ homPostArrow k) x = valueAt X Y F x ≫ k.map.arrow := by
  rw [homPostArrow, valueAt_homLift, evalAt_post]

variable (X) in
/-- Postcomposition `OPreΣ(X, Y) → OPreΣ(X, Y')` with a map of observed preorders. -/
def homPost (k : Y ⟶ Y') : homObject X Y ⟶ homObject X Y' :=
  OmegaFunctor.ofArrow (homPostArrow k) fun T F G h => (homObject_relates ..).mpr fun U e x => by
    rw [← Category.assoc, valueAt_homPostArrow, ← Category.assoc, valueAt_homPostArrow]
    exact k.map.map_rel ((homObject_relates ..).mp h e x)

@[simp] theorem valueAt_homPost (k : Y ⟶ Y') (F : Γ ⟶ (homObject X Y).carrier)
    (x : Γ ⟶ X.carrier.carrier) :
    valueAt X Y' (F ≫ (homPost X k).arrow) x = valueAt X Y F x ≫ k.map.arrow :=
  valueAt_homPostArrow k F x

private def homPreArrow (m : X' ⟶ X) : (homObject X Y).carrier ⟶ (homObject X' Y).carrier :=
  homLift (homCode X Y ≫ Code.pre m.map.arrow)
    ((functorLocus_holds _).mpr fun T e x y hxy => by
      rw [evalAt_pre, evalAt_pre]
      exact valueAt_monotone _ (m.map.map_rel hxy))
    (fun T e V hV U hU => by
      have hUe : U = comapAt e V ≫ Upper.comap m.map := Upper.ext _ fun S d x => by
        rw [hU, ← Category.assoc d e, evalAt_pre, ← Category.assoc d (comapAt e V),
          Upper.mem_comap, comp_comapAt, mem_comapAt]
      rw [hUe]
      exact m.preserves _ (comapAt_mem e hV))

private theorem valueAt_homPreArrow (m : X' ⟶ X) (F : Γ ⟶ (homObject X Y).carrier)
    (x : Γ ⟶ X'.carrier.carrier) :
    valueAt X' Y (F ≫ homPreArrow m) x = valueAt X Y F (x ≫ m.map.arrow) := by
  rw [homPreArrow, valueAt_homLift, evalAt_pre]

variable (Y) in
/-- Precomposition `OPreΣ(X, Y) → OPreΣ(X', Y)` with a map of observed preorders. -/
def homPre (m : X' ⟶ X) : homObject X Y ⟶ homObject X' Y :=
  OmegaFunctor.ofArrow (homPreArrow m) fun T F G h => (homObject_relates ..).mpr fun U e x => by
    rw [← Category.assoc, valueAt_homPreArrow, ← Category.assoc, valueAt_homPreArrow]
    exact (homObject_relates ..).mp h e _

@[simp] theorem valueAt_homPre (m : X' ⟶ X) (F : Γ ⟶ (homObject X Y).carrier)
    (x : Γ ⟶ X'.carrier.carrier) :
    valueAt X' Y (F ≫ (homPre Y m).arrow) x = valueAt X Y F (x ≫ m.map.arrow) :=
  valueAt_homPreArrow m F x

end Composition

end ObservedPreorder

/-! ## Hom-objects of observed dcpos -/

namespace ObservedDcpo

variable (X Y : ObservedDcpo ρ σ)

/-- `C(X, Y) ↪ Y^X`: Scott codes pulling observations back to observations, in every
context. -/
def homLocus : Subobject (Scott.functionObject X.dcpo Y.dcpo).carrier :=
  pull (Scott.locus X.dcpo Y.dcpo).arrow
    (ObservedPreorder.homLocus (toObservedPreorder.obj X) (toObservedPreorder.obj Y))

/-- The code of a member of the hom-object. -/
abbrev homCode : (homLocus X Y : C) ⟶ FunctionSpace X.dcpo.A Y.dcpo.A :=
  (homLocus X Y).arrow ≫ Scott.functionCode X.dcpo Y.dcpo

/-- The hom-object `C(X, Y)` of effective maps, ordered pointwise (§31.1). -/
abbrev homObject : OmegaCat ρ := pointwise (homCode X Y)

theorem homObject_separated : (homObject X Y).IsSeparated :=
  pointwise_separated (algebra_separated Y.dcpo) _

/-- The value `F(x)` of a family of effective maps. -/
abbrev valueAt (F : Γ ⟶ (homObject X Y).carrier) (x : Γ ⟶ X.dcpo.A.carrier) :
    Γ ⟶ Y.dcpo.A.carrier :=
  evalAt x (F ≫ homCode X Y)

variable {X Y}

/-- The underlying family of Scott maps. -/
abbrev scottFamily (F : Γ ⟶ (homObject X Y).carrier) :
    Γ ⟶ (Scott.functionObject X.dcpo Y.dcpo).carrier :=
  F ≫ (homLocus X Y).arrow

theorem valueAt_eq (F : Γ ⟶ (homObject X Y).carrier) (x : Γ ⟶ X.dcpo.A.carrier) :
    valueAt X Y F x = Scott.valueAt X.dcpo Y.dcpo (scottFamily F) x := by
  simp only [valueAt, Scott.valueAt, Category.assoc]

theorem comp_valueAt (d : Δ ⟶ Γ) (F : Γ ⟶ (homObject X Y).carrier) (x : Γ ⟶ X.dcpo.A.carrier) :
    d ≫ valueAt X Y F x = valueAt X Y (d ≫ F) (d ≫ x) := by
  simp only [valueAt, comp_evalAt, Category.assoc]

theorem homLocus_holds (F : Γ ⟶ (Scott.functionObject X.dcpo Y.dcpo).carrier) :
    (homLocus X Y).Factors F ↔ ∀ ⦃T : C⦄ (e : T ⟶ Γ) (V : T ⟶ (Upper.obj Y.dcpo.A).carrier),
      Y.obs.Factors V → X.obs.Factors
        (lift V (e ≫ F ≫ (Scott.locus X.dcpo Y.dcpo).arrow) ≫ Upper.comapCode _ _) := by
  rw [homLocus, holds_pull, ObservedPreorder.homLocus_holds]

theorem homObject_relates (F G : Γ ⟶ (homObject X Y).carrier) :
    (homObject X Y).relates F G ↔ ∀ ⦃T : C⦄ (e : T ⟶ Γ) (x : T ⟶ X.dcpo.A.carrier),
      Y.dcpo.A.relates (valueAt X Y (e ≫ F) x) (valueAt X Y (e ≫ G) x) := by
  rw [pointwise_relates]
  simp only [valueAt, Category.assoc]

theorem homObject_relates_iff (F G : Γ ⟶ (homObject X Y).carrier) :
    (homObject X Y).relates F G ↔
      (Scott.functionObject X.dcpo Y.dcpo).relates (scottFamily F) (scottFamily G) := by
  rw [homObject_relates, Scott.pointwise_iff]
  simp only [valueAt_eq, scottFamily, Category.assoc]

theorem homObject_ext {F G : Γ ⟶ (homObject X Y).carrier}
    (h : ∀ ⦃T : C⦄ (e : T ⟶ Γ) (x : T ⟶ X.dcpo.A.carrier),
      valueAt X Y (e ≫ F) x = valueAt X Y (e ≫ G) x) : F = G :=
  pointwise_ext fun _ e x => by simpa only [valueAt, Category.assoc] using h e x

/-- The inverse image `x ↦ V(F(x))` of an observation along a member of the hom-object. -/
abbrev comapAt (F : Γ ⟶ (homObject X Y).carrier) (V : Γ ⟶ (Upper.obj Y.dcpo.A).carrier) :
    Γ ⟶ (Upper.obj X.dcpo.A).carrier :=
  lift V (scottFamily F ≫ (Scott.locus X.dcpo Y.dcpo).arrow) ≫ Upper.comapCode _ _

theorem mem_comapAt (F : Γ ⟶ (homObject X Y).carrier) (V : Γ ⟶ (Upper.obj Y.dcpo.A).carrier)
    (x : Γ ⟶ X.dcpo.A.carrier) :
    Upper.Mem X.dcpo.A x (comapAt F V) ↔ Upper.Mem Y.dcpo.A (valueAt X Y F x) V := by
  rw [comapAt, Upper.mem_comapCode, valueAt]
  simp only [Category.assoc]

theorem comp_comapAt (d : Δ ⟶ Γ) (F : Γ ⟶ (homObject X Y).carrier)
    (V : Γ ⟶ (Upper.obj Y.dcpo.A).carrier) : d ≫ comapAt F V = comapAt (d ≫ F) (d ≫ V) := by
  simp only [comapAt, scottFamily, comp_lift_assoc, Category.assoc]

/-- Members of the hom-object pull observations back to observations. -/
theorem comapAt_mem (F : Γ ⟶ (homObject X Y).carrier)
    {V : Γ ⟶ (Upper.obj Y.dcpo.A).carrier} (hV : Y.obs.Factors V) :
    X.obs.Factors (comapAt F V) := by
  have h := (homLocus_holds _).mp (Subobject.factors_comp_arrow F) (𝟙 Γ) V hV
  simpa only [comapAt, scottFamily, Category.id_comp, Category.assoc] using h

/-! ## The observed power -/

variable (Γ) (Y)

private def evalFamily :
    Subobject ((power Γ Y.dcpo.A).carrier ⊗ (Γ ⊗ (Upper.obj Y.dcpo.A).carrier)) :=
  pull (lift (powerAt (snd _ _ ≫ fst _ _) (fst _ _)) (snd _ _ ≫ snd _ _)) (Upper.family Y.dcpo.A)

private theorem evalFamily_holds (f : Δ ⟶ (power Γ Y.dcpo.A).carrier)
    (j : Δ ⟶ Γ ⊗ (Upper.obj Y.dcpo.A).carrier) :
    Family.Holds (evalFamily Γ Y) f j ↔
      Upper.Mem Y.dcpo.A (powerAt (j ≫ fst _ _) f) (j ≫ snd _ _) := by
  simp only [Family.Holds, evalFamily, holds_pull, comp_lift, comp_powerAt, lift_fst,
    lift_snd_assoc]

private theorem evalFamily_upper : Upper.IsUpper (power Γ Y.dcpo.A) (evalFamily Γ Y) := by
  intro T j f g hfg hf
  rw [evalFamily_holds] at hf ⊢
  have hv := (power_relates ..).mp hfg (𝟙 T) (j ≫ fst _ _)
  simp only [Category.id_comp] at hv
  exact Upper.upper _ hv hf

/-- `(γ, V) ↦ {f | V(f(γ))}`, inverse image along evaluation at `γ`. -/
def evalPred : Γ ⊗ (Upper.obj Y.dcpo.A).carrier ⟶ (Upper.obj (power Γ Y.dcpo.A)).carrier :=
  Upper.encode (power Γ Y.dcpo.A) (evalFamily Γ Y) (evalFamily_upper Γ Y)

variable {Γ Y}

@[simp] theorem mem_evalPred (f : Δ ⟶ (power Γ Y.dcpo.A).carrier) (γ : Δ ⟶ Γ)
    (V : Δ ⟶ (Upper.obj Y.dcpo.A).carrier) :
    Upper.Mem (power Γ Y.dcpo.A) f (lift γ V ≫ evalPred Γ Y) ↔
      Upper.Mem Y.dcpo.A (powerAt γ f) V := by
  rw [evalPred, Upper.mem_encode, evalFamily_holds, lift_fst, lift_snd]

/-- Evaluation at an argument preserves Scott openness: suprema in the power are pointwise. -/
theorem isScott_evalPred {γ : Δ ⟶ Γ} {V : Δ ⟶ (Upper.obj Y.dcpo.A).carrier}
    (hV : Upper.IsScott Y.dcpo V) :
    Upper.IsScott (powerDcpo Γ Y.dcpo) (lift γ V ≫ evalPred Γ Y) := by
  have hO := (Upper.isScott_iff_isOpen Y.dcpo V).mp hV
  apply (Upper.isScott_iff_isOpen _ _).mpr
  refine ⟨fun T j f g hfg hf => ?_, fun {T} j I hI => ?_⟩
  · rw [Family.holds_changeParam] at hf ⊢
    exact Upper.upper _ hfg hf
  · rw [Family.holds_changeParam, ← Category.assoc, comp_lift] at hI
    have hI1 := (mem_evalPred _ _ _).mp hI
    rw [powerAt_sup, powerSupValue] at hI1
    have hI' : Family.Holds (Family.changeParam (Upper.family Y.dcpo.A) V)
        ((lift I (j ≫ γ) ≫ Scott.sliceIdeal (power Γ Y.dcpo.A) Γ ≫
          (extend (powerEvaluation Γ Y.dcpo ≫ yoneda Y.dcpo.A)).arrow) ≫ Y.dcpo.a.arrow) j := by
      rw [Family.holds_changeParam]
      simpa only [Category.assoc] using hI1
    refine (hO.inaccessible j _ hI').bind fun U d ⟨y, hy, hyV⟩ => ?_
    simp only [← Category.assoc] at hy
    rw [mem_extend] at hy
    refine hy.map fun U' d' ⟨p, hp, hyp⟩ => ?_
    rw [← Category.assoc, Scott.mem_sliceIdeal] at hp
    simp only [comp_lift, lift_fst] at hp
    have h2 : p ≫ snd _ _ = d' ≫ d ≫ j ≫ γ :=
      hp.2.trans (lift_snd _ _)
    rw [OmegaFunctor.arrow_comp, ← Category.assoc, mem_yoneda, powerEvaluation_arrow,
      comp_powerAt] at hyp
    refine ⟨p ≫ fst _ _, by rw [Category.assoc]; exact hp.1, ?_⟩
    rw [Family.holds_changeParam, ← Category.assoc, comp_lift]
    apply (mem_evalPred _ _ _).mpr
    rw [Family.holds_changeParam] at hyV
    have hyV' := Upper.upper _ hyp (Family.reindex d' hyV)
    rw [h2] at hyV'
    simpa only [Category.assoc] using hyV'

variable (Γ Y)

/-- The evaluations `{f | V(f(γ))}` with `γ ∈ Γ` and `V ∈ O_Y`. -/
def evalPreds : Subobject (Upper.obj (powerDcpo Γ Y.dcpo).A).carrier :=
  (Subobject.«exists» (lift (fst _ _) (snd _ _ ≫ Y.obs.arrow) ≫ evalPred Γ Y)).obj ⊤

variable {Γ Y}

theorem evalPred_mem_evalPreds (γ : T ⟶ Γ) {V : T ⟶ (Upper.obj Y.dcpo.A).carrier}
    (hV : Y.obs.Factors V) : (evalPreds Γ Y).Factors (lift γ V ≫ evalPred Γ Y) :=
  (holds_exists ..).mpr (Locally.here ⟨lift γ (Y.obs.factorThru V hV), by
    simp only [Category.id_comp, comp_lift_assoc, lift_fst, lift_snd_assoc,
      Subobject.factorThru_arrow], holds_top _⟩)

theorem evalPreds_isScott ⦃T : C⦄ (U : T ⟶ (Upper.obj (powerDcpo Γ Y.dcpo).A).carrier)
    (hU : (evalPreds Γ Y).Factors U) : Upper.IsScott (powerDcpo Γ Y.dcpo) U := by
  obtain ⟨_, e, _, a, ha, -⟩ := (holds_exists ..).mp hU
  apply Upper.IsScott.of_cover e
  rw [← ha, comp_lift_assoc]
  exact isScott_evalPred (Y.scott _ (by
    rw [← Category.assoc]
    exact Subobject.factors_comp_arrow _))

variable (Γ Y)

/-- The power `Y^Γ` of an observed dcpo: the power dcpo with the observation structure
generated by the evaluations `f ↦ V(f(γ))`, `V ∈ O_Y`. -/
abbrev powerObs : ObservedDcpo ρ σ :=
  ofGenerators (powerDcpo Γ Y.dcpo) (evalPreds Γ Y) evalPreds_isScott

variable {Γ Y}

theorem evalPred_mem (γ : T ⟶ Γ) {V : T ⟶ (Upper.obj Y.dcpo.A).carrier}
    (hV : Y.obs.Factors V) : (powerObs Γ Y).obs.Factors (lift γ V ≫ evalPred Γ Y) :=
  generator_mem (evalPred_mem_evalPreds γ hV)

/-! ## Families of effective maps are effective maps into the power -/

/-- `{f | V(f(γ))} ∘ h` is `x ↦ V(F(γ)(x))` for the family `F` of codes of `h`. -/
theorem evalPred_comap (h : X.dcpo ⟶ powerDcpo Γ Y.dcpo) (γ : T ⟶ Γ)
    (V : T ⟶ (Upper.obj Y.dcpo.A).carrier) :
    (lift γ V ≫ evalPred Γ Y) ≫ Upper.comap h.f =
      lift V (γ ≫ Scott.ofPower h ≫ (Scott.locus X.dcpo Y.dcpo).arrow) ≫
        Upper.comapCode _ _ := by
  apply Upper.ext
  intro S d x
  rw [← Category.assoc d, Upper.mem_comap, comp_lift_assoc, mem_evalPred, Upper.comp_comapCode,
    Upper.mem_comapCode]
  have hv := Scott.valueAt_ofPower h (d ≫ γ) x
  simp only [Scott.valueAt, Scott.functionCode, Category.assoc] at hv
  simp only [Category.assoc, hv]

/-- A family of effective maps `X → Y` over `Γ` is an effective map `X → Y^Γ`. -/
def toPowerHom (F : Γ ⟶ (homObject X Y).carrier) : X ⟶ powerObs Γ Y :=
  homOfGenerators X (Scott.toPower (scottFamily F)) fun T U hU => by
    obtain ⟨_, e, _, a, ha, -⟩ := (holds_exists ..).mp hU
    apply holds_of_cover e
    rw [← Category.assoc, ← ha, comp_lift_assoc, evalPred_comap, Scott.ofPower_toPower]
    exact (homLocus_holds _).mp (Subobject.factors_comp_arrow F) _ _
      (by rw [← Category.assoc]; exact Subobject.factors_comp_arrow _)

/-- An effective map `X → Y^Γ` is a family of effective maps over `Γ`. -/
def ofPowerHom (h : X ⟶ powerObs Γ Y) : Γ ⟶ (homObject X Y).carrier :=
  (homLocus X Y).factorThru (Scott.ofPower h.map) ((homLocus_holds _).mpr fun T e V hV => by
    rw [← evalPred_comap]
    exact h.preserves _ (evalPred_mem e hV))

theorem scottFamily_ofPowerHom (h : X ⟶ powerObs Γ Y) :
    scottFamily (ofPowerHom h) = Scott.ofPower h.map :=
  Subobject.factorThru_arrow _ _ _

theorem valueAt_ofPowerHom (h : X ⟶ powerObs Γ Y) (γ : Δ ⟶ Γ) (x : Δ ⟶ X.dcpo.A.carrier) :
    valueAt X Y (γ ≫ ofPowerHom h) x = powerAt γ (x ≫ h.map.f.arrow) := by
  rw [valueAt_eq, scottFamily, Category.assoc, ← scottFamily, scottFamily_ofPowerHom,
    Scott.valueAt_ofPower]

theorem powerAt_toPowerHom (F : Γ ⟶ (homObject X Y).carrier) (γ : Δ ⟶ Γ)
    (x : Δ ⟶ X.dcpo.A.carrier) :
    powerAt γ (x ≫ (toPowerHom F).map.f.arrow) = valueAt X Y (γ ≫ F) x := by
  change powerAt γ (x ≫ (Scott.toPower (scottFamily F)).f.arrow) = _
  rw [Scott.powerAt_toPower, valueAt_eq]
  simp only [scottFamily, Category.assoc]

@[simp] theorem toPowerHom_ofPowerHom (h : X ⟶ powerObs Γ Y) : toPowerHom (ofPowerHom h) = h :=
  hom_ext (by
    change (Scott.toPower (scottFamily (ofPowerHom h))).f = h.map.f
    rw [scottFamily_ofPowerHom, Scott.toPower_ofPower])

@[simp] theorem ofPowerHom_toPowerHom (F : Γ ⟶ (homObject X Y).carrier) :
    ofPowerHom (toPowerHom F) = F := by
  apply (cancel_mono (homLocus X Y).arrow).mp
  change scottFamily (ofPowerHom (toPowerHom F)) = scottFamily F
  rw [scottFamily_ofPowerHom]
  exact Scott.ofPower_toPower _

variable (Γ X Y) in
/-- Families of effective maps over `Γ` are effective maps into the power `Y^Γ`. -/
def powerHomEquiv : (Γ ⟶ (homObject X Y).carrier) ≃ (X ⟶ powerObs Γ Y) where
  toFun := toPowerHom
  invFun := ofPowerHom
  left_inv := ofPowerHom_toPowerHom
  right_inv := toPowerHom_ofPowerHom

/-- The correspondence preserves and reflects the pointwise order. -/
theorem toPowerHom_le_iff (F G : Γ ⟶ (homObject X Y).carrier) :
    toPowerHom F ≤ toPowerHom G ↔ (homObject X Y).relates F G := by
  rw [homObject_relates_iff, ← Scott.toPower_le_iff]
  exact Iff.rfl

/-! ### Composition with effective maps -/

section Composition

variable {X' Y' : ObservedDcpo ρ σ}

theorem evalPred_comap_powerMap (k : Y ⟶ Y') (γ : T ⟶ Γ) (V : T ⟶ (Upper.obj Y'.dcpo.A).carrier) :
    (lift γ V ≫ evalPred Γ Y') ≫ Upper.comap (powerMap Γ k.map).f =
      lift γ (V ≫ Upper.comap k.map.f) ≫ evalPred Γ Y := by
  apply Upper.ext
  intro S d f
  rw [← Category.assoc d, Upper.mem_comap, comp_lift_assoc, mem_evalPred, comp_lift_assoc,
    mem_evalPred, powerMap_arrow, powerAt_post, ← Category.assoc d, Upper.mem_comap]

variable (Γ) in
/-- The power `Y^Γ → Y'^Γ` of an effective map, `f ↦ k ∘ f`. -/
def powerObsMap (k : Y ⟶ Y') : powerObs Γ Y ⟶ powerObs Γ Y' :=
  homOfGenerators (powerObs Γ Y) (powerMap Γ k.map) fun T U hU => by
    obtain ⟨_, e, _, a, ha, -⟩ := (holds_exists ..).mp hU
    apply holds_of_cover e
    rw [← Category.assoc, ← ha, comp_lift_assoc, evalPred_comap_powerMap]
    exact evalPred_mem _ (k.preserves _ (by
      rw [← Category.assoc]
      exact Subobject.factors_comp_arrow _))

private def homPostArrow (k : Y ⟶ Y') : (homObject X Y).carrier ⟶ (homObject X Y').carrier :=
  ofPowerHom (toPowerHom (𝟙 (homObject X Y).carrier) ≫ powerObsMap _ k)

private theorem valueAt_homPostArrow (k : Y ⟶ Y') (F : Γ ⟶ (homObject X Y).carrier)
    (x : Γ ⟶ X.dcpo.A.carrier) :
    valueAt X Y' (F ≫ homPostArrow k) x = valueAt X Y F x ≫ k.map.f.arrow := by
  rw [homPostArrow, valueAt_ofPowerHom]
  change powerAt F (x ≫ (toPowerHom (𝟙 _)).map.f.arrow ≫ Code.post k.map.f.arrow) = _
  rw [← Category.assoc, powerAt_post, powerAt_toPowerHom, Category.comp_id]

variable (X) in
/-- Postcomposition `C(X, Y) → C(X, Y')` with an effective map. -/
def homPost (k : Y ⟶ Y') : homObject X Y ⟶ homObject X Y' :=
  OmegaFunctor.ofArrow (homPostArrow k) fun T F G h => (homObject_relates ..).mpr fun U e x => by
    rw [← Category.assoc, valueAt_homPostArrow, ← Category.assoc, valueAt_homPostArrow]
    exact k.map.f.map_rel ((homObject_relates ..).mp h e x)

@[simp] theorem valueAt_homPost (k : Y ⟶ Y') (F : Γ ⟶ (homObject X Y).carrier)
    (x : Γ ⟶ X.dcpo.A.carrier) :
    valueAt X Y' (F ≫ (homPost X k).arrow) x = valueAt X Y F x ≫ k.map.f.arrow :=
  valueAt_homPostArrow k F x

private def homPreArrow (m : X' ⟶ X) : (homObject X Y).carrier ⟶ (homObject X' Y).carrier :=
  ofPowerHom (m ≫ toPowerHom (𝟙 (homObject X Y).carrier))

private theorem valueAt_homPreArrow (m : X' ⟶ X) (F : Γ ⟶ (homObject X Y).carrier)
    (x : Γ ⟶ X'.dcpo.A.carrier) :
    valueAt X' Y (F ≫ homPreArrow m) x = valueAt X Y F (x ≫ m.map.f.arrow) := by
  rw [homPreArrow, valueAt_ofPowerHom]
  change powerAt F (x ≫ m.map.f.arrow ≫ (toPowerHom (𝟙 _)).map.f.arrow) = _
  rw [← Category.assoc, powerAt_toPowerHom, Category.comp_id]

variable (Y) in
/-- Precomposition `C(X, Y) → C(X', Y)` with an effective map. -/
def homPre (m : X' ⟶ X) : homObject X Y ⟶ homObject X' Y :=
  OmegaFunctor.ofArrow (homPreArrow m) fun T F G h => (homObject_relates ..).mpr fun U e x => by
    rw [← Category.assoc, valueAt_homPreArrow, ← Category.assoc, valueAt_homPreArrow]
    exact (homObject_relates ..).mp h e _

@[simp] theorem valueAt_homPre (m : X' ⟶ X) (F : Γ ⟶ (homObject X Y).carrier)
    (x : Γ ⟶ X'.dcpo.A.carrier) :
    valueAt X' Y (F ≫ (homPre Y m).arrow) x = valueAt X Y F (x ≫ m.map.f.arrow) :=
  valueAt_homPreArrow m F x

end Composition

end ObservedDcpo

/-! ## Families of maps of observed preorders into a power -/

namespace ObservedPreorder

variable {X : ObservedPreorder ρ σ} {Y : ObservedDcpo ρ σ}

/-- `{f | V(f(γ))}` pulled back along the transpose of `G` is `x ↦ V(G(γ)(x))`. -/
theorem evalPred_comap_transpose
    (G : Γ ⟶ (homObject X (ObservedDcpo.toObservedPreorder.obj Y)).carrier) (γ : T ⟶ Γ)
    (V : T ⟶ (Upper.obj Y.dcpo.A).carrier) :
    (lift γ V ≫ ObservedDcpo.evalPred Γ Y) ≫ Upper.comap (transposeMap _ (homCode_monotone G)) =
      comapAt (γ ≫ G) V := by
  apply Upper.ext
  intro S d x
  rw [← Category.assoc d, Upper.mem_comap, comp_lift_assoc, ObservedDcpo.mem_evalPred,
    transposeMap_arrow, powerAt_transpose, comp_comapAt, mem_comapAt]
  simp only [valueAt, Category.assoc]

/-- A family of maps of observed preorders `X → Y` over `Γ` is a map `X → Y^Γ`. -/
def toPowerHom (G : Γ ⟶ (homObject X (ObservedDcpo.toObservedPreorder.obj Y)).carrier) :
    X ⟶ ObservedDcpo.toObservedPreorder.obj (ObservedDcpo.powerObs Γ Y) :=
  homOfGenerators X (ObservedDcpo.evalPreds Γ Y) (transposeMap _ (homCode_monotone G))
    fun T U hU => by
      obtain ⟨_, e, _, a, ha, -⟩ := (holds_exists ..).mp hU
      apply holds_of_cover e
      rw [← Category.assoc, ← ha, comp_lift_assoc, evalPred_comap_transpose]
      exact comapAt_mem _ (by
        rw [← Category.assoc]
        exact Subobject.factors_comp_arrow _)

theorem powerAt_toPowerHom
    (G : Γ ⟶ (homObject X (ObservedDcpo.toObservedPreorder.obj Y)).carrier) (γ : Δ ⟶ Γ)
    (x : Δ ⟶ X.carrier.carrier) :
    powerAt γ (x ≫ (toPowerHom G).map.arrow) = valueAt _ _ (γ ≫ G) x := by
  change powerAt γ (x ≫ transpose (G ≫ homCode _ _)) = _
  rw [powerAt_transpose, valueAt, Category.assoc]

/-- A map of observed preorders `X → Y^Γ` is a family of maps of observed preorders over
`Γ`. -/
def ofPowerHom (h : X ⟶ ObservedDcpo.toObservedPreorder.obj (ObservedDcpo.powerObs Γ Y)) :
    Γ ⟶ (homObject X (ObservedDcpo.toObservedPreorder.obj Y)).carrier :=
  homLift (untranspose h.map.arrow) (untranspose_monotone h.map) fun T e V hV U hU => by
    have key : U = (lift e V ≫ ObservedDcpo.evalPred Γ Y) ≫ Upper.comap h.map := by
      apply Upper.ext
      intro S d x
      rw [hU, ← Category.assoc d e, evalAt_untranspose, ← Category.assoc d, Upper.mem_comap,
        comp_lift_assoc, ObservedDcpo.mem_evalPred]
    rw [key]
    exact h.preserves _ (ObservedDcpo.evalPred_mem e hV)

theorem valueAt_ofPowerHom
    (h : X ⟶ ObservedDcpo.toObservedPreorder.obj (ObservedDcpo.powerObs Γ Y)) (γ : Δ ⟶ Γ)
    (x : Δ ⟶ X.carrier.carrier) :
    valueAt _ _ (γ ≫ ofPowerHom h) x = powerAt γ (x ≫ h.map.arrow) := by
  rw [ofPowerHom, valueAt_homLift, evalAt_untranspose]

@[simp] theorem toPowerHom_ofPowerHom
    (h : X ⟶ ObservedDcpo.toObservedPreorder.obj (ObservedDcpo.powerObs Γ Y)) :
    toPowerHom (ofPowerHom h) = h :=
  hom_ext (OmegaFunctor.ext (by
    change transpose (ofPowerHom h ≫ homCode _ _) = h.map.arrow
    rw [ofPowerHom, homLift_code, transpose_untranspose]))

@[simp] theorem ofPowerHom_toPowerHom
    (G : Γ ⟶ (homObject X (ObservedDcpo.toObservedPreorder.obj Y)).carrier) :
    ofPowerHom (toPowerHom G) = G :=
  homObject_ext fun _ e x => by rw [valueAt_ofPowerHom, powerAt_toPowerHom]

variable (Γ X Y) in
/-- Families of maps of observed preorders over `Γ` are maps into the power `Y^Γ`. -/
def powerHomEquiv : (Γ ⟶ (homObject X (ObservedDcpo.toObservedPreorder.obj Y)).carrier) ≃
    (X ⟶ ObservedDcpo.toObservedPreorder.obj (ObservedDcpo.powerObs Γ Y)) where
  toFun := toPowerHom
  invFun := ofPowerHom
  left_inv := ofPowerHom_toPowerHom
  right_inv := toPowerHom_ofPowerHom

/-- The correspondence preserves and reflects the pointwise order. -/
theorem toPowerHom_le_iff
    (F G : Γ ⟶ (homObject X (ObservedDcpo.toObservedPreorder.obj Y)).carrier) :
    toPowerHom F ≤ toPowerHom G ↔ (homObject X _).relates F G := by
  rw [homObject_relates]
  refine (transposeMap_le_iff (homCode_monotone F) (homCode_monotone G)).trans ?_
  simp only [valueAt, Category.assoc]

end ObservedPreorder

/-! ## Monotone maps between Ω-categories -/

namespace OmegaCat

variable {P P' Q Q' : OmegaCat ρ}

/-- The value `F(x)` of a family of monotone maps. -/
abbrev functorValue (F : Γ ⟶ (functorObject P Q).carrier) (x : Γ ⟶ P.carrier) : Γ ⟶ Q.carrier :=
  evalAt x (F ≫ (functorLocus P Q).arrow)

theorem functorObject_relates (F G : Γ ⟶ (functorObject P Q).carrier) :
    (functorObject P Q).relates F G ↔ ∀ ⦃T : C⦄ (e : T ⟶ Γ) (x : T ⟶ P.carrier),
      Q.relates (functorValue (e ≫ F) x) (functorValue (e ≫ G) x) := by
  rw [pointwise_relates]
  simp only [functorValue, Category.assoc]

theorem comp_functorValue (d : Δ ⟶ Γ) (F : Γ ⟶ (functorObject P Q).carrier)
    (x : Γ ⟶ P.carrier) : d ≫ functorValue F x = functorValue (d ≫ F) (d ≫ x) := by
  simp only [functorValue, comp_evalAt, Category.assoc]

theorem functorObject_ext {F G : Γ ⟶ (functorObject P Q).carrier}
    (h : ∀ ⦃T : C⦄ (e : T ⟶ Γ) (x : T ⟶ P.carrier),
      functorValue (e ≫ F) x = functorValue (e ≫ G) x) : F = G :=
  pointwise_ext fun _ e x => by simpa only [functorValue, Category.assoc] using h e x

theorem functorValue_monotone (F : Γ ⟶ (functorObject P Q).carrier) {x y : Γ ⟶ P.carrier}
    (h : P.relates x y) : Q.relates (functorValue F x) (functorValue F y) := by
  simpa only [Category.id_comp] using (functorLocus_holds _).mp
    (Subobject.factors_comp_arrow F) (𝟙 Γ) x y h

private def functorPostArrow (k : Q ⟶ Q') :
    (functorObject P Q).carrier ⟶ (functorObject P Q').carrier :=
  (functorLocus P Q').factorThru ((functorLocus P Q).arrow ≫ Code.post k.arrow)
    ((functorLocus_holds _).mpr fun T e x y hxy => by
      rw [← Category.assoc, evalAt_post, evalAt_post]
      exact k.map_rel (functorValue_monotone _ hxy))

private theorem functorValue_postArrow (k : Q ⟶ Q') (F : Γ ⟶ (functorObject P Q).carrier)
    (x : Γ ⟶ P.carrier) : functorValue (F ≫ functorPostArrow k) x = functorValue F x ≫ k.arrow := by
  rw [functorValue, Category.assoc, functorPostArrow, Subobject.factorThru_arrow,
    ← Category.assoc, evalAt_post]

variable (P) in
/-- Postcomposition `Q^P → Q'^P` with a monotone map. -/
def functorPost (k : Q ⟶ Q') : functorObject P Q ⟶ functorObject P Q' :=
  OmegaFunctor.ofArrow (functorPostArrow k) fun T F G h =>
    (functorObject_relates ..).mpr fun U e x => by
      rw [← Category.assoc, functorValue_postArrow, ← Category.assoc, functorValue_postArrow]
      exact k.map_rel ((functorObject_relates ..).mp h e x)

@[simp] theorem functorValue_post (k : Q ⟶ Q') (F : Γ ⟶ (functorObject P Q).carrier)
    (x : Γ ⟶ P.carrier) :
    functorValue (F ≫ (functorPost P k).arrow) x = functorValue F x ≫ k.arrow :=
  functorValue_postArrow k F x

private def functorPreArrow (m : P' ⟶ P) :
    (functorObject P Q).carrier ⟶ (functorObject P' Q).carrier :=
  (functorLocus P' Q).factorThru ((functorLocus P Q).arrow ≫ Code.pre m.arrow)
    ((functorLocus_holds _).mpr fun T e x y hxy => by
      rw [← Category.assoc, evalAt_pre, evalAt_pre]
      exact functorValue_monotone _ (m.map_rel hxy))

private theorem functorValue_preArrow (m : P' ⟶ P) (F : Γ ⟶ (functorObject P Q).carrier)
    (x : Γ ⟶ P'.carrier) :
    functorValue (F ≫ functorPreArrow m) x = functorValue F (x ≫ m.arrow) := by
  rw [functorValue, Category.assoc, functorPreArrow, Subobject.factorThru_arrow,
    ← Category.assoc, evalAt_pre]

variable (Q) in
/-- Precomposition `Q^P → Q^{P'}` with a monotone map. -/
def functorPre (m : P' ⟶ P) : functorObject P Q ⟶ functorObject P' Q :=
  OmegaFunctor.ofArrow (functorPreArrow m) fun T F G h =>
    (functorObject_relates ..).mpr fun U e x => by
      rw [← Category.assoc, functorValue_preArrow, ← Category.assoc, functorValue_preArrow]
      exact (functorObject_relates ..).mp h e _

@[simp] theorem functorValue_pre (m : P' ⟶ P) (F : Γ ⟶ (functorObject P Q).carrier)
    (x : Γ ⟶ P'.carrier) :
    functorValue (F ≫ (functorPre Q m).arrow) x = functorValue F (x ≫ m.arrow) :=
  functorValue_preArrow m F x

end OmegaCat

/-! ## Isomorphisms of Ω-categories from generalized elements -/

namespace OmegaCat

/-- A map of Ω-categories out of a separated one, with a section on the generic element,
that reflects the order is an isomorphism. -/
def isoOfSection {P Q : OmegaCat ρ} (f : P ⟶ Q) (sep : P.IsSeparated)
    (g : Q.carrier ⟶ P.carrier) (hg : g ≫ f.arrow = 𝟙 Q.carrier)
    (hr : ∀ ⦃T : C⦄ (x y : T ⟶ P.carrier),
      Q.relates (x ≫ f.arrow) (y ≫ f.arrow) → P.relates x y) : P ≅ Q where
  hom := f
  inv := OmegaFunctor.ofArrow g fun _ a b hab => hr _ _ (by
    simpa only [Category.assoc, hg, Category.comp_id] using hab)
  hom_inv_id := by
    apply OmegaFunctor.ext
    change f.arrow ≫ g = 𝟙 P.carrier
    have he : (f.arrow ≫ g) ≫ f.arrow = 𝟙 P.carrier ≫ f.arrow := by
      rw [Category.assoc, hg, Category.comp_id, Category.id_comp]
    apply sep
    · exact hr _ _ (by rw [he]; exact Q.refl _)
    · exact hr _ _ (by rw [he]; exact Q.refl _)
  inv_hom_id := OmegaFunctor.ext hg

omit [MonoidalClosed C] in
@[simp] theorem isoOfSection_hom {P Q : OmegaCat ρ} (f : P ⟶ Q) (sep : P.IsSeparated)
    (g : Q.carrier ⟶ P.carrier) (hg) (hr) : (isoOfSection f sep g hg hr).hom = f := rfl

end OmegaCat

end EffectiveDomainTheory
