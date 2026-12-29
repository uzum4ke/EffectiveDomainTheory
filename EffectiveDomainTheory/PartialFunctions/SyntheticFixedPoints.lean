import EffectiveDomainTheory.PartialFunctions.SyntheticContinuity

/-!
# The fixed-point theorem for countably generated ω-cppos (Theorem 35.5, first half)

Let the model principles of §35.2 hold and let `D` be a countably generated ω-cppo.

* **The sequences of `D` are enumerated by `N`** (`ModelPrinciples.exists_sequence_enumeration`).
  An index `i` names a `Σ`-subset of `N × N`, by the Enumeration axiom. Its member `(n, m)`
  proposes the `m`-th basic element for the `n`-th value. The upward run of the proposals for `n`
  has a supremum `E(i, n)`, whatever `i` is. Conversely, Countable Choice gives for a sequence
  `g : N → D` a family `c(k, n)` of basic elements, increasing in `k`, with `g(n) = ⋁ₖ c(k, n)`. The
  set of pairs `(n, m)` such that the `m`-th basic element is some `c(k, n)` is in `Σ`, so it has
  an index `i`, and then `E(i, n) = g(n)`.
* **Theorem 35.5, fixed points** (`ModelPrinciples.hasFixedPoints`): `D` has the internal
  fixed-point property, by Lawvere's theorem for `N ↠ Dᴺ`.
* **Theorem 35.5, relations** (`ModelPrinciples.relational_hasFixedPoints`): every total relation
  on `D`, with parameters, has a fixed point. Countable Choice gives `f` with `R(E(n, n), f(n))`,
  and an index `i` of `f` gives `E(i, i) = f(i)`.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace EffectiveDomainTheory

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open EffectiveTopos.Partiality IndexedLogic InternalLogic FunctionValue

variable {C : Type u} [Category.{v} C] [Regular C] [CartesianMonoidalCategory C]
variable [MonoidalClosed C] {Ω : C} {ρ : SubobjectRepresentableBy Ω} {σ : Subobject Ω}
variable {S T W X Y Z Γ Δ : C}

open NumeralObject

/-- Decidable equality of pairs. -/
theorem isDecidable_graph_tensor (hX : Truth.IsDecidable ρ (graph (𝟙 X)))
    (hY : Truth.IsDecidable ρ (graph (𝟙 Y))) : Truth.IsDecidable ρ (graph (𝟙 (X ⊗ Y))) :=
  isDecidable_graph_iff.mpr (FinitePower.decidable_eq_tensor (isDecidable_graph_iff.mp hX)
    (isDecidable_graph_iff.mp hY))

omit [CartesianMonoidalCategory C] [MonoidalClosed C] in
/-- An arrow with a section is a regular epimorphism. -/
theorem isRegularEpi_of_section {f : X ⟶ Y} (s : Y ⟶ X) (h : s ≫ f = 𝟙 Y) : IsRegularEpi f :=
  (isRegularEpi_iff_locally f).mpr fun _ y => Locally.here ⟨y ≫ s, by
    rw [Category.assoc, h, Category.comp_id, Category.id_comp]⟩

namespace ModelPrinciples

variable [HasFiniteCoproducts C] {𝒩 : NumeralObject C} {D : OmegaCat ρ}
variable (hM : ModelPrinciples ρ σ 𝒩)

/-- The least element belongs to every countable base: it is the first term of a sequence of basic
elements with supremum `⊥`. -/
theorem bot_mem_base {B : Subobject D.carrier} (sep : D.IsSeparated) (hB : 𝒩.IsCountableBase D B)
    {b : 𝟙_ C ⟶ D.carrier} (hb : ∀ ⦃T : C⦄ (x : T ⟶ D.carrier), D.relates (toUnit T ≫ b) x) :
    B.Factors b := by
  obtain ⟨S, e, he, c, hc, hs⟩ := hB.generates b
  refine holds_of_cover e ((factors_iff_arrow ..).mpr ⟨lift (𝒩.zeroAt S) (𝟙 S) ≫ c, ?_⟩)
  obtain rfl : e = toUnit S := toUnit_unique _ _
  refine sep ?_ (hb _)
  have k := hs.le (𝒩.zeroAt S) (𝟙 S)
  simpa only [Category.assoc, Category.id_comp] using k

include hM

/-- **An enumeration of the sequences of `D`.** In a context `A` which covers the terminal object
there is `E : (N × N) × A → D` such that every sequence `g : N → D` in a context over `A` is
locally `n ↦ E(i, n)` for some index `i`. -/
theorem exists_sequence_enumeration (hD : 𝒩.IsCountablyGenerated D) :
    ∃ (A : C) (_ : IsRegularEpi (toUnit A)) (E : (𝒩.N ⊗ 𝒩.N) ⊗ A ⟶ D.carrier),
      ∀ ⦃T : C⦄ (a : T ⟶ A) (g : 𝒩.N ⊗ T ⟶ D.carrier),
        Locally T (fun S d => ∃ i : S ⟶ 𝒩.N, ∀ ⦃V : C⦄ (n : V ⟶ 𝒩.N) (s : V ⟶ S),
          lift (lift (s ≫ i) n) (s ≫ d ≫ a) ≫ E = lift n (s ≫ d) ≫ g) := by
  obtain ⟨B, hB⟩ := hD.base
  obtain ⟨bot, hbot⟩ := hD.pointed
  have hbB := bot_mem_base hD.cpo.separated hB hbot
  let b₀ : 𝟙_ C ⟶ (B : C) := B.factorThru bot hbB
  have hb₀ : b₀ ≫ B.arrow = bot := B.factorThru_arrow _ _
  let Q : OmegaCat ρ := D.induced B.arrow
  let f : Q ⟶ D := D.inductionMap B.arrow
  have hf : f.arrow = B.arrow := rfl
  have hQr : ∀ {T : C} (x y : T ⟶ (B : C)), Q.relates x y ↔
      D.relates (x ≫ B.arrow) (y ≫ B.arrow) := fun x y => OmegaCat.induced_relates D B.arrow x y
  have hBeq : Truth.IsDecidable ρ (graph (𝟙 (B : C))) :=
    isDecidable_graph_of_order (P := Q) (OmegaCat.induced_separated hD.cpo.separated B.arrow)
      hB.decidable
  -- the basic elements are enumerated, over a cover `A₁` of the terminal object
  obtain ⟨A₁, hA₁, val, hval⟩ := hB.countable.exists_enumeration b₀
  -- indices for the `Σ`-subsets of `N × N`
  have hwalk : IsRegularEpi 𝒩.walk := 𝒩.isRegularEpi_walk ρ
  have hpair : Truth.IsDecidable ρ (graph (𝟙 (𝒩.N ⊗ 𝒩.N))) := 𝒩.isDecidable_eqPair
  have hN : Truth.IsDecidable ρ (graph (𝟙 𝒩.N)) := FiniteGraph.isDecidable_eqN 𝒩
  obtain ⟨U, hU, hUi⟩ := hM.exists_universal_of_cover 𝒩.walk hpair
  -- one decidable family of sequences for `U`, over a cover `A₂` of the terminal object
  let X₃ : C := (𝒩.N ⊗ 𝒩.N) ⊗ 𝒩.N
  let ν₃ : 𝒩.N ⟶ X₃ := 𝒩.walk ≫ 𝒩.walk ▷ 𝒩.N
  have hν₃ : IsRegularEpi ν₃ := isRegularEpi_of_section (𝒩.pair ρ ▷ 𝒩.N ≫ 𝒩.pair ρ) (by
    simp only [ν₃, Category.assoc, pair_walk_assoc]
    rw [← comp_whiskerRight, pair_walk, id_whiskerRight])
  obtain ⟨A₂, q₂, hq₂, D₂, hD₂, hUD⟩ := hM.exists_decidable_family_of_cover ν₃
    (isDecidable_graph_tensor hpair hN) (P := pull (fst X₃ (𝟙_ C)) U)
    (admissible_pullback ρ σ _ hU)
  have hUD' : ∀ {T : C} (x : T ⟶ X₃) (s : T ⟶ A₂), U.Factors x ↔
      Locally T (fun V d => ∃ k : V ⟶ 𝒩.N, D₂.Factors (lift k (d ≫ lift x s))) := by
    intro T x s
    rw [← holds_existsOn, ← hUD, holds_pull, holds_pull, lift_whiskerLeft, lift_fst]
  -- the stages and proposals
  let Z : C := (𝒩.N ⊗ 𝒩.N) ⊗ (A₁ ⊗ A₂)
  let act : Subobject (𝒩.N ⊗ Z) := pull (lift (fst _ _ ≫ 𝒩.walk ≫ snd _ _)
    (lift (lift (lift (snd _ _ ≫ fst _ _ ≫ snd _ _) (fst _ _ ≫ 𝒩.walk ≫ fst _ _))
      (snd _ _ ≫ fst _ _ ≫ fst _ _)) (snd _ _ ≫ snd _ _ ≫ snd _ _))) D₂
  let u : 𝒩.N ⊗ Z ⟶ (B : C) :=
    lift (fst _ _ ≫ 𝒩.walk ≫ fst _ _) (snd _ _ ≫ snd _ _ ≫ fst _ _) ≫ val
  have hactd : Truth.IsDecidable ρ act := hD₂.pull _
  have hact : ∀ {T : C} (j i n : T ⟶ 𝒩.N) (a : T ⟶ A₁ ⊗ A₂),
      act.Factors (lift j (lift (lift i n) a)) ↔ D₂.Factors (lift (j ≫ 𝒩.walk ≫ snd _ _)
        (lift (lift (lift n (j ≫ 𝒩.walk ≫ fst _ _)) i) (a ≫ snd _ _))) := by
    intro T j i n a
    simp only [act, holds_pull, comp_lift, lift_fst_assoc, lift_snd_assoc, lift_fst, lift_snd]
  have hu : ∀ {T : C} (j i n : T ⟶ 𝒩.N) (a : T ⟶ A₁ ⊗ A₂),
      lift j (lift (lift i n) a) ≫ u = lift (j ≫ 𝒩.walk ≫ fst _ _) (a ≫ fst _ _) ≫ val := by
    intro T j i n a
    have e₁ : lift j (lift (lift i n) a) ≫ fst _ _ ≫ 𝒩.walk ≫ fst _ _ =
        j ≫ 𝒩.walk ≫ fst _ _ := lift_fst_assoc ..
    have e₂ : lift j (lift (lift i n) a) ≫ snd _ _ ≫ snd _ _ ≫ fst _ _ = a ≫ fst A₁ A₂ := by
      rw [lift_snd_assoc, lift_snd_assoc]
    simp only [u, comp_lift_assoc]
    exact congrArg₂ (fun x y => lift x y ≫ val) e₁ e₂
  obtain ⟨q, hq⟩ := exists_run (Q := Q) b₀ hactd hB.decidable u
  obtain ⟨E, hE⟩ := hD.cpo.exists_sup (q ≫ B.arrow)
    ((hq.increasing hactd hB.decidable).map f)
  have hA : IsRegularEpi (toUnit (A₁ ⊗ A₂)) := by
    obtain rfl : q₂ = toUnit A₂ := toUnit_unique _ _
    have e : toUnit (A₁ ⊗ A₂) = snd A₁ A₂ ≫ toUnit A₂ := toUnit_unique _ _
    have := isRegularEpi_snd A₁ A₂
    rw [e]
    infer_instance
  refine ⟨A₁ ⊗ A₂, hA, E, fun T a g => ?_⟩
  -- a choice of increasing sequences of basic elements for the terms of `g`
  let Inc : C := (𝒩.increasing Q : C)
  obtain ⟨sup, hsup⟩ := hD.cpo.exists_sup (terms (𝟙 Inc) ≫ B.arrow)
    ((terms_increasing (𝟙 Inc)).map f)
  have hsup' : ∀ {T : C} (y : T ⟶ Inc), 𝒩.IsChainSup D (terms y ≫ B.arrow) (y ≫ sup) := by
    intro T y
    have k := hsup.substitute y
    rwa [← Category.assoc, whiskerLeft_terms, Category.comp_id] at k
  obtain ⟨T₁, d₁, hd₁, y, hy⟩ := hM.choice
    (pull (lift (fst Inc (𝒩.N ⊗ T) ≫ sup) (snd _ _ ≫ g)) (graph (𝟙 D.carrier)))
    (fun T' n t => by
      obtain ⟨S, e, he, c, hc, hs⟩ := hB.generates (lift n t ≫ g)
      have hc' : 𝒩.IsIncreasing Q c := fun V m v => (hQr _ _).mpr (by
        simpa only [Category.assoc] using hc m v)
      refine ⟨S, e, he, ofIncreasing hc', ?_⟩
      rw [holds_pull, comp_lift, lift_fst_assoc, lift_snd_assoc, factors_graph_id,
        Category.assoc]
      refine IsChainSup.unique hD.cpo.separated ?_ hs
      have k := hsup' (ofIncreasing hc')
      rwa [terms_ofIncreasing] at k)
  rw [holds_pull, comp_lift, lift_fst_assoc, lift_snd_assoc, factors_graph_id] at hy
  let c : 𝒩.N ⊗ (𝒩.N ⊗ T₁) ⟶ (B : C) := terms y
  have hc : 𝒩.IsIncreasing Q c := terms_increasing y
  -- the set of proposals
  let V₀ : Subobject (𝒩.N ⊗ ((𝒩.N ⊗ 𝒩.N) ⊗ T₁)) :=
    pull (lift (lift (snd _ _ ≫ fst _ _ ≫ snd _ _) (snd _ _ ≫ snd _ _ ≫ d₁ ≫ a ≫ fst _ _) ≫ val)
      (lift (fst _ _) (lift (snd _ _ ≫ fst _ _ ≫ fst _ _) (snd _ _ ≫ snd _ _)) ≫ c))
      (graph (𝟙 (B : C)))
  have hV₀ : ∀ {T : C} (n m : T ⟶ 𝒩.N) (t : T ⟶ T₁),
      (existsOn 𝒩.N V₀).Factors (lift (lift n m) t) ↔ Locally T (fun S d => ∃ k : S ⟶ 𝒩.N,
        d ≫ lift m (t ≫ d₁ ≫ a ≫ fst _ _) ≫ val = lift k (d ≫ lift n t) ≫ c) := by
    intro T n m t
    simp only [V₀, holds_existsOn, holds_pull, comp_lift, comp_lift_assoc, lift_fst, lift_snd,
      lift_snd_assoc, lift_fst_assoc, factors_graph_id, Category.assoc]
  obtain ⟨S, d₂, hd₂, i₀, hi₀⟩ := hUi (existsOn 𝒩.N V₀)
    (hM.overt.admissible_existsOn (hM.admissible_of_decidable (hBeq.pull _)))
  have hi : ∀ {T : C} (x : T ⟶ 𝒩.N ⊗ 𝒩.N) (s : T ⟶ S),
      (existsOn 𝒩.N V₀).Factors (lift x (s ≫ d₂)) ↔ U.Factors (lift x (s ≫ i₀)) := by
    intro T x s
    have k : (pull ((𝒩.N ⊗ 𝒩.N) ◁ d₂) (existsOn 𝒩.N V₀)).Factors (lift x s) ↔
        (pull ((𝒩.N ⊗ 𝒩.N) ◁ i₀) U).Factors (lift x s) := by rw [hi₀]
    simpa only [holds_pull, lift_whiskerLeft] using k
  refine ⟨S, d₂ ≫ d₁, inferInstance, i₀, fun V n s => ?_⟩
  -- the run for the value at `n`
  let z : V ⟶ Z := lift (lift (s ≫ i₀) n) (s ≫ (d₂ ≫ d₁) ≫ a)
  let cV : 𝒩.N ⊗ V ⟶ (B : C) := 𝒩.N ◁ lift n (s ≫ d₂) ≫ c
  have hcV : 𝒩.IsIncreasing Q cV := hc.substitute _
  have hcs : 𝒩.IsChainSup D (cV ≫ f.arrow) (lift n (s ≫ d₂ ≫ d₁) ≫ g) := by
    have k := (hsup' y).substitute (lift n (s ≫ d₂))
    rw [hy, ← Category.assoc _ (𝒩.N ◁ d₁), lift_whiskerLeft] at k
    simpa only [cV, c, hf, Category.assoc] using k
  have hcV' : ∀ {T : C} (k : T ⟶ 𝒩.N) (w : T ⟶ V),
      lift k w ≫ cV = lift k (lift (w ≫ n) (w ≫ s ≫ d₂)) ≫ c := by
    intro T k w
    rw [← Category.assoc, lift_whiskerLeft, comp_lift]
  have hzw : ∀ {T : C} (w : T ⟶ V), w ≫ z =
      lift (lift (w ≫ s ≫ i₀) (w ≫ n)) (w ≫ s ≫ d₂ ≫ d₁ ≫ a) := by
    intro T w
    simp only [z, comp_lift, Category.assoc]
  have key := (hq.substitute z).isChainSup (c := cV) (hactd.pull _) hB.decidable f
    (fun T x => (hQr _ _).mpr (by rw [Category.assoc, hb₀]; exact hbot _))
    (fun T x => by rw [hf, hb₀]; exact hbot _) hcV
    (fun T m w h => by
      rw [holds_pull, lift_whiskerLeft, hzw, hact] at h
      have hU' := (hUD' (lift (lift (w ≫ n) (m ≫ 𝒩.walk ≫ fst _ _)) (w ≫ s ≫ i₀))
        ((w ≫ s ≫ d₂ ≫ d₁ ≫ a) ≫ snd _ _)).mpr
        (Locally.here ⟨m ≫ 𝒩.walk ≫ snd _ _, by rwa [Category.id_comp]⟩)
      rw [← Category.assoc w s i₀, ← hi, hV₀] at hU'
      refine hU'.map fun V' e ⟨k, hk⟩ => ⟨k, ?_⟩
      rw [← Category.assoc (lift m w), lift_whiskerLeft, hzw, hu, hcV']
      simpa only [comp_lift, comp_lift_assoc, Category.assoc] using hk)
    (fun T k w => by
      refine (hval (lift k w ≫ cV) (w ≫ s ≫ d₂ ≫ d₁ ≫ a ≫ fst _ _)).bind
        fun V' e ⟨m, hm⟩ => ?_
      have hV' : (existsOn 𝒩.N V₀).Factors
          (lift (lift (e ≫ w ≫ n) m) ((e ≫ w ≫ s) ≫ d₂)) := by
        refine (hV₀ _ _ _).mpr (Locally.here ⟨e ≫ k, ?_⟩)
        rw [hcV'] at hm
        simpa only [Category.id_comp, comp_lift, comp_lift_assoc, Category.assoc] using hm
      rw [hi] at hV'
      refine ((hUD' _ ((e ≫ w ≫ s ≫ d₂ ≫ d₁ ≫ a) ≫ snd _ _)).mp hV').map
        fun V'' e' ⟨k₀, hk₀⟩ => ⟨lift (e' ≫ m) k₀ ≫ 𝒩.pair ρ, ?_, ?_⟩
      · rw [holds_pull, lift_whiskerLeft, hzw, hact]
        simp only [comp_lift, Category.assoc, pair_walk_assoc, lift_fst, lift_snd] at hk₀ ⊢
        exact hk₀
      · rw [← Category.assoc (lift _ _) (𝒩.N ◁ z), lift_whiskerLeft, hzw, hu]
        have hm' := congrArg (e' ≫ ·) hm
        simp only [comp_lift_assoc, Category.assoc, pair_walk_assoc, lift_fst] at hm' ⊢
        exact hm')
    hcs
  have key' := hE.substitute z
  have k := IsChainSup.unique hD.cpo.separated key' (by simpa only [hf, Category.assoc] using key)
  exact k

/-- **Theorem 35.5, fixed points.** A countably generated ω-cppo has the internal fixed-point
property. -/
theorem hasFixedPoints (hD : 𝒩.IsCountablyGenerated D) :
    FixedPoints.HasFixedPoints D.carrier := by
  obtain ⟨A, hA, E, hE⟩ := hM.exists_sequence_enumeration hD
  let h : 𝒩.N ⊗ (𝒩.N ⊗ A) ⟶ D.carrier :=
    lift (lift (snd _ _ ≫ fst _ _) (fst _ _)) (snd _ _ ≫ snd _ _) ≫ E
  refine FixedPoints.lawvere_of_locally ρ (lam h) fun T a φ => ?_
  refine (hE a (app (snd _ _ ≫ φ) (fst _ _))).map fun S d ⟨i, hi⟩ => ⟨i, app_ext fun V s n => ?_⟩
  have k := hi n s
  rw [comp_app, lift_fst, lift_snd_assoc] at k
  rw [← Category.assoc, app_lam]
  simp only [h, comp_lift_assoc, comp_lift, lift_fst, lift_snd, lift_snd_assoc]
  rw [← Category.assoc s d φ, ← k]

/-- **Theorem 35.5, relations.** Every total relation on a countably generated ω-cppo has a fixed
point, in every parameter context. -/
theorem relational_hasFixedPoints (hD : 𝒩.IsCountablyGenerated D) :
    Relational.HasFixedPoints D.carrier := fun Γ R hR => by
  obtain ⟨A, hA, E, hE⟩ := hM.exists_sequence_enumeration hD
  have hfst : IsRegularEpi (fst Γ A) := isRegularEpi_fst Γ A
  let R' : Subobject (D.carrier ⊗ (𝒩.N ⊗ (Γ ⊗ A))) :=
    pull (lift (lift (lift (lift (snd _ _ ≫ fst _ _) (snd _ _ ≫ fst _ _))
      (snd _ _ ≫ snd _ _ ≫ snd _ _) ≫ E) (fst _ _)) (snd _ _ ≫ snd _ _ ≫ fst _ _)) R
  have hR' : ∀ {T : C} (y : T ⟶ D.carrier) (n : T ⟶ 𝒩.N) (z : T ⟶ Γ ⊗ A),
      R'.Factors (lift y (lift n z)) ↔
        R.Factors (lift (lift (lift (lift n n) (z ≫ snd _ _) ≫ E) y) (z ≫ fst _ _)) := by
    intro T y n z
    simp only [R', holds_pull, comp_lift, comp_lift_assoc, lift_fst, lift_snd_assoc]
  obtain ⟨S, e, he, f, hf⟩ := hM.choice R' (fun T n z => by
    refine (hR (lift (lift n n) (z ≫ snd _ _) ≫ E) (z ≫ fst _ _)).map fun V d ⟨y, hy⟩ => ⟨y, ?_⟩
    rw [comp_lift, hR']
    simpa only [comp_lift_assoc, comp_lift, Category.assoc] using hy)
  obtain ⟨V, d, hd, i, hi⟩ := hE (e ≫ snd _ _) f
  refine ⟨V, d ≫ e ≫ fst _ _, inferInstance, lift i d ≫ f, ?_⟩
  have k := holds_precomp hf (lift i d)
  rw [comp_lift, lift_whiskerLeft, hR'] at k
  have k' := hi i (𝟙 V)
  simp only [Category.id_comp] at k'
  rw [Category.assoc, k'] at k
  simpa only [Category.assoc] using k

end ModelPrinciples

end EffectiveDomainTheory
