module

public import Foundation.FirstOrder.SetTheory.ConstructibleOverHierarchy
public import Foundation.FirstOrder.SetTheory.BoundedSetPredicates
public import Foundation.FirstOrder.SetTheory.BoundedSetEvaluation
public import Foundation.FirstOrder.SetTheory.ClassEvaluationSubstitution
public import Foundation.FirstOrder.SetTheory.FormulaParameterCapture

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-! ### Zermelo and ZF Satisfaction for `L(T)` and `L(A)`

For any transitive seed set `T`, the class `L(T) = ⋃_{α ∈ Ord} L_α(T)` satisfies full `ZF`
in ambient pure `ZF` (no ambient AC). Specializing to `T = transitiveClosure {A}` gives
`ConstructibleOver V A ⊧ₘ* 𝗭𝗙` unconditionally for every set `A`, alongside `A ∈ L(A)` and
transitivity of `L(A)`. Specializing to `T = transitiveClosure A` also gives
`ConstructibleFrom V (transitiveClosure A) ⊧ₘ* 𝗭𝗙`. -/

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-! ### Elementary Set Operations in `L(T)` -/

theorem IsConstructibleFrom.doubleton {T x y : V} (hT : IsTransitive T)
    (hx : IsConstructibleFrom T x) (hy : IsConstructibleFrom T y) :
    IsConstructibleFrom T (SetTheory.doubleton x y) := by
  obtain ⟨α, hα, h⟩ := exists_constructibleFromHierarchy_stage_of_finite hT ![x, y]
    (fun i ↦ Fin.cases hx (fun j ↦ Fin.cases hy (fun k ↦ Fin.elim0 k) j) i)
  have hDef : SetTheory.doubleton x y ∈ definablePowerSet (constructibleFromHierarchy T α) := by
    apply mem_definablePowerSet_of_evalInSet
      ((.rel Language.Eq.eq ![#0, #1]) ⋎ (.rel Language.Eq.eq ![#0, #2]) :
        Semisentence ℒₛₑₜ 3) ![x, y] h
    · intro z hz
      rcases mem_doubleton_iff.mp hz with rfl | rfl
      · exact h 0
      · exact h 1
    · intro z _hz
      rw [evalInSet_or_iff, evalInSet_rel_iff, evalInSet_rel_iff]
      exact mem_doubleton_iff
  refine ⟨succ α, hα.succ, ?_⟩
  rw [constructibleFromHierarchy_succ T hα]
  exact hDef

theorem IsConstructibleFrom.singleton {T x : V} (hT : IsTransitive T)
    (hx : IsConstructibleFrom T x) :
    IsConstructibleFrom T (SetTheory.singleton x) := hx.doubleton hT hx

theorem IsConstructibleFrom.sUnion {T x : V} (hT : IsTransitive T)
    (hx : IsConstructibleFrom T x) :
    IsConstructibleFrom T (⋃ˢ x) := by
  obtain ⟨α, hα, hxα⟩ := hx
  have hTrans := constructibleFromHierarchy_isTransitive hT hα
  have hDef : ⋃ˢ x ∈ definablePowerSet (constructibleFromHierarchy T α) := by
    apply mem_definablePowerSet_of_evalInSet
      (∃⁰ ((.rel Language.Set.Rel.mem ![#0, #2]) ⋏
        (.rel Language.Set.Rel.mem ![#1, #0])) : Semisentence ℒₛₑₜ 2)
      ![x] (fun i ↦ Fin.cases hxα (fun j ↦ Fin.elim0 j) i)
    · intro z hz
      obtain ⟨w, hw, hz⟩ := mem_sUnion_iff.mp hz
      exact hTrans.transitive w (hTrans.transitive x hxα w hw) z hz
    · intro z _hz
      simp only [evalInSet_exs_iff, evalInSet_and_iff, evalInSet_rel_iff]
      change z ∈ ⋃ˢ x ↔ ∃ w ∈ constructibleFromHierarchy T α, w ∈ x ∧ z ∈ w
      constructor
      · intro hz
        obtain ⟨w, hw, hz⟩ := mem_sUnion_iff.mp hz
        exact ⟨w, hTrans.transitive x hxα w hw, hw, hz⟩
      · rintro ⟨w, _hwα, hw, hz⟩
        exact mem_sUnion_iff.mpr ⟨w, hw, hz⟩
  refine ⟨succ α, hα.succ, ?_⟩
  rw [constructibleFromHierarchy_succ T hα]
  exact hDef

/-! ### Relative Power Set in `L(T)` -/

/-- The power set `℘(X) ∩ L(T)`. -/
noncomputable def constructibleFromPower (T X : V) : V :=
  sep (℘ X) (IsConstructibleFrom T) (IsConstructibleFrom.definable T)

@[simp] theorem mem_constructibleFromPower {T X Y : V} :
    Y ∈ constructibleFromPower T X ↔ Y ⊆ X ∧ IsConstructibleFrom T Y := by
  simp only [constructibleFromPower, mem_sep_iff, mem_power_iff]

theorem mem_constructibleFromPower_iff_of_constructibleFrom {T X Y : V}
    (hY : IsConstructibleFrom T Y) :
    Y ∈ constructibleFromPower T X ↔ Y ⊆ X := by
  simp only [mem_constructibleFromPower, hY, and_true]

theorem IsConstructibleFrom.constructibleFromPower {T X : V} (hT : IsTransitive T)
    (hX : IsConstructibleFrom T X) :
    IsConstructibleFrom T (SetTheory.constructibleFromPower T X) := by
  have hSeed : ∀ Y ∈ insert X (SetTheory.constructibleFromPower T X),
      IsConstructibleFrom T Y := by
    intro Y hY
    rcases mem_insert.mp hY with rfl | hY
    · exact hX
    · exact (mem_constructibleFromPower.mp hY).2
  obtain ⟨α, hα, hBound⟩ := exists_constructibleFromHierarchy_stage_of_subset hT hSeed
  have hXα : X ∈ constructibleFromHierarchy T α := hBound X (mem_insert.mpr (.inl rfl))
  have hPα : SetTheory.constructibleFromPower T X ⊆ constructibleFromHierarchy T α :=
    fun Y hY ↦ hBound Y (mem_insert.mpr (.inr hY))
  have hTrans := constructibleFromHierarchy_isTransitive hT hα
  have hDef : SetTheory.constructibleFromPower T X ∈
      definablePowerSet (constructibleFromHierarchy T α) := by
    apply mem_definablePowerSet_of_evalInSet isSubsetOf ![X]
      (fun i ↦ Fin.cases hXα (fun j ↦ Fin.elim0 j) i) hPα
    intro Y hYα
    have hY : IsConstructibleFrom T Y :=
      isConstructibleFrom_of_mem_constructibleFromHierarchy hα hYα
    have hAbs := isSubsetOf_membershipBounded.evalInSet_iff
      (fun a ha b hb ↦ hTrans.transitive a ha b hb) ![Y, X] Empty.elim
      (fun i ↦ Fin.cases hYα (fun j ↦ Fin.cases hXα (fun k ↦ Fin.elim0 k) j) i)
      (fun i ↦ nomatch i)
    have hSubset : evalInSet (constructibleFromHierarchy T α) ![Y, X] Empty.elim isSubsetOf ↔
        Y ⊆ X := by
      simpa only [Defined.eval_iff, Matrix.cons_val_zero, Matrix.cons_val_one] using hAbs
    exact (mem_constructibleFromPower_iff_of_constructibleFrom hY).trans hSubset.symm
  refine ⟨succ α, hα.succ, ?_⟩
  rw [constructibleFromHierarchy_succ T hα]
  exact hDef

/-! ### Separation and Replacement in `L(T)` -/

private def seedSepBoundEmbedding (n : ℕ) : Fin (n + 1) → Fin (n + 2) :=
  Fin.cases 0 (fun i ↦ i.succ.succ)

private def seedSepFormula {n : ℕ} (φ : Semisentence ℒₛₑₜ (n + 1)) :
    Semisentence ℒₛₑₜ (n + 2) :=
  (.rel Language.Set.Rel.mem ![#0, #1]) ⋏
    ((Rew.map (seedSepBoundEmbedding n) (id : Empty → Empty)) ▹ φ)

omit [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙] in
private theorem evalInSet_seedSepBoundMap {n m : ℕ} (M : V)
    (φ : Semisentence ℒₛₑₜ n) (b : Fin n → Fin m)
    (e : Fin m → V) (he : ∀ i, e i ∈ M) :
    evalInSet M e Empty.elim ((Rew.map b (id : Empty → Empty)) ▹ φ) ↔
      evalInSet M (e ∘ b) Empty.elim φ := by
  letI : SetStructure {x : V // x ∈ M} := submodel (fun x : V ↦ x ∈ M)
  let eM : Fin m → {x : V // x ∈ M} := fun i ↦ ⟨e i, he i⟩
  have hLeft : Semiformula.Evalbm {x : V // x ∈ M} eM
      ((Rew.map b (id : Empty → Empty)) ▹ φ) ↔
      evalInSet M e Empty.elim ((Rew.map b (id : Empty → Empty)) ▹ φ) := by
    simpa only [Function.comp_def, Empty.eq_elim] using
      evalInSet_iff_subtype M ((Rew.map b (id : Empty → Empty)) ▹ φ) eM Empty.elim
  have hRight : Semiformula.Evalbm {x : V // x ∈ M} (eM ∘ b) φ ↔
      evalInSet M (e ∘ b) Empty.elim φ := by
    simpa only [Function.comp_def, Empty.eq_elim] using
      evalInSet_iff_subtype M φ (eM ∘ b) Empty.elim
  have hMap : Semiformula.Evalbm {x : V // x ∈ M} eM
      ((Rew.map b (id : Empty → Empty)) ▹ φ) ↔
      Semiformula.Evalbm {x : V // x ∈ M} (eM ∘ b) φ := by
    simpa only [Function.comp_def, Empty.eq_elim] using
      Semiformula.eval_map (s := standardStructure {x : V // x ∈ M})
        b (id : Empty → Empty) eM Empty.elim φ
  exact hLeft.symm.trans (hMap.trans hRight)

omit [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙] in
private theorem seedSepFormula_eval {n : ℕ} (M X : V)
    (φ : Semisentence ℒₛₑₜ (n + 1)) (e : Fin n → V)
    (hX : X ∈ M) (he : ∀ i, e i ∈ M) (z : V) (hz : z ∈ M) :
    evalInSet M (z :> X :> e) Empty.elim (seedSepFormula φ) ↔
      z ∈ X ∧ evalInSet M (z :> e) Empty.elim φ := by
  have hTuple : (z :> X :> e) ∘ seedSepBoundEmbedding n = (z :> e) := by
    funext i
    exact Fin.cases rfl (fun _ ↦ rfl) i
  change (evalInSet M (z :> X :> e) Empty.elim (.rel Language.Set.Rel.mem ![#0, #1]) ∧
    evalInSet M (z :> X :> e) Empty.elim
      ((Rew.map (seedSepBoundEmbedding n) (id : Empty → Empty)) ▹ φ)) ↔ _
  rw [evalInSet_rel_iff, evalInSet_seedSepBoundMap M φ (seedSepBoundEmbedding n)
    (z :> X :> e) (Fin.cases hz (Fin.cases hX he)), hTuple]
  rfl

theorem exists_constructibleFrom_separation {T : V} (hT : IsTransitive T) {n : ℕ}
    (φ : Semisentence ℒₛₑₜ (n + 1)) (e : Fin n → V)
    (he : ∀ i, IsConstructibleFrom T (e i)) {X : V} (hX : IsConstructibleFrom T X) :
    ∃ Y : V, IsConstructibleFrom T Y ∧ ∀ z : V,
      z ∈ Y ↔ z ∈ X ∧ evalInClass (IsConstructibleFrom T) (z :> e) φ := by
  have hPred : ℒₛₑₜ-predicate[V]
      (fun z ↦ evalInClass (IsConstructibleFrom T) (z :> e) φ) := by
    apply Language.Definable.substitution
      (evalInClass_definable (IsConstructibleFrom T) (IsConstructibleFrom.definable T) φ)
    intro i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · exact Language.DefinableFunction.projection 0
    · exact Language.DefinableFunction.const (e j)
  obtain ⟨Y, hY⟩ := separation_exists X
    (fun z ↦ evalInClass (IsConstructibleFrom T) (z :> e) φ) hPred
  obtain ⟨α, hα, hXα, heα⟩ := exists_constructibleFromHierarchy_stage_for_params hT X hX e he
  let p : FormulaReflectionRequest := ⟨n + 1, φ⟩
  obtain ⟨δ, hδ, _hαδ, hStage, hReflect⟩ :=
    exists_constructibleFromHierarchy_reflecting_formula_family_limit hT [p]
      (constructibleFromHierarchy T α) hα (fun x hx ↦ ⟨α, hα, hx⟩)
  have hXδ : X ∈ constructibleFromHierarchy T δ := hStage X hXα
  have heδ (i : Fin n) : e i ∈ constructibleFromHierarchy T δ := hStage (e i) (heα i)
  have hRef := hReflect p List.mem_cons_self
  have hTrans := constructibleFromHierarchy_isTransitive hT hδ.1
  have hYδ : Y ⊆ constructibleFromHierarchy T δ := fun z hz ↦
    hTrans.transitive X hXδ z ((hY z).mp hz).1
  have hDef : Y ∈ definablePowerSet (constructibleFromHierarchy T δ) := by
    apply mem_definablePowerSet_of_evalInSet (seedSepFormula φ) (X :> e)
      (Fin.cases hXδ heδ) hYδ
    intro z hz
    have hφ := hRef (z :> e) (Fin.cases hz heδ)
    exact (hY z).trans ((and_congr Iff.rfl hφ.symm).trans
      (seedSepFormula_eval (constructibleFromHierarchy T δ) X φ e hXδ heδ z hz).symm)
  refine ⟨Y, ⟨succ δ, hδ.1.succ, ?_⟩, hY⟩
  rw [constructibleFromHierarchy_succ T hδ.1]
  exact hDef

theorem exists_constructibleFrom_replacement {T : V} (hT : IsTransitive T) {n : ℕ}
    (φ : Semisentence ℒₛₑₜ (n + 2)) (e : Fin n → V)
    (he : ∀ i, IsConstructibleFrom T (e i)) {X : V} (hX : IsConstructibleFrom T X)
    (hUnique : ∀ x ∈ X, ∃! y : V, IsConstructibleFrom T y ∧
      evalInClass (IsConstructibleFrom T) (x :> y :> e) φ) :
    ∃ Y : V, IsConstructibleFrom T Y ∧ ∀ y : V,
      y ∈ Y ↔ IsConstructibleFrom T y ∧ ∃ x ∈ X,
        evalInClass (IsConstructibleFrom T) (x :> y :> e) φ := by
  let R (x y : V) : Prop := IsConstructibleFrom T y ∧
    evalInClass (IsConstructibleFrom T) (x :> y :> e) φ
  have hEval : ℒₛₑₜ-relation[V]
      (fun x y ↦ evalInClass (IsConstructibleFrom T) (x :> y :> e) φ) := by
    apply Language.Definable.substitution
      (evalInClass_definable (IsConstructibleFrom T) (IsConstructibleFrom.definable T) φ)
    intro i
    exact Fin.cases (Language.DefinableFunction.projection 0)
      (fun j ↦ Fin.cases (Language.DefinableFunction.projection 1)
        (fun k ↦ Language.DefinableFunction.const (e k)) j) i
  have hR : ℒₛₑₜ-relation[V] R := by
    unfold R
    exact (Language.DefinablePred.comp (P := IsConstructibleFrom T)
      (Language.DefinableFunction.projection 1)).and hEval
  obtain ⟨f, hf, hDomain, hGraph⟩ :=
    replacement_graph_exists_on_of_definableRelation X R hR hUnique
  letI := hf
  have hRangeSpec (y : V) : y ∈ range f ↔ IsConstructibleFrom T y ∧
      ∃ x ∈ X, evalInClass (IsConstructibleFrom T) (x :> y :> e) φ := by
    constructor
    · intro hy
      obtain ⟨x, hxy⟩ := mem_range_iff.mp hy
      have hx : x ∈ X := by
        rw [← hDomain]
        exact mem_domain_of_kpair_mem hxy
      have hRxy := (hGraph x hx y).mp hxy
      exact ⟨hRxy.1, x, hx, hRxy.2⟩
    · rintro ⟨hy, x, hx, hφ⟩
      exact mem_range_iff.mpr ⟨x, (hGraph x hx y).mpr ⟨hy, hφ⟩⟩
  obtain ⟨α, hα, hBound⟩ := exists_constructibleFromHierarchy_stage_of_subset hT
    (X := range f) (fun y hy ↦ ((hRangeSpec y).mp hy).1)
  obtain ⟨Y, hYRel, hY⟩ := exists_constructibleFrom_separation hT
    (relationalImageFormula φ) (X :> e) (Fin.cases hX he)
    (isConstructibleFrom_constructibleFromHierarchy T hα)
  have hEq : Y = range f := by
    apply mem_ext
    intro y
    constructor
    · intro hy
      obtain ⟨hyStage, hyImage⟩ := (hY y).mp hy
      have hyRel := isConstructibleFrom_of_mem_constructibleFromHierarchy hα hyStage
      obtain ⟨x, _hxRel, hxX, hφ⟩ :=
        (evalInClass_relationalImageFormula (constructibleFromClass T)
          φ X e hX he y hyRel).mp hyImage
      exact (hRangeSpec y).mpr ⟨hyRel, x, hxX, hφ⟩
    · intro hy
      obtain ⟨hyRel, x, hxX, hφ⟩ := (hRangeSpec y).mp hy
      apply (hY y).mpr
      exact ⟨hBound y hy,
        (evalInClass_relationalImageFormula (constructibleFromClass T)
          φ X e hX he y hyRel).mpr ⟨x, hX.mem hT hxX, hxX, hφ⟩⟩
  exact ⟨range f, hEq ▸ hYRel, hRangeSpec⟩

/-! ### Zermelo and ZF Satisfaction in `L(T)` -/

theorem constructibleFrom_modelsSeparation {T : V} (hT : IsTransitive T)
    (φ : SyntacticSemiformula ℒₛₑₜ 1) :
    (ConstructibleFrom V T) ⊧ₘ Axiom.separationSchema φ := by
  let M := ConstructibleFrom V T
  let P (ε : ℕ → M) (x : M) : Prop := Semiformula.Evalm M ![x] ε φ
  suffices ∀ (ε : ℕ → M) (X : M), ∃ Y : M,
      ∀ z : M, z ∈ Y ↔ z ∈ X ∧ P ε z by
    simpa [M, models_iff, Axiom.separationSchema, Matrix.constant_eq_singleton, P] using this
  intro ε X
  let p : Fin φ.fvSup → M := fun i ↦ ε i.val
  have hBridge (z : M) : P ε z ↔
      evalInClass (IsConstructibleFrom T) (z.val :> (Subtype.val ∘ p))
        (Semiformula.captureParameters φ) := by
    have hCapture := Semiformula.eval_captureParameters (standardStructure M) φ ![z] ε
    have hClass := constructibleFrom_eval_iff T (Semiformula.captureParameters φ)
      (Matrix.appendr ![z] p)
    simpa only [Matrix.appendr_cons, Matrix.appendr_nil, Matrix.comp_vecCons'', p, P] using
      hCapture.symm.trans hClass
  obtain ⟨Y, hY, hMem⟩ := exists_constructibleFrom_separation hT
    (Semiformula.captureParameters φ) (Subtype.val ∘ p) (fun i ↦ (p i).property) X.property
  refine ⟨⟨Y, hY⟩, ?_⟩
  intro z
  exact (hMem z.val).trans (and_congr Iff.rfl (hBridge z).symm)

/-- For any transitive seed `T`, `L(T)` satisfies all Zermelo axioms. -/
theorem constructibleFrom_modelsZermelo {T : V} (hT : IsTransitive T) :
    (ConstructibleFrom V T) ⊧ₘ* 𝗭 := by
  let M := ConstructibleFrom V T
  have hSub (x y : M) : x ⊆ y ↔ x.val ⊆ y.val :=
    subset_subtype_iff (constructibleFromClass_isTransitive hT) x y
  refine ⟨?_⟩
  intro φ hφ
  cases hφ with
  | axiom_of_equality φ hφ =>
    have hEq : M ⊧ₘ* (𝗘𝗤 : Theory ℒₛₑₜ) := inferInstance
    exact modelsTheory_iff.mp hEq hφ
  | axiom_of_empty_set =>
    suffices ∃ e : M, ∀ y : M, y ∉ e by simpa [M, models_iff, Axiom.empty] using this
    exact ⟨⟨∅, isConstructibleFrom_empty hT⟩, fun y hy ↦ not_mem_empty (x := y.val) hy⟩
  | axiom_of_extentionality =>
    suffices ∀ x y : M, x = y ↔ ∀ z : M, z ∈ x ↔ z ∈ y by
      simpa [M, models_iff, Axiom.extentionality] using this
    intro x y
    constructor
    · rintro rfl; exact fun _ ↦ Iff.rfl
    · intro h
      apply Subtype.ext
      exact subset_antisymm ((hSub x y).mp (fun z hz ↦ (h z).mp hz))
        ((hSub y x).mp (fun z hz ↦ (h z).mpr hz))
  | axiom_of_pairing =>
    suffices ∀ x y : M, ∃ z : M, ∀ w : M, w ∈ z ↔ w = x ∨ w = y by
      simpa [M, models_iff, Axiom.pairing] using this
    intro x y
    refine ⟨⟨doubleton x.val y.val, x.property.doubleton hT y.property⟩, ?_⟩
    intro w
    change w.val ∈ doubleton x.val y.val ↔ w = x ∨ w = y
    rw [mem_doubleton_iff]
    exact or_congr Subtype.val_injective.eq_iff Subtype.val_injective.eq_iff
  | axiom_of_union =>
    suffices ∀ x : M, ∃ y : M, ∀ z : M, z ∈ y ↔ ∃ w : M, w ∈ x ∧ z ∈ w by
      simpa [M, models_iff, Axiom.union] using this
    intro x
    refine ⟨⟨⋃ˢ x.val, x.property.sUnion hT⟩, ?_⟩
    intro z
    constructor
    · intro hz
      obtain ⟨w, hwx, hzw⟩ := mem_sUnion_iff.mp hz
      exact ⟨⟨w, x.property.mem hT hwx⟩, hwx, hzw⟩
    · rintro ⟨w, hwx, hzw⟩
      exact mem_sUnion_iff.mpr ⟨w.val, hwx, hzw⟩
  | axiom_of_power_set =>
    suffices ∀ x : M, ∃ y : M, ∀ z : M, z ∈ y ↔ z ⊆ x by
      simpa [M, models_iff, Axiom.power, isSubsetOf, subset_def] using this
    intro x
    refine ⟨⟨constructibleFromPower T x.val, x.property.constructibleFromPower hT⟩, ?_⟩
    intro z
    exact (mem_constructibleFromPower_iff_of_constructibleFrom z.property).trans
      (hSub z x).symm
  | axiom_of_infinity =>
    suffices ∃ I : M,
        (∀ e : M, (∀ y : M, y ∉ e) → e ∈ I) ∧
        ∀ x : M, x ∈ I → ∀ x' : M,
          (∀ z : M, z ∈ x' ↔ z = x ∨ z ∈ x) → x' ∈ I by
      simpa [M, models_iff, Axiom.infinity, val_isSucc_iff, IsEmpty] using this
    refine ⟨⟨ω, isConstructibleFrom_omega hT⟩, ?_, ?_⟩
    · intro e he
      have heZero : e.val = ∅ := subset_empty_iff_eq_empty.mp (by
        intro z hz
        exact False.elim (he ⟨z, e.property.mem hT hz⟩ hz))
      change e.val ∈ (ω : V)
      simpa only [heZero, zero_def] using (zero_mem_ω (V := V))
    · intro x hx x' hSucc
      have hSuccVal : x'.val = succ x.val := by
        ext z
        constructor
        · intro hz
          rcases (hSucc ⟨z, x'.property.mem hT hz⟩).mp hz with he | hz
          · exact mem_succ_iff.mpr (Or.inl (congrArg Subtype.val he))
          · exact mem_succ_iff.mpr (Or.inr hz)
        · intro hz
          rcases mem_succ_iff.mp hz with he | hz
          · subst z
            exact (hSucc x).mpr (Or.inl rfl)
          · exact (hSucc ⟨z, x.property.mem hT hz⟩).mpr (Or.inr hz)
      change x'.val ∈ (ω : V)
      rw [hSuccVal]
      exact ω_succ_closed hx
  | axiom_of_foundation =>
    suffices ∀ x : M, (∃ z : M, z ∈ x) →
        ∃ y : M, y ∈ x ∧ ∀ z : M, z ∈ x → z ∉ y by
      simpa [M, models_iff, Axiom.foundation, isNonempty_def] using this
    intro x hx
    letI : IsNonempty x.val := ⟨by obtain ⟨z, hz⟩ := hx; exact ⟨z.val, hz⟩⟩
    obtain ⟨y, hyx, hMin⟩ := foundation x.val
    exact ⟨⟨y, x.property.mem hT hyx⟩, hyx, fun z hz ↦ hMin z.val hz⟩
  | axiom_of_separation φ => exact constructibleFrom_modelsSeparation hT φ

theorem constructibleFrom_modelsReplacement {T : V} (hT : IsTransitive T)
    (φ : SyntacticSemiformula ℒₛₑₜ 2) :
    (ConstructibleFrom V T) ⊧ₘ Axiom.replacementSchema φ := by
  let M := ConstructibleFrom V T
  let P (ε : ℕ → M) (x y : M) : Prop := Semiformula.Evalm M ![x, y] ε φ
  suffices ∀ ε : ℕ → M, (∀ x : M, ∃! y : M, P ε x y) →
      ∀ X : M, ∃ Y : M, ∀ y : M, y ∈ Y ↔ ∃ x : M, x ∈ X ∧ P ε x y by
    simpa [M, models_iff, Axiom.replacementSchema, Matrix.constant_eq_singleton,
      Matrix.comp_vecCons', P] using this
  intro ε hUnique X
  let p : Fin φ.fvSup → M := fun i ↦ ε i.val
  have hBridge (x y : M) : P ε x y ↔
      evalInClass (IsConstructibleFrom T) (x.val :> y.val :> (Subtype.val ∘ p))
        (Semiformula.captureParameters φ) := by
    have hCapture := Semiformula.eval_captureParameters (standardStructure M) φ ![x, y] ε
    have hClass := constructibleFrom_eval_iff T (Semiformula.captureParameters φ)
      (Matrix.appendr ![x, y] p)
    simpa only [Matrix.appendr_cons, Matrix.appendr_nil, Matrix.comp_vecCons'', p, P] using
      hCapture.symm.trans hClass
  have hUniqueAmbient : ∀ x ∈ X.val, ∃! y : V, IsConstructibleFrom T y ∧
      evalInClass (IsConstructibleFrom T) (x :> y :> (Subtype.val ∘ p))
        (Semiformula.captureParameters φ) := by
    intro x hx
    let xM : M := ⟨x, X.property.mem hT hx⟩
    obtain ⟨y, hy, hyUnique⟩ := hUnique xM
    refine ⟨y.val, ⟨y.property, (hBridge xM y).mp hy⟩, ?_⟩
    rintro z ⟨hz, hφ⟩
    exact congrArg Subtype.val (hyUnique ⟨z, hz⟩ ((hBridge xM ⟨z, hz⟩).mpr hφ))
  obtain ⟨Y, hY, hSpec⟩ := exists_constructibleFrom_replacement hT
    (Semiformula.captureParameters φ) (Subtype.val ∘ p) (fun i ↦ (p i).property)
    X.property hUniqueAmbient
  refine ⟨⟨Y, hY⟩, ?_⟩
  intro y
  constructor
  · intro hy
    obtain ⟨_, x, hx, hφ⟩ := (hSpec y.val).mp hy
    let xM : M := ⟨x, X.property.mem hT hx⟩
    exact ⟨xM, hx, (hBridge xM y).mpr hφ⟩
  · rintro ⟨x, hx, hφ⟩
    exact (hSpec y.val).mpr ⟨y.property, x.val, hx, (hBridge x y).mp hφ⟩

/-- For any transitive seed `T`, the constructible class `L(T)` satisfies full `ZF`. -/
theorem constructibleFrom_modelsZF {T : V} (hT : IsTransitive T) :
    (ConstructibleFrom V T) ⊧ₘ* 𝗭𝗙 := by
  have hZ {φ : Sentence ℒₛₑₜ} (hφ : φ ∈ 𝗭) : (ConstructibleFrom V T) ⊧ₘ φ :=
    modelsTheory_iff.mp (constructibleFrom_modelsZermelo hT) hφ
  refine ⟨?_⟩
  intro σ hσ
  cases hσ with
  | axiom_of_equality σ hσ => exact hZ (Zermelo.axiom_of_equality σ hσ)
  | axiom_of_empty_set => exact hZ Zermelo.axiom_of_empty_set
  | axiom_of_extentionality => exact hZ Zermelo.axiom_of_extentionality
  | axiom_of_pairing => exact hZ Zermelo.axiom_of_pairing
  | axiom_of_union => exact hZ Zermelo.axiom_of_union
  | axiom_of_power_set => exact hZ Zermelo.axiom_of_power_set
  | axiom_of_infinity => exact hZ Zermelo.axiom_of_infinity
  | axiom_of_foundation => exact hZ Zermelo.axiom_of_foundation
  | axiom_of_separation φ => exact hZ (Zermelo.axiom_of_separation φ)
  | axiom_of_replacement φ => exact constructibleFrom_modelsReplacement hT φ

theorem constructibleFrom_evalInClass_ZF {T : V} (hT : IsTransitive T)
    {σ : Sentence ℒₛₑₜ} (hσ : σ ∈ 𝗭𝗙) :
    evalInClass (IsConstructibleFrom T) ![] σ :=
  (constructibleFrom_modelsSentence_iff T σ).mp
    (modelsTheory_iff.mp (constructibleFrom_modelsZF hT) hσ)

/-! ### Zermelo and ZF Satisfaction for `L(A)` -/

theorem constructibleOver_modelsZermelo (A : V) : (ConstructibleOver V A) ⊧ₘ* 𝗭 :=
  constructibleFrom_modelsZermelo (transitiveClosure.isTransitive _)

/-- **`L(A) ⊧ ZF`**: for any set `A` in any model of `ZF`, the transitive class `L(A)`
(starting from `TC({A})`) satisfies full `ZF` and contains `A` as a member. -/
theorem constructibleOver_modelsZF (A : V) : (ConstructibleOver V A) ⊧ₘ* 𝗭𝗙 :=
  constructibleFrom_modelsZF (transitiveClosure.isTransitive _)

theorem constructibleOver_evalInClass_ZF (A : V) {σ : Sentence ℒₛₑₜ} (hσ : σ ∈ 𝗭𝗙) :
    evalInClass (IsConstructibleOver A) ![] σ :=
  constructibleFrom_evalInClass_ZF (transitiveClosure.isTransitive _) hσ

/-- The hierarchy starting literally at `transitiveClosure A` also satisfies full `ZF`. -/
theorem constructibleFrom_transitiveClosure_modelsZF (A : V) :
    (ConstructibleFrom V (transitiveClosure A)) ⊧ₘ* 𝗭𝗙 :=
  constructibleFrom_modelsZF (transitiveClosure.isTransitive A)

end LO.FirstOrder.SetTheory
