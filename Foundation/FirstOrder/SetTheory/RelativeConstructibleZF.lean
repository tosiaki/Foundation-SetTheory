module

public import Foundation.FirstOrder.SetTheory.RelativeConstructibleHierarchy
public import Foundation.FirstOrder.SetTheory.BoundedSetPredicates
public import Foundation.FirstOrder.SetTheory.BoundedSetEvaluation
public import Foundation.FirstOrder.SetTheory.ClassEvaluationSubstitution
public import Foundation.FirstOrder.SetTheory.FormulaParameterCapture

@[expose] public section
namespace LO.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-! ### Elementary Set Operations in `L[A]` -/

theorem IsRelativeConstructible.doubleton {A x y : V}
    (hx : IsRelativeConstructible A x) (hy : IsRelativeConstructible A y) :
    IsRelativeConstructible A (SetTheory.doubleton x y) := by
  obtain ⟨α, hα, h⟩ := exists_relativeConstructibleHierarchy_stage_of_finite A ![x, y]
    (fun i ↦ Fin.cases hx (fun j ↦ Fin.cases hy (fun k ↦ Fin.elim0 k) j) i)
  have hDef : SetTheory.doubleton x y ∈ definablePowerSet (relativeConstructibleHierarchy A α) := by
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
  rw [relativeConstructibleHierarchy_succ A hα]
  exact definablePowerSet_subset_relativeDefinablePowerSet
    (relativeConstructibleHierarchy_isTransitive A hα) _ hDef

theorem IsRelativeConstructible.singleton {A x : V} (hx : IsRelativeConstructible A x) :
    IsRelativeConstructible A (SetTheory.singleton x) := hx.doubleton hx

theorem IsRelativeConstructible.sUnion {A x : V} (hx : IsRelativeConstructible A x) :
    IsRelativeConstructible A (⋃ˢ x) := by
  obtain ⟨α, hα, hxα⟩ := hx
  have hTrans := relativeConstructibleHierarchy_isTransitive A hα
  have hDef : ⋃ˢ x ∈ definablePowerSet (relativeConstructibleHierarchy A α) := by
    apply mem_definablePowerSet_of_evalInSet
      (∃⁰ ((.rel Language.Set.Rel.mem ![#0, #2]) ⋏
        (.rel Language.Set.Rel.mem ![#1, #0])) : Semisentence ℒₛₑₜ 2)
      ![x] (fun i ↦ Fin.cases hxα (fun j ↦ Fin.elim0 j) i)
    · intro z hz
      obtain ⟨w, hw, hz⟩ := mem_sUnion_iff.mp hz
      exact hTrans.transitive w (hTrans.transitive x hxα w hw) z hz
    · intro z _hz
      simp only [evalInSet_exs_iff, evalInSet_and_iff, evalInSet_rel_iff]
      change z ∈ ⋃ˢ x ↔ ∃ w ∈ relativeConstructibleHierarchy A α, w ∈ x ∧ z ∈ w
      constructor
      · intro hz
        obtain ⟨w, hw, hz⟩ := mem_sUnion_iff.mp hz
        exact ⟨w, hTrans.transitive x hxα w hw, hw, hz⟩
      · rintro ⟨w, _hwα, hw, hz⟩
        exact mem_sUnion_iff.mpr ⟨w, hw, hz⟩
  refine ⟨succ α, hα.succ, ?_⟩
  rw [relativeConstructibleHierarchy_succ A hα]
  exact definablePowerSet_subset_relativeDefinablePowerSet hTrans _ hDef

/-! ### Relative Power Set in `L[A]` -/

/-- The relative power set `℘(X) ∩ L[A]`. -/
noncomputable def relativeConstructiblePower (A X : V) : V :=
  sep (℘ X) (IsRelativeConstructible A) (IsRelativeConstructible.definable A)

@[simp] theorem mem_relativeConstructiblePower {A X Y : V} :
    Y ∈ relativeConstructiblePower A X ↔ Y ⊆ X ∧ IsRelativeConstructible A Y := by
  simp only [relativeConstructiblePower, mem_sep_iff, mem_power_iff]

theorem mem_relativeConstructiblePower_iff_of_relativeConstructible {A X Y : V}
    (hY : IsRelativeConstructible A Y) :
    Y ∈ relativeConstructiblePower A X ↔ Y ⊆ X := by
  simp only [mem_relativeConstructiblePower, hY, and_true]

theorem IsRelativeConstructible.relativeConstructiblePower {A X : V}
    (hX : IsRelativeConstructible A X) :
    IsRelativeConstructible A (SetTheory.relativeConstructiblePower A X) := by
  have hSeed : ∀ Y ∈ insert X (SetTheory.relativeConstructiblePower A X),
      IsRelativeConstructible A Y := by
    intro Y hY
    rcases mem_insert.mp hY with rfl | hY
    · exact hX
    · exact (mem_relativeConstructiblePower.mp hY).2
  obtain ⟨α, hα, hBound⟩ := exists_relativeConstructibleHierarchy_stage_of_subset A hSeed
  have hXα : X ∈ relativeConstructibleHierarchy A α := hBound X (mem_insert.mpr (.inl rfl))
  have hPα : SetTheory.relativeConstructiblePower A X ⊆ relativeConstructibleHierarchy A α :=
    fun Y hY ↦ hBound Y (mem_insert.mpr (.inr hY))
  have hTrans := relativeConstructibleHierarchy_isTransitive A hα
  have hDef : SetTheory.relativeConstructiblePower A X ∈
      definablePowerSet (relativeConstructibleHierarchy A α) := by
    apply mem_definablePowerSet_of_evalInSet isSubsetOf ![X]
      (fun i ↦ Fin.cases hXα (fun j ↦ Fin.elim0 j) i) hPα
    intro Y hYα
    have hY : IsRelativeConstructible A Y :=
      isRelativeConstructible_of_mem_relativeConstructibleHierarchy hα hYα
    have hAbs := isSubsetOf_membershipBounded.evalInSet_iff
      (fun a ha b hb ↦ hTrans.transitive a ha b hb) ![Y, X] Empty.elim
      (fun i ↦ Fin.cases hYα (fun j ↦ Fin.cases hXα (fun k ↦ Fin.elim0 k) j) i)
      (fun i ↦ nomatch i)
    have hSubset : evalInSet (relativeConstructibleHierarchy A α) ![Y, X] Empty.elim isSubsetOf ↔
        Y ⊆ X := by
      simpa only [Defined.eval_iff, Matrix.cons_val_zero, Matrix.cons_val_one] using hAbs
    exact (mem_relativeConstructiblePower_iff_of_relativeConstructible hY).trans hSubset.symm
  refine ⟨succ α, hα.succ, ?_⟩
  rw [relativeConstructibleHierarchy_succ A hα]
  exact definablePowerSet_subset_relativeDefinablePowerSet hTrans _ hDef

/-! ### Separation and Replacement in `L[A]` -/

private def relSepBoundEmbedding (n : ℕ) : Fin (n + 1) → Fin (n + 2) :=
  Fin.cases 0 (fun i ↦ i.succ.succ)

private def relSepFormula {n : ℕ} (φ : Semisentence ℒₛₑₜ (n + 1)) :
    Semisentence ℒₛₑₜ (n + 2) :=
  (.rel Language.Set.Rel.mem ![#0, #1]) ⋏
    ((Rew.map (relSepBoundEmbedding n) (id : Empty → Empty)) ▹ φ)

omit [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙] in
private theorem evalInSet_relSepBoundMap {n m : ℕ} (M : V)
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
private theorem relSepFormula_eval {n : ℕ} (M X : V)
    (φ : Semisentence ℒₛₑₜ (n + 1)) (e : Fin n → V)
    (hX : X ∈ M) (he : ∀ i, e i ∈ M) (z : V) (hz : z ∈ M) :
    evalInSet M (z :> X :> e) Empty.elim (relSepFormula φ) ↔
      z ∈ X ∧ evalInSet M (z :> e) Empty.elim φ := by
  have hTuple : (z :> X :> e) ∘ relSepBoundEmbedding n = (z :> e) := by
    funext i
    exact Fin.cases rfl (fun _ ↦ rfl) i
  change (evalInSet M (z :> X :> e) Empty.elim (.rel Language.Set.Rel.mem ![#0, #1]) ∧
    evalInSet M (z :> X :> e) Empty.elim
      ((Rew.map (relSepBoundEmbedding n) (id : Empty → Empty)) ▹ φ)) ↔ _
  rw [evalInSet_rel_iff, evalInSet_relSepBoundMap M φ (relSepBoundEmbedding n)
    (z :> X :> e) (Fin.cases hz (Fin.cases hX he)), hTuple]
  rfl

theorem exists_relativeConstructible_separation (A : V) {n : ℕ}
    (φ : Semisentence ℒₛₑₜ (n + 1)) (e : Fin n → V)
    (he : ∀ i, IsRelativeConstructible A (e i)) {X : V} (hX : IsRelativeConstructible A X) :
    ∃ Y : V, IsRelativeConstructible A Y ∧ ∀ z : V,
      z ∈ Y ↔ z ∈ X ∧ evalInClass (IsRelativeConstructible A) (z :> e) φ := by
  have hPred : ℒₛₑₜ-predicate[V]
      (fun z ↦ evalInClass (IsRelativeConstructible A) (z :> e) φ) := by
    apply Language.Definable.substitution
      (evalInClass_definable (IsRelativeConstructible A) (IsRelativeConstructible.definable A) φ)
    intro i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · exact Language.DefinableFunction.projection 0
    · exact Language.DefinableFunction.const (e j)
  obtain ⟨Y, hY⟩ := separation_exists X
    (fun z ↦ evalInClass (IsRelativeConstructible A) (z :> e) φ) hPred
  obtain ⟨α, hα, hXα, heα⟩ := exists_relativeConstructibleHierarchy_stage_for_params A X hX e he
  let p : FormulaReflectionRequest := ⟨n + 1, φ⟩
  obtain ⟨δ, hδ, _hαδ, hStage, hReflect⟩ :=
    exists_relativeConstructibleHierarchy_reflecting_formula_family_limit A [p]
      (relativeConstructibleHierarchy A α) hα (fun x hx ↦ ⟨α, hα, hx⟩)
  have hXδ : X ∈ relativeConstructibleHierarchy A δ := hStage X hXα
  have heδ (i : Fin n) : e i ∈ relativeConstructibleHierarchy A δ := hStage (e i) (heα i)
  have hRef := hReflect p List.mem_cons_self
  have hTrans := relativeConstructibleHierarchy_isTransitive A hδ.1
  have hYδ : Y ⊆ relativeConstructibleHierarchy A δ := fun z hz ↦
    hTrans.transitive X hXδ z ((hY z).mp hz).1
  have hDef : Y ∈ definablePowerSet (relativeConstructibleHierarchy A δ) := by
    apply mem_definablePowerSet_of_evalInSet (relSepFormula φ) (X :> e)
      (Fin.cases hXδ heδ) hYδ
    intro z hz
    have hφ := hRef (z :> e) (Fin.cases hz heδ)
    exact (hY z).trans ((and_congr Iff.rfl hφ.symm).trans
      (relSepFormula_eval (relativeConstructibleHierarchy A δ) X φ e hXδ heδ z hz).symm)
  refine ⟨Y, ⟨succ δ, hδ.1.succ, ?_⟩, hY⟩
  rw [relativeConstructibleHierarchy_succ A hδ.1]
  exact definablePowerSet_subset_relativeDefinablePowerSet hTrans _ hDef

theorem exists_relativeConstructible_replacement (A : V) {n : ℕ}
    (φ : Semisentence ℒₛₑₜ (n + 2)) (e : Fin n → V)
    (he : ∀ i, IsRelativeConstructible A (e i)) {X : V} (hX : IsRelativeConstructible A X)
    (hUnique : ∀ x ∈ X, ∃! y : V, IsRelativeConstructible A y ∧
      evalInClass (IsRelativeConstructible A) (x :> y :> e) φ) :
    ∃ Y : V, IsRelativeConstructible A Y ∧ ∀ y : V,
      y ∈ Y ↔ IsRelativeConstructible A y ∧ ∃ x ∈ X,
        evalInClass (IsRelativeConstructible A) (x :> y :> e) φ := by
  let R (x y : V) : Prop := IsRelativeConstructible A y ∧
    evalInClass (IsRelativeConstructible A) (x :> y :> e) φ
  have hEval : ℒₛₑₜ-relation[V]
      (fun x y ↦ evalInClass (IsRelativeConstructible A) (x :> y :> e) φ) := by
    apply Language.Definable.substitution
      (evalInClass_definable (IsRelativeConstructible A) (IsRelativeConstructible.definable A) φ)
    intro i
    exact Fin.cases (Language.DefinableFunction.projection 0)
      (fun j ↦ Fin.cases (Language.DefinableFunction.projection 1)
        (fun k ↦ Language.DefinableFunction.const (e k)) j) i
  have hR : ℒₛₑₜ-relation[V] R := by
    unfold R
    exact (Language.DefinablePred.comp (P := IsRelativeConstructible A)
      (Language.DefinableFunction.projection 1)).and hEval
  obtain ⟨f, hf, hDomain, hGraph⟩ :=
    replacement_graph_exists_on_of_definableRelation X R hR hUnique
  letI := hf
  have hRangeSpec (y : V) : y ∈ range f ↔ IsRelativeConstructible A y ∧
      ∃ x ∈ X, evalInClass (IsRelativeConstructible A) (x :> y :> e) φ := by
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
  obtain ⟨α, hα, hBound⟩ := exists_relativeConstructibleHierarchy_stage_of_subset A
    (X := range f) (fun y hy ↦ ((hRangeSpec y).mp hy).1)
  obtain ⟨Y, hYRel, hY⟩ := exists_relativeConstructible_separation A
    (relationalImageFormula φ) (X :> e) (Fin.cases hX he)
    (isRelativeConstructible_relativeConstructibleHierarchy A hα)
  have hEq : Y = range f := by
    apply mem_ext
    intro y
    constructor
    · intro hy
      obtain ⟨hyStage, hyImage⟩ := (hY y).mp hy
      have hyRel := isRelativeConstructible_of_mem_relativeConstructibleHierarchy hα hyStage
      obtain ⟨x, _hxRel, hxX, hφ⟩ :=
        (evalInClass_relationalImageFormula (relativeConstructibleClass A)
          φ X e hX he y hyRel).mp hyImage
      exact (hRangeSpec y).mpr ⟨hyRel, x, hxX, hφ⟩
    · intro hy
      obtain ⟨hyRel, x, hxX, hφ⟩ := (hRangeSpec y).mp hy
      apply (hY y).mpr
      exact ⟨hBound y hy,
        (evalInClass_relationalImageFormula (relativeConstructibleClass A)
          φ X e hX he y hyRel).mpr ⟨x, hX.mem hxX, hxX, hφ⟩⟩
  exact ⟨range f, hEq ▸ hYRel, hRangeSpec⟩

/-! ### Zermelo and ZF Satisfaction in `L[A]` -/

theorem relativeConstructible_modelsSeparation (A : V) (φ : SyntacticSemiformula ℒₛₑₜ 1) :
    (RelativeConstructible V A) ⊧ₘ Axiom.separationSchema φ := by
  let M := RelativeConstructible V A
  let P (ε : ℕ → M) (x : M) : Prop := Semiformula.Evalm M ![x] ε φ
  suffices ∀ (ε : ℕ → M) (X : M), ∃ Y : M,
      ∀ z : M, z ∈ Y ↔ z ∈ X ∧ P ε z by
    simpa [M, models_iff, Axiom.separationSchema, Matrix.constant_eq_singleton, P] using this
  intro ε X
  let p : Fin φ.fvSup → M := fun i ↦ ε i.val
  have hBridge (z : M) : P ε z ↔
      evalInClass (IsRelativeConstructible A) (z.val :> (Subtype.val ∘ p))
        (Semiformula.captureParameters φ) := by
    have hCapture := Semiformula.eval_captureParameters (standardStructure M) φ ![z] ε
    have hClass := relativeConstructible_eval_iff A (Semiformula.captureParameters φ)
      (Matrix.appendr ![z] p)
    simpa only [Matrix.appendr_cons, Matrix.appendr_nil, Matrix.comp_vecCons'', p, P] using
      hCapture.symm.trans hClass
  obtain ⟨Y, hY, hMem⟩ := exists_relativeConstructible_separation A
    (Semiformula.captureParameters φ) (Subtype.val ∘ p) (fun i ↦ (p i).property) X.property
  refine ⟨⟨Y, hY⟩, ?_⟩
  intro z
  exact (hMem z.val).trans (and_congr Iff.rfl (hBridge z).symm)

/-- The relative constructible class `L[A]` satisfies all Zermelo axioms. -/
theorem relativeConstructible_modelsZermelo (A : V) : (RelativeConstructible V A) ⊧ₘ* 𝗭 := by
  let M := RelativeConstructible V A
  have hSub (x y : M) : x ⊆ y ↔ x.val ⊆ y.val :=
    subset_subtype_iff (relativeConstructibleClass_isTransitive A) x y
  refine ⟨?_⟩
  intro φ hφ
  cases hφ with
  | axiom_of_equality φ hφ =>
    have hEq : M ⊧ₘ* (𝗘𝗤 : Theory ℒₛₑₜ) := inferInstance
    exact modelsTheory_iff.mp hEq hφ
  | axiom_of_empty_set =>
    suffices ∃ e : M, ∀ y : M, y ∉ e by simpa [M, models_iff, Axiom.empty] using this
    exact ⟨⟨∅, isRelativeConstructible_empty A⟩, fun y hy ↦ not_mem_empty (x := y.val) hy⟩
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
    refine ⟨⟨doubleton x.val y.val, x.property.doubleton y.property⟩, ?_⟩
    intro w
    change w.val ∈ doubleton x.val y.val ↔ w = x ∨ w = y
    rw [mem_doubleton_iff]
    exact or_congr Subtype.val_injective.eq_iff Subtype.val_injective.eq_iff
  | axiom_of_union =>
    suffices ∀ x : M, ∃ y : M, ∀ z : M, z ∈ y ↔ ∃ w : M, w ∈ x ∧ z ∈ w by
      simpa [M, models_iff, Axiom.union] using this
    intro x
    refine ⟨⟨⋃ˢ x.val, x.property.sUnion⟩, ?_⟩
    intro z
    constructor
    · intro hz
      obtain ⟨w, hwx, hzw⟩ := mem_sUnion_iff.mp hz
      exact ⟨⟨w, x.property.mem hwx⟩, hwx, hzw⟩
    · rintro ⟨w, hwx, hzw⟩
      exact mem_sUnion_iff.mpr ⟨w.val, hwx, hzw⟩
  | axiom_of_power_set =>
    suffices ∀ x : M, ∃ y : M, ∀ z : M, z ∈ y ↔ z ⊆ x by
      simpa [M, models_iff, Axiom.power, isSubsetOf, subset_def, closedSetTermIndex] using this
    intro x
    refine ⟨⟨relativeConstructiblePower A x.val, x.property.relativeConstructiblePower⟩, ?_⟩
    intro z
    exact (mem_relativeConstructiblePower_iff_of_relativeConstructible z.property).trans
      (hSub z x).symm
  | axiom_of_infinity =>
    suffices ∃ I : M,
        (∀ e : M, (∀ y : M, y ∉ e) → e ∈ I) ∧
        ∀ x : M, x ∈ I → ∀ x' : M,
          (∀ z : M, z ∈ x' ↔ z = x ∨ z ∈ x) → x' ∈ I by
      simpa [M, models_iff, Axiom.infinity, val_isSucc_iff, IsEmpty, closedSetTermIndex] using this
    refine ⟨⟨ω, isRelativeConstructible_omega A⟩, ?_, ?_⟩
    · intro e he
      have heZero : e.val = ∅ := subset_empty_iff_eq_empty.mp (by
        intro z hz
        exact False.elim (he ⟨z, e.property.mem hz⟩ hz))
      change e.val ∈ (ω : V)
      simpa only [heZero, zero_def] using (zero_mem_ω (V := V))
    · intro x hx x' hSucc
      have hSuccVal : x'.val = succ x.val := by
        ext z
        constructor
        · intro hz
          rcases (hSucc ⟨z, x'.property.mem hz⟩).mp hz with he | hz
          · exact mem_succ_iff.mpr (Or.inl (congrArg Subtype.val he))
          · exact mem_succ_iff.mpr (Or.inr hz)
        · intro hz
          rcases mem_succ_iff.mp hz with he | hz
          · subst z
            exact (hSucc x).mpr (Or.inl rfl)
          · exact (hSucc ⟨z, x.property.mem hz⟩).mpr (Or.inr hz)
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
    exact ⟨⟨y, x.property.mem hyx⟩, hyx, fun z hz ↦ hMin z.val hz⟩
  | axiom_of_separation φ => exact relativeConstructible_modelsSeparation A φ

theorem relativeConstructible_modelsReplacement (A : V) (φ : SyntacticSemiformula ℒₛₑₜ 2) :
    (RelativeConstructible V A) ⊧ₘ Axiom.replacementSchema φ := by
  let M := RelativeConstructible V A
  let P (ε : ℕ → M) (x y : M) : Prop := Semiformula.Evalm M ![x, y] ε φ
  suffices ∀ ε : ℕ → M, (∀ x : M, ∃! y : M, P ε x y) →
      ∀ X : M, ∃ Y : M, ∀ y : M, y ∈ Y ↔ ∃ x : M, x ∈ X ∧ P ε x y by
    simpa [M, models_iff, Axiom.replacementSchema, Matrix.constant_eq_singleton,
      Matrix.comp_vecCons', P] using this
  intro ε hUnique X
  let p : Fin φ.fvSup → M := fun i ↦ ε i.val
  have hBridge (x y : M) : P ε x y ↔
      evalInClass (IsRelativeConstructible A) (x.val :> y.val :> (Subtype.val ∘ p))
        (Semiformula.captureParameters φ) := by
    have hCapture := Semiformula.eval_captureParameters (standardStructure M) φ ![x, y] ε
    have hClass := relativeConstructible_eval_iff A (Semiformula.captureParameters φ)
      (Matrix.appendr ![x, y] p)
    simpa only [Matrix.appendr_cons, Matrix.appendr_nil, Matrix.comp_vecCons'', p, P] using
      hCapture.symm.trans hClass
  have hUniqueAmbient : ∀ x ∈ X.val, ∃! y : V, IsRelativeConstructible A y ∧
      evalInClass (IsRelativeConstructible A) (x :> y :> (Subtype.val ∘ p))
        (Semiformula.captureParameters φ) := by
    intro x hx
    let xM : M := ⟨x, X.property.mem hx⟩
    obtain ⟨y, hy, hyUnique⟩ := hUnique xM
    refine ⟨y.val, ⟨y.property, (hBridge xM y).mp hy⟩, ?_⟩
    rintro z ⟨hz, hφ⟩
    exact congrArg Subtype.val (hyUnique ⟨z, hz⟩ ((hBridge xM ⟨z, hz⟩).mpr hφ))
  obtain ⟨Y, hY, hSpec⟩ := exists_relativeConstructible_replacement A
    (Semiformula.captureParameters φ) (Subtype.val ∘ p) (fun i ↦ (p i).property)
    X.property hUniqueAmbient
  refine ⟨⟨Y, hY⟩, ?_⟩
  intro y
  constructor
  · intro hy
    obtain ⟨_, x, hx, hφ⟩ := (hSpec y.val).mp hy
    let xM : M := ⟨x, X.property.mem hx⟩
    exact ⟨xM, hx, (hBridge xM y).mpr hφ⟩
  · rintro ⟨x, hx, hφ⟩
    exact (hSpec y.val).mpr ⟨y.property, x.val, hx, (hBridge x y).mp hφ⟩

/-- The relative constructible class `L[A]` is a model of `ZF` (working in ambient `ZF`). -/
theorem relativeConstructible_modelsZF (A : V) : (RelativeConstructible V A) ⊧ₘ* 𝗭𝗙 := by
  have hZ {φ : Sentence ℒₛₑₜ} (hφ : φ ∈ 𝗭) : (RelativeConstructible V A) ⊧ₘ φ :=
    modelsTheory_iff.mp (relativeConstructible_modelsZermelo A) hφ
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
  | axiom_of_replacement φ => exact relativeConstructible_modelsReplacement A φ

theorem relativeConstructible_evalInClass_ZF (A : V) {σ : Sentence ℒₛₑₜ} (hσ : σ ∈ 𝗭𝗙) :
    evalInClass (IsRelativeConstructible A) ![] σ :=
  (relativeConstructible_modelsSentence_iff A σ).mp
    (modelsTheory_iff.mp (relativeConstructible_modelsZF A) hσ)

end LO.FirstOrder.SetTheory
