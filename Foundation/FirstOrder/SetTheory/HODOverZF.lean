module

public import Foundation.FirstOrder.SetTheory.HereditarilyOrdinalDefinableOver
public import Foundation.FirstOrder.SetTheory.HODFromZFC

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-! ### `HOD(A) ⊧ ZF`

For any set `A` in any model of pure `ZF`, the transitive class `HOD(A)` satisfies full `ZF`
(`hodOver_modelsZF`):
- Transitivity (`hodOverClass_isTransitive`),
- Closure under all ten Gödel operations (`hodOver_isClosedUnderGodelOperations`),
- `V_α ∩ HOD(A) ∈ HOD(A)` for every ordinal `α` (`hodOverStage_mem_hodOver`), yielding
  almost-universality and Lévy reflection along the continuous transitive chain
  `α ↦ V_α ∩ HOD(A)`. -/

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-! ### Relative Power Set, Separation, and Replacement in `HOD(A)` -/

/-- The relative power set `℘(X) ∩ HOD(A)`. -/
noncomputable def hodOverPower (A X : V) : V :=
  sep (℘ X) (IsHereditarilyOrdinalDefinableOver A) (IsHereditarilyOrdinalDefinableOver.definable A)

@[simp] theorem mem_hodOverPower {A X Y : V} :
    Y ∈ hodOverPower A X ↔ Y ⊆ X ∧ IsHereditarilyOrdinalDefinableOver A Y := by
  simp only [hodOverPower, mem_sep_iff, mem_power_iff]

theorem mem_hodOverPower_iff_of_hodOver {A X Y : V}
    (hY : IsHereditarilyOrdinalDefinableOver A Y) :
    Y ∈ hodOverPower A X ↔ Y ⊆ X := by
  simp only [mem_hodOverPower, hY, and_true]

theorem IsHereditarilyOrdinalDefinableOver.hodOverPower {A X : V}
    (hX : IsHereditarilyOrdinalDefinableOver A X) :
    IsHereditarilyOrdinalDefinableOver A (SetTheory.hodOverPower A X) := by
  have hSubStage : SetTheory.hodOverPower A X ⊆ hodOverStage A (succ (rank X)) := by
    intro Y hY
    obtain ⟨hYX, hYH⟩ := mem_hodOverPower.mp hY
    apply mem_hodOverStage.mpr
    refine ⟨?_, hYH⟩
    rw [cumulativeHierarchy_succ (rank_isOrdinal X)]
    exact mem_power_iff.mpr (subset_trans hYX (subset_cumulativeHierarchy_rank X))
  obtain ⟨P, hPH, hPSpec⟩ := (hodOver_isClosedUnderGodelOperations A).exists_bounded_separation
    isSubsetOf isSubsetOf_membershipBounded
    (hodOverStage_mem_hodOver A (rank_isOrdinal X).succ) ![X]
    (Fin.cases hX (fun i ↦ Fin.elim0 i))
  have hEq : P = SetTheory.hodOverPower A X := by
    apply mem_ext
    intro Y
    rw [hPSpec Y, mem_hodOverPower]
    have hSubEval : Semiformula.Evalbm V (Y :> ![X]) isSubsetOf ↔ Y ⊆ X := by
      have hVec : (Y :> ![X]) = ![Y, X] := by
        funext i
        cases i using Fin.cases with
        | zero => rfl
        | succ j =>
          cases j using Fin.cases with
          | zero => rfl
          | succ k => exact Fin.elim0 k
      rw [hVec]
      exact Defined.eval_iff (M := V) (φ := isSubsetOf) ![Y, X]
    rw [hSubEval]
    exact ⟨fun ⟨hYStage, hYX⟩ ↦ ⟨hYX, (mem_hodOverStage.mp hYStage).2⟩,
      fun ⟨hYX, hYH⟩ ↦ ⟨hSubStage Y (mem_hodOverPower.mpr ⟨hYX, hYH⟩), hYX⟩⟩
  exact hEq ▸ hPH

private def hodOverSepBoundEmbedding (n : ℕ) : Fin (n + 1) → Fin (n + 2) :=
  Fin.cases 0 (fun i ↦ i.succ.succ)

private def hodOverSepFormula {n : ℕ} (φ : Semisentence ℒₛₑₜ (n + 1)) :
    Semisentence ℒₛₑₜ (n + 2) :=
  (.rel Language.Set.Rel.mem ![#0, #1]) ⋏
    ((Rew.map (hodOverSepBoundEmbedding n) (id : Empty → Empty)) ▹ φ)

omit [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙] in
private theorem evalInSet_hodOverSepBoundMap {n m : ℕ} (M : V)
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
private theorem hodOverSepFormula_eval {n : ℕ} (M X : V)
    (φ : Semisentence ℒₛₑₜ (n + 1)) (e : Fin n → V)
    (hX : X ∈ M) (he : ∀ i, e i ∈ M) (z : V) (hz : z ∈ M) :
    evalInSet M (z :> X :> e) Empty.elim (hodOverSepFormula φ) ↔
      z ∈ X ∧ evalInSet M (z :> e) Empty.elim φ := by
  have hTuple : (z :> X :> e) ∘ hodOverSepBoundEmbedding n = (z :> e) := by
    funext i
    exact Fin.cases rfl (fun _ ↦ rfl) i
  change (evalInSet M (z :> X :> e) Empty.elim (.rel Language.Set.Rel.mem ![#0, #1]) ∧
    evalInSet M (z :> X :> e) Empty.elim
      ((Rew.map (hodOverSepBoundEmbedding n) (id : Empty → Empty)) ▹ φ)) ↔ _
  rw [evalInSet_rel_iff, evalInSet_hodOverSepBoundMap M φ (hodOverSepBoundEmbedding n)
    (z :> X :> e) (Fin.cases hz (Fin.cases hX he)), hTuple]
  rfl

private theorem exists_hodOverStage_of_finite (A : V) {n : ℕ}
    (e : Fin n → V) (he : ∀ i, IsHereditarilyOrdinalDefinableOver A (e i)) :
    ∃ α : V, IsOrdinal α ∧ ∀ i, e i ∈ hodOverStage A α := by
  induction n with
  | zero => exact ⟨0, IsOrdinal.zero, fun i ↦ Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨β, hβ, hTail⟩ := ih (fun i ↦ e i.succ) (fun i ↦ he i.succ)
    have hα0 : IsOrdinal (succ (rank (e 0))) := (rank_isOrdinal (e 0)).succ
    have hMax := ordinalMax_isOrdinal hα0 hβ
    refine ⟨ordinalMax (succ (rank (e 0))) β, hMax, fun i ↦ ?_⟩
    exact Fin.cases
      (hodOverStage_mono A hα0 hMax (subset_union_left _ _) _
        (mem_hodOverStage.mpr ⟨mem_cumulativeHierarchy_succ_rank (e 0), he 0⟩))
      (fun j ↦ hodOverStage_mono A hβ hMax (subset_union_right _ _) _ (hTail j)) i

theorem exists_hodOver_separation (A : V) {n : ℕ}
    (φ : Semisentence ℒₛₑₜ (n + 1)) (e : Fin n → V)
    (he : ∀ i, IsHereditarilyOrdinalDefinableOver A (e i))
    {X : V} (hX : IsHereditarilyOrdinalDefinableOver A X) :
    ∃ Y : V, IsHereditarilyOrdinalDefinableOver A Y ∧ ∀ z : V,
      z ∈ Y ↔ z ∈ X ∧ evalInClass (IsHereditarilyOrdinalDefinableOver A) (z :> e) φ := by
  obtain ⟨α, hα, hParams⟩ := exists_hodOverStage_of_finite A (X :> e) (Fin.cases hX he)
  obtain ⟨δ, hδ, hStageSub, hReflect⟩ := exists_hodOverStage_reflecting_formula_limit A φ
    (hodOverStage A α) (fun x hx ↦ (mem_hodOverStage.mp hx).2)
  have hXδ : X ∈ hodOverStage A δ := hStageSub X (hParams 0)
  have heδ (i : Fin n) : e i ∈ hodOverStage A δ := hStageSub (e i) (hParams i.succ)
  obtain ⟨Y, hYH, hYSpec⟩ := (hodOver_isClosedUnderGodelOperations A).exists_setFormula_separation
    (hodOverSepFormula φ) (hodOverStage_mem_hodOver A hδ.1) (X :> e) (Fin.cases hX he)
  refine ⟨Y, hYH, fun z ↦ ?_⟩
  rw [hYSpec z]
  constructor
  · rintro ⟨hzδ, hzEval⟩
    obtain ⟨hzX, hφδ⟩ := (hodOverSepFormula_eval (hodOverStage A δ) X φ e hXδ heδ z hzδ).mp hzEval
    exact ⟨hzX, (hReflect (z :> e) (Fin.cases hzδ heδ)).mp hφδ⟩
  · rintro ⟨hzX, hφ⟩
    have hzδ : z ∈ hodOverStage A δ := (hodOverStage_isTransitive A hδ.1).transitive X hXδ z hzX
    exact ⟨hzδ, (hodOverSepFormula_eval (hodOverStage A δ) X φ e hXδ heδ z hzδ).mpr
      ⟨hzX, (hReflect (z :> e) (Fin.cases hzδ heδ)).mpr hφ⟩⟩

theorem exists_hodOver_replacement (A : V) {n : ℕ}
    (φ : Semisentence ℒₛₑₜ (n + 2)) (e : Fin n → V)
    (he : ∀ i, IsHereditarilyOrdinalDefinableOver A (e i))
    {X : V} (hX : IsHereditarilyOrdinalDefinableOver A X)
    (hUnique : ∀ x ∈ X, ∃! y : V, IsHereditarilyOrdinalDefinableOver A y ∧
      evalInClass (IsHereditarilyOrdinalDefinableOver A) (x :> y :> e) φ) :
    ∃ Y : V, IsHereditarilyOrdinalDefinableOver A Y ∧ ∀ y : V,
      y ∈ Y ↔ IsHereditarilyOrdinalDefinableOver A y ∧ ∃ x ∈ X,
        evalInClass (IsHereditarilyOrdinalDefinableOver A) (x :> y :> e) φ := by
  let R (x y : V) : Prop := IsHereditarilyOrdinalDefinableOver A y ∧
    evalInClass (IsHereditarilyOrdinalDefinableOver A) (x :> y :> e) φ
  have hEval : ℒₛₑₜ-relation[V]
      (fun x y ↦ evalInClass (IsHereditarilyOrdinalDefinableOver A) (x :> y :> e) φ) := by
    apply Language.Definable.substitution
      (evalInClass_definable (IsHereditarilyOrdinalDefinableOver A)
        (IsHereditarilyOrdinalDefinableOver.definable A) φ)
    intro i
    exact Fin.cases (Language.DefinableFunction.projection 0)
      (fun j ↦ Fin.cases (Language.DefinableFunction.projection 1)
        (fun k ↦ Language.DefinableFunction.const (e k)) j) i
  have hR : ℒₛₑₜ-relation[V] R := by
    unfold R
    exact (Language.DefinablePred.comp (P := IsHereditarilyOrdinalDefinableOver A)
      (Language.DefinableFunction.projection 1)).and hEval
  obtain ⟨f, hf, hDomain, hGraph⟩ :=
    replacement_graph_exists_on_of_definableRelation X R hR hUnique
  letI := hf
  have hRangeSpec (y : V) : y ∈ range f ↔ IsHereditarilyOrdinalDefinableOver A y ∧
      ∃ x ∈ X, evalInClass (IsHereditarilyOrdinalDefinableOver A) (x :> y :> e) φ := by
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
  obtain ⟨B, hBH, hBound⟩ := hodOver_almostUniversal A
    (X := range f) (fun y hy ↦ ((hRangeSpec y).mp hy).1)
  obtain ⟨Y, hYH, hY⟩ := exists_hodOver_separation A
    (relationalImageFormula φ) (X :> e) (Fin.cases hX he) hBH
  have hEq : Y = range f := by
    apply mem_ext
    intro y
    constructor
    · intro hy
      obtain ⟨hyB, hyImage⟩ := (hY y).mp hy
      have hyH := hBH.mem hyB
      obtain ⟨x, _, hxX, hφ⟩ :=
        (evalInClass_relationalImageFormula (hodOverClass A)
          φ X e hX he y hyH).mp hyImage
      exact (hRangeSpec y).mpr ⟨hyH, x, hxX, hφ⟩
    · intro hy
      obtain ⟨hyH, x, hxX, hφ⟩ := (hRangeSpec y).mp hy
      exact (hY y).mpr ⟨hBound y hy,
        (evalInClass_relationalImageFormula (hodOverClass A)
          φ X e hX he y hyH).mpr ⟨x, hX.mem hxX, hxX, hφ⟩⟩
  exact ⟨range f, hEq ▸ hYH, hRangeSpec⟩

/-! ### `HOD(A) ⊧ ZF` -/

theorem hodOver_modelsSeparation (A : V) (φ : SyntacticSemiformula ℒₛₑₜ 1) :
    (HereditarilyOrdinalDefinableOver V A) ⊧ₘ Axiom.separationSchema φ := by
  let M := HereditarilyOrdinalDefinableOver V A
  let P (ε : ℕ → M) (x : M) : Prop := Semiformula.Evalm M ![x] ε φ
  suffices ∀ (ε : ℕ → M) (X : M), ∃ Y : M,
      ∀ z : M, z ∈ Y ↔ z ∈ X ∧ P ε z by
    simpa [M, models_iff, Axiom.separationSchema, Matrix.constant_eq_singleton, P] using this
  intro ε X
  let p : Fin φ.fvSup → M := fun i ↦ ε i.val
  have hBridge (z : M) : P ε z ↔
      evalInClass (IsHereditarilyOrdinalDefinableOver A) (z.val :> (Subtype.val ∘ p))
        (Semiformula.captureParameters φ) := by
    have hCapture := Semiformula.eval_captureParameters (standardStructure M) φ ![z] ε
    have hClass := hodOver_eval_iff A (Semiformula.captureParameters φ)
      (Matrix.appendr ![z] p)
    simpa only [Matrix.appendr_cons, Matrix.appendr_nil, Matrix.comp_vecCons'', p, P] using
      hCapture.symm.trans hClass
  obtain ⟨Y, hY, hMem⟩ := exists_hodOver_separation A
    (Semiformula.captureParameters φ) (Subtype.val ∘ p) (fun i ↦ (p i).property) X.property
  refine ⟨⟨Y, hY⟩, ?_⟩
  intro z
  exact (hMem z.val).trans (and_congr Iff.rfl (hBridge z).symm)

theorem hodOver_modelsZermelo (A : V) : (HereditarilyOrdinalDefinableOver V A) ⊧ₘ* 𝗭 := by
  let M := HereditarilyOrdinalDefinableOver V A
  have hSub (x y : M) : x ⊆ y ↔ x.val ⊆ y.val :=
    subset_subtype_iff (hodOverClass_isTransitive A) x y
  refine ⟨?_⟩
  intro φ hφ
  cases hφ with
  | axiom_of_equality φ hφ =>
    have hEq : M ⊧ₘ* (𝗘𝗤 : Theory ℒₛₑₜ) := inferInstance
    exact modelsTheory_iff.mp hEq hφ
  | axiom_of_empty_set =>
    suffices ∃ e : M, ∀ y : M, y ∉ e by simpa [M, models_iff, Axiom.empty] using this
    exact ⟨⟨∅, isHereditarilyOrdinalDefinableOver_empty A⟩, fun y hy ↦ not_mem_empty (x := y.val) hy⟩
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
    refine ⟨⟨⋃ˢ x.val, (hodOver_isClosedUnderGodelOperations A).sUnion x.property⟩, ?_⟩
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
    refine ⟨⟨hodOverPower A x.val, x.property.hodOverPower⟩, ?_⟩
    intro z
    exact (mem_hodOverPower_iff_of_hodOver z.property).trans (hSub z x).symm
  | axiom_of_infinity =>
    suffices ∃ I : M,
        (∀ e : M, (∀ y : M, y ∉ e) → e ∈ I) ∧
        ∀ x : M, x ∈ I → ∀ x' : M,
          (∀ z : M, z ∈ x' ↔ z = x ∨ z ∈ x) → x' ∈ I by
      simpa [M, models_iff, Axiom.infinity, val_isSucc_iff, IsEmpty, closedSetTermIndex] using this
    refine ⟨⟨ω, isHereditarilyOrdinalDefinableOver_omega A⟩, ?_, ?_⟩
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
  | axiom_of_separation φ => exact hodOver_modelsSeparation A φ

theorem hodOver_modelsReplacement (A : V) (φ : SyntacticSemiformula ℒₛₑₜ 2) :
    (HereditarilyOrdinalDefinableOver V A) ⊧ₘ Axiom.replacementSchema φ := by
  let M := HereditarilyOrdinalDefinableOver V A
  let P (ε : ℕ → M) (x y : M) : Prop := Semiformula.Evalm M ![x, y] ε φ
  suffices ∀ ε : ℕ → M, (∀ x : M, ∃! y : M, P ε x y) →
      ∀ X : M, ∃ Y : M, ∀ y : M, y ∈ Y ↔ ∃ x : M, x ∈ X ∧ P ε x y by
    simpa [M, models_iff, Axiom.replacementSchema, Matrix.constant_eq_singleton,
      Matrix.comp_vecCons', P] using this
  intro ε hUnique X
  let p : Fin φ.fvSup → M := fun i ↦ ε i.val
  have hBridge (x y : M) : P ε x y ↔
      evalInClass (IsHereditarilyOrdinalDefinableOver A) (x.val :> y.val :> (Subtype.val ∘ p))
        (Semiformula.captureParameters φ) := by
    have hCapture := Semiformula.eval_captureParameters (standardStructure M) φ ![x, y] ε
    have hClass := hodOver_eval_iff A (Semiformula.captureParameters φ)
      (Matrix.appendr ![x, y] p)
    simpa only [Matrix.appendr_cons, Matrix.appendr_nil, Matrix.comp_vecCons'', p, P] using
      hCapture.symm.trans hClass
  have hUniqueAmbient : ∀ x ∈ X.val, ∃! y : V, IsHereditarilyOrdinalDefinableOver A y ∧
      evalInClass (IsHereditarilyOrdinalDefinableOver A) (x :> y :> (Subtype.val ∘ p))
        (Semiformula.captureParameters φ) := by
    intro x hx
    let xM : M := ⟨x, X.property.mem hx⟩
    obtain ⟨y, hy, hyUnique⟩ := hUnique xM
    refine ⟨y.val, ⟨y.property, (hBridge xM y).mp hy⟩, ?_⟩
    rintro z ⟨hz, hφ⟩
    exact congrArg Subtype.val (hyUnique ⟨z, hz⟩ ((hBridge xM ⟨z, hz⟩).mpr hφ))
  obtain ⟨Y, hY, hSpec⟩ := exists_hodOver_replacement A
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

/-- **`HOD(A) ⊧ ZF`**: for any set `A` in ambient pure `ZF`, `HOD(A)` satisfies full `ZF`. -/
theorem hodOver_modelsZF (A : V) : (HereditarilyOrdinalDefinableOver V A) ⊧ₘ* 𝗭𝗙 := by
  have hZ {φ : Sentence ℒₛₑₜ} (hφ : φ ∈ 𝗭) : (HereditarilyOrdinalDefinableOver V A) ⊧ₘ φ :=
    modelsTheory_iff.mp (hodOver_modelsZermelo A) hφ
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
  | axiom_of_replacement φ => exact hodOver_modelsReplacement A φ

theorem hodOver_evalInClass_ZF (A : V) {σ : Sentence ℒₛₑₜ} (hσ : σ ∈ 𝗭𝗙) :
    evalInClass (IsHereditarilyOrdinalDefinableOver A) ![] σ :=
  (hodOver_modelsSentence_iff A σ).mp (modelsTheory_iff.mp (hodOver_modelsZF A) hσ)

end LO.FirstOrder.SetTheory
