module

public import Foundation.FirstOrder.SetTheory.HereditarilyOrdinalDefinable
public import Foundation.FirstOrder.SetTheory.ConstructibleOverMinimality
public import Foundation.FirstOrder.SetTheory.WellOrdering
public import Foundation.FirstOrder.SetTheory.BoundedSetPredicates
public import Foundation.FirstOrder.SetTheory.BoundedSetEvaluation
public import Foundation.FirstOrder.SetTheory.ClassEvaluationSubstitution
public import Foundation.FirstOrder.SetTheory.FormulaParameterCapture

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-! ### `HOD ⊧ ZFC`

We prove that in any ambient model of pure `ZF`:
1. **`HOD ⊧ ZF`**: follows directly from transitivity of `HOD`, closure of `HOD` under the
   ten Gödel operations (`hod_isClosedUnderGodelOperations`), and `V_α ∩ HOD ∈ HOD`
   (`hodStage_mem_hod`) via Lévy reflection along the continuous transitive chain
   `α ↦ V_α ∩ HOD`.
2. **`HOD ⊧ AC`**: for every ordinal `α`, restricting the canonical class injection
   `odOrdinalIndex : OD ↪ Ord` to `hodStage α = V_α ∩ HOD` produces a function
   `hodOrderInjection α` definable with the single ordinal parameter `α` whose elements
   (and hence transitive closure) lie in `HOD`; therefore `hodOrderInjection α ∈ HOD`,
   witnessing a well-ordering of every set inside `HOD`. -/

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-! ### Relative Power Set, Separation, and Replacement in `HOD` -/

/-- The relative power set `℘(X) ∩ HOD`. -/
noncomputable def hodPower (X : V) : V :=
  sep (℘ X) (IsHereditarilyOrdinalDefinable (V := V)) IsHereditarilyOrdinalDefinable.definable

@[simp] theorem mem_hodPower {X Y : V} :
    Y ∈ hodPower X ↔ Y ⊆ X ∧ IsHereditarilyOrdinalDefinable Y := by
  simp only [hodPower, mem_sep_iff, mem_power_iff]

theorem mem_hodPower_iff_of_hod {X Y : V} (hY : IsHereditarilyOrdinalDefinable Y) :
    Y ∈ hodPower X ↔ Y ⊆ X := by
  simp only [mem_hodPower, hY, and_true]

theorem IsHereditarilyOrdinalDefinable.hodPower {X : V}
    (hX : IsHereditarilyOrdinalDefinable X) :
    IsHereditarilyOrdinalDefinable (SetTheory.hodPower X) := by
  have hSubStage : SetTheory.hodPower X ⊆ hodStage (succ (rank X)) := by
    intro Y hY
    obtain ⟨hYX, hYH⟩ := mem_hodPower.mp hY
    apply mem_hodStage.mpr
    refine ⟨?_, hYH⟩
    rw [cumulativeHierarchy_succ (rank_isOrdinal X)]
    exact mem_power_iff.mpr (subset_trans hYX (subset_cumulativeHierarchy_rank X))
  obtain ⟨P, hPH, hPSpec⟩ := hod_isClosedUnderGodelOperations.exists_bounded_separation
    isSubsetOf isSubsetOf_membershipBounded
    (hodStage_mem_hod (rank_isOrdinal X).succ) ![X]
    (Fin.cases hX (fun i ↦ Fin.elim0 i))
  have hEq : P = SetTheory.hodPower X := by
    apply mem_ext
    intro Y
    rw [hPSpec Y, mem_hodPower]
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
    exact ⟨fun ⟨hYStage, hYX⟩ ↦ ⟨hYX, (mem_hodStage.mp hYStage).2⟩,
      fun ⟨hYX, hYH⟩ ↦ ⟨hSubStage Y (mem_hodPower.mpr ⟨hYX, hYH⟩), hYX⟩⟩
  exact hEq ▸ hPH

private def hodSepBoundEmbedding (n : ℕ) : Fin (n + 1) → Fin (n + 2) :=
  Fin.cases 0 (fun i ↦ i.succ.succ)

private def hodSepFormula {n : ℕ} (φ : Semisentence ℒₛₑₜ (n + 1)) :
    Semisentence ℒₛₑₜ (n + 2) :=
  (.rel Language.Set.Rel.mem ![#0, #1]) ⋏
    ((Rew.map (hodSepBoundEmbedding n) (id : Empty → Empty)) ▹ φ)

omit [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙] in
private theorem evalInSet_hodSepBoundMap {n m : ℕ} (M : V)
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
private theorem hodSepFormula_eval {n : ℕ} (M X : V)
    (φ : Semisentence ℒₛₑₜ (n + 1)) (e : Fin n → V)
    (hX : X ∈ M) (he : ∀ i, e i ∈ M) (z : V) (hz : z ∈ M) :
    evalInSet M (z :> X :> e) Empty.elim (hodSepFormula φ) ↔
      z ∈ X ∧ evalInSet M (z :> e) Empty.elim φ := by
  have hTuple : (z :> X :> e) ∘ hodSepBoundEmbedding n = (z :> e) := by
    funext i
    exact Fin.cases rfl (fun _ ↦ rfl) i
  change (evalInSet M (z :> X :> e) Empty.elim (.rel Language.Set.Rel.mem ![#0, #1]) ∧
    evalInSet M (z :> X :> e) Empty.elim
      ((Rew.map (hodSepBoundEmbedding n) (id : Empty → Empty)) ▹ φ)) ↔ _
  rw [evalInSet_rel_iff, evalInSet_hodSepBoundMap M φ (hodSepBoundEmbedding n)
    (z :> X :> e) (Fin.cases hz (Fin.cases hX he)), hTuple]
  rfl

private theorem exists_hodStage_of_finite {n : ℕ}
    (e : Fin n → V) (he : ∀ i, IsHereditarilyOrdinalDefinable (e i)) :
    ∃ α : V, IsOrdinal α ∧ ∀ i, e i ∈ hodStage α := by
  induction n with
  | zero => exact ⟨0, IsOrdinal.zero, fun i ↦ Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨β, hβ, hTail⟩ := ih (fun i ↦ e i.succ) (fun i ↦ he i.succ)
    have hα0 : IsOrdinal (succ (rank (e 0))) := (rank_isOrdinal (e 0)).succ
    have hMax := ordinalMax_isOrdinal hα0 hβ
    refine ⟨ordinalMax (succ (rank (e 0))) β, hMax, fun i ↦ ?_⟩
    exact Fin.cases
      (hodStage_mono hα0 hMax (subset_union_left _ _) _
        (mem_hodStage.mpr ⟨mem_cumulativeHierarchy_succ_rank (e 0), he 0⟩))
      (fun j ↦ hodStage_mono hβ hMax (subset_union_right _ _) _ (hTail j)) i

theorem exists_hod_separation {n : ℕ}
    (φ : Semisentence ℒₛₑₜ (n + 1)) (e : Fin n → V)
    (he : ∀ i, IsHereditarilyOrdinalDefinable (e i))
    {X : V} (hX : IsHereditarilyOrdinalDefinable X) :
    ∃ Y : V, IsHereditarilyOrdinalDefinable Y ∧ ∀ z : V,
      z ∈ Y ↔ z ∈ X ∧ evalInClass (IsHereditarilyOrdinalDefinable (V := V)) (z :> e) φ := by
  obtain ⟨α, hα, hParams⟩ := exists_hodStage_of_finite (X :> e) (Fin.cases hX he)
  obtain ⟨δ, hδ, hStageSub, hReflect⟩ := exists_hodStage_reflecting_formula_limit φ
    (hodStage α) (fun x hx ↦ (mem_hodStage.mp hx).2)
  have hXδ : X ∈ hodStage δ := hStageSub X (hParams 0)
  have heδ (i : Fin n) : e i ∈ hodStage δ := hStageSub (e i) (hParams i.succ)
  obtain ⟨Y, hYH, hYSpec⟩ := hod_isClosedUnderGodelOperations.exists_setFormula_separation
    (hodSepFormula φ) (hodStage_mem_hod hδ.1) (X :> e) (Fin.cases hX he)
  refine ⟨Y, hYH, fun z ↦ ?_⟩
  rw [hYSpec z]
  constructor
  · rintro ⟨hzδ, hzEval⟩
    obtain ⟨hzX, hφδ⟩ := (hodSepFormula_eval (hodStage δ) X φ e hXδ heδ z hzδ).mp hzEval
    exact ⟨hzX, (hReflect (z :> e) (Fin.cases hzδ heδ)).mp hφδ⟩
  · rintro ⟨hzX, hφ⟩
    have hzδ : z ∈ hodStage δ := (hodStage_isTransitive hδ.1).transitive X hXδ z hzX
    exact ⟨hzδ, (hodSepFormula_eval (hodStage δ) X φ e hXδ heδ z hzδ).mpr
      ⟨hzX, (hReflect (z :> e) (Fin.cases hzδ heδ)).mpr hφ⟩⟩

theorem exists_hod_replacement {n : ℕ}
    (φ : Semisentence ℒₛₑₜ (n + 2)) (e : Fin n → V)
    (he : ∀ i, IsHereditarilyOrdinalDefinable (e i))
    {X : V} (hX : IsHereditarilyOrdinalDefinable X)
    (hUnique : ∀ x ∈ X, ∃! y : V, IsHereditarilyOrdinalDefinable y ∧
      evalInClass (IsHereditarilyOrdinalDefinable (V := V)) (x :> y :> e) φ) :
    ∃ Y : V, IsHereditarilyOrdinalDefinable Y ∧ ∀ y : V,
      y ∈ Y ↔ IsHereditarilyOrdinalDefinable y ∧ ∃ x ∈ X,
        evalInClass (IsHereditarilyOrdinalDefinable (V := V)) (x :> y :> e) φ := by
  let R (x y : V) : Prop := IsHereditarilyOrdinalDefinable y ∧
    evalInClass (IsHereditarilyOrdinalDefinable (V := V)) (x :> y :> e) φ
  have hEval : ℒₛₑₜ-relation[V]
      (fun x y ↦ evalInClass (IsHereditarilyOrdinalDefinable (V := V)) (x :> y :> e) φ) := by
    apply Language.Definable.substitution
      (evalInClass_definable (IsHereditarilyOrdinalDefinable (V := V))
        IsHereditarilyOrdinalDefinable.definable φ)
    intro i
    exact Fin.cases (Language.DefinableFunction.projection 0)
      (fun j ↦ Fin.cases (Language.DefinableFunction.projection 1)
        (fun k ↦ Language.DefinableFunction.const (e k)) j) i
  have hR : ℒₛₑₜ-relation[V] R := by
    unfold R
    exact (Language.DefinablePred.comp (P := IsHereditarilyOrdinalDefinable (V := V))
      (Language.DefinableFunction.projection 1)).and hEval
  obtain ⟨f, hf, hDomain, hGraph⟩ :=
    replacement_graph_exists_on_of_definableRelation X R hR hUnique
  letI := hf
  have hRangeSpec (y : V) : y ∈ range f ↔ IsHereditarilyOrdinalDefinable y ∧
      ∃ x ∈ X, evalInClass (IsHereditarilyOrdinalDefinable (V := V)) (x :> y :> e) φ := by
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
  obtain ⟨B, hBH, hBound⟩ := hod_almostUniversal
    (X := range f) (fun y hy ↦ ((hRangeSpec y).mp hy).1)
  obtain ⟨Y, hYH, hY⟩ := exists_hod_separation
    (relationalImageFormula φ) (X :> e) (Fin.cases hX he) hBH
  have hEq : Y = range f := by
    apply mem_ext
    intro y
    constructor
    · intro hy
      obtain ⟨hyB, hyImage⟩ := (hY y).mp hy
      have hyH := hBH.mem hyB
      obtain ⟨x, _, hxX, hφ⟩ :=
        (evalInClass_relationalImageFormula (hodClass (V := V))
          φ X e hX he y hyH).mp hyImage
      exact (hRangeSpec y).mpr ⟨hyH, x, hxX, hφ⟩
    · intro hy
      obtain ⟨hyH, x, hxX, hφ⟩ := (hRangeSpec y).mp hy
      exact (hY y).mpr ⟨hBound y hy,
        (evalInClass_relationalImageFormula (hodClass (V := V))
          φ X e hX he y hyH).mpr ⟨x, hX.mem hxX, hxX, hφ⟩⟩
  exact ⟨range f, hEq ▸ hYH, hRangeSpec⟩

/-! ### `HOD ⊧ ZF` -/

theorem hod_modelsSeparation (φ : SyntacticSemiformula ℒₛₑₜ 1) :
    (HereditarilyOrdinalDefinable V) ⊧ₘ Axiom.separationSchema φ := by
  let M := HereditarilyOrdinalDefinable V
  let P (ε : ℕ → M) (x : M) : Prop := Semiformula.Evalm M ![x] ε φ
  suffices ∀ (ε : ℕ → M) (X : M), ∃ Y : M,
      ∀ z : M, z ∈ Y ↔ z ∈ X ∧ P ε z by
    simpa [M, models_iff, Axiom.separationSchema, Matrix.constant_eq_singleton, P] using this
  intro ε X
  let p : Fin φ.fvSup → M := fun i ↦ ε i.val
  have hBridge (z : M) : P ε z ↔
      evalInClass (IsHereditarilyOrdinalDefinable (V := V)) (z.val :> (Subtype.val ∘ p))
        (Semiformula.captureParameters φ) := by
    have hCapture := Semiformula.eval_captureParameters (standardStructure M) φ ![z] ε
    have hClass := hod_eval_iff (V := V) (Semiformula.captureParameters φ)
      (Matrix.appendr ![z] p)
    simpa only [Matrix.appendr_cons, Matrix.appendr_nil, Matrix.comp_vecCons'', p, P] using
      hCapture.symm.trans hClass
  obtain ⟨Y, hY, hMem⟩ := exists_hod_separation
    (Semiformula.captureParameters φ) (Subtype.val ∘ p) (fun i ↦ (p i).property) X.property
  refine ⟨⟨Y, hY⟩, ?_⟩
  intro z
  exact (hMem z.val).trans (and_congr Iff.rfl (hBridge z).symm)

theorem hod_modelsZermelo : (HereditarilyOrdinalDefinable V) ⊧ₘ* 𝗭 := by
  let M := HereditarilyOrdinalDefinable V
  have hSub (x y : M) : x ⊆ y ↔ x.val ⊆ y.val :=
    subset_subtype_iff (hodClass_isTransitive (V := V)) x y
  refine ⟨?_⟩
  intro φ hφ
  cases hφ with
  | axiom_of_equality φ hφ =>
    have hEq : M ⊧ₘ* (𝗘𝗤 : Theory ℒₛₑₜ) := inferInstance
    exact modelsTheory_iff.mp hEq hφ
  | axiom_of_empty_set =>
    suffices ∃ e : M, ∀ y : M, y ∉ e by simpa [M, models_iff, Axiom.empty] using this
    exact ⟨⟨∅, isHereditarilyOrdinalDefinable_empty⟩, fun y hy ↦ not_mem_empty (x := y.val) hy⟩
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
    refine ⟨⟨⋃ˢ x.val, hod_isClosedUnderGodelOperations.sUnion x.property⟩, ?_⟩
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
    refine ⟨⟨hodPower x.val, x.property.hodPower⟩, ?_⟩
    intro z
    exact (mem_hodPower_iff_of_hod z.property).trans (hSub z x).symm
  | axiom_of_infinity =>
    suffices ∃ I : M,
        (∀ e : M, (∀ y : M, y ∉ e) → e ∈ I) ∧
        ∀ x : M, x ∈ I → ∀ x' : M,
          (∀ z : M, z ∈ x' ↔ z = x ∨ z ∈ x) → x' ∈ I by
      simpa [M, models_iff, Axiom.infinity, val_isSucc_iff, IsEmpty, closedSetTermIndex] using this
    refine ⟨⟨ω, isHereditarilyOrdinalDefinable_omega⟩, ?_, ?_⟩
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
  | axiom_of_separation φ => exact hod_modelsSeparation φ

theorem hod_modelsReplacement (φ : SyntacticSemiformula ℒₛₑₜ 2) :
    (HereditarilyOrdinalDefinable V) ⊧ₘ Axiom.replacementSchema φ := by
  let M := HereditarilyOrdinalDefinable V
  let P (ε : ℕ → M) (x y : M) : Prop := Semiformula.Evalm M ![x, y] ε φ
  suffices ∀ ε : ℕ → M, (∀ x : M, ∃! y : M, P ε x y) →
      ∀ X : M, ∃ Y : M, ∀ y : M, y ∈ Y ↔ ∃ x : M, x ∈ X ∧ P ε x y by
    simpa [M, models_iff, Axiom.replacementSchema, Matrix.constant_eq_singleton,
      Matrix.comp_vecCons', P] using this
  intro ε hUnique X
  let p : Fin φ.fvSup → M := fun i ↦ ε i.val
  have hBridge (x y : M) : P ε x y ↔
      evalInClass (IsHereditarilyOrdinalDefinable (V := V)) (x.val :> y.val :> (Subtype.val ∘ p))
        (Semiformula.captureParameters φ) := by
    have hCapture := Semiformula.eval_captureParameters (standardStructure M) φ ![x, y] ε
    have hClass := hod_eval_iff (V := V) (Semiformula.captureParameters φ)
      (Matrix.appendr ![x, y] p)
    simpa only [Matrix.appendr_cons, Matrix.appendr_nil, Matrix.comp_vecCons'', p, P] using
      hCapture.symm.trans hClass
  have hUniqueAmbient : ∀ x ∈ X.val, ∃! y : V, IsHereditarilyOrdinalDefinable y ∧
      evalInClass (IsHereditarilyOrdinalDefinable (V := V)) (x :> y :> (Subtype.val ∘ p))
        (Semiformula.captureParameters φ) := by
    intro x hx
    let xM : M := ⟨x, X.property.mem hx⟩
    obtain ⟨y, hy, hyUnique⟩ := hUnique xM
    refine ⟨y.val, ⟨y.property, (hBridge xM y).mp hy⟩, ?_⟩
    rintro z ⟨hz, hφ⟩
    exact congrArg Subtype.val (hyUnique ⟨z, hz⟩ ((hBridge xM ⟨z, hz⟩).mpr hφ))
  obtain ⟨Y, hY, hSpec⟩ := exists_hod_replacement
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

/-- **`HOD ⊧ ZF`**: in ambient pure `ZF`, the class `HOD` satisfies full `ZF`. -/
theorem hod_modelsZF : (HereditarilyOrdinalDefinable V) ⊧ₘ* 𝗭𝗙 := by
  have hZ {φ : Sentence ℒₛₑₜ} (hφ : φ ∈ 𝗭) : (HereditarilyOrdinalDefinable V) ⊧ₘ φ :=
    modelsTheory_iff.mp (hod_modelsZermelo (V := V)) hφ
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
  | axiom_of_replacement φ => exact hod_modelsReplacement φ

theorem hod_evalInClass_ZF {σ : Sentence ℒₛₑₜ} (hσ : σ ∈ 𝗭𝗙) :
    evalInClass (IsHereditarilyOrdinalDefinable (V := V)) ![] σ :=
  (hod_modelsSentence_iff σ).mp (modelsTheory_iff.mp (hod_modelsZF (V := V)) hσ)

/-! ### Ordinal Injection inside `HOD` and `HOD ⊧ ZFC` -/

/-- Restriction of the canonical class injection `odOrdinalIndex : OD ↪ Ord` to `V_α ∩ HOD`. -/
noncomputable def hodOrderInjection (α : V) : V :=
  classFunctionRestriction odOrdinalIndex odOrdinalIndex.definable (hodStage α)

instance hodOrderInjection.definable : ℒₛₑₜ-function₁[V] hodOrderInjection := by
  unfold hodOrderInjection
  definability

theorem mem_hodOrderInjection {α p : V} :
    p ∈ hodOrderInjection α ↔ ∃ x ∈ hodStage α, p = ⟨x, odOrdinalIndex x⟩ₖ :=
  mem_classFunctionRestriction

theorem kpair_mem_hodOrderInjection {α x ξ : V} :
    ⟨x, ξ⟩ₖ ∈ hodOrderInjection α ↔ x ∈ hodStage α ∧ ξ = odOrdinalIndex x :=
  kpair_mem_classFunctionRestriction

/-- Parameter-free binary formula specifying membership in `hodOrderInjection α` with the
single ordinal parameter `α`. -/
def hodOrderInjectionMem.dfn : Semisentence ℒₛₑₜ 2 := f“p α.
  ∃ x, ∃ ξ, !hodStageMem.dfn x α ∧ !IsODOrdinalIndex.dfn ξ x ∧ p = !kpair.dfn x ξ”

theorem eval_hodOrderInjectionMem {α : V} (hα : IsOrdinal α) (p : V) :
    (V ⊧/![p, α] hodOrderInjectionMem.dfn) ↔ p ∈ hodOrderInjection α := by
  have hRaw : (V ⊧/![p, α] hodOrderInjectionMem.dfn) ↔
      ∃ x ξ : V, (V ⊧/![x, α] hodStageMem.dfn) ∧ IsODOrdinalIndex ξ x ∧ p = ⟨x, ξ⟩ₖ := by
    simp [hodOrderInjectionMem.dfn]
  rw [hRaw, mem_hodOrderInjection]
  constructor
  · rintro ⟨x, ξ, hx, ⟨_, rfl⟩, rfl⟩
    exact ⟨x, (eval_hodStageMem hα x).mp hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    have hxH : IsHereditarilyOrdinalDefinable x := (mem_hodStage.mp hx).2
    exact ⟨x, odOrdinalIndex x, (eval_hodStageMem hα x).mpr hx, ⟨hxH.ordinalDefinable, rfl⟩, rfl⟩

/-- For every ordinal `α`, `hodOrderInjection α ∈ OD` (definable with parameter `α`). -/
theorem hodOrderInjection_isOrdinalDefinable {α : V} (hα : IsOrdinal α) :
    IsOrdinalDefinable (hodOrderInjection α) :=
  isOrdinalDefinable_of_defined_with_ordinal hα hodOrderInjectionMem.dfn
    (fun p ↦ (eval_hodOrderInjectionMem hα p).symm)

/-- For every ordinal `α`, `hodOrderInjection α ∈ HOD` (its elements are pairs `⟨x, ξ⟩ₖ`
of `HOD` sets and ordinals, so its entire transitive closure lies in `HOD`). -/
theorem hodOrderInjection_mem_hod {α : V} (hα : IsOrdinal α) :
    IsHereditarilyOrdinalDefinable (hodOrderInjection α) := by
  apply isHereditarilyOrdinalDefinable_of_od_of_subset (hodOrderInjection_isOrdinalDefinable hα)
  intro p hp
  obtain ⟨x, hxStage, rfl⟩ := mem_hodOrderInjection.mp hp
  have hxH : IsHereditarilyOrdinalDefinable x := (mem_hodStage.mp hxStage).2
  exact hxH.kpair
    (isHereditarilyOrdinalDefinable_of_isOrdinal (odOrdinalIndex_isOrdinal hxH.ordinalDefinable))

private noncomputable def hodPullbackOrder {W : Type*} [SetStructure W] [Nonempty W] [W ⊧ₘ* 𝗭]
    (X f : W) : W :=
  {p ∈ X ×ˢ X ; ∃ a ∈ X, ∃ b ∈ X, ∃ ξ η : W,
    p = ⟨a, b⟩ₖ ∧ ⟨a, ξ⟩ₖ ∈ f ∧ ⟨b, η⟩ₖ ∈ f ∧ ξ ∈ η}

section HODModel
attribute [local instance] hod_modelsZermelo hod_modelsZF
local instance : Nonempty (hodClass (V := V)) := hodNonempty
local instance : (hodClass (V := V)) ⊧ₘ* 𝗭 := hod_modelsZermelo
local instance : (hodClass (V := V)) ⊧ₘ* 𝗭𝗙 := hod_modelsZF

/-- Inside `HOD`, every set `X` admits an injection into the ordinals (`hodOrderInjection (rank X)`)
and is therefore well-orderable. -/
theorem hod_hasWellOrdering : HasWellOrdering (HereditarilyOrdinalDefinable V) := by
  intro X
  let M := HereditarilyOrdinalDefinable V
  let α : V := rank X.val
  have hα : IsOrdinal α := rank_isOrdinal X.val
  let fH : M := ⟨hodOrderInjection α, hodOrderInjection_mem_hod hα⟩
  have hKPair (a b : M) : (⟨a, b⟩ₖ : M).val = ⟨a.val, b.val⟩ₖ :=
    kpair_subtype_eq (U := hodClass (V := V)) hodClass_isTransitive a b
  let R : M := hodPullbackOrder X fH
  have hPairMem (a b : M) (ha : a ∈ X) (hb : b ∈ X) :
      ⟨a, b⟩ₖ ∈ R ↔ odOrdinalIndex a.val ∈ odOrdinalIndex b.val := by
    simp only [R, hodPullbackOrder, mem_sep_iff, kpair_mem_iff, ha, hb, true_and]
    constructor
    · rintro ⟨a', _, b', _, ξ, η, hEq, hfa, hfb, hξη⟩
      obtain ⟨rfl, rfl⟩ := kpair_iff.mp hEq
      have h1 : ⟨a.val, ξ.val⟩ₖ ∈ hodOrderInjection α := by
        rw [← hKPair]; exact hfa
      have h2 : ⟨b.val, η.val⟩ₖ ∈ hodOrderInjection α := by
        rw [← hKPair]; exact hfb
      rw [← (kpair_mem_hodOrderInjection.mp h1).2, ← (kpair_mem_hodOrderInjection.mp h2).2]
      exact hξη
    · intro hLt
      have haStage : a.val ∈ hodStage α :=
        mem_hodStage.mpr ⟨subset_cumulativeHierarchy_rank X.val a.val ha, a.property⟩
      have hbStage : b.val ∈ hodStage α :=
        mem_hodStage.mpr ⟨subset_cumulativeHierarchy_rank X.val b.val hb, b.property⟩
      let ξ : M := ⟨odOrdinalIndex a.val,
        isHereditarilyOrdinalDefinable_of_isOrdinal (odOrdinalIndex_isOrdinal a.property.ordinalDefinable)⟩
      let η : M := ⟨odOrdinalIndex b.val,
        isHereditarilyOrdinalDefinable_of_isOrdinal (odOrdinalIndex_isOrdinal b.property.ordinalDefinable)⟩
      refine ⟨a, ha, b, hb, ξ, η, rfl, ?_, ?_, hLt⟩
      · show (⟨a, ξ⟩ₖ : M).val ∈ hodOrderInjection α
        rw [hKPair]
        exact kpair_mem_hodOrderInjection.mpr ⟨haStage, rfl⟩
      · show (⟨b, η⟩ₖ : M).val ∈ hodOrderInjection α
        rw [hKPair]
        exact kpair_mem_hodOrderInjection.mpr ⟨hbStage, rfl⟩
  refine ⟨R, ⟨sep_subset, ?_, ?_, ?_⟩, ?_⟩
  · intro x hx hxx
    exact mem_irrefl _ ((hPairMem x x hx hx).mp hxx)
  · intro x hx y hy z hz hxy hyz
    exact (hPairMem x z hx hz).mpr
      ((odOrdinalIndex_isOrdinal z.property.ordinalDefinable).transitive _
        ((hPairMem y z hy hz).mp hyz) _ ((hPairMem x y hx hy).mp hxy))
  · intro x hx y hy
    rcases odLess_trichotomy x.property.ordinalDefinable y.property.ordinalDefinable with
      hLt | hEq | hGt
    · exact Or.inl ((hPairMem x y hx hy).mpr
        ((odOrdinalIndex_mem_iff x.property.ordinalDefinable y.property.ordinalDefinable).mp hLt))
    · exact Or.inr (Or.inl (Subtype.ext hEq))
    · exact Or.inr (Or.inr ((hPairMem y x hy hx).mpr
        ((odOrdinalIndex_mem_iff y.property.ordinalDefinable x.property.ordinalDefinable).mp hGt)))
  · intro A hAX hANe
    obtain ⟨a₀, ha₀⟩ := (ne_empty_iff_isNonempty.mp hANe).nonempty
    have hASubOD : ∀ u ∈ A.val, IsOrdinalDefinable u := fun u hu ↦
      (A.property.mem hu).ordinalDefinable
    obtain ⟨m, hmA, hMin⟩ :=
      odLess_isWellFoundedClassRelation.minimal A.val hASubOD ⟨a₀.val, ha₀⟩
    let mM : M := ⟨m, A.property.mem hmA⟩
    refine ⟨mM, hmA, fun a haA ↦ ?_⟩
    rcases odLess_trichotomy mM.property.ordinalDefinable a.property.ordinalDefinable with
      hLt | hEq | hGt
    · exact Or.inr ((hPairMem mM a (hAX mM hmA) (hAX a haA)).mpr
        ((odOrdinalIndex_mem_iff mM.property.ordinalDefinable a.property.ordinalDefinable).mp hLt))
    · exact Or.inl (Subtype.ext hEq.symm)
    · exact (hMin a.val haA hGt).elim

/-- Inside `HOD`, the Axiom of Choice holds. -/
theorem hod_hasChoice : HasChoice (HereditarilyOrdinalDefinable V) :=
  (hod_hasWellOrdering (V := V)).hasChoice

/-- **`HOD ⊧ ZFC`**: in any model of pure `ZF`, the class `HOD` satisfies full `ZFC`. -/
theorem hod_modelsZFC : (HereditarilyOrdinalDefinable V) ⊧ₘ* 𝗭𝗙𝗖 :=
  ModelsTheory.add_iff.mpr ⟨hod_modelsZF, models_AC_iff.mpr hod_hasChoice⟩

end HODModel

end LO.FirstOrder.SetTheory
