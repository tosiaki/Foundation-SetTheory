module

public import Foundation.FirstOrder.SetTheory.HereditarilyOrdinalDefinableFrom
public import Foundation.FirstOrder.SetTheory.HODZFC

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-! ### `HOD_A ⊧ ZFC`

For any set `A` in any model of pure `ZF`:
1. **`HOD_A ⊧ ZF`**: follows from transitivity of `HOD_A`, closure under all ten Gödel
   operations (`hodFrom_isClosedUnderGodelOperations`), and `V_α ∩ HOD_A ∈ HOD_A`
   (`hodFromStage_mem_hodFrom`) via Lévy reflection along the continuous transitive chain
   `α ↦ V_α ∩ HOD_A`.
2. **`HOD_A ⊧ AC`**: for every ordinal `α`, restricting `odFromOrdinalIndex A : OD_A ↪ Ord`
   to `hodFromStage A α = V_α ∩ HOD_A` gives a set `hodFromOrderInjection A α` definable from
   `(A, α)` whose elements (and transitive closure) lie in `HOD_A`, hence
   `hodFromOrderInjection A α ∈ HOD_A`, well-ordering every set inside `HOD_A`. -/

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-! ### Relative Power Set, Separation, and Replacement in `HOD_A` -/

/-- The relative power set `℘(X) ∩ HOD_A`. -/
noncomputable def hodFromPower (A X : V) : V :=
  sep (℘ X) (IsHereditarilyOrdinalDefinableFrom A) (IsHereditarilyOrdinalDefinableFrom.definable A)

@[simp] theorem mem_hodFromPower {A X Y : V} :
    Y ∈ hodFromPower A X ↔ Y ⊆ X ∧ IsHereditarilyOrdinalDefinableFrom A Y := by
  simp only [hodFromPower, mem_sep_iff, mem_power_iff]

theorem mem_hodFromPower_iff_of_hodFrom {A X Y : V}
    (hY : IsHereditarilyOrdinalDefinableFrom A Y) :
    Y ∈ hodFromPower A X ↔ Y ⊆ X := by
  simp only [mem_hodFromPower, hY, and_true]

theorem IsHereditarilyOrdinalDefinableFrom.hodFromPower {A X : V}
    (hX : IsHereditarilyOrdinalDefinableFrom A X) :
    IsHereditarilyOrdinalDefinableFrom A (SetTheory.hodFromPower A X) := by
  have hSubStage : SetTheory.hodFromPower A X ⊆ hodFromStage A (succ (rank X)) := by
    intro Y hY
    obtain ⟨hYX, hYH⟩ := mem_hodFromPower.mp hY
    apply mem_hodFromStage.mpr
    refine ⟨?_, hYH⟩
    rw [cumulativeHierarchy_succ (rank_isOrdinal X)]
    exact mem_power_iff.mpr (subset_trans hYX (subset_cumulativeHierarchy_rank X))
  obtain ⟨P, hPH, hPSpec⟩ := (hodFrom_isClosedUnderGodelOperations A).exists_bounded_separation
    isSubsetOf isSubsetOf_membershipBounded
    (hodFromStage_mem_hodFrom A (rank_isOrdinal X).succ) ![X]
    (Fin.cases hX (fun i ↦ Fin.elim0 i))
  have hEq : P = SetTheory.hodFromPower A X := by
    apply mem_ext
    intro Y
    rw [hPSpec Y, mem_hodFromPower]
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
    exact ⟨fun ⟨hYStage, hYX⟩ ↦ ⟨hYX, (mem_hodFromStage.mp hYStage).2⟩,
      fun ⟨hYX, hYH⟩ ↦ ⟨hSubStage Y (mem_hodFromPower.mpr ⟨hYX, hYH⟩), hYX⟩⟩
  exact hEq ▸ hPH

private def hodFromSepBoundEmbedding (n : ℕ) : Fin (n + 1) → Fin (n + 2) :=
  Fin.cases 0 (fun i ↦ i.succ.succ)

private def hodFromSepFormula {n : ℕ} (φ : Semisentence ℒₛₑₜ (n + 1)) :
    Semisentence ℒₛₑₜ (n + 2) :=
  (.rel Language.Set.Rel.mem ![#0, #1]) ⋏
    ((Rew.map (hodFromSepBoundEmbedding n) (id : Empty → Empty)) ▹ φ)

omit [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙] in
private theorem evalInSet_hodFromSepBoundMap {n m : ℕ} (M : V)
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
private theorem hodFromSepFormula_eval {n : ℕ} (M X : V)
    (φ : Semisentence ℒₛₑₜ (n + 1)) (e : Fin n → V)
    (hX : X ∈ M) (he : ∀ i, e i ∈ M) (z : V) (hz : z ∈ M) :
    evalInSet M (z :> X :> e) Empty.elim (hodFromSepFormula φ) ↔
      z ∈ X ∧ evalInSet M (z :> e) Empty.elim φ := by
  have hTuple : (z :> X :> e) ∘ hodFromSepBoundEmbedding n = (z :> e) := by
    funext i
    exact Fin.cases rfl (fun _ ↦ rfl) i
  change (evalInSet M (z :> X :> e) Empty.elim (.rel Language.Set.Rel.mem ![#0, #1]) ∧
    evalInSet M (z :> X :> e) Empty.elim
      ((Rew.map (hodFromSepBoundEmbedding n) (id : Empty → Empty)) ▹ φ)) ↔ _
  rw [evalInSet_rel_iff, evalInSet_hodFromSepBoundMap M φ (hodFromSepBoundEmbedding n)
    (z :> X :> e) (Fin.cases hz (Fin.cases hX he)), hTuple]
  rfl

private theorem exists_hodFromStage_of_finite (A : V) {n : ℕ}
    (e : Fin n → V) (he : ∀ i, IsHereditarilyOrdinalDefinableFrom A (e i)) :
    ∃ α : V, IsOrdinal α ∧ ∀ i, e i ∈ hodFromStage A α := by
  induction n with
  | zero => exact ⟨0, IsOrdinal.zero, fun i ↦ Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨β, hβ, hTail⟩ := ih (fun i ↦ e i.succ) (fun i ↦ he i.succ)
    have hα0 : IsOrdinal (succ (rank (e 0))) := (rank_isOrdinal (e 0)).succ
    have hMax := ordinalMax_isOrdinal hα0 hβ
    refine ⟨ordinalMax (succ (rank (e 0))) β, hMax, fun i ↦ ?_⟩
    exact Fin.cases
      (hodFromStage_mono A hα0 hMax (subset_union_left _ _) _
        (mem_hodFromStage.mpr ⟨mem_cumulativeHierarchy_succ_rank (e 0), he 0⟩))
      (fun j ↦ hodFromStage_mono A hβ hMax (subset_union_right _ _) _ (hTail j)) i

theorem exists_hodFrom_separation (A : V) {n : ℕ}
    (φ : Semisentence ℒₛₑₜ (n + 1)) (e : Fin n → V)
    (he : ∀ i, IsHereditarilyOrdinalDefinableFrom A (e i))
    {X : V} (hX : IsHereditarilyOrdinalDefinableFrom A X) :
    ∃ Y : V, IsHereditarilyOrdinalDefinableFrom A Y ∧ ∀ z : V,
      z ∈ Y ↔ z ∈ X ∧ evalInClass (IsHereditarilyOrdinalDefinableFrom A) (z :> e) φ := by
  obtain ⟨α, hα, hParams⟩ := exists_hodFromStage_of_finite A (X :> e) (Fin.cases hX he)
  obtain ⟨δ, hδ, hStageSub, hReflect⟩ := exists_hodFromStage_reflecting_formula_limit A φ
    (hodFromStage A α) (fun x hx ↦ (mem_hodFromStage.mp hx).2)
  have hXδ : X ∈ hodFromStage A δ := hStageSub X (hParams 0)
  have heδ (i : Fin n) : e i ∈ hodFromStage A δ := hStageSub (e i) (hParams i.succ)
  obtain ⟨Y, hYH, hYSpec⟩ := (hodFrom_isClosedUnderGodelOperations A).exists_setFormula_separation
    (hodFromSepFormula φ) (hodFromStage_mem_hodFrom A hδ.1) (X :> e) (Fin.cases hX he)
  refine ⟨Y, hYH, fun z ↦ ?_⟩
  rw [hYSpec z]
  constructor
  · rintro ⟨hzδ, hzEval⟩
    obtain ⟨hzX, hφδ⟩ := (hodFromSepFormula_eval (hodFromStage A δ) X φ e hXδ heδ z hzδ).mp hzEval
    exact ⟨hzX, (hReflect (z :> e) (Fin.cases hzδ heδ)).mp hφδ⟩
  · rintro ⟨hzX, hφ⟩
    have hzδ : z ∈ hodFromStage A δ := (hodFromStage_isTransitive A hδ.1).transitive X hXδ z hzX
    exact ⟨hzδ, (hodFromSepFormula_eval (hodFromStage A δ) X φ e hXδ heδ z hzδ).mpr
      ⟨hzX, (hReflect (z :> e) (Fin.cases hzδ heδ)).mpr hφ⟩⟩

theorem exists_hodFrom_replacement (A : V) {n : ℕ}
    (φ : Semisentence ℒₛₑₜ (n + 2)) (e : Fin n → V)
    (he : ∀ i, IsHereditarilyOrdinalDefinableFrom A (e i))
    {X : V} (hX : IsHereditarilyOrdinalDefinableFrom A X)
    (hUnique : ∀ x ∈ X, ∃! y : V, IsHereditarilyOrdinalDefinableFrom A y ∧
      evalInClass (IsHereditarilyOrdinalDefinableFrom A) (x :> y :> e) φ) :
    ∃ Y : V, IsHereditarilyOrdinalDefinableFrom A Y ∧ ∀ y : V,
      y ∈ Y ↔ IsHereditarilyOrdinalDefinableFrom A y ∧ ∃ x ∈ X,
        evalInClass (IsHereditarilyOrdinalDefinableFrom A) (x :> y :> e) φ := by
  let R (x y : V) : Prop := IsHereditarilyOrdinalDefinableFrom A y ∧
    evalInClass (IsHereditarilyOrdinalDefinableFrom A) (x :> y :> e) φ
  have hEval : ℒₛₑₜ-relation[V]
      (fun x y ↦ evalInClass (IsHereditarilyOrdinalDefinableFrom A) (x :> y :> e) φ) := by
    apply Language.Definable.substitution
      (evalInClass_definable (IsHereditarilyOrdinalDefinableFrom A)
        (IsHereditarilyOrdinalDefinableFrom.definable A) φ)
    intro i
    exact Fin.cases (Language.DefinableFunction.projection 0)
      (fun j ↦ Fin.cases (Language.DefinableFunction.projection 1)
        (fun k ↦ Language.DefinableFunction.const (e k)) j) i
  have hR : ℒₛₑₜ-relation[V] R := by
    unfold R
    exact (Language.DefinablePred.comp (P := IsHereditarilyOrdinalDefinableFrom A)
      (Language.DefinableFunction.projection 1)).and hEval
  obtain ⟨f, hf, hDomain, hGraph⟩ :=
    replacement_graph_exists_on_of_definableRelation X R hR hUnique
  letI := hf
  have hRangeSpec (y : V) : y ∈ range f ↔ IsHereditarilyOrdinalDefinableFrom A y ∧
      ∃ x ∈ X, evalInClass (IsHereditarilyOrdinalDefinableFrom A) (x :> y :> e) φ := by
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
  obtain ⟨B, hBH, hBound⟩ := hodFrom_almostUniversal A
    (X := range f) (fun y hy ↦ ((hRangeSpec y).mp hy).1)
  obtain ⟨Y, hYH, hY⟩ := exists_hodFrom_separation A
    (relationalImageFormula φ) (X :> e) (Fin.cases hX he) hBH
  have hEq : Y = range f := by
    apply mem_ext
    intro y
    constructor
    · intro hy
      obtain ⟨hyB, hyImage⟩ := (hY y).mp hy
      have hyH := hBH.mem hyB
      obtain ⟨x, _, hxX, hφ⟩ :=
        (evalInClass_relationalImageFormula (hodFromClass A)
          φ X e hX he y hyH).mp hyImage
      exact (hRangeSpec y).mpr ⟨hyH, x, hxX, hφ⟩
    · intro hy
      obtain ⟨hyH, x, hxX, hφ⟩ := (hRangeSpec y).mp hy
      exact (hY y).mpr ⟨hBound y hy,
        (evalInClass_relationalImageFormula (hodFromClass A)
          φ X e hX he y hyH).mpr ⟨x, hX.mem hxX, hxX, hφ⟩⟩
  exact ⟨range f, hEq ▸ hYH, hRangeSpec⟩

/-! ### `HOD_A ⊧ ZF` -/

theorem hodFrom_modelsSeparation (A : V) (φ : SyntacticSemiformula ℒₛₑₜ 1) :
    (HereditarilyOrdinalDefinableFrom V A) ⊧ₘ Axiom.separationSchema φ := by
  let M := HereditarilyOrdinalDefinableFrom V A
  let P (ε : ℕ → M) (x : M) : Prop := Semiformula.Evalm M ![x] ε φ
  suffices ∀ (ε : ℕ → M) (X : M), ∃ Y : M,
      ∀ z : M, z ∈ Y ↔ z ∈ X ∧ P ε z by
    simpa [M, models_iff, Axiom.separationSchema, Matrix.constant_eq_singleton, P] using this
  intro ε X
  let p : Fin φ.fvSup → M := fun i ↦ ε i.val
  have hBridge (z : M) : P ε z ↔
      evalInClass (IsHereditarilyOrdinalDefinableFrom A) (z.val :> (Subtype.val ∘ p))
        (Semiformula.captureParameters φ) := by
    have hCapture := Semiformula.eval_captureParameters (standardStructure M) φ ![z] ε
    have hClass := hodFrom_eval_iff A (Semiformula.captureParameters φ)
      (Matrix.appendr ![z] p)
    simpa only [Matrix.appendr_cons, Matrix.appendr_nil, Matrix.comp_vecCons'', p, P] using
      hCapture.symm.trans hClass
  obtain ⟨Y, hY, hMem⟩ := exists_hodFrom_separation A
    (Semiformula.captureParameters φ) (Subtype.val ∘ p) (fun i ↦ (p i).property) X.property
  refine ⟨⟨Y, hY⟩, ?_⟩
  intro z
  exact (hMem z.val).trans (and_congr Iff.rfl (hBridge z).symm)

theorem hodFrom_modelsZermelo (A : V) : (HereditarilyOrdinalDefinableFrom V A) ⊧ₘ* 𝗭 := by
  let M := HereditarilyOrdinalDefinableFrom V A
  have hSub (x y : M) : x ⊆ y ↔ x.val ⊆ y.val :=
    subset_subtype_iff (hodFromClass_isTransitive A) x y
  refine ⟨?_⟩
  intro φ hφ
  cases hφ with
  | axiom_of_equality φ hφ =>
    have hEq : M ⊧ₘ* (𝗘𝗤 : Theory ℒₛₑₜ) := inferInstance
    exact modelsTheory_iff.mp hEq hφ
  | axiom_of_empty_set =>
    suffices ∃ e : M, ∀ y : M, y ∉ e by simpa [M, models_iff, Axiom.empty] using this
    exact ⟨⟨∅, isHereditarilyOrdinalDefinableFrom_empty A⟩, fun y hy ↦ not_mem_empty (x := y.val) hy⟩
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
    refine ⟨⟨⋃ˢ x.val, (hodFrom_isClosedUnderGodelOperations A).sUnion x.property⟩, ?_⟩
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
    refine ⟨⟨hodFromPower A x.val, x.property.hodFromPower⟩, ?_⟩
    intro z
    exact (mem_hodFromPower_iff_of_hodFrom z.property).trans (hSub z x).symm
  | axiom_of_infinity =>
    suffices ∃ I : M,
        (∀ e : M, (∀ y : M, y ∉ e) → e ∈ I) ∧
        ∀ x : M, x ∈ I → ∀ x' : M,
          (∀ z : M, z ∈ x' ↔ z = x ∨ z ∈ x) → x' ∈ I by
      simpa [M, models_iff, Axiom.infinity, val_isSucc_iff, IsEmpty, closedSetTermIndex] using this
    refine ⟨⟨ω, isHereditarilyOrdinalDefinableFrom_omega A⟩, ?_, ?_⟩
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
  | axiom_of_separation φ => exact hodFrom_modelsSeparation A φ

theorem hodFrom_modelsReplacement (A : V) (φ : SyntacticSemiformula ℒₛₑₜ 2) :
    (HereditarilyOrdinalDefinableFrom V A) ⊧ₘ Axiom.replacementSchema φ := by
  let M := HereditarilyOrdinalDefinableFrom V A
  let P (ε : ℕ → M) (x y : M) : Prop := Semiformula.Evalm M ![x, y] ε φ
  suffices ∀ ε : ℕ → M, (∀ x : M, ∃! y : M, P ε x y) →
      ∀ X : M, ∃ Y : M, ∀ y : M, y ∈ Y ↔ ∃ x : M, x ∈ X ∧ P ε x y by
    simpa [M, models_iff, Axiom.replacementSchema, Matrix.constant_eq_singleton,
      Matrix.comp_vecCons', P] using this
  intro ε hUnique X
  let p : Fin φ.fvSup → M := fun i ↦ ε i.val
  have hBridge (x y : M) : P ε x y ↔
      evalInClass (IsHereditarilyOrdinalDefinableFrom A) (x.val :> y.val :> (Subtype.val ∘ p))
        (Semiformula.captureParameters φ) := by
    have hCapture := Semiformula.eval_captureParameters (standardStructure M) φ ![x, y] ε
    have hClass := hodFrom_eval_iff A (Semiformula.captureParameters φ)
      (Matrix.appendr ![x, y] p)
    simpa only [Matrix.appendr_cons, Matrix.appendr_nil, Matrix.comp_vecCons'', p, P] using
      hCapture.symm.trans hClass
  have hUniqueAmbient : ∀ x ∈ X.val, ∃! y : V, IsHereditarilyOrdinalDefinableFrom A y ∧
      evalInClass (IsHereditarilyOrdinalDefinableFrom A) (x :> y :> (Subtype.val ∘ p))
        (Semiformula.captureParameters φ) := by
    intro x hx
    let xM : M := ⟨x, X.property.mem hx⟩
    obtain ⟨y, hy, hyUnique⟩ := hUnique xM
    refine ⟨y.val, ⟨y.property, (hBridge xM y).mp hy⟩, ?_⟩
    rintro z ⟨hz, hφ⟩
    exact congrArg Subtype.val (hyUnique ⟨z, hz⟩ ((hBridge xM ⟨z, hz⟩).mpr hφ))
  obtain ⟨Y, hY, hSpec⟩ := exists_hodFrom_replacement A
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

/-- **`HOD_A ⊧ ZF`**: for any set `A` in ambient pure `ZF`, `HOD_A` satisfies full `ZF`. -/
theorem hodFrom_modelsZF (A : V) : (HereditarilyOrdinalDefinableFrom V A) ⊧ₘ* 𝗭𝗙 := by
  have hZ {φ : Sentence ℒₛₑₜ} (hφ : φ ∈ 𝗭) : (HereditarilyOrdinalDefinableFrom V A) ⊧ₘ φ :=
    modelsTheory_iff.mp (hodFrom_modelsZermelo A) hφ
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
  | axiom_of_replacement φ => exact hodFrom_modelsReplacement A φ

theorem hodFrom_evalInClass_ZF (A : V) {σ : Sentence ℒₛₑₜ} (hσ : σ ∈ 𝗭𝗙) :
    evalInClass (IsHereditarilyOrdinalDefinableFrom A) ![] σ :=
  (hodFrom_modelsSentence_iff A σ).mp (modelsTheory_iff.mp (hodFrom_modelsZF A) hσ)

/-! ### Ordinal Injection inside `HOD_A` and `HOD_A ⊧ ZFC` -/

/-- Restriction of the canonical class injection `odFromOrdinalIndex A : OD_A ↪ Ord` to
`V_α ∩ HOD_A`. -/
noncomputable def hodFromOrderInjection (A α : V) : V :=
  classFunctionRestriction (odFromOrdinalIndex A) (odFromOrdinalIndex.definable A)
    (hodFromStage A α)

instance hodFromOrderInjection.definable (A : V) :
    ℒₛₑₜ-function₁[V] (hodFromOrderInjection A) := by
  unfold hodFromOrderInjection
  definability

theorem mem_hodFromOrderInjection {A α p : V} :
    p ∈ hodFromOrderInjection A α ↔ ∃ x ∈ hodFromStage A α, p = ⟨x, odFromOrdinalIndex A x⟩ₖ :=
  mem_classFunctionRestriction

theorem kpair_mem_hodFromOrderInjection {A α x ξ : V} :
    ⟨x, ξ⟩ₖ ∈ hodFromOrderInjection A α ↔ x ∈ hodFromStage A α ∧ ξ = odFromOrdinalIndex A x :=
  kpair_mem_classFunctionRestriction

/-- Parameter-free ternary formula specifying membership in `hodFromOrderInjection A α`
at `(p, A, α)`. -/
def hodFromOrderInjectionMem.dfn : Semisentence ℒₛₑₜ 3 := f“p A α.
  ∃ x, ∃ ξ, !hodFromStageMem.dfn x A α ∧ !IsODFromOrdinalIndex.dfn ξ A x ∧ p = !kpair.dfn x ξ”

theorem eval_hodFromOrderInjectionMem (A : V) {α : V} (hα : IsOrdinal α) (p : V) :
    (V ⊧/![p, A, α] hodFromOrderInjectionMem.dfn) ↔ p ∈ hodFromOrderInjection A α := by
  have hRaw : (V ⊧/![p, A, α] hodFromOrderInjectionMem.dfn) ↔
      ∃ x ξ : V, (V ⊧/![x, A, α] hodFromStageMem.dfn) ∧
        IsODFromOrdinalIndex ξ A x ∧ p = ⟨x, ξ⟩ₖ := by
    simp [hodFromOrderInjectionMem.dfn]
  rw [hRaw, mem_hodFromOrderInjection]
  constructor
  · rintro ⟨x, ξ, hx, ⟨_, rfl⟩, rfl⟩
    exact ⟨x, (eval_hodFromStageMem A hα x).mp hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    have hxH : IsHereditarilyOrdinalDefinableFrom A x := (mem_hodFromStage.mp hx).2
    exact ⟨x, odFromOrdinalIndex A x, (eval_hodFromStageMem A hα x).mpr hx,
      ⟨hxH.ordinalDefinableFrom, rfl⟩, rfl⟩

/-- For every ordinal `α`, `hodFromOrderInjection A α ∈ OD_A`. -/
theorem hodFromOrderInjection_isOrdinalDefinableFrom (A : V) {α : V} (hα : IsOrdinal α) :
    IsOrdinalDefinableFrom A (hodFromOrderInjection A α) :=
  isOrdinalDefinableFrom_of_defined_with_param_ordinal hα hodFromOrderInjectionMem.dfn
    (fun p ↦ (eval_hodFromOrderInjectionMem A hα p).symm)

/-- For every ordinal `α`, `hodFromOrderInjection A α ∈ HOD_A`. -/
theorem hodFromOrderInjection_mem_hodFrom (A : V) {α : V} (hα : IsOrdinal α) :
    IsHereditarilyOrdinalDefinableFrom A (hodFromOrderInjection A α) := by
  apply isHereditarilyOrdinalDefinableFrom_of_od_of_subset
    (hodFromOrderInjection_isOrdinalDefinableFrom A hα)
  intro p hp
  obtain ⟨x, hxStage, rfl⟩ := mem_hodFromOrderInjection.mp hp
  have hxH : IsHereditarilyOrdinalDefinableFrom A x := (mem_hodFromStage.mp hxStage).2
  exact hxH.kpair
    (isHereditarilyOrdinalDefinableFrom_of_isOrdinal A
      (odFromOrdinalIndex_isOrdinal hxH.ordinalDefinableFrom))

private noncomputable def hodFromPullbackOrder {W : Type*} [SetStructure W] [Nonempty W]
    [W ⊧ₘ* 𝗭] (X f : W) : W :=
  {p ∈ X ×ˢ X ; ∃ a ∈ X, ∃ b ∈ X, ∃ ξ η : W,
    p = ⟨a, b⟩ₖ ∧ ⟨a, ξ⟩ₖ ∈ f ∧ ⟨b, η⟩ₖ ∈ f ∧ ξ ∈ η}

section HODFromModel
attribute [local instance] hodFrom_modelsZermelo hodFrom_modelsZF
local instance (A : V) : Nonempty (hodFromClass A) := hodFromNonempty A
local instance (A : V) : (hodFromClass A) ⊧ₘ* 𝗭 := hodFrom_modelsZermelo A
local instance (A : V) : (hodFromClass A) ⊧ₘ* 𝗭𝗙 := hodFrom_modelsZF A

/-- Inside `HOD_A`, every set `X` admits an injection into the ordinals
(`hodFromOrderInjection A (rank X)`) and is therefore well-orderable. -/
theorem hodFrom_hasWellOrdering (A : V) :
    HasWellOrdering (HereditarilyOrdinalDefinableFrom V A) := by
  intro X
  let M := HereditarilyOrdinalDefinableFrom V A
  let α : V := rank X.val
  have hα : IsOrdinal α := rank_isOrdinal X.val
  let fH : M := ⟨hodFromOrderInjection A α, hodFromOrderInjection_mem_hodFrom A hα⟩
  have hKPair (a b : M) : (⟨a, b⟩ₖ : M).val = ⟨a.val, b.val⟩ₖ :=
    kpair_subtype_eq (U := hodFromClass A) (hodFromClass_isTransitive A) a b
  let R : M := hodFromPullbackOrder X fH
  have hPairMem (a b : M) (ha : a ∈ X) (hb : b ∈ X) :
      ⟨a, b⟩ₖ ∈ R ↔ odFromOrdinalIndex A a.val ∈ odFromOrdinalIndex A b.val := by
    simp only [R, hodFromPullbackOrder, mem_sep_iff, kpair_mem_iff, ha, hb, true_and]
    constructor
    · rintro ⟨a', _, b', _, ξ, η, hEq, hfa, hfb, hξη⟩
      obtain ⟨rfl, rfl⟩ := kpair_iff.mp hEq
      have h1 : ⟨a.val, ξ.val⟩ₖ ∈ hodFromOrderInjection A α := by
        rw [← hKPair]; exact hfa
      have h2 : ⟨b.val, η.val⟩ₖ ∈ hodFromOrderInjection A α := by
        rw [← hKPair]; exact hfb
      rw [← (kpair_mem_hodFromOrderInjection.mp h1).2, ← (kpair_mem_hodFromOrderInjection.mp h2).2]
      exact hξη
    · intro hLt
      have haStage : a.val ∈ hodFromStage A α :=
        mem_hodFromStage.mpr ⟨subset_cumulativeHierarchy_rank X.val a.val ha, a.property⟩
      have hbStage : b.val ∈ hodFromStage A α :=
        mem_hodFromStage.mpr ⟨subset_cumulativeHierarchy_rank X.val b.val hb, b.property⟩
      let ξ : M := ⟨odFromOrdinalIndex A a.val,
        isHereditarilyOrdinalDefinableFrom_of_isOrdinal A
          (odFromOrdinalIndex_isOrdinal a.property.ordinalDefinableFrom)⟩
      let η : M := ⟨odFromOrdinalIndex A b.val,
        isHereditarilyOrdinalDefinableFrom_of_isOrdinal A
          (odFromOrdinalIndex_isOrdinal b.property.ordinalDefinableFrom)⟩
      refine ⟨a, ha, b, hb, ξ, η, rfl, ?_, ?_, hLt⟩
      · show (⟨a, ξ⟩ₖ : M).val ∈ hodFromOrderInjection A α
        rw [hKPair]
        exact kpair_mem_hodFromOrderInjection.mpr ⟨haStage, rfl⟩
      · show (⟨b, η⟩ₖ : M).val ∈ hodFromOrderInjection A α
        rw [hKPair]
        exact kpair_mem_hodFromOrderInjection.mpr ⟨hbStage, rfl⟩
  refine ⟨R, ⟨sep_subset, ?_, ?_, ?_⟩, ?_⟩
  · intro x hx hxx
    exact mem_irrefl _ ((hPairMem x x hx hx).mp hxx)
  · intro x hx y hy z hz hxy hyz
    exact (hPairMem x z hx hz).mpr
      ((odFromOrdinalIndex_isOrdinal z.property.ordinalDefinableFrom).transitive _
        ((hPairMem y z hy hz).mp hyz) _ ((hPairMem x y hx hy).mp hxy))
  · intro x hx y hy
    rcases odFromLess_trichotomy x.property.ordinalDefinableFrom y.property.ordinalDefinableFrom with
      hLt | hEq | hGt
    · exact Or.inl ((hPairMem x y hx hy).mpr
        ((odFromOrdinalIndex_mem_iff x.property.ordinalDefinableFrom
          y.property.ordinalDefinableFrom).mp hLt))
    · exact Or.inr (Or.inl (Subtype.ext hEq))
    · exact Or.inr (Or.inr ((hPairMem y x hy hx).mpr
        ((odFromOrdinalIndex_mem_iff y.property.ordinalDefinableFrom
          x.property.ordinalDefinableFrom).mp hGt)))
  · intro S hSX hSNe
    obtain ⟨a₀, ha₀⟩ := (ne_empty_iff_isNonempty.mp hSNe).nonempty
    have hSSubOD : ∀ u ∈ S.val, IsOrdinalDefinableFrom A u := fun u hu ↦
      (S.property.mem hu).ordinalDefinableFrom
    obtain ⟨m, hmS, hMin⟩ :=
      (odFromLess_isWellFoundedClassRelation A).minimal S.val hSSubOD ⟨a₀.val, ha₀⟩
    let mM : M := ⟨m, S.property.mem hmS⟩
    refine ⟨mM, hmS, fun a haS ↦ ?_⟩
    rcases odFromLess_trichotomy mM.property.ordinalDefinableFrom a.property.ordinalDefinableFrom with
      hLt | hEq | hGt
    · exact Or.inr ((hPairMem mM a (hSX mM hmS) (hSX a haS)).mpr
        ((odFromOrdinalIndex_mem_iff mM.property.ordinalDefinableFrom
          a.property.ordinalDefinableFrom).mp hLt))
    · exact Or.inl (Subtype.ext hEq.symm)
    · exact (hMin a.val haS hGt).elim

/-- Inside `HOD_A`, the Axiom of Choice holds. -/
theorem hodFrom_hasChoice (A : V) : HasChoice (HereditarilyOrdinalDefinableFrom V A) :=
  (hodFrom_hasWellOrdering A).hasChoice

/-- **`HOD_A ⊧ ZFC`**: for any set `A` in any model of pure `ZF`, the class `HOD_A`
satisfies full `ZFC`. -/
theorem hodFrom_modelsZFC (A : V) : (HereditarilyOrdinalDefinableFrom V A) ⊧ₘ* 𝗭𝗙𝗖 :=
  ModelsTheory.add_iff.mpr ⟨hodFrom_modelsZF A, models_AC_iff.mpr (hodFrom_hasChoice A)⟩

end HODFromModel

end LO.FirstOrder.SetTheory
