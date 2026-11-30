module

public import Foundation.FirstOrder.SetTheory.ConstructibleOverZF
public import Foundation.FirstOrder.SetTheory.LevyDefinablePowerSet
public import Foundation.FirstOrder.SetTheory.LevySuccessorLimitRecursion
public import Foundation.FirstOrder.SetTheory.LevyAbsoluteness
public import Foundation.FirstOrder.SetTheory.ConstructibleSelfModel

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-! ### `Δ₁` Absoluteness, Inner-Model Minimality, and Self-Model Property of `L(A)`

We prove that:
1. The ordinal-guarded graph of `constructibleFromHierarchy T α` (using the totalized
   `transitiveDefinablePowerSet` step) is uniformly `Δ₁` in `ZF`, hence absolute between any
   ZF universe and any transitive inner model `U ⊧ ZF` containing the transitive seed `T`.
2. `transitiveClosure` is absolute for transitive ZF inner models `U` (`(transitiveClosure X).val
   = transitiveClosure X.val`).
3. **Inner-model minimality**:
   - For any transitive `U ⊧ ZF` containing all ordinals and a transitive set `T ∈ U`,
     `L(T) ⊆ U` (`constructibleFrom_subset_innerModel`).
   - For any transitive `U ⊧ ZF` containing all ordinals and any set `A ∈ U`,
     `L(A) ⊆ U` (`constructibleOver_subset_innerModel`).
4. **Coincidence for transitive sets**: whenever `A` is transitive, `L(A)` (starting from
   `TC({A})`) coincides with the class starting literally from `TC(A) = A`
   (`isConstructibleOver_iff_isConstructibleFrom_of_isTransitive`).
5. **`L(∅) = L`** and **self-model property** (`L(A) ⊧ V = L(A)`). -/

universe v

/-- Parameterized successor/limit step formula for `constructibleFromHierarchy T α` with
the initial seed `T` stored in `&()`. -/
def constructibleFromSuccLimitFormula : Semiformula ℒₛₑₜ Unit 2 :=
  levySuccLimitStepFormula
    (.rel Language.Set.Rel.eq ![#0, &()])
    (totalDefinablePowerSetFormula #0 #1)

/-- Parameterized ordinal-guarded graph formula for `Y = constructibleFromHierarchy T α`
with `T` in `&()`. -/
def constructibleFromHierarchyParamFormula : Semiformula ℒₛₑₜ Unit 2 :=
  levyOrdinalRecursionFormula constructibleFromSuccLimitFormula

/-- Closed `Semisentence ℒₛₑₜ 3` for the ordinal-guarded graph of the totalized hierarchy
from `T`, with argument order `(Y, T, α) = (#0, #1, #2)`. -/
def constructibleFromHierarchyFormula : Semisentence ℒₛₑₜ 3 :=
  (Rew.bind ![#0, #2] (fun _ ↦ #1)) ▹ constructibleFromHierarchyParamFormula

theorem constructibleFromSuccLimitFormula_sigmaOne :
    IsLevyFormula.{0, v} 𝚺 1 constructibleFromSuccLimitFormula :=
  ((IsLevyFormula.of_bounded 𝚺 (.rel Language.Set.Rel.eq ![#0, &()])).of_zero).succLimitStep
    (totalDefinablePowerSetFormula_sigmaOne #0 #1)

section LevySemantics
variable {V : Type v} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

theorem eval_constructibleFromSuccLimitFormula (e : Fin 2 → V) (ε : Unit → V) :
    Semiformula.Evalm V e ε constructibleFromSuccLimitFormula ↔
      e 0 = IsOrdinal.SuccLimitRecursionStep (ε ()) transitiveDefinablePowerSet (e 1) := by
  have hInitial (w : Fin 1 → V) :
      Semiformula.Evalm V w ε
        ((.rel Language.Set.Rel.eq ![#0, &()]) : Semiformula ℒₛₑₜ Unit 1) ↔ w 0 = ε () := by
    simp only [Semiformula.eval_rel₂, Semiterm.val_bvar, Semiterm.val_fvar]
    rfl
  have hStep (w : Fin 2 → V) :
      Semiformula.Evalm V w ε (totalDefinablePowerSetFormula #0 #1) ↔
        w 0 = transitiveDefinablePowerSet (w 1) :=
    eval_totalDefinablePowerSetFormula #0 #1 w ε
  exact eval_levySuccLimitStepFormula _ _ (ε ()) transitiveDefinablePowerSet ε
    hInitial hStep e

theorem transitiveDefRecursion_eq_constructibleFromHierarchy {T α : V}
    (hT : IsTransitive T) (hα : IsOrdinal α) :
    IsOrdinal.transfiniteRecursionValueFn
      (IsOrdinal.SuccLimitRecursionStep T transitiveDefinablePowerSet) α =
        constructibleFromHierarchy T α := by
  apply IsOrdinal.succLimit_values_eq_of_step_agrees T
    definablePowerSet transitiveDefinablePowerSet
    definablePowerSet.definable transitiveDefinablePowerSet.definable ?_ hα
  intro β hβ
  exact transitiveDefinablePowerSet_of_transitive (constructibleFromHierarchy_isTransitive hT hβ)

theorem eval_constructibleFromHierarchyParamFormula (e : Fin 2 → V) (ε : Unit → V) :
    Semiformula.Evalm V e ε constructibleFromHierarchyParamFormula ↔
      IsOrdinal (e 1) ∧ e 0 = IsOrdinal.transfiniteRecursionValueFn
        (IsOrdinal.SuccLimitRecursionStep (ε ()) transitiveDefinablePowerSet) (e 1) :=
  eval_levyOrdinalRecursionFormula constructibleFromSuccLimitFormula
    (IsOrdinal.SuccLimitRecursionStep (ε ()) transitiveDefinablePowerSet) ε
    (fun w ↦ eval_constructibleFromSuccLimitFormula w ε) e

theorem eval_constructibleFromHierarchyFormula (e : Fin 3 → V) (ε : Empty → V) :
    Semiformula.Evalm V e ε constructibleFromHierarchyFormula ↔
      IsOrdinal (e 2) ∧ e 0 = IsOrdinal.transfiniteRecursionValueFn
        (IsOrdinal.SuccLimitRecursionStep (e 1) transitiveDefinablePowerSet) (e 2) := by
  rw [constructibleFromHierarchyFormula, Semiformula.eval_rew]
  have hBound : (Semiterm.valm (L := ℒₛₑₜ) V e ε ∘
      Rew.bind (L := ℒₛₑₜ) ![#0, #2] (fun _ : Unit ↦ #1) ∘ Semiterm.bvar) = ![e 0, e 2] := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ j =>
      cases j using Fin.cases with
      | zero => rfl
      | succ k => exact Fin.elim0 k
  have hFree : (Semiterm.valm (L := ℒₛₑₜ) V e ε ∘
      Rew.bind (L := ℒₛₑₜ) ![#0, #2] (fun _ : Unit ↦ #1) ∘ Semiterm.fvar) =
      (fun _ : Unit ↦ e 1) := by
    funext _; rfl
  rw [hBound, hFree]
  exact eval_constructibleFromHierarchyParamFormula ![e 0, e 2] (fun _ ↦ e 1)

theorem eval_constructibleFromHierarchyFormula_of_isTransitive (e : Fin 3 → V) (ε : Empty → V)
    (hT : IsTransitive (e 1)) :
    Semiformula.Evalm V e ε constructibleFromHierarchyFormula ↔
      IsOrdinal (e 2) ∧ e 0 = constructibleFromHierarchy (e 1) (e 2) := by
  rw [eval_constructibleFromHierarchyFormula]
  exact and_congr_right fun hα ↦ by
    rw [transitiveDefRecursion_eq_constructibleFromHierarchy hT hα]

end LevySemantics

theorem constructibleFromSuccLimitFormula_singleValued :
    ZFFormulaSingleValued.{0, v} constructibleFromSuccLimitFormula := by
  intro V _ _ _ _ e ε y z hy hz
  exact ((eval_constructibleFromSuccLimitFormula (y :> e) ε).mp hy).trans
    ((eval_constructibleFromSuccLimitFormula (z :> e) ε).mp hz).symm

theorem constructibleFromSuccLimitFormula_total :
    ZFFormulaTotal.{0, v} constructibleFromSuccLimitFormula := by
  intro V _ _ _ _ e ε
  exact ⟨_, (eval_constructibleFromSuccLimitFormula
    (IsOrdinal.SuccLimitRecursionStep (ε ()) transitiveDefinablePowerSet (e 0) :> e) ε).mpr rfl⟩

theorem constructibleFromHierarchyParamFormula_deltaOne :
    IsLevyFormula.{0, v} 𝚺 1 constructibleFromHierarchyParamFormula ∧
      IsLevyFormula.{0, v} 𝚷 1 constructibleFromHierarchyParamFormula :=
  constructibleFromSuccLimitFormula_sigmaOne.ordinalRecursionGraph_delta
    constructibleFromSuccLimitFormula_singleValued
    constructibleFromSuccLimitFormula_total

theorem constructibleFromHierarchyFormula_deltaOne :
    IsLevyFormula.{0, v} 𝚺 1 constructibleFromHierarchyFormula ∧
      IsLevyFormula.{0, v} 𝚷 1 constructibleFromHierarchyFormula :=
  ⟨constructibleFromHierarchyParamFormula_deltaOne.1.rew _,
    constructibleFromHierarchyParamFormula_deltaOne.2.rew _⟩

/-! ### Absoluteness and Minimality in Transitive `ZF` Inner Models -/

private theorem mem_omega_zero_or_succ {W : Type*} [SetStructure W] [Nonempty W] [W ⊧ₘ* 𝗭]
    {n : W} (hn : n ∈ (ω : W)) : n = (0 : W) ∨ ∃ k : W, n = succ k := by
  apply naturalNumber_induction (P := fun m : W ↦ m = (0 : W) ∨ ∃ k : W, m = succ k)
    (by definability)
  · exact Or.inl rfl
  · intro k _ _
    exact Or.inr ⟨k, rfl⟩
  · exact hn

section TransitiveZFModels
variable {V : Type v} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]
variable {U : Set V} [Nonempty U] [U ⊧ₘ* 𝗭] [U ⊧ₘ* 𝗭𝗙]

omit [V ⊧ₘ* 𝗭𝗙] [U ⊧ₘ* 𝗭𝗙] in
theorem singleton_subtype_eq (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) (x : U) :
    (SetTheory.singleton x).val = SetTheory.singleton x.val := by
  apply mem_ext
  intro z
  change z ∈ (SetTheory.singleton x).val ↔ z ∈ ({x.val} : V)
  rw [mem_singleton_iff]
  constructor
  · intro hz
    have hzU : z ∈ U := hU _ (SetTheory.singleton x).property z hz
    exact congrArg Subtype.val (mem_singleton_iff.mp (show (⟨z, hzU⟩ : U) ∈ ({x} : U) from hz))
  · rintro rfl
    exact mem_singleton_iff.mpr (rfl : x = x)

omit [V ⊧ₘ* 𝗭𝗙] [U ⊧ₘ* 𝗭𝗙] in
theorem sUnion_subtype_eq (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) (x : U) :
    (⋃ˢ x).val = ⋃ˢ x.val := by
  apply mem_ext
  intro z
  rw [mem_sUnion_iff]
  constructor
  · intro hz
    have hzU : z ∈ U := hU _ (⋃ˢ x).property z hz
    obtain ⟨w, hwx, hzw⟩ := mem_sUnion_iff.mp (show (⟨z, hzU⟩ : U) ∈ ⋃ˢ x from hz)
    exact ⟨w.val, hwx, hzw⟩
  · rintro ⟨w, hwx, hzw⟩
    have hwU : w ∈ U := hU x.val x.property w hwx
    have hzU : z ∈ U := hU w hwU z hzw
    exact mem_sUnion_iff.mpr (show ∃ y : U, y ∈ x ∧ (⟨z, hzU⟩ : U) ∈ y from ⟨⟨w, hwU⟩, hwx, hzw⟩)

omit [V ⊧ₘ* 𝗭𝗙] [U ⊧ₘ* 𝗭𝗙] in
theorem zero_subtype_eq (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) : ((0 : U)).val = (0 : V) := by
  apply mem_ext
  intro z
  rw [zero_def]
  constructor
  · intro hz
    have hzU : z ∈ U := hU _ (0 : U).property z hz
    have h0 : (⟨z, hzU⟩ : U) ∈ (∅ : U) := by simpa only [← zero_def] using hz
    exact (not_mem_empty h0).elim
  · intro hz
    exact (not_mem_empty hz).elim

omit [V ⊧ₘ* 𝗭𝗙] [U ⊧ₘ* 𝗭𝗙] in
theorem succ_subtype_eq (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) (x : U) :
    (succ x).val = succ x.val := by
  apply mem_ext
  intro z
  rw [mem_succ_iff]
  constructor
  · intro hz
    have hzU : z ∈ U := hU _ (succ x).property z hz
    rcases mem_succ_iff.mp (show (⟨z, hzU⟩ : U) ∈ succ x from hz) with hEq | hMem
    · exact Or.inl (congrArg Subtype.val hEq)
    · exact Or.inr hMem
  · rintro (rfl | hzx)
    · exact mem_succ_self x
    · have hzU : z ∈ U := hU x.val x.property z hzx
      exact mem_succ_iff.mpr (Or.inr (show (⟨z, hzU⟩ : U) ∈ x from hzx))

omit [V ⊧ₘ* 𝗭𝗙] [U ⊧ₘ* 𝗭𝗙] in
theorem omega_subtype_eq (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) : ((ω : U)).val = (ω : V) := by
  have hOrdU : IsOrdinal ((ω : U)).val := (isOrdinal_subtype_iff hU (ω : U)).mp IsOrdinal.ω
  have hSub : (ω : V) ⊆ ((ω : U)).val := by
    apply naturalNumber_induction (P := fun n ↦ n ∈ ((ω : U)).val) (by definability)
    · rw [← zero_subtype_eq hU]
      exact zero_mem_ω (V := U)
    · intro n _ ih
      let nU : U := ⟨n, hU _ (ω : U).property n ih⟩
      rw [← succ_subtype_eq hU nU]
      exact ω_succ_closed (V := U) (show nU ∈ (ω : U) from ih)
  letI := hOrdU
  rcases IsOrdinal.mem_trichotomy (α := ((ω : U)).val) (β := (ω : V)) with hLt | hEq | hGt
  · exact (mem_irrefl _ (hSub _ hLt)).elim
  · exact hEq
  · let wU : U := ⟨(ω : V), hU _ (ω : U).property (ω : V) hGt⟩
    rcases mem_omega_zero_or_succ (show wU ∈ (ω : U) from hGt) with h0 | ⟨k, hk⟩
    · have hEq0 : (ω : V) = (0 : V) := by
        simpa only [wU, zero_subtype_eq hU] using congrArg Subtype.val h0
      exact ((isLimitOrdinal_omega (V := V)).2.1 hEq0).elim
    · have hEqS : (ω : V) = succ k.val := by
        simpa only [wU, succ_subtype_eq hU] using congrArg Subtype.val hk
      exact ((isLimitOrdinal_omega (V := V)).2.2 ⟨k.val, hEqS⟩).elim

omit [V ⊧ₘ* 𝗭𝗙] [U ⊧ₘ* 𝗭𝗙] in
theorem kpair_subtype_eq (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) (x y : U) :
    (⟨x, y⟩ₖ : U).val = ⟨x.val, y.val⟩ₖ := by
  have hDbl (a b : U) : (SetTheory.doubleton a b).val = SetTheory.doubleton a.val b.val := by
    apply mem_ext; intro z
    rw [mem_doubleton_iff]
    constructor
    · intro hz
      have hzU : z ∈ U := hU _ (SetTheory.doubleton a b).property z hz
      rcases mem_doubleton_iff.mp (show (⟨z, hzU⟩ : U) ∈ SetTheory.doubleton a b from hz) with
        h | h
      · exact Or.inl (congrArg Subtype.val h)
      · exact Or.inr (congrArg Subtype.val h)
    · rintro (rfl | rfl)
      · exact mem_doubleton_iff.mpr (Or.inl (rfl : a = a))
      · exact mem_doubleton_iff.mpr (Or.inr (rfl : b = b))
  simp only [SetTheory.kpair, pair_eq_doubleton]
  rw [hDbl, hDbl]
  congr 1
  exact singleton_subtype_eq hU x

/-- `transitiveClosure` is absolute for transitive inner models of `ZF`. -/
theorem transitiveClosure_values_agree (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) (X : U) :
    (transitiveClosure X).val = transitiveClosure X.val := by
  let gU : U := classFunctionRestriction (unionIterate X) (unionIterate.definable_right X) (ω : U)
  have hgMem : gU.val ∈ range gU.val ^ (ω : V) := by
    apply mem_function.intro
    · intro p hp
      have hpU : p ∈ U := hU _ gU.property p hp
      obtain ⟨n, hn, hEq⟩ := mem_classFunctionRestriction.mp (show (⟨p, hpU⟩ : U) ∈ gU from hp)
      have hpEq : p = ⟨n.val, (unionIterate X n).val⟩ₖ := by
        rw [← kpair_subtype_eq hU]
        exact congrArg Subtype.val hEq
      have hnV : n.val ∈ (ω : V) := by rw [← omega_subtype_eq hU]; exact hn
      have hyR : (unionIterate X n).val ∈ range gU.val :=
        mem_range_of_kpair_mem (hpEq ▸ hp)
      rw [hpEq]
      exact mem_prod_iff.mpr ⟨n.val, hnV, (unionIterate X n).val, hyR, rfl⟩
    · intro x hx
      have hxωU : x ∈ (ω : U).val := by rwa [omega_subtype_eq hU]
      let xU : U := ⟨x, hU _ (ω : U).property x hxωU⟩
      refine ExistsUnique.intro (unionIterate X xU).val ?_ ?_
      · show (⟨xU.val, (unionIterate X xU).val⟩ₖ : V) ∈ gU.val
        rw [← kpair_subtype_eq hU]
        show (⟨xU, unionIterate X xU⟩ₖ : U) ∈ gU
        exact kpair_mem_classFunctionRestriction.mpr ⟨hxωU, rfl⟩
      · intro y hy
        have h1U : (⟨x, y⟩ₖ : V) ∈ U := hU _ gU.property _ hy
        have hyU : y ∈ U :=
          hU _ (hU _ h1U (doubleton x y) (by simp [SetTheory.kpair, pair_eq_doubleton])) y
            (mem_doubleton_iff.mpr (Or.inr rfl))
        have h1' : (⟨xU, ⟨y, hyU⟩⟩ₖ : U) ∈ gU := by
          show (⟨xU, ⟨y, hyU⟩⟩ₖ : U).val ∈ gU.val
          rwa [kpair_subtype_eq hU]
        exact congrArg Subtype.val (kpair_mem_classFunctionRestriction.mp h1').2
  have hgVal (n : U) (hn : n ∈ (ω : U)) : value gU.val n.val = (unionIterate X n).val := by
    apply value_eq_of_kpair_mem hgMem
    show (⟨n.val, (unionIterate X n).val⟩ₖ : V) ∈ gU.val
    rw [← kpair_subtype_eq hU]
    exact kpair_mem_classFunctionRestriction.mpr ⟨hn, rfl⟩
  have hIterEq : ∀ n ∈ (ω : V), value gU.val n = unionIterate X.val n := by
    apply naturalNumber_induction
      (P := fun n ↦ value gU.val n = unionIterate X.val n) (by definability)
    · calc value gU.val (0 : V)
        _ = value gU.val ((0 : U)).val := by rw [zero_subtype_eq hU]
        _ = (unionIterate X (0 : U)).val := hgVal (0 : U) zero_mem_ω
        _ = X.val := by rw [unionIterate_zero]
        _ = unionIterate X.val (0 : V) := (unionIterate_zero X.val).symm
    · intro n hn ih
      have hnωU : n ∈ (ω : U).val := by rwa [omega_subtype_eq hU]
      let nU : U := ⟨n, hU _ (ω : U).property n hnωU⟩
      have hSuccMem : succ nU ∈ (ω : U) := ω_succ_closed hnωU
      calc value gU.val (succ n)
        _ = value gU.val (succ nU).val := by rw [succ_subtype_eq hU]
        _ = (unionIterate X (succ nU)).val := hgVal (succ nU) hSuccMem
        _ = (⋃ˢ unionIterate X nU).val := by rw [unionIterate_succ X hnωU]
        _ = ⋃ˢ (unionIterate X nU).val := sUnion_subtype_eq hU _
        _ = ⋃ˢ value gU.val n := by rw [← hgVal nU hnωU]
        _ = ⋃ˢ unionIterate X.val n := congrArg sUnion ih
        _ = unionIterate X.val (succ n) := (unionIterate_succ X.val hn).symm
  apply mem_ext
  intro z
  rw [mem_transitiveClosure]
  constructor
  · intro hz
    have hzU : z ∈ U := hU _ (transitiveClosure X).property z hz
    obtain ⟨nU, hnU, hznU⟩ := mem_transitiveClosure.mp (show (⟨z, hzU⟩ : U) ∈ transitiveClosure X from hz)
    have hnV : nU.val ∈ (ω : V) := by rw [← omega_subtype_eq hU]; exact hnU
    refine ⟨nU.val, hnV, ?_⟩
    rw [← hIterEq nU.val hnV, hgVal nU hnU]
    exact hznU
  · rintro ⟨n, hn, hzn⟩
    have hnωU : n ∈ (ω : U).val := by rwa [omega_subtype_eq hU]
    let nU : U := ⟨n, hU _ (ω : U).property n hnωU⟩
    have hznU : z ∈ (unionIterate X nU).val := by
      rw [← hgVal nU hnωU, hIterEq n hn]
      exact hzn
    have hzU : z ∈ U := hU _ (unionIterate X nU).property z hznU
    exact mem_transitiveClosure.mpr
      (show ∃ m ∈ (ω : U), (⟨z, hzU⟩ : U) ∈ unionIterate X m from ⟨nU, hnωU, hznU⟩)

theorem transitiveClosure_mem_innerModel (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) {X : V} (hXU : X ∈ U) :
    transitiveClosure X ∈ U := by
  have hEq := transitiveClosure_values_agree hU ⟨X, hXU⟩
  exact hEq ▸ (transitiveClosure (⟨X, hXU⟩ : U)).property

theorem transitiveClosure_singleton_mem_innerModel (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U)
    {A : V} (hAU : A ∈ U) :
    transitiveClosure (SetTheory.singleton A) ∈ U := by
  have hSingU : SetTheory.singleton A ∈ U := by
    have hEq := singleton_subtype_eq hU ⟨A, hAU⟩
    exact hEq ▸ (SetTheory.singleton (⟨A, hAU⟩ : U)).property
  exact transitiveClosure_mem_innerModel hU hSingU

/-- At every transitive seed `T ∈ U` and ordinal `α ∈ U`, a transitive inner model `U ⊧ ZF`
computes the exact same stage `L_α(T)` as the ambient universe. -/
theorem constructibleFromHierarchy_values_agree
    (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) (T α : U) (hT : IsTransitive T.val) (hα : IsOrdinal α.val) :
    (constructibleFromHierarchy T α).val = constructibleFromHierarchy T.val α.val := by
  have hTSmall : IsTransitive T := (isTransitive_subtype_iff hU T).mpr hT
  have hαSmall : IsOrdinal α := (isOrdinal_subtype_iff hU α).mpr hα
  have hAbs := constructibleFromHierarchyFormula_deltaOne.1.delta_one_absolute hU
    constructibleFromHierarchyFormula_deltaOne.2 ![constructibleFromHierarchy T α, T, α]
    (Empty.elim : Empty → U)
  have hSmall : Semiformula.Evalm U ![constructibleFromHierarchy T α, T, α] Empty.elim
      constructibleFromHierarchyFormula :=
    (eval_constructibleFromHierarchyFormula_of_isTransitive
      ![constructibleFromHierarchy T α, T, α] Empty.elim hTSmall).mpr ⟨hαSmall, rfl⟩
  have hBig := hAbs.mp hSmall
  have hVec : (fun i : Fin 3 ↦ (![constructibleFromHierarchy T α, T, α] i).val) =
      ![(constructibleFromHierarchy T α).val, T.val, α.val] := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ j =>
      cases j using Fin.cases with
      | zero => rfl
      | succ k =>
        cases k using Fin.cases with
        | zero => rfl
        | succ m => exact Fin.elim0 m
  rw [hVec, eval_constructibleFromHierarchyFormula_of_isTransitive _ _ hT] at hBig
  exact hBig.2

/-- **Inner-model minimality of `L(T)`**: for any transitive inner model `U ⊧ ZF`
containing all ordinals and a transitive seed `T ∈ U`, every element of `L(T)` lies in `U`. -/
theorem constructibleFrom_subset_innerModel
    (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U)
    (hOrd : ∀ α : V, IsOrdinal α → α ∈ U)
    {T : V} (hT : IsTransitive T) (hTU : T ∈ U) :
    ∀ x : V, IsConstructibleFrom T x → x ∈ U := by
  rintro x ⟨α, hα, hx⟩
  let TU : U := ⟨T, hTU⟩
  let αU : U := ⟨α, hOrd α hα⟩
  have hEq := constructibleFromHierarchy_values_agree hU TU αU hT hα
  have hStageU : constructibleFromHierarchy T α ∈ U :=
    hEq ▸ (constructibleFromHierarchy TU αU).property
  exact hU _ hStageU x hx

/-- **Inner-model minimality of `L(A)`**: for any transitive inner model `U ⊧ ZF`
containing all ordinals and `A ∈ U`, every element of `L(A)` belongs to `U`. -/
theorem constructibleOver_subset_innerModel
    (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U)
    (hOrd : ∀ α : V, IsOrdinal α → α ∈ U)
    {A : V} (hAU : A ∈ U) :
    ∀ x : V, IsConstructibleOver A x → x ∈ U :=
  constructibleFrom_subset_innerModel hU hOrd (transitiveClosure.isTransitive _)
    (transitiveClosure_singleton_mem_innerModel hU hAU)

end TransitiveZFModels

/-! ### Coincidence for Transitive Sets, `L(∅) = L`, and Self-Model Property -/

section Consequences
variable {V : Type v} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Whenever `A` is transitive, `L(A)` (starting from `TC({A})`) coincides with the class
starting literally from `A = TC(A)`. -/
theorem isConstructibleOver_iff_isConstructibleFrom_of_isTransitive {A : V}
    (hA : IsTransitive A) (x : V) :
    IsConstructibleOver A x ↔ IsConstructibleFrom A x := by
  constructor
  · letI : Nonempty (constructibleFromClass A) := constructibleFromNonempty A
    letI : (constructibleFromClass A) ⊧ₘ* 𝗭 := constructibleFrom_modelsZermelo hA
    letI : (constructibleFromClass A) ⊧ₘ* 𝗭𝗙 := constructibleFrom_modelsZF hA
    exact constructibleOver_subset_innerModel
      (U := constructibleFromClass A)
      (constructibleFromClass_isTransitive hA)
      (fun α hα ↦ isConstructibleFrom_of_isOrdinal hA hα)
      (isConstructibleFrom_self A) x
  · letI : Nonempty (constructibleOverClass A) := constructibleFromNonempty _
    letI : (constructibleOverClass A) ⊧ₘ* 𝗭 := constructibleOver_modelsZermelo A
    letI : (constructibleOverClass A) ⊧ₘ* 𝗭𝗙 := constructibleOver_modelsZF A
    exact constructibleFrom_subset_innerModel
      (U := constructibleOverClass A)
      (constructibleOverClass_isTransitive A)
      (fun α hα ↦ isConstructibleOver_of_isOrdinal A hα)
      hA (isConstructibleOver_self A) x

/-- `L(∅) = L`. -/
theorem isConstructibleOver_empty_iff_isConstructible (x : V) :
    IsConstructibleOver (∅ : V) x ↔ IsConstructible x := by
  rw [isConstructibleOver_iff_isConstructibleFrom_of_isTransitive inferInstance]
  simp only [IsConstructibleFrom, IsConstructible, constructibleFromHierarchy_empty]

section ConstructibleOverModel
attribute [local instance] constructibleOver_modelsZermelo constructibleOver_modelsZF
local instance (A : V) : Nonempty (constructibleOverClass A) := constructibleFromNonempty _
local instance (A : V) : (constructibleOverClass A) ⊧ₘ* 𝗭 := constructibleOver_modelsZermelo A
local instance (A : V) : (constructibleOverClass A) ⊧ₘ* 𝗭𝗙 := constructibleOver_modelsZF A

/-- The set `A` viewed as an element of `L(A)`. -/
def constructibleOverSelfElem (A : V) : ConstructibleOver V A :=
  ⟨A, isConstructibleOver_self A⟩

/-- Inside `L(A)`, every set belongs to `L(A)`. -/
theorem constructibleOver_isInternallyConstructibleOver (A : V) (x : ConstructibleOver V A) :
    IsConstructibleOver (constructibleOverSelfElem A) x := by
  obtain ⟨α, hα, hx⟩ := x.property
  let αL : ConstructibleOver V A := ⟨α, isConstructibleOver_of_isOrdinal A hα⟩
  let TL : ConstructibleOver V A :=
    transitiveClosure (SetTheory.singleton (constructibleOverSelfElem A))
  have hTEq : TL.val = transitiveClosure (SetTheory.singleton A) := by
    rw [transitiveClosure_values_agree (U := constructibleOverClass A)
      (constructibleOverClass_isTransitive A),
      singleton_subtype_eq (U := constructibleOverClass A)
      (constructibleOverClass_isTransitive A)]
    rfl
  refine ⟨αL, (isOrdinal_subtype_iff (constructibleOverClass_isTransitive A) αL).mpr hα, ?_⟩
  change x.val ∈ (constructibleFromHierarchy TL αL).val
  rw [constructibleFromHierarchy_values_agree (U := constructibleOverClass A)
    (constructibleOverClass_isTransitive A) TL αL
    (hTEq.symm ▸ transitiveClosure.isTransitive _) hα, hTEq]
  exact hx

end ConstructibleOverModel

end Consequences

end LO.FirstOrder.SetTheory
