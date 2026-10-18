module

public import Foundation.FirstOrder.SetTheory.PerfectTree
public import Foundation.FirstOrder.SetTheory.UniversalOpenSet

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A countably branching neighborhood scheme. The selector is indexed
by depth, current neighborhood, and the next Baire digit. -/
noncomputable def baireSchemeStep (f c s : V) : V :=
  ⟨succ (kpair.π₁ s), f ‘ ⟨⟨kpair.π₁ s, kpair.π₂ s⟩ₖ, c ‘ (kpair.π₁ s)⟩ₖ⟩ₖ

instance baireSchemeStep.definable : ℒₛₑₜ-function₃[V] baireSchemeStep := by
  unfold baireSchemeStep
  definability

noncomputable def baireSchemeState (f U c n : V) : V :=
  IsOrdinal.transfiniteRecursionValueFn
    (IsOrdinal.SuccLimitRecursionStep ⟨(0 : V), U⟩ₖ (baireSchemeStep f c)) n

omit [V ⊧ₘ* 𝗭𝗙] in
theorem baireSchemeState_definable (f U : V) :
    ℒₛₑₜ-function₂[V] (baireSchemeState f U) := by
  have hStep : ℒₛₑₜ-function₂[V] (baireSchemeStep f) := by definability
  let Φ : V → V → V := fun c r ↦
    IsOrdinal.SuccLimitRecursionStep ⟨(0 : V), U⟩ₖ (baireSchemeStep f c) r
  have hΦ : ℒₛₑₜ-function₂[V] Φ :=
    IsOrdinal.succLimitRecursionStep_definable_varF ⟨(0 : V), U⟩ₖ
      (baireSchemeStep f) hStep
  simpa [baireSchemeState, IsOrdinal.transfiniteRecursionValueFnVar, Φ] using
    (IsOrdinal.transfiniteRecursionValueFnVar_definable (Φ := Φ) hΦ)

theorem baireSchemeState_zero (f U c : V) :
    baireSchemeState f U c 0 = ⟨(0 : V), U⟩ₖ := by
  unfold baireSchemeState
  exact IsOrdinal.succLimitRecursionStep_zero_transfiniteRecursionValueFn
    ⟨(0 : V), U⟩ₖ (baireSchemeStep f c) (by definability)

theorem baireSchemeState_succ (f U c : V) {n : V} (hn : n ∈ (ω : V)) :
    baireSchemeState f U c (succ n) = baireSchemeStep f c (baireSchemeState f U c n) := by
  unfold baireSchemeState
  exact IsOrdinal.succLimitRecursionStep_successor_transfiniteRecursionValueFn
    ⟨(0 : V), U⟩ₖ (baireSchemeStep f c) (by definability) (IsOrdinal.nat hn)

theorem baireSchemeState_fst (f U c : V) {n : V} (hn : n ∈ (ω : V)) :
    kpair.π₁ (baireSchemeState f U c n) = n := by
  letI := baireSchemeState_definable (V := V) f U
  let P : V → Prop := fun n ↦ kpair.π₁ (baireSchemeState f U c n) = n
  have hP : ℒₛₑₜ-predicate[V] P := by dsimp [P]; definability
  apply naturalNumber_induction (P := P) hP ?_ ?_ n hn
  · simp [P, baireSchemeState_zero]
  · intro m hm ih
    simp [P, baireSchemeState_succ f U c hm, baireSchemeStep, ih]

noncomputable def baireSchemeNode (f U c n : V) : V :=
  kpair.π₂ (baireSchemeState f U c n)

omit [V ⊧ₘ* 𝗭𝗙] in
theorem baireSchemeNode_definable (f U : V) :
    ℒₛₑₜ-function₂[V] (baireSchemeNode f U) := by
  letI := baireSchemeState_definable (V := V) f U
  unfold baireSchemeNode
  definability

@[simp] theorem baireSchemeNode_zero (f U c : V) : baireSchemeNode f U c 0 = U := by
  simp [baireSchemeNode, baireSchemeState_zero]

theorem baireSchemeNode_succ (f U c : V) {n : V} (hn : n ∈ (ω : V)) :
    baireSchemeNode f U c (succ n) = f ‘ ⟨⟨n, baireSchemeNode f U c n⟩ₖ, c ‘ n⟩ₖ := by
  simp [baireSchemeNode, baireSchemeState_succ f U c hn,
    baireSchemeStep, baireSchemeState_fst f U c hn]

theorem baireSchemeNode_eq_of_prefix (f U : V) {c b n : V} (hn : n ∈ (ω : V))
    (hcb : ∀ i ∈ n, c ‘ i = b ‘ i) :
    baireSchemeNode f U c n = baireSchemeNode f U b n := by
  letI := baireSchemeNode_definable (V := V) f U
  let P : V → Prop := fun n ↦ ∀ c b : V,
    (∀ i ∈ n, c ‘ i = b ‘ i) → baireSchemeNode f U c n = baireSchemeNode f U b n
  have hP : ℒₛₑₜ-predicate[V] P := by
    change ℒₛₑₜ-predicate[V] (fun n ↦ ∀ c b : V,
      (∀ i ∈ n, c ‘ i = b ‘ i) → baireSchemeNode f U c n = baireSchemeNode f U b n)
    apply Language.Definable.all
    apply Language.Definable.all
    apply Language.Definable.imp
    · definability
    · apply Language.DefinableRel.comp (P := fun x y : V ↦ x = y)
      · exact Language.DefinableFunction₂.comp (F := baireSchemeNode f U)
          (by definability) (by definability)
      · exact Language.DefinableFunction₂.comp (F := baireSchemeNode f U)
          (by definability) (by definability)
  have hall : ∀ n ∈ (ω : V), P n := by
    apply naturalNumber_induction (P := P) hP
    · intro c b _; simp
    · intro m hm ih c b h
      rw [baireSchemeNode_succ f U c hm, baireSchemeNode_succ f U b hm,
        ih c b (fun i hi ↦ h i (mem_succ_iff.mpr (Or.inr hi))), h m (mem_succ_self m)]
  exact hall n hn c b hcb

theorem baireSchemeNode_mem {f U H c n : V} (hU : U ∈ H)
    (hc : c ∈ (ω : V) ^ (ω : V))
    (hf : ∀ n ∈ (ω : V), ∀ W ∈ H, ∀ k ∈ (ω : V), f ‘ ⟨⟨n, W⟩ₖ, k⟩ₖ ∈ H)
    (hn : n ∈ (ω : V)) : baireSchemeNode f U c n ∈ H := by
  letI := baireSchemeNode_definable (V := V) f U
  let P : V → Prop := fun n ↦ baireSchemeNode f U c n ∈ H
  have hP : ℒₛₑₜ-predicate[V] P := by dsimp [P]; definability
  apply naturalNumber_induction (P := P) hP ?_ ?_ n hn
  · simpa [P] using hU
  · intro m hm ih
    rw [show P (succ m) ↔ baireSchemeNode f U c (succ m) ∈ H from Iff.rfl,
      baireSchemeNode_succ f U c hm]
    exact hf m hm _ ih _ (range_subset_of_mem_function hc _ (value_mem_range hc hm))

theorem exists_baireSchemeBranch {f U H c : V} (hU : U ∈ H)
    (hc : c ∈ (ω : V) ^ (ω : V))
    (hf : ∀ n ∈ (ω : V), ∀ W ∈ H, ∀ k ∈ (ω : V), f ‘ ⟨⟨n, W⟩ₖ, k⟩ₖ ∈ H) :
    ∃ b ∈ H ^ (ω : V), ∀ n ∈ (ω : V), b ‘ n = baireSchemeNode f U c n := by
  letI := baireSchemeNode_definable (V := V) f U
  obtain ⟨b, hb, hg⟩ := graph_exists_mem_function_of_definableFunction
    (ω : V) H (baireSchemeNode f U c) (by definability)
    (fun n hn ↦ baireSchemeNode_mem hU hc hf hn)
  exact ⟨b, hb, fun n hn ↦ value_eq_of_kpair_mem hb ((hg n hn _).mpr rfl)⟩

end LO.FirstOrder.SetTheory
