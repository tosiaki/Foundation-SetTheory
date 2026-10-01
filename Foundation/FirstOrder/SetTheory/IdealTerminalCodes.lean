module

public import Foundation.FirstOrder.SetTheory.IdealTerminalPartition

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- The positive cells containing a terminal cell form its canonical path code. -/
noncomputable def idealTerminalCode (F A : V) : V :=
  {B ∈ ⋃ˢ (range F); A ⊆ B}

@[simp] theorem mem_idealTerminalCode {F A B : V} :
    B ∈ idealTerminalCode F A ↔ B ∈ ⋃ˢ (range F) ∧ A ⊆ B := by
  simp only [idealTerminalCode, mem_sep_iff]

instance idealTerminalCode.definable : ℒₛₑₜ-function₂[V] idealTerminalCode := by
  have hd : ℒₛₑₜ-relation₃[V] (fun C F A ↦ ∀ B, B ∈ C ↔ B ∈ ⋃ˢ (range F) ∧ A ⊆ B) := by
    definability
  apply hd.of_iff
  intro v
  change v 0 = idealTerminalCode (v 1) (v 2) ↔ _
  simp only [mem_ext_iff, mem_idealTerminalCode]

/-- The path code determines the terminal cell by intersection. -/
theorem IsIdealLevelSystem.terminalCode_intersection {F s I X θ A : V}
    (h : IsIdealLevelSystem F s I X θ) (hA : A ∈ idealTerminalFamily F I X θ) :
    intersectionWithin X (idealTerminalCode F A) = A := by
  obtain ⟨hAX, _, _, i, hi, _, hAi⟩ := mem_idealTerminalFamily.mp hA
  obtain ⟨_, b, hb, hbl, he⟩ := mem_idealLimitPieces.mp hAi
  have hval (j : V) (hj : j ∈ i) : b ‘ j ∈ F ‘ j := by
    have hh := hbl j hj
    rw [restrict_value_eq_on_domain h.2.1
      (restrict_mem_function_of_subset h.2.1 (h.1.transitive _ hi)) hj] at hh
    exact hh
  have hcode : range b ⊆ idealTerminalCode F A := by
    intro B hB
    obtain ⟨j, hjB⟩ := mem_range_iff.mp hB
    have hj := (mem_of_mem_functions hb hjB).1
    have hv := value_eq_of_kpair_mem hb hjB
    apply mem_idealTerminalCode.mpr
    constructor
    · exact mem_sUnion_iff.mpr ⟨F ‘ j,
        value_mem_range h.2.1 (h.1.transitive _ hi _ hj), hv ▸ hval j hj⟩
    · intro x hx
      exact (mem_intersectionWithin.mp (he ▸ hx)).2 B hB
  apply mem_ext_iff.mpr
  intro x
  constructor
  · intro hx
    rw [he]
    obtain ⟨hxX, hall⟩ := mem_intersectionWithin.mp hx
    exact mem_intersectionWithin.mpr ⟨hxX, fun B hB ↦ hall B (hcode B hB)⟩
  · intro hx
    exact mem_intersectionWithin.mpr ⟨hAX x hx,
      fun B hB ↦ (mem_idealTerminalCode.mp hB).2 x hx⟩

theorem IsIdealLevelSystem.terminalCode_injective {F s I X θ A B : V}
    (h : IsIdealLevelSystem F s I X θ)
    (hA : A ∈ idealTerminalFamily F I X θ) (hB : B ∈ idealTerminalFamily F I X θ)
    (he : idealTerminalCode F A = idealTerminalCode F B) : A = B := by
  rw [← h.terminalCode_intersection hA, ← h.terminalCode_intersection hB, he]

/-- Every code is exactly the range of any branch witnessing its terminal cell. -/
theorem IsIdealLevelSystem.terminalCode_eq_range {F s I X θ A i b : V}
    (h : IsIdealLevelSystem F s I X θ) (hs : IsIdealSplitSelector s I X)
    (hI : IsIdealOn I X) (hi : i ∈ θ) (hli : IsLimitOrdinal i)
    (hAI : A ∈ I) (hne : A ≠ ∅) (hb : b ∈ (℘ X) ^ i)
    (hbl : ∀ j ∈ i, b ‘ j ∈ (F ↾ i) ‘ j)
    (he : A = intersectionWithin X (range b)) :
    idealTerminalCode F A = range b := by
  classical
  have hAX : A ⊆ X := fun x hx ↦ (mem_intersectionWithin.mp (he ▸ hx)).1
  have hAi : A ∈ idealLimitPieces X (F ↾ i) i :=
    mem_idealLimitPieces.mpr ⟨hAX, b, hb, hbl, he⟩
  have hex : ∃ x, x ∈ A := by
    by_contra hn
    apply hne
    apply mem_ext_iff.mpr
    intro x
    constructor
    · intro hx; exact (hn ⟨x, hx⟩).elim
    · intro hx; exact (not_mem_empty hx).elim
  obtain ⟨x, hx⟩ := hex
  have hval (j : V) (hj : j ∈ i) : b ‘ j ∈ F ‘ j := by
    have hh := hbl j hj
    rw [restrict_value_eq_on_domain h.2.1
      (restrict_mem_function_of_subset h.2.1 (h.1.transitive _ hi)) hj] at hh
    exact hh
  apply mem_ext_iff.mpr
  intro B
  constructor
  · intro hB
    obtain ⟨hBF, hAB⟩ := mem_idealTerminalCode.mp hB
    obtain ⟨L, hL, hBL⟩ := mem_sUnion_iff.mp hBF
    obtain ⟨j, hjL⟩ := mem_range_iff.mp hL
    have hj := (mem_of_mem_functions h.2.1 hjL).1
    have hBj : B ∈ F ‘ j := (value_eq_of_kpair_mem h.2.1 hjL).symm ▸ hBL
    have hxB := hAB x hx
    letI := h.1.of_mem hi
    letI := h.1.of_mem hj
    rcases IsOrdinal.mem_trichotomy (α := j) (β := i) with hji | hji | hij
    · have hxb := (mem_intersectionWithin.mp (he ▸ hx)).2 _ (value_mem_range hb hji)
      have heB := (h.level hs hI j hj).eq_of_common_point hBj (hval j hji) hxB hxb
      exact heB.symm ▸ value_mem_range hb hji
    · subst j
      exact (not_mem_empty ((h.terminal_avoids_level hs hI hi hli hAi hAI hBj) ▸
        mem_inter_iff.mpr ⟨hx, hxB⟩)).elim
    · obtain ⟨C, hC, hBC⟩ := h.refines hs hI j hj i hij B hBj
      exact (not_mem_empty ((h.terminal_avoids_level hs hI hi hli hAi hAI hC) ▸
        mem_inter_iff.mpr ⟨hx, hBC x hxB⟩)).elim
  · intro hB
    obtain ⟨j, hjB⟩ := mem_range_iff.mp hB
    have hj := (mem_of_mem_functions hb hjB).1
    have hv := value_eq_of_kpair_mem hb hjB
    exact mem_idealTerminalCode.mpr ⟨mem_sUnion_iff.mpr ⟨F ‘ j,
      value_mem_range h.2.1 (h.1.transitive _ hi _ hj), hv ▸ hval j hj⟩,
      fun y hy ↦ (mem_intersectionWithin.mp (he ▸ hy)).2 B hB⟩

end LO.FirstOrder.SetTheory
