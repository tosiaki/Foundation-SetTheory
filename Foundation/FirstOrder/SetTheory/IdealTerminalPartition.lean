module

public import Foundation.FirstOrder.SetTheory.IdealTerminalCells

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

noncomputable def idealTerminalFamily (F I X θ : V) : V :=
  {A ∈ ℘ X; A ≠ ∅ ∧ A ∈ I ∧
    ∃ i ∈ θ, IsLimitOrdinal i ∧ A ∈ idealLimitPieces X (F ↾ i) i}

@[simp] theorem mem_idealTerminalFamily {F I X θ A : V} :
    A ∈ idealTerminalFamily F I X θ ↔ A ⊆ X ∧ A ≠ ∅ ∧ A ∈ I ∧
      ∃ i ∈ θ, IsLimitOrdinal i ∧ A ∈ idealLimitPieces X (F ↾ i) i := by
  simp only [idealTerminalFamily, mem_sep_iff, mem_power_iff]

instance idealTerminalFamily.definable : ℒₛₑₜ-function₄[V] idealTerminalFamily := by
  have hd : ℒₛₑₜ-relation₅[V] (fun H F I X θ ↦ ∀ A, A ∈ H ↔
    A ⊆ X ∧ A ≠ ∅ ∧ A ∈ I ∧
      ∃ i ∈ θ, IsLimitOrdinal i ∧ A ∈ idealLimitPieces X (F ↾ i) i) := by definability
  apply hd.of_iff
  intro v
  change v 0 = idealTerminalFamily (v 1) (v 2) (v 3) (v 4) ↔ _
  simp only [mem_ext_iff, mem_idealTerminalFamily]

theorem IsIdealLevelSystem.restricted_levels {F s I X θ i : V}
    (h : IsIdealLevelSystem F s I X θ) (hs : IsIdealSplitSelector s I X)
    (hI : IsIdealOn I X) (hi : i ∈ θ) :
    ∀ j ∈ i, IsPositiveDisjointFamily I X ((F ↾ i) ‘ j) := by
  intro j hj
  rw [restrict_value_eq_on_domain h.2.1
    (restrict_mem_function_of_subset h.2.1 (h.1.transitive _ hi)) hj]
  exact h.level hs hI j (h.1.transitive _ hi _ hj)

/-- A null limit cell cannot meet any positive cell at its terminal level. -/
theorem IsIdealLevelSystem.terminal_avoids_level {F s I X θ i A B : V}
    (h : IsIdealLevelSystem F s I X θ) (hs : IsIdealSplitSelector s I X)
    (hI : IsIdealOn I X) (hi : i ∈ θ) (hl : IsLimitOrdinal i)
    (hA : A ∈ idealLimitPieces X (F ↾ i) i) (hAI : A ∈ I)
    (hB : B ∈ F ‘ i) : A ∩ B = ∅ := by
  have hp := (h.level hs hI i hi).2.1 B hB
  rw [h.limit hi hl] at hB
  apply idealLimitPieces_disjoint (h.restricted_levels hs hI hi)
    A hA B (mem_sdiff_iff.mp hB).1
  intro he
  exact hp (he ▸ hAI)

theorem IsIdealLevelSystem.terminal_disjoint {F s I X θ : V}
    (h : IsIdealLevelSystem F s I X θ) (hs : IsIdealSplitSelector s I X)
    (hI : IsIdealOn I X) :
    ∀ A ∈ idealTerminalFamily F I X θ, ∀ B ∈ idealTerminalFamily F I X θ,
      A ≠ B → A ∩ B = ∅ := by
  intro A hA B hB hne
  obtain ⟨_, _, hAI, i, hi, hli, hAi⟩ := mem_idealTerminalFamily.mp hA
  obtain ⟨_, _, hBI, j, hj, hlj, hBj⟩ := mem_idealTerminalFamily.mp hB
  have hsep (C D k l : V) (hk : k ∈ θ) (hl : l ∈ θ)
      (hlk : IsLimitOrdinal k) (hC : C ∈ idealLimitPieces X (F ↾ k) k)
      (hCI : C ∈ I) (hD : D ∈ idealLimitPieces X (F ↾ l) l) (hkl : k ∈ l) :
      ∀ x, x ∈ C → x ∈ D → False := by
    intro x hxC hxD
    obtain ⟨_, b, hb, hbl, he⟩ := mem_idealLimitPieces.mp hD
    have hxcell := (mem_intersectionWithin.mp (he ▸ hxD)).2 _ (value_mem_range hb hkl)
    have hcell := hbl k hkl
    rw [restrict_value_eq_on_domain h.2.1
      (restrict_mem_function_of_subset h.2.1 (h.1.transitive _ hl)) hkl] at hcell
    exact not_mem_empty ((h.terminal_avoids_level hs hI hk hlk hC hCI hcell) ▸
      mem_inter_iff.mpr ⟨hxC, hxcell⟩)
  letI := h.1.of_mem hi
  letI := h.1.of_mem hj
  rcases IsOrdinal.mem_trichotomy (α := i) (β := j) with hij | he | hji
  · apply mem_ext_iff.mpr
    intro x
    constructor
    · intro hx
      exact (hsep A B i j hi hj hli hAi hAI hBj hij x
        (mem_inter_iff.mp hx).1 (mem_inter_iff.mp hx).2).elim
    · intro hx; exact (not_mem_empty hx).elim
  · subst j
    exact idealLimitPieces_disjoint (h.restricted_levels hs hI hi) A hAi B hBj hne
  · apply mem_ext_iff.mpr
    intro x
    constructor
    · intro hx
      exact (hsep B A j i hj hi hlj hBj hBI hAi hji x
        (mem_inter_iff.mp hx).2 (mem_inter_iff.mp hx).1).elim
    · intro hx; exact (not_mem_empty hx).elim

theorem IsIdealLevelSystem.terminal_union {F s I X θ : V}
    (h : IsIdealLevelSystem F s I X θ) (hs : IsIdealSplitSelector s I X)
    (hI : IsIdealOn I X) (hcc : HasCountableDisjointPositiveSets I X)
    (hθ : IsLimitOrdinal θ) (hu : ¬ θ ≤# (ω : V)) :
    ⋃ˢ (idealTerminalFamily F I X θ) = X := by
  apply mem_ext_iff.mpr
  intro x
  constructor
  · intro hx
    obtain ⟨A, hA, hxA⟩ := mem_sUnion_iff.mp hx
    exact (mem_idealTerminalFamily.mp hA).1 x hxA
  · intro hx
    obtain ⟨i, hi, hl, _, A, hA, hAI, hxA⟩ :=
      h.exists_terminal_cell hs hI hcc hθ hu hx
    exact mem_sUnion_iff.mpr ⟨A, mem_idealTerminalFamily.mpr
      ⟨(mem_idealLimitPieces.mp hA).1, fun he ↦ not_mem_empty (he ▸ hxA),
        hAI, i, hi, hl, hA⟩, hxA⟩

end LO.FirstOrder.SetTheory
