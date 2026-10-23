module

public import Foundation.FirstOrder.SetTheory.Rank

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Every hierarchy stage is closed under taking subsets of its members.
This is rank monotonicity, and does not require a limit stage. -/
theorem IsOrdinal.mem_cumulativeHierarchy_of_subset {κ a b : V}
    (hκ : IsOrdinal κ) (ha : a ∈ cumulativeHierarchy κ) (hba : b ⊆ a) :
    b ∈ cumulativeHierarchy κ := by
  have hRankA := rank_mem_of_mem_cumulativeHierarchy hκ ha
  have hRankBA := rank_mono hba
  apply (mem_cumulativeHierarchy_iff_rank_lt hκ).mpr
  letI := rank_isOrdinal b
  letI := rank_isOrdinal a
  rcases IsOrdinal.subset_iff.mp hRankBA with he | hlt
  · exact he ▸ hRankA
  · exact hκ.transitive _ hRankA _ hlt

/-- Union lowers rank, so union closure also holds at every ordinal stage. -/
theorem IsOrdinal.sUnion_mem_cumulativeHierarchy {κ a : V}
    (hκ : IsOrdinal κ) (ha : a ∈ cumulativeHierarchy κ) :
    ⋃ˢ a ∈ cumulativeHierarchy κ := by
  have hRankA := rank_mem_of_mem_cumulativeHierarchy hκ ha
  have hStage : cumulativeHierarchy (rank a) ∈ cumulativeHierarchy κ :=
    cumulativeHierarchy_mem_of_mem hκ hRankA
  apply hκ.mem_cumulativeHierarchy_of_subset hStage
  intro z hz
  obtain ⟨y, hy, hzy⟩ := mem_sUnion_iff.mp hz
  exact (cumulativeHierarchy_isTransitive (rank_isOrdinal a)).transitive y
    (subset_cumulativeHierarchy_rank a y hy) z hzy

/-- The empty set belongs to every nonzero limit stage. -/
theorem IsLimitOrdinal.empty_mem_cumulativeHierarchy {κ : V} (hκ : IsLimitOrdinal κ) :
    (∅ : V) ∈ cumulativeHierarchy κ := by
  apply (mem_cumulativeHierarchy_iff_rank_lt hκ.1).mpr
  rw [rank_empty]
  letI := hκ.1
  apply IsOrdinal.empty_mem_iff_nonempty.mpr
  apply ne_empty_iff_isNonempty.mp
  simpa only [zero_def] using hκ.2.1

theorem IsLimitOrdinal.nonempty_cumulativeHierarchy {κ : V} (hκ : IsLimitOrdinal κ) :
    IsNonempty (cumulativeHierarchy κ) := ⟨∅, hκ.empty_mem_cumulativeHierarchy⟩

theorem IsLimitOrdinal.transitive_cumulativeHierarchy {κ : V} (hκ : IsLimitOrdinal κ) :
    IsTransitive (cumulativeHierarchy κ) := cumulativeHierarchy_isTransitive hκ.1

theorem IsLimitOrdinal.mem_cumulativeHierarchy_of_subset {κ a b : V}
    (hκ : IsLimitOrdinal κ) (ha : a ∈ cumulativeHierarchy κ) (hba : b ⊆ a) :
    b ∈ cumulativeHierarchy κ := hκ.1.mem_cumulativeHierarchy_of_subset ha hba

/-- Two members of a limit stage belong together to one earlier stage.
Ordinal comparison supplies the bound without selecting any family. -/
theorem IsLimitOrdinal.exists_common_cumulativeHierarchy_stage {κ x y : V}
    (hκ : IsLimitOrdinal κ) (hx : x ∈ cumulativeHierarchy κ) (hy : y ∈ cumulativeHierarchy κ) :
    ∃ α ∈ κ, x ∈ cumulativeHierarchy α ∧ y ∈ cumulativeHierarchy α := by
  obtain ⟨α, hα, hxα⟩ := (mem_cumulativeHierarchy_limit hκ).mp hx
  obtain ⟨β, hβ, hyβ⟩ := (mem_cumulativeHierarchy_limit hκ).mp hy
  rcases hκ.1.trichotomy α hα β hβ with hlt | he | hgt
  · exact ⟨β, hβ, cumulativeHierarchy_subset_of_mem (hκ.1.of_mem hβ) hlt x hxα, hyβ⟩
  · exact ⟨β, hβ, he ▸ hxα, hyβ⟩
  · exact ⟨α, hα, hxα, cumulativeHierarchy_subset_of_mem (hκ.1.of_mem hα) hgt y hyβ⟩

/-- Native unordered pairing is closed at a limit hierarchy stage. -/
theorem IsLimitOrdinal.doubleton_mem_cumulativeHierarchy {κ x y : V}
    (hκ : IsLimitOrdinal κ) (hx : x ∈ cumulativeHierarchy κ) (hy : y ∈ cumulativeHierarchy κ) :
    doubleton x y ∈ cumulativeHierarchy κ := by
  obtain ⟨α, hα, hxα, hyα⟩ := hκ.exists_common_cumulativeHierarchy_stage hx hy
  apply hκ.mem_cumulativeHierarchy_of_subset (cumulativeHierarchy_mem_of_mem hκ.1 hα)
  intro z hz
  rcases mem_doubleton_iff.mp hz with rfl | rfl
  · exact hxα
  · exact hyα

theorem IsLimitOrdinal.sUnion_mem_cumulativeHierarchy {κ a : V}
    (hκ : IsLimitOrdinal κ) (ha : a ∈ cumulativeHierarchy κ) :
    ⋃ˢ a ∈ cumulativeHierarchy κ := hκ.1.sUnion_mem_cumulativeHierarchy ha

/-- Power-set closure uses only the successor closure of the limit ordinal,
not regularity, strong inaccessibility, or any choice principle. -/
theorem IsLimitOrdinal.power_mem_cumulativeHierarchy {κ a : V}
    (hκ : IsLimitOrdinal κ) (ha : a ∈ cumulativeHierarchy κ) :
    ℘ a ∈ cumulativeHierarchy κ := by
  have hRankA := rank_mem_of_mem_cumulativeHierarchy hκ.1 ha
  have hSuccRank : succ (rank a) ∈ κ := hκ.succ_mem hRankA
  have hStage : cumulativeHierarchy (succ (rank a)) ∈ cumulativeHierarchy κ :=
    cumulativeHierarchy_mem_of_mem hκ.1 hSuccRank
  apply hκ.mem_cumulativeHierarchy_of_subset hStage
  intro b hb
  rw [cumulativeHierarchy_succ (rank_isOrdinal a)]
  exact mem_power_iff.mpr (subset_trans (mem_power_iff.mp hb) (subset_cumulativeHierarchy_rank a))

/-- Infinity requires the explicit strict inequality omega < kappa;
it does not follow merely from kappa being a limit ordinal. -/
theorem IsLimitOrdinal.omega_mem_cumulativeHierarchy {κ : V}
    (hκ : IsLimitOrdinal κ) (hω : (ω : V) ∈ κ) : (ω : V) ∈ cumulativeHierarchy κ :=
  ordinal_subset_cumulativeHierarchy hκ.1 (ω : V) hω

end LO.FirstOrder.SetTheory
