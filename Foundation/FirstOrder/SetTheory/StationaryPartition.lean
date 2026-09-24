module

public import Foundation.FirstOrder.SetTheory.StationaryCofinalMatrix
public import Foundation.FirstOrder.SetTheory.PowerSetQuotient

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A κ-indexed disjoint stationary partition covering exactly S. -/
def IsStationaryPartitionOn (P S κ : V) : Prop :=
  P ∈ (℘ S) ^ κ ∧ (∀ i ∈ κ, IsStationaryInOrdinal (P ‘ i) κ) ∧
  (∀ i ∈ κ, ∀ j ∈ κ, i ≠ j → (P ‘ i) ∩ (P ‘ j) = ∅) ∧ ⋃ˢ range P = S

instance IsStationaryPartitionOn.definable : ℒₛₑₜ-relation₃[V] IsStationaryPartitionOn := by
  unfold IsStationaryPartitionOn
  definability

theorem IsStationaryPartitionOn.range_cardEQ {P S κ : V} (hP : IsStationaryPartitionOn P S κ)
    (hκ : IsCardinal κ) (hω : (ω : V) ∈ κ) : range P ≋ κ := by
  have hinj : Injective P := by
    intro i j A hiA hjA
    have hi := (mem_of_mem_functions hP.1 hiA).1
    have hj := (mem_of_mem_functions hP.1 hjA).1
    by_contra hne
    obtain ⟨x, hxi, _⟩ := (hP.2.1 i hi).exists_above hκ hω hω
    have he := (value_eq_of_kpair_mem hP.1 hiA).trans (value_eq_of_kpair_mem hP.1 hjA).symm
    exact not_mem_empty (hP.2.2.1 i hi j hj hne ▸ mem_inter_iff.mpr ⟨hxi, he ▸ hxi⟩)
  exact (CardEQ.of_bijective ⟨mem_function_range_of_mem_function hP.1, hinj, rfl⟩).symm

noncomputable def stationaryLevelValues (g S κ : V) : V :=
  sep κ (fun β ↦ IsStationaryInOrdinal (functionLevelSet g S β) κ) (by definability)

@[simp] theorem mem_stationaryLevelValues {g S κ β : V} :
    β ∈ stationaryLevelValues g S κ ↔ β ∈ κ ∧ IsStationaryInOrdinal (functionLevelSet g S β) κ := mem_sep_iff

instance stationaryLevelValues.definable : ℒₛₑₜ-function₃[V] stationaryLevelValues := by
  have hd : ℒₛₑₜ-relation₄[V] (fun A g S κ ↦ ∀ β, β ∈ A ↔
      β ∈ κ ∧ IsStationaryInOrdinal (functionLevelSet g S β) κ) := by definability
  apply hd.of_iff
  intro v
  change v 0 = stationaryLevelValues (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff, mem_stationaryLevelValues]

noncomputable def regressiveTail (g S b : V) : V :=
  sep S (fun x ↦ b ∈ g ‘ x) (by definability)

@[simp] theorem mem_regressiveTail {g S b x : V} :
    x ∈ regressiveTail g S b ↔ x ∈ S ∧ b ∈ g ‘ x := mem_sep_iff

instance regressiveTail.definable : ℒₛₑₜ-function₃[V] regressiveTail := by
  have hd : ℒₛₑₜ-relation₄[V] (fun A g S b ↦ ∀ x, x ∈ A ↔ x ∈ S ∧ b ∈ g ‘ x) := by definability
  apply hd.of_iff
  intro v
  change v 0 = regressiveTail (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff, mem_regressiveTail]

theorem stationary_levels_unbounded (hAC : HasChoice V) {g S κ : V}
    (hκ : IsCardinal κ) (hreg : IsRegular κ) (hω : (ω : V) ∈ κ)
    (hS : S ⊆ κ) (hg : IsRegressiveOn g S κ)
    (hTail : ∀ b ∈ κ, IsStationaryInOrdinal (regressiveTail g S b) κ) :
    IsUnboundedInOrdinal (stationaryLevelValues g S κ) κ := by
  have hw (b : V) (hb : b ∈ κ) : ∃ β ∈ stationaryLevelValues g S κ, b ∈ β := by
    let T := regressiveTail g S b
    have htS : T ⊆ S := fun x hx ↦ (mem_regressiveTail.mp hx).1
    have htx (x : V) (hx : x ∈ T) : b ∈ g ‘ x := (mem_regressiveTail.mp hx).2
    obtain ⟨f, hf, hSpec⟩ := graph_exists_mem_function_of_definableFunction T κ
      (fun x ↦ g ‘ x) (by definability)
      (fun x hx ↦ range_subset_of_mem_function hg.1 _ (value_mem_range hg.1 (htS x hx)))
    have hv (x : V) (hx : x ∈ T) : f ‘ x = g ‘ x :=
      value_eq_of_kpair_mem hf ((hSpec x hx _).mpr rfl)
    obtain ⟨β, hβ, hStat⟩ := pressingDown_stationary_level hAC hκ hreg hω (hTail b hb)
      ⟨hf, fun x hx ↦ (hv x hx).symm ▸ hg.2 x (htS x hx)⟩
    have hFull : IsStationaryInOrdinal (functionLevelSet g S β) κ := hStat.mono (by
      intro x hx
      obtain ⟨hxt, he⟩ := mem_functionLevelSet.mp hx
      exact mem_functionLevelSet.mpr ⟨htS x hxt, (hv x hxt).symm.trans he⟩)
      (fun x hx ↦ hS x (mem_functionLevelSet.mp hx).1)
    obtain ⟨x, hx, _⟩ := hStat.exists_above hκ hω hω
    obtain ⟨hxt, he⟩ := mem_functionLevelSet.mp hx
    exact ⟨β, mem_stationaryLevelValues.mpr ⟨hβ, hFull⟩,
      ((hv x hxt).symm.trans he) ▸ htx x hxt⟩
  refine ⟨hκ.1, sep_subset, subset_antisymm ?_ ?_⟩
  · intro x hx
    obtain ⟨y, hy, hxy⟩ := mem_sUnion_iff.mp hx
    exact hκ.1.transitive y (mem_stationaryLevelValues.mp hy).1 x hxy
  · intro b hb
    obtain ⟨β, hβ, hbβ⟩ := hw b hb
    exact mem_sUnion_iff.mpr ⟨β, hβ, hbβ⟩

theorem disjoint_stationary_fibers {g S κ : V}
    (hκ : IsCardinal κ) (hreg : IsRegular κ) (hω : (ω : V) ∈ κ)
    (hG : IsUnboundedInOrdinal (stationaryLevelValues g S κ) κ) :
    ∃ F ∈ (℘ S) ^ κ, (∀ i ∈ κ, IsStationaryInOrdinal (F ‘ i) κ) ∧
      ∀ i ∈ κ, ∀ j ∈ κ, i ≠ j → (F ‘ i) ∩ (F ‘ j) = ∅ := by
  obtain ⟨e, he⟩ := hG.exists_bijective hκ hreg hω
  obtain ⟨F, hF, hSpec⟩ := graph_exists_mem_function_of_definableFunction κ (℘ S)
    (fun i ↦ functionLevelSet g S (e ‘ i)) (by definability)
    (fun _ _ ↦ mem_power_iff.mpr (fun x hx ↦ (mem_functionLevelSet.mp hx).1))
  have hv (i : V) (hi : i ∈ κ) : F ‘ i = functionLevelSet g S (e ‘ i) :=
    value_eq_of_kpair_mem hF ((hSpec i hi _).mpr rfl)
  refine ⟨F, hF, fun i hi ↦ (hv i hi).symm ▸ (mem_stationaryLevelValues.mp
    (range_subset_of_mem_function he.1 _ (value_mem_range he.1 hi))).2, ?_⟩
  intro i hi j hj hne
  ext x
  simp only [not_mem_empty, iff_false]
  intro hx
  obtain ⟨hxi, hxj⟩ := mem_inter_iff.mp hx
  rw [hv i hi] at hxi
  rw [hv j hj] at hxj
  exact hne (function_injective_value he.1 he.2.1 hi hj
    ((mem_functionLevelSet.mp hxi).2.symm.trans (mem_functionLevelSet.mp hxj).2))

/-- Add all leftover points to the zeroth piece. -/
noncomputable def completedStationaryPiece (F S i : V) : V :=
  sep S (fun x ↦ x ∈ F ‘ i ∨ (i = 0 ∧ x ∉ ⋃ˢ range F)) (by definability)

@[simp] theorem mem_completedStationaryPiece {F S i x : V} :
    x ∈ completedStationaryPiece F S i ↔ x ∈ S ∧ (x ∈ F ‘ i ∨ (i = 0 ∧ x ∉ ⋃ˢ range F)) := mem_sep_iff

instance completedStationaryPiece.definable : ℒₛₑₜ-function₃[V] completedStationaryPiece := by
  have hd : ℒₛₑₜ-relation₄[V] (fun A F S i ↦ ∀ x, x ∈ A ↔
      x ∈ S ∧ (x ∈ F ‘ i ∨ (i = 0 ∧ x ∉ ⋃ˢ range F))) := by definability
  apply hd.of_iff
  intro v
  change v 0 = completedStationaryPiece (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff, mem_completedStationaryPiece]

theorem stationary_partition_of_disjoint_family {F S κ : V}
    (hκ : IsCardinal κ) (hω : (ω : V) ∈ κ) (hS : S ⊆ κ)
    (hF : F ∈ (℘ S) ^ κ) (hStat : ∀ i ∈ κ, IsStationaryInOrdinal (F ‘ i) κ)
    (hDis : ∀ i ∈ κ, ∀ j ∈ κ, i ≠ j → (F ‘ i) ∩ (F ‘ j) = ∅) :
    ∃ P, IsStationaryPartitionOn P S κ := by
  have hfS (i : V) (hi : i ∈ κ) : F ‘ i ⊆ S :=
    mem_power_iff.mp (range_subset_of_mem_function hF _ (value_mem_range hF hi))
  obtain ⟨P, hP, hSpec⟩ := graph_exists_mem_function_of_definableFunction κ (℘ S)
    (completedStationaryPiece F S) (by definability)
    (fun _ _ ↦ mem_power_iff.mpr (fun x hx ↦ (mem_completedStationaryPiece.mp hx).1))
  have hv (i : V) (hi : i ∈ κ) : P ‘ i = completedStationaryPiece F S i :=
    value_eq_of_kpair_mem hP ((hSpec i hi _).mpr rfl)
  have hmem (i : V) (hi : i ∈ κ) (x : V) : x ∈ P ‘ i ↔
      x ∈ S ∧ (x ∈ F ‘ i ∨ (i = 0 ∧ x ∉ ⋃ˢ range F)) := by rw [hv i hi, mem_completedStationaryPiece]
  refine ⟨P, hP, ?_, ?_, subset_antisymm ?_ ?_⟩
  · intro i hi
    exact (hStat i hi).mono (fun x hx ↦ (hmem i hi x).mpr ⟨hfS i hi x hx, Or.inl hx⟩)
      (fun x hx ↦ hS x ((hmem i hi x).mp hx).1)
  · intro i hi j hj hne
    ext x
    simp only [not_mem_empty, iff_false]
    intro hx
    obtain ⟨hxi, hxj⟩ := mem_inter_iff.mp hx
    rcases ((hmem i hi x).mp hxi).2 with hxi | ⟨hi0, hxi⟩ <;>
      rcases ((hmem j hj x).mp hxj).2 with hxj | ⟨hj0, hxj⟩
    · exact not_mem_empty (hDis i hi j hj hne ▸ mem_inter_iff.mpr ⟨hxi, hxj⟩)
    · exact hxj (mem_sUnion_iff.mpr ⟨F ‘ i, value_mem_range hF hi, hxi⟩)
    · exact hxi (mem_sUnion_iff.mpr ⟨F ‘ j, value_mem_range hF hj, hxj⟩)
    · exact hne (hi0.trans hj0.symm)
  · intro x hx
    obtain ⟨A, hA, hxa⟩ := mem_sUnion_iff.mp hx
    exact mem_power_iff.mp (range_subset_of_mem_function hP A hA) x hxa
  · intro x hx
    by_cases hu : x ∈ ⋃ˢ range F
    · obtain ⟨A, hA, hxa⟩ := mem_sUnion_iff.mp hu
      obtain ⟨i, hi, he⟩ := function_range_preimage hF hA
      exact mem_sUnion_iff.mpr ⟨P ‘ i, value_mem_range hP hi,
        (hmem i hi x).mpr ⟨hx, Or.inl (he.symm ▸ hxa)⟩⟩
    · have h0 : (0 : V) ∈ κ := hκ.1.transitive _ hω _ zero_mem_ω
      exact mem_sUnion_iff.mpr ⟨P ‘ 0, value_mem_range hP h0,
        (hmem 0 h0 x).mpr ⟨hx, Or.inr ⟨rfl, hu⟩⟩⟩

end LO.FirstOrder.SetTheory
