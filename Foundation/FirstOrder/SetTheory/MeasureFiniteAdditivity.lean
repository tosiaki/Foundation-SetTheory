module

public import Foundation.FirstOrder.SetTheory.SetMeasure
public import Foundation.FirstOrder.SetTheory.RealTwoTermSeries

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

theorem IsMeasureOn.add_disjoint {μ B X A C : V} (h : IsMeasureOn μ B X)
    (hA : A ∈ B) (hC : C ∈ B) (hd : A ∩ C = ∅) :
    μ ‘ (A ∪ C) = realAdd (μ ‘ A) (μ ‘ C) := by
  classical
  let F : V → V := fun n ↦ if n = 0 then A else if n = 1 then C else ∅
  have hF : ℒₛₑₜ-function₁[V] F := by
    have hh : ℒₛₑₜ-relation[V] (fun z n ↦
        (n = 0 ∧ z = A) ∨ (n ≠ 0 ∧ n = 1 ∧ z = C) ∨
          (n ≠ 0 ∧ n ≠ 1 ∧ z = ∅)) := by definability
    apply hh.of_iff
    intro v
    change v 0 = F (v 1) ↔ _
    dsimp [F]
    split_ifs <;> simp_all
  have hFB : ∀ n ∈ (ω : V), F n ∈ B := by
    intro n _
    dsimp [F]
    split_ifs <;> first | exact hA | exact hC | exact h.1.1.empty_mem
  obtain ⟨f, hf, hg⟩ := graph_exists_mem_function_of_definableFunction (ω : V) B F hF hFB
  have hv (n : V) (hn : n ∈ (ω : V)) : f ‘ n = F n :=
    value_eq_of_kpair_mem hf ((hg n hn _).mpr rfl)
  have hv0 : f ‘ (0 : V) = A := by simpa [F] using hv 0 zero_mem_ω
  have hv1 : f ‘ (1 : V) = C := by simpa [F, one_ne_zero] using hv 1 one_mem_ω
  have hdisj : ∀ i ∈ (ω : V), ∀ j ∈ (ω : V), i ≠ j → (f ‘ i) ∩ (f ‘ j) = ∅ := by
    intro i hi j hj hij
    rw [hv i hi, hv j hj]
    dsimp [F]
    split_ifs <;> simp_all [inter_comm]
  have hu : ⋃ˢ (range f) = A ∪ C := by
    apply mem_ext_iff.mpr
    intro x
    constructor
    · intro hx
      obtain ⟨D, hD, hxD⟩ := mem_sUnion_iff.mp hx
      obtain ⟨n, hnD⟩ := mem_range_iff.mp hD
      have hn := (mem_of_mem_functions hf hnD).1
      have he : F n = D := (hv n hn).symm.trans (value_eq_of_kpair_mem hf hnD)
      rw [← he] at hxD
      dsimp [F] at hxD
      split_ifs at hxD
      · exact mem_union_iff.mpr (Or.inl hxD)
      · exact mem_union_iff.mpr (Or.inr hxD)
      · exact (not_mem_empty hxD).elim
    · intro hx
      rcases mem_union_iff.mp hx with hx | hx
      · exact mem_sUnion_iff.mpr ⟨f ‘ (0 : V), value_mem_range hf zero_mem_ω, hv0.symm ▸ hx⟩
      · exact mem_sUnion_iff.mpr ⟨f ‘ (1 : V), value_mem_range hf one_mem_ω, hv1.symm ▸ hx⟩
  obtain ⟨a, _, ha, hs⟩ := h.2.2.2.2 f hf hdisj
  rw [hu] at hs
  apply hs.eq_add_of_two_terms
  · rw [ha 0 zero_mem_ω, hv0]
  · rw [ha 1 one_mem_ω, hv1]
  · intro n hn hn0 hn1
    rw [ha n hn, hv n hn]
    simpa [F, hn0, hn1] using h.2.2.1

theorem IsAlgebraOfSubsetsOn.diff_mem {B X A C : V} (h : IsAlgebraOfSubsetsOn B X)
    (hA : A ∈ B) (hC : C ∈ B) : A \ C ∈ B := by
  have he : A \ C = A ∩ (X \ C) := by
    apply mem_ext_iff.mpr
    intro x
    have hh := h.subset_space A hA x
    simp only [mem_sdiff_iff, mem_inter_iff]
    tauto
  rw [he]
  exact h.inter_mem A hA _ (h.compl_mem C hC)

/-- A non-atom of positive measure splits into two positive measurable pieces. -/
theorem IsMeasureOn.split_of_not_atom {μ B X A : V}
    (h : IsMeasureOn μ B X) (hA : A ∈ B) (hpos : μ ‘ A ≠ realZero)
    (hna : ¬ IsMeasureAtom μ B A) :
    ∃ C ∈ B, ∃ D ∈ B, C ∪ D = A ∧ C ∩ D = ∅ ∧
      realLT realZero (μ ‘ C) ∧ realLT realZero (μ ‘ D) := by
  obtain ⟨C, hC, hCA, hCpos, hClt⟩ := h.exists_intermediate_of_not_atom hA hpos hna
  have hD := h.1.1.diff_mem hA hC
  have hu : C ∪ (A \ C) = A := by
    apply mem_ext_iff.mpr
    intro x
    have hh := hCA x
    simp only [mem_union_iff, mem_sdiff_iff]
    tauto
  have hd : C ∩ (A \ C) = ∅ := by
    apply mem_ext_iff.mpr
    intro x
    simp only [mem_inter_iff, mem_sdiff_iff, not_mem_empty]
    tauto
  refine ⟨C, hC, A \ C, hD, hu, hd, hCpos, (h.positive_iff_ne_zero hD).mpr ?_⟩
  intro hz
  have he := h.add_disjoint hC hD hd
  rw [hu, hz, realAdd_zero_right hCpos.2.1] at he
  exact (ssubset_def.mp hClt.2.2).2 he.symm

end LO.FirstOrder.SetTheory
