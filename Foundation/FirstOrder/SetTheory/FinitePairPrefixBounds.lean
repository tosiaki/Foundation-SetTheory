module

public import Foundation.FirstOrder.SetTheory.OuterMeasureCoverFlattening

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A finite initial segment of a natural-valued function has a finite
strict bound, proved internally by induction without choice. -/
theorem finite_prefix_bounded {f : V} (hf : f ∈ (ω : V) ^ (ω : V)) :
    ∀ N ∈ (ω : V), ∃ M ∈ (ω : V), ∀ j ∈ N, f ‘ j ∈ M := by
  apply naturalNumber_induction
    (fun N ↦ ∃ M ∈ (ω : V), ∀ j ∈ N, f ‘ j ∈ M) (by definability)
  · exact ⟨0, zero_mem_ω, fun j hj ↦ (not_mem_empty hj).elim⟩
  · intro N hN ih
    obtain ⟨M, hM, hBound⟩ := ih
    have ha := range_subset_of_mem_function hf _ (value_mem_range hf hN)
    letI := IsOrdinal.nat hM
    letI := IsOrdinal.nat ha
    rcases IsOrdinal.subset_or_supset (α := M) (β := f ‘ N) with hMa | haM
    · refine ⟨succ (f ‘ N), ω_succ_closed ha, ?_⟩
      intro j hj
      rcases mem_succ_iff.mp hj with rfl | hj
      · exact mem_succ_self _
      · exact mem_succ_iff.mpr (Or.inr (hMa _ (hBound j hj)))
    · refine ⟨succ M, ω_succ_closed hM, ?_⟩
      intro j hj
      rcases mem_succ_iff.mp hj with rfl | hj
      · rcases IsOrdinal.subset_iff.mp haM with hEq | hLt
        · exact mem_succ_iff.mpr (Or.inl hEq)
        · exact mem_succ_iff.mpr (Or.inr hLt)
      · exact mem_succ_iff.mpr (Or.inr (hBound j hj))

/-- Every finite prefix of any natural-number-pair sequence lies in a
finite rectangle. Neither injectivity nor surjectivity is needed. -/
theorem finite_pair_prefix_in_rectangle {e N : V}
    (he : e ∈ ((ω : V) ×ˢ (ω : V)) ^ (ω : V)) (hN : N ∈ (ω : V)) :
    ∃ M ∈ (ω : V), ∃ K ∈ (ω : V), ∀ j ∈ N, e ‘ j ∈ M ×ˢ K := by
  have hPair : ∀ j ∈ (ω : V),
      kpair.π₁ (e ‘ j) ∈ (ω : V) ∧ kpair.π₂ (e ‘ j) ∈ (ω : V) := by
    intro j hj
    obtain ⟨n, hn, k, hk, hEq⟩ := mem_prod_iff.mp
      (range_subset_of_mem_function he _ (value_mem_range he hj))
    simpa only [hEq, kpair.π₁_kpair, kpair.π₂_kpair] using And.intro hn hk
  obtain ⟨f, hf, hFGraph⟩ := graph_exists_mem_function_of_definableFunction
    (ω : V) ω (fun j ↦ kpair.π₁ (e ‘ j)) (by definability) (fun j hj ↦ (hPair j hj).1)
  obtain ⟨g, hg, hGGraph⟩ := graph_exists_mem_function_of_definableFunction
    (ω : V) ω (fun j ↦ kpair.π₂ (e ‘ j)) (by definability) (fun j hj ↦ (hPair j hj).2)
  obtain ⟨M, hM, hMBound⟩ := finite_prefix_bounded hf N hN
  obtain ⟨K, hK, hKBound⟩ := finite_prefix_bounded hg N hN
  refine ⟨M, hM, K, hK, ?_⟩
  intro j hj
  have hjω := IsOrdinal.ω.transitive _ hN _ hj
  have hFVal := value_eq_of_kpair_mem hf ((hFGraph j hjω _).mpr rfl)
  have hGVal := value_eq_of_kpair_mem hg ((hGGraph j hjω _).mpr rfl)
  obtain ⟨n, hn, k, hk, hEq⟩ := mem_prod_iff.mp
    (range_subset_of_mem_function he _ (value_mem_range he hjω))
  rw [hEq, kpair.π₁_kpair] at hFVal
  rw [hEq, kpair.π₂_kpair] at hGVal
  rw [hEq]
  exact kpair_mem_iff.mpr ⟨hFVal ▸ hMBound j hj, hGVal ▸ hKBound j hj⟩

end LO.FirstOrder.SetTheory
