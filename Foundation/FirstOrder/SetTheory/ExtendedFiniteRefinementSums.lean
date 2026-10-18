module

public import Foundation.FirstOrder.SetTheory.ExtendedFiniteRowSums
public import Foundation.FirstOrder.SetTheory.FinitePartitionAssembly

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- If every row preserves its parent's weight, assembling refinements of
a finite disjoint partition preserves its indexed sum. -/
theorem finite_partition_refinement_indexed_sum {B C H R μ s : V}
    (hH : IsFinitePartitionIn B C H) (hR : R ∈ (℘ B) ^ H)
    (hParts : ∀ A ∈ H, IsFinitePartitionIn B A (R ‘ A))
    (hμ : μ ∈ (extendedNonnegativeReals : V) ^ B) (hEmpty : μ ‘ (∅ : V) = realZero)
    (hs : HasIndexedExtendedSum (μ ↾ H) H s)
    (hRows : ∀ A ∈ H, HasIndexedExtendedSum (μ ↾ (R ‘ A)) (R ‘ A) (μ ‘ A)) :
    HasIndexedExtendedSum (μ ↾ (⋃ˢ (R “ H))) (⋃ˢ (R “ H)) s := by
  classical
  obtain ⟨N, hN, hCard⟩ := hH.2.1
  obtain ⟨e, he⟩ := hCard.symm.exists_bijective
  obtain ⟨a, p, hp, hav, _, hParentSum⟩ :=
    exists_extendedFiniteSumSequence_of_bijective hN he hs.1
  have heH : ∀ i ∈ N, e ‘ i ∈ H := fun i hi ↦
    range_subset_of_mem_function he.mem_function _ (value_mem_range he.mem_function hi)
  have hAP : ∀ i ∈ N, a ‘ i = μ ‘ (e ‘ i) := by
    intro i hi
    rw [hav i hi, restrict_value_eq_on_domain hμ hs.1 (heH i hi)]
  let F := fun i : V ↦ if i ∈ N then R ‘ (e ‘ i) else ∅
  have hF : ℒₛₑₜ-function₁[V] F := by
    have hd : ℒₛₑₜ-relation[V] (fun z i ↦
      (i ∈ N ∧ z = R ‘ (e ‘ i)) ∨ (i ∉ N ∧ z = ∅)) := by definability
    apply hd.of_iff
    intro v
    change v 0 = F (v 1) ↔ _
    dsimp [F]
    split <;> simp_all
  obtain ⟨Q, hQ, hQg⟩ := graph_exists_mem_function_of_definableFunction ω (℘ B) F hF (by
    intro i _
    dsimp [F]
    split
    · next hi => exact range_subset_of_mem_function hR _ (value_mem_range hR (heH i hi))
    · exact empty_mem_power B)
  have hQv : ∀ i ∈ N, Q ‘ i = R ‘ (e ‘ i) := by
    intro i hi
    simpa only [F, if_pos hi] using value_eq_of_kpair_mem hQ
      ((hQg i (IsOrdinal.ω.transitive _ hN _ hi) (F i)).mpr rfl)
  have hFinite : ∀ i ∈ N, IsFinite (Q ‘ i) := by
    intro i hi
    rw [hQv i hi]
    exact (hParts _ (heH i hi)).2.1
  have hRowSum : ∀ i ∈ N, HasIndexedExtendedSum (μ ↾ (Q ‘ i)) (Q ‘ i) (a ‘ i) := by
    intro i hi
    rw [hQv i hi, hAP i hi]
    exact hRows _ (heH i hi)
  have hOverlap : ∀ i ∈ N, ∀ j ∈ N, i ≠ j →
      ∀ D ∈ Q ‘ i, D ∈ Q ‘ j → μ ‘ D = realZero := by
    intro i hi j hj hij D hDi hDj
    rw [hQv i hi] at hDi
    rw [hQv j hj] at hDj
    have heij : e ‘ i ≠ e ‘ j := by
      intro heq
      have hIndices := congrArg (fun z ↦ (inverse e) ‘ z) heq
      exact hij (by simpa only [he.inverse_value_value hi, he.inverse_value_value hj] using hIndices)
    have hDEmpty : D = ∅ := by
      ext x
      constructor
      · intro hx
        have hxi := mem_sUnion_iff.mpr ⟨D, hDi, hx⟩
        have hxj := mem_sUnion_iff.mpr ⟨D, hDj, hx⟩
        rw [(hParts _ (heH i hi)).2.2.1] at hxi
        rw [(hParts _ (heH j hj)).2.2.1] at hxj
        have hbad := mem_inter_iff.mpr ⟨hxi, hxj⟩
        rw [hH.2.2.2 _ (heH i hi) _ (heH j hj) heij] at hbad
        exact False.elim (not_mem_empty hbad)
      · intro hx
        exact False.elim (not_mem_empty hx)
    rw [hDEmpty, hEmpty]
  have hRImage : ∀ A ∈ H, R ‘ A ∈ R “ H := by
    intro A hA
    obtain ⟨J, _, hAJ⟩ := exists_of_mem_function hR A hA
    exact (value_eq_of_kpair_mem hR hAJ).symm ▸ mem_image_iff.mpr ⟨A, hA, hAJ⟩
  have hQImage : ∀ i ∈ N, Q ‘ i ∈ Q “ N := by
    intro i hi
    obtain ⟨J, _, hiJ⟩ := exists_of_mem_function hQ i (IsOrdinal.ω.transitive _ hN _ hi)
    exact (value_eq_of_kpair_mem hQ hiJ).symm ▸ mem_image_iff.mpr ⟨i, hi, hiJ⟩
  have hImage : (Q “ N) = (R “ H) := by
    ext J
    constructor
    · intro hJ
      obtain ⟨i, hi, hiJ⟩ := mem_image_iff.mp hJ
      have hh := hRImage _ (heH i hi)
      rw [← hQv i hi] at hh
      exact value_eq_of_kpair_mem hQ hiJ ▸ hh
    · intro hJ
      obtain ⟨A, hA, hAJ⟩ := mem_image_iff.mp hJ
      have hi : (inverse e) ‘ A ∈ N :=
        range_subset_of_mem_function he.symm.mem_function _ (value_mem_range he.symm.mem_function hA)
      have hh := hQImage _ hi
      have hValue : Q ‘ ((inverse e) ‘ A) = J := by
        rw [hQv _ hi, he.value_inverse_value hA]
        exact value_eq_of_kpair_mem hR hAJ
      exact hValue ▸ hh
  have hSum := finite_rows_indexedExtendedSum hQ hμ hp hN hFinite hRowSum hOverlap
  rwa [hImage, hParentSum.unique hs] at hSum

end LO.FirstOrder.SetTheory
