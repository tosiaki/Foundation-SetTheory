module

public import Foundation.FirstOrder.SetTheory.ExtendedFiniteRowSums

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- The indexed sum of finitely many finite row totals equals the indexed sum
over the row union. A cell shared by distinct rows must have zero weight.
The row indices need not themselves be geometric cells. -/
theorem finite_indexed_rows_sum {B H R μ ν s : V}
    (hH : IsFinite H) (hR : R ∈ (℘ B) ^ H)
    (hμ : μ ∈ (extendedNonnegativeReals : V) ^ B)
    (hs : HasIndexedExtendedSum ν H s)
    (hFinite : ∀ A ∈ H, IsFinite (R ‘ A))
    (hRows : ∀ A ∈ H, HasIndexedExtendedSum (μ ↾ (R ‘ A)) (R ‘ A) (ν ‘ A))
    (hOverlap : ∀ A ∈ H, ∀ C ∈ H, A ≠ C →
      ∀ D ∈ R ‘ A, D ∈ R ‘ C → μ ‘ D = realZero) :
    HasIndexedExtendedSum (μ ↾ (⋃ˢ (R “ H))) (⋃ˢ (R “ H)) s := by
  classical
  obtain ⟨N, hN, hCard⟩ := hH
  obtain ⟨e, he⟩ := hCard.symm.exists_bijective
  obtain ⟨a, p, hp, hav, _, hParentSum⟩ :=
    exists_extendedFiniteSumSequence_of_bijective hN he hs.1
  have heH : ∀ i ∈ N, e ‘ i ∈ H := fun i hi ↦
    range_subset_of_mem_function he.mem_function _ (value_mem_range he.mem_function hi)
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
  have hQFinite : ∀ i ∈ N, IsFinite (Q ‘ i) := by
    intro i hi
    rw [hQv i hi]
    exact hFinite _ (heH i hi)
  have hRowSum : ∀ i ∈ N, HasIndexedExtendedSum (μ ↾ (Q ‘ i)) (Q ‘ i) (a ‘ i) := by
    intro i hi
    rw [hQv i hi, hav i hi]
    exact hRows _ (heH i hi)
  have hQOverlap : ∀ i ∈ N, ∀ j ∈ N, i ≠ j →
      ∀ D ∈ Q ‘ i, D ∈ Q ‘ j → μ ‘ D = realZero := by
    intro i hi j hj hij D hDi hDj
    rw [hQv i hi] at hDi
    rw [hQv j hj] at hDj
    have heij : e ‘ i ≠ e ‘ j := by
      intro heq
      have hIndices := congrArg (fun z ↦ (inverse e) ‘ z) heq
      exact hij (by simpa only [he.inverse_value_value hi, he.inverse_value_value hj] using hIndices)
    exact hOverlap _ (heH i hi) _ (heH j hj) heij D hDi hDj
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
  have hSum := finite_rows_indexedExtendedSum hQ hμ hp hN hQFinite hRowSum hQOverlap
  rwa [hImage, hParentSum.unique hs] at hSum

end LO.FirstOrder.SetTheory
