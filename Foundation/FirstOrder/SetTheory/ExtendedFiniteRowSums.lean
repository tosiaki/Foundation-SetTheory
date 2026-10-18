module

public import Foundation.FirstOrder.SetTheory.ExtendedFiniteUnionSums
public import Foundation.FirstOrder.SetTheory.BooleanSubalgebra

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

theorem hasIndexedExtendedSum_empty {μ : V}
    (hμ : μ ∈ (extendedNonnegativeReals : V) ^ (∅ : V)) :
    HasIndexedExtendedSum μ ∅ realZero := by
  have he : Bijective (identity (∅ : V)) ∅ ∅ := by
    refine ⟨identity_mem_function ∅, identity_injective ∅, ?_⟩
    ext x
    simp only [mem_range_iff, kpair_mem_identity_iff]
    constructor
    · rintro ⟨y, hy, _⟩
      exact False.elim (not_mem_empty hy)
    · intro hx
      exact False.elim (not_mem_empty hx)
  obtain ⟨a, p, hp, _, _, hSum⟩ :=
    exists_extendedFiniteSumSequence_of_bijective zero_mem_ω he hμ
  rwa [hp.2.2.1] at hSum

/-- Summing finitely many row totals gives the indexed sum over the flattened
set of cells. Cells shared by different rows must have zero weight. -/
theorem finite_rows_indexedExtendedSum {Y R μ a p N : V}
    (hR : R ∈ (℘ Y) ^ (ω : V)) (hμ : μ ∈ (extendedNonnegativeReals : V) ^ Y)
    (hp : IsExtendedNonnegativePartialSumSequence a p) (hN : N ∈ (ω : V))
    (hFinite : ∀ i ∈ N, IsFinite (R ‘ i))
    (hRows : ∀ i ∈ N, HasIndexedExtendedSum (μ ↾ (R ‘ i)) (R ‘ i) (a ‘ i))
    (hOverlap : ∀ i ∈ N, ∀ j ∈ N, i ≠ j →
      ∀ D ∈ R ‘ i, D ∈ R ‘ j → μ ‘ D = realZero) :
    HasIndexedExtendedSum (μ ↾ (⋃ˢ (R “ N))) (⋃ˢ (R “ N)) (p ‘ N) := by
  let C := fun n : V ↦ ⋃ˢ (R “ n)
  letI hCDef : ℒₛₑₜ-function₁[V] C := by dsimp [C]; definability
  have hRowSubset : ∀ i ∈ (ω : V), R ‘ i ⊆ Y := fun i hi ↦
    mem_power_iff.mp (range_subset_of_mem_function hR _ (value_mem_range hR hi))
  have hCSubset : ∀ n ∈ (ω : V), C n ⊆ Y := by
    intro n hn D hD
    obtain ⟨J, hJ, hDJ⟩ := mem_sUnion_iff.mp hD
    obtain ⟨i, hi, hiJ⟩ := mem_image_iff.mp hJ
    have hiω := IsOrdinal.ω.transitive _ hn _ hi
    exact hRowSubset i hiω D ((value_eq_of_kpair_mem hR hiJ).symm ▸ hDJ)
  have hRestr : ∀ n ∈ (ω : V), μ ↾ (C n) ∈ (extendedNonnegativeReals : V) ^ (C n) := by
    intro n hn
    exact restrict_mem_function_of_mapsTo hμ (hCSubset n hn) (fun D hD ↦
      range_subset_of_mem_function hμ _ (value_mem_range hμ (hCSubset n hn D hD)))
  have hCZero : C (0 : V) = ∅ := by
    ext x
    simp only [C, mem_sUnion_iff, mem_image_iff, zero_def]
    constructor
    · rintro ⟨J, ⟨i, hi, _⟩, _⟩
      exact False.elim (not_mem_empty hi)
    · intro hx
      exact False.elim (not_mem_empty hx)
  have hCStep : ∀ n ∈ (ω : V), C (succ n) = C n ∪ R ‘ n := by
    intro n hn
    have hImage : R “ (succ n) = insert (R ‘ n) (R “ n) := by
      ext J
      simp only [mem_image_iff, mem_insert]
      constructor
      · rintro ⟨i, hi, hiJ⟩
        rcases mem_succ_iff.mp hi with he | hi
        · subst i
          exact Or.inl (value_eq_of_kpair_mem hR hiJ).symm
        · exact Or.inr ⟨i, hi, hiJ⟩
      · rintro (rfl | ⟨i, hi, hiJ⟩)
        · obtain ⟨J, _, hnJ⟩ := exists_of_mem_function hR n hn
          exact ⟨n, mem_succ_self n, (value_eq_of_kpair_mem hR hnJ).symm ▸ hnJ⟩
        · exact ⟨i, mem_succ_iff.mpr (Or.inr hi), hiJ⟩
    change (⋃ˢ (R “ (succ n))) = (C n ∪ (R ‘ n))
    rw [hImage, sUnion_insert, union_comm]
  have hCF : ∀ n ∈ (ω : V), n ⊆ N → IsFinite (C n) := by
    intro n hn hsub
    apply ((IsFinite.of_mem_ω hn).image_of_mem_function hR
      (IsOrdinal.ω.transitive _ hn)).sUnion
    intro J hJ
    obtain ⟨i, hi, hiJ⟩ := mem_image_iff.mp hJ
    exact value_eq_of_kpair_mem hR hiJ ▸ hFinite i (hsub i hi)
  have h : ∀ n ∈ (ω : V), n ⊆ N →
      HasIndexedExtendedSum (μ ↾ (C n)) (C n) (p ‘ n) := by
    apply naturalNumber_induction (fun n ↦ n ⊆ N →
      HasIndexedExtendedSum (μ ↾ (C n)) (C n) (p ‘ n)) (by definability)
    · intro _
      have hh := hasIndexedExtendedSum_empty (hCZero ▸ hRestr 0 zero_mem_ω)
      simpa only [hCZero, hp.2.2.1] using hh
    · intro n hn ih hs
      have hnN := hs n (mem_succ_self n)
      have hsub : n ⊆ N := fun i hi ↦ hs i (mem_succ_iff.mpr (Or.inr hi))
      have hν : μ ↾ (C n ∪ R ‘ n) ∈ (extendedNonnegativeReals : V) ^ (C n ∪ R ‘ n) := by
        rw [← hCStep n hn]
        exact hRestr (succ n) (ω_succ_closed hn)
      have hLeft : ∀ D ∈ C n, (μ ↾ (C n)) ‘ D = (μ ↾ (C n ∪ R ‘ n)) ‘ D := by
        intro D hD
        rw [restrict_value_eq_on_domain hμ (hRestr n hn) hD,
          restrict_value_eq_on_domain hμ hν (mem_union_iff.mpr (Or.inl hD))]
      have hRight : ∀ D ∈ R ‘ n, (μ ↾ (R ‘ n)) ‘ D = (μ ↾ (C n ∪ R ‘ n)) ‘ D := by
        intro D hD
        rw [restrict_value_eq_on_domain hμ (hRows n hnN).1 hD,
          restrict_value_eq_on_domain hμ hν (mem_union_iff.mpr (Or.inr hD))]
      have hZero : ∀ D ∈ C n, D ∈ R ‘ n → (μ ↾ (C n ∪ R ‘ n)) ‘ D = realZero := by
        intro D hD hDn
        obtain ⟨J, hJ, hDJ⟩ := mem_sUnion_iff.mp hD
        obtain ⟨i, hi, hiJ⟩ := mem_image_iff.mp hJ
        rw [restrict_value_eq_on_domain hμ hν
          (mem_union_iff.mpr (Or.inr hDn))]
        exact hOverlap i (hsub i hi) n hnN (fun he ↦ mem_irrefl n (he ▸ hi)) D
          ((value_eq_of_kpair_mem hR hiJ).symm ▸ hDJ) hDn
      have hNext := finite_union_indexedExtendedSum (ih hsub) (hRows n hnN)
        (hCF n hn hsub) (hFinite n hnN) hν hLeft hRight hZero
      simpa only [← hCStep n hn, ← hp.2.2.2 n hn] using hNext
  exact h N hN (subset_refl N)

end LO.FirstOrder.SetTheory
