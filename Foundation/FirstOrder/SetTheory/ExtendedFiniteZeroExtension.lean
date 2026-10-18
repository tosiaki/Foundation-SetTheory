module

public import Foundation.FirstOrder.SetTheory.ExtendedFiniteIndexedAddition
public import Foundation.FirstOrder.SetTheory.CardinalProduct
public import Foundation.FirstOrder.SetTheory.FiniteFunctionTransport

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

theorem IsExtendedNonnegativePartialSumSequence.prefix_zero {a p N : V}
    (hp : IsExtendedNonnegativePartialSumSequence a p) (hN : N ∈ (ω : V))
    (hTerms : ∀ i ∈ N, a ‘ i = realZero) : p ‘ N = realZero := by
  have h : ∀ n ∈ (ω : V), n ⊆ N → p ‘ n = realZero := by
    apply naturalNumber_induction (fun n ↦ n ⊆ N → p ‘ n = realZero) (by definability)
    · intro _
      exact hp.2.2.1
    · intro n hn ih hs
      have hnN := hs n (mem_succ_self n)
      have hsub : n ⊆ N := fun i hi ↦ hs i (mem_succ_iff.mpr (Or.inr hi))
      rw [hp.2.2.2 n hn, ih hsub, hTerms n hnN,
        extendedNonnegativeRealAdd_zero_right zero_mem_extendedNonnegativeReals]
  exact h N hN (subset_refl N)

/-- Extending a finite indexed family by zero terms leaves its sum unchanged. -/
theorem HasIndexedExtendedSum.finite_zero_extension {μ ν H I s : V}
    (hs : HasIndexedExtendedSum μ H s) (hI : IsFinite I) (hHI : H ⊆ I)
    (hν : ν ∈ (extendedNonnegativeReals : V) ^ I)
    (hTerms : ∀ i ∈ H, ν ‘ i = μ ‘ i)
    (hZero : ∀ i ∈ I, i ∉ H → ν ‘ i = realZero) : HasIndexedExtendedSum ν I s := by
  classical
  obtain ⟨r, hr⟩ := exists_indexedExtendedSum hν
  have hLower : extendedNonnegativeRealLE s r := by
    apply hs.le_of_injective_relabelling hr
      (mem_function_of_mem_function_of_subset (identity_mem_function H) hHI) (identity_injective H)
    intro i hi
    have hid : (identity H) ‘ i = i := value_eq_of_kpair_mem
      (identity_mem_function H) (kpair_mem_identity_iff.mpr ⟨hi, rfl⟩)
    rw [hid, hTerms i hi]
  obtain ⟨N, hN, hCardI⟩ := hI
  obtain ⟨e, he⟩ := hCardI.symm.exists_bijective
  obtain ⟨a, p, hp, hav, _, hpr⟩ := exists_extendedFiniteSumSequence_of_bijective hN he hν
  have hSum : p ‘ N = r := hpr.unique hr
  have heI : ∀ i ∈ N, e ‘ i ∈ I := fun i hi ↦
    range_subset_of_mem_function he.mem_function _ (value_mem_range he.mem_function hi)
  have hUpper : extendedNonnegativeRealLE r s := by
    by_cases hne : IsNonempty H
    · obtain ⟨x0, hx0⟩ := hne
      obtain ⟨M, hM, hCardH⟩ := IsFinite.of_subset hHI ⟨N, hN, hCardI⟩
      obtain ⟨g, hg⟩ := hCardH.symm.exists_bijective
      obtain ⟨b, q, hq, hbv, _, hqs⟩ := exists_extendedFiniteSumSequence_of_bijective hM hg hs.1
      have hInv : ∀ x ∈ H, (inverse g) ‘ x ∈ M := fun x hx ↦
        range_subset_of_mem_function hg.symm.mem_function _ (value_mem_range hg.symm.mem_function hx)
      let j0 := (inverse g) ‘ x0
      let F := fun i : V ↦ if e ‘ i ∈ H then (inverse g) ‘ (e ‘ i) else j0
      have hF : ℒₛₑₜ-function₁[V] F := by
        have hd : ℒₛₑₜ-relation[V] (fun z i ↦
          (e ‘ i ∈ H ∧ z = (inverse g) ‘ (e ‘ i)) ∨ (e ‘ i ∉ H ∧ z = j0)) := by definability
        apply hd.of_iff
        intro v
        change v 0 = F (v 1) ↔ _
        dsimp [F]
        split <;> simp_all
      have hFM : ∀ i, F i ∈ M := by
        intro i
        dsimp [F]
        split
        · next hi => exact hInv _ hi
        · exact hInv x0 hx0
      obtain ⟨f, hf, hfg⟩ := graph_exists_mem_function_of_definableFunction ω ω F hF
        (fun i _ ↦ IsOrdinal.ω.transitive _ hM _ (hFM i))
      have hfv : ∀ i ∈ (ω : V), f ‘ i = F i := fun i hi ↦
        value_eq_of_kpair_mem hf ((hfg i hi _).mpr rfl)
      have hBound : ∀ i ∈ N, f ‘ i ∈ M := by
        intro i hi
        rw [hfv i (IsOrdinal.ω.transitive _ hN _ hi)]
        exact hFM i
      have hInj : ∀ i ∈ N, ∀ j ∈ N, f ‘ i = f ‘ j →
          i = j ∨ a ‘ i = realZero ∨ a ‘ j = realZero := by
        intro i hi j hj hij
        by_cases hiH : e ‘ i ∈ H
        · by_cases hjH : e ‘ j ∈ H
          · rw [hfv i (IsOrdinal.ω.transitive _ hN _ hi),
              hfv j (IsOrdinal.ω.transitive _ hN _ hj)] at hij
            have hInvEq : (inverse g) ‘ (e ‘ i) = (inverse g) ‘ (e ‘ j) := by
              simpa only [F, if_pos hiH, if_pos hjH] using hij
            have heq := congrArg (fun z ↦ g ‘ z) hInvEq
            dsimp only at heq
            rw [hg.value_inverse_value hiH, hg.value_inverse_value hjH] at heq
            have hIndexEq := congrArg (fun z ↦ (inverse e) ‘ z) heq
            exact Or.inl (by simpa only [he.inverse_value_value hi, he.inverse_value_value hj] using hIndexEq)
          · exact Or.inr (Or.inr ((hav j hj).trans (hZero _ (heI j hj) hjH)))
        · exact Or.inr (Or.inl ((hav i hi).trans (hZero _ (heI i hi) hiH)))
      have hDom : ∀ i ∈ N, extendedNonnegativeRealLE (a ‘ i) (b ‘ (f ‘ i)) := by
        intro i hi
        by_cases hiH : e ‘ i ∈ H
        · rw [hav i hi, hTerms _ hiH, hbv _ (hBound i hi),
            hfv i (IsOrdinal.ω.transitive _ hN _ hi)]
          simp only [F, if_pos hiH, hg.value_inverse_value hiH]
          exact extendedNonnegativeRealLE_refl
            (range_subset_of_mem_function hs.1 _ (value_mem_range hs.1 hiH))
        · rw [hav i hi, hZero _ (heI i hi) hiH]
          exact zero_extendedNonnegativeRealLE
            (range_subset_of_mem_function hq.1 _ (value_mem_range hq.1
              (IsOrdinal.ω.transitive _ hM _ (hBound i hi))))
      have hLE := finite_dominatedReindexedPartialSum_le hN hM hp hq hf hBound hInj hDom
      rwa [hSum, hqs.unique hs] at hLE
    · rw [← hSum, hp.prefix_zero hN (by
        intro i hi
        rw [hav i hi]
        exact hZero _ (heI i hi) (fun hx ↦ hne ⟨e ‘ i, hx⟩))]
      exact zero_extendedNonnegativeRealLE hs.2.1.1
  have heq : r = s := extendedNonnegativeRealLE_antisymm hUpper hLower
  exact heq ▸ hr

/-- Construct the zero extension and retain its sum, rather than requiring a
caller to provide a separate extension function. -/
theorem HasIndexedExtendedSum.exists_finite_zero_extension {μ H I s : V}
    (hs : HasIndexedExtendedSum μ H s) (hI : IsFinite I) (hHI : H ⊆ I) :
    ∃ ν, HasIndexedExtendedSum ν I s ∧
      (∀ i ∈ H, ν ‘ i = μ ‘ i) ∧
      ∀ i ∈ I, i ∉ H → ν ‘ i = realZero := by
  classical
  let F := fun i : V ↦ if i ∈ H then μ ‘ i else realZero
  have hF : ℒₛₑₜ-function₁[V] F := by
    have hd : ℒₛₑₜ-relation[V] (fun z i ↦
      (i ∈ H ∧ z = μ ‘ i) ∨ (i ∉ H ∧ z = realZero)) := by unfold realZero; definability
    apply hd.of_iff
    intro v
    change v 0 = F (v 1) ↔ _
    dsimp [F]
    split <;> simp_all
  obtain ⟨ν, hν, hνg⟩ := graph_exists_mem_function_of_definableFunction I
    extendedNonnegativeReals F hF (by
      intro i _
      dsimp [F]
      split
      · next hi => exact range_subset_of_mem_function hs.1 _ (value_mem_range hs.1 hi)
      · exact zero_mem_extendedNonnegativeReals)
  have hνv : ∀ i ∈ I, ν ‘ i = F i := fun i hi ↦
    value_eq_of_kpair_mem hν ((hνg i hi _).mpr rfl)
  have hValues : ∀ i ∈ H, ν ‘ i = μ ‘ i := by
    intro i hi
    rw [hνv i (hHI i hi)]
    simp only [F, if_pos hi]
  have hZeros : ∀ i ∈ I, i ∉ H → ν ‘ i = realZero := by
    intro i hi hnot
    rw [hνv i hi]
    simp only [F, if_neg hnot]
  exact ⟨ν, hs.finite_zero_extension hI hHI hν hValues hZeros, hValues, hZeros⟩

end LO.FirstOrder.SetTheory
