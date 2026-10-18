module

public import Foundation.FirstOrder.SetTheory.RealPartialProducts

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A finite product is additive in any one factor, with all other factors fixed. -/
theorem IsRealPartialProductSequence.prefix_split {a b c p q r N k : V}
    (hp : IsRealPartialProductSequence a p) (hq : IsRealPartialProductSequence b q)
    (hr : IsRealPartialProductSequence c r) (hN : N ∈ (ω : V)) (hk : k ∈ N)
    (hAt : a ‘ k = realAdd (b ‘ k) (c ‘ k))
    (hOff : ∀ i ∈ N, i ≠ k → a ‘ i = b ‘ i ∧ a ‘ i = c ‘ i) :
    p ‘ N = realAdd (q ‘ N) (r ‘ N) := by
  classical
  have h : ∀ n ∈ (ω : V), n ⊆ N →
      (k ∉ n → p ‘ n = q ‘ n ∧ p ‘ n = r ‘ n) ∧
      (k ∈ n → p ‘ n = realAdd (q ‘ n) (r ‘ n)) := by
    apply naturalNumber_induction (fun n ↦ n ⊆ N →
      (k ∉ n → p ‘ n = q ‘ n ∧ p ‘ n = r ‘ n) ∧
      (k ∈ n → p ‘ n = realAdd (q ‘ n) (r ‘ n))) (by definability)
    · intro _
      refine ⟨fun _ ↦ ?_, fun hbad ↦ False.elim (not_mem_empty hbad)⟩
      rw [hp.2.2.1, hq.2.2.1, hr.2.2.1]
      exact ⟨rfl, rfl⟩
    · intro n hn ih hs
      have hnN : n ∈ N := hs n (mem_succ_self n)
      have hsub : n ⊆ N := fun i hi ↦ hs i (mem_succ_iff.mpr (Or.inr hi))
      obtain ⟨hBefore, hAfter⟩ := ih hsub
      have hpR := range_subset_of_mem_function hp.2.1 _ (value_mem_range hp.2.1 hn)
      have hqR := range_subset_of_mem_function hq.2.1 _ (value_mem_range hq.2.1 hn)
      have hrR := range_subset_of_mem_function hr.2.1 _ (value_mem_range hr.2.1 hn)
      have hbR := range_subset_of_mem_function hq.1 _ (value_mem_range hq.1 hn)
      have hcR := range_subset_of_mem_function hr.1 _ (value_mem_range hr.1 hn)
      constructor
      · intro hnot
        have hkn : k ∉ n := fun hmem ↦ hnot (mem_succ_iff.mpr (Or.inr hmem))
        have hnk : n ≠ k := fun he ↦ hnot (he ▸ mem_succ_self n)
        obtain ⟨hpq, hpr⟩ := hBefore hkn
        obtain ⟨hab, hac⟩ := hOff n hnN hnk
        rw [hp.2.2.2 n hn, hq.2.2.2 n hn, hr.2.2.2 n hn]
        exact ⟨by rw [hpq, hab], by rw [hpr, hac]⟩
      · intro hmem
        rcases mem_succ_iff.mp hmem with he | hkn
        · subst k
          obtain ⟨hpq, hpr⟩ := hBefore (mem_irrefl n)
          rw [hp.2.2.2 n hn, hq.2.2.2 n hn, hr.2.2.2 n hn, hAt,
            realMul_distrib_right hpR hbR hcR, hpq]
          rw [← hpq, hpr]
        · have hnk : n ≠ k := by
            intro he
            exact mem_irrefl n (he.symm ▸ hkn)
          obtain ⟨hab, hac⟩ := hOff n hnN hnk
          rw [hp.2.2.2 n hn, hq.2.2.2 n hn, hr.2.2.2 n hn, hAfter hkn,
            hab, ← hab, ← hac, realMul_distrib_left hqR hrR
              (range_subset_of_mem_function hp.1 _ (value_mem_range hp.1 hn))]
  exact (h N hN (subset_refl N)).2 hk

theorem HasRealFiniteProduct.split {a b c N k x y z : V}
    (hx : HasRealFiniteProduct a N x) (hy : HasRealFiniteProduct b N y)
    (hz : HasRealFiniteProduct c N z) (hk : k ∈ N)
    (hAt : a ‘ k = realAdd (b ‘ k) (c ‘ k))
    (hOff : ∀ i ∈ N, i ≠ k → a ‘ i = b ‘ i ∧ a ‘ i = c ‘ i) :
    x = realAdd y z := by
  obtain ⟨hN, p, hp, hpx⟩ := hx
  obtain ⟨_, q, hq, hqy⟩ := hy
  obtain ⟨_, r, hr, hrz⟩ := hz
  rw [← hpx, ← hqy, ← hrz]
  exact hp.prefix_split hq hr hN hk hAt hOff

end LO.FirstOrder.SetTheory
