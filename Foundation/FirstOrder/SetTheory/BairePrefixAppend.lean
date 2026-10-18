module

public import Foundation.FirstOrder.SetTheory.BairePrefixImageDecomposition

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Append one digit to a finite Baire prefix. -/
noncomputable def bairePrefixAppend (c n k : V) : V := c ∪ {⟨n, k⟩ₖ}

instance bairePrefixAppend.definable : ℒₛₑₜ-function₃[V] bairePrefixAppend := by
  unfold bairePrefixAppend
  definability

theorem bairePrefixAppend_mem {c n k : V} (hc : c ∈ (ω : V) ^ n)
    (hk : k ∈ (ω : V)) : bairePrefixAppend c n k ∈ (ω : V) ^ succ n := by
  apply mem_function.intro
  · intro p hp
    rcases mem_union_iff.mp hp with hp | hp
    · obtain ⟨i, hi, v, hv, rfl⟩ := mem_prod_iff.mp (subset_prod_of_mem_function hc p hp)
      exact kpair_mem_iff.mpr ⟨mem_succ_iff.mpr (Or.inr hi), hv⟩
    · have he := mem_singleton_iff.mp hp
      subst p
      exact kpair_mem_iff.mpr ⟨mem_succ_self n, hk⟩
  · intro i hi
    rcases mem_succ_iff.mp hi with rfl | hi
    · refine ⟨k, mem_union_iff.mpr (Or.inr (mem_singleton_iff.mpr rfl)), ?_⟩
      intro v hv
      rcases mem_union_iff.mp hv with hv | hv
      · exact (mem_irrefl i (mem_of_mem_functions hc hv).1).elim
      · exact (kpair_inj (mem_singleton_iff.mp hv)).2
    · obtain ⟨v, hv, hu⟩ := exists_unique_of_mem_function hc i hi
      refine ⟨v, mem_union_iff.mpr (Or.inl hv), ?_⟩
      intro w hw
      rcases mem_union_iff.mp hw with hw | hw
      · exact hu w hw
      · have he := (kpair_inj (mem_singleton_iff.mp hw)).1
        subst i
        exact (mem_irrefl n hi).elim

theorem bairePrefixAppend_value_old {c n k i : V} (hc : c ∈ (ω : V) ^ n)
    (hk : k ∈ (ω : V)) (hi : i ∈ n) :
    (bairePrefixAppend c n k) ‘ i = c ‘ i := by
  obtain ⟨v, _, hv⟩ := exists_of_mem_function hc i hi
  exact (value_eq_of_kpair_mem (bairePrefixAppend_mem hc hk)
    (mem_union_iff.mpr (Or.inl hv))).trans (value_eq_of_kpair_mem hc hv).symm

theorem bairePrefixAppend_value_new {c n k : V} (hc : c ∈ (ω : V) ^ n)
    (hk : k ∈ (ω : V)) : (bairePrefixAppend c n k) ‘ n = k :=
  value_eq_of_kpair_mem (bairePrefixAppend_mem hc hk)
    (mem_union_iff.mpr (Or.inr (mem_singleton_iff.mpr rfl)))

theorem bairePrefixNeighborhood_append {c n k : V} (hc : c ∈ (ω : V) ^ n)
    (hk : k ∈ (ω : V)) :
    bairePrefixNeighborhood (bairePrefixAppend c n k) (succ n) = bairePrefixChild c n k := by
  ext b
  simp only [mem_bairePrefixNeighborhood, mem_bairePrefixChild]
  constructor
  · rintro ⟨hb, h⟩
    refine ⟨⟨hb, fun i hi ↦ (h i (mem_succ_iff.mpr (Or.inr hi))).trans
      (bairePrefixAppend_value_old hc hk hi)⟩, ?_⟩
    exact (h n (mem_succ_self n)).trans (bairePrefixAppend_value_new hc hk)
  · rintro ⟨⟨hb, h⟩, hn⟩
    refine ⟨hb, fun i hi ↦ ?_⟩
    rcases mem_succ_iff.mp hi with rfl | hi
    · exact hn.trans (bairePrefixAppend_value_new hc hk).symm
    · exact (h i hi).trans (bairePrefixAppend_value_old hc hk hi).symm

end LO.FirstOrder.SetTheory
