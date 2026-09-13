module

public import Foundation.FirstOrder.SetTheory.GeneratedFilter

@[expose] public section

namespace LO.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Finitely many nonempty definable requirements have a finite set of
witnesses. This is internal finite induction in ZF, not an appeal to AC. -/
theorem exists_finite_witness_set {I X : V} {R : V → V → Prop}
    (hR : ℒₛₑₜ-relation[V] R) (hFin : IsFinite I)
    (hExists : ∀ i ∈ I, ∃ x ∈ X, R i x) :
    ∃ S : V, S ⊆ X ∧ IsFinite S ∧ ∀ i ∈ I, ∃ x ∈ S, R i x := by
  letI : ℒₛₑₜ-relation[V] R := hR
  obtain ⟨n, hn, hIn⟩ := hFin
  obtain ⟨e, he⟩ := hIn.exists_bijective
  let g := inverse e
  have hg : Bijective g n I := he.symm
  have hf := hg.mem_function
  have hAll : ∀ k ∈ (ω : V), k ⊆ n →
      ∃ S : V, S ⊆ X ∧ IsFinite S ∧ ∀ i ∈ image g k, ∃ x ∈ S, R i x := by
    apply naturalNumber_induction
      (P := fun k ↦ k ⊆ n → ∃ S : V, S ⊆ X ∧ IsFinite S ∧
        ∀ i ∈ image g k, ∃ x ∈ S, R i x) (by definability)
    · intro _
      refine ⟨∅, by simp, IsFinite.of_mem_ω zero_mem_ω, ?_⟩
      intro i hi
      obtain ⟨j, hj, _⟩ := mem_image_iff.mp hi
      exact (not_mem_empty hj).elim
    · intro k _ ih hsn
      have hkn : k ⊆ n := fun j hj ↦ hsn j (mem_succ_iff.mpr (Or.inr hj))
      obtain ⟨S, hSX, hSfin, hS⟩ := ih hkn
      have hk : k ∈ n := hsn k (mem_succ_self k)
      have hgi : g ‘ k ∈ I := by simpa [hg.range_eq] using SetTheory.value_mem_range hf hk
      obtain ⟨x, hxX, hxR⟩ := hExists _ hgi
      refine ⟨S ∪ {x}, ?_, hSfin.union (IsFinite.singleton x), ?_⟩
      · intro y hy
        rcases mem_union_iff.mp hy with hy | hy
        · exact hSX y hy
        · exact (mem_singleton_iff.mp hy) ▸ hxX
      · intro i hi
        obtain ⟨j, hj, hji⟩ := mem_image_iff.mp hi
        rcases mem_succ_iff.mp hj with hj | hj
        · have hiEq : i = g ‘ k := by simpa [hj] using (value_eq_of_kpair_mem hf hji).symm
          exact ⟨x, mem_union_iff.mpr (Or.inr (by simp)), hiEq.symm ▸ hxR⟩
        · obtain ⟨y, hyS, hyR⟩ := hS i (mem_image_iff.mpr ⟨j, hj, hji⟩)
          exact ⟨y, mem_union_iff.mpr (Or.inl hyS), hyR⟩
  obtain ⟨S, hSX, hSfin, hS⟩ := hAll n hn (subset_refl n)
  refine ⟨S, hSX, hSfin, ?_⟩
  intro i hi
  have hir : i ∈ range g := hg.range_eq.symm ▸ hi
  obtain ⟨j, hji⟩ := mem_range_iff.mp hir
  exact hS i (mem_image_iff.mpr ⟨j, (mem_of_mem_functions hf hji).1, hji⟩)

end LO.FirstOrder.SetTheory
