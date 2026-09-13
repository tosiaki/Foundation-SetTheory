module

public import Foundation.FirstOrder.SetTheory.FiniteSubsets

@[expose] public section

namespace LO.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Induction over internally finite sets, for a definable predicate. -/
theorem finiteSet_induction {P : V → Prop} (hP : ℒₛₑₜ-predicate[V] P)
    (h0 : P ∅) (hStep : ∀ x S : V, P S → P (insert x S)) {I : V} (hI : IsFinite I) : P I := by
  letI : ℒₛₑₜ-predicate[V] P := hP
  obtain ⟨n, hn, he⟩ := hI
  obtain ⟨e, he⟩ := he.symm.exists_bijective
  have hf := he.mem_function
  have hall : ∀ k ∈ (ω : V), k ⊆ n → P (image e k) := by
    apply naturalNumber_induction (P := fun k ↦ k ⊆ n → P (image e k)) (by definability)
    · intro _
      have hz : image e (0 : V) = ∅ := by ext y; simp [mem_image_iff, zero_def]
      rw [hz]; exact h0
    · intro k _ ih hsn
      have hkn : k ⊆ n := fun j hj ↦ hsn j (mem_succ_iff.mpr (Or.inr hj))
      have hk : k ∈ n := hsn k (mem_succ_self k)
      have heq : image e (succ k) = insert (e ‘ k) (image e k) := by
        ext y
        simp only [mem_image_iff, mem_insert]
        constructor
        · rintro ⟨j, hj, hjy⟩
          rcases mem_succ_iff.mp hj with hj | hj
          · exact Or.inl (by simpa [hj] using (value_eq_of_kpair_mem hf hjy).symm)
          · exact Or.inr ⟨j, hj, hjy⟩
        · rintro (rfl | ⟨j, hj, hjy⟩)
          · obtain ⟨y, _, hky⟩ := exists_of_mem_function hf k hk
            exact ⟨k, mem_succ_self k, (value_eq_of_kpair_mem hf hky).symm ▸ hky⟩
          · exact ⟨j, mem_succ_iff.mpr (Or.inr hj), hjy⟩
      rw [heq]
      exact hStep _ _ (ih hkn)
  have hImage : image e n = I := by
    apply subset_antisymm (image_subset_of_mem_function hf)
    intro y hy
    obtain ⟨x, hxy⟩ := mem_range_iff.mp (he.range_eq.symm ▸ hy)
    exact mem_image_iff.mpr ⟨x, (mem_of_mem_functions hf hxy).1, hxy⟩
  exact hImage ▸ hall n hn (subset_refl n)

theorem IsFinite.sUnion {H : V} (hH : IsFinite H) (hEach : ∀ A ∈ H, IsFinite A) : IsFinite (⋃ˢ H) := by
  have h := finiteSet_induction (P := fun H : V ↦ (∀ A ∈ H, IsFinite A) → IsFinite (⋃ˢ H))
    (by definability) (by intro _; simpa using (IsFinite.of_mem_ω (V := V) zero_mem_ω)) (by
      intro A H ih hEach
      have hA := hEach A (mem_insert.mpr (Or.inl rfl))
      have hU := ih (fun B hB ↦ hEach B (mem_insert.mpr (Or.inr hB)))
      have he : ⋃ˢ insert A H = A ∪ ⋃ˢ H := by ext x; simp [mem_sUnion_iff]
      rw [he]; exact hA.union hU) hH
  exact h hEach

theorem IsFinite.bounded_in_omega {A : V} (hA : IsFinite A) (hAω : A ⊆ (ω : V)) :
    ∃ n ∈ (ω : V), A ⊆ n := by
  have h := finiteSet_induction (P := fun A : V ↦ A ⊆ (ω : V) → ∃ n ∈ (ω : V), A ⊆ n)
    (by definability) (by intro _; exact ⟨0, zero_mem_ω, by simp⟩) (by
      intro x S ih hω
      have hxω := hω x (mem_insert.mpr (Or.inl rfl))
      obtain ⟨n, hn, hSn⟩ := ih (fun y hy ↦ hω y (mem_insert.mpr (Or.inr hy)))
      letI : IsOrdinal x := IsOrdinal.nat hxω
      letI : IsOrdinal n := IsOrdinal.nat hn
      rcases IsOrdinal.subset_or_supset (α := x) (β := n) with hxn | hnx
      · refine ⟨succ n, ω_succ_closed hn, ?_⟩
        intro y hy
        rcases mem_insert.mp hy with rfl | hy
        · exact (IsOrdinal.subset_iff.mp hxn).elim (fun h ↦ h ▸ mem_succ_self n)
            (fun h ↦ mem_succ_iff.mpr (Or.inr h))
        · exact mem_succ_iff.mpr (Or.inr (hSn y hy))
      · refine ⟨succ x, ω_succ_closed hxω, ?_⟩
        intro y hy
        rcases mem_insert.mp hy with rfl | hy
        · exact mem_succ_self _
        · exact mem_succ_iff.mpr (Or.inr (hnx y (hSn y hy)))) hA
  exact h hAω

theorem IsFinite.image_of_mem_function {f X Y A : V} (hA : IsFinite A) (hf : f ∈ Y ^ X)
    (hAX : A ⊆ X) : IsFinite (image f A) := by
  obtain ⟨n, hn, he⟩ := hA
  obtain ⟨R, hR⟩ := isWellOrderable_of_cardLE_ordinal (IsOrdinal.nat hn) he.le
  let r := f ↾ A
  letI : IsFunction f := IsFunction.of_mem hf
  letI : IsFunction r := IsFunction.restrict f A
  have hDom : domain r = A := by
    rw [domain_restrict_eq, domain_eq_of_mem_function hf]
    exact inter_eq_right_of_subset hAX
  have hr : r ∈ (image f A) ^ A := by simpa only [hDom] using IsFunction.mem_function r
  exact IsFinite.of_cardLE_mem_ω ((hR.cardLE_of_surjective hr rfl).trans he.le) hn

end LO.FirstOrder.SetTheory
