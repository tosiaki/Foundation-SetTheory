module

public import Foundation.FirstOrder.SetTheory.ExtendedFiniteSumZeroReindexing

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A finite-ordinal surjection has a canonical section: choose its least
preimage and pad the section by zero outside the target. No choice axiom is used. -/
theorem exists_finiteOrdinal_least_section {e N M : V}
    (hN : N ∈ (ω : V)) (hM : M ∈ (ω : V))
    (hOnto : ∀ j ∈ M, ∃ i ∈ N, e ‘ i = j) :
    ∃ f ∈ (ω : V) ^ (ω : V),
      ∀ j ∈ M, f ‘ j ∈ N ∧ e ‘ (f ‘ j) = j ∧
        ∀ i ∈ N, e ‘ i = j → f ‘ j ⊆ i := by
  classical
  let R := fun j i : V ↦ i ∈ (ω : V) ∧
    ((j ∈ M ∧ i ∈ N ∧ e ‘ i = j ∧ ∀ k ∈ N, e ‘ k = j → i ⊆ k) ∨
      (j ∉ M ∧ i = 0))
  letI hR : ℒₛₑₜ-relation[V] R := by dsimp [R]; definability
  have hTotal : ∀ j ∈ (ω : V), ∃! i, R j i := by
    intro j _
    by_cases hj : j ∈ M
    · obtain ⟨k, hk, hkj⟩ := hOnto j hj
      obtain ⟨i, _, ⟨hi, hij⟩, hLeast⟩ := exists_least_ordinal_of_exists
        (fun i ↦ i ∈ N ∧ e ‘ i = j) (by definability)
        ⟨k, IsOrdinal.nat (IsOrdinal.ω.transitive _ hN _ hk), hk, hkj⟩
      have hMin : ∀ k ∈ N, e ‘ k = j → i ⊆ k := fun k hk hkj ↦
        hLeast k (IsOrdinal.nat (IsOrdinal.ω.transitive _ hN _ hk)) ⟨hk, hkj⟩
      refine ⟨i, ⟨IsOrdinal.ω.transitive _ hN _ hi, Or.inl ⟨hj, hi, hij, hMin⟩⟩, ?_⟩
      intro l hl
      rcases hl.2 with ⟨_, hlN, hlj, hlMin⟩ | ⟨hnot, _⟩
      · exact subset_antisymm (hlMin i hi hij) (hMin l hlN hlj)
      · exact False.elim (hnot hj)
    · refine ⟨0, ⟨zero_mem_ω, Or.inr ⟨hj, rfl⟩⟩, ?_⟩
      intro i hi
      rcases hi.2 with ⟨hj', _⟩ | ⟨_, he⟩
      · exact False.elim (hj hj')
      · exact he
  obtain ⟨f, hFunc, hDom, hGraph⟩ := replacement_graph_exists_on_of_definableRelation ω R hR hTotal
  have hf : f ∈ (ω : V) ^ (ω : V) := by
    have hbase : f ∈ range f ^ (ω : V) := by
      rw [← hDom]
      exact hFunc.mem_function
    apply mem_function_of_mem_function_of_subset hbase
    intro i hi
    obtain ⟨j, hji⟩ := mem_range_iff.mp hi
    have hj : j ∈ (ω : V) := hDom ▸ mem_domain_iff.mpr ⟨i, hji⟩
    exact ((hGraph j hj i).mp hji).1
  refine ⟨f, hf, ?_⟩
  intro j hj
  have hjω := IsOrdinal.ω.transitive _ hM _ hj
  obtain ⟨i, hi, _⟩ := hTotal j hjω
  have hfv := value_eq_of_kpair_mem hf ((hGraph j hjω i).mpr hi)
  rw [hfv]
  rcases hi.2 with ⟨_, hiN, hij, hMin⟩ | ⟨hnot, _⟩
  · exact ⟨hiN, hij, hMin⟩
  · exact False.elim (hnot hj)

/-- The representative-map hypothesis of zero-reindexing follows from
surjectivity on the finite target, even when the source has repeated zeros. -/
theorem finite_zero_reindexedPartialSum_eq_of_surjective {a b p q e N M : V}
    (hp : IsExtendedNonnegativePartialSumSequence b p)
    (hq : IsExtendedNonnegativePartialSumSequence a q)
    (hN : N ∈ (ω : V)) (hM : M ∈ (ω : V))
    (he : e ∈ (ω : V) ^ (ω : V))
    (hBound : ∀ i ∈ N, e ‘ i ∈ M)
    (hOnto : ∀ j ∈ M, ∃ i ∈ N, e ‘ i = j)
    (hInj : ∀ i ∈ N, ∀ j ∈ N, e ‘ i = e ‘ j →
      i = j ∨ b ‘ i = realZero ∨ b ‘ j = realZero)
    (hTerms : ∀ i ∈ N, b ‘ i = a ‘ (e ‘ i)) : p ‘ N = q ‘ M := by
  obtain ⟨f, hf, hSection⟩ := exists_finiteOrdinal_least_section hN hM hOnto
  exact finite_zero_reindexedPartialSum_eq hp hq hN hM he hf hBound
    (fun j hj ↦ (hSection j hj).1) (fun j hj ↦ (hSection j hj).2.1) hInj hTerms

theorem real_finite_zero_reindexedPartialSum_eq_of_surjective {a b p q e N M : V}
    (hp : IsRealPartialSumSequence b p) (hq : IsRealPartialSumSequence a q)
    (hbNonneg : ∀ i ∈ (ω : V), realLE realZero (b ‘ i))
    (haNonneg : ∀ i ∈ (ω : V), realLE realZero (a ‘ i))
    (hN : N ∈ (ω : V)) (hM : M ∈ (ω : V))
    (he : e ∈ (ω : V) ^ (ω : V))
    (hBound : ∀ i ∈ N, e ‘ i ∈ M)
    (hOnto : ∀ j ∈ M, ∃ i ∈ N, e ‘ i = j)
    (hInj : ∀ i ∈ N, ∀ j ∈ N, e ‘ i = e ‘ j →
      i = j ∨ b ‘ i = realZero ∨ b ‘ j = realZero)
    (hTerms : ∀ i ∈ N, b ‘ i = a ‘ (e ‘ i)) : p ‘ N = q ‘ M :=
  finite_zero_reindexedPartialSum_eq_of_surjective (hp.to_extended_partial hbNonneg)
    (hq.to_extended_partial haNonneg) hN hM he hBound hOnto hInj hTerms

end LO.FirstOrder.SetTheory
