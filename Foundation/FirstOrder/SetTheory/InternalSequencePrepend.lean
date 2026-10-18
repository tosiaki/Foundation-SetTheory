module

public import Foundation.FirstOrder.SetTheory.InternalProjectiveSuccessor

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Every index in the enlarged internal finite domain is either zero or
the successor of an index in the original domain. -/
theorem internalFiniteIndex_cases {n i : V} (hn : n ∈ (ω : V))
    (hi : i ∈ succ (succ n)) :
    i = (∅ : V) ∨ ∃ j ∈ succ n, i = succ j := by
  have hnOrd : IsOrdinal n := IsOrdinal.of_mem hn
  letI := hnOrd
  have hiω : i ∈ (ω : V) := IsOrdinal.ω.transitive _
    (ω_succ_closed (ω_succ_closed hn)) _ hi
  rcases mem_ω_eq_zero_or_eq_succ hiω with hz | ⟨j, hjω, rfl⟩
  · exact Or.inl (by simpa only [zero_def] using hz)
  · right
    have hjOrd : IsOrdinal j := IsOrdinal.of_mem hjω
    letI := hjOrd
    refine ⟨j, ?_, rfl⟩
    rcases mem_succ_iff.mp hi with he | hmem
    · exact succ_inj he ▸ mem_succ_self n
    · exact (show IsOrdinal (succ n) from inferInstance).transitive _ hmem _ (mem_succ_self j)

/-- Prepending a value to any internal finite sequence requires only
replacement. Its successor-index values are exactly the original values. -/
theorem exists_internalSequence_prepend {n : V} (hn : n ∈ (ω : V)) (a f : V) :
    ∃ g, IsFunction g ∧ domain g = succ (succ n) ∧ g ‘ (∅ : V) = a ∧
      ∀ i ∈ succ n, g ‘ (succ i) = f ‘ i := by
  let R := fun i y ↦ (i = (∅ : V) ∧ y = a) ∨
    ∃ j ∈ succ n, i = succ j ∧ y = f ‘ j
  have hR : ℒₛₑₜ-relation[V] R := by dsimp [R]; definability
  have hNe : ∀ j : V, succ j ≠ (∅ : V) :=
    fun j he ↦ not_mem_empty (he ▸ mem_succ_self j)
  have hUnique : ∀ i ∈ succ (succ n), ∃! y, R i y := by
    intro i hi
    rcases internalFiniteIndex_cases hn hi with rfl | ⟨j, hj, rfl⟩
    · refine ⟨a, Or.inl ⟨rfl, rfl⟩, ?_⟩
      intro y hy
      rcases hy with ⟨_, rfl⟩ | ⟨k, _, he, _⟩
      · rfl
      · exact (hNe k he.symm).elim
    · refine ⟨f ‘ j, Or.inr ⟨j, hj, rfl, rfl⟩, ?_⟩
      intro y hy
      rcases hy with ⟨he, _⟩ | ⟨k, _, he, hy⟩
      · exact (hNe j he).elim
      · simpa only [succ_inj he] using hy
  obtain ⟨g, hg, hd, hGraph⟩ := replacement_graph_exists_on_of_definableRelation
    (succ (succ n)) R hR hUnique
  letI : IsFunction g := hg
  have hnOrd : IsOrdinal n := IsOrdinal.of_mem hn
  letI := hnOrd
  have hz : (∅ : V) ∈ succ (succ n) :=
    IsOrdinal.empty_mem_iff_nonempty.mpr ⟨succ n, mem_succ_self (succ n)⟩
  refine ⟨g, hg, hd, value_eq_of_kpair_mem (IsFunction.mem_function g)
    ((hGraph ∅ hz a).mpr (Or.inl ⟨rfl, rfl⟩)), ?_⟩
  intro i hi
  have hiOrd : IsOrdinal i := IsOrdinal.of_mem hi
  letI := hiOrd
  have hsi : succ i ∈ succ (succ n) :=
    mem_succ_iff.mpr (IsOrdinal.subset_iff.mp (IsOrdinal.succ_subset_of_mem hi))
  exact value_eq_of_kpair_mem (IsFunction.mem_function g)
    ((hGraph _ hsi _).mpr (Or.inr ⟨i, hi, rfl, rfl⟩))

end LO.FirstOrder.SetTheory
