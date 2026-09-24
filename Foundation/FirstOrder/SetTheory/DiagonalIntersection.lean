module

public import Foundation.FirstOrder.SetTheory.ClubSmallIntersection

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- The diagonal intersection of an ordinal-indexed sequence, relative to its length. -/
noncomputable def diagonalIntersection (D α : V) : V :=
  sep α (fun x ↦ ∀ i ∈ x, x ∈ D ‘ i) (by definability)

@[simp] theorem mem_diagonalIntersection {D α x : V} :
    x ∈ diagonalIntersection D α ↔ x ∈ α ∧ ∀ i ∈ x, x ∈ D ‘ i := mem_sep_iff

instance diagonalIntersection.definable : ℒₛₑₜ-function₂[V] diagonalIntersection := by
  have hd : ℒₛₑₜ-relation₃[V] (fun S D α ↦ ∀ x, x ∈ S ↔
      x ∈ α ∧ ∀ i ∈ x, x ∈ D ‘ i) := by definability
  apply hd.of_iff
  intro v
  change v 0 = diagonalIntersection (v 1) (v 2) ↔ _
  simp only [mem_ext_iff, mem_diagonalIntersection]

/-- The intersection of the entries with indices at most i, relative to α. -/
noncomputable def cumulativeIntersection (D α i : V) : V :=
  sep α (fun x ↦ ∀ j ∈ succ i, x ∈ D ‘ j) (by definability)

@[simp] theorem mem_cumulativeIntersection {D α i x : V} :
    x ∈ cumulativeIntersection D α i ↔ x ∈ α ∧ ∀ j ∈ succ i, x ∈ D ‘ j := mem_sep_iff

instance cumulativeIntersection.definable : ℒₛₑₜ-function₃[V] cumulativeIntersection := by
  have hd : ℒₛₑₜ-relation₄[V] (fun S D α i ↦ ∀ x, x ∈ S ↔
      x ∈ α ∧ ∀ j ∈ succ i, x ∈ D ‘ j) := by definability
  apply hd.of_iff
  intro v
  change v 0 = cumulativeIntersection (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff, mem_cumulativeIntersection]

theorem diagonalIntersection_congr_above {D E α : V} (hα : IsOrdinal α)
    (h : ∀ i ∈ α, ∀ x ∈ α, i ∈ x → (x ∈ D ‘ i ↔ x ∈ E ‘ i)) :
    diagonalIntersection D α = diagonalIntersection E α := by
  apply mem_ext
  intro x
  simp only [mem_diagonalIntersection]
  exact ⟨fun hx ↦ ⟨hx.1, fun i hi ↦ (h i (hα.transitive x hx.1 i hi) x hx.1 hi).mp (hx.2 i hi)⟩,
    fun hx ↦ ⟨hx.1, fun i hi ↦ (h i (hα.transitive x hx.1 i hi) x hx.1 hi).mpr (hx.2 i hi)⟩⟩

theorem diagonalIntersection_trim {D E α : V} (hα : IsOrdinal α)
    (hE : ∀ i ∈ α, E ‘ i = (D ‘ i) \ succ i) :
    diagonalIntersection E α = diagonalIntersection D α := by
  apply diagonalIntersection_congr_above hα
  intro i hi x hx hix
  rw [hE i hi, mem_sdiff_iff]
  have hn : x ∉ succ i := by
    intro hm
    rcases mem_succ_iff.mp hm with he | hm
    · subst x
      exact mem_irrefl i hix
    · exact mem_irrefl x ((hα.of_mem hx).transitive i hix x hm)
  exact and_iff_left hn

theorem diagonalIntersection_iff_padded {D α x : V} (hα : IsOrdinal α) :
    x ∈ diagonalIntersection D α ↔ x ∈ α ∧ ∀ i ∈ α, x ∈ (D ‘ i) ∪ succ i := by
  constructor
  · intro hx
    obtain ⟨hx, hall⟩ := mem_diagonalIntersection.mp hx
    refine ⟨hx, fun i hi ↦ ?_⟩
    letI := hα.of_mem hx
    letI := hα.of_mem hi
    rcases IsOrdinal.mem_trichotomy (α := i) (β := x) with h | h | h
    · exact mem_union_iff.mpr (Or.inl (hall i h))
    · exact mem_union_iff.mpr (Or.inr (mem_succ_iff.mpr (Or.inl h.symm)))
    · exact mem_union_iff.mpr (Or.inr (mem_succ_iff.mpr (Or.inr h)))
  · rintro ⟨hx, hall⟩
    refine mem_diagonalIntersection.mpr ⟨hx, fun i hi ↦ ?_⟩
    rcases mem_union_iff.mp (hall i (hα.transitive x hx i hi)) with hm | hm
    · exact hm
    · rcases mem_succ_iff.mp hm with he | hm
      · subst x
        exact (mem_irrefl i hi).elim
      · exact (mem_irrefl x ((hα.of_mem hx).transitive i hi x hm)).elim

/-- Padding the i-th entry by i+1 turns diagonal intersection into ordinary intersection. -/
theorem diagonalIntersection_eq_padded_intersection {D E α : V} (hα : IsOrdinal α)
    (hE : E ∈ (℘ α) ^ α) (hVal : ∀ i ∈ α, E ‘ i = (D ‘ i) ∪ succ i) :
    diagonalIntersection D α = intersectionWithin α (range E) := by
  apply mem_ext
  intro x
  rw [diagonalIntersection_iff_padded hα, mem_intersectionWithin]
  constructor
  · rintro ⟨hx, hall⟩
    refine ⟨hx, fun C hC ↦ ?_⟩
    obtain ⟨i, hiC⟩ := mem_range_iff.mp hC
    have hi := (mem_of_mem_functions hE hiC).1
    exact ((hVal i hi).symm.trans (value_eq_of_kpair_mem hE hiC)) ▸ hall i hi
  · rintro ⟨hx, hall⟩
    exact ⟨hx, fun i hi ↦ hVal i hi ▸ hall _ (value_mem_range hE hi)⟩

theorem diagonalIntersection_cumulative {D E α : V} (hα : IsOrdinal α)
    (hE : ∀ i ∈ α, E ‘ i = cumulativeIntersection D α i) :
    diagonalIntersection E α = diagonalIntersection D α := by
  apply mem_ext
  intro x
  constructor
  · intro hx
    obtain ⟨hx, hall⟩ := mem_diagonalIntersection.mp hx
    refine mem_diagonalIntersection.mpr ⟨hx, fun i hi ↦ ?_⟩
    have hm := hall i hi
    rw [hE i (hα.transitive x hx i hi)] at hm
    exact (mem_cumulativeIntersection.mp hm).2 i (mem_succ_self i)
  · intro hx
    obtain ⟨hx, hall⟩ := mem_diagonalIntersection.mp hx
    refine mem_diagonalIntersection.mpr ⟨hx, fun i hi ↦ ?_⟩
    rw [hE i (hα.transitive x hx i hi)]
    refine mem_cumulativeIntersection.mpr ⟨hx, fun j hj ↦ hall j ?_⟩
    rcases mem_succ_iff.mp hj with he | hm
    · exact he ▸ hi
    · exact (hα.of_mem hx).transitive i hi j hm

end LO.FirstOrder.SetTheory
