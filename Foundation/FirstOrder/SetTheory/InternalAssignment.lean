module

public import Foundation.FirstOrder.SetTheory.InternalLanguage
public import Foundation.FirstOrder.SetTheory.Ordinal

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- The empty native assignment, also when the carrier is empty. -/
noncomputable def internalEmptyAssignment : V := ∅

theorem IsInternalAssignment.empty (A : V) : IsInternalAssignment A (0 : V) (∅ : V) := by
  refine ⟨zero_mem_ω, ?_⟩
  apply mem_function.intro (empty_subset _)
  intro i hi
  exact False.elim (not_mem_empty (by simpa only [zero_def] using hi))

theorem internalEmptyAssignment_valid (A : V) :
    IsInternalAssignment A (0 : V) (internalEmptyAssignment : V) := IsInternalAssignment.empty A

/-- Every index in succ n is zero or the successor of an index in n.
In particular the statement includes the empty original context n = 0. -/
theorem internalAssignmentIndex_cases {n i : V} (hn : n ∈ (ω : V)) (hi : i ∈ succ n) :
    i = (0 : V) ∨ ∃ j ∈ n, i = succ j := by
  have hAll : ∀ n ∈ (ω : V), ∀ i ∈ succ n,
      i = (0 : V) ∨ ∃ j ∈ n, i = succ j := by
    apply naturalNumber_induction (P := fun n ↦ ∀ i ∈ succ n,
      i = (0 : V) ∨ ∃ j ∈ n, i = succ j) (by definability)
    · intro i hi
      rcases mem_succ_iff.mp hi with he | hi
      · exact Or.inl he
      · exact False.elim (not_mem_empty (by simpa only [zero_def] using hi))
    · intro n _hn ih i hi
      rcases mem_succ_iff.mp hi with rfl | hi
      · exact Or.inr ⟨n, mem_succ_self n, rfl⟩
      · rcases ih i hi with he | ⟨j, hj, he⟩
        · exact Or.inl he
        · exact Or.inr ⟨j, mem_succ_iff.mpr (Or.inr hj), he⟩
  exact hAll n hn i hi

private theorem assignment_zero_mem_succ {n : V} (hn : n ∈ (ω : V)) : (0 : V) ∈ succ n := by
  letI := IsOrdinal.nat hn
  have hZero : (∅ : V) ∈ succ n := IsOrdinal.empty_mem_iff_nonempty.mpr ⟨n, mem_succ_self n⟩
  simpa only [zero_def] using hZero

private theorem assignment_succ_mem_succ {n i : V} (hn : n ∈ (ω : V)) (hi : i ∈ n) :
    succ i ∈ succ n := by
  letI := IsOrdinal.nat hn
  letI := IsOrdinal.nat (IsOrdinal.ω.transitive _ hn _ hi)
  exact mem_succ_iff.mpr (IsOrdinal.subset_iff.mp (IsOrdinal.succ_subset_of_mem hi))

/-- De Bruijn prepend as Separation on a fixed product. Index zero gets
the new value; every successor index gets the old value at its predecessor.
No Replacement, nonempty-context hypothesis, or choice is used. -/
noncomputable def assignmentPrepend (A n a v : V) : V :=
  {p ∈ (succ n) ×ˢ A;
    (kpair.π₁ p = (0 : V) ∧ kpair.π₂ p = a) ∨
      ∃ i ∈ n, kpair.π₁ p = succ i ∧ kpair.π₂ p = v ‘ i}

@[simp] theorem pair_mem_assignmentPrepend {A n a v i y : V} :
    ⟨i, y⟩ₖ ∈ assignmentPrepend A n a v ↔
      (i ∈ succ n ∧ y ∈ A) ∧
        ((i = (0 : V) ∧ y = a) ∨ ∃ j ∈ n, i = succ j ∧ y = v ‘ j) := by
  simp only [assignmentPrepend, mem_sep_iff, kpair_mem_iff, kpair.π₁_kpair, kpair.π₂_kpair]

instance assignmentPrepend.definable : ℒₛₑₜ-function₄[V] assignmentPrepend := by
  have hd : ℒₛₑₜ-relation₅[V] (fun g A n a v ↦ ∀ p,
    p ∈ g ↔ p ∈ (succ n) ×ˢ A ∧
      ((kpair.π₁ p = (0 : V) ∧ kpair.π₂ p = a) ∨
        ∃ i ∈ n, kpair.π₁ p = succ i ∧ kpair.π₂ p = v ‘ i)) := by definability
  apply hd.of_iff
  intro w
  change w 0 = assignmentPrepend (w 1) (w 2) (w 3) (w 4) ↔ _
  simp only [mem_ext_iff, assignmentPrepend, mem_sep_iff]

/-- Prepending preserves native assignment validity, including n = 0. -/
theorem IsInternalAssignment.prepend {A n a v : V}
    (hv : IsInternalAssignment A n v) (ha : a ∈ A) :
    IsInternalAssignment A (succ n) (assignmentPrepend A n a v) := by
  refine ⟨ω_succ_closed hv.1, ?_⟩
  apply mem_function.intro sep_subset
  intro i hi
  rcases internalAssignmentIndex_cases hv.1 hi with rfl | ⟨j, hj, rfl⟩
  · refine ⟨a, pair_mem_assignmentPrepend.mpr ⟨⟨hi, ha⟩, Or.inl ⟨rfl, rfl⟩⟩, ?_⟩
    intro y hy
    rcases (pair_mem_assignmentPrepend.mp hy).2 with ⟨_, he⟩ | ⟨j, _hj, he, _⟩
    · exact he
    · have hBad := mem_succ_self j
      rw [← he, zero_def] at hBad
      exact False.elim (not_mem_empty hBad)
  · have hValue : v ‘ j ∈ A := range_subset_of_mem_function hv.2 _ (value_mem_range hv.2 hj)
    refine ⟨v ‘ j, pair_mem_assignmentPrepend.mpr
      ⟨⟨hi, hValue⟩, Or.inr ⟨j, hj, rfl, rfl⟩⟩, ?_⟩
    intro y hy
    rcases (pair_mem_assignmentPrepend.mp hy).2 with ⟨he, _⟩ | ⟨k, _hk, he, hy⟩
    · exact False.elim (not_mem_empty (by simpa only [he, zero_def] using mem_succ_self j))
    · simpa only [succ_inj he] using hy

theorem assignmentPrepend_zero {A n a v : V}
    (hv : IsInternalAssignment A n v) (ha : a ∈ A) :
    (assignmentPrepend A n a v) ‘ (0 : V) = a :=
  value_eq_of_kpair_mem (hv.prepend ha).2
    (pair_mem_assignmentPrepend.mpr ⟨⟨assignment_zero_mem_succ hv.1, ha⟩, Or.inl ⟨rfl, rfl⟩⟩)

theorem assignmentPrepend_succ {A n a v i : V}
    (hv : IsInternalAssignment A n v) (ha : a ∈ A) (hi : i ∈ n) :
    (assignmentPrepend A n a v) ‘ (succ i) = v ‘ i :=
  value_eq_of_kpair_mem (hv.prepend ha).2 (pair_mem_assignmentPrepend.mpr
    ⟨⟨assignment_succ_mem_succ hv.1 hi,
      range_subset_of_mem_function hv.2 _ (value_mem_range hv.2 hi)⟩,
      Or.inr ⟨i, hi, rfl, rfl⟩⟩)

end LO.FirstOrder.SetTheory
