module

public import Foundation.FirstOrder.SetTheory.CumulativeHierarchy
public import Foundation.FirstOrder.SetTheory.ClassFoundation

@[expose] public section

namespace LO.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Replacement of the uniquely least membership stages bounds a set of
hierarchy-covered elements. No arbitrary family of witnesses is chosen. -/
theorem exists_cumulativeHierarchy_of_members {X : V}
    (hX : ∀ x ∈ X, ∃ α : V, IsOrdinal α ∧ x ∈ cumulativeHierarchy α) :
    ∃ α : V, IsOrdinal α ∧ X ∈ cumulativeHierarchy α := by
  let R : V → V → Prop := fun x α ↦ IsOrdinal α ∧ x ∈ cumulativeHierarchy α ∧
    ∀ β : V, IsOrdinal β → x ∈ cumulativeHierarchy β → α ⊆ β
  have hR : ℒₛₑₜ-relation[V] R := by unfold R; definability
  have hUnique : ∀ x ∈ X, ∃! α : V, R x α := by
    intro x hx
    obtain ⟨α, ho, hm, hl⟩ := exists_least_ordinal_of_exists
      (fun α ↦ x ∈ cumulativeHierarchy α) (by definability) (hX x hx)
    refine ⟨α, ⟨ho, hm, hl⟩, ?_⟩
    intro β hb
    exact subset_antisymm (hb.2.2 α ho hm) (hl β hb.1 hb.2.1)
  obtain ⟨B, hB⟩ := replacement_exists_on X R hR hUnique
  have hOrd : IsOrdinal (⋃ˢ B) := IsOrdinal.sUnion (fun α hα ↦ by
    obtain ⟨x, _, hx⟩ := (hB α).mp hα
    exact hx.1)
  letI := hOrd
  refine ⟨succ (⋃ˢ B), inferInstance, ?_⟩
  rw [cumulativeHierarchy_succ hOrd]
  apply mem_power_iff.mpr
  intro x hx
  obtain ⟨α, hα, _⟩ := hUnique x hx
  have hαB := (hB α).mpr ⟨x, hx, hα⟩
  exact cumulativeHierarchy_mono hα.1 hOrd (subset_sUnion_of_mem hαB) x hα.2.1

/-- Every set occurs in the cumulative hierarchy, by a definable
membership-minimal counterexample and the preceding Replacement argument. -/
theorem exists_mem_cumulativeHierarchy (X : V) :
    ∃ α : V, IsOrdinal α ∧ X ∈ cumulativeHierarchy α := by
  by_contra hNo
  let P : V → Prop := fun x ↦ ¬ ∃ α : V, IsOrdinal α ∧ x ∈ cumulativeHierarchy α
  obtain ⟨x, hx, hMin⟩ := exists_mem_minimal_of_definable P (by unfold P; definability) ⟨X, hNo⟩
  apply hx
  apply exists_cumulativeHierarchy_of_members
  intro y hy
  exact Classical.not_not.mp (hMin y hy)

theorem exists_subset_cumulativeHierarchy (X : V) :
    ∃ α : V, IsOrdinal α ∧ X ⊆ cumulativeHierarchy α := by
  obtain ⟨α, ho, hm⟩ := exists_mem_cumulativeHierarchy X
  exact ⟨α, ho, (cumulativeHierarchy_isTransitive ho).transitive X hm⟩

/-- Rank is the least subset stage, not the least membership stage. -/
def IsRank (X α : V) : Prop := IsOrdinal α ∧ X ⊆ cumulativeHierarchy α ∧
  ∀ β : V, IsOrdinal β → X ⊆ cumulativeHierarchy β → α ⊆ β

instance IsRank.definable : ℒₛₑₜ-relation[V] IsRank := by unfold IsRank; definability

theorem existsUnique_isRank (X : V) : ∃! α : V, IsRank X α := by
  obtain ⟨α, ho, hs, hl⟩ := exists_least_ordinal_of_exists
    (fun α ↦ X ⊆ cumulativeHierarchy α) (by definability) (exists_subset_cumulativeHierarchy X)
  refine ⟨α, ⟨ho, hs, hl⟩, ?_⟩
  intro β hb
  exact subset_antisymm (hb.2.2 α ho hs) (hl β hb.1 hb.2.1)

noncomputable def rank (X : V) : V := Classical.choose! (existsUnique_isRank X)

theorem rank_spec (X : V) : IsRank X (rank X) := Classical.choose!_spec (existsUnique_isRank X)

theorem rank_eq_iff {X α : V} : α = rank X ↔ IsRank X α := by
  constructor
  · rintro rfl
    exact rank_spec X
  · intro h
    exact (existsUnique_isRank X).unique h (rank_spec X)

instance rank.definable : ℒₛₑₜ-function₁[V] rank := by
  have he : (fun α X : V ↦ α = rank X) = (fun α X : V ↦ IsRank X α) := by
    funext α X
    exact propext rank_eq_iff
  show ℒₛₑₜ-relation[V] (fun α X : V ↦ α = rank X)
  rw [he]
  definability

theorem rank_isOrdinal (X : V) : IsOrdinal (rank X) := (rank_spec X).1

theorem subset_cumulativeHierarchy_rank (X : V) : X ⊆ cumulativeHierarchy (rank X) :=
  (rank_spec X).2.1

theorem rank_le_of_subset_cumulativeHierarchy {X α : V} (hα : IsOrdinal α)
    (hX : X ⊆ cumulativeHierarchy α) : rank X ⊆ α := (rank_spec X).2.2 α hα hX

theorem subset_cumulativeHierarchy_iff_rank_le {X α : V} (hα : IsOrdinal α) :
    X ⊆ cumulativeHierarchy α ↔ rank X ⊆ α :=
  ⟨rank_le_of_subset_cumulativeHierarchy hα, fun h ↦ subset_trans
    (subset_cumulativeHierarchy_rank X) (cumulativeHierarchy_mono (rank_isOrdinal X) hα h)⟩

theorem mem_cumulativeHierarchy_succ_rank (X : V) :
    X ∈ cumulativeHierarchy (succ (rank X)) := by
  rw [cumulativeHierarchy_succ (rank_isOrdinal X)]
  exact mem_power_iff.mpr (subset_cumulativeHierarchy_rank X)

/-- Membership in a stage already occurs as inclusion in an earlier stage. -/
theorem exists_subset_stage_of_mem_cumulativeHierarchy {α X : V} (hα : IsOrdinal α)
    (hX : X ∈ cumulativeHierarchy α) :
    ∃ β ∈ α, X ⊆ cumulativeHierarchy β := by
  have hall : ∀ α : Ordinal V, ∀ X ∈ cumulativeHierarchy α.val,
      ∃ β ∈ α.val, X ⊆ cumulativeHierarchy β := by
    apply transfinite_induction (P := fun α ↦ ∀ X ∈ cumulativeHierarchy α,
      ∃ β ∈ α, X ⊆ cumulativeHierarchy β) (by definability)
    intro α ih X hx
    by_cases hz : α.val = 0
    · rw [hz, cumulativeHierarchy_zero] at hx
      exact (not_mem_empty hx).elim
    by_cases hs : ∃ β, α.val = succ β
    · obtain ⟨β, he⟩ := hs
      have hb : β ∈ α.val := by rw [he]; simp
      rw [he, cumulativeHierarchy_succ (α.ordinal.of_mem hb)] at hx
      exact ⟨β, hb, mem_power_iff.mp hx⟩
    · have hl : IsLimitOrdinal α.val := ⟨α.ordinal, hz, hs⟩
      obtain ⟨β, hb, hxβ⟩ := (mem_cumulativeHierarchy_limit hl).mp hx
      obtain ⟨γ, hg, hxγ⟩ := ih ⟨β, α.ordinal.of_mem hb⟩ (Ordinal.lt_def.mpr hb) X hxβ
      exact ⟨γ, α.ordinal.transitive β hb γ hg, hxγ⟩
  exact hall ⟨α, hα⟩ X hX

theorem rank_mem_of_mem_cumulativeHierarchy {X α : V} (hα : IsOrdinal α)
    (hX : X ∈ cumulativeHierarchy α) : rank X ∈ α := by
  obtain ⟨β, hb, hs⟩ := exists_subset_stage_of_mem_cumulativeHierarchy hα hX
  letI := rank_isOrdinal X
  letI := hα.of_mem hb
  rcases IsOrdinal.subset_iff.mp (rank_le_of_subset_cumulativeHierarchy (hα.of_mem hb) hs) with he | hm
  · rwa [he]
  · exact hα.transitive β hb _ hm

theorem mem_cumulativeHierarchy_iff_rank_lt {X α : V} (hα : IsOrdinal α) :
    X ∈ cumulativeHierarchy α ↔ rank X ∈ α := by
  refine ⟨rank_mem_of_mem_cumulativeHierarchy hα, ?_⟩
  intro h
  letI := rank_isOrdinal X
  letI := hα
  exact cumulativeHierarchy_mono (IsOrdinal.succ (α := rank X)) hα
    (IsOrdinal.succ_subset_of_mem h) X (mem_cumulativeHierarchy_succ_rank X)

theorem rank_lt_of_mem {X Y : V} (hXY : X ∈ Y) : rank X ∈ rank Y :=
  rank_mem_of_mem_cumulativeHierarchy (rank_isOrdinal Y) (subset_cumulativeHierarchy_rank Y X hXY)

theorem rank_mono {X Y : V} (hXY : X ⊆ Y) : rank X ⊆ rank Y :=
  rank_le_of_subset_cumulativeHierarchy (rank_isOrdinal Y)
    (subset_trans hXY (subset_cumulativeHierarchy_rank Y))

theorem rank_ordinal {α : V} (hα : IsOrdinal α) : rank α = α := by
  have hall : ∀ α : Ordinal V, rank α.val = α.val := by
    apply transfinite_induction (P := fun α ↦ rank α = α) (by definability)
    intro α ih
    apply subset_antisymm
    · exact rank_le_of_subset_cumulativeHierarchy α.ordinal (ordinal_subset_cumulativeHierarchy α.ordinal)
    · intro β hb
      have h := rank_lt_of_mem hb
      rwa [ih ⟨β, α.ordinal.of_mem hb⟩ (Ordinal.lt_def.mpr hb)] at h
  exact hall ⟨α, hα⟩

@[simp] theorem rank_empty : rank (∅ : V) = ∅ := rank_ordinal inferInstance

end LO.FirstOrder.SetTheory
