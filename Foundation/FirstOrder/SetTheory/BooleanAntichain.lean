module

public import Foundation.FirstOrder.SetTheory.BooleanCompleteSubalgebra

@[expose] public section

namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- Pairwise disjoint nonzero elements. The disjointness condition applies
only to distinct elements, including when the antichain is a singleton. -/
def IsBooleanAntichainOn (H B m z : V) : Prop :=
  H ⊆ B ∧ z ∉ H ∧ ∀ a ∈ H, ∀ b ∈ H, a ≠ b → m ‘ ⟨a, b⟩ₖ = z

def IsMaximalBooleanAntichainOn (H B m z : V) : Prop :=
  IsBooleanAntichainOn H B m z ∧
    ∀ K : V, IsBooleanAntichainOn K B m z → H ⊆ K → K = H

def IsBooleanPartitionOf (H B m c z s : V) : Prop :=
  IsBooleanAntichainOn H B m z ∧ IsBooleanJoin B m c z H s

instance IsBooleanAntichainOn.definable : ℒₛₑₜ-relation₄[V] IsBooleanAntichainOn := by
  unfold IsBooleanAntichainOn
  definability
instance IsMaximalBooleanAntichainOn.definable : ℒₛₑₜ-relation₄[V] IsMaximalBooleanAntichainOn := by
  unfold IsMaximalBooleanAntichainOn
  definability
instance IsBooleanPartitionOf.definable : Language.DefinableRel₆ ℒₛₑₜ (IsBooleanPartitionOf (V := V)) := by
  unfold IsBooleanPartitionOf
  apply Language.Definable.and
  · definability
  · exact IsBooleanJoin.definable.retraction ![1, 2, 3, 4, 0, 5]

namespace IsBooleanAlgebraOn
variable {B j m c z o H : V} (h : IsBooleanAlgebraOn B j m c z o)
include h

theorem antichain_insert {b : V} (hH : IsBooleanAntichainOn H B m z) (hb : b ∈ B) (hbz : b ≠ z)
    (hDis : ∀ a ∈ H, m ‘ ⟨a, b⟩ₖ = z) : IsBooleanAntichainOn (insert b H) B m z := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact hb
    · exact hH.1 x hx
  · intro hz
    rcases mem_insert.mp hz with he | hz
    · exact hbz he.symm
    · exact hH.2.1 hz
  · intro x hx y hy hxy
    rcases mem_insert.mp hx with rfl | hxH
    · rcases mem_insert.mp hy with rfl | hyH
      · exact False.elim (hxy rfl)
      · rw [h.meet_comm hb (hH.1 y hyH)]
        exact hDis y hyH
    · rcases mem_insert.mp hy with rfl | hyH
      · exact hDis x hxH
      · exact hH.2.2 x hxH y hyH hxy

/-- Maximality can be tested by the absence of a nonzero element disjoint
from every member. This does not assume that any infinite join exists. -/
theorem maximalAntichain_iff_no_disjoint (hH : IsBooleanAntichainOn H B m z) :
    IsMaximalBooleanAntichainOn H B m z ↔
      ∀ b ∈ B, (∀ a ∈ H, m ‘ ⟨a, b⟩ₖ = z) → b = z := by
  constructor
  · intro hMax b hb hDis
    by_cases hbz : b = z
    · exact hbz
    · have he := hMax.2 (insert b H) (h.antichain_insert hH hb hbz hDis)
        (fun a ha ↦ mem_insert.mpr (Or.inr ha))
      have hbH : b ∈ H := he ▸ mem_insert.mpr (Or.inl rfl)
      exact (h.meet_self hb).symm.trans (hDis b hbH)
  · intro hTest
    refine ⟨hH, ?_⟩
    intro K hK hHK
    apply subset_antisymm _ hHK
    intro b hb
    by_contra hbH
    have he := hTest b (hK.1 b hb) (fun a ha ↦ hK.2.2 a (hHK a ha) b hb
      (fun hab ↦ hbH (hab ▸ ha)))
    exact hK.2.1 (he ▸ hb)

/-- In every Boolean algebra, maximal antichains have join one, even if
the algebra is not complete. Conversely any antichain with join one is maximal. -/
theorem maximalAntichain_iff_join_one (hH : IsBooleanAntichainOn H B m z) :
    IsMaximalBooleanAntichainOn H B m z ↔ IsBooleanJoin B m c z H o := by
  rw [h.maximalAntichain_iff_no_disjoint hH]
  constructor
  · intro hTest
    refine ⟨⟨h.one_mem, fun a ha ↦ h.le_one (hH.1 a ha)⟩, ?_⟩
    intro d hd
    have hc := hTest (c ‘ d) (h.compl_mem hd.1) (fun a ha ↦ (mem_booleanOrder.mp (hd.2 a ha)).2.2)
    have he := h.join_compl hd.1
    rw [hc, h.join_zero hd.1] at he
    simpa only [he] using h.order_refl h.one_mem
  · intro hs b hb hDis
    have hUpper : BooleanUpperBound B m c z H (c ‘ b) := by
      refine ⟨h.compl_mem hb, ?_⟩
      intro a ha
      refine mem_booleanOrder.mpr ⟨hH.1 a ha, h.compl_mem hb, ?_⟩
      unfold booleanDifference
      rw [h.compl_involutive hb]
      exact hDis a ha
    have he := h.order_antisymm (h.compl_mem hb) h.one_mem (h.le_one (h.compl_mem hb)) (hs.2 _ hUpper)
    have hm := h.meet_compl hb
    rw [he, h.meet_one hb] at hm
    exact hm

theorem maximalAntichain_iff_partition_one :
    IsMaximalBooleanAntichainOn H B m z ↔ IsBooleanPartitionOf H B m c z o := by
  exact ⟨fun hh ↦ ⟨hh.1, (h.maximalAntichain_iff_join_one hh.1).mp hh⟩,
    fun hh ↦ (h.maximalAntichain_iff_join_one hh.1).mpr hh.2⟩

theorem maximalAntichain_iff_join_eq_one {s : V} (hH : IsBooleanAntichainOn H B m z)
    (hs : IsBooleanJoin B m c z H s) : IsMaximalBooleanAntichainOn H B m z ↔ s = o := by
  exact ⟨fun hm ↦ h.booleanJoin_unique hs ((h.maximalAntichain_iff_join_one hH).mp hm),
    fun he ↦ (h.maximalAntichain_iff_join_one hH).mpr (he ▸ hs)⟩

theorem antichain_extend_iff_join_ne_one {s : V} (hH : IsBooleanAntichainOn H B m z)
    (hs : IsBooleanJoin B m c z H s) :
    (∃ b ∈ B, b ∉ H ∧ IsBooleanAntichainOn (insert b H) B m z) ↔ s ≠ o := by
  constructor
  · rintro ⟨b, hb, hbH, hIns⟩ he
    have hm := (h.maximalAntichain_iff_join_eq_one hH hs).mpr he
    have hEq := hm.2 (insert b H) hIns (fun a ha ↦ mem_insert.mpr (Or.inr ha))
    exact hbH (hEq ▸ mem_insert.mpr (Or.inl rfl))
  · intro hsNe
    have hcNe : c ‘ s ≠ z := by
      intro he
      have hh := h.join_compl hs.1.1
      rw [he, h.join_zero hs.1.1] at hh
      exact hsNe hh
    have hDis : ∀ a ∈ H, m ‘ ⟨a, c ‘ s⟩ₖ = z := fun a ha ↦ (mem_booleanOrder.mp (hs.1.2 a ha)).2.2
    refine ⟨c ‘ s, h.compl_mem hs.1.1, ?_, h.antichain_insert hH (h.compl_mem hs.1.1) hcNe hDis⟩
    intro hcH
    exact hcNe ((h.meet_self (h.compl_mem hs.1.1)).symm.trans (hDis _ hcH))
end IsBooleanAlgebraOn

end LO.FirstOrder.SetTheory
