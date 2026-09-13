module

public import Foundation.FirstOrder.SetTheory.BooleanAlgebra

@[expose] public section

namespace LO.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- Disjointness relative to the indicated carrier, meet, and zero. -/
def BooleanDisjoint (B m z a b : V) : Prop :=
  a ∈ B ∧ b ∈ B ∧ m ‘ ⟨a, b⟩ₖ = z

/-- Boolean difference: meet with the complement of the second argument. -/
noncomputable def booleanDifference (m c a b : V) : V := m ‘ ⟨a, c ‘ b⟩ₖ

instance BooleanDisjoint.definable : ℒₛₑₜ-relation₅[V] BooleanDisjoint := by
  unfold BooleanDisjoint
  definability

instance booleanDifference.definable : ℒₛₑₜ-function₄[V] booleanDifference := by
  unfold booleanDifference
  definability

namespace IsBooleanAlgebraOn

variable {B j m c z o : V} (h : IsBooleanAlgebraOn B j m c z o)
include h

local notation:65 a:66 " ⊔ᵇ " b:65 => j ‘ ⟨a, b⟩ₖ
local notation:70 a:71 " ⊓ᵇ " b:70 => m ‘ ⟨a, b⟩ₖ
local notation:max "Cᵇ" a:arg => c ‘ a

theorem join_function : j ∈ B ^ (B ×ˢ B) := h.1
theorem meet_function : m ∈ B ^ (B ×ˢ B) := h.2.1
theorem compl_function : c ∈ B ^ B := h.2.2.1
theorem zero_mem : z ∈ B := h.2.2.2.1
theorem one_mem : o ∈ B := h.2.2.2.2.1
theorem zero_ne_one : z ≠ o := h.2.2.2.2.2.1

theorem join_mem {a b : V} (ha : a ∈ B) (hb : b ∈ B) : (a ⊔ᵇ b) ∈ B :=
  range_subset_of_mem_function h.join_function _
    (value_mem_range h.join_function (kpair_mem_iff.mpr ⟨ha, hb⟩))
theorem meet_mem {a b : V} (ha : a ∈ B) (hb : b ∈ B) : (a ⊓ᵇ b) ∈ B :=
  range_subset_of_mem_function h.meet_function _
    (value_mem_range h.meet_function (kpair_mem_iff.mpr ⟨ha, hb⟩))
theorem compl_mem {a : V} (ha : a ∈ B) : Cᵇ a ∈ B :=
  range_subset_of_mem_function h.compl_function _ (value_mem_range h.compl_function ha)

theorem join_comm {a b : V} (ha : a ∈ B) (hb : b ∈ B) : (a ⊔ᵇ b) = (b ⊔ᵇ a) :=
  (h.2.2.2.2.2.2.1 a ha b hb).1
theorem meet_comm {a b : V} (ha : a ∈ B) (hb : b ∈ B) : (a ⊓ᵇ b) = (b ⊓ᵇ a) :=
  (h.2.2.2.2.2.2.1 a ha b hb).2.1
theorem join_absorb {a b : V} (ha : a ∈ B) (hb : b ∈ B) : (a ⊔ᵇ (a ⊓ᵇ b)) = a :=
  (h.2.2.2.2.2.2.1 a ha b hb).2.2.1
theorem meet_absorb {a b : V} (ha : a ∈ B) (hb : b ∈ B) : (a ⊓ᵇ (a ⊔ᵇ b)) = a :=
  (h.2.2.2.2.2.2.1 a ha b hb).2.2.2
theorem join_assoc {a b d : V} (ha : a ∈ B) (hb : b ∈ B) (hd : d ∈ B) :
    ((a ⊔ᵇ b) ⊔ᵇ d) = (a ⊔ᵇ (b ⊔ᵇ d)) :=
  (h.2.2.2.2.2.2.2.1 a ha b hb d hd).1
theorem meet_assoc {a b d : V} (ha : a ∈ B) (hb : b ∈ B) (hd : d ∈ B) :
    ((a ⊓ᵇ b) ⊓ᵇ d) = (a ⊓ᵇ (b ⊓ᵇ d)) :=
  (h.2.2.2.2.2.2.2.1 a ha b hb d hd).2.1
theorem join_distrib {a b d : V} (ha : a ∈ B) (hb : b ∈ B) (hd : d ∈ B) :
    (a ⊔ᵇ (b ⊓ᵇ d)) = ((a ⊔ᵇ b) ⊓ᵇ (a ⊔ᵇ d)) :=
  (h.2.2.2.2.2.2.2.1 a ha b hb d hd).2.2.1
theorem meet_distrib {a b d : V} (ha : a ∈ B) (hb : b ∈ B) (hd : d ∈ B) :
    (a ⊓ᵇ (b ⊔ᵇ d)) = ((a ⊓ᵇ b) ⊔ᵇ (a ⊓ᵇ d)) :=
  (h.2.2.2.2.2.2.2.1 a ha b hb d hd).2.2.2
theorem join_compl {a : V} (ha : a ∈ B) : (a ⊔ᵇ Cᵇ a) = o :=
  (h.2.2.2.2.2.2.2.2 a ha).1
theorem meet_compl {a : V} (ha : a ∈ B) : (a ⊓ᵇ Cᵇ a) = z :=
  (h.2.2.2.2.2.2.2.2 a ha).2

/-- All axioms are invariant under interchanging join/meet and zero/one. -/
theorem dual : IsBooleanAlgebraOn B m j c o z := by
  refine ⟨h.meet_function, h.join_function, h.compl_function,
    h.one_mem, h.zero_mem, h.zero_ne_one.symm, ?_, ?_, ?_⟩
  · intro a ha b hb
    exact ⟨h.meet_comm ha hb, h.join_comm ha hb, h.meet_absorb ha hb, h.join_absorb ha hb⟩
  · intro a ha b hb d hd
    exact ⟨h.meet_assoc ha hb hd, h.join_assoc ha hb hd,
      h.meet_distrib ha hb hd, h.join_distrib ha hb hd⟩
  · intro a ha
    exact ⟨h.meet_compl ha, h.join_compl ha⟩

theorem join_self {a : V} (ha : a ∈ B) : (a ⊔ᵇ a) = a := by
  have he := h.join_absorb ha (h.join_mem ha ha)
  rwa [h.meet_absorb ha ha] at he

theorem meet_self {a : V} (ha : a ∈ B) : (a ⊓ᵇ a) = a := h.dual.join_self ha

theorem join_zero {a : V} (ha : a ∈ B) : (a ⊔ᵇ z) = a := by
  have he := h.join_absorb ha (h.compl_mem ha)
  rwa [h.meet_compl ha] at he

theorem meet_one {a : V} (ha : a ∈ B) : (a ⊓ᵇ o) = a := h.dual.join_zero ha

theorem join_one {a : V} (ha : a ∈ B) : (a ⊔ᵇ o) = o := by
  calc
    (a ⊔ᵇ o) = (a ⊔ᵇ (a ⊔ᵇ Cᵇ a)) := by rw [h.join_compl ha]
    _ = ((a ⊔ᵇ a) ⊔ᵇ Cᵇ a) := (h.join_assoc ha ha (h.compl_mem ha)).symm
    _ = o := by rw [h.join_self ha, h.join_compl ha]

theorem meet_zero {a : V} (ha : a ∈ B) : (a ⊓ᵇ z) = z := h.dual.join_one ha

theorem compl_unique {a b : V} (ha : a ∈ B) (hb : b ∈ B)
    (hj : (a ⊔ᵇ b) = o) (hm : (a ⊓ᵇ b) = z) : b = Cᵇ a := by
  have hbc : (b ⊓ᵇ Cᵇ a) = b := by
    have he := h.meet_distrib hb ha (h.compl_mem ha)
    rw [h.join_compl ha, h.meet_one hb, h.meet_comm hb ha, hm,
      h.join_comm h.zero_mem (h.meet_mem hb (h.compl_mem ha)),
      h.join_zero (h.meet_mem hb (h.compl_mem ha))] at he
    exact he.symm
  have hcb : (Cᵇ a ⊓ᵇ b) = Cᵇ a := by
    have he := h.meet_distrib (h.compl_mem ha) ha hb
    rw [hj, h.meet_one (h.compl_mem ha), h.meet_comm (h.compl_mem ha) ha,
      h.meet_compl ha, h.join_comm h.zero_mem (h.meet_mem (h.compl_mem ha) hb),
      h.join_zero (h.meet_mem (h.compl_mem ha) hb)] at he
    exact he.symm
  exact hbc.symm.trans ((h.meet_comm hb (h.compl_mem ha)).trans hcb)

theorem compl_involutive {a : V} (ha : a ∈ B) : Cᵇ (Cᵇ a) = a := by
  apply Eq.symm
  apply h.compl_unique (h.compl_mem ha) ha
  · rw [h.join_comm (h.compl_mem ha) ha, h.join_compl ha]
  · rw [h.meet_comm (h.compl_mem ha) ha, h.meet_compl ha]

theorem deMorgan_join {a b : V} (ha : a ∈ B) (hb : b ∈ B) :
    Cᵇ (a ⊔ᵇ b) = (Cᵇ a ⊓ᵇ Cᵇ b) := by
  apply Eq.symm
  apply h.compl_unique (h.join_mem ha hb) (h.meet_mem (h.compl_mem ha) (h.compl_mem hb))
  · have hleft : ((a ⊔ᵇ b) ⊔ᵇ Cᵇ a) = o := by
      rw [h.join_comm ha hb, h.join_assoc hb ha (h.compl_mem ha),
        h.join_compl ha, h.join_one hb]
    have hright : ((a ⊔ᵇ b) ⊔ᵇ Cᵇ b) = o := by
      rw [h.join_assoc ha hb (h.compl_mem hb), h.join_compl hb, h.join_one ha]
    rw [h.join_distrib (h.join_mem ha hb) (h.compl_mem ha) (h.compl_mem hb),
      hleft, hright, h.meet_self h.one_mem]
  · have hleft : (a ⊓ᵇ (Cᵇ a ⊓ᵇ Cᵇ b)) = z := by
      rw [← h.meet_assoc ha (h.compl_mem ha) (h.compl_mem hb), h.meet_compl ha,
        h.meet_comm h.zero_mem (h.compl_mem hb), h.meet_zero (h.compl_mem hb)]
    have hright : (b ⊓ᵇ (Cᵇ a ⊓ᵇ Cᵇ b)) = z := by
      rw [h.meet_comm (h.compl_mem ha) (h.compl_mem hb),
        ← h.meet_assoc hb (h.compl_mem hb) (h.compl_mem ha), h.meet_compl hb,
        h.meet_comm h.zero_mem (h.compl_mem ha), h.meet_zero (h.compl_mem ha)]
    rw [h.meet_comm (h.join_mem ha hb) (h.meet_mem (h.compl_mem ha) (h.compl_mem hb)),
      h.meet_distrib (h.meet_mem (h.compl_mem ha) (h.compl_mem hb)) ha hb,
      h.meet_comm (h.meet_mem (h.compl_mem ha) (h.compl_mem hb)) ha,
      h.meet_comm (h.meet_mem (h.compl_mem ha) (h.compl_mem hb)) hb,
      hleft, hright, h.join_self h.zero_mem]

theorem deMorgan_meet {a b : V} (ha : a ∈ B) (hb : b ∈ B) :
    Cᵇ (a ⊓ᵇ b) = (Cᵇ a ⊔ᵇ Cᵇ b) := h.dual.deMorgan_join ha hb

theorem disjoint_symm {a b : V} (hd : BooleanDisjoint B m z a b) :
    BooleanDisjoint B m z b a :=
  ⟨hd.2.1, hd.1, (h.meet_comm hd.2.1 hd.1).trans hd.2.2⟩

theorem difference_mem {a b : V} (ha : a ∈ B) (hb : b ∈ B) :
    booleanDifference m c a b ∈ B := h.meet_mem ha (h.compl_mem hb)

theorem exists_differenceOperation : ∃ d : V, d ∈ B ^ (B ×ˢ B) ∧
    ∀ a ∈ B, ∀ b ∈ B, d ‘ ⟨a, b⟩ₖ = booleanDifference m c a b :=
  exists_binaryOperation_on B (booleanDifference m c) (by unfold booleanDifference; definability)
    (fun _ ha _ hb ↦ h.difference_mem ha hb)

end IsBooleanAlgebraOn
end LO.FirstOrder.SetTheory
