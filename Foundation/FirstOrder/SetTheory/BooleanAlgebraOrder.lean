module

public import Foundation.FirstOrder.SetTheory.BooleanAlgebraLaws
public import Foundation.FirstOrder.SetTheory.Zorn

@[expose] public section

namespace LO.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- The internal Boolean order, defined by vanishing Boolean difference. -/
noncomputable def booleanOrder (B m c z : V) : V :=
  sep (B ×ˢ B) (fun p ↦ booleanDifference m c (kpair.π₁ p) (kpair.π₂ p) = z)
    (by unfold booleanDifference; definability)

@[simp] theorem mem_booleanOrder {B m c z a b : V} :
    ⟨a, b⟩ₖ ∈ booleanOrder B m c z ↔
      a ∈ B ∧ b ∈ B ∧ booleanDifference m c a b = z := by
  simp [booleanOrder, and_assoc]

instance booleanOrder.definable : ℒₛₑₜ-function₄[V] booleanOrder := by
  have hd : ℒₛₑₜ-relation₅[V] (fun R B m c z : V ↦
      ∀ p, p ∈ R ↔ p ∈ B ×ˢ B ∧
        booleanDifference m c (kpair.π₁ p) (kpair.π₂ p) = z) := by
    unfold booleanDifference
    definability
  apply hd.of_iff
  intro v
  change v 0 = booleanOrder (v 1) (v 2) (v 3) (v 4) ↔ _
  simp only [mem_ext_iff, booleanOrder, mem_sep_iff]

namespace IsBooleanAlgebraOn

variable {B j m c z o : V} (h : IsBooleanAlgebraOn B j m c z o)
include h

local notation:65 a:66 " ⊔ᵇ " b:65 => j ‘ ⟨a, b⟩ₖ
local notation:70 a:71 " ⊓ᵇ " b:70 => m ‘ ⟨a, b⟩ₖ
local notation:50 a:51 " ≼ᵇ " b:51 => ⟨a, b⟩ₖ ∈ booleanOrder B m c z

theorem difference_eq_zero_iff_meet_eq {a b : V} (ha : a ∈ B) (hb : b ∈ B) :
    booleanDifference m c a b = z ↔ (a ⊓ᵇ b) = a := by
  unfold booleanDifference
  constructor
  · intro he
    have hd := h.meet_distrib ha hb (h.compl_mem hb)
    rw [h.join_compl hb, h.meet_one ha, he, h.join_zero (h.meet_mem ha hb)] at hd
    exact hd.symm
  · intro he
    calc
      (a ⊓ᵇ c ‘ b) = ((a ⊓ᵇ b) ⊓ᵇ c ‘ b) := by rw [he]
      _ = (a ⊓ᵇ (b ⊓ᵇ c ‘ b)) := h.meet_assoc ha hb (h.compl_mem hb)
      _ = z := by rw [h.meet_compl hb, h.meet_zero ha]

theorem order_iff_meet_eq {a b : V} (ha : a ∈ B) (hb : b ∈ B) :
    a ≼ᵇ b ↔ (a ⊓ᵇ b) = a := by
  simp only [mem_booleanOrder, ha, hb, true_and, h.difference_eq_zero_iff_meet_eq ha hb]

theorem order_iff_join_eq {a b : V} (ha : a ∈ B) (hb : b ∈ B) :
    a ≼ᵇ b ↔ (a ⊔ᵇ b) = b := by
  rw [h.order_iff_meet_eq ha hb]
  constructor
  · intro he
    calc
      (a ⊔ᵇ b) = (b ⊔ᵇ (b ⊓ᵇ a)) := by rw [h.meet_comm hb ha, he, h.join_comm hb ha]
      _ = b := h.join_absorb hb ha
  · intro he
    calc
      (a ⊓ᵇ b) = (a ⊓ᵇ (a ⊔ᵇ b)) := by rw [he]
      _ = a := h.meet_absorb ha hb

theorem order_refl {a : V} (ha : a ∈ B) : a ≼ᵇ a :=
  (h.order_iff_meet_eq ha ha).mpr (h.meet_self ha)

theorem order_antisymm {a b : V} (ha : a ∈ B) (hb : b ∈ B)
    (hab : a ≼ᵇ b) (hba : b ≼ᵇ a) : a = b :=
  ((h.order_iff_meet_eq ha hb).mp hab).symm.trans
    ((h.meet_comm ha hb).trans ((h.order_iff_meet_eq hb ha).mp hba))

theorem order_trans {a b d : V} (ha : a ∈ B) (hb : b ∈ B) (hd : d ∈ B)
    (hab : a ≼ᵇ b) (hbd : b ≼ᵇ d) : a ≼ᵇ d := by
  have he := (h.order_iff_meet_eq ha hb).mp hab
  have hf := (h.order_iff_meet_eq hb hd).mp hbd
  apply (h.order_iff_meet_eq ha hd).mpr
  calc
    (a ⊓ᵇ d) = ((a ⊓ᵇ b) ⊓ᵇ d) := by rw [he]
    _ = (a ⊓ᵇ (b ⊓ᵇ d)) := h.meet_assoc ha hb hd
    _ = a := by rw [hf, he]

theorem order_isPartialOrder : IsPartialOrderOn (booleanOrder B m c z) B := by
  refine ⟨sep_subset, fun _ ha ↦ h.order_refl ha, ?_, ?_⟩
  · exact fun _ ha _ hb hab hba ↦ h.order_antisymm ha hb hab hba
  · exact fun _ ha _ hb _ hd hab hbd ↦ h.order_trans ha hb hd hab hbd

theorem zero_le {a : V} (ha : a ∈ B) : z ≼ᵇ a := by
  apply (h.order_iff_meet_eq h.zero_mem ha).mpr
  rw [h.meet_comm h.zero_mem ha, h.meet_zero ha]

theorem le_one {a : V} (ha : a ∈ B) : a ≼ᵇ o :=
  (h.order_iff_meet_eq ha h.one_mem).mpr (h.meet_one ha)

theorem zero_isLeast : z ∈ B ∧ ∀ a ∈ B, z ≼ᵇ a :=
  ⟨h.zero_mem, fun _ ha ↦ h.zero_le ha⟩

theorem one_isGreatest : o ∈ B ∧ ∀ a ∈ B, a ≼ᵇ o :=
  ⟨h.one_mem, fun _ ha ↦ h.le_one ha⟩

theorem le_join_left {a b : V} (ha : a ∈ B) (hb : b ∈ B) : a ≼ᵇ (a ⊔ᵇ b) :=
  (h.order_iff_meet_eq ha (h.join_mem ha hb)).mpr (h.meet_absorb ha hb)

theorem le_join_right {a b : V} (ha : a ∈ B) (hb : b ∈ B) : b ≼ᵇ (a ⊔ᵇ b) := by
  rw [h.join_comm ha hb]
  exact h.le_join_left hb ha

theorem join_le {a b d : V} (ha : a ∈ B) (hb : b ∈ B) (hd : d ∈ B)
    (had : a ≼ᵇ d) (hbd : b ≼ᵇ d) : (a ⊔ᵇ b) ≼ᵇ d := by
  apply (h.order_iff_join_eq (h.join_mem ha hb) hd).mpr
  rw [h.join_assoc ha hb hd, (h.order_iff_join_eq hb hd).mp hbd,
    (h.order_iff_join_eq ha hd).mp had]

theorem meet_le_left {a b : V} (ha : a ∈ B) (hb : b ∈ B) : (a ⊓ᵇ b) ≼ᵇ a := by
  apply (h.order_iff_join_eq (h.meet_mem ha hb) ha).mpr
  rw [h.join_comm (h.meet_mem ha hb) ha, h.join_absorb ha hb]

theorem meet_le_right {a b : V} (ha : a ∈ B) (hb : b ∈ B) : (a ⊓ᵇ b) ≼ᵇ b := by
  rw [h.meet_comm ha hb]
  exact h.meet_le_left hb ha

theorem le_meet {a b d : V} (ha : a ∈ B) (hb : b ∈ B) (hd : d ∈ B)
    (hda : d ≼ᵇ a) (hdb : d ≼ᵇ b) : d ≼ᵇ (a ⊓ᵇ b) := by
  apply (h.order_iff_meet_eq hd (h.meet_mem ha hb)).mpr
  rw [← h.meet_assoc hd ha hb, (h.order_iff_meet_eq hd ha).mp hda,
    (h.order_iff_meet_eq hd hb).mp hdb]

/-- Join is the least upper bound of the internal two-element set. -/
theorem join_isLeastUpperBound_pair {a b : V} (ha : a ∈ B) (hb : b ∈ B) :
    (a ⊔ᵇ b) ∈ B ∧ (∀ x ∈ ({a, b} : V), x ≼ᵇ (a ⊔ᵇ b)) ∧
      ∀ d ∈ B, (∀ x ∈ ({a, b} : V), x ≼ᵇ d) → (a ⊔ᵇ b) ≼ᵇ d := by
  refine ⟨h.join_mem ha hb, ?_, ?_⟩
  · intro x hx
    have hx' : x = a ∨ x = b := by simpa using hx
    rcases hx' with rfl | rfl
    · exact h.le_join_left ha hb
    · exact h.le_join_right ha hb
  · intro d hd hBound
    exact h.join_le ha hb hd (hBound a (by simp)) (hBound b (by simp))

/-- Meet is the greatest lower bound of the internal two-element set. -/
theorem meet_isGreatestLowerBound_pair {a b : V} (ha : a ∈ B) (hb : b ∈ B) :
    (a ⊓ᵇ b) ∈ B ∧ (∀ x ∈ ({a, b} : V), (a ⊓ᵇ b) ≼ᵇ x) ∧
      ∀ d ∈ B, (∀ x ∈ ({a, b} : V), d ≼ᵇ x) → d ≼ᵇ (a ⊓ᵇ b) := by
  refine ⟨h.meet_mem ha hb, ?_, ?_⟩
  · intro x hx
    have hx' : x = a ∨ x = b := by simpa using hx
    rcases hx' with rfl | rfl
    · exact h.meet_le_left ha hb
    · exact h.meet_le_right ha hb
  · intro d hd hBound
    exact h.le_meet ha hb hd (hBound a (by simp)) (hBound b (by simp))

end IsBooleanAlgebraOn
end LO.FirstOrder.SetTheory
