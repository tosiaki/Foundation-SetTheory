module

public import Foundation.FirstOrder.SetTheory.RegularCutAlgebra

@[expose] public section

namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

noncomputable def booleanPositive (B z : V) : V := {a ∈ B ; a ≠ z}
@[simp] theorem mem_booleanPositive {B z a : V} : a ∈ booleanPositive B z ↔ a ∈ B ∧ a ≠ z := mem_sep_iff
instance booleanPositive.definable : ℒₛₑₜ-function₂[V] booleanPositive := by
  have hd : ℒₛₑₜ-relation₃[V] (fun P B z : V ↦ ∀ a, a ∈ P ↔ a ∈ B ∧ a ≠ z) := by definability
  apply hd.of_iff
  intro v
  change v 0 = booleanPositive (v 1) (v 2) ↔ _
  simp only [mem_ext_iff, mem_booleanPositive]

namespace IsBooleanAlgebraOn
variable {B j m c z o : V} (h : IsBooleanAlgebraOn B j m c z o)
include h

theorem positive_cutPreorder : IsCutPreorderOn (booleanPositive B z) (booleanOrder B m c z) :=
  ⟨fun x hx ↦ h.order_refl (mem_booleanPositive.mp hx).1,
    fun x hx y hy t ht ↦ h.order_trans (mem_booleanPositive.mp hx).1
      (mem_booleanPositive.mp hy).1 (mem_booleanPositive.mp ht).1⟩

theorem positive_nonempty : IsNonempty (booleanPositive B z) :=
  ⟨o, mem_booleanPositive.mpr ⟨h.one_mem, h.zero_ne_one.symm⟩⟩

theorem eq_zero_of_below_complements {x a : V} (hx : x ∈ B) (ha : a ∈ B)
    (hxa : ⟨x, a⟩ₖ ∈ booleanOrder B m c z) (hxc : ⟨x, c ‘ a⟩ₖ ∈ booleanOrder B m c z) : x = z := by
  have hh := h.le_meet ha (h.compl_mem ha) hx hxa hxc
  rw [h.meet_compl ha] at hh
  exact h.order_antisymm hx h.zero_mem hh (h.zero_le hx)

theorem principal_isCut {a : V} (ha : a ∈ B) :
    IsDownwardCut (booleanPositive B z) (booleanOrder B m c z)
      (principalCut (booleanPositive B z) (booleanOrder B m c z) a) := by
  refine ⟨sep_subset, ?_⟩
  intro x hx y hy hyx
  obtain ⟨hxP, hxa⟩ := mem_principalCut.mp hx
  exact mem_principalCut.mpr ⟨hy, h.order_trans (mem_booleanPositive.mp hy).1
    (mem_booleanPositive.mp hxP).1 ha hyx hxa⟩

theorem neg_principal {a : V} (ha : a ∈ B) :
    cutNeg (booleanPositive B z) (booleanOrder B m c z)
      (principalCut (booleanPositive B z) (booleanOrder B m c z) a) =
    principalCut (booleanPositive B z) (booleanOrder B m c z) (c ‘ a) := by
  ext x
  constructor
  · intro hx
    obtain ⟨hxP, hxN⟩ := mem_cutNeg.mp hx
    have hxB := (mem_booleanPositive.mp hxP).1
    have hMeet : m ‘ ⟨x, a⟩ₖ = z := by
      by_contra hNe
      have ht := mem_booleanPositive.mpr ⟨h.meet_mem hxB ha, hNe⟩
      exact hxN _ ht (h.meet_le_left hxB ha) (mem_principalCut.mpr ⟨ht, h.meet_le_right hxB ha⟩)
    refine mem_principalCut.mpr ⟨hxP, mem_booleanOrder.mpr ⟨hxB, h.compl_mem ha, ?_⟩⟩
    unfold booleanDifference
    rw [h.compl_involutive ha]
    exact hMeet
  · intro hx
    obtain ⟨hxP, hxc⟩ := mem_principalCut.mp hx
    refine mem_cutNeg.mpr ⟨hxP, ?_⟩
    intro y hy hyx hya
    have hyB := (mem_booleanPositive.mp hy).1
    exact (mem_booleanPositive.mp hy).2 (h.eq_zero_of_below_complements hyB ha
      (mem_principalCut.mp hya).2 (h.order_trans hyB (mem_booleanPositive.mp hxP).1 (h.compl_mem ha) hyx hxc))

theorem principal_regular {a : V} (ha : a ∈ B) :
    IsRegularCut (booleanPositive B z) (booleanOrder B m c z)
      (principalCut (booleanPositive B z) (booleanOrder B m c z) a) := by
  refine ⟨h.principal_isCut ha, ?_⟩
  unfold regularizeCut
  rw [h.neg_principal ha, h.neg_principal (h.compl_mem ha), h.compl_involutive ha]

theorem principal_zero : principalCut (booleanPositive B z) (booleanOrder B m c z) z = ∅ := by
  ext x
  constructor
  · intro hx
    obtain ⟨hxP, hxz⟩ := mem_principalCut.mp hx
    obtain ⟨hxB, hxNe⟩ := mem_booleanPositive.mp hxP
    exact False.elim (hxNe (h.order_antisymm hxB h.zero_mem hxz (h.zero_le hxB)))
  · intro hx
    exact False.elim (not_mem_empty hx)

theorem principal_one : principalCut (booleanPositive B z) (booleanOrder B m c z) o = booleanPositive B z := by
  ext x
  simp only [mem_principalCut]
  exact ⟨And.left, fun hx ↦ ⟨hx, h.le_one (mem_booleanPositive.mp hx).1⟩⟩

theorem principal_meet {a b : V} (ha : a ∈ B) (hb : b ∈ B) :
    principalCut (booleanPositive B z) (booleanOrder B m c z) (m ‘ ⟨a, b⟩ₖ) =
      principalCut (booleanPositive B z) (booleanOrder B m c z) a ∩
      principalCut (booleanPositive B z) (booleanOrder B m c z) b := by
  ext x
  simp only [mem_inter_iff, mem_principalCut]
  constructor
  · rintro ⟨hx, hxm⟩
    have hxB := (mem_booleanPositive.mp hx).1
    exact ⟨⟨hx, h.order_trans hxB (h.meet_mem ha hb) ha hxm (h.meet_le_left ha hb)⟩,
      ⟨hx, h.order_trans hxB (h.meet_mem ha hb) hb hxm (h.meet_le_right ha hb)⟩⟩
  · rintro ⟨⟨hx, hxa⟩, ⟨_, hxb⟩⟩
    exact ⟨hx, h.le_meet ha hb (mem_booleanPositive.mp hx).1 hxa hxb⟩

theorem principal_subset_iff {a b : V} (ha : a ∈ B) (hb : b ∈ B) :
    principalCut (booleanPositive B z) (booleanOrder B m c z) a ⊆
      principalCut (booleanPositive B z) (booleanOrder B m c z) b ↔ ⟨a, b⟩ₖ ∈ booleanOrder B m c z := by
  constructor
  · intro hSub
    by_cases haz : a = z
    · simpa only [haz] using h.zero_le hb
    · exact (mem_principalCut.mp (hSub a (mem_principalCut.mpr
        ⟨mem_booleanPositive.mpr ⟨ha, haz⟩, h.order_refl ha⟩))).2
  · intro hab x hx
    obtain ⟨hxP, hxa⟩ := mem_principalCut.mp hx
    exact mem_principalCut.mpr ⟨hxP, h.order_trans (mem_booleanPositive.mp hxP).1 ha hb hxa hab⟩

theorem principal_injective {a b : V} (ha : a ∈ B) (hb : b ∈ B)
    (he : principalCut (booleanPositive B z) (booleanOrder B m c z) a =
      principalCut (booleanPositive B z) (booleanOrder B m c z) b) : a = b := by
  apply h.order_antisymm ha hb
  · exact (h.principal_subset_iff ha hb).mp (he ▸ subset_refl _)
  · exact (h.principal_subset_iff hb ha).mp (he.symm ▸ subset_refl _)

/-- Every nonempty cut contains a nonempty principal cut. -/
theorem cut_contains_principal {U : V}
    (hU : IsDownwardCut (booleanPositive B z) (booleanOrder B m c z) U) (hNe : IsNonempty U) :
    ∃ a ∈ B, a ≠ z ∧ IsNonempty (principalCut (booleanPositive B z) (booleanOrder B m c z) a) ∧
      principalCut (booleanPositive B z) (booleanOrder B m c z) a ⊆ U := by
  obtain ⟨a, ha⟩ := hNe
  have haP := hU.1 a ha
  obtain ⟨haB, haNe⟩ := mem_booleanPositive.mp haP
  exact ⟨a, haB, haNe, ⟨a, mem_principalCut.mpr ⟨haP, h.order_refl haB⟩⟩,
    fun x hx ↦ hU.2 a ha x (mem_principalCut.mp hx).1 (mem_principalCut.mp hx).2⟩

end IsBooleanAlgebraOn
end LO.FirstOrder.SetTheory
