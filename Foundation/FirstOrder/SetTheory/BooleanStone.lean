module

public import Foundation.FirstOrder.SetTheory.BooleanUltrafilterExtension
public import Foundation.FirstOrder.SetTheory.BooleanHomomorphism

@[expose] public section

namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- The set of all ultrafilters of the given internal Boolean algebra. -/
noncomputable def booleanUltrafilters (B j m c z o : V) : V :=
  sep (℘ B) (fun U ↦ IsBooleanUltrafilterOn U B j m c z o)
    (by unfold IsBooleanUltrafilterOn IsBooleanFilterOn booleanOrder booleanDifference; definability)

@[simp] theorem mem_booleanUltrafilters {B j m c z o U : V} :
    U ∈ booleanUltrafilters B j m c z o ↔ IsBooleanUltrafilterOn U B j m c z o := by
  simp only [booleanUltrafilters, mem_sep_iff, mem_power_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1.1, h⟩⟩

instance booleanUltrafilters.definable : Language.DefinableFunction ℒₛₑₜ
    (fun v : Fin 6 → V ↦ booleanUltrafilters (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)) := by
  have hd : Language.Definable ℒₛₑₜ (fun v : Fin 7 → V ↦ ∀ U,
      U ∈ v 0 ↔ IsBooleanUltrafilterOn U (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)) := by
    unfold IsBooleanUltrafilterOn IsBooleanFilterOn booleanOrder booleanDifference
    definability
  apply hd.of_iff
  intro v
  change v 0 = booleanUltrafilters (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) ↔ _
  simp only [mem_ext_iff, mem_booleanUltrafilters]

/-- The Stone set of a: all ultrafilters in X containing a. -/
noncomputable def stoneSet (X a : V) : V := {U ∈ X ; a ∈ U}
@[simp] theorem mem_stoneSet {X a U : V} : U ∈ stoneSet X a ↔ U ∈ X ∧ a ∈ U := mem_sep_iff
instance stoneSet.definable : ℒₛₑₜ-function₂[V] stoneSet := by
  have hd : ℒₛₑₜ-relation₃[V] (fun A X a : V ↦ ∀ U, U ∈ A ↔ U ∈ X ∧ a ∈ U) := by definability
  apply hd.of_iff
  intro v
  change v 0 = stoneSet (v 1) (v 2) ↔ _
  simp only [mem_ext_iff, mem_stoneSet]

/-- The image family of Stone sets, formed by Separation on a power set. -/
noncomputable def stoneAlgebra (B X : V) : V := {A ∈ ℘ X ; ∃ a ∈ B, A = stoneSet X a}
@[simp] theorem mem_stoneAlgebra {B X A : V} : A ∈ stoneAlgebra B X ↔ ∃ a ∈ B, A = stoneSet X a := by
  simp only [stoneAlgebra, mem_sep_iff, mem_power_iff]
  constructor
  · exact fun h ↦ h.2
  · rintro ⟨a, ha, rfl⟩
    exact ⟨sep_subset, a, ha, rfl⟩

instance stoneAlgebra.definable : ℒₛₑₜ-function₂[V] stoneAlgebra := by
  have hd : ℒₛₑₜ-relation₃[V] (fun S B X : V ↦ ∀ A, A ∈ S ↔ ∃ a ∈ B, A = stoneSet X a) := by definability
  apply hd.of_iff
  intro v
  change v 0 = stoneAlgebra (v 1) (v 2) ↔ _
  simp only [mem_ext_iff, mem_stoneAlgebra]

namespace IsBooleanAlgebraOn
variable {B j m c z o : V} (h : IsBooleanAlgebraOn B j m c z o)
include h

theorem ultrafilter_compl_iff {U a : V} (hU : IsBooleanUltrafilterOn U B j m c z o) (ha : a ∈ B) :
    c ‘ a ∈ U ↔ a ∉ U :=
  ⟨fun hc haU ↦ h.filter_complement_not_mem hU.1 haU hc, fun hn ↦ (hU.2 a ha).resolve_left hn⟩

theorem ultrafilter_meet_iff {U a b : V} (hU : IsBooleanUltrafilterOn U B j m c z o)
    (ha : a ∈ B) (hb : b ∈ B) : m ‘ ⟨a, b⟩ₖ ∈ U ↔ a ∈ U ∧ b ∈ U :=
  ⟨fun hm ↦ ⟨hU.1.upward hm ha (h.meet_le_left ha hb), hU.1.upward hm hb (h.meet_le_right ha hb)⟩,
    fun hab ↦ hU.1.meet_mem hab.1 hab.2⟩

theorem ultrafilter_join_iff {U a b : V} (hU : IsBooleanUltrafilterOn U B j m c z o)
    (ha : a ∈ B) (hb : b ∈ B) : j ‘ ⟨a, b⟩ₖ ∈ U ↔ a ∈ U ∨ b ∈ U := by
  constructor
  · intro hj
    by_cases haU : a ∈ U
    · exact Or.inl haU
    by_cases hbU : b ∈ U
    · exact Or.inr hbU
    have hc := hU.1.meet_mem ((hU.2 a ha).resolve_left haU) ((hU.2 b hb).resolve_left hbU)
    rw [← h.deMorgan_join ha hb] at hc
    exact (h.filter_complement_not_mem hU.1 hj hc).elim
  · rintro (haU | hbU)
    · exact hU.1.upward haU (h.join_mem ha hb) (h.le_join_left ha hb)
    · exact hU.1.upward hbU (h.join_mem ha hb) (h.le_join_right ha hb)

theorem stone_zero : stoneSet (booleanUltrafilters B j m c z o) z = ∅ := by
  ext U
  simp only [mem_stoneSet, mem_booleanUltrafilters, not_mem_empty, iff_false]
  exact fun hU ↦ hU.1.1.zero_not_mem hU.2

theorem stone_one : stoneSet (booleanUltrafilters B j m c z o) o = booleanUltrafilters B j m c z o := by
  ext U
  simp only [mem_stoneSet, mem_booleanUltrafilters]
  exact ⟨fun hU ↦ hU.1, fun hU ↦ ⟨hU, hU.1.one_mem⟩⟩

theorem stone_meet {a b : V} (ha : a ∈ B) (hb : b ∈ B) :
    stoneSet (booleanUltrafilters B j m c z o) (m ‘ ⟨a, b⟩ₖ) =
      stoneSet (booleanUltrafilters B j m c z o) a ∩ stoneSet (booleanUltrafilters B j m c z o) b := by
  ext U
  simp only [mem_stoneSet, mem_inter_iff, mem_booleanUltrafilters]
  constructor
  · intro hu
    have he := (h.ultrafilter_meet_iff hu.1 ha hb).mp hu.2
    exact ⟨⟨hu.1, he.1⟩, hu.1, he.2⟩
  · intro hu
    exact ⟨hu.1.1, (h.ultrafilter_meet_iff hu.1.1 ha hb).mpr ⟨hu.1.2, hu.2.2⟩⟩

theorem stone_join {a b : V} (ha : a ∈ B) (hb : b ∈ B) :
    stoneSet (booleanUltrafilters B j m c z o) (j ‘ ⟨a, b⟩ₖ) =
      stoneSet (booleanUltrafilters B j m c z o) a ∪ stoneSet (booleanUltrafilters B j m c z o) b := by
  ext U
  simp only [mem_stoneSet, mem_union_iff, mem_booleanUltrafilters]
  constructor
  · intro hu
    exact ((h.ultrafilter_join_iff hu.1 ha hb).mp hu.2).elim
      (fun haU ↦ Or.inl ⟨hu.1, haU⟩) (fun hbU ↦ Or.inr ⟨hu.1, hbU⟩)
  · rintro (hu | hu)
    · exact ⟨hu.1, (h.ultrafilter_join_iff hu.1 ha hb).mpr (Or.inl hu.2)⟩
    · exact ⟨hu.1, (h.ultrafilter_join_iff hu.1 ha hb).mpr (Or.inr hu.2)⟩

theorem stone_compl {a : V} (ha : a ∈ B) :
    stoneSet (booleanUltrafilters B j m c z o) (c ‘ a) =
      booleanUltrafilters B j m c z o \ stoneSet (booleanUltrafilters B j m c z o) a := by
  ext U
  simp only [mem_stoneSet, mem_sdiff_iff, mem_booleanUltrafilters]
  constructor
  · intro hu
    exact ⟨hu.1, fun hv ↦ (h.ultrafilter_compl_iff hu.1 ha).mp hu.2 hv.2⟩
  · intro hu
    exact ⟨hu.1, (h.ultrafilter_compl_iff hu.1 ha).mpr (fun haU ↦ hu.2 ⟨hu.1, haU⟩)⟩

theorem stone_isAlgebraOfSubsets :
    IsAlgebraOfSubsetsOn (stoneAlgebra B (booleanUltrafilters B j m c z o)) (booleanUltrafilters B j m c z o) := by
  constructor
  · intro A hA
    obtain ⟨a, _, rfl⟩ := mem_stoneAlgebra.mp hA
    exact sep_subset
  · exact mem_stoneAlgebra.mpr ⟨z, h.zero_mem, h.stone_zero.symm⟩
  · exact mem_stoneAlgebra.mpr ⟨o, h.one_mem, h.stone_one.symm⟩
  · intro A hA D hD
    obtain ⟨a, ha, rfl⟩ := mem_stoneAlgebra.mp hA
    obtain ⟨b, hb, rfl⟩ := mem_stoneAlgebra.mp hD
    exact mem_stoneAlgebra.mpr ⟨j ‘ ⟨a, b⟩ₖ, h.join_mem ha hb, (h.stone_join ha hb).symm⟩
  · intro A hA D hD
    obtain ⟨a, ha, rfl⟩ := mem_stoneAlgebra.mp hA
    obtain ⟨b, hb, rfl⟩ := mem_stoneAlgebra.mp hD
    exact mem_stoneAlgebra.mpr ⟨m ‘ ⟨a, b⟩ₖ, h.meet_mem ha hb, (h.stone_meet ha hb).symm⟩
  · intro A hA
    obtain ⟨a, ha, rfl⟩ := mem_stoneAlgebra.mp hA
    exact mem_stoneAlgebra.mpr ⟨c ‘ a, h.compl_mem ha, (h.stone_compl ha).symm⟩

variable [V ⊧ₘ* 𝗭𝗙] [V ⊧ₘ* 𝗔𝗖]

theorem ultrafilter_separates_difference {a b : V} (ha : a ∈ B) (hb : b ∈ B)
    (hne : booleanDifference m c a b ≠ z) :
    ∃ U : V, IsBooleanUltrafilterOn U B j m c z o ∧ a ∈ U ∧ b ∉ U := by
  have hd := h.difference_mem ha hb
  obtain ⟨U, hU, hSub⟩ := h.exists_booleanUltrafilter_extension (h.principalBooleanFilter_isFilter hd hne)
  have haU : a ∈ U := hSub a (mem_principalBooleanFilter.mpr ⟨ha, h.meet_le_left ha (h.compl_mem hb)⟩)
  have hcU : c ‘ b ∈ U := hSub _ (mem_principalBooleanFilter.mpr
    ⟨h.compl_mem hb, h.meet_le_right ha (h.compl_mem hb)⟩)
  exact ⟨U, hU, haU, (h.ultrafilter_compl_iff hU hb).mp hcU⟩

theorem stoneSet_injective {a b : V} (ha : a ∈ B) (hb : b ∈ B)
    (he : stoneSet (booleanUltrafilters B j m c z o) a = stoneSet (booleanUltrafilters B j m c z o) b) : a = b := by
  have hZero : ∀ x ∈ B, ∀ y ∈ B,
      stoneSet (booleanUltrafilters B j m c z o) x = stoneSet (booleanUltrafilters B j m c z o) y →
      booleanDifference m c x y = z := by
    intro x hx y hy heq
    by_contra hn
    obtain ⟨U, hU, hxU, hyU⟩ := h.ultrafilter_separates_difference hx hy hn
    have hmem := mem_stoneSet.mpr ⟨mem_booleanUltrafilters.mpr hU, hxU⟩
    rw [heq] at hmem
    exact hyU (mem_stoneSet.mp hmem).2
  apply h.order_antisymm ha hb
  · exact mem_booleanOrder.mpr ⟨ha, hb, hZero a ha b hb he⟩
  · exact mem_booleanOrder.mpr ⟨hb, ha, hZero b hb a ha he.symm⟩

theorem booleanUltrafilters_nonempty : IsNonempty (booleanUltrafilters B j m c z o) := by
  obtain ⟨U, hU, _⟩ := h.exists_booleanUltrafilter_extension
    (h.principalBooleanFilter_isFilter h.one_mem h.zero_ne_one.symm)
  exact ⟨U, mem_booleanUltrafilters.mpr hU⟩

/-- Stone representation, with the canonical map specified pointwise and
the image operations explicitly union, intersection, and relative complement. -/
theorem stone_representation :
    let X := booleanUltrafilters B j m c z o
    let A := stoneAlgebra B X
    IsAlgebraOfSubsetsOn A X ∧ ∃ J M C f : V,
      IsBooleanAlgebraOn A J M C ∅ X ∧ IsBooleanIsomorphism f B A j m c z o J M C ∅ X ∧
      (∀ a ∈ B, f ‘ a = stoneSet X a) ∧
      (∀ s ∈ A, ∀ t ∈ A, J ‘ ⟨s, t⟩ₖ = s ∪ t) ∧
      (∀ s ∈ A, ∀ t ∈ A, M ‘ ⟨s, t⟩ₖ = s ∩ t) ∧
      (∀ s ∈ A, C ‘ s = X \ s) := by
  let X := booleanUltrafilters B j m c z o
  let A := stoneAlgebra B X
  have hA : IsAlgebraOfSubsetsOn A X := h.stone_isAlgebraOfSubsets
  obtain ⟨J, M, C, hBA, hJ, hM, hC⟩ := hA.exists_booleanAlgebra h.booleanUltrafilters_nonempty
  obtain ⟨f, hf, hGraph⟩ := graph_exists_mem_function_of_definableFunction B A (stoneSet X)
    (by definability) (fun a ha ↦ mem_stoneAlgebra.mpr ⟨a, ha, rfl⟩)
  have hv : ∀ a ∈ B, f ‘ a = stoneSet X a := fun a ha ↦ value_eq_of_kpair_mem hf ((hGraph a ha _).mpr rfl)
  have hMem : ∀ a ∈ B, stoneSet X a ∈ A := fun a ha ↦ mem_stoneAlgebra.mpr ⟨a, ha, rfl⟩
  have hHom : IsBooleanHomomorphism f B A j m c z o J M C ∅ X := by
    refine ⟨hf, ?_, ?_, ?_, ?_, ?_⟩
    · exact (hv z h.zero_mem).trans h.stone_zero
    · exact (hv o h.one_mem).trans h.stone_one
    · intro a ha b hb
      rw [hv _ (h.join_mem ha hb), hv a ha, hv b hb, hJ _ (hMem a ha) _ (hMem b hb)]
      exact h.stone_join ha hb
    · intro a ha b hb
      rw [hv _ (h.meet_mem ha hb), hv a ha, hv b hb, hM _ (hMem a ha) _ (hMem b hb)]
      exact h.stone_meet ha hb
    · intro a ha
      rw [hv _ (h.compl_mem ha), hv a ha, hC _ (hMem a ha)]
      exact h.stone_compl ha
  have hInj : Injective f := by
    intro a b t hat hbt
    have ha := (mem_of_mem_functions hf hat).1
    have hb := (mem_of_mem_functions hf hbt).1
    apply h.stoneSet_injective ha hb
    exact (hv a ha).symm.trans ((value_eq_of_kpair_mem hf hat).trans
      ((value_eq_of_kpair_mem hf hbt).symm.trans (hv b hb)))
  have hOnto : range f = A := by
    apply subset_antisymm (range_subset_of_mem_function hf)
    intro s hs
    obtain ⟨a, ha, rfl⟩ := mem_stoneAlgebra.mp hs
    rw [← hv a ha]
    exact value_mem_range hf ha
  exact ⟨hA, J, M, C, f, hBA, ⟨⟨hHom, hInj⟩, hOnto⟩, hv, hJ, hM, hC⟩

end IsBooleanAlgebraOn
end LO.FirstOrder.SetTheory
