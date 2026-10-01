module

public import Foundation.FirstOrder.SetTheory.IdealLimitLevels
public import Foundation.FirstOrder.SetTheory.ExactOrdinalRecursion
public import Foundation.FirstOrder.SetTheory.BooleanSubalgebra

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

noncomputable def idealLevelStep (s I X r : V) : V := by
  classical
  exact if domain r = 0 then {X}
    else if ∃ β, domain r = succ β then idealSplitLevel s X (r ‘ (⋃ˢ (domain r)))
    else idealLimitPieces X r (domain r) \ I

instance idealLevelStep.definable : ℒₛₑₜ-function₄[V] idealLevelStep := by
  have hd : ℒₛₑₜ-relation₅[V] (fun Y s I X r ↦
    (domain r = 0 ∧ Y = {X}) ∨
    (domain r ≠ 0 ∧ (∃ β, domain r = succ β) ∧ Y = idealSplitLevel s X (r ‘ (⋃ˢ (domain r)))) ∨
    (domain r ≠ 0 ∧ ¬ (∃ β, domain r = succ β) ∧ Y = idealLimitPieces X r (domain r) \ I)) := by definability
  apply hd.of_iff
  intro v
  change v 0 = idealLevelStep (v 1) (v 2) (v 3) (v 4) ↔ _
  unfold idealLevelStep
  split_ifs <;> simp_all

theorem idealLevelStep_mem (s I X r : V) : idealLevelStep s I X r ∈ ℘ (℘ X) := by
  apply mem_power_iff.mpr
  intro A hA
  unfold idealLevelStep at hA
  split_ifs at hA
  · exact (mem_singleton_iff.mp hA).symm ▸ mem_power_iff.mpr (subset_refl X)
  · exact mem_power_iff.mpr (mem_idealSplitLevel.mp hA).1
  · exact mem_power_iff.mpr (mem_idealLimitPieces.mp (mem_sdiff_iff.mp hA).1).1

def IsIdealLevelSystem (F s I X θ : V) : Prop :=
  IsOrdinal θ ∧ F ∈ (℘ (℘ X)) ^ θ ∧
    ∀ i ∈ θ, F ‘ i = idealLevelStep s I X (F ↾ i)

instance IsIdealLevelSystem.definable : ℒₛₑₜ-relation₅[V] IsIdealLevelSystem := by
  classical
  unfold IsIdealLevelSystem idealLevelStep
  simp only [eq_ite_iff]
  definability

theorem exists_idealLevelSystem (s I X : V) {θ : V} (hθ : IsOrdinal θ) :
    ∃ F, IsIdealLevelSystem F s I X θ := by
  obtain ⟨F, hF, hrec⟩ := exists_exact_bounded_ordinal_recursion
    (idealLevelStep s I X) (by
      classical
      have hd : ℒₛₑₜ-relation[V] (fun Y r ↦
        (domain r = 0 ∧ Y = {X}) ∨
        (domain r ≠ 0 ∧ (∃ β, domain r = succ β) ∧ Y = idealSplitLevel s X (r ‘ (⋃ˢ (domain r)))) ∨
        (domain r ≠ 0 ∧ ¬ (∃ β, domain r = succ β) ∧ Y = idealLimitPieces X r (domain r) \ I)) := by definability
      apply hd.of_iff
      intro v
      change v 0 = idealLevelStep s I X (v 1) ↔ _
      unfold idealLevelStep
      split_ifs <;> simp_all) hθ (fun _ _ r _ ↦ idealLevelStep_mem s I X r)
  exact ⟨F, hθ, hF, hrec⟩

theorem IsIdealLevelSystem.restrict_domain {F s I X θ i : V}
    (h : IsIdealLevelSystem F s I X θ) (hi : i ∈ θ) : domain (F ↾ i) = i := by
  rw [domain_restrict_eq, domain_eq_of_mem_function h.2.1]
  exact inter_eq_right_of_subset (h.1.transitive _ hi)

theorem IsIdealLevelSystem.zero {F s I X θ : V}
    (h : IsIdealLevelSystem F s I X θ) (h0 : (0 : V) ∈ θ) : F ‘ (0 : V) = {X} := by
  rw [h.2.2 0 h0]
  unfold idealLevelStep
  rw [h.restrict_domain h0]
  simp

theorem IsIdealLevelSystem.successor {F s I X θ i : V}
    (h : IsIdealLevelSystem F s I X θ) (hi : succ i ∈ θ) :
    F ‘ (succ i) = idealSplitLevel s X (F ‘ i) := by
  have his : IsOrdinal (succ i) := h.1.of_mem hi
  have hio : IsOrdinal i := his.of_mem (mem_succ_self i)
  have hn : succ i ≠ (0 : V) := fun he ↦ not_mem_empty (he ▸ mem_succ_self i)
  have hu : ⋃ˢ (succ i) = i := by
    apply mem_ext_iff.mpr
    intro x
    constructor
    · intro hx
      obtain ⟨j, hj, hxj⟩ := mem_sUnion_iff.mp hx
      rcases mem_succ_iff.mp hj with rfl | hj
      · exact hxj
      · exact hio.transitive _ hj _ hxj
    · intro hx; exact mem_sUnion_iff.mpr ⟨i, mem_succ_self i, hx⟩
  rw [h.2.2 _ hi]
  unfold idealLevelStep
  rw [h.restrict_domain hi, if_neg hn, if_pos (show ∃ β, succ i = succ β from ⟨i, rfl⟩), hu]
  rw [restrict_value_eq_on_domain h.2.1
    (restrict_mem_function_of_subset h.2.1 (h.1.transitive _ hi)) (mem_succ_self i)]

theorem IsIdealLevelSystem.limit {F s I X θ i : V}
    (h : IsIdealLevelSystem F s I X θ) (hi : i ∈ θ) (hl : IsLimitOrdinal i) :
    F ‘ i = idealLimitPieces X (F ↾ i) i \ I := by
  rw [h.2.2 i hi]
  unfold idealLevelStep
  rw [h.restrict_domain hi, if_neg hl.2.1, if_neg hl.2.2]

end LO.FirstOrder.SetTheory
