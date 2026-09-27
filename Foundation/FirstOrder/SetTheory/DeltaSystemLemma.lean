module

public import Foundation.FirstOrder.SetTheory.DeltaSystemDisjoint
public import Foundation.FirstOrder.SetTheory.DeltaSystemDeletion

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- The fixed finite-size induction for the uncountable delta-system lemma. -/
theorem exists_uncountable_deltaSystem_fixedSize (hAC : HasChoice V) {n : V}
    (hn : n ∈ (ω : V)) :
    ∀ A : V, (∀ a ∈ A, a ≋ n) → ¬ A ≤# (ω : V) →
      ∃ H r, H ⊆ A ∧ ¬ H ≤# (ω : V) ∧ IsDeltaSystem H r := by
  have hall : ∀ n ∈ (ω : V), ∀ A : V, (∀ a ∈ A, a ≋ n) → ¬ A ≤# (ω : V) →
      ∃ H r, H ⊆ A ∧ ¬ H ≤# (ω : V) ∧ IsDeltaSystem H r := by
    apply naturalNumber_induction
      (P := fun n ↦ ∀ A : V, (∀ a ∈ A, a ≋ n) → ¬ A ≤# (ω : V) →
        ∃ H r, H ⊆ A ∧ ¬ H ≤# (ω : V) ∧ IsDeltaSystem H r) (by definability)
    · intro A hSize hUn
      have hsub : A ⊆ ({∅} : V) := by
        intro a ha
        apply mem_singleton_iff.mpr
        apply subset_empty_iff_eq_empty.mp
        intro x hx
        obtain ⟨f, hf, _⟩ := (hSize a ha).le
        obtain ⟨y, hy, _⟩ := exists_of_mem_function hf x hx
        exact (not_mem_empty (by simpa only [zero_def] using hy)).elim
      exact (hUn ((cardLE_of_subset hsub).trans
        ((IsFinite.singleton _).cardLE_of_omega_subset (subset_refl _)))).elim
    · intro n hn ih A hSize hUn
      by_cases hRich : ∃ x, ¬ pointFamily A x ≤# (ω : V)
      · obtain ⟨x, hxUn⟩ := hRich
        let B := pointFamily A x
        have hBA : B ⊆ A := fun a ha ↦ (mem_pointFamily.mp ha).1
        have hx : ∀ a ∈ B, x ∈ a := fun a ha ↦ (mem_pointFamily.mp ha).2
        have hDUn : ¬ deletedPointFamily B x ≤# (ω : V) :=
          fun hh ↦ hxUn ((deletedPointFamily_cardEQ hx).ge.trans hh)
        have hDSize : ∀ b ∈ deletedPointFamily B x, b ≋ n := by
          intro b hb
          obtain ⟨a, ha, rfl⟩ := mem_deletedPointFamily.mp hb
          exact sdiff_singleton_cardEQ_of_finite_succ hn (hSize a (hBA a ha)) (hx a ha)
        obtain ⟨K, r, hK, hKUn, hDelta⟩ := ih (deletedPointFamily B x) hDSize hDUn
        obtain ⟨H, hH, hHUn, hDeltaH⟩ := lift_deleted_deltaSystem hx hK hKUn hDelta
        exact ⟨H, insert x r, subset_trans hH hBA, hHUn, hDeltaH⟩
      · have hPoints : ∀ x, pointFamily A x ≤# (ω : V) := by
          simpa only [not_exists, not_not] using hRich
        obtain ⟨H, hH, hHUn, hDelta⟩ := exists_uncountable_disjoint_subfamily hAC hUn
          (fun a ha ↦ ⟨succ n, ω_succ_closed hn, hSize a ha⟩) hPoints
        exact ⟨H, ∅, hH, hHUn, hDelta⟩
  exact hall n hn

/-- Every uncountable family of finite sets has an uncountable delta subsystem,
under explicit object-level choice. -/
theorem exists_uncountable_deltaSystem (hAC : HasChoice V) {A : V}
    (hFin : ∀ a ∈ A, IsFinite a) (hUn : ¬ A ≤# (ω : V)) :
    ∃ H r, H ⊆ A ∧ ¬ H ≤# (ω : V) ∧ IsDeltaSystem H r := by
  obtain ⟨n, hn, hSlice⟩ := exists_uncountable_finiteSizeSlice hAC hUn hFin
  obtain ⟨H, r, hH, hHUn, hDelta⟩ := exists_uncountable_deltaSystem_fixedSize hAC hn
    (finiteSizeSlice A n) (fun a ha ↦ (mem_finiteSizeSlice.mp ha).2) hSlice
  exact ⟨H, r, subset_trans hH (fun a ha ↦ (mem_finiteSizeSlice.mp ha).1), hHUn, hDelta⟩

end LO.FirstOrder.SetTheory
