module

public import Foundation.FirstOrder.SetTheory.RationalLevelSystems

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

theorem empty_boundedRationalLevel : IsBoundedRationalLevel ({∅} : V) ∅ := by
  refine ⟨(IsFinite.singleton _).cardLE_of_omega_subset (subset_refl _),
    ⟨∅, mem_singleton_iff.mpr rfl⟩, ?_⟩
  intro f hf
  have he := mem_singleton_iff.mp hf
  subst f
  exact ⟨empty_increasingRationalSequence, rationalOfNat 0,
    empty_hasRationalHeadroom (rationalOfNat_mem_rationals zero_mem_ω)⟩

theorem IsBoundedRationalLevel.successor {A α : V} (h : IsBoundedRationalLevel A α) :
    IsBoundedRationalLevel (rationalSuccessorLevel A α) (succ α) := by
  refine ⟨rationalSuccessorLevel_countable (fun f hf ↦ (h.2.2 f hf).1.2.1) h.1, ?_, ?_⟩
  · obtain ⟨f, hf⟩ := h.2.1
    obtain ⟨q, hq⟩ := (h.2.2 f hf).2
    obtain ⟨g, hg, _⟩ := rationalSuccessorLevel_extends hf (h.2.2 f hf).1 hq
    exact ⟨g, hg⟩
  · intro g hg
    refine ⟨rationalSuccessorLevel_increasing (fun f hf ↦ (h.2.2 f hf).1) hg, ?_⟩
    obtain ⟨_, f, hf, s, hs, hfs, rfl⟩ := mem_rationalSuccessorLevel.mp hg
    obtain ⟨n, hn, hsn⟩ := exists_nat_gt_rational hs
    obtain ⟨m, hm, hnm⟩ := exists_nat_gt_rational (rationalOfNat_mem_rationals hn)
    exact ⟨rationalOfNat m, rationalOfNat_mem_rationals hm, rationalOfNat n,
      (hfs.mono hsn).append hsn, hnm⟩

/-- The successor construction has the same interface as the limit construction. -/
theorem IsRationalLevelSystem.exists_successor_level {F α : V}
    (h : IsRationalLevelSystem F (succ α)) :
    ∃ A, IsBoundedRationalLevel A (succ α) ∧
      (∀ f ∈ A, ∀ β ∈ succ α, (f ↾ β) ∈ F ‘ β) ∧
      ∀ β ∈ succ α, ∀ f ∈ F ‘ β, ∀ q, HasRationalHeadroom f q →
        ∃ g ∈ A, f ⊆ g ∧ HasRationalHeadroom g q := by
  have hα := mem_succ_self α
  have hL := h.level hα
  refine ⟨rationalSuccessorLevel (F ‘ α) α, hL.successor, ?_, ?_⟩
  · intro f hf β hβ
    have hfα := rationalSuccessorLevel_restrict (fun f hf ↦ (hL.2.2 f hf).1) hf
    rcases mem_succ_iff.mp hβ with rfl | hβα
    · exact hfα
    · have hh := h.2.2.2.2.1 α hα β hβα (f ↾ α) hfα
      have hsub : β ⊆ α := (h.1.of_mem hα).transitive _ hβα
      simpa only [restrict_restrict_of_subset hsub] using hh
  · intro β hβ f hf q hq
    rcases mem_succ_iff.mp hβ with rfl | hβα
    · exact rationalSuccessorLevel_extends hf (hL.2.2 f hf).1 hq
    · obtain ⟨g, hg, hfg, hgq⟩ := h.2.2.2.2.2 α hα β hβα f hf q hq
      obtain ⟨u, hu, hgu, huq⟩ := rationalSuccessorLevel_extends hg (hL.2.2 g hg).1 hgq
      exact ⟨u, hu, subset_trans hfg hgu, huq⟩

/-- Every countable partial system has a next level; this includes the empty system. -/
theorem IsRationalLevelSystem.exists_next_level {F θ : V} (h : IsRationalLevelSystem F θ)
    (hAC : HasChoice V) (hc : θ ≤# (ω : V)) :
    ∃ A, IsBoundedRationalLevel A θ ∧
      (∀ f ∈ A, ∀ β ∈ θ, (f ↾ β) ∈ F ‘ β) ∧
      ∀ α ∈ θ, ∀ f ∈ F ‘ α, ∀ q, HasRationalHeadroom f q →
        ∃ g ∈ A, f ⊆ g ∧ HasRationalHeadroom g q := by
  by_cases hz : θ = 0
  · subst θ
    exact ⟨{∅}, empty_boundedRationalLevel, by simp [zero_def], by simp [zero_def]⟩
  · by_cases hs : ∃ α, θ = succ α
    · obtain ⟨α, rfl⟩ := hs
      exact h.exists_successor_level
    · exact h.exists_limit_level hAC ⟨h.1, hz, hs⟩ hc

end LO.FirstOrder.SetTheory
