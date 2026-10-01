module

public import Foundation.FirstOrder.SetTheory.IdealLevelInvariants
public import Foundation.FirstOrder.SetTheory.IdealDescendingChains

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

theorem IsPositiveDisjointFamily.eq_of_common_point {I X L A B x : V}
    (h : IsPositiveDisjointFamily I X L) (hA : A ∈ L) (hB : B ∈ L)
    (hxA : x ∈ A) (hxB : x ∈ B) : A = B := by
  by_contra hn
  exact not_mem_empty ((h.2.2 A hA B hB hn) ▸ mem_inter_iff.mpr ⟨hxA, hxB⟩)

/-- A point surviving a limit-length level system forces that length to be countable. -/
theorem IsIdealLevelSystem.survival_length_countable {F s I X θ x : V}
    (h : IsIdealLevelSystem F s I X θ) (hs : IsIdealSplitSelector s I X)
    (hI : IsIdealOn I X) (hcc : HasCountableDisjointPositiveSets I X)
    (hθ : IsLimitOrdinal θ) (hx : x ∈ X)
    (hsurv : ∀ i ∈ θ, ∃ A ∈ F ‘ i, x ∈ A) : θ ≤# (ω : V) := by
  obtain ⟨A, hA, hxA⟩ := mem_sUnion_iff.mp
    ((mem_union_idealLimitPieces (h.level hs hI)).mpr ⟨hx, hsurv⟩)
  obtain ⟨_, b, hb, hbl, rfl⟩ := mem_idealLimitPieces.mp hA
  have hxb (i : V) (hi : i ∈ θ) : x ∈ b ‘ i :=
    (mem_intersectionWithin.mp hxA).2 _ (value_mem_range hb hi)
  apply hcc.decreasing_length_countable hI hθ hb
  · intro i hi j hj hij
    letI := hθ.1.of_mem hi
    letI := hθ.1.of_mem hj
    rcases IsOrdinal.subset_iff.mp hij with rfl | hij
    · exact subset_refl _
    · obtain ⟨B, hB, hsub⟩ := h.refines hs hI j hj i hij _ (hbl j hj)
      have he := (h.level hs hI i hi).eq_of_common_point hB (hbl i hi)
        (hsub x (hxb j hj)) (hxb i hi)
      exact he ▸ hsub
  · intro i hi
    have hsi := hθ.succ_mem hi
    have hchild := hbl (succ i) hsi
    rw [h.successor hsi] at hchild
    obtain ⟨_, D, hD, hc⟩ := mem_idealSplitLevel.mp hchild
    have hd := hs.child_spec (h.level hs hI i hi) hD
    have hxD : x ∈ D := by
      rcases hc with he | he
      · exact hd.1 x (he ▸ hxb (succ i) hsi)
      · exact (mem_sdiff_iff.mp (he ▸ hxb (succ i) hsi)).1
    have heD := (h.level hs hI i hi).eq_of_common_point hD (hbl i hi) hxD (hxb i hi)
    rw [← heD]
    rcases hc with he | he
    · rw [he]; exact hd.2.2
    · rw [he]
      have heq : D \ (D \ s ‘ D) = s ‘ D := by
        apply mem_ext_iff.mpr
        intro y
        simp only [mem_sdiff_iff]
        constructor
        · intro hy
          by_contra hn
          exact hy.2 ⟨hy.1, hn⟩
        · intro hy
          exact ⟨hd.1 y hy, fun hn ↦ hn.2 hy⟩
      rw [heq]
      exact hd.2.1

theorem IsIdealLevelSystem.exists_missing_level {F s I X θ x : V}
    (h : IsIdealLevelSystem F s I X θ) (hs : IsIdealSplitSelector s I X)
    (hI : IsIdealOn I X) (hcc : HasCountableDisjointPositiveSets I X)
    (hθ : IsLimitOrdinal θ) (hu : ¬ θ ≤# (ω : V)) (hx : x ∈ X) :
    ∃ i ∈ θ, ¬ ∃ A ∈ F ‘ i, x ∈ A := by
  classical
  by_contra hn
  push_neg at hn
  exact hu (h.survival_length_countable hs hI hcc hθ hx hn)

end LO.FirstOrder.SetTheory
