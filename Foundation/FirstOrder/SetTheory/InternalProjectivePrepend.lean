module

public import Foundation.FirstOrder.SetTheory.InternalSequencePrepend

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Prepend the projection-complement stage to a witness chain. -/
theorem IsProjectiveWitnessChain.prepend {T n B s r : V}
    (hn : n ∈ (ω : V))
    (h : IsProjectiveWitnessChain (binaryProductSpace T (baireSpace : V)) n B s r) :
    ∃ s' r', IsProjectiveWitnessChain T (succ n)
      (firstProjection (Topology.space (binaryProductSpace T (baireSpace : V)) \ B)
        (Topology.space T) (Topology.space (baireSpace : V))) s' r' := by
  let A := firstProjection (Topology.space (binaryProductSpace T (baireSpace : V)) \ B)
    (Topology.space T) (Topology.space (baireSpace : V))
  obtain ⟨s', hs', hsd', hs0', hsv⟩ := exists_internalSequence_prepend hn T s
  obtain ⟨r', hr', hrd', hr0', hrv⟩ := exists_internalSequence_prepend hn A r
  rcases h with ⟨_, _, _, _, _, hs0, hr0, hTerminal, hSub, hStep⟩
  have hnOrd : IsOrdinal n := IsOrdinal.of_mem hn
  letI := hnOrd
  have hz : (∅ : V) ∈ succ n :=
    IsOrdinal.empty_mem_iff_nonempty.mpr ⟨n, mem_succ_self n⟩
  refine ⟨s', r', ω_succ_closed hn, hs', hsd', hr', hrd', hs0', hr0', ?_, ?_, ?_⟩
  · simpa only [hsv n (mem_succ_self n), hrv n (mem_succ_self n)] using hTerminal
  · intro i hi
    rcases internalFiniteIndex_cases hn hi with rfl | ⟨j, hj, rfl⟩
    · rw [hs0', hr0']
      exact fun x hx ↦ (mem_firstProjection.mp hx).1
    · rw [hsv j hj, hrv j hj]
      exact hSub j hj
  · intro i hi
    have hi' : i ∈ succ (succ n) := mem_succ_iff.mpr (Or.inr hi)
    rcases internalFiniteIndex_cases hn hi' with rfl | ⟨j, hj, rfl⟩
    · rw [hsv ∅ hz, hrv ∅ hz, hs0', hr0', hs0, hr0]
      exact ⟨rfl, rfl⟩
    · have hjn : j ∈ n := by
        rcases mem_succ_iff.mp hi with he | hmem
        · exact he ▸ mem_succ_self j
        · exact hnOrd.transitive _ hmem _ (mem_succ_self j)
      rw [hsv j hj, hrv j hj, hsv (succ j) hi, hrv (succ j) hi]
      exact hStep j hjn

theorem projectionFamily_subset_internalProjectiveSigma_succ {T n : V}
    (hn : n ∈ (ω : V)) :
    projectionFamily (Topology.space T) (Topology.space (baireSpace : V))
      (internalProjectivePi (binaryProductSpace T (baireSpace : V)) n) ⊆
        internalProjectiveSigma T (succ n) := by
  intro A hA
  obtain ⟨hAX, C, hC, hProjection⟩ := mem_projectionFamily.mp hA
  obtain ⟨hCSub, hComplement⟩ := mem_internalProjectivePi.mp hC
  obtain ⟨_, s, r, hChain⟩ := mem_internalProjectiveSigma.mp hComplement
  obtain ⟨s', r', hPrepend⟩ := hChain.prepend hn
  have he : firstProjection
      (Topology.space (binaryProductSpace T (baireSpace : V)) \
        (Topology.space (binaryProductSpace T (baireSpace : V)) \ C))
      (Topology.space T) (Topology.space (baireSpace : V)) = A := by
    rw [relativeComplement_involutive hCSub, hProjection]
  rw [he] at hPrepend
  exact mem_internalProjectiveSigma.mpr ⟨hAX, s', r', hPrepend⟩

/-- The internal successor equation holds at every natural number of the model. -/
theorem internalProjectiveSigma_succ {T n : V} (hn : n ∈ (ω : V)) :
    internalProjectiveSigma T (succ n) =
      projectionFamily (Topology.space T) (Topology.space (baireSpace : V))
        (internalProjectivePi (binaryProductSpace T (baireSpace : V)) n) :=
  subset_antisymm (internalProjectiveSigma_succ_subset hn)
    (projectionFamily_subset_internalProjectiveSigma_succ hn)

/-- Standard numerals inside the set-theoretic model. -/
noncomputable def projectiveStandardIndex : ℕ → V
  | 0 => ∅
  | n + 1 => succ (projectiveStandardIndex n)

theorem projectiveStandardIndex_mem_omega (n : ℕ) :
    projectiveStandardIndex n ∈ (ω : V) := by
  induction n with
  | zero => exact zero_mem_ω
  | succ n ih => exact ω_succ_closed ih

/-- Agreement covers every external finite level, without claiming that
every internal natural number is a standard numeral. -/
theorem internalProjectiveSigma_standard (n : ℕ) (T : V) :
    internalProjectiveSigma T (projectiveStandardIndex n) = projectiveSigma n T := by
  induction n generalizing T with
  | zero => exact internalProjectiveSigma_zero_eq_external T
  | succ n ih =>
    rw [projectiveStandardIndex, internalProjectiveSigma_succ (projectiveStandardIndex_mem_omega n),
      projectiveSigma_succ]
    unfold internalProjectivePi projectivePi
    rw [ih]

theorem internalProjectivePi_standard (n : ℕ) (T : V) :
    internalProjectivePi T (projectiveStandardIndex n) = projectivePi n T := by
  unfold internalProjectivePi projectivePi
  rw [internalProjectiveSigma_standard]

end LO.FirstOrder.SetTheory
