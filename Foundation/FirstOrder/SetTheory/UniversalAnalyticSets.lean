module

public import Foundation.FirstOrder.SetTheory.UniversalProjectiveSuccessor

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A universal closed relation on the witness product yields a universal
analytic relation. The countable-basis hypothesis is explicit; no choice
principle is needed to select witnesses for individual sections. -/
theorem exists_universal_projectiveSigma_zero {T : V}
    (hT : IsTopologicalSpace T)
    (hSecond : IsSecondCountable (binaryProductSpace T (baireSpace : V))) :
    ∃ U, IsUniversalProjectiveSigma U T 0 := by
  have hProd := binaryProductSpace_isTopologicalSpace hT baireSpace_isTopologicalSpace
  obtain ⟨R, hClosed, hSections⟩ := hSecond.exists_universal_borelPi_zero hProd
  have hRClosed : IsClosed
      (binaryProductSpace (binaryProductSpace T (baireSpace : V)) (baireSpace : V)) R :=
    mem_borelPi_zero.mp hClosed
  obtain ⟨g, hg, hv⟩ := exists_continuous_witnessParameterSwap hT
    baireSpace_isTopologicalSpace baireSpace_isTopologicalSpace
  let U := universalProjection R (Topology.space T)
    (Topology.space (baireSpace : V)) (Topology.space (baireSpace : V))
  refine ⟨U, ?_, ?_⟩
  · apply mem_projectiveSigma_zero.mpr
    refine ⟨_, hg.closed_preimage hRClosed, ?_⟩
    ext q
    constructor
    · intro hq
      obtain ⟨hqX, y, hy, hqy⟩ := mem_firstProjection.mp hq
      rw [space_binaryProductSpace] at hqX
      obtain ⟨x, hx, p, hp, rfl⟩ := mem_prod_iff.mp hqX
      have hr := (mem_filterPreimage.mp hqy).2
      rw [hv x hx p hp y hy] at hr
      exact pair_mem_universalProjection.mpr ⟨hx, hp, y, hy, hr⟩
    · intro hq
      have hqXP : q ∈ Topology.space T ×ˢ Topology.space (baireSpace : V) :=
        (mem_sep_iff.mp hq).1
      obtain ⟨x, hx, p, hp, rfl⟩ := mem_prod_iff.mp hqXP
      obtain ⟨_, _, y, hy, hr⟩ := pair_mem_universalProjection.mp hq
      have hxp : ⟨x, p⟩ₖ ∈ Topology.space (binaryProductSpace T (baireSpace : V)) := by
        rw [space_binaryProductSpace]; exact kpair_mem_iff.mpr ⟨hx, hp⟩
      apply mem_firstProjection.mpr
      refine ⟨hxp, y, hy, mem_filterPreimage.mpr ⟨?_, ?_⟩⟩
      · rw [space_binaryProductSpace]; exact kpair_mem_iff.mpr ⟨hxp, hy⟩
      · rwa [hv x hx p hp y hy]
  · refine ⟨sep_subset, ?_⟩
    intro A hA
    obtain ⟨C, hC, he⟩ := mem_projectiveSigma_zero.mp hA
    obtain ⟨p, hp, hCp⟩ := hSections C (mem_borelPi_zero.mpr hC)
    refine ⟨p, hp, ?_⟩
    rw [relationSection_universalProjection hp]
    simpa only [space_binaryProductSpace] using congrArg
      (fun D ↦ firstProjection D (Topology.space T)
        (Topology.space (baireSpace : V))) hCp |>.trans he

/-- Iterated witness products. -/
noncomputable def baireProductTower : ℕ → V → V
  | 0, T => T
  | n + 1, T => baireProductTower n (binaryProductSpace T (baireSpace : V))

/-- Universality at every finite projective level, with the countable-basis
hypotheses on the iterated witness products kept explicit. -/
theorem exists_universal_projectiveSigma (n : ℕ) {T : V}
    (hT : IsTopologicalSpace T)
    (hSecond : ∀ m : ℕ, IsSecondCountable (baireProductTower (m + 1) T)) :
    ∃ U, IsUniversalProjectiveSigma U T n := by
  induction n generalizing T with
  | zero =>
    exact exists_universal_projectiveSigma_zero hT (hSecond 0)
  | succ n ih =>
    have hProd := binaryProductSpace_isTopologicalSpace hT baireSpace_isTopologicalSpace
    obtain ⟨R, hR⟩ := ih hProd (fun m ↦ hSecond (m + 1))
    exact ⟨_, hR.complement.project hT⟩

theorem exists_universal_projectivePi (n : ℕ) {T : V}
    (hT : IsTopologicalSpace T)
    (hSecond : ∀ m : ℕ, IsSecondCountable (baireProductTower (m + 1) T)) :
    ∃ U, IsUniversalProjectivePi U T n := by
  obtain ⟨R, hR⟩ := exists_universal_projectiveSigma n hT hSecond
  exact ⟨_, hR.complement⟩

end LO.FirstOrder.SetTheory
