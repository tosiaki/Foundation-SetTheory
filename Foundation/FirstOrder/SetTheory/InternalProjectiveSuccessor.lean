module

public import Foundation.FirstOrder.SetTheory.InternalProjectiveEquations

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

private theorem exists_shifted_graph (D f : V) :
    ∃ g, IsFunction g ∧ domain g = D ∧ ∀ i ∈ D, g ‘ i = f ‘ (succ i) := by
  obtain ⟨g, hg, hd, hv⟩ := replacement_graph_exists_on_of_definableRelation
    D (fun i y ↦ y = f ‘ (succ i)) (by definability)
    (fun i _ ↦ ⟨_, rfl, fun y hy ↦ hy⟩)
  letI : IsFunction g := hg
  exact ⟨g, hg, hd, fun i hi ↦ value_eq_of_kpair_mem
    (IsFunction.mem_function g) ((hv i hi _).mpr rfl)⟩

private theorem successor_mem_successor {i n : V}
    (hi : IsOrdinal i) (hn : IsOrdinal n) (h : i ∈ n) : succ i ∈ succ n := by
  letI := hi
  letI := hn
  exact mem_succ_iff.mpr (IsOrdinal.subset_iff.mp (IsOrdinal.succ_subset_of_mem h))

/-- Dropping the first stage of a witness chain lowers its depth by one
and replaces the ambient space by its product with Baire space. -/
theorem IsProjectiveWitnessChain.tail {T n A s r : V}
    (hn : n ∈ (ω : V)) (h : IsProjectiveWitnessChain T (succ n) A s r) :
    ∃ s' r', IsProjectiveWitnessChain (binaryProductSpace T (baireSpace : V))
      n (r ‘ (succ ∅)) s' r' := by
  have hnOrd : IsOrdinal n := IsOrdinal.of_mem hn
  letI := hnOrd
  have hz : (∅ : V) ∈ succ n :=
    IsOrdinal.empty_mem_iff_nonempty.mpr ⟨n, mem_succ_self n⟩
  rcases h with ⟨_, hs, hsd, hr, hrd, hs0, hr0, hTerminal, hSub, hStep⟩
  obtain ⟨s', hs', hsd', hsv⟩ := exists_shifted_graph (succ n) s
  obtain ⟨r', hr', hrd', hrv⟩ := exists_shifted_graph (succ n) r
  have hFirst : s ‘ (succ ∅) = binaryProductSpace T (baireSpace : V) := by
    simpa only [hs0] using (hStep ∅ hz).1
  refine ⟨s', r', hn, hs', hsd', hr', hrd', ?_, hrv ∅ hz, ?_, ?_, ?_⟩
  · rw [hsv ∅ hz, hFirst]
  · simpa only [hsv n (mem_succ_self n), hrv n (mem_succ_self n)] using hTerminal
  · intro i hi
    have hiOrd : IsOrdinal i := IsOrdinal.of_mem hi
    rw [hsv i hi, hrv i hi]
    exact hSub (succ i) (successor_mem_successor hiOrd inferInstance hi)
  · intro i hi
    have hiOrd : IsOrdinal i := IsOrdinal.of_mem hi
    have hiS : i ∈ succ n := mem_succ_iff.mpr (Or.inr hi)
    have hsi : succ i ∈ succ n := successor_mem_successor hiOrd hnOrd hi
    simpa only [hsv i hiS, hrv i hiS, hsv (succ i) hsi, hrv (succ i) hsi] using
      hStep (succ i) hsi

/-- The forward successor equation: every next-level set is a projection
of a preceding complementary-level set on the witness product. -/
theorem internalProjectiveSigma_succ_subset {T n : V} (hn : n ∈ (ω : V)) :
    internalProjectiveSigma T (succ n) ⊆
      projectionFamily (Topology.space T) (Topology.space (baireSpace : V))
        (internalProjectivePi (binaryProductSpace T (baireSpace : V)) n) := by
  intro A hA
  obtain ⟨hAX, s, r, hChain⟩ := mem_internalProjectiveSigma.mp hA
  obtain ⟨s', r', hTail⟩ := hChain.tail hn
  have hnOrd : IsOrdinal n := IsOrdinal.of_mem hn
  letI := hnOrd
  have hz : (∅ : V) ∈ succ n :=
    IsOrdinal.empty_mem_iff_nonempty.mpr ⟨n, mem_succ_self n⟩
  rcases hChain with ⟨_, _, _, _, _, hs0, hr0, _, hSub, hStep⟩
  have hSpace : s ‘ (succ ∅) = binaryProductSpace T (baireSpace : V) := by
    simpa only [hs0] using (hStep ∅ hz).1
  have hRSub : r ‘ (succ ∅) ⊆ Topology.space (binaryProductSpace T (baireSpace : V)) := by
    rw [← hSpace]
    exact hSub _ (successor_mem_successor (by infer_instance) inferInstance hz)
  have hRLevel : r ‘ (succ ∅) ∈
      internalProjectiveSigma (binaryProductSpace T (baireSpace : V)) n :=
    mem_internalProjectiveSigma.mpr ⟨hRSub, s', r', hTail⟩
  let X := Topology.space (binaryProductSpace T (baireSpace : V))
  refine mem_projectionFamily.mpr ⟨hAX, X \ r ‘ (succ ∅), ?_, ?_⟩
  · apply mem_internalProjectivePi.mpr
    refine ⟨fun _ hx ↦ (mem_sdiff_iff.mp hx).1, ?_⟩
    rw [relativeComplement_involutive hRSub]
    exact hRLevel
  · simpa only [X, hs0, hr0, hSpace] using (hStep ∅ hz).2.symm

end LO.FirstOrder.SetTheory
