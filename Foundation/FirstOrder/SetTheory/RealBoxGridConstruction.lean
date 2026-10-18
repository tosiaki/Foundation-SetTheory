module

public import Foundation.FirstOrder.SetTheory.FunctionSuccessorExtension
public import Foundation.FirstOrder.SetTheory.RealBoxSideLengths
public import Foundation.FirstOrder.SetTheory.RealBoxSlabPartitions

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

omit [V ⊧ₘ* 𝗭𝗙] in
/-- Append each term of a real sequence to the same coordinate tuple.
The resulting sequence of tuples is constructed internally by replacement. -/
theorem exists_realCoordinateExtensionSequence {n a t : V}
    (ha : a ∈ realCoordinateSpace n) (ht : t ∈ (reals : V) ^ (ω : V)) :
    ∃ E ∈ realCoordinateSpace (succ n) ^ (ω : V),
      ∀ i ∈ (ω : V), E ‘ i = functionAppend a n (t ‘ i) := by
  have hF : ℒₛₑₜ-function₁[V] (fun i ↦ functionAppend a n (t ‘ i)) :=
    Language.DefinableFunction₃.comp (F := functionAppend) (.const a) (.const n)
      (Language.DefinableFunction₂.comp (F := value) (.const t) (.projection 0))
  obtain ⟨E, hE, hEg⟩ := graph_exists_mem_function_of_definableFunction ω
    (realCoordinateSpace (succ n)) (fun i ↦ functionAppend a n (t ‘ i)) hF
    (fun i hi ↦ functionAppend_mem_function ha
      (range_subset_of_mem_function ht _ (value_mem_range ht hi)))
  exact ⟨E, hE, fun i hi ↦ value_eq_of_kpair_mem hE ((hEg i hi _).mpr rfl)⟩

/-- A finite increasing list of cuts extends a base box to a finite disjoint
slab partition. The construction includes the endpoint tuples, the labels,
and a partial-sum witness. Its total is the base volume times the full length
of the added coordinate. Repeated cuts and empty base boxes are allowed. -/
theorem exists_realBoxExtensionPartition {n N a b t : V}
    (hn : n ∈ (ω : V)) (hN : N ∈ (ω : V))
    (ha : a ∈ realCoordinateSpace n) (hb : b ∈ realCoordinateSpace n)
    (ht : t ∈ (reals : V) ^ (ω : V))
    (hLower : ∀ i ∈ N, realLE (t ‘ (0 : V)) (t ‘ i))
    (hIncreasing : ∀ i ∈ N, realLE (t ‘ i) (t ‘ (succ i))) :
    ∃ D ∈ realHalfOpenBoxes (succ n) ^ (ω : V),
      (∀ i ∈ (ω : V), D ‘ i = realHalfOpenBox (succ n)
        (functionAppend a n (t ‘ i)) (functionAppend b n (t ‘ (succ i)))) ∧
      IsFinite (D “ N) ∧
      ⋃ˢ (D “ N) = realHalfOpenBox (succ n)
        (functionAppend a n (t ‘ (0 : V))) (functionAppend b n (t ‘ N)) ∧
      (∀ A ∈ D “ N, ∀ B ∈ D “ N, A ≠ B → A ∩ B = ∅) ∧
      (∀ i ∈ N, ∀ j ∈ N, i ≠ j → D ‘ i ∩ D ‘ j = ∅) ∧
      ∃ s p, IsRealPartialSumSequence s p ∧
        (∀ i ∈ N, s ‘ i = realBoxVolume (succ n)
          (functionAppend a n (t ‘ i)) (functionAppend b n (t ‘ (succ i)))) ∧
        p ‘ N = realMul (realBoxVolume n a b)
          (realHalfOpenSideLength (t ‘ (0 : V)) (t ‘ N)) := by
  have htv : ∀ i ∈ (ω : V), t ‘ i ∈ (reals : V) := fun i hi ↦
    range_subset_of_mem_function ht _ (value_mem_range ht hi)
  obtain ⟨L, hL, hLv⟩ := exists_realCoordinateExtensionSequence ha ht
  obtain ⟨U, hU, hUv⟩ := exists_realCoordinateExtensionSequence hb ht
  let aa := functionAppend a n (t ‘ (0 : V))
  let bb := functionAppend b n (t ‘ N)
  have hAA : aa ∈ realCoordinateSpace (succ n) :=
    functionAppend_mem_function ha (htv 0 zero_mem_ω)
  have hBB : bb ∈ realCoordinateSpace (succ n) :=
    functionAppend_mem_function hb (htv N hN)
  have hStart : (U ‘ (0 : V)) ‘ n = aa ‘ n := by
    rw [hUv 0 zero_mem_ω]
    exact (functionAppend_value_last hb (htv 0 zero_mem_ω)).trans
      (functionAppend_value_last ha (htv 0 zero_mem_ω)).symm
  have hAt : ∀ i ∈ (ω : V), (U ‘ i) ‘ n = (L ‘ i) ‘ n := by
    intro i hi
    rw [hUv i hi, hLv i hi, functionAppend_value_last hb (htv i hi),
      functionAppend_value_last ha (htv i hi)]
  have hFixedU : ∀ i ∈ (ω : V), ∀ k ∈ succ n, k ≠ n → (U ‘ i) ‘ k = bb ‘ k := by
    intro i hi k hk hkn
    have hkn' : k ∈ n := (mem_succ_iff.mp hk).resolve_left hkn
    rw [hUv i hi]
    exact (functionAppend_value_old hb (htv i hi) hkn').trans
      (functionAppend_value_old hb (htv N hN) hkn').symm
  have hFixedL : ∀ i ∈ (ω : V), ∀ k ∈ succ n, k ≠ n → (L ‘ i) ‘ k = aa ‘ k := by
    intro i hi k hk hkn
    have hkn' : k ∈ n := (mem_succ_iff.mp hk).resolve_left hkn
    rw [hLv i hi]
    exact (functionAppend_value_old ha (htv i hi) hkn').trans
      (functionAppend_value_old ha (htv 0 zero_mem_ω) hkn').symm
  have hLow : ∀ i ∈ N, realLE (aa ‘ n) ((U ‘ i) ‘ n) := by
    intro i hi
    have hiω := IsOrdinal.ω.transitive _ hN _ hi
    change realLE ((functionAppend a n (t ‘ (0 : V))) ‘ n) ((U ‘ i) ‘ n)
    rw [hUv i hiω, functionAppend_value_last ha (htv 0 zero_mem_ω),
      functionAppend_value_last hb (htv i hiω)]
    exact hLower i hi
  have hInc : ∀ i ∈ N, realLE ((U ‘ i) ‘ n) ((U ‘ (succ i)) ‘ n) := by
    intro i hi
    have hiω := IsOrdinal.ω.transitive _ hN _ hi
    rw [hUv i hiω, hUv (succ i) (ω_succ_closed hiω),
      functionAppend_value_last hb (htv i hiω),
      functionAppend_value_last hb (htv (succ i) (ω_succ_closed hiω))]
    exact hIncreasing i hi
  obtain ⟨D, hD, hLabels, hFinite, hUnion, hDisjoint, hPositions, s, p, hs, hTerms, hTotal⟩ :=
    exists_realBoxSlabPartition (ω_succ_closed hn) hN (mem_succ_self n) hAA hU hL
      hStart hAt hFixedU hFixedL hLow hInc
  refine ⟨D, hD, ?_, hFinite, ?_, hDisjoint, hPositions, s, p, hs, ?_, ?_⟩
  · intro i hi
    rw [hLabels i hi, hLv i hi, hUv (succ i) (ω_succ_closed hi)]
  · simpa only [aa, hUv N hN] using hUnion
  · intro i hi
    have hiω := IsOrdinal.ω.transitive _ hN _ hi
    rw [hTerms i hi, hLv i hiω, hUv (succ i) (ω_succ_closed hiω)]
  · rw [hTotal, hUv N hN]
    have he := realBoxVolume_successor_of_prefix hn hAA hBB ha
      (fun k hk ↦ (functionAppend_value_old ha (htv 0 zero_mem_ω) hk).symm)
      (fun k hk ↦ (functionAppend_value_old hb (htv N hN) hk).symm)
    simpa only [aa, bb, functionAppend_value_last ha (htv 0 zero_mem_ω),
      functionAppend_value_last hb (htv N hN)] using he

end LO.FirstOrder.SetTheory
