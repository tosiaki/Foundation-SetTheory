module

public import Foundation.FirstOrder.SetTheory.ContinuousMapOperations
public import Foundation.FirstOrder.SetTheory.BaireSequenceCoding

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Two arbitrary Baire points can be placed in two specified rows of one
parameter. This packing is in ZF. -/
theorem baire_two_rows_surjective {b u v : V}
    (hb : Bijective b ((ω : V) ×ˢ (ω : V)) (ω : V))
    (hu : u ∈ (ω : V) ^ (ω : V)) (hv : v ∈ (ω : V) ^ (ω : V)) :
    ∃ c ∈ (ω : V) ^ (ω : V), baireRow b ∅ c = u ∧ baireRow b (succ ∅) c = v := by
  classical
  have hIf : ℒₛₑₜ-function₁[V] (fun i ↦ if i = ∅ then u else v) := by
    have hd : ℒₛₑₜ-relation[V] (fun r i ↦ (i = ∅ ∧ r = u) ∨ (i ≠ ∅ ∧ r = v)) := by definability
    apply hd.of_iff
    intro w
    change w 0 = (if w 1 = ∅ then u else v) ↔ _
    by_cases hi : w 1 = ∅ <;> simp [hi]
  obtain ⟨p, hp, hpg⟩ := graph_exists_mem_function_of_definableFunction
    (ω : V) ((ω : V) ^ (ω : V)) (fun i ↦ if i = ∅ then u else v) hIf
    (by intro i hi; dsimp only; split <;> assumption)
  obtain ⟨c, hc, hRows⟩ := baireRow_simultaneously_surjective hb hp
  refine ⟨c, hc, ?_, ?_⟩
  · rw [hRows ∅ (by simp)]
    apply value_eq_of_kpair_mem hp
    exact (hpg ∅ (by simp) u).mpr (by simp)
  · rw [hRows (succ ∅) (by simp)]
    apply value_eq_of_kpair_mem hp
    have hne : succ (∅ : V) ≠ ∅ := fun he ↦ not_mem_empty (he ▸ mem_succ_self ∅)
    exact (hpg (succ ∅) (by simp) v).mpr (by simp only [if_neg hne])

/-- If a space is a continuous Baire image, so is its binary product with
Baire space. The two coordinate maps are retained for later projection. -/
theorem IsContinuousMap.exists_baire_product_parameterization {f T : V}
    (hf : IsContinuousMap f (baireSpace : V) T) (hRange : range f = Topology.space T) :
    ∃ L M, IsContinuousMap L (baireSpace : V) T ∧
      IsContinuousMap M (baireSpace : V) baireSpace ∧
      range (binaryPairMap (Topology.space (baireSpace : V)) (Topology.space T)
        (Topology.space (baireSpace : V)) L M) =
          Topology.space T ×ˢ Topology.space (baireSpace : V) := by
  obtain ⟨b, hb, hCont, _⟩ := exists_baire_sequence_coding (V := V)
  let L := compose (baireRowMap b ∅) f
  let M := baireRowMap b (succ ∅)
  have hL : IsContinuousMap L (baireSpace : V) T := (hCont ∅ (by simp)).comp hf
  have hM : IsContinuousMap M (baireSpace : V) baireSpace := hCont (succ ∅) (by simp)
  let G := binaryPairMap (Topology.space (baireSpace : V)) (Topology.space T)
    (Topology.space (baireSpace : V)) L M
  have hG := binaryPairMap_mem hL.1 hM.1
  refine ⟨L, M, hL, hM, subset_antisymm (range_subset_of_mem_function hG) ?_⟩
  intro p hp
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod_iff.mp hp
  have hxr : x ∈ range f := by rwa [hRange]
  obtain ⟨u, hux⟩ := mem_range_iff.mp hxr
  have hu := (mem_of_mem_functions hf.1 hux).1
  have huFun : u ∈ (ω : V) ^ (ω : V) := by rwa [← baireSpace_carrier_eq]
  have hyFun : y ∈ (ω : V) ^ (ω : V) := by rwa [← baireSpace_carrier_eq]
  obtain ⟨c, hc, hc0, hc1⟩ := baire_two_rows_surjective hb huFun hyFun
  have hcS : c ∈ Topology.space (baireSpace : V) := by rwa [baireSpace_carrier_eq]
  have hLc : L ‘ c = x := by
    rw [value_compose_eq (hCont ∅ (by simp)).1 hf.1 hcS,
      baireRowMap_value hb.mem_function (by simp) hc, hc0]
    exact value_eq_of_kpair_mem hf.1 hux
  have hMc : M ‘ c = y := by
    rw [baireRowMap_value hb.mem_function (by simp) hc, hc1]
  have hGc : G ‘ c = ⟨x, y⟩ₖ := by
    rw [binaryPairMap_value hL.1 hM.1 hcS, hLc, hMc]
  rw [← hGc]
  exact value_mem_range hG hcS

end LO.FirstOrder.SetTheory
