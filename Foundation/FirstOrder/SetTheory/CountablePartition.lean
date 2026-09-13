module

public import Foundation.FirstOrder.SetTheory.PartitionFilter
public import Foundation.FirstOrder.SetTheory.IndependentFamilyTransport

@[expose] public section

namespace LO.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

theorem IsPartitionOn.pullback {P X Y f : V} (hP : IsPartitionOn P Y) (hf : Bijective f X Y) :
    IsPartitionOn (pullbackFamily f X P) X := by
  refine ⟨?_, ?_, ?_⟩
  · intro A hA
    obtain ⟨B, hB, rfl⟩ := mem_pullbackFamily.mp hA
    refine ⟨sep_subset, ?_⟩
    obtain ⟨y, hy⟩ := (hP.1 B hB).2
    obtain ⟨x, hxy⟩ := mem_range_iff.mp (hf.range_eq.symm ▸ (hP.1 B hB).1 y hy)
    exact ⟨x, mem_setPullback.mpr ⟨(mem_of_mem_functions hf.mem_function hxy).1,
      (value_eq_of_kpair_mem hf.mem_function hxy).symm ▸ hy⟩⟩
  · ext x
    constructor
    · intro hx
      obtain ⟨A, hA, hxA⟩ := mem_sUnion_iff.mp hx
      obtain ⟨B, _, rfl⟩ := mem_pullbackFamily.mp hA
      exact (mem_setPullback.mp hxA).1
    · intro hx
      have hvY : f ‘ x ∈ Y := hf.range_eq ▸ SetTheory.value_mem_range hf.mem_function hx
      obtain ⟨B, hB, hvB⟩ := mem_sUnion_iff.mp (hP.2.1.symm ▸ hvY)
      exact mem_sUnion_iff.mpr ⟨setPullback f X B, mem_pullbackFamily.mpr ⟨B, hB, rfl⟩,
        mem_setPullback.mpr ⟨hx, hvB⟩⟩
  · intro A hA B hB hAB
    obtain ⟨C, hC, rfl⟩ := mem_pullbackFamily.mp hA
    obtain ⟨D, hD, rfl⟩ := mem_pullbackFamily.mp hB
    have hCD : C ≠ D := fun h ↦ hAB (congrArg (setPullback f X) h)
    apply subset_empty_iff_eq_empty.mp
    intro x hx
    obtain ⟨hxC, hxD⟩ := mem_inter_iff.mp hx
    have hm : f ‘ x ∈ C ∩ D := mem_inter_iff.mpr
      ⟨(mem_setPullback.mp hxC).2, (mem_setPullback.mp hxD).2⟩
    exact (not_mem_empty (hP.2.2 C hC D hD hCD ▸ hm)).elim

variable [V ⊧ₘ* 𝗭𝗙]

/-- A concrete countable partition into infinite pieces, obtained by
transporting the columns of ω × ω along a bijection. No AC is used. -/
theorem exists_omegaPartition_infinite_pieces :
    ∃ P : V, IsOmegaPartition P ∧ ∀ B ∈ P, B ≋ (ω : V) := by
  let W : V := ω
  let C : V := {B ∈ ℘ (W ×ˢ W) ; ∃ n ∈ W, B = W ×ˢ ({n} : V)}
  have hCmem : ∀ B : V, B ∈ C ↔ ∃ n ∈ W, B = W ×ˢ ({n} : V) := by
    intro B
    simp only [C, mem_sep_iff, mem_power_iff]
    constructor
    · exact And.right
    · rintro ⟨n, hn, rfl⟩
      exact ⟨prod_subset_prod_of_subset (subset_refl _) (by
        intro m hm; exact (mem_singleton_iff.mp hm) ▸ hn), n, hn, rfl⟩
  have hC : IsPartitionOn C (W ×ˢ W) := by
    refine ⟨?_, ?_, ?_⟩
    · intro B hB
      obtain ⟨n, hn, rfl⟩ := (hCmem B).mp hB
      exact ⟨prod_subset_prod_of_subset (subset_refl _) (by
        intro m hm; exact (mem_singleton_iff.mp hm) ▸ hn),
        ⟨⟨0, n⟩ₖ, kpair_mem_iff.mpr ⟨zero_mem_ω, by simp⟩⟩⟩
    · ext p
      constructor
      · intro hp
        obtain ⟨B, hB, hpB⟩ := mem_sUnion_iff.mp hp
        exact mem_power_iff.mp (mem_sep_iff.mp hB).1 p hpB
      · intro hp
        obtain ⟨m, hm, n, hn, rfl⟩ := mem_prod_iff.mp hp
        exact mem_sUnion_iff.mpr ⟨W ×ˢ ({n} : V), (hCmem _).mpr ⟨n, hn, rfl⟩,
          kpair_mem_iff.mpr ⟨hm, by simp⟩⟩
    · intro B hB D hD hBD
      obtain ⟨n, hn, rfl⟩ := (hCmem B).mp hB
      obtain ⟨m, hm, rfl⟩ := (hCmem D).mp hD
      apply subset_empty_iff_eq_empty.mp
      intro p hp
      obtain ⟨hpN, hpM⟩ := mem_inter_iff.mp hp
      obtain ⟨a, _, b, hb, rfl⟩ := mem_prod_iff.mp hpN
      have hbN := mem_singleton_iff.mp hb
      have hbM := mem_singleton_iff.mp (kpair_mem_iff.mp hpM).2
      exact (hBD (congrArg (fun k ↦ W ×ˢ ({k} : V)) (hbN.symm.trans hbM))).elim
  have hCard : C ≋ W := by
    obtain ⟨g, hg, hGraph⟩ := graph_exists_mem_function_of_definableFunction W C
      (fun n ↦ W ×ˢ ({n} : V)) (by definability) (fun n hn ↦ (hCmem _).mpr ⟨n, hn, rfl⟩)
    have hInj : Injective g := by
      intro n m B hn hm
      have hnW := (mem_of_mem_functions hg hn).1
      have hmW := (mem_of_mem_functions hg hm).1
      have he := ((hGraph n hnW B).mp hn).symm.trans ((hGraph m hmW B).mp hm)
      have hp : ⟨(0 : V), n⟩ₖ ∈ W ×ˢ ({m} : V) := he ▸ kpair_mem_iff.mpr ⟨zero_mem_ω, by simp⟩
      exact mem_singleton_iff.mp (kpair_mem_iff.mp hp).2
    have hRange : range g = C := by
      apply subset_antisymm (range_subset_of_mem_function hg)
      intro B hB
      obtain ⟨n, hn, rfl⟩ := (hCmem B).mp hB
      exact mem_range_of_kpair_mem ((hGraph n hn _).mpr rfl)
    exact (CardEQ.of_bijective ⟨hg, hInj, hRange⟩).symm
  obtain ⟨f, hf⟩ := (prod_cardEQ_self_of_isCardinal_of_ω_subset
    (V := V) isCardinal_ω (subset_refl _)).symm.exists_bijective
  refine ⟨pullbackFamily f W C, ⟨hC.pullback hf,
    (pullbackFamily_cardEQ hf (fun B hB ↦ (hC.1 B hB).1)).trans hCard⟩, ?_⟩
  intro B hB
  obtain ⟨D, hD, rfl⟩ := mem_pullbackFamily.mp hB
  have hDsub := (hC.1 D hD).1
  obtain ⟨n, hn, rfl⟩ := (hCmem D).mp hD
  exact (setPullback_cardEQ hf hDsub).trans (CardEQ.tagProd (X := W) (i := n)).symm

theorem exists_nonprincipal_ultrafilter_not_pPoint [V ⊧ₘ* 𝗔𝗖] :
    ∃ U : V, IsUltrafilterOn U ω ∧ ¬ IsPrincipalFilterOn U ω ∧ ¬ IsPPoint U := by
  obtain ⟨P, hP, hBlocks⟩ := exists_omegaPartition_infinite_pieces (V := V)
  exact exists_nonprincipal_ultrafilter_not_pPoint_of_partition hP hBlocks

end LO.FirstOrder.SetTheory
