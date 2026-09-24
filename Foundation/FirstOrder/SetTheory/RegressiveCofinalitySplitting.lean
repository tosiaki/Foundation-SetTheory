module

public import Foundation.FirstOrder.SetTheory.StationarySplitting

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A stationary set of ordinals whose cofinalities are strictly below
themselves splits into κ stationary pieces, covering the entire original set.
Press down cofinality, split the constant-cofinality core, and absorb leftovers. -/
theorem stationary_regressive_cofinality_splitting (hAC : HasChoice V) {S κ : V}
    (hκ : IsCardinal κ) (hreg : IsRegular κ) (hω : (ω : V) ∈ κ)
    (hS : IsStationaryInOrdinal S κ) (hcf : ∀ x ∈ S, cofinality x ∈ x) :
    ∃ P, IsStationaryPartitionOn P S κ := by
  obtain ⟨f, hf, hSpec⟩ := graph_exists_mem_function_of_definableFunction S κ
    cofinality (by definability)
    (fun x hx ↦ hκ.1.transitive x (hS.2.1 x hx) _ (hcf x hx))
  have hv (x : V) (hx : x ∈ S) : f ‘ x = cofinality x :=
    value_eq_of_kpair_mem hf ((hSpec x hx _).mpr rfl)
  have hReg : IsRegressiveOn f S κ := ⟨hf, fun x hx ↦ (hv x hx).symm ▸ hcf x hx⟩
  obtain ⟨μ, hμ, T, hTS, hT, hConst⟩ := pressingDown hAC hκ hreg hω hS hReg
  have hTcf : ∀ x ∈ T, cofinality x = μ :=
    fun x hx ↦ (hv x (hTS x hx)).symm.trans (hConst x hx)
  obtain ⟨F, hF⟩ := stationary_fixed_cofinality_splitting hAC hκ hreg hω hμ hT hTcf
  have hFS : F ∈ (℘ S) ^ κ := mem_function_of_mem_function_of_subset hF.1
    (fun A hA ↦ mem_power_iff.mpr (subset_trans (mem_power_iff.mp hA) hTS))
  exact stationary_partition_of_disjoint_family hκ hω hS.2.1 hFS hF.2.1 hF.2.2.1

end LO.FirstOrder.SetTheory
