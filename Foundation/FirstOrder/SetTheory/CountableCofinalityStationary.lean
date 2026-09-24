module

public import Foundation.FirstOrder.SetTheory.NormalSequencePowerClub

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

theorem cofinality_omega_eq : cofinality (ω : V) = ω := by
  have hl := isLimitOrdinal_of_isCardinal_of_ω_subset (V := V) isCardinal_ω (subset_refl _)
  exact subset_antisymm (cofinality_subset_of_isLimitOrdinal hl)
    (omega_subset_of_isLimitOrdinal (cofinality_isLimitOrdinal_of_isLimitOrdinal hl))

noncomputable def countableCofinalityBelow (μ : V) : V :=
  sep μ (fun i ↦ IsLimitOrdinal i ∧ cofinality i = ω) (by definability)

@[simp] theorem mem_countableCofinalityBelow {i μ : V} :
    i ∈ countableCofinalityBelow μ ↔ i ∈ μ ∧ IsLimitOrdinal i ∧ cofinality i = ω := mem_sep_iff

/-- Every club in a regular uncountable cardinal contains a point of
countable cofinality. No choice is needed for this statement. -/
theorem countableCofinalityBelow_stationary {μ : V}
    (hμ : IsCardinal μ) (hr : IsRegular μ) (hω : (ω : V) ∈ μ) :
    IsStationaryInOrdinal (countableCofinalityBelow μ) μ := by
  refine ⟨hμ.1, fun i hi ↦ (mem_countableCofinalityBelow.mp hi).1, ?_⟩
  intro C hC
  obtain ⟨d, hd, hiso⟩ := hC.exists_normal_enumeration hμ hr (hμ.1.transitive _ hω)
  have hl := isLimitOrdinal_of_isCardinal_of_ω_subset (V := V) isCardinal_ω (subset_refl _)
  have hv : d ‘ (ω : V) ∈ C := hiso.range_eq ▸ value_mem_range hiso.mem_function hω
  refine ⟨d ‘ (ω : V), mem_inter_iff.mpr ⟨?_, hv⟩⟩
  exact mem_countableCofinalityBelow.mpr ⟨hC.1.2.1 _ hv,
    hd.2.isLimitOrdinal_value hω hl, (hd.2.cofinality_value_eq hω hl).trans cofinality_omega_eq⟩

/-- Countable-cofinality terms of a normal cofinal sequence remain
stationary after imposing any fixed lower bound on their values. -/
theorem IsNormalOrdinalFunction.stationary_countable_cofinality_above
    {c μ κ b : V} (hc : IsNormalOrdinalFunction c μ κ)
    (hcof : IsCofinal (range c) κ) (hμ : IsCardinal μ)
    (hr : IsRegular μ) (hω : (ω : V) ∈ μ) (hb : b ∈ κ) :
    ∃ S, IsStationaryInOrdinal S μ ∧ ∀ i ∈ S,
      IsLimitOrdinal i ∧ cofinality (c ‘ i) = ω ∧ b ∈ c ‘ i := by
  obtain ⟨y, hy, hby⟩ := mem_sUnion_iff.mp (hcof.2.symm ▸ hb)
  obtain ⟨j, hjy⟩ := mem_range_iff.mp hy
  have hj := (mem_of_mem_functions hc.2.2.1.1 hjy).1
  have hbj : b ∈ c ‘ j := (value_eq_of_kpair_mem hc.2.2.1.1 hjy).symm ▸ hby
  let S := countableCofinalityBelow μ \ succ j
  have hS : IsStationaryInOrdinal S μ :=
    (countableCofinalityBelow_stationary hμ hr hω).above hμ hr hω hj
  refine ⟨S, hS, fun i hi ↦ ?_⟩
  obtain ⟨hiC, hin⟩ := mem_sdiff_iff.mp hi
  obtain ⟨hiμ, hlim, hcf⟩ := mem_countableCofinalityBelow.mp hiC
  have hji := (ordinal_not_mem_succ_iff hlim.1 (hμ.1.of_mem hj)).mp hin
  have hci := hc.2.1.of_mem (range_subset_of_mem_function hc.2.2.1.1 _
    (value_mem_range hc.2.2.1.1 hiμ))
  exact ⟨hlim, (hc.cofinality_value_eq hiμ hlim).trans hcf,
    hci.transitive _ (hc.2.2.1.2 j hj i hiμ hji) _ hbj⟩

end LO.FirstOrder.SetTheory
