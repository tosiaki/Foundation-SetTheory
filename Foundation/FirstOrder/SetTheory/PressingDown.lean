module

public import Foundation.FirstOrder.SetTheory.NonstationaryDiagonal

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- An internally coded function on S whose value at every point is strictly
below that point. In particular, zero cannot belong to S. -/
def IsRegressiveOn (f S κ : V) : Prop :=
  f ∈ κ ^ S ∧ ∀ x ∈ S, f ‘ x ∈ x

instance IsRegressiveOn.definable : ℒₛₑₜ-relation₃[V] IsRegressiveOn := by
  unfold IsRegressiveOn
  definability

noncomputable def functionLevelSet (f S β : V) : V :=
  sep S (fun x ↦ f ‘ x = β) (by definability)

@[simp] theorem mem_functionLevelSet {f S β x : V} :
    x ∈ functionLevelSet f S β ↔ x ∈ S ∧ f ‘ x = β := mem_sep_iff

instance functionLevelSet.definable : ℒₛₑₜ-function₃[V] functionLevelSet := by
  have hd : ℒₛₑₜ-relation₄[V] (fun A f S β ↦ ∀ x, x ∈ A ↔ x ∈ S ∧ f ‘ x = β) := by definability
  apply hd.of_iff
  intro v
  change v 0 = functionLevelSet (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff, mem_functionLevelSet]

theorem IsRegressiveOn.zero_not_mem {f S κ : V} (hf : IsRegressiveOn f S κ) : (0 : V) ∉ S := by
  intro h0
  have hh := hf.2 0 h0
  simpa [zero_def] using hh

variable [V ⊧ₘ* 𝗭𝗙]

/-- Fodor's pressing-down lemma. AC enters through closure of the
nonstationary ideal under κ-indexed diagonal unions. -/
theorem pressingDown_stationary_level (hAC : HasChoice V) {f S κ : V}
    (hκ : IsCardinal κ) (hreg : IsRegular κ) (hω : (ω : V) ∈ κ)
    (hS : IsStationaryInOrdinal S κ) (hf : IsRegressiveOn f S κ) :
    ∃ β ∈ κ, IsStationaryInOrdinal (functionLevelSet f S β) κ := by
  by_contra hn
  push_neg at hn
  have hLevel (β : V) : functionLevelSet f S β ⊆ κ :=
    fun x hx ↦ hS.2.1 x (mem_functionLevelSet.mp hx).1
  have hNS (β : V) (hβ : β ∈ κ) : functionLevelSet f S β ∈ nonstationaryIdeal κ :=
    (nonstationary_iff_not_stationary hκ.1 (hLevel β)).mpr (hn β hβ)
  obtain ⟨D, hD, hSpec⟩ := graph_exists_mem_function_of_definableFunction κ (℘ κ)
    (functionLevelSet f S) (by definability) (fun β _ ↦ mem_power_iff.mpr (hLevel β))
  have hv (β : V) (hβ : β ∈ κ) : D ‘ β = functionLevelSet f S β :=
    value_eq_of_kpair_mem hD ((hSpec β hβ _).mpr rfl)
  have hDiag := diagonalUnion_nonstationary hAC hκ hreg hω
    (fun β hβ ↦ (hv β hβ).symm ▸ hNS β hβ)
  have hSub : S ⊆ diagonalUnion D κ := by
    intro x hx
    have hfx : f ‘ x ∈ κ := hκ.1.transitive x (hS.2.1 x hx) _ (hf.2 x hx)
    exact mem_diagonalUnion.mpr ⟨hS.2.1 x hx, f ‘ x, hf.2 x hx,
      (hv _ hfx).symm ▸ mem_functionLevelSet.mpr ⟨hx, rfl⟩⟩
  have hSNS := (nonstationaryIdeal_isIdeal hκ hreg hω).downward _ hDiag S hSub
  exact (nonstationary_iff_not_stationary hκ.1 hS.2.1).mp hSNS hS

/-- The stationary-subset formulation: a regressive function is constant
on some stationary subset of its domain. -/
theorem pressingDown (hAC : HasChoice V) {f S κ : V}
    (hκ : IsCardinal κ) (hreg : IsRegular κ) (hω : (ω : V) ∈ κ)
    (hS : IsStationaryInOrdinal S κ) (hf : IsRegressiveOn f S κ) :
    ∃ β ∈ κ, ∃ T, T ⊆ S ∧ IsStationaryInOrdinal T κ ∧ ∀ x ∈ T, f ‘ x = β := by
  obtain ⟨β, hβ, hStat⟩ := pressingDown_stationary_level hAC hκ hreg hω hS hf
  exact ⟨β, hβ, functionLevelSet f S β,
    fun x hx ↦ (mem_functionLevelSet.mp hx).1, hStat,
    fun x hx ↦ (mem_functionLevelSet.mp hx).2⟩

end LO.FirstOrder.SetTheory
