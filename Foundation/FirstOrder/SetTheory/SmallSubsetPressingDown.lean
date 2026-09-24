module

public import Foundation.FirstOrder.SetTheory.SmallSubsetNonstationary
public import Foundation.FirstOrder.SetTheory.PressingDown

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A function on S selecting a member of every nonempty argument.
Its value at the empty argument is unrestricted. -/
def IsRegressiveOnSmallSubsets (f S : V) : Prop :=
  f ∈ (range f) ^ S ∧ ∀ a ∈ S, a ≠ ∅ → f ‘ a ∈ a

instance IsRegressiveOnSmallSubsets.definable : ℒₛₑₜ-relation[V] IsRegressiveOnSmallSubsets := by
  unfold IsRegressiveOnSmallSubsets
  definability

theorem isRegressiveOnSmallSubsets_of_mem_function {f S Y : V}
    (hf : f ∈ Y ^ S) (hreg : ∀ a ∈ S, a ≠ ∅ → f ‘ a ∈ a) :
    IsRegressiveOnSmallSubsets f S := ⟨mem_function_range_of_mem_function hf, hreg⟩

/-- Pressing down on P_κ(X), including the possible empty argument and empty X.
The constant belongs to the actual range of f, not necessarily to X when X is empty. -/
theorem pressingDown_smallSubsets_stationary_level (hAC : HasChoice V) {f S X κ : V}
    (hκ : IsCardinal κ) (hr : IsRegular κ) (hω : (ω : V) ∈ κ)
    (hS : IsStationaryInSmallSubsets S X κ) (hf : IsRegressiveOnSmallSubsets f S) :
    ∃ β ∈ range f, IsStationaryInSmallSubsets (functionLevelSet f S β) X κ := by
  by_contra hn
  have hLevel (β : V) : functionLevelSet f S β ⊆ subsetsBelowCardinality X κ :=
    fun a ha ↦ hS.1 a (mem_functionLevelSet.mp ha).1
  have hNS (β : V) : IsNonstationaryInSmallSubsets (functionLevelSet f S β) X κ := by
    apply (nonstationaryInSmallSubsets_iff_not_stationary (hLevel β)).mpr
    intro hs
    obtain ⟨a, ha⟩ := hs.2 _ (smallSubsets_club_self hAC hκ hr hω)
    obtain ⟨haS, he⟩ := mem_functionLevelSet.mp (mem_inter_iff.mp ha).1
    exact hn ⟨β, he ▸ value_mem_range hf.1 haS, hs⟩
  obtain ⟨D, hD, hSpec⟩ := graph_exists_mem_function_of_definableFunction X
    (℘ (subsetsBelowCardinality X κ)) (functionLevelSet f S) (by definability)
    (fun β _ ↦ mem_power_iff.mpr (hLevel β))
  have hv (β : V) (hβ : β ∈ X) : D ‘ β = functionLevelSet f S β :=
    value_eq_of_kpair_mem hD ((hSpec β hβ _).mpr rfl)
  have hDiag := smallSubsetDiagonalUnion_nonstationary hAC hκ hr hω
    (fun β hβ ↦ (hv β hβ).symm ▸ hNS β)
  -- The diagonal union accounts for every nonempty argument. One extra fiber
  -- accounts for the empty argument, without imposing a size assumption on X.
  have hCover : S ⊆ smallSubsetDiagonalUnion D X κ ∪ functionLevelSet f S (f ‘ ∅) := by
    intro a ha
    by_cases he : a = ∅
    · exact mem_union_iff.mpr (Or.inr (mem_functionLevelSet.mpr
        ⟨ha, congrArg (fun a ↦ f ‘ a) he⟩))
    · have hfa := hf.2 a ha he
      have hfaX := (mem_subsetsBelowCardinality.mp (hS.1 a ha)).1 _ hfa
      exact mem_union_iff.mpr (Or.inl (mem_smallSubsetDiagonalUnion.mpr
        ⟨hS.1 a ha, f ‘ a, hfa, (hv _ hfaX).symm ▸ mem_functionLevelSet.mpr ⟨ha, rfl⟩⟩))
  have hSNS := (hDiag.union (hNS (f ‘ ∅)) hAC hκ hr hω).mono hCover
  exact (nonstationaryInSmallSubsets_iff_not_stationary hS.1).mp hSNS hS

theorem pressingDown_smallSubsets (hAC : HasChoice V) {f S X κ : V}
    (hκ : IsCardinal κ) (hr : IsRegular κ) (hω : (ω : V) ∈ κ)
    (hS : IsStationaryInSmallSubsets S X κ) (hf : IsRegressiveOnSmallSubsets f S) :
    ∃ β ∈ range f, ∃ T, T ⊆ S ∧ IsStationaryInSmallSubsets T X κ ∧
      ∀ a ∈ T, f ‘ a = β := by
  obtain ⟨β, hβ, hs⟩ := pressingDown_smallSubsets_stationary_level hAC hκ hr hω hS hf
  exact ⟨β, hβ, functionLevelSet f S β, fun a ha ↦ (mem_functionLevelSet.mp ha).1,
    hs, fun a ha ↦ (mem_functionLevelSet.mp ha).2⟩

end LO.FirstOrder.SetTheory
