module

public import Foundation.FirstOrder.SetTheory.InternalSetTaitProofs

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Enlarging the native theory or the set of earlier sequents preserves
each concrete Tait rule. Unused earlier lines are allowed. -/
theorem IsInternalSetTaitRule.mono {T U H K Γ : V}
    (h : IsInternalSetTaitRule T H Γ) (hTU : T ⊆ U) (hHK : H ⊆ K) :
    IsInternalSetTaitRule U K Γ := by
  obtain ⟨hΓ, h⟩ := h
  refine ⟨hΓ, ?_⟩
  rcases h with h | h | h | h | h | h | h | h | h | h
  · exact Or.inl h
  · obtain ⟨p, hpΓ, hpT⟩ := h
    exact Or.inr (Or.inl ⟨p, hpΓ, hTU _ hpT⟩)
  · exact Or.inr (Or.inr (Or.inl h))
  · obtain ⟨p, q, hpq, hpH, hqH⟩ := h
    right; right; right; left
    exact ⟨p, q, hpq, hHK _ hpH, hHK _ hqH⟩
  · obtain ⟨p, q, hpq, hpqH⟩ := h
    right; right; right; right; left
    exact ⟨p, q, hpq, hHK _ hpqH⟩
  · obtain ⟨p, hpΓ, hpH⟩ := h
    right; right; right; right; right; left
    exact ⟨p, hpΓ, hHK _ hpH⟩
  · obtain ⟨p, t, hpΓ, ht, hpH⟩ := h
    right; right; right; right; right; right; left
    exact ⟨p, t, hpΓ, ht, hHK _ hpH⟩
  · obtain ⟨Δ, hΔH, hΔΓ⟩ := h
    right; right; right; right; right; right; right; left
    exact ⟨Δ, hHK _ hΔH, hΔΓ⟩
  · obtain ⟨Δ, hΔH, hΔ, hEq⟩ := h
    right; right; right; right; right; right; right; right; left
    exact ⟨Δ, hHK _ hΔH, hΔ, hEq⟩
  · obtain ⟨p, hp, hpH, hnH⟩ := h
    right; right; right; right; right; right; right; right; right
    exact ⟨p, hp, hHK _ hpH, hHK _ hnH⟩

theorem IsInternalSetTaitDerivation.mono {T U d : V}
    (hd : IsInternalSetTaitDerivation T d) (hTU : T ⊆ U) :
    IsInternalSetTaitDerivation U d :=
  ⟨hd.1, hd.2.1, fun _ hi ↦ (hd.step hi).mono hTU (subset_refl _)⟩

theorem InternalSetTaitProvable.mono {T U Γ : V}
    (h : InternalSetTaitProvable T Γ) (hTU : T ⊆ U) :
    InternalSetTaitProvable U Γ := by
  obtain ⟨d, hd, hΓ⟩ := h
  exact ⟨d, hd.mono hTU, hΓ⟩

theorem InternalSetTaitConsistent.anti {T U : V}
    (h : InternalSetTaitConsistent U) (hTU : T ⊆ U) :
    InternalSetTaitConsistent T :=
  fun hp ↦ h (hp.mono hTU)

end LO.FirstOrder.SetTheory

