module

public import Foundation.FirstOrder.SetTheory.CompleteIdealRegular
public import Foundation.FirstOrder.SetTheory.SuccessorMeasureObstruction

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

theorem IsRealValuedMeasurableCardinal.isRegular {κ : V}
    (h : IsRealValuedMeasurableCardinal κ) (hAC : HasChoice V) : IsRegular κ := by
  obtain ⟨μ, hp, hn, hc⟩ := h.2.2
  have hpos : μ ‘ κ ≠ realZero := by rw [hp.2]; exact realOne_ne_realZero
  apply (hc.nullIdeal_cardinalComplete h.1 hpos).carrier_isRegular h.1
    (h.1.1.transitive _ h.2.1) ?_ hAC
  intro x hx
  exact mem_measureNullIdeal.mpr ⟨fun y hy ↦ (mem_singleton_iff.mp hy).symm ▸ hx, (hn.2 x hx).2⟩

theorem IsRealValuedMeasurableCardinal.isLimitCardinal {κ : V}
    (h : IsRealValuedMeasurableCardinal κ) (hAC : HasChoice V) : IsLimitCardinal κ := by
  have hω := h.1.1.transitive _ h.2.1
  refine ⟨h.1, hω, ?_⟩
  rintro ⟨X, he⟩
  have hC := hAC.card_spec X
  have hHartogs : hartogs X = hartogs (card X) := by
    apply subset_antisymm
    · exact hartogs_least X _ (hartogs_isOrdinal _) (fun hh ↦
        hartogs_not_cardLE (card X) (hh.trans hC.2.ge))
    · exact hartogs_least (card X) _ (hartogs_isOrdinal _) (fun hh ↦
        hartogs_not_cardLE X (hh.trans hC.2.le))
  have he' : κ = hartogs (card X) := he.trans hHartogs
  have hωH : (ω : V) ⊆ hartogs (card X) := he' ▸ hω
  have hωC : (ω : V) ⊆ card X := by
    letI := hC.1.1
    rcases IsOrdinal.mem_trichotomy (α := card X) (β := (ω : V)) with hf | heq | hi
    · have hsucc := ω_succ_closed hf
      have hbound : hartogs (card X) ⊆ succ (card X) :=
        (hartogs_least_cardinal_above_of_isCardinal hC.1).2.2 _
          (isCardinal_of_mem_ω hsucc) (mem_succ_self _)
      exact (mem_irrefl (succ (card X)) (hbound _ (hωH _ hsucc))).elim
    · rw [heq]
    · exact hC.1.1.transitive _ hi
  exact not_realValuedMeasurable_successor hC.1 hωC hAC (he' ▸ h)

theorem IsRealValuedMeasurableCardinal.isWeaklyInaccessible {κ : V}
    (h : IsRealValuedMeasurableCardinal κ) (hAC : HasChoice V) : IsWeaklyInaccessible κ :=
  ⟨h.isLimitCardinal hAC, h.isRegular hAC,
    fun he ↦ mem_irrefl (ω : V) (he ▸ h.2.1)⟩

end LO.FirstOrder.SetTheory
