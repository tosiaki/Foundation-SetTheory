module

public import Foundation.FirstOrder.SetTheory.InaccessibleSmallSets
public import Foundation.FirstOrder.SetTheory.PointedTransitiveCodes
public import Foundation.FirstOrder.SetTheory.RegularCardinalBounding
public import Foundation.FirstOrder.SetTheory.Rank

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- The fixed universe of pointed relation codes is small whenever its
underlying set is small. Only finite products and power sets occur. -/
theorem IsInaccessible.pointedRelationCodes_cardLT {κ ρ : V}
    (hκ : IsInaccessible κ) (hρ : ρ <# κ) :
    pointedRelationCodes ρ <# κ := by
  unfold pointedRelationCodes
  exact hκ.prod_cardLT (hκ.1.power_cardLT_of_cardLT hρ)
    (hκ.prod_cardLT (hκ.1.power_cardLT_of_cardLT (hκ.prod_cardLT hρ hρ)) hρ)

/-- Every earlier cumulative-hierarchy stage is small below an
inaccessible cardinal, in ZF without a choice principle.

At limits, regularity bounds the definable sequence of earlier stage
cardinals. All pointed transitive codes supply one canonical injection;
no family of stage well-orderings or presentations is selected. -/
theorem IsInaccessible.cumulativeHierarchy_cardLT {κ α : V}
    (hκ : IsInaccessible κ) (hακ : α ∈ κ) :
    cumulativeHierarchy α <# κ := by
  have hAll : ∀ α : Ordinal V, α.val ∈ κ → cumulativeHierarchy α.val <# κ := by
    apply transfinite_induction
      (P := fun α ↦ α ∈ κ → cumulativeHierarchy α <# κ) (by definability)
    intro α ih hακ
    by_cases hz : α.val = 0
    · rw [hz, cumulativeHierarchy_zero]
      simpa only [zero_def] using
        (IsFinite.of_mem_ω (zero_mem_ω (V := V))).cardLT_of_omega_subset hκ.1.2.1
    by_cases hs : ∃ β, α.val = succ β
    · obtain ⟨β, he⟩ := hs
      have hβα : β ∈ α.val := by rw [he]; simp
      have hβκ := hκ.1.1.1.transitive α.val hακ β hβα
      have hSmall := ih ⟨β, α.ordinal.of_mem hβα⟩ (Ordinal.lt_def.mpr hβα) hβκ
      rw [he, cumulativeHierarchy_succ (α.ordinal.of_mem hβα)]
      exact hκ.1.power_cardLT_of_cardLT hSmall
    · have hαLim : IsLimitOrdinal α.val := ⟨α.ordinal, hz, hs⟩
      have hStage (β : V) (hβα : β ∈ α.val) :
          cumulativeHierarchy β <# κ :=
        ih ⟨β, α.ordinal.of_mem hβα⟩ (Ordinal.lt_def.mpr hβα)
          (hκ.1.1.1.transitive α.val hακ β hβα)
      have hCard (β : V) (hβα : β ∈ α.val) :
          IsCardinal (card (cumulativeHierarchy β)) ∧
            card (cumulativeHierarchy β) ≋ cumulativeHierarchy β ∧
            card (cumulativeHierarchy β) ∈ κ :=
        hκ.1.1.card_spec_of_cardLT (hStage β hβα)
      obtain ⟨F, hF, hGraph⟩ := graph_exists_mem_function_of_definableFunction α.val κ
        (fun β ↦ card (cumulativeHierarchy β)) (by definability)
        (fun β hβα ↦ (hCard β hβα).2.2)
      obtain ⟨ρ, hρκ, hBound⟩ := hκ.2.1.bounded_range_of_cardLT
        hκ.isLimitOrdinal (hκ.ordinal_cardLT hακ) hF
      have hStageBound (β : V) (hβα : β ∈ α.val) :
          cumulativeHierarchy β ≤# ρ := by
        have hValue : F ‘ β = card (cumulativeHierarchy β) :=
          value_eq_of_kpair_mem hF ((hGraph β hβα _).mpr rfl)
        have hCardρ : card (cumulativeHierarchy β) ∈ ρ :=
          hValue ▸ hBound _ (value_mem_range hF hβα)
        exact (hCard β hβα).2.1.ge.trans
          (cardLE_of_subset ((hκ.1.1.1.of_mem hρκ).transitive _ hCardρ))
      have hCodes : cumulativeHierarchy α.val ≤# ℘ (pointedRelationCodes ρ) := by
        apply cardLE_power_pointedRelationCodes
        intro x hx
        obtain ⟨β, hβα, hxβ⟩ := (mem_cumulativeHierarchy_limit hαLim).mp hx
        exact ⟨cumulativeHierarchy β,
          cumulativeHierarchy_isTransitive (α.ordinal.of_mem hβα), hxβ,
          hStageBound β hβα⟩
      have hSmallCodes := hκ.1.power_cardLT_of_cardLT
        (hκ.pointedRelationCodes_cardLT (hκ.ordinal_cardLT hρκ))
      exact ⟨hCodes.trans hSmallCodes.1, fun h ↦ hSmallCodes.2 (h.trans hCodes)⟩
  exact hAll ⟨α, hκ.1.1.1.of_mem hακ⟩ hακ

/-- Members of the inaccessible rank stage are small, since each is
already a subset of an earlier, small stage. -/
theorem IsInaccessible.mem_cumulativeHierarchy_cardLT {κ X : V}
    (hκ : IsInaccessible κ) (hX : X ∈ cumulativeHierarchy κ) : X <# κ := by
  obtain ⟨α, hακ, hSub⟩ :=
    exists_subset_stage_of_mem_cumulativeHierarchy hκ.1.1.1 hX
  have hStage := hκ.cumulativeHierarchy_cardLT hακ
  have hLE := cardLE_of_subset hSub
  exact ⟨hLE.trans hStage.1, fun h ↦ hStage.2 (h.trans hLE)⟩

end LO.FirstOrder.SetTheory

