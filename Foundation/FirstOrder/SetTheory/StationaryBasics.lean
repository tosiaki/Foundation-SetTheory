module

public import Foundation.FirstOrder.SetTheory.PressingDown
public import Foundation.FirstOrder.SetTheory.CardinalLimitOrdinals

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

theorem IsStationaryInOrdinal.mono {S T κ : V} (hS : IsStationaryInOrdinal S κ)
    (hST : S ⊆ T) (hT : T ⊆ κ) : IsStationaryInOrdinal T κ := by
  refine ⟨hS.1, hT, fun C hC ↦ ?_⟩
  obtain ⟨x, hx⟩ := hS.2.2 C hC
  exact ⟨x, mem_inter_iff.mpr ⟨hST x (mem_inter_iff.mp hx).1, (mem_inter_iff.mp hx).2⟩⟩

theorem IsStationaryInOrdinal.inter_club {S C κ : V} (hS : IsStationaryInOrdinal S κ)
    (hC : IsClubInOrdinal C κ) (hκ : IsCardinal κ) (hreg : IsRegular κ) (hω : (ω : V) ∈ κ) :
    IsStationaryInOrdinal (S ∩ C) κ := by
  refine ⟨hκ.1, fun x hx ↦ hS.2.1 x (mem_inter_iff.mp hx).1, fun D hD ↦ ?_⟩
  obtain ⟨x, hx⟩ := hS.2.2 (C ∩ D) (hC.inter hD hκ hreg hω)
  obtain ⟨hxs, hxcd⟩ := mem_inter_iff.mp hx
  obtain ⟨hxc, hxd⟩ := mem_inter_iff.mp hxcd
  exact ⟨x, mem_inter_iff.mpr ⟨mem_inter_iff.mpr ⟨hxs, hxc⟩, hxd⟩⟩

theorem IsStationaryInOrdinal.sdiff_nonstationary {S A κ : V} (hS : IsStationaryInOrdinal S κ)
    (hA : A ∈ nonstationaryIdeal κ) (hκ : IsCardinal κ) (hreg : IsRegular κ) (hω : (ω : V) ∈ κ) :
    IsStationaryInOrdinal (S \ A) κ := by
  obtain ⟨_, C, hC, hd⟩ := mem_nonstationaryIdeal_iff.mp hA
  apply (hS.inter_club hC hκ hreg hω).mono
  · intro x hx
    obtain ⟨hxs, hxc⟩ := mem_inter_iff.mp hx
    exact mem_sdiff_iff.mpr ⟨hxs, fun hxa ↦ not_mem_empty (hd ▸ mem_inter_iff.mpr ⟨hxc, hxa⟩)⟩
  · exact fun x hx ↦ hS.2.1 x (mem_sdiff_iff.mp hx).1

theorem IsStationaryInOrdinal.above {S κ b : V} (hS : IsStationaryInOrdinal S κ)
    (hκ : IsCardinal κ) (hreg : IsRegular κ) (hω : (ω : V) ∈ κ) (hb : b ∈ κ) :
    IsStationaryInOrdinal (S \ succ b) κ :=
  hS.sdiff_nonstationary (bounded_nonstationary hκ hω hb (subset_refl _)) hκ hreg hω

theorem IsStationaryInOrdinal.exists_above {S κ b : V} (hS : IsStationaryInOrdinal S κ)
    (hκ : IsCardinal κ) (hω : (ω : V) ∈ κ) (hb : b ∈ κ) : ∃ x ∈ S, b ∈ x := by
  by_contra hn
  push_neg at hn
  have hSub : S ⊆ succ b := by
    intro x hx
    letI := hκ.1.of_mem (hS.2.1 x hx)
    letI := hκ.1.of_mem hb
    rcases IsOrdinal.mem_trichotomy (α := b) (β := x) with hm | he | hm
    · exact (hn x hx hm).elim
    · exact mem_succ_iff.mpr (Or.inl he.symm)
    · exact mem_succ_iff.mpr (Or.inr hm)
  exact (nonstationary_iff_not_stationary hκ.1 hS.2.1).mp
    (bounded_nonstationary hκ hω hb hSub) hS

theorem IsClubInOrdinal.stationary {C κ : V} (hC : IsClubInOrdinal C κ)
    (hκ : IsCardinal κ) (hreg : IsRegular κ) (hω : (ω : V) ∈ κ) : IsStationaryInOrdinal C κ := by
  refine ⟨hκ.1, hC.1.2.1, fun D hD ↦ ?_⟩
  have hCD := hC.inter hD hκ hreg hω
  exact ⟨nextClubPoint (C ∩ D) (ω : V), (hCD.2.next_spec hω).1⟩

theorem IsUnboundedInOrdinal.exists_bijective {G κ : V} (hG : IsUnboundedInOrdinal G κ)
    (hκ : IsCardinal κ) (hreg : IsRegular κ) (hω : (ω : V) ∈ κ) : ∃ e, Bijective e κ G := by
  letI := hκ.1
  let hwo := IsOrdinal.wellOrderOn_memRelOn_subset (α := κ) hG.2.1
  let α := Ordinal.wellOrderTypeVal (IsOrdinal.memRelOn G) G hwo
  have hακ : α ⊆ κ := wellOrderTypeVal_memRelOn_subset_subset hG.2.1
  have hκα : κ ⊆ α := hreg ▸ cofinality_subset_wellOrderTypeVal_memRelOn_of_isCofinal
    (isLimitOrdinal_of_isCardinal_of_ω_subset hκ (hκ.1.transitive _ hω)) hG.2
  have he : α = κ := subset_antisymm hακ hκα
  obtain ⟨e, heIso⟩ := Ordinal.wellOrderType_isOrderIso (S := IsOrdinal.memRelOn G) (Y := G) (hSwo := hwo)
  exact ⟨e, he ▸ IsOrderIso.bijective heIso⟩

end LO.FirstOrder.SetTheory
