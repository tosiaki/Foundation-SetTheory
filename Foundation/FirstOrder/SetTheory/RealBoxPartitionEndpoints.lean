module

public import Foundation.FirstOrder.SetTheory.RealBoxGridContainment
public import Foundation.FirstOrder.SetTheory.CardinalSubsets
public import Foundation.FirstOrder.SetTheory.RealBoxVolumeCutRefinement

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A finite family of boxes has finitely many coordinate endpoints. Endpoint
tuples are already graphs of coordinate/value pairs, so their union is a cut set.
Only finite set induction is used, with no internal choice axiom. -/
theorem exists_realBox_partition_endpoint_cuts {n H : V}
    (hn : n ∈ (ω : V)) (hFinite : IsFinite H)
    (hBoxes : H ⊆ realHalfOpenBoxes n) :
    ∃ K, IsFinite K ∧ K ⊆ n ×ˢ (reals : V) ∧
      ∀ A ∈ H, A = ∅ ∨ ∃ a ∈ realCoordinateSpace n,
        ∃ b ∈ realCoordinateSpace n, A = realHalfOpenBox n a b ∧ a ⊆ K ∧ b ⊆ K := by
  have h := finiteSet_induction
    (P := fun J : V ↦ J ⊆ realHalfOpenBoxes n →
      ∃ K, IsFinite K ∧ K ⊆ n ×ˢ (reals : V) ∧
        ∀ A ∈ J, A = ∅ ∨ ∃ a ∈ realCoordinateSpace n,
          ∃ b ∈ realCoordinateSpace n, A = realHalfOpenBox n a b ∧ a ⊆ K ∧ b ⊆ K)
    (by definability) ?_ ?_ hFinite
  · exact h hBoxes
  · intro _
    exact ⟨∅, by simpa using (IsFinite.of_mem_ω (zero_mem_ω (V := V))),
      empty_subset _, fun A hA ↦ False.elim (not_mem_empty hA)⟩
  · intro A J ih hJ
    obtain ⟨K, hKF, hKsub, hEndpoints⟩ := ih
      (fun B hB ↦ hJ B (mem_insert.mpr (Or.inr hB)))
    rcases mem_realHalfOpenBoxes.mp (hJ A (mem_insert.mpr (Or.inl rfl))) with hEmpty |
      ⟨a, ha, b, hb, hBox⟩
    · refine ⟨K, hKF, hKsub, ?_⟩
      intro B hB
      rcases mem_insert.mp hB with rfl | hB
      · exact Or.inl hEmpty
      · exact hEndpoints B hB
    · have haF : IsFinite a := (IsFinite.of_mem_ω hn).of_cardLE
        (graph_cardEQ_domain_of_mem_function ha).le
      have hbF : IsFinite b := (IsFinite.of_mem_ω hn).of_cardLE
        (graph_cardEQ_domain_of_mem_function hb).le
      refine ⟨K ∪ (a ∪ b), hKF.union (haF.union hbF), ?_, ?_⟩
      · intro z hz
        rcases mem_union_iff.mp hz with hz | hz
        · exact hKsub z hz
        · rcases mem_union_iff.mp hz with hz | hz
          · exact subset_prod_of_mem_function ha z hz
          · exact subset_prod_of_mem_function hb z hz
      · intro B hB
        rcases mem_insert.mp hB with rfl | hB
        · exact Or.inr ⟨a, ha, b, hb, hBox,
            fun z hz ↦ mem_union_iff.mpr (Or.inr (mem_union_iff.mpr (Or.inl hz))),
            fun z hz ↦ mem_union_iff.mpr (Or.inr (mem_union_iff.mpr (Or.inr hz)))⟩
        · rcases hEndpoints B hB with hEmpty | ⟨c, hc, d, hd, hBox, hcK, hdK⟩
          · exact Or.inl hEmpty
          · exact Or.inr ⟨c, hc, d, hd, hBox,
              fun z hz ↦ mem_union_iff.mpr (Or.inl (hcK z hz)),
              fun z hz ↦ mem_union_iff.mpr (Or.inl (hdK z hz))⟩

/-- Any finite box partition admits a grid with the total volume of the original
box, and every nonempty grid cell lies in a unique member of the partition. -/
theorem exists_realBox_partition_compatible_volume_grid {n C H μ : V}
    (hn : n ∈ (ω : V)) (hC : C ∈ realHalfOpenBoxes n)
    (hH : IsFinitePartitionIn (realHalfOpenBoxes n) C H)
    (hμ : μ ∈ (extendedNonnegativeReals : V) ^ realHalfOpenBoxes n)
    (hEmpty : μ ‘ (∅ : V) = realZero)
    (hMass : ∀ a ∈ realCoordinateSpace n, ∀ b ∈ realCoordinateSpace n,
      μ ‘ (realHalfOpenBox n a b) = realBoxVolume n a b) :
    ∃ G, IsFinitePartitionIn (realHalfOpenBoxes n) C G ∧
      HasIndexedExtendedSum (μ ↾ G) G (μ ‘ C) ∧
      ∀ D ∈ G, IsNonempty D → ∃! A, A ∈ H ∧ D ⊆ A := by
  obtain ⟨K, hKF, hKsub, hEndpoints⟩ :=
    exists_realBox_partition_endpoint_cuts hn hH.2.1 hH.1
  obtain ⟨G, hG, hSep, hSum⟩ :=
    exists_realBox_volume_grid_partition hn hC hKF hKsub hμ hEmpty hMass
  refine ⟨G, hG, hSum, ?_⟩
  intro D hD hne
  obtain ⟨x, hxD⟩ := hne
  have hxC : x ∈ C := hG.2.2.1 ▸ mem_sUnion_iff.mpr ⟨D, hD, hxD⟩
  rw [← hH.2.2.1] at hxC
  obtain ⟨A, hA, hxA⟩ := mem_sUnion_iff.mp hxC
  have hSpace : D ⊆ realCoordinateSpace n :=
    (mem_sep_iff.mp (hG.1 D hD)).1 |> mem_power_iff.mp
  have hDA : D ⊆ A := by
    rcases hEndpoints A hA with hEmptyA | ⟨a, ha, b, hb, hBox, haK, hbK⟩
    · rw [hEmptyA] at hxA
      exact False.elim (not_mem_empty hxA)
    · have hCuts : ∀ f ∈ realCoordinateSpace n, f ⊆ K →
          ∀ k ∈ n, IsRealBoxCutSeparated k (f ‘ k) G := by
        intro f hf hfK k hk
        obtain ⟨y, _, hky⟩ := exists_of_mem_function hf k hk
        have hPair : ⟨k, f ‘ k⟩ₖ ∈ f := by
          simpa only [value_eq_of_kpair_mem hf hky] using hky
        simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using hSep _ (hfK _ hPair)
      rw [hBox] at hxA ⊢
      exact realBox_grid_cell_subset_of_intersects hD hSpace
        (hCuts a ha haK) (hCuts b hb hbK) hxD hxA
  refine ⟨A, ⟨hA, hDA⟩, ?_⟩
  intro E hE
  by_contra hEA
  have hx := mem_inter_iff.mpr ⟨hE.2 x hxD, hDA x hxD⟩
  rw [hH.2.2.2 E hE.1 A hA hEA] at hx
  exact not_mem_empty hx

end LO.FirstOrder.SetTheory
