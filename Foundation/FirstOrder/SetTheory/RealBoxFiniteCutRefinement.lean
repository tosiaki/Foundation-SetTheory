module

public import Foundation.FirstOrder.SetTheory.FinitePartitionAssembly
public import Foundation.FirstOrder.SetTheory.RealBoxCoordinatePartition

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Every cell lies entirely below the cut or entirely at or above it. -/
def IsRealBoxCutSeparated (k t J : V) : Prop :=
  ∀ D ∈ J, (∀ x ∈ D, realLT (x ‘ k) t) ∨ (∀ x ∈ D, realLE t (x ‘ k))

instance IsRealBoxCutSeparated.definable : ℒₛₑₜ-relation₃[V] IsRealBoxCutSeparated := by
  unfold IsRealBoxCutSeparated
  definability

private theorem singleton_partition {B C : V} (hC : C ∈ B) :
    IsFinitePartitionIn B C ({C} : V) := by
  refine ⟨fun D hD ↦ (mem_singleton_iff.mp hD).symm ▸ hC,
    IsFinite.singleton C, sUnion_singleton_eq C, ?_⟩
  intro D hD E hE hDE
  exact False.elim (hDE ((mem_singleton_iff.mp hD).trans (mem_singleton_iff.mp hE).symm))

/-- Construction data for a cut: either the original cell is retained, or
two endpoint-defined disjoint cells have the stated volume identity. -/
def HasRealBoxCutPartitionData (n C J : V) : Prop :=
  J = ({C} : V) ∨ ∃ a ∈ realCoordinateSpace n, ∃ b ∈ realCoordinateSpace n,
    ∃ u ∈ realCoordinateSpace n, ∃ l ∈ realCoordinateSpace n,
      C = realHalfOpenBox n a b ∧
      J = ({realHalfOpenBox n a u} : V) ∪ {realHalfOpenBox n l b} ∧
      realHalfOpenBox n a u ∩ realHalfOpenBox n l b = ∅ ∧
      realBoxVolume n a b = realAdd (realBoxVolume n a u) (realBoxVolume n l b)

theorem exists_realBox_cut_partition_endpoint_data {n k t C : V}
    (hn : n ∈ (ω : V)) (hk : k ∈ n) (ht : t ∈ (reals : V))
    (hC : C ∈ realHalfOpenBoxes n) :
    ∃ J, IsFinitePartitionIn (realHalfOpenBoxes n) C J ∧
      IsRealBoxCutSeparated k t J ∧ HasRealBoxCutPartitionData n C J ∧
      (J = ({C} : V) ∨ ∃ a ∈ realCoordinateSpace n, ∃ b ∈ realCoordinateSpace n,
        ∃ u ∈ realCoordinateSpace n, ∃ l ∈ realCoordinateSpace n,
          C = realHalfOpenBox n a b ∧
          J = ({realHalfOpenBox n a u} : V) ∪ {realHalfOpenBox n l b} ∧
          u ‘ k = t ∧ l ‘ k = t ∧
          ∀ i ∈ n, i ≠ k → u ‘ i = b ‘ i ∧ l ‘ i = a ‘ i) := by
  classical
  rcases mem_realHalfOpenBoxes.mp hC with rfl | ⟨a, ha, b, hb, rfl⟩
  · refine ⟨{∅}, singleton_partition (realHalfOpenBoxes_empty_mem n), ?_,
      Or.inl rfl, Or.inl rfl⟩
    intro D hD
    have he := mem_singleton_iff.mp hD
    subst D
    exact Or.inl (fun x hx ↦ False.elim (not_mem_empty hx))
  have hak := range_subset_of_mem_function ha _ (value_mem_range ha hk)
  have hbk := range_subset_of_mem_function hb _ (value_mem_range hb hk)
  by_cases hLo : realLT (a ‘ k) t
  · by_cases hUp : realLT t (b ‘ k)
    · obtain ⟨u, hu, l, hl, hut, hlt, hOff, hUnion, hDisjoint, hVolume⟩ :=
        exists_realHalfOpenBox_coordinate_cut hn hk ha hb
          (realLE_of_realLT hLo) (realLE_of_realLT hUp)
      let L := realHalfOpenBox n a u
      let U := realHalfOpenBox n l b
      have hLB : L ∈ realHalfOpenBoxes n := mem_realHalfOpenBoxes.mpr (Or.inr ⟨a, ha, u, hu, rfl⟩)
      have hUB : U ∈ realHalfOpenBoxes n := mem_realHalfOpenBoxes.mpr (Or.inr ⟨l, hl, b, hb, rfl⟩)
      refine ⟨{L} ∪ {U}, ⟨?_, (IsFinite.singleton L).union (IsFinite.singleton U), ?_, ?_⟩,
        ?_, Or.inr ⟨a, ha, b, hb, u, hu, l, hl, rfl, rfl, hDisjoint, hVolume⟩,
        Or.inr ⟨a, ha, b, hb, u, hu, l, hl, rfl, rfl, hut, hlt, hOff⟩⟩
      · intro D hD
        rcases mem_union_iff.mp hD with hD | hD
        · exact (mem_singleton_iff.mp hD).symm ▸ hLB
        · exact (mem_singleton_iff.mp hD).symm ▸ hUB
      · have he : ⋃ˢ (({L} : V) ∪ {U}) = L ∪ U := by
          ext x
          simp only [mem_sUnion_iff, mem_union_iff, mem_singleton_iff]
          constructor
          · rintro ⟨D, rfl | rfl, hx⟩
            · exact Or.inl hx
            · exact Or.inr hx
          · intro hx
            exact hx.elim (fun hx ↦ ⟨L, Or.inl rfl, hx⟩) (fun hx ↦ ⟨U, Or.inr rfl, hx⟩)
        exact he.trans hUnion
      · intro D hD E hE hDE
        have hD' : D = L ∨ D = U := by simpa only [mem_union_iff, mem_singleton_iff] using hD
        have hE' : E = L ∨ E = U := by simpa only [mem_union_iff, mem_singleton_iff] using hE
        rcases hD' with rfl | rfl <;> rcases hE' with rfl | rfl
        · exact False.elim (hDE rfl)
        · exact hDisjoint
        · rw [inter_comm]; exact hDisjoint
        · exact False.elim (hDE rfl)
      · intro D hD
        rcases mem_union_iff.mp hD with hD | hD
        · have he := mem_singleton_iff.mp hD
          subst D
          refine Or.inl ?_
          intro x hx
          have hh := (mem_realHalfOpenInterval.mp ((mem_realHalfOpenBox.mp hx).2 k hk)).2.2
          exact hut ▸ hh
        · have he := mem_singleton_iff.mp hD
          subst D
          refine Or.inr ?_
          intro x hx
          have hh := (mem_realHalfOpenInterval.mp ((mem_realHalfOpenBox.mp hx).2 k hk)).2.1
          exact hlt ▸ hh
    · refine ⟨{realHalfOpenBox n a b}, singleton_partition
        (mem_realHalfOpenBoxes.mpr (Or.inr ⟨a, ha, b, hb, rfl⟩)), ?_,
        Or.inl rfl, Or.inl rfl⟩
      intro D hD
      have he := mem_singleton_iff.mp hD
      subst D
      refine Or.inl ?_
      intro x hx
      exact realLT_of_realLT_of_realLE
        (mem_realHalfOpenInterval.mp ((mem_realHalfOpenBox.mp hx).2 k hk)).2.2
        (realLE_of_not_reverse_realLT hbk ht hUp)
  · refine ⟨{realHalfOpenBox n a b}, singleton_partition
      (mem_realHalfOpenBoxes.mpr (Or.inr ⟨a, ha, b, hb, rfl⟩)), ?_,
      Or.inl rfl, Or.inl rfl⟩
    intro D hD
    have he := mem_singleton_iff.mp hD
    subst D
    refine Or.inr ?_
    intro x hx
    exact realLE_trans (realLE_of_not_reverse_realLT ht hak hLo)
      (mem_realHalfOpenInterval.mp ((mem_realHalfOpenBox.mp hx).2 k hk)).2.1

/-- The original cut interface, retaining volume data without exposing endpoints. -/
theorem exists_realBox_cut_partition_data {n k t C : V}
    (hn : n ∈ (ω : V)) (hk : k ∈ n) (ht : t ∈ (reals : V))
    (hC : C ∈ realHalfOpenBoxes n) :
    ∃ J, IsFinitePartitionIn (realHalfOpenBoxes n) C J ∧
      IsRealBoxCutSeparated k t J ∧ HasRealBoxCutPartitionData n C J := by
  obtain ⟨J, hJ, hSeparated, hData, _⟩ :=
    exists_realBox_cut_partition_endpoint_data hn hk ht hC
  exact ⟨J, hJ, hSeparated, hData⟩

theorem exists_realBox_cut_separated_partition {n k t C : V}
    (hn : n ∈ (ω : V)) (hk : k ∈ n) (ht : t ∈ (reals : V))
    (hC : C ∈ realHalfOpenBoxes n) :
    ∃ J, IsFinitePartitionIn (realHalfOpenBoxes n) C J ∧ IsRealBoxCutSeparated k t J := by
  obtain ⟨J, hJ, hSeparated, _⟩ := exists_realBox_cut_partition_data hn hk ht hC
  exact ⟨J, hJ, hSeparated⟩

/-- One cut simultaneously refines all cells of a finite box partition in ZF. -/
theorem exists_realBox_finite_cut_refinement {n k t C H : V}
    (hn : n ∈ (ω : V)) (hk : k ∈ n) (ht : t ∈ (reals : V))
    (hH : IsFinitePartitionIn (realHalfOpenBoxes n) C H) :
    ∃ R ∈ (℘ (realHalfOpenBoxes n)) ^ H,
      (∀ A ∈ H, IsFinitePartitionIn (realHalfOpenBoxes n) A (R ‘ A) ∧
        IsRealBoxCutSeparated k t (R ‘ A)) ∧
      IsFinitePartitionIn (realHalfOpenBoxes n) C (⋃ˢ (R “ H)) ∧
      IsRealBoxCutSeparated k t (⋃ˢ (R “ H)) := by
  have hP : ℒₛₑₜ-relation[V] (fun (_ : V) J ↦ IsRealBoxCutSeparated k t J) := by definability
  obtain ⟨R, hR, hRows, hPartition, _⟩ :=
    exists_finite_partition_assembly_of_definableRelation hH hP (fun A hA ↦
      exists_realBox_cut_separated_partition hn hk ht (hH.1 A hA))
  refine ⟨R, hR, hRows, hPartition, ?_⟩
  intro D hD
  obtain ⟨J, hJ, hDJ⟩ := mem_sUnion_iff.mp hD
  obtain ⟨A, hA, hAJ⟩ := mem_image_iff.mp hJ
  exact (hRows A hA).2 D ((value_eq_of_kpair_mem hR hAJ).symm ▸ hDJ)

omit [V ⊧ₘ* 𝗭𝗙] in
/-- Refining cells preserves separation at any cut already imposed. -/
theorem IsRealBoxCutSeparated.refinement {k t B H R : V}
    (hSep : IsRealBoxCutSeparated k t H) (hR : R ∈ (℘ B) ^ H)
    (hRows : ∀ A ∈ H, IsFinitePartitionIn B A (R ‘ A)) :
    IsRealBoxCutSeparated k t (⋃ˢ (R “ H)) := by
  intro D hD
  obtain ⟨J, hJ, hDJ⟩ := mem_sUnion_iff.mp hD
  obtain ⟨A, hA, hAJ⟩ := mem_image_iff.mp hJ
  have hDA : D ∈ R ‘ A := (value_eq_of_kpair_mem hR hAJ).symm ▸ hDJ
  have hChild : D ⊆ A := by
    intro x hx
    exact (hRows A hA).2.2.1 ▸ mem_sUnion_iff.mpr ⟨D, hDA, hx⟩
  exact (hSep A hA).elim
    (fun hBelow ↦ Or.inl (fun x hx ↦ hBelow x (hChild x hx)))
    (fun hAbove ↦ Or.inr (fun x hx ↦ hAbove x (hChild x hx)))

/-- A finite family of coordinate cuts admits a finite disjoint box refinement
simultaneously separated by every cut. Only finite witness selection is used. -/
theorem exists_realBox_finite_grid_refinement {n C H K : V}
    (hn : n ∈ (ω : V)) (hH : IsFinitePartitionIn (realHalfOpenBoxes n) C H)
    (hK : IsFinite K) (hCuts : K ⊆ n ×ˢ (reals : V)) :
    ∃ G, IsFinitePartitionIn (realHalfOpenBoxes n) C G ∧
      ∀ z ∈ K, IsRealBoxCutSeparated (kpair.π₁ z) (kpair.π₂ z) G := by
  have h := finiteSet_induction
    (P := fun J : V ↦ J ⊆ n ×ˢ (reals : V) →
      ∃ G, IsFinitePartitionIn (realHalfOpenBoxes n) C G ∧
        ∀ z ∈ J, IsRealBoxCutSeparated (kpair.π₁ z) (kpair.π₂ z) G)
    (by definability) ?_ ?_ hK
  · exact h hCuts
  · intro _
    exact ⟨H, hH, fun z hz ↦ False.elim (not_mem_empty hz)⟩
  · intro z J ih hJ
    have hJsub : J ⊆ n ×ˢ (reals : V) := fun w hw ↦ hJ w (mem_insert.mpr (Or.inr hw))
    obtain ⟨G, hG, hSeparated⟩ := ih hJsub
    obtain ⟨k, hk, t, ht, rfl⟩ := mem_prod_iff.mp (hJ z (mem_insert.mpr (Or.inl rfl)))
    obtain ⟨R, hR, hRows, hNew, hNewCut⟩ := exists_realBox_finite_cut_refinement hn hk ht hG
    refine ⟨⋃ˢ (R “ G), hNew, ?_⟩
    intro w hw
    rcases mem_insert.mp hw with rfl | hwJ
    · simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using hNewCut
    · exact (hSeparated w hwJ).refinement hR (fun A hA ↦ (hRows A hA).1)

end LO.FirstOrder.SetTheory
