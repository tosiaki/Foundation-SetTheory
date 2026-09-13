module

public import Foundation.FirstOrder.SetTheory.BooleanDistributivityHelpers

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Distributivity yields density of intersections without object-level choice. -/
theorem IsCompleteBooleanAlgebraOn.openDenseIntersection_of_distributive
    {B j m c z o I : V} (h : IsCompleteBooleanAlgebraOn B j m c z o)
    (hd : BooleanIndexedDistributive B m c z I) : BooleanOpenDenseIntersectionProperty B m c z I := by
  intro D hD hOpen
  have hJ := IsFunction.of_mem hD
  have hDom := domain_eq_of_mem_function hD
  have hDB (i : V) (hi : i ∈ I) : D ‘ i ⊆ B := (hOpen i hi).1.1
  obtain ⟨a, ha, hGraph⟩ := graph_exists_mem_function_of_definableFunction
    (indexedDisjointUnion D I) B kpair.π₂ (by definability) (by
      intro p hp
      obtain ⟨i, hi, k, _, rfl⟩ := mem_prod_iff.mp (indexedDisjointUnion_subset_prod D I p hp)
      simpa using hDB i hi k ((mem_indexedDisjointUnion hJ hDom).mp hp).2)
  have hav (i k : V) (hi : i ∈ I) (hk : k ∈ D ‘ i) : a ‘ ⟨i, k⟩ₖ = k :=
    value_eq_of_kpair_mem ha ((hGraph _ ((mem_indexedDisjointUnion hJ hDom).mpr ⟨hi, hk⟩) _).mpr (by simp))
  have hrow (i : V) (hi : i ∈ I) : booleanRowValues B a D i = D ‘ i := by
    apply mem_ext
    intro b
    constructor
    · intro hb
      obtain ⟨_, k, hk, he⟩ := mem_booleanRowValues.mp hb
      exact ((hav i k hi hk).symm.trans he) ▸ hk
    · intro hb
      exact mem_booleanRowValues.mpr ⟨hDB i hi b hb, b, hb, hav i b hi hb⟩
  obtain ⟨u, hu, huGraph⟩ := graph_exists_mem_function_of_definableFunction I B (fun _ ↦ o)
    (by definability) (fun _ _ ↦ h.1.one_mem)
  have huv (i : V) (hi : i ∈ I) : u ‘ i = o := value_eq_of_kpair_mem hu ((huGraph i hi o).mpr rfl)
  have hRowJoins : IsBooleanRowJoins u D a I B m c z := ⟨hu, by
    intro i hi
    rw [huv i hi, hrow i hi]
    exact h.1.dense_subset_join_one (hOpen i hi).1⟩
  obtain ⟨v, hv, hvMeets⟩ := h.exists_meet_family (I := indexedProduct D I)
    (booleanBranchValues B a I)
    (by
      exact Language.DefinableFunction₄.comp (F := booleanBranchValues)
        (by definability) (by definability) (by definability) (by definability))
    (fun _ _ ↦ sep_subset)
  have hs : IsBooleanMeet B m c z (range u) o := by
    refine ⟨⟨h.1.one_mem, ?_⟩, fun d hd ↦ h.1.le_one hd.1⟩
    intro d hd
    obtain ⟨i, hi, rfl⟩ := function_range_preimage hu hd
    rw [huv i hi]
    exact h.1.order_refl h.1.one_mem
  obtain ⟨t, ht⟩ := (h.2 (range v) (range_subset_of_mem_function hv)).1
  have he : o = t := hd D a u v o t ⟨hJ, hDom, ha, hRowJoins, ⟨hv, hvMeets⟩, hs, ht⟩
  have htOne : IsBooleanJoin B m c z (range v) o := he.symm ▸ ht
  refine ⟨⟨sep_subset, ?_, ?_⟩, ?_⟩
  · intro hz
    exact (mem_booleanOpenIntersection.mp hz).2.1 rfl
  · intro b hb hbz
    have hne : m ‘ ⟨o, b⟩ₖ ≠ z := by
      rw [h.1.meet_comm h.1.one_mem hb, h.1.meet_one hb]
      exact hbz
    obtain ⟨w, hw, hwne⟩ := h.1.join_meets_nonzero (range_subset_of_mem_function hv) htOne hb hne
    obtain ⟨f, hf, rfl⟩ := function_range_preimage hv hw
    have hwB := (hvMeets f hf).1.1
    refine ⟨m ‘ ⟨v ‘ f, b⟩ₖ, mem_booleanOpenIntersection.mpr
      ⟨h.1.meet_mem hwB hb, hwne, ?_⟩, h.1.meet_le_right hwB hb⟩
    intro i hi
    have hfi := (mem_indexedProduct.mp hf).2 i hi
    have hfiB := hDB i hi _ hfi
    have hmem : f ‘ i ∈ booleanBranchValues B a I f :=
      mem_booleanBranchValues.mpr ⟨hfiB, i, hi, hav i (f ‘ i) hi hfi⟩
    exact (hOpen i hi).2 _ hfi _ (h.1.meet_mem hwB hb) hwne
      (h.1.order_trans (h.1.meet_mem hwB hb) hwB hfiB
        (h.1.meet_le_left hwB hb) ((hvMeets f hf).1.2 _ hmem))
  · intro d hd b hb hbz hbd
    refine mem_booleanOpenIntersection.mpr ⟨hb, hbz, ?_⟩
    intro i hi
    exact (hOpen i hi).2 d ((mem_booleanOpenIntersection.mp hd).2.2 i hi) b hb hbz hbd

/-- Zorn supplies a partition in the common open dense set; completeness is unnecessary. -/
theorem IsBooleanAlgebraOn.partitionRefinement_of_openDenseIntersection
    {B j m c z o I : V} (h : IsBooleanAlgebraOn B j m c z o) (hAC : HasChoice V)
    (hd : BooleanOpenDenseIntersectionProperty B m c z I) :
    BooleanPartitionRefinementProperty B m c z o I := by
  intro P hP hPart
  obtain ⟨D, hD, hGraph⟩ := graph_exists_mem_function_of_definableFunction I (℘ B)
    (fun i ↦ booleanDownwardClosure (P ‘ i) B m c z)
    (by
      exact Language.DefinableFunction₅.comp (F := booleanDownwardClosure)
        (by definability) (by definability) (by definability) (by definability) (by definability))
    (fun _ _ ↦ mem_power_iff.mpr sep_subset)
  have hval (i : V) (hi : i ∈ I) : D ‘ i = booleanDownwardClosure (P ‘ i) B m c z :=
    value_eq_of_kpair_mem hD ((hGraph i hi _).mpr rfl)
  have hOpen : ∀ i ∈ I, IsOpenDenseBooleanSubset (D ‘ i) B m c z := by
    intro i hi
    rw [hval i hi]
    exact h.downwardClosure_openDense (hPart i hi).1.1 (hPart i hi).2
  have hInt := hd D hD hOpen
  obtain ⟨Q, hQ, hSub⟩ := h.exists_partition_subset_dense hAC hInt.1.1 hInt.1.2.1 hInt.1.2.2
  refine ⟨Q, hQ, ?_⟩
  intro i hi
  refine ⟨hQ.1.1, (hPart i hi).1.1, ?_⟩
  intro q hq
  have hqi := (mem_booleanOpenIntersection.mp (hSub q hq)).2.2 i hi
  rw [hval i hi] at hqi
  exact (mem_booleanDownwardClosure.mp hqi).2.2

end LO.FirstOrder.SetTheory
