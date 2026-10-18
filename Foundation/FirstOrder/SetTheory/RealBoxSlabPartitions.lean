module

public import Foundation.FirstOrder.SetTheory.RealBoxSlabSums
public import Foundation.FirstOrder.SetTheory.FiniteIncrementPartitions

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A finite sequence of coordinate cuts supplies a finite disjoint partition
and an enumerated sum of its slab volumes, including empty slabs. -/
theorem exists_realBoxSlabPartition {n N a b U L k : V}
    (hn : n ∈ (ω : V)) (hN : N ∈ (ω : V)) (hk : k ∈ n)
    (ha : a ∈ realCoordinateSpace n)
    (hU : U ∈ realCoordinateSpace n ^ (ω : V))
    (hL : L ∈ realCoordinateSpace n ^ (ω : V))
    (hStart : (U ‘ (0 : V)) ‘ k = a ‘ k)
    (hAt : ∀ m ∈ (ω : V), (U ‘ m) ‘ k = (L ‘ m) ‘ k)
    (hFixedU : ∀ m ∈ (ω : V), ∀ i ∈ n, i ≠ k → (U ‘ m) ‘ i = b ‘ i)
    (hFixedL : ∀ m ∈ (ω : V), ∀ i ∈ n, i ≠ k → (L ‘ m) ‘ i = a ‘ i)
    (hLower : ∀ m ∈ N, realLE (a ‘ k) ((U ‘ m) ‘ k))
    (hIncreasing : ∀ m ∈ N, realLE ((U ‘ m) ‘ k) ((U ‘ (succ m)) ‘ k)) :
    ∃ D ∈ realHalfOpenBoxes n ^ (ω : V),
      (∀ m ∈ (ω : V), D ‘ m = realHalfOpenBox n (L ‘ m) (U ‘ (succ m))) ∧
      IsFinite (D “ N) ∧ ⋃ˢ (D “ N) = realHalfOpenBox n a (U ‘ N) ∧
      (∀ A ∈ D “ N, ∀ B ∈ D “ N, A ≠ B → A ∩ B = ∅) ∧
      (∀ i ∈ N, ∀ j ∈ N, i ≠ j → D ‘ i ∩ D ‘ j = ∅) ∧
      ∃ s p, IsRealPartialSumSequence s p ∧
        (∀ m ∈ N, s ‘ m = realBoxVolume n (L ‘ m) (U ‘ (succ m))) ∧
        p ‘ N = realBoxVolume n a (U ‘ N) := by
  have hUv : ∀ m ∈ (ω : V), U ‘ m ∈ realCoordinateSpace n := fun m hm ↦
    range_subset_of_mem_function hU _ (value_mem_range hU hm)
  have hLv : ∀ m ∈ (ω : V), L ‘ m ∈ realCoordinateSpace n := fun m hm ↦
    range_subset_of_mem_function hL _ (value_mem_range hL hm)
  let F := fun m : V ↦ realHalfOpenBox n a (U ‘ m)
  let G := fun m : V ↦ realHalfOpenBox n (L ‘ m) (U ‘ (succ m))
  have hFd : ℒₛₑₜ-function₁[V] F := Language.DefinableFunction₃.comp
    (F := realHalfOpenBox) (.const n) (.const a)
    (Language.DefinableFunction₂.comp (F := value) (.const U) (.projection 0))
  have hGd : ℒₛₑₜ-function₁[V] G := Language.DefinableFunction₃.comp
    (F := realHalfOpenBox) (.const n)
    (Language.DefinableFunction₂.comp (F := value) (.const L) (.projection 0))
    (Language.DefinableFunction₂.comp (F := value) (.const U)
      (Language.DefinableFunction₁.comp (F := succ) (.projection 0)))
  obtain ⟨C, hC, hCg⟩ := graph_exists_mem_function_of_definableFunction ω
    (realHalfOpenBoxes n) F hFd (fun m hm ↦
      mem_realHalfOpenBoxes.mpr (Or.inr ⟨a, ha, U ‘ m, hUv m hm, rfl⟩))
  obtain ⟨D, hD, hDg⟩ := graph_exists_mem_function_of_definableFunction ω
    (realHalfOpenBoxes n) G hGd (fun m hm ↦
      mem_realHalfOpenBoxes.mpr (Or.inr ⟨L ‘ m, hLv m hm, U ‘ (succ m),
        hUv (succ m) (ω_succ_closed hm), rfl⟩))
  have hCv : ∀ m ∈ (ω : V), C ‘ m = F m := fun m hm ↦
    value_eq_of_kpair_mem hC ((hCg m hm _).mpr rfl)
  have hDv : ∀ m ∈ (ω : V), D ‘ m = G m := fun m hm ↦
    value_eq_of_kpair_mem hD ((hDg m hm _).mpr rfl)
  have hZero : C ‘ (0 : V) = ∅ := by
    rw [hCv 0 zero_mem_ω]
    apply realHalfOpenBox_eq_empty_of_bad_coordinate hk
    rw [hStart]
    intro hlt
    exact realLT_not_reverse_realLE hlt (realLE_refl hlt.1)
  have hStep : ∀ m ∈ N, C ‘ m ∪ D ‘ m = C ‘ (succ m) ∧ C ‘ m ∩ D ‘ m = ∅ := by
    intro m hm
    have hmω := IsOrdinal.ω.transitive _ hN _ hm
    have hsω := ω_succ_closed hmω
    rw [hCv m hmω, hDv m hmω, hCv (succ m) hsω]
    apply realHalfOpenBox_coordinate_partition hk (hAt m hmω) (hLower m hm) (hIncreasing m hm)
    intro i hi hik
    exact ⟨(hFixedU m hmω i hi hik).trans (hFixedU (succ m) hsω i hi hik).symm,
      hFixedL m hmω i hi hik⟩
  obtain ⟨_, hFinite, hUnion, hDisjoint⟩ := finite_disjoint_increment_partition hD hN hZero hStep
  refine ⟨D, hD, hDv, hFinite, ?_, hDisjoint,
    finite_disjoint_increment_positions hD hN hZero hStep, ?_⟩
  · exact hUnion.trans (hCv N hN)
  · exact exists_realBoxSlabSum hn hN hk ha hU hL hStart hAt hFixedU hFixedL hLower hIncreasing

end LO.FirstOrder.SetTheory
