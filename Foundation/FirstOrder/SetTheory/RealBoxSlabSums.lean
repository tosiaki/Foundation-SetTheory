module

public import Foundation.FirstOrder.SetTheory.RealBoxCoordinatePartition
public import Foundation.FirstOrder.SetTheory.RealFiniteSumTelescoping

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Successive cuts in one coordinate give a finite sum of slab volumes.
The initial prefix box is empty; repeated cuts and empty slabs are allowed.
Endpoint sequences are padded beyond N, where their cut positions are irrelevant. -/
theorem exists_realBoxSlabSum {n N a b U L k : V}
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
    ∃ s p, IsRealPartialSumSequence s p ∧
      (∀ m ∈ N, s ‘ m = realBoxVolume n (L ‘ m) (U ‘ (succ m))) ∧
      p ‘ N = realBoxVolume n a (U ‘ N) := by
  have hUv : ∀ m ∈ (ω : V), U ‘ m ∈ realCoordinateSpace n := fun m hm ↦
    range_subset_of_mem_function hU _ (value_mem_range hU hm)
  have hLv : ∀ m ∈ (ω : V), L ‘ m ∈ realCoordinateSpace n := fun m hm ↦
    range_subset_of_mem_function hL _ (value_mem_range hL hm)
  let F := fun m : V ↦ realBoxVolume n a (U ‘ m)
  let G := fun m : V ↦ realBoxVolume n (L ‘ m) (U ‘ (succ m))
  have hFd : ℒₛₑₜ-function₁[V] F := Language.DefinableFunction₃.comp
    (F := realBoxVolume) (.const n) (.const a)
    (Language.DefinableFunction₂.comp (F := value) (.const U) (.projection 0))
  have hGd : ℒₛₑₜ-function₁[V] G := Language.DefinableFunction₃.comp
    (F := realBoxVolume) (.const n)
    (Language.DefinableFunction₂.comp (F := value) (.const L) (.projection 0))
    (Language.DefinableFunction₂.comp (F := value) (.const U)
      (Language.DefinableFunction₁.comp (F := succ) (.projection 0)))
  obtain ⟨v, hv, hvg⟩ := graph_exists_mem_function_of_definableFunction ω reals F hFd
    (fun m hm ↦ realBoxVolume_mem_reals hn ha (hUv m hm))
  obtain ⟨s, hs, hsg⟩ := graph_exists_mem_function_of_definableFunction ω reals G hGd
    (fun m hm ↦ realBoxVolume_mem_reals hn (hLv m hm) (hUv (succ m) (ω_succ_closed hm)))
  have hvv : ∀ m ∈ (ω : V), v ‘ m = F m := fun m hm ↦
    value_eq_of_kpair_mem hv ((hvg m hm _).mpr rfl)
  have hsv : ∀ m ∈ (ω : V), s ‘ m = G m := fun m hm ↦
    value_eq_of_kpair_mem hs ((hsg m hm _).mpr rfl)
  have hZero : v ‘ (0 : V) = realZero := by
    rw [hvv 0 zero_mem_ω]
    apply realBoxVolume_empty
    apply realHalfOpenBox_eq_empty_of_bad_coordinate hk
    rw [hStart]
    intro hlt
    exact realLT_not_reverse_realLE hlt (realLE_refl hlt.1)
  have hStep : ∀ m ∈ N, v ‘ (succ m) = realAdd (v ‘ m) (s ‘ m) := by
    intro m hm
    have hmω := IsOrdinal.ω.transitive _ hN _ hm
    have hsmω := ω_succ_closed hmω
    rw [hvv (succ m) hsmω, hvv m hmω, hsv m hmω]
    apply realBoxVolume_coordinate_cut hn hk ha (hUv (succ m) hsmω)
      (hUv m hmω) (hLv m hmω) (hAt m hmω) (hLower m hm) (hIncreasing m hm)
    intro i hi hik
    exact ⟨(hFixedU m hmω i hi hik).trans (hFixedU (succ m) hsmω i hi hik).symm,
      hFixedL m hmω i hi hik⟩
  obtain ⟨p, hp⟩ := exists_realPartialSumSequence hs
  refine ⟨s, p, hp, ?_, ?_⟩
  · intro m hm
    exact hsv m (IsOrdinal.ω.transitive _ hN _ hm)
  · rw [hp.prefix_of_zero_increments hv hN hZero hStep, hvv N hN]

end LO.FirstOrder.SetTheory
