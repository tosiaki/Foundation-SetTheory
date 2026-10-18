module

public import Foundation.FirstOrder.SetTheory.RealBoxVolumeFunction
public import Foundation.FirstOrder.SetTheory.RealFiniteProductSplitting

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

private theorem side_length_split {a b t : V} (ha : a ∈ (reals : V))
    (hb : b ∈ (reals : V)) (ht : t ∈ (reals : V)) :
    realAdd b (realNeg a) = realAdd (realAdd t (realNeg a)) (realAdd b (realNeg t)) := by
  have hna := realNeg_mem_reals ha
  have hnt := realNeg_mem_reals ht
  symm
  calc
    realAdd (realAdd t (realNeg a)) (realAdd b (realNeg t)) =
        realAdd (realNeg a) (realAdd t (realAdd (realNeg t) b)) := by
      rw [realAdd_comm ht hna, realAdd_comm hb hnt,
        realAdd_assoc hna ht (realAdd_mem_reals hnt hb)]
    _ = realAdd (realNeg a) b := by
      rw [← realAdd_assoc ht hnt hb, realAdd_right_neg ht, realAdd_zero_left hb]
    _ = realAdd b (realNeg a) := realAdd_comm hna hb

/-- Volume is additive when a nonempty box is split at an interior coordinate.
u is the left upper endpoint and l the right lower endpoint. -/
theorem realBoxVolume_coordinate_split {n a b u l k : V}
    (hn : n ∈ (ω : V)) (hk : k ∈ n)
    (ha : a ∈ realCoordinateSpace n) (hb : b ∈ realCoordinateSpace n)
    (hu : u ∈ realCoordinateSpace n) (hl : l ∈ realCoordinateSpace n)
    (hAB : realHalfOpenBox n a b ≠ ∅)
    (hAU : realHalfOpenBox n a u ≠ ∅)
    (hLB : realHalfOpenBox n l b ≠ ∅)
    (hAt : u ‘ k = l ‘ k)
    (hOff : ∀ i ∈ n, i ≠ k → u ‘ i = b ‘ i ∧ l ‘ i = a ‘ i) :
    realBoxVolume n a b = realAdd (realBoxVolume n a u) (realBoxVolume n l b) := by
  obtain ⟨f, hf, hfv, hfp⟩ : ∃ f, f ∈ (reals : V) ^ (ω : V) ∧
      (∀ i ∈ n, f ‘ i = realAdd (b ‘ i) (realNeg (a ‘ i))) ∧
      HasRealFiniteProduct f n (realBoxVolume n a b) := by
    rcases realBoxVolume_spec hn ha hb with ⟨he, _⟩ | ⟨_, f, hf, hfv, hfp⟩
    · exact False.elim (hAB he)
    · exact ⟨f, hf, hfv, hfp⟩
  obtain ⟨g, hg, hgv, hgp⟩ : ∃ g, g ∈ (reals : V) ^ (ω : V) ∧
      (∀ i ∈ n, g ‘ i = realAdd (u ‘ i) (realNeg (a ‘ i))) ∧
      HasRealFiniteProduct g n (realBoxVolume n a u) := by
    rcases realBoxVolume_spec hn ha hu with ⟨he, _⟩ | ⟨_, g, hg, hgv, hgp⟩
    · exact False.elim (hAU he)
    · exact ⟨g, hg, hgv, hgp⟩
  obtain ⟨h, hh, hhv, hhp⟩ : ∃ h, h ∈ (reals : V) ^ (ω : V) ∧
      (∀ i ∈ n, h ‘ i = realAdd (b ‘ i) (realNeg (l ‘ i))) ∧
      HasRealFiniteProduct h n (realBoxVolume n l b) := by
    rcases realBoxVolume_spec hn hl hb with ⟨he, _⟩ | ⟨_, h, hh, hhv, hhp⟩
    · exact False.elim (hLB he)
    · exact ⟨h, hh, hhv, hhp⟩
  apply hfp.split hgp hhp hk
  · rw [hfv k hk, hgv k hk, hhv k hk, ← hAt]
    exact side_length_split
      (range_subset_of_mem_function ha _ (value_mem_range ha hk))
      (range_subset_of_mem_function hb _ (value_mem_range hb hk))
      (range_subset_of_mem_function hu _ (value_mem_range hu hk))
  · intro i hi hik
    obtain ⟨hui, hli⟩ := hOff i hi hik
    rw [hfv i hi, hgv i hi, hhv i hi, hui, hli]
    exact ⟨rfl, rfl⟩

end LO.FirstOrder.SetTheory
