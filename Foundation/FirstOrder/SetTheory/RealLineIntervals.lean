module

public import Foundation.FirstOrder.SetTheory.RealLineCoordinates
public import Foundation.FirstOrder.SetTheory.RealBoxSideLengths

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- The scalar half-open interval is exactly the corresponding native box. -/
theorem realLineEmbedding_image_halfOpenInterval {a b : V}
    (ha : a ∈ (reals : V)) (hb : b ∈ (reals : V)) :
    ((realLineEmbedding : V) “ (realHalfOpenInterval a b)) =
      realHalfOpenBox (1 : V) (realLinePoint a) (realLinePoint b) := by
  ext p
  constructor
  · intro hp
    obtain ⟨x, hx, hxp⟩ := mem_image_iff.mp hp
    obtain ⟨_, hpSpace, rfl⟩ := kpair_mem_realLineEmbedding.mp hxp
    refine mem_realHalfOpenBox.mpr ⟨hpSpace, ?_⟩
    intro i hi
    have hi0 : i = (0 : V) := by simpa only [one_def, mem_singleton_iff] using hi
    subst i
    rw [realLinePoint_value (mem_realHalfOpenInterval.mp hx).1,
      realLinePoint_value ha, realLinePoint_value hb]
    exact hx
  · intro hp
    obtain ⟨hpSpace, hpEach⟩ := mem_realHalfOpenBox.mp hp
    have hx : p ‘ (0 : V) ∈ (reals : V) :=
      range_subset_of_mem_function hpSpace _ (value_mem_range hpSpace zero_mem_one)
    have hxI := hpEach (0 : V) zero_mem_one
    rw [realLinePoint_value ha, realLinePoint_value hb] at hxI
    exact mem_image_iff.mpr ⟨p ‘ (0 : V), hxI,
      kpair_mem_realLineEmbedding.mpr ⟨hx, hpSpace, realLinePoint_representation hpSpace⟩⟩

/-- Native one-dimensional box volume is the clipped scalar interval length,
uniformly for ordered, coincident, and reversed endpoints. -/
theorem realLineBoxVolume {a b : V}
    (ha : a ∈ (reals : V)) (hb : b ∈ (reals : V)) :
    realBoxVolume (1 : V) (realLinePoint a) (realLinePoint b) =
      realHalfOpenSideLength a b := by
  have h := realBoxVolume_successor_of_prefix (n := (0 : V))
    (c := (∅ : V)) (d := (∅ : V)) zero_mem_ω
    (realLinePoint_mem ha) (realLinePoint_mem hb) realEmptyTuple_mem
    (fun i hi ↦ False.elim (not_mem_empty hi))
    (fun i hi ↦ False.elim (not_mem_empty hi))
  rw [realBoxVolume_zero_dimension realEmptyTuple_mem realEmptyTuple_mem,
    realLinePoint_value ha, realLinePoint_value hb,
    realMul_one_left (realHalfOpenSideLength_mem_reals ha hb)] at h
  exact h

end LO.FirstOrder.SetTheory
