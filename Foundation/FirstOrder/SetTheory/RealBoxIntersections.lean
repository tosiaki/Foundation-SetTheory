module

public import Foundation.FirstOrder.SetTheory.RealHalfOpenBoxes

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Intersect boxes by taking coordinatewise maxima of lower endpoints
and minima of upper endpoints. Dedekind-cut union and intersection give
these operations directly, without choosing endpoints. -/
theorem exists_realHalfOpenBox_intersection {I a b c d : V}
    (ha : a ∈ realCoordinateSpace I) (hb : b ∈ realCoordinateSpace I)
    (hc : c ∈ realCoordinateSpace I) (hd : d ∈ realCoordinateSpace I) :
    ∃ l ∈ realCoordinateSpace I, ∃ u ∈ realCoordinateSpace I,
      (∀ i ∈ I, l ‘ i = (a ‘ i) ∪ (c ‘ i)) ∧
      (∀ i ∈ I, u ‘ i = (b ‘ i) ∩ (d ‘ i)) ∧
      realHalfOpenBox I a b ∩ realHalfOpenBox I c d = realHalfOpenBox I l u := by
  have hR {f i : V} (hf : f ∈ realCoordinateSpace I) (hi : i ∈ I) : f ‘ i ∈ (reals : V) :=
    range_subset_of_mem_function hf _ (value_mem_range hf hi)
  obtain ⟨l, hl, hlg⟩ := graph_exists_mem_function_of_definableFunction
    I reals (fun i ↦ (a ‘ i) ∪ (c ‘ i)) (by definability)
    (fun _ hi ↦ real_union_mem_reals (hR ha hi) (hR hc hi))
  obtain ⟨u, hu, hug⟩ := graph_exists_mem_function_of_definableFunction
    I reals (fun i ↦ (b ‘ i) ∩ (d ‘ i)) (by definability)
    (fun _ hi ↦ real_inter_mem_reals (hR hb hi) (hR hd hi))
  have hlv i hi : l ‘ i = (a ‘ i) ∪ (c ‘ i) :=
    value_eq_of_kpair_mem hl ((hlg i hi _).mpr rfl)
  have huv i hi : u ‘ i = (b ‘ i) ∩ (d ‘ i) :=
    value_eq_of_kpair_mem hu ((hug i hi _).mpr rfl)
  refine ⟨l, hl, u, hu, hlv, huv, ?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨hx1, hx2⟩ := mem_inter_iff.mp hx
    obtain ⟨hxR, hxAB⟩ := mem_realHalfOpenBox.mp hx1
    have hxCD := (mem_realHalfOpenBox.mp hx2).2
    refine mem_realHalfOpenBox.mpr ⟨hxR, ?_⟩
    intro i hi
    rw [hlv i hi, huv i hi, ← realHalfOpenInterval_inter
      (hR ha hi) (hR hb hi) (hR hc hi) (hR hd hi)]
    exact mem_inter_iff.mpr ⟨hxAB i hi, hxCD i hi⟩
  · intro hx
    obtain ⟨hxR, hxLU⟩ := mem_realHalfOpenBox.mp hx
    have hBoth (i : V) (hi : i ∈ I) : x ‘ i ∈ realHalfOpenInterval (a ‘ i) (b ‘ i) ∧
        x ‘ i ∈ realHalfOpenInterval (c ‘ i) (d ‘ i) := by
      have h := hxLU i hi
      rw [hlv i hi, huv i hi, ← realHalfOpenInterval_inter
        (hR ha hi) (hR hb hi) (hR hc hi) (hR hd hi)] at h
      exact mem_inter_iff.mp h
    exact mem_inter_iff.mpr ⟨mem_realHalfOpenBox.mpr ⟨hxR, fun i hi ↦ (hBoth i hi).1⟩,
      mem_realHalfOpenBox.mpr ⟨hxR, fun i hi ↦ (hBoth i hi).2⟩⟩

theorem realHalfOpenBoxes_inter_mem {I K L : V}
    (hK : K ∈ realHalfOpenBoxes I) (hL : L ∈ realHalfOpenBoxes I) :
    K ∩ L ∈ realHalfOpenBoxes I := by
  rcases mem_realHalfOpenBoxes.mp hK with rfl | ⟨a, ha, b, hb, rfl⟩
  · simpa only [empty_inter] using realHalfOpenBoxes_empty_mem I
  rcases mem_realHalfOpenBoxes.mp hL with rfl | ⟨c, hc, d, hd, rfl⟩
  · simpa only [inter_empty] using realHalfOpenBoxes_empty_mem I
  obtain ⟨l, hl, u, hu, _, _, hEq⟩ := exists_realHalfOpenBox_intersection ha hb hc hd
  exact mem_realHalfOpenBoxes.mpr (Or.inr ⟨l, hl, u, hu, hEq⟩)

end LO.FirstOrder.SetTheory
