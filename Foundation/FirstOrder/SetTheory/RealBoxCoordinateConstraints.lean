module

public import Foundation.FirstOrder.SetTheory.RealBoxFirstFailure

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Impose interval bounds only on a specified subset of coordinates. -/
noncomputable def realCoordinateConstraint (I J a b : V) : V :=
  {x ∈ realCoordinateSpace I; ∀ j ∈ J, x ‘ j ∈ realHalfOpenInterval (a ‘ j) (b ‘ j)}

@[simp] theorem mem_realCoordinateConstraint {I J a b x : V} :
    x ∈ realCoordinateConstraint I J a b ↔ x ∈ realCoordinateSpace I ∧
      ∀ j ∈ J, x ‘ j ∈ realHalfOpenInterval (a ‘ j) (b ‘ j) := mem_sep_iff

instance realCoordinateConstraint.definable : ℒₛₑₜ-function₄[V] realCoordinateConstraint := by
  have hd : ℒₛₑₜ-relation₅[V] (fun K I J a b ↦ ∀ x,
    x ∈ K ↔ x ∈ realCoordinateSpace I ∧
      ∀ j ∈ J, x ‘ j ∈ realHalfOpenInterval (a ‘ j) (b ‘ j)) := by definability
  apply hd.of_iff
  intro v
  change v 0 = realCoordinateConstraint (v 1) (v 2) (v 3) (v 4) ↔ _
  simp only [mem_ext_iff, mem_realCoordinateConstraint]

/-- Coordinate restrictions preserve boxes. The unchanged coordinates
retain their old endpoints; restricted coordinates use max/min bounds. -/
theorem exists_realHalfOpenBox_coordinateRestriction {I J a b c d : V}
    (hJ : J ⊆ I) (ha : a ∈ realCoordinateSpace I) (hb : b ∈ realCoordinateSpace I)
    (hc : c ∈ realCoordinateSpace I) (hd : d ∈ realCoordinateSpace I) :
    ∃ l ∈ realCoordinateSpace I, ∃ u ∈ realCoordinateSpace I,
      realHalfOpenBox I a b ∩ realCoordinateConstraint I J c d = realHalfOpenBox I l u := by
  classical
  let F : V → V := fun i ↦ if i ∈ J then (a ‘ i) ∪ (c ‘ i) else a ‘ i
  let G : V → V := fun i ↦ if i ∈ J then (b ‘ i) ∩ (d ‘ i) else b ‘ i
  have hFd : ℒₛₑₜ-function₁[V] F := by
    have h : ℒₛₑₜ-relation[V] (fun y i ↦ (i ∈ J ∧ y = (a ‘ i) ∪ (c ‘ i)) ∨
      (i ∉ J ∧ y = a ‘ i)) := by definability
    apply h.of_iff; intro v
    change v 0 = F (v 1) ↔ _
    dsimp [F]; split_ifs <;> simp_all
  have hGd : ℒₛₑₜ-function₁[V] G := by
    have h : ℒₛₑₜ-relation[V] (fun y i ↦ (i ∈ J ∧ y = (b ‘ i) ∩ (d ‘ i)) ∨
      (i ∉ J ∧ y = b ‘ i)) := by definability
    apply h.of_iff; intro v
    change v 0 = G (v 1) ↔ _
    dsimp [G]; split_ifs <;> simp_all
  have hR {f i : V} (hf : f ∈ realCoordinateSpace I) (hi : i ∈ I) : f ‘ i ∈ (reals : V) :=
    range_subset_of_mem_function hf _ (value_mem_range hf hi)
  obtain ⟨l, hl, hlg⟩ := graph_exists_mem_function_of_definableFunction I reals F hFd (by
    intro i hi; dsimp [F]; split_ifs
    · exact real_union_mem_reals (hR ha hi) (hR hc hi)
    · exact hR ha hi)
  obtain ⟨u, hu, hug⟩ := graph_exists_mem_function_of_definableFunction I reals G hGd (by
    intro i hi; dsimp [G]; split_ifs
    · exact real_inter_mem_reals (hR hb hi) (hR hd hi)
    · exact hR hb hi)
  have hlv i hi : l ‘ i = F i := value_eq_of_kpair_mem hl ((hlg i hi _).mpr rfl)
  have huv i hi : u ‘ i = G i := value_eq_of_kpair_mem hu ((hug i hi _).mpr rfl)
  have hCoord (x i : V) (hi : i ∈ I) :
      x ‘ i ∈ realHalfOpenInterval (l ‘ i) (u ‘ i) ↔
      x ‘ i ∈ realHalfOpenInterval (a ‘ i) (b ‘ i) ∧
        (i ∈ J → x ‘ i ∈ realHalfOpenInterval (c ‘ i) (d ‘ i)) := by
    rw [hlv i hi, huv i hi]
    by_cases hiJ : i ∈ J
    · simp only [F, G, if_pos hiJ, ← realHalfOpenInterval_inter
        (hR ha hi) (hR hb hi) (hR hc hi) (hR hd hi), mem_inter_iff, hiJ, true_implies]
    · simp only [F, G, if_neg hiJ, hiJ, false_implies, and_true]
  refine ⟨l, hl, u, hu, ?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨hxB, hxC⟩ := mem_inter_iff.mp hx
    obtain ⟨hxR, hxAB⟩ := mem_realHalfOpenBox.mp hxB
    have hxCD := (mem_realCoordinateConstraint.mp hxC).2
    exact mem_realHalfOpenBox.mpr ⟨hxR, fun i hi ↦
      (hCoord x i hi).mpr ⟨hxAB i hi, fun hiJ ↦ hxCD i hiJ⟩⟩
  · intro hx
    obtain ⟨hxR, hxLU⟩ := mem_realHalfOpenBox.mp hx
    exact mem_inter_iff.mpr ⟨mem_realHalfOpenBox.mpr ⟨hxR,
      fun i hi ↦ ((hCoord x i hi).mp (hxLU i hi)).1⟩,
      mem_realCoordinateConstraint.mpr ⟨hxR, fun i hi ↦
        ((hCoord x i (hJ i hi)).mp (hxLU i (hJ i hi))).2 hi⟩⟩

theorem realHalfOpenBoxes_coordinateRestriction_mem {I J K c d : V}
    (hJ : J ⊆ I) (hK : K ∈ realHalfOpenBoxes I)
    (hc : c ∈ realCoordinateSpace I) (hd : d ∈ realCoordinateSpace I) :
    K ∩ realCoordinateConstraint I J c d ∈ realHalfOpenBoxes I := by
  rcases mem_realHalfOpenBoxes.mp hK with rfl | ⟨a, ha, b, hb, rfl⟩
  · simpa only [empty_inter] using realHalfOpenBoxes_empty_mem I
  obtain ⟨l, hl, u, hu, hEq⟩ := exists_realHalfOpenBox_coordinateRestriction hJ ha hb hc hd
  exact mem_realHalfOpenBoxes.mpr (Or.inr ⟨l, hl, u, hu, hEq⟩)

end LO.FirstOrder.SetTheory
