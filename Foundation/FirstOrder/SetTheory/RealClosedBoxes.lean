module

public import Foundation.FirstOrder.SetTheory.FiniteCoordinateCompactness
public import Foundation.FirstOrder.SetTheory.RealClosedIntervalCompactness
public import Foundation.FirstOrder.SetTheory.RealHalfOpenBoxes

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A function-coded product of bounded closed real intervals. Natural
number index sets give closed boxes in the native Cartesian power R^n. -/
noncomputable def realClosedBox (I a b : V) : V :=
  {x ∈ realCoordinateSpace I; ∀ i ∈ I, x ‘ i ∈ realClosedInterval (a ‘ i) (b ‘ i)}

@[simp] theorem mem_realClosedBox {I a b x : V} :
    x ∈ realClosedBox I a b ↔ x ∈ realCoordinateSpace I ∧
      ∀ i ∈ I, x ‘ i ∈ realClosedInterval (a ‘ i) (b ‘ i) := mem_sep_iff

instance realClosedBox.definable : ℒₛₑₜ-function₃[V] realClosedBox := by
  have hd : ℒₛₑₜ-relation₄[V] (fun K I a b ↦ ∀ x,
    x ∈ K ↔ x ∈ realCoordinateSpace I ∧
      ∀ i ∈ I, x ‘ i ∈ realClosedInterval (a ‘ i) (b ‘ i)) := by definability
  apply hd.of_iff
  intro v
  change v 0 = realClosedBox (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff, mem_realClosedBox]

theorem realClosedBox_subset_space (I a b : V) :
    realClosedBox I a b ⊆ realCoordinateSpace I :=
  fun _ hx ↦ (mem_realClosedBox.mp hx).1

/-- The lower endpoint tuple is a canonical nonemptiness witness, so this
arbitrary-index statement does not require a product-choice principle. -/
theorem realClosedBox_nonempty_iff {I a b : V} (ha : a ∈ realCoordinateSpace I) :
    IsNonempty (realClosedBox I a b) ↔ ∀ i ∈ I, realLE (a ‘ i) (b ‘ i) := by
  constructor
  · rintro ⟨x, hx⟩ i hi
    have hh := mem_realClosedInterval.mp ((mem_realClosedBox.mp hx).2 i hi)
    exact realLE_trans hh.2.1 hh.2.2
  · intro h
    refine ⟨a, mem_realClosedBox.mpr ⟨ha, ?_⟩⟩
    intro i hi
    exact mem_realClosedInterval.mpr ⟨(h i hi).1, realLE_refl (h i hi).1, h i hi⟩

theorem realClosedBox_eq_empty_of_bad_coordinate {I a b i : V}
    (hi : i ∈ I) (hBad : ¬ realLE (a ‘ i) (b ‘ i)) : realClosedBox I a b = ∅ := by
  ext x
  constructor
  · intro hx
    have hh := mem_realClosedInterval.mp ((mem_realClosedBox.mp hx).2 i hi)
    exact False.elim (hBad (realLE_trans hh.2.1 hh.2.2))
  · intro hx
    exact False.elim (not_mem_empty hx)

theorem realClosedBox_empty_dimension (a b : V) :
    realClosedBox ∅ a b = realCoordinateSpace (∅ : V) := by
  ext x
  simp only [mem_realClosedBox]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun _ hi ↦ False.elim (not_mem_empty hi)⟩⟩

theorem realHalfOpenBox_subset_realClosedBox (I a b : V) :
    realHalfOpenBox I a b ⊆ realClosedBox I a b := by
  intro x hx
  obtain ⟨hxSpace, hValues⟩ := mem_realHalfOpenBox.mp hx
  refine mem_realClosedBox.mpr ⟨hxSpace, ?_⟩
  intro i hi
  obtain ⟨hxi, hLower, hUpper⟩ := mem_realHalfOpenInterval.mp (hValues i hi)
  exact mem_realClosedInterval.mpr ⟨hxi, hLower, realLE_of_realLT hUpper⟩

/-- A closed box fits in a half-open box when its lower faces are inside
and its upper faces have strict clearance from the half-open upper faces. -/
theorem realClosedBox_subset_realHalfOpenBox {I a b c d : V}
    (hLower : ∀ i ∈ I, realLE (c ‘ i) (a ‘ i))
    (hUpper : ∀ i ∈ I, realLT (b ‘ i) (d ‘ i)) :
    realClosedBox I a b ⊆ realHalfOpenBox I c d := by
  intro x hx
  obtain ⟨hxSpace, hValues⟩ := mem_realClosedBox.mp hx
  refine mem_realHalfOpenBox.mpr ⟨hxSpace, ?_⟩
  intro i hi
  obtain ⟨hxi, hax, hxb⟩ := mem_realClosedInterval.mp (hValues i hi)
  exact mem_realHalfOpenInterval.mpr
    ⟨hxi, realLE_trans (hLower i hi) hax, realLT_of_realLE_of_realLT hxb (hUpper i hi)⟩

/-- Bounded closed real boxes are compact in the native finite Cartesian
power topology. Definable replacement builds the coordinate interval family;
finite-coordinate compactness then applies without any choice assumption. -/
theorem realClosedBox_isCompactSubset {n a b : V} (hn : n ∈ (ω : V))
    (ha : a ∈ realCoordinateSpace n) (hb : b ∈ realCoordinateSpace n) :
    IsCompactSubset (topologicalPower (realMetricTopologicalSpace : V) n)
      (realClosedBox n a b) := by
  obtain ⟨K, hK, hGraph⟩ := graph_exists_mem_function_of_definableFunction
    n (℘ (reals : V)) (fun i ↦ realClosedInterval (a ‘ i) (b ‘ i)) (by definability)
    (fun i _ ↦ mem_power_iff.mpr (realClosedInterval_subset_reals (a ‘ i) (b ‘ i)))
  have hValue (i : V) (hi : i ∈ n) : K ‘ i = realClosedInterval (a ‘ i) (b ‘ i) :=
    value_eq_of_kpair_mem hK ((hGraph i hi _).mpr rfl)
  have hKPower : K ∈ (℘ (Topology.space (realMetricTopologicalSpace : V))) ^ n := by
    simpa only [space_realMetricTopologicalSpace] using hK
  have hEach : ∀ i ∈ n, IsCompactSubset (realMetricTopologicalSpace : V) (K ‘ i) := by
    intro i hi
    rw [hValue i hi]
    have hai : a ‘ i ∈ (reals : V) :=
      range_subset_of_mem_function ha _ (value_mem_range ha hi)
    have hbi : b ‘ i ∈ (reals : V) :=
      range_subset_of_mem_function hb _ (value_mem_range hb hi)
    exact realClosedInterval_isCompactSubset hai hbi
  have hCompact := coordinateSubsetProduct_isCompactSubset
    realMetricTopologicalSpace_isTopologicalSpace hn hKPower hEach
  have he : coordinateSubsetProduct (Topology.space (realMetricTopologicalSpace : V)) n K =
      realClosedBox n a b := by
    ext x
    simp only [mem_coordinateSubsetProduct, mem_realClosedBox,
      space_realMetricTopologicalSpace, realCoordinateSpace]
    constructor
    · rintro ⟨hx, hValues⟩
      exact ⟨hx, fun i hi ↦ by simpa only [hValue i hi] using hValues i hi⟩
    · rintro ⟨hx, hValues⟩
      exact ⟨hx, fun i hi ↦ by simpa only [hValue i hi] using hValues i hi⟩
  simpa only [he] using hCompact

end LO.FirstOrder.SetTheory
