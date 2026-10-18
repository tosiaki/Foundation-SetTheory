module

public import Foundation.FirstOrder.SetTheory.RealHalfOpenIntervals

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Coordinate tuples indexed by I; natural-number I gives R^n. -/
noncomputable def realCoordinateSpace (I : V) : V := (reals : V) ^ I

instance realCoordinateSpace.definable : ℒₛₑₜ-function₁[V] realCoordinateSpace := by
  unfold realCoordinateSpace; definability

/-- Products of bounded intervals [a_i,b_i). -/
noncomputable def realHalfOpenBox (I a b : V) : V :=
  {x ∈ realCoordinateSpace I; ∀ i ∈ I, x ‘ i ∈ realHalfOpenInterval (a ‘ i) (b ‘ i)}

@[simp] theorem mem_realHalfOpenBox {I a b x : V} :
    x ∈ realHalfOpenBox I a b ↔ x ∈ realCoordinateSpace I ∧
      ∀ i ∈ I, x ‘ i ∈ realHalfOpenInterval (a ‘ i) (b ‘ i) := mem_sep_iff

instance realHalfOpenBox.definable : ℒₛₑₜ-function₃[V] realHalfOpenBox := by
  have hd : ℒₛₑₜ-relation₄[V] (fun K I a b ↦ ∀ x,
    x ∈ K ↔ x ∈ realCoordinateSpace I ∧
      ∀ i ∈ I, x ‘ i ∈ realHalfOpenInterval (a ‘ i) (b ‘ i)) := by definability
  apply hd.of_iff
  intro v
  change v 0 = realHalfOpenBox (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff, mem_realHalfOpenBox]

theorem realHalfOpenBox_subset_space (I a b : V) :
    realHalfOpenBox I a b ⊆ realCoordinateSpace I :=
  fun _ hx ↦ (mem_realHalfOpenBox.mp hx).1

/-- Nonemptiness has a canonical witness: the lower endpoint tuple.
Consequently even this arbitrary-index product requires no choice. -/
theorem realHalfOpenBox_nonempty_iff {I a b : V}
    (ha : a ∈ realCoordinateSpace I) :
    IsNonempty (realHalfOpenBox I a b) ↔ ∀ i ∈ I, realLT (a ‘ i) (b ‘ i) := by
  constructor
  · rintro ⟨x, hx⟩ i hi
    have hxI := mem_realHalfOpenInterval.mp ((mem_realHalfOpenBox.mp hx).2 i hi)
    exact realLT_of_realLE_of_realLT hxI.2.1 hxI.2.2
  · intro h
    refine ⟨a, mem_realHalfOpenBox.mpr ⟨ha, ?_⟩⟩
    intro i hi
    exact mem_realHalfOpenInterval.mpr ⟨(h i hi).1, realLE_refl (h i hi).1, h i hi⟩

theorem realHalfOpenBox_eq_empty_of_bad_coordinate {I a b i : V}
    (hi : i ∈ I) (hBad : ¬ realLT (a ‘ i) (b ‘ i)) :
    realHalfOpenBox I a b = ∅ := by
  ext x
  constructor
  · intro hx
    have hxi := mem_realHalfOpenInterval.mp ((mem_realHalfOpenBox.mp hx).2 i hi)
    exact False.elim (hBad (realLT_of_realLE_of_realLT hxi.2.1 hxi.2.2))
  · intro hx; exact False.elim (not_mem_empty hx)

theorem realHalfOpenBox_empty_dimension (a b : V) :
    realHalfOpenBox ∅ a b = realCoordinateSpace (∅ : V) := by
  ext x
  simp only [mem_realHalfOpenBox]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun _ hi ↦ False.elim (not_mem_empty hi)⟩⟩

/-- Explicitly include the empty set, also in dimension zero where the
empty coordinate product is a singleton rather than empty. -/
noncomputable def realHalfOpenBoxes (I : V) : V :=
  {K ∈ ℘ (realCoordinateSpace I); K = ∅ ∨
    ∃ a ∈ realCoordinateSpace I, ∃ b ∈ realCoordinateSpace I, K = realHalfOpenBox I a b}

@[simp] theorem mem_realHalfOpenBoxes {I K : V} :
    K ∈ realHalfOpenBoxes I ↔ K = ∅ ∨
      ∃ a ∈ realCoordinateSpace I, ∃ b ∈ realCoordinateSpace I, K = realHalfOpenBox I a b := by
  simp only [realHalfOpenBoxes, mem_sep_iff, mem_power_iff]
  constructor
  · exact fun h ↦ h.2
  · intro h
    refine ⟨?_, h⟩
    rcases h with rfl | ⟨a, _, b, _, rfl⟩
    · exact empty_subset _
    · exact realHalfOpenBox_subset_space I a b

theorem realHalfOpenBoxes_empty_mem (I : V) : (∅ : V) ∈ realHalfOpenBoxes I :=
  mem_realHalfOpenBoxes.mpr (Or.inl rfl)

end LO.FirstOrder.SetTheory
