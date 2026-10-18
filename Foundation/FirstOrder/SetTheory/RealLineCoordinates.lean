module

public import Foundation.FirstOrder.SetTheory.FunctionSuccessorExtension
public import Foundation.FirstOrder.SetTheory.RealHalfOpenBoxes

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A scalar real as a native one-coordinate tuple. -/
noncomputable def realLinePoint (x : V) : V := functionAppend ∅ (0 : V) x

instance realLinePoint.definable : ℒₛₑₜ-function₁[V] realLinePoint := by
  unfold realLinePoint
  definability

omit [V ⊧ₘ* 𝗭𝗙] in
theorem realEmptyTuple_mem : (∅ : V) ∈ realCoordinateSpace (0 : V) := by
  apply mem_function.intro (empty_subset _)
  intro x hx
  exact False.elim (not_mem_empty hx)

omit [V ⊧ₘ* 𝗭𝗙] in
theorem realLinePoint_mem {x : V} (hx : x ∈ (reals : V)) :
    realLinePoint x ∈ realCoordinateSpace (1 : V) :=
  functionAppend_mem_function realEmptyTuple_mem hx

omit [V ⊧ₘ* 𝗭𝗙] in
theorem realLinePoint_value {x : V} (hx : x ∈ (reals : V)) :
    (realLinePoint x) ‘ (0 : V) = x :=
  functionAppend_value_last realEmptyTuple_mem hx

theorem realLinePoint_representation {p : V} (hp : p ∈ realCoordinateSpace (1 : V)) :
    p = realLinePoint (p ‘ (0 : V)) := by
  have hx : p ‘ (0 : V) ∈ (reals : V) :=
    range_subset_of_mem_function hp _ (value_mem_range hp zero_mem_one)
  apply function_ext hp (realLinePoint_mem hx)
  intro i hi y _ hiy
  have hi0 : i = (0 : V) := by simpa only [one_def, mem_singleton_iff] using hi
  subst i
  have hy : p ‘ (0 : V) = y := value_eq_of_kpair_mem hp hiy
  rw [← hy]
  exact mem_insert.mpr (Or.inl rfl)

/-- The canonical internal bijection from scalar reals to native R^1. -/
noncomputable def realLineEmbedding : V :=
  {q ∈ (reals : V) ×ˢ realCoordinateSpace (1 : V);
    kpair.π₂ q = realLinePoint (kpair.π₁ q)}

instance realLineEmbedding.definable : ℒₛₑₜ-predicate[V] (· = (realLineEmbedding : V)) := by
  unfold realLineEmbedding
  definability

omit [V ⊧ₘ* 𝗭𝗙] in
theorem kpair_mem_realLineEmbedding {x p : V} :
    ⟨x, p⟩ₖ ∈ (realLineEmbedding : V) ↔
      x ∈ (reals : V) ∧ p ∈ realCoordinateSpace (1 : V) ∧ p = realLinePoint x := by
  simp only [realLineEmbedding, mem_sep_iff, kpair_mem_iff,
    kpair.π₁_kpair, kpair.π₂_kpair]
  tauto

theorem realLineEmbedding_mem :
    (realLineEmbedding : V) ∈ (realCoordinateSpace (1 : V)) ^ (reals : V) := by
  apply mem_function.intro sep_subset
  intro x hx
  refine ⟨realLinePoint x, kpair_mem_realLineEmbedding.mpr ⟨hx, realLinePoint_mem hx, rfl⟩, ?_⟩
  intro p hp
  exact (kpair_mem_realLineEmbedding.mp hp).2.2

theorem realLineEmbedding_value {x : V} (hx : x ∈ (reals : V)) :
    (realLineEmbedding : V) ‘ x = realLinePoint x :=
  value_eq_of_kpair_mem realLineEmbedding_mem
    (kpair_mem_realLineEmbedding.mpr ⟨hx, realLinePoint_mem hx, rfl⟩)

theorem realLineEmbedding_injective : Injective (realLineEmbedding : V) := by
  intro x z p hxp hzp
  obtain ⟨hx, _, hpx⟩ := kpair_mem_realLineEmbedding.mp hxp
  obtain ⟨hz, _, hpz⟩ := kpair_mem_realLineEmbedding.mp hzp
  calc
    x = (realLinePoint x) ‘ (0 : V) := (realLinePoint_value hx).symm
    _ = (realLinePoint z) ‘ (0 : V) := by rw [← hpx, hpz]
    _ = z := realLinePoint_value hz

theorem realLineEmbedding_bijective :
    Bijective (realLineEmbedding : V) reals (realCoordinateSpace (1 : V)) := by
  refine ⟨realLineEmbedding_mem, realLineEmbedding_injective, ?_⟩
  apply subset_antisymm (range_subset_of_mem_function realLineEmbedding_mem)
  intro p hp
  have hx : p ‘ (0 : V) ∈ (reals : V) :=
    range_subset_of_mem_function hp _ (value_mem_range hp zero_mem_one)
  exact mem_range_iff.mpr ⟨p ‘ (0 : V),
    kpair_mem_realLineEmbedding.mpr ⟨hx, hp, realLinePoint_representation hp⟩⟩

end LO.FirstOrder.SetTheory
