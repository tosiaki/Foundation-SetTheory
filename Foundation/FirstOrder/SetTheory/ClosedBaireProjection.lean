module

public import Foundation.FirstOrder.SetTheory.ContinuousClosedGraph
public import Foundation.FirstOrder.SetTheory.UniversalOpenSet

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- First-coordinate projection, with explicit ambient carriers. -/
noncomputable def firstProjection (R X Y : V) : V :=
  {x ∈ X; ∃ y ∈ Y, ⟨x, y⟩ₖ ∈ R}

instance firstProjection.definable : ℒₛₑₜ-function₃[V] firstProjection := by
  have hd : ℒₛₑₜ-relation₄[V] (fun A R X Y ↦
      ∀ x, x ∈ A ↔ x ∈ X ∧ ∃ y ∈ Y, ⟨x, y⟩ₖ ∈ R) := by definability
  apply hd.of_iff
  intro v
  change v 0 = firstProjection (v 1) (v 2) (v 3) ↔ _
  simp only [firstProjection, mem_ext_iff, mem_sep_iff]

omit [V ⊧ₘ* 𝗭𝗙] in
@[simp] theorem mem_firstProjection {R X Y x : V} :
    x ∈ firstProjection R X Y ↔ x ∈ X ∧ ∃ y ∈ Y, ⟨x, y⟩ₖ ∈ R :=
  mem_sep_iff

/-- Closed projections include the empty set; continuous Baire images do not. -/
def IsClosedBaireProjection (T A : V) : Prop :=
  ∃ C, IsClosed (binaryProductSpace T (baireSpace : V)) C ∧
    firstProjection C (Topology.space T) (Topology.space (baireSpace : V)) = A

theorem baireSpace_isNonempty : IsNonempty (Topology.space (baireSpace : V)) := by
  obtain ⟨f, hf, _⟩ := graph_exists_mem_function_of_definableFunction
    (ω : V) (ω : V) (fun _ ↦ (∅ : V)) (by definability)
    (fun _ _ ↦ (show (∅ : V) ∈ (ω : V) from by simp))
  refine ⟨f, ?_⟩
  rwa [baireSpace_carrier_eq]

omit [V ⊧ₘ* 𝗭𝗙] in
theorem IsClosed.prod_space {T S A : V} (hA : IsClosed T A)
    (hT : IsTopologicalSpace T) (hS : IsTopologicalSpace S) :
    IsClosed (binaryProductSpace T S) (A ×ˢ Topology.space S) := by
  refine ⟨by simpa only [space_binaryProductSpace] using
    prod_subset_prod_of_subset hA.1 (subset_refl _), ?_⟩
  apply mem_binaryProductSpace_of_local_rectangles hT hS
  · intro p hp
    simpa only [space_binaryProductSpace] using (mem_sdiff_iff.mp hp).1
  · intro x hx y hy hxy
    have hxA : x ∉ A := by
      intro hxA
      exact (mem_sdiff_iff.mp hxy).2 (kpair_mem_iff.mpr ⟨hxA, hy⟩)
    refine ⟨Topology.space T \ A, hA.2, Topology.space S,
      hS.space_mem_topology, mem_sdiff_iff.mpr ⟨hx, hxA⟩, hy, ?_⟩
    intro p hp
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_prod_iff.mp hp
    refine mem_sdiff_iff.mpr ⟨?_, ?_⟩
    · rw [space_binaryProductSpace]
      exact kpair_mem_iff.mpr ⟨(mem_sdiff_iff.mp ha).1, hb⟩
    · intro hab
      exact (mem_sdiff_iff.mp ha).2 (kpair_mem_iff.mp hab).1

theorem IsClosed.isClosedBaireProjection {T A : V}
    (hA : IsClosed T A) (hT : IsTopologicalSpace T) :
    IsClosedBaireProjection T A := by
  refine ⟨A ×ˢ Topology.space (baireSpace : V),
    hA.prod_space hT baireSpace_isTopologicalSpace, ?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨_, y, _, hxy⟩ := mem_firstProjection.mp hx
    exact (kpair_mem_iff.mp hxy).1
  · intro hx
    obtain ⟨y, hy⟩ := baireSpace_isNonempty (V := V)
    exact mem_firstProjection.mpr ⟨hA.1 x hx, y, hy, kpair_mem_iff.mpr ⟨hx, hy⟩⟩

omit [V ⊧ₘ* 𝗭𝗙] in
theorem firstProjection_inverse {f X Y : V} (hf : f ∈ X ^ Y) :
    firstProjection (inverse f) X Y = range f := by
  ext x
  constructor
  · intro hx
    obtain ⟨_, y, _, hxy⟩ := mem_firstProjection.mp hx
    exact mem_range_of_kpair_mem (kpair_mem_inverse_iff.mp hxy)
  · intro hx
    obtain ⟨y, hyx⟩ := mem_range_iff.mp hx
    obtain ⟨hy, hxX⟩ := mem_of_mem_functions hf hyx
    exact mem_firstProjection.mpr ⟨hxX, y, hy, kpair_mem_inverse_iff.mpr hyx⟩

/-- Every continuous Baire image in a Hausdorff space is a closed projection,
already in ZF. -/
theorem IsContinuousMap.range_isClosedBaireProjection {f T : V}
    (hf : IsContinuousMap f (baireSpace : V) T)
    (hT : IsTopologicalSpace T) (hHaus : IsHausdorff T) :
    IsClosedBaireProjection T (range f) :=
  ⟨inverse f, hf.inverse_isClosed baireSpace_isTopologicalSpace hT hHaus,
    firstProjection_inverse hf.1⟩

end LO.FirstOrder.SetTheory
