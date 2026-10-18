module

public import Foundation.FirstOrder.SetTheory.GeneratedSigmaAlgebra
public import Foundation.FirstOrder.SetTheory.CountableChoiceSelection
public import Foundation.FirstOrder.SetTheory.BorelHierarchy

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A Borel separator contains A and its relative complement contains B. -/
def BorelSeparated (T A B : V) : Prop :=
  ∃ C ∈ borelSets T, A ⊆ C ∧ B ⊆ Topology.space T \ C

instance BorelSeparated.definable : ℒₛₑₜ-relation₃[V] BorelSeparated := by
  unfold BorelSeparated
  definability

theorem BorelSeparated.symm {T A B : V} (h : BorelSeparated T A B) :
    BorelSeparated T B A := by
  obtain ⟨C, hC, hAC, hBC⟩ := h
  have hCX := (borelSets_isSigmaAlgebra T).1.subset_space C hC
  refine ⟨Topology.space T \ C, (borelSets_isSigmaAlgebra T).1.compl_mem C hC, hBC, ?_⟩
  rwa [relativeComplement_involutive hCX]

theorem BorelSeparated.mono {T A B A' B' : V} (h : BorelSeparated T A B)
    (hA : A' ⊆ A) (hB : B' ⊆ B) : BorelSeparated T A' B' := by
  obtain ⟨C, hC, hAC, hBC⟩ := h
  exact ⟨C, hC, subset_trans hA hAC, subset_trans hB hBC⟩

/-- Countable choice selects Borel separators; their union separates the
countable union of the left-hand sets from the fixed right-hand set. -/
theorem borelSeparated_sUnion_left (hCC : HasCountableChoice V) {T H B : V}
    (hCount : H ≤# (ω : V)) (hB : B ⊆ Topology.space T)
    (hSep : ∀ A ∈ H, BorelSeparated T A B) :
    BorelSeparated T (⋃ˢ H) B := by
  obtain ⟨f, hf, hChosen⟩ := hCC.select_definable_relation hCount
    (fun A C ↦ A ⊆ C ∧ B ⊆ Topology.space T \ C) (by definability) (by
      intro A hA
      exact hSep A hA)
  have hRange : range f ⊆ borelSets T := range_subset_of_mem_function hf
  have hUnion : ⋃ˢ range f ∈ borelSets T :=
    (borelSets_isSigmaAlgebra T).2 (range f) hRange
      (range_cardLE_omega_of_mem_function_of_cardLE_omega hCount hf)
  refine ⟨⋃ˢ range f, hUnion, ?_, ?_⟩
  · intro x hx
    obtain ⟨A, hA, hxA⟩ := mem_sUnion_iff.mp hx
    exact mem_sUnion_iff.mpr ⟨f ‘ A, value_mem_range hf hA, (hChosen A hA).1 x hxA⟩
  · intro x hx
    refine mem_sdiff_iff.mpr ⟨hB x hx, ?_⟩
    intro hxU
    obtain ⟨C, hC, hxC⟩ := mem_sUnion_iff.mp hxU
    obtain ⟨A, hAC⟩ := mem_range_iff.mp hC
    have hA := (mem_of_mem_functions hf hAC).1
    have he := value_eq_of_kpair_mem hf hAC
    exact (mem_sdiff_iff.mp ((hChosen A hA).2 x hx)).2 (by simpa only [he] using hxC)

/-- Pairwise Borel separation survives taking countable unions on both
sides. No dependent choice is used. -/
theorem borelSeparated_sUnions (hCC : HasCountableChoice V) {T H K : V}
    (hH : H ≤# (ω : V)) (hK : K ≤# (ω : V))
    (hHX : ∀ A ∈ H, A ⊆ Topology.space T)
    (hKX : ∀ B ∈ K, B ⊆ Topology.space T)
    (hSep : ∀ A ∈ H, ∀ B ∈ K, BorelSeparated T A B) :
    BorelSeparated T (⋃ˢ H) (⋃ˢ K) := by
  apply borelSeparated_sUnion_left hCC hH
  · intro x hx
    obtain ⟨B, hB, hxB⟩ := mem_sUnion_iff.mp hx
    exact hKX B hB x hxB
  · intro A hA
    exact (borelSeparated_sUnion_left hCC hK (hHX A hA)
      (fun B hB ↦ (hSep A hA B hB).symm)).symm

/-- Inseparable countable unions have an inseparable pair of pieces. -/
theorem exists_not_borelSeparated_of_sUnions (hCC : HasCountableChoice V) {T H K : V}
    (hH : H ≤# (ω : V)) (hK : K ≤# (ω : V))
    (hHX : ∀ A ∈ H, A ⊆ Topology.space T)
    (hKX : ∀ B ∈ K, B ⊆ Topology.space T)
    (hNot : ¬ BorelSeparated T (⋃ˢ H) (⋃ˢ K)) :
    ∃ A ∈ H, ∃ B ∈ K, ¬ BorelSeparated T A B := by
  classical
  by_contra hNone
  apply hNot (borelSeparated_sUnions hCC hH hK hHX hKX ?_)
  intro A hA B hB
  by_contra hAB
  exact hNone ⟨A, hA, B, hB, hAB⟩

/-- An open set containing the left set and avoiding the right set is
already a Borel separator. -/
theorem IsTopologicalSpace.borelSeparated_of_open {T A B U : V}
    (hT : IsTopologicalSpace T) (hU : U ∈ Topology.topology T)
    (hA : A ⊆ U) (hB : B ⊆ Topology.space T \ U) : BorelSeparated T A B :=
  ⟨U, hT.open_mem_borelSets hU, hA, hB⟩

end LO.FirstOrder.SetTheory
