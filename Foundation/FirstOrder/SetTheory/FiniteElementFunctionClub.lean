module

public import Foundation.FirstOrder.SetTheory.FiniteSubsetFunctionClub

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Closure under an element-valued function on finite subsets, including ∅. -/
def IsClosedUnderFiniteElementFunction (f a : V) : Prop :=
  ∀ s ∈ finiteSubsets a, f ‘ s ∈ a

instance IsClosedUnderFiniteElementFunction.definable :
    ℒₛₑₜ-relation[V] IsClosedUnderFiniteElementFunction := by
  unfold IsClosedUnderFiniteElementFunction
  definability

noncomputable def finiteElementFunctionClosedSets (f X κ : V) : V :=
  sep (subsetsBelowCardinality X κ)
    (fun a ↦ IsClosedUnderFiniteElementFunction f a) (by definability)

@[simp] theorem mem_finiteElementFunctionClosedSets {f X κ a : V} :
    a ∈ finiteElementFunctionClosedSets f X κ ↔
      a ∈ subsetsBelowCardinality X κ ∧ IsClosedUnderFiniteElementFunction f a := mem_sep_iff

instance finiteElementFunctionClosedSets.definable :
    ℒₛₑₜ-function₃[V] finiteElementFunctionClosedSets := by
  have hd : ℒₛₑₜ-relation₄[V] (fun C f X κ ↦ ∀ a, a ∈ C ↔
      a ∈ subsetsBelowCardinality X κ ∧ IsClosedUnderFiniteElementFunction f a) := by definability
  apply hd.of_iff
  intro v
  change v 0 = finiteElementFunctionClosedSets (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff, mem_finiteElementFunctionClosedSets]

/-- Singleton-valued replacement turns element closure into set closure. -/
theorem exists_singleton_finiteSubsetFunction (hAC : HasChoice V) {f X κ : V}
    (hκ : IsCardinal κ) (hω : (ω : V) ∈ κ) (hf : f ∈ X ^ (finiteSubsets X)) :
    ∃ g ∈ (subsetsBelowCardinality X κ) ^ (finiteSubsets X),
      (∀ s ∈ finiteSubsets X, g ‘ s = {f ‘ s}) ∧
      finiteSubsetFunctionClosedSets g X κ = finiteElementFunctionClosedSets f X κ := by
  have hVal (s : V) (hs : s ∈ finiteSubsets X) :
      ({f ‘ s} : V) ∈ subsetsBelowCardinality X κ := by
    have hv := range_subset_of_mem_function hf _ (value_mem_range hf hs)
    have hFin := IsFinite.singleton (f ‘ s)
    exact (hAC.mem_subsetsBelowCardinality_iff hκ).mpr
      ⟨fun x hx ↦ (mem_singleton_iff.mp hx).symm ▸ hv,
        hFin.cardLE_of_omega_subset (hκ.1.transitive _ hω),
        hFin.not_cardLE_of_omega_subset (hκ.1.transitive _ hω)⟩
  obtain ⟨g, hg, hgg⟩ := graph_exists_mem_function_of_definableFunction
    (finiteSubsets X) (subsetsBelowCardinality X κ) (fun s ↦ ({f ‘ s} : V))
    (by definability) hVal
  have hgv (s : V) (hs : s ∈ finiteSubsets X) : g ‘ s = {f ‘ s} :=
    value_eq_of_kpair_mem hg ((hgg s hs _).mpr rfl)
  refine ⟨g, hg, hgv, ?_⟩
  apply mem_ext
  intro a
  simp only [mem_finiteSubsetFunctionClosedSets, mem_finiteElementFunctionClosedSets]
  constructor
  · rintro ⟨ha, hc⟩
    refine ⟨ha, fun s hs ↦ ?_⟩
    have he := hgv s (finiteSubsets_mono (mem_subsetsBelowCardinality.mp ha).1 s hs)
    exact hc s hs _ (he.symm ▸ (by simp : f ‘ s ∈ ({f ‘ s} : V)))
  · rintro ⟨ha, hc⟩
    refine ⟨ha, fun s hs x hx ↦ ?_⟩
    have he := hgv s (finiteSubsets_mono (mem_subsetsBelowCardinality.mp ha).1 s hs)
    exact (mem_singleton_iff.mp (he ▸ hx)).symm ▸ hc s hs

theorem finiteElementFunctionClosedSets_club (hAC : HasChoice V) {f X κ : V}
    (hκ : IsCardinal κ) (hr : IsRegular κ) (hω : (ω : V) ∈ κ)
    (hf : f ∈ X ^ (finiteSubsets X)) :
    IsClubInSmallSubsets (finiteElementFunctionClosedSets f X κ) X κ := by
  obtain ⟨g, hg, _, he⟩ := exists_singleton_finiteSubsetFunction hAC hκ hω hf
  exact he ▸ finiteSubsetFunctionClosedSets_club hAC hκ hr hω hg

/-- The empty finite input forces every closed set to be nonempty. -/
theorem IsClosedUnderFiniteElementFunction.nonempty {f a : V}
    (ha : IsClosedUnderFiniteElementFunction f a) : IsNonempty a :=
  ⟨f ‘ ∅, ha ∅ (mem_finiteSubsets.mpr ⟨empty_subset a, IsFinite.of_mem_ω zero_mem_ω⟩)⟩

theorem nonempty_of_mem_finiteElementFunctions {f X : V}
    (hf : f ∈ X ^ (finiteSubsets X)) : IsNonempty X :=
  ⟨f ‘ ∅, range_subset_of_mem_function hf _ (value_mem_range hf
    (mem_finiteSubsets.mpr ⟨empty_subset X, IsFinite.of_mem_ω zero_mem_ω⟩))⟩

end LO.FirstOrder.SetTheory
