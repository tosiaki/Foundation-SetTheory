module

public import Foundation.FirstOrder.SetTheory.ConstructibleCondensation
public import Foundation.FirstOrder.SetTheory.SuslinTreeCuts

@[expose] public section
namespace LO.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A membership collapse fixes a named subset of a transitive part of its
source. The source itself need not be transitive, or even extensional. -/
theorem setMembershipCollapseMap_eq_self_of_subset_transitive {H T x : V}
    (hT : IsTransitive T) (hTH : T ⊆ H) (hx : x ∈ H) (hxT : x ⊆ T) :
    setMembershipCollapseMap H x = x := by
  have hFix (y : V) (hy : y ∈ T) : setMembershipCollapseMap H y = y :=
    transitiveCollapse_eq_self_on_transitive_subclass
      (fun z : V ↦ z ∈ H) (fun z : V ↦ z ∈ T) (by definability) (by definability)
      (fun a ha b hb ↦ hT.transitive a ha b hb) hTH y hy
  apply mem_ext
  intro z
  rw [mem_setMembershipCollapseMap hx]
  constructor
  · rintro ⟨y, _, hy, rfl⟩
    rwa [hFix y (hxT y hy)]
  · intro hz
    exact ⟨z, hTH z (hxT z hz), hz, (hFix z (hxT z hz)).symm⟩

/-- On an extensional set, the membership collapse preserves cardinality.
Its definable map restricts to an actual bijection, without choice. -/
theorem setMembershipCollapse_cardEQ {H : V}
    (hH : IsExtensionalClass (fun x : V ↦ x ∈ H)) : H ≋ setMembershipCollapse H := by
  let f := classFunctionRestriction (setMembershipCollapseMap H)
    (setMembershipCollapseMap.definable H) H
  have hf : f ∈ setMembershipCollapse H ^ H := by
    simpa only [f, domain_classFunctionRestriction, setMembershipCollapse] using
      (IsFunction.mem_function f)
  apply CardEQ.of_bijective (f := f)
  refine ⟨hf, ?_, rfl⟩
  intro a b z ha hb
  obtain ⟨haH, hza⟩ := kpair_mem_classFunctionRestriction.mp ha
  obtain ⟨hbH, hzb⟩ := kpair_mem_classFunctionRestriction.mp hb
  exact (setMembershipCollapse_isClassMembershipIso H hH).injective a haH b hbH
    (hza.symm.trans hzb)

/-- A small elementary subset of a limit constructible stage collapses to
a stage of index strictly below the Hartogs ordinal of its size bound. -/
theorem IsInternalSetElementarySubset.exists_collapse_stage_mem_hartogs
    {H δ K : V} (hH : IsInternalSetElementarySubset H (constructibleHierarchy δ))
    (hδ : IsLimitOrdinal δ) (hSize : H ≤# K) :
    ∃ β ∈ hartogs K, IsLimitOrdinal β ∧ setMembershipCollapse H = constructibleHierarchy β := by
  obtain ⟨β, hβ, _, he⟩ := hH.collapse_exists_limit_constructibleHierarchy hδ
  have hEq := setMembershipCollapse_cardEQ (hH.isExtensional (constructibleHierarchy_isTransitive hδ.1))
  rw [he] at hEq
  have hBound := (cardLE_of_subset (ordinal_subset_constructibleHierarchy hβ.1)).trans
    (hEq.ge.trans hSize)
  exact ⟨β, hβ.1.mem_hartogs_of_cardLE hBound, hβ, he⟩

end LO.FirstOrder.SetTheory
