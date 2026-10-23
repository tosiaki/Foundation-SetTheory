module

public import Foundation.FirstOrder.SetTheory.InternalSetHFEncoding

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A native finite hierarchy stage is itself hereditarily finite.
Its index need not be an externally standard natural number. -/
theorem cumulativeHierarchy_mem_cumulativeHierarchy_omega_of_mem_omega {n : V}
    (hn : n ∈ (ω : V)) : cumulativeHierarchy n ∈ cumulativeHierarchy (ω : V) :=
  cumulativeHierarchy_mem_of_mem IsOrdinal.ω hn

/-- Hereditary finiteness gives a native natural rank, not an external
natural-number representation of that rank. -/
theorem rank_mem_omega_of_mem_cumulativeHierarchy_omega {x : V}
    (hx : x ∈ cumulativeHierarchy (ω : V)) : rank x ∈ (ω : V) :=
  rank_mem_of_mem_cumulativeHierarchy IsOrdinal.ω hx

/-- A supplied native function with finite domain has its range inside
any limit stage containing all its values. No ranks or witnesses are
selected for the individual values. -/
theorem IsFunction.range_mem_cumulativeHierarchy_of_finite_domain {κ f : V}
    (hf : IsFunction f) (hκ : IsLimitOrdinal κ) (hFinite : IsFinite (domain f))
    (hValues : ∀ x ∈ domain f, f ‘ x ∈ cumulativeHierarchy κ) :
    range f ∈ cumulativeHierarchy κ := by
  apply hκ.mem_cumulativeHierarchy_of_finite_subset (hf.range_isFinite hFinite)
  intro y hy
  obtain ⟨x,hxy⟩ := mem_range_iff.mp hy
  have hValue : f ‘ x = y := value_eq_of_kpair_mem hf.mem_function hxy
  exact hValue ▸ hValues x (mem_domain_of_kpair_mem hxy)

/-- The corresponding graph bound needs the domain itself in the stage,
in addition to finiteness and pointwise membership of its values. -/
theorem IsFunction.mem_cumulativeHierarchy_of_finite_domain {κ f : V}
    (hf : IsFunction f) (hκ : IsLimitOrdinal κ)
    (hDomain : domain f ∈ cumulativeHierarchy κ) (hFinite : IsFinite (domain f))
    (hValues : ∀ x ∈ domain f, f ‘ x ∈ cumulativeHierarchy κ) :
    f ∈ cumulativeHierarchy κ :=
  hf.mem_cumulativeHierarchy_of_domain_range hκ hDomain
    (hf.range_mem_cumulativeHierarchy_of_finite_domain hκ hFinite hValues)

/-- Restricting a definable class function to an HF domain gives an HF
range whenever all its values there are HF. The graph is already supplied
by native Replacement; this does not choose a family of value witnesses. -/
theorem classFunctionRestriction_range_mem_cumulativeHierarchy_omega
    (G : V → V) (hG : ℒₛₑₜ-function₁[V] G) {A : V}
    (hA : A ∈ cumulativeHierarchy (ω : V))
    (hValues : ∀ x ∈ A, G x ∈ cumulativeHierarchy (ω : V)) :
    range (classFunctionRestriction G hG A) ∈ cumulativeHierarchy (ω : V) := by
  have hf := classFunctionRestriction.isFunction G hG A
  apply hf.range_mem_cumulativeHierarchy_of_finite_domain isLimitOrdinal_omega
  · simpa only [domain_classFunctionRestriction] using isFinite_of_mem_cumulativeHierarchy_omega hA
  · intro x hx
    have hxA : x ∈ A := by simpa only [domain_classFunctionRestriction] using hx
    have hValue : (classFunctionRestriction G hG A) ‘ x = G x :=
      value_eq_of_kpair_mem hf.mem_function (kpair_mem_classFunctionRestriction.mpr ⟨hxA,rfl⟩)
    exact hValue.symm ▸ hValues x hxA

/-- The entire restricted native graph, not only its range, is HF.
Pointwise HF membership suffices; no external enumeration, standardness
or object-level choice assumption is used. -/
theorem classFunctionRestriction_mem_cumulativeHierarchy_omega
    (G : V → V) (hG : ℒₛₑₜ-function₁[V] G) {A : V}
    (hA : A ∈ cumulativeHierarchy (ω : V))
    (hValues : ∀ x ∈ A, G x ∈ cumulativeHierarchy (ω : V)) :
    classFunctionRestriction G hG A ∈ cumulativeHierarchy (ω : V) := by
  apply (classFunctionRestriction.isFunction G hG A).mem_cumulativeHierarchy_of_domain_range
    isLimitOrdinal_omega
  · simpa only [domain_classFunctionRestriction] using hA
  · exact classFunctionRestriction_range_mem_cumulativeHierarchy_omega G hG hA hValues

end LO.FirstOrder.SetTheory
