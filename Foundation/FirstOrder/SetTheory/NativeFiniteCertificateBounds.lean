module

public import Foundation.FirstOrder.SetTheory.FiniteDefinableChoice
public import Foundation.FirstOrder.SetTheory.InternalSetHFFunctionBounds

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-! These are native finite set-existence results for a supplied definable
relation. They neither classify its defining formula as bounded nor turn
its truth into a proof. Native finite indices need not be externally
standard, and their elements need not themselves be HF. -/

/-- HF witnesses for a native finite definable family have a common HF
membership bound. Only the index set's native finiteness is needed; the
selected graph need not be HF when its indices are not HF. -/
theorem exists_hf_certificate_bound (P : V → V → Prop)
    (hP : ℒₛₑₜ-relation[V] P) {D : V} (hD : IsFinite D)
    (hTotal : ∀ i ∈ D, ∃ c ∈ cumulativeHierarchy (ω : V), P i c) :
    ∃ B ∈ cumulativeHierarchy (ω : V), ∀ i ∈ D, ∃ c ∈ B, P i c := by
  obtain ⟨f,hf,hValues⟩ := exists_function_on_finite_of_definableRelation hD hP hTotal
  have hRange : range f ∈ cumulativeHierarchy (ω : V) := by
    apply (IsFunction.of_mem hf).range_mem_cumulativeHierarchy_of_finite_domain isLimitOrdinal_omega
    · simpa only [domain_eq_of_mem_function hf] using hD
    · intro i hi
      have hiD : i ∈ D := domain_eq_of_mem_function hf ▸ hi
      exact range_subset_of_mem_function hf _ (value_mem_range hf hiD)
  refine ⟨range f,hRange,?_⟩
  intro i hi
  exact ⟨f ‘ i,value_mem_range hf hi,hValues i hi⟩

/-- When certificate sets can be enlarged by inclusion, the union of a
finite HF witness bound is one HF support accepted at every index. No
family of witnesses or external enumeration is chosen. -/
theorem exists_hf_common_support (P : V → V → Prop)
    (hP : ℒₛₑₜ-relation[V] P) {D : V} (hD : IsFinite D)
    (hMono : ∀ i ∈ D, ∀ C E : V, C ⊆ E → P i C → P i E)
    (hTotal : ∀ i ∈ D, ∃ c ∈ cumulativeHierarchy (ω : V), P i c) :
    ∃ C ∈ cumulativeHierarchy (ω : V), ∀ i ∈ D, P i C := by
  obtain ⟨B,hB,hBound⟩ := exists_hf_certificate_bound P hP hD hTotal
  refine ⟨⋃ˢ B,IsOrdinal.ω.sUnion_mem_cumulativeHierarchy hB,?_⟩
  intro i hi
  obtain ⟨c,hc,hAccepted⟩ := hBound i hi
  apply hMono i hi c (⋃ˢ B) ?_ hAccepted
  intro x hx
  exact mem_sUnion_iff.mpr ⟨c,hc,hx⟩

/-- The common HF support may additionally contain a supplied HF seed
set by inclusion. The relation's monotonicity remains explicit. -/
theorem exists_hf_common_support_extending (P : V → V → Prop)
    (hP : ℒₛₑₜ-relation[V] P) {D S : V} (hD : IsFinite D)
    (hS : S ∈ cumulativeHierarchy (ω : V))
    (hMono : ∀ i ∈ D, ∀ C E : V, C ⊆ E → P i C → P i E)
    (hTotal : ∀ i ∈ D, ∃ c ∈ cumulativeHierarchy (ω : V), P i c) :
    ∃ C ∈ cumulativeHierarchy (ω : V), S ⊆ C ∧ ∀ i ∈ D, P i C := by
  obtain ⟨C,hC,hAccepted⟩ := exists_hf_common_support P hP hD hMono hTotal
  refine ⟨S ∪ C,isLimitOrdinal_omega.union_mem_cumulativeHierarchy hS hC,?_,?_⟩
  · intro x hx
    exact mem_union_iff.mpr (Or.inl hx)
  · intro i hi
    apply hMono i hi C (S ∪ C) ?_ (hAccepted i hi)
    intro x hx
    exact mem_union_iff.mpr (Or.inr hx)

end LO.FirstOrder.SetTheory
