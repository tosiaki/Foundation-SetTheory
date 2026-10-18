module

public import Foundation.FirstOrder.SetTheory.RealBoxPartitionEndpoints

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- All endpoints of a nonempty box belong to the specified coordinate-cut set.
The empty box needs no endpoints, regardless of its representation. -/
def HasRealBoxEndpointSupport (n K C : V) : Prop :=
  C = ∅ ∨ ∃ a ∈ realCoordinateSpace n, ∃ b ∈ realCoordinateSpace n,
    C = realHalfOpenBox n a b ∧ a ⊆ K ∧ b ⊆ K

instance HasRealBoxEndpointSupport.definable :
    ℒₛₑₜ-relation₃[V] HasRealBoxEndpointSupport := by
  unfold HasRealBoxEndpointSupport
  definability

omit [V ⊧ₘ* 𝗭𝗙] in
theorem HasRealBoxEndpointSupport.mono {n K L C : V}
    (h : HasRealBoxEndpointSupport n K C) (hKL : K ⊆ L) :
    HasRealBoxEndpointSupport n L C := by
  rcases h with hEmpty | ⟨a, ha, b, hb, hBox, haK, hbK⟩
  · exact Or.inl hEmpty
  · exact Or.inr ⟨a, ha, b, hb, hBox,
      fun z hz ↦ hKL z (haK z hz), fun z hz ↦ hKL z (hbK z hz)⟩

/-- Nonempty boxes have unique endpoints, so support does not depend on the
chosen representation. -/
theorem HasRealBoxEndpointSupport.endpoints {n K C a b : V}
    (h : HasRealBoxEndpointSupport n K C) (hne : C ≠ ∅)
    (ha : a ∈ realCoordinateSpace n) (hb : b ∈ realCoordinateSpace n)
    (hBox : C = realHalfOpenBox n a b) : a ⊆ K ∧ b ⊆ K := by
  rcases h with hEmpty | ⟨c, hc, d, hd, hCD, hcK, hdK⟩
  · exact False.elim (hne hEmpty)
  · obtain ⟨rfl, rfl⟩ := realHalfOpenBox_endpoints_unique hc hd ha hb
      (fun he ↦ hne (hCD.trans he)) (hCD.symm.trans hBox)
    exact ⟨hcK, hdK⟩

omit [V ⊧ₘ* 𝗭𝗙] in
/-- Replacing a coordinate by a supported cut does not introduce new endpoints. -/
theorem realCoordinateReplacement_endpoint_support {n K a u k t : V}
    (ha : a ∈ realCoordinateSpace n) (hu : u ∈ realCoordinateSpace n)
    (haK : a ⊆ K) (hCut : ⟨k, t⟩ₖ ∈ K) (hut : u ‘ k = t)
    (hOff : ∀ i ∈ n, i ≠ k → u ‘ i = a ‘ i) : u ⊆ K := by
  intro z hz
  obtain ⟨i, hi, y, _, rfl⟩ := mem_prod_iff.mp (subset_prod_of_mem_function hu z hz)
  have hy := value_eq_of_kpair_mem hu hz
  by_cases hik : i = k
  · subst i
    have he : y = t := hy.symm.trans hut
    exact he.symm ▸ hCut
  · have hia : a ‘ i = y := (hOff i hi hik).symm.trans hy
    obtain ⟨w, _, hiw⟩ := exists_of_mem_function ha i hi
    have hw : w = y := (value_eq_of_kpair_mem ha hiw).symm.trans hia
    exact haK _ (hw ▸ hiw)

end LO.FirstOrder.SetTheory
