module

public import Foundation.FirstOrder.SetTheory.InternalSetFiniteWitnessBounds
public import Foundation.FirstOrder.SetTheory.InternalSetTaitMonotonicity

@[expose] public section
namespace LO.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A rule reads its theory only at formulas occurring in its conclusion. -/
theorem IsInternalSetTaitRule.of_axioms_on_sequent {T U H Γ : V}
    (h : IsInternalSetTaitRule T H Γ) (hU : ∀ p ∈ Γ, p ∈ T → p ∈ U) :
    IsInternalSetTaitRule U H Γ := by
  refine ⟨h.1, ?_⟩
  rcases h.2 with hId | hAx | hOther
  · exact Or.inl hId
  · obtain ⟨p, hp, hpT⟩ := hAx
    exact Or.inr (Or.inl ⟨p, hp, hU p hp hpT⟩)
  · exact Or.inr (Or.inr hOther)

/-- The same derivation is valid after discarding all axioms that never
occur in its sequents. Its length need only be internally finite. -/
theorem IsInternalSetTaitDerivation.restrict_axioms {T d : V}
    (hd : IsInternalSetTaitDerivation T d) :
    IsInternalSetTaitDerivation (T ∩ ⋃ˢ range d) d := by
  letI := hd.isFunction
  refine ⟨hd.1, hd.2.1, fun i hi ↦ ?_⟩
  apply (hd.step hi).of_axioms_on_sequent
  intro p hp hpT
  exact mem_inter_iff.mpr ⟨hpT, mem_sUnion_iff.mpr
    ⟨d ‘ i, value_mem_range (IsFunction.mem_function d) hi, hp⟩⟩

theorem IsInternalSetTaitDerivation.finite_axiom_support {T d : V}
    (hd : IsInternalSetTaitDerivation T d) : IsFinite (T ∩ ⋃ˢ range d) := by
  apply IsFinite.of_subset (fun _ hp ↦ (mem_inter_iff.mp hp).2)
  apply (hd.isFunction.range_isFinite (IsFinite.of_mem_ω hd.domain_mem_omega)).sUnion
  exact fun Γ hΓ ↦ (hd.sequents hΓ).1

/-- Finitary character of the native proof calculus, including in
ω-nonstandard models. No enumeration or choice of axiom witnesses is needed. -/
theorem internalSetTaitProvable_iff_exists_finite_subtheory {T Γ : V} :
    InternalSetTaitProvable T Γ ↔
      ∃ F : V, F ⊆ T ∧ IsFinite F ∧ InternalSetTaitProvable F Γ := by
  constructor
  · rintro ⟨d, hd, hΓ⟩
    exact ⟨T ∩ ⋃ˢ range d, fun _ hp ↦ (mem_inter_iff.mp hp).1,
      hd.finite_axiom_support, d, hd.restrict_axioms, hΓ⟩
  · rintro ⟨F, hFT, _, hF⟩
    exact hF.mono hFT

theorem internalSetTaitConsistent_iff_finite_subtheories {T : V} :
    InternalSetTaitConsistent T ↔
      ∀ F : V, F ⊆ T → IsFinite F → InternalSetTaitConsistent F := by
  refine ⟨fun h _ hFT _ ↦ h.anti hFT, ?_⟩
  intro h hp
  obtain ⟨F, hFT, hfin, hpF⟩ := internalSetTaitProvable_iff_exists_finite_subtheory.mp hp
  exact h F hFT hfin hpF

end LO.FirstOrder.SetTheory
