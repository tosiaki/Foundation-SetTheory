module

public import Foundation.FirstOrder.SetTheory.InternalChoiceConsistencyReduction
public import Foundation.FirstOrder.SetTheory.ContinuousTransitiveWitnessClosure

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Internally finite proof support is already in an earlier stage of a
continuous chain. No uniform choice of proof lines or witnesses is used. -/
theorem IsContinuousTransitiveChain.provable_iff_exists_fragment {F : V → V}
    (hF : IsContinuousTransitiveChain F) (hDef : ℒₛₑₜ-function₁[V] F)
    {δ T Γ : V} (hδ : IsLimitOrdinal δ) (hT : T ⊆ F δ) :
    InternalSetTaitProvable T Γ ↔ ∃ i ∈ δ, InternalSetTaitProvable (T ∩ F i) Γ := by
  constructor
  · intro h
    obtain ⟨B,hBT,hfin,hB⟩ := internalSetTaitProvable_iff_exists_finite_subtheory.mp h
    obtain ⟨i,hi,hBi⟩ := hF.captures_finite hDef hδ hfin (subset_trans hBT hT)
    exact ⟨i,hi,hB.mono (fun x hx ↦ mem_inter_iff.mpr ⟨hBT x hx,hBi x hx⟩)⟩
  · rintro ⟨_,_,h⟩
    exact h.mono (fun _ hx ↦ (mem_inter_iff.mp hx).1)

/-- T is consistent iff every cut of T at a native finite rank is
consistent. This quantifies over the model's ω, not external naturals. -/
theorem internalSetTaitConsistent_iff_all_rankFragments {T : V}
    (hT : T ⊆ cumulativeHierarchy (ω : V)) : InternalSetTaitConsistent T ↔
      ∀ n ∈ (ω : V), InternalSetTaitConsistent (T ∩ cumulativeHierarchy n) := by
  constructor
  · exact fun h _ _ ↦ h.anti (fun _ hx ↦ (mem_inter_iff.mp hx).1)
  · intro h hp
    obtain ⟨n,hn,hnp⟩ := (cumulativeHierarchy_isContinuousTransitiveChain.provable_iff_exists_fragment
      cumulativeHierarchy.definable isLimitOrdinal_omega hT).mp hp
    exact h n hn hnp

/-- A single object-language quantifier over all finite-rank cuts. -/
def internalSetFiniteRankConsistency (theory : Semisentence ℒₛₑₜ 1) : Sentence ℒₛₑₜ := f“
  ∀ T, !theory T → ∀ n ∈ !isω, ∀ H, !IsCumulativeHierarchyValue.dfn H n →
    !InternalSetTaitConsistent.dfn (!inter.dfn T H)”

theorem models_internalSetFiniteRankConsistency (theory : Semisentence ℒₛₑₜ 1) (T : V)
    [ℒₛₑₜ-function₀[V] T via theory] : V ⊧ₘ internalSetFiniteRankConsistency theory ↔
      ∀ n ∈ (ω : V), InternalSetTaitConsistent (T ∩ cumulativeHierarchy n) := by
  simp [internalSetFiniteRankConsistency,models_iff,IsCumulativeHierarchyValue]
  constructor
  · intro h n hn
    exact h n hn (IsOrdinal.nat hn)
  · intro h n hn _
    exact h n hn

theorem zf_proves_setZFCConsistency_iff_all_rankFragments :
    𝗭𝗙 ⊢ setZFCConsistency ⭤ internalSetFiniteRankConsistency internalSetZFCAxioms.dfn := by
  apply provable_of_models.{0} 𝗭𝗙
  intro M _ _ _
  letI : M ⊧ₘ* 𝗭 := models_of_subtheory (inferInstanceAs (M ⊧ₘ* 𝗭𝗙))
  apply (Semantics.models_iff ..).mpr
  change (M ⊧ₘ setZFCConsistency) ↔ M ⊧ₘ internalSetFiniteRankConsistency internalSetZFCAxioms.dfn
  rw [models_setZFCConsistency_iff,models_internalSetFiniteRankConsistency _ (internalSetZFCAxioms : M)]
  exact internalSetTaitConsistent_iff_all_rankFragments internalSetZFCAxioms_subset_cumulativeHierarchy_omega

end LO.FirstOrder.SetTheory
