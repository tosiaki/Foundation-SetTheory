module

public import Foundation.FirstOrder.SetTheory.InternalSetHFDecode
public import Foundation.FirstOrder.SetTheory.InternalSetCodeNameGrammar
public import Foundation.FirstOrder.SetTheory.InternalSetFiniteWitnessBounds

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Every native finite hierarchy stage is internally finite. The stage
index need not be an externally standard natural number. -/
theorem isFinite_cumulativeHierarchy_of_mem_omega {n : V} (hn : n ∈ (ω : V)) :
    IsFinite (cumulativeHierarchy n) := by
  apply naturalNumber_induction (P := fun n ↦ IsFinite (cumulativeHierarchy n))
    (by definability) ?_ ?_ n hn
  · change IsFinite (cumulativeHierarchy (0 : V))
    rw [cumulativeHierarchy_zero]
    exact IsFinite.of_mem_ω empty_mem_ω
  · intro i hi ih
    rw [cumulativeHierarchy_succ (IsOrdinal.nat hi)]
    exact ih.power

/-- Hereditarily finite native sets are finite without decoding their
rank or cardinality as external natural numbers. -/
theorem isFinite_of_mem_cumulativeHierarchy_omega {p : V}
    (hp : p ∈ cumulativeHierarchy (ω : V)) : IsFinite p := by
  obtain ⟨n,hn,hSub⟩ := exists_subset_stage_of_mem_cumulativeHierarchy IsOrdinal.ω hp
  exact IsFinite.of_subset hSub (isFinite_cumulativeHierarchy_of_mem_omega hn)

/-- Finite insertion is represented by a pair node for any definable
adjunction decoder. Only the two witnesses at the current induction step
are used; no function choosing codes for a family is constructed. -/
theorem exists_codeTree_preimage_of_finite (D : V → V)
    (hD : ℒₛₑₜ-function₁[V] D) (hEmpty : D ∅ = ∅)
    (hPair : ∀ x y, D ⟨x,y⟩ₖ = insert (D x) (D y))
    {F : V} (hF : IsFinite F)
    (hEach : ∀ x ∈ F, ∃ c, IsInternalSetCodeTree c ∧ D c = x) :
    ∃ c, IsInternalSetCodeTree c ∧ D c = F := by
  letI := hD
  have hAll := finiteSet_induction
    (P := fun F : V ↦ (∀ x ∈ F, ∃ c, IsInternalSetCodeTree c ∧ D c = x) →
      ∃ c, IsInternalSetCodeTree c ∧ D c = F) (by definability) ?_ ?_ hF
  · exact hAll hEach
  · intro _hEach
    exact ⟨∅, .nat empty_mem_ω, hEmpty⟩
  · intro x S ih hEach
    obtain ⟨cx,hcx,hx⟩ := hEach x (mem_insert.mpr (Or.inl rfl))
    obtain ⟨cS,hcS,hS⟩ := ih (fun y hy ↦ hEach y (mem_insert.mpr (Or.inr hy)))
    refine ⟨⟨cx,cS⟩ₖ,hcx.kpair hcS,?_⟩
    rw [hPair, hx, hS]

/-- Native membership induction and finite insertion suffice to encode
every member of Vω. No well-ordering, canonical enumeration or family
choice of representations is required. -/
theorem exists_codeTree_preimage_of_mem_cumulativeHierarchy_omega (D : V → V)
    (hD : ℒₛₑₜ-function₁[V] D) (hEmpty : D ∅ = ∅)
    (hPair : ∀ x y, D ⟨x,y⟩ₖ = insert (D x) (D y))
    {p : V} (hp : p ∈ cumulativeHierarchy (ω : V)) :
    ∃ c, IsInternalSetCodeTree c ∧ D c = p := by
  letI := hD
  have hAll : ∀ p : V, p ∈ cumulativeHierarchy (ω : V) →
      ∃ c, IsInternalSetCodeTree c ∧ D c = p := by
    apply membership_induction_on_class
      (fun p ↦ p ∈ cumulativeHierarchy (ω : V))
      (fun p ↦ ∃ c, IsInternalSetCodeTree c ∧ D c = p)
      (by definability) (by definability)
      (fun p hp q hq ↦ isLimitOrdinal_omega.transitive_cumulativeHierarchy.transitive p hp q hq)
    intro p hp ih
    exact exists_codeTree_preimage_of_finite D hD hEmpty hPair
      (isFinite_of_mem_cumulativeHierarchy_omega hp) ih
  exact hAll p hp

theorem exists_internalSetHFDecode_code_of_mem_cumulativeHierarchy_omega {p : V}
    (hp : p ∈ cumulativeHierarchy (ω : V)) :
    ∃ c, IsInternalSetCodeTree c ∧ internalSetHFDecode c = p :=
  exists_codeTree_preimage_of_mem_cumulativeHierarchy_omega internalSetHFDecode
    internalSetHFDecode.definable internalSetHFDecode_empty internalSetHFDecode_kpair hp

/-- The image of the certified coding domain is exactly Vω; codes and
decoded objects are deliberately not identified with one another. -/
theorem exists_internalSetHFDecode_code_iff (p : V) :
    (∃ c, IsInternalSetCodeTree c ∧ internalSetHFDecode c = p) ↔
      p ∈ cumulativeHierarchy (ω : V) := by
  constructor
  · rintro ⟨c,_hc,rfl⟩
    exact internalSetHFDecode_mem_cumulativeHierarchy_omega c
  · exact exists_internalSetHFDecode_code_of_mem_cumulativeHierarchy_omega

theorem IsInternalSetSequent.exists_hfDecode_code {Γ : V} (hΓ : IsInternalSetSequent Γ) :
    ∃ c, IsInternalSetCodeTree c ∧ internalSetHFDecode c = Γ :=
  exists_internalSetHFDecode_code_of_mem_cumulativeHierarchy_omega hΓ.mem_cumulativeHierarchy_omega

/-- This encodes an actual native proof graph, including internally
nonstandard finite proofs, rather than only quotations of external lists. -/
theorem IsInternalSetTaitDerivation.exists_hfDecode_code {T d : V}
    (hd : IsInternalSetTaitDerivation T d) :
    ∃ c, IsInternalSetCodeTree c ∧ internalSetHFDecode c = d :=
  exists_internalSetHFDecode_code_of_mem_cumulativeHierarchy_omega hd.mem_cumulativeHierarchy_omega

end LO.FirstOrder.SetTheory
