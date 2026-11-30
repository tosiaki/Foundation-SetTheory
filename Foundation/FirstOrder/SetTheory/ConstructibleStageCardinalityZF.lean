module

public import Foundation.FirstOrder.SetTheory.ConstructibleStageCardinality
public import Foundation.FirstOrder.SetTheory.ConstructibleWellOrderChoice
public import Foundation.FirstOrder.SetTheory.TransitiveSetCardinality

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- Being a bijection is absolute for a specified graph in a transitive
submodel: no closure under the ambient power set is needed. -/
theorem bijective_subtype_iff {U : Set V} [Nonempty U] [U ⊧ₘ* 𝗭]
    (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) (f X Y : U) :
    Bijective f X Y ↔ Bijective f.val X.val Y.val := by
  unfold Bijective
  rw [mem_function_subtype_iff hU,injective_subtype_iff hU]
  have hr : range f = Y ↔ range f.val = Y.val := by
    rw [← range_subtype_val hU f]
    exact ⟨congrArg Subtype.val,Subtype.ext⟩
  rw [hr]

variable [V ⊧ₘ* 𝗭𝗙]
attribute [local instance] constructible_modelsZermelo constructible_modelsZF

/-- In ambient ZF the equipollence of an infinite ordinal with its
constructible stage is witnessed by a *constructible* bijection. AC is
used only inside L; neither ambient AC nor correctness about which
ordinals are cardinals is required. -/
theorem exists_constructible_bijection_constructibleHierarchy_of_isOrdinal
    {α : V} (hα : IsOrdinal α) (hω : (ω : V) ⊆ α) :
    ∃ f : V, IsConstructible f ∧ Bijective f (constructibleHierarchy α) α := by
  let αL : Constructible V := ⟨α,isConstructible_of_isOrdinal hα⟩
  letI : Nonempty (constructibleClass (V := V)) := constructibleNonempty
  letI : (constructibleClass (V := V)) ⊧ₘ* 𝗭 := constructible_modelsZermelo
  letI : (constructibleClass (V := V)) ⊧ₘ* 𝗭𝗙 := constructible_modelsZF
  have ho := (isOrdinal_subtype_iff constructibleClass_isTransitive αL).mpr hα
  have hw : (ω : Constructible V) ⊆ αL := by
    apply (subset_subtype_iff constructibleClass_isTransitive (ω : Constructible V) αL).mpr
    simpa only [transitiveSubtype_omega_val constructibleClass_isTransitive isConstructible_omega]
      using hω
  obtain ⟨f,hf⟩ := (constructible_hasChoice.constructibleHierarchy_cardEQ_of_isOrdinal ho hw).exists_bijective
  have hv := (bijective_subtype_iff (U := constructibleClass (V := V))
    constructibleClass_isTransitive f (constructibleHierarchy αL) αL).mp hf
  rw [constructibleHierarchy_in_constructible αL hα] at hv
  exact ⟨f.val,f.property,hv⟩

theorem constructibleHierarchy_cardEQ_of_isOrdinal {α : V} (hα : IsOrdinal α)
    (hω : (ω : V) ⊆ α) : constructibleHierarchy α ≋ α := by
  obtain ⟨_,_,hf⟩ := exists_constructible_bijection_constructibleHierarchy_of_isOrdinal hα hω
  exact CardEQ.of_bijective hf

theorem constructibleHierarchy_cardEQ_of_isCardinal {κ : V} (hκ : IsCardinal κ)
    (hω : (ω : V) ⊆ κ) : constructibleHierarchy κ ≋ κ :=
  constructibleHierarchy_cardEQ_of_isOrdinal hκ.1 hω

end LO.FirstOrder.SetTheory
