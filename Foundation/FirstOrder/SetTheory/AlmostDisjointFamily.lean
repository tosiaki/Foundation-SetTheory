module

public import Foundation.FirstOrder.SetTheory.PrefixBranches
public import Foundation.FirstOrder.SetTheory.IndependentFamilyTransport

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Almost disjointness for a family of countably infinite subsets of a carrier. -/
def IsCountableAlmostDisjointFamilyOn (A X : V) : Prop :=
  (∀ a ∈ A, a ⊆ X ∧ a ≋ (ω : V)) ∧
    ∀ a ∈ A, ∀ b ∈ A, a ≠ b → IsFinite (a ∩ b)

instance IsCountableAlmostDisjointFamilyOn.definable :
    ℒₛₑₜ-relation[V] IsCountableAlmostDisjointFamilyOn := by
  unfold IsCountableAlmostDisjointFamilyOn
  definability

theorem binary_function_mem_omega_function {f : V} (hf : f ∈ (2 : V) ^ (ω : V)) :
    f ∈ (ω : V) ^ (ω : V) :=
  mem_function_of_mem_function_of_subset hf (IsOrdinal.ω.transitive _ two_mem_ω)

/-- The family of prefix sets of all binary branches has continuum cardinality. -/
theorem exists_continuum_prefix_family : ∃ B : V,
    B ≋ (2 : V) ^ (ω : V) ∧ IsCountableAlmostDisjointFamilyOn B denseSequencePrefixParameters := by
  let X : V := denseSequencePrefixParameters
  let B := {a ∈ ℘ X; ∃ f ∈ (2 : V) ^ (ω : V), a = prefixBranch f}
  have hb f (hf : f ∈ (2 : V) ^ (ω : V)) : prefixBranch f ∈ B :=
    mem_sep_iff.mpr ⟨mem_power_iff.mpr (prefixBranch_subset f), f, hf, rfl⟩
  obtain ⟨e, he, heg⟩ := graph_exists_mem_function_of_definableFunction
    ((2 : V) ^ (ω : V)) B prefixBranch (by definability) hb
  have hi : Injective e := by
    intro f g a hfa hga
    have hf := (mem_of_mem_functions he hfa).1
    have hg := (mem_of_mem_functions he hga).1
    exact prefixBranch_injective (binary_function_mem_omega_function hf)
      (binary_function_mem_omega_function hg)
      (((heg f hf a).mp hfa).symm.trans ((heg g hg a).mp hga))
  have hr : range e = B := by
    apply subset_antisymm (range_subset_of_mem_function he)
    intro a ha
    obtain ⟨_, f, hf, ha⟩ := mem_sep_iff.mp ha
    exact mem_range_of_kpair_mem ((heg f hf a).mpr ha)
  refine ⟨B, (CardEQ.of_bijective ⟨he, hi, hr⟩).symm, ?_, ?_⟩
  · intro a ha
    obtain ⟨_, f, hf, rfl⟩ := mem_sep_iff.mp ha
    exact ⟨prefixBranch_subset f, prefixBranch_cardEQ_omega (binary_function_mem_omega_function hf)⟩
  · intro a ha b hb hab
    obtain ⟨_, f, hf, rfl⟩ := mem_sep_iff.mp ha
    obtain ⟨_, g, hg, rfl⟩ := mem_sep_iff.mp hb
    exact prefixBranch_inter_finite (binary_function_mem_omega_function hf)
      (binary_function_mem_omega_function hg) (fun he ↦ hab (congrArg prefixBranch he))

theorem IsCountableAlmostDisjointFamilyOn.pullback {A X Y e : V}
    (h : IsCountableAlmostDisjointFamilyOn A Y) (he : Bijective e X Y) :
    IsCountableAlmostDisjointFamilyOn (pullbackFamily e X A) X := by
  constructor
  · intro a ha
    obtain ⟨b, hb, rfl⟩ := mem_pullbackFamily.mp ha
    exact ⟨sep_subset, (setPullback_cardEQ he (h.1 b hb).1).trans (h.1 b hb).2⟩
  · intro a ha b hb hab
    obtain ⟨c, hc, rfl⟩ := mem_pullbackFamily.mp ha
    obtain ⟨d, hd, rfl⟩ := mem_pullbackFamily.mp hb
    have hcd : c ≠ d := fun hh ↦ hab (congrArg (setPullback e X) hh)
    have hi : setPullback e X c ∩ setPullback e X d = setPullback e X (c ∩ d) := by
      apply mem_ext_iff.mpr
      intro x
      simp only [mem_inter_iff, mem_setPullback]
      tauto
    rw [hi]
    exact (h.2 c hc d hd hcd).of_cardLE
      (setPullback_cardEQ he (fun x hx ↦ (h.1 c hc).1 x (mem_inter_iff.mp hx).1)).le

/-- In ZF, there is a continuum-sized almost disjoint family of infinite subsets of omega. -/
theorem exists_continuum_almostDisjointFamily : ∃ A : V,
    A ≋ (2 : V) ^ (ω : V) ∧ IsCountableAlmostDisjointFamilyOn A ω := by
  obtain ⟨B, hB, hAD⟩ := exists_continuum_prefix_family (V := V)
  obtain ⟨e, he⟩ := (denseSequencePrefixParameters_cardEQ_omega (V := V)).symm.exists_bijective
  exact ⟨pullbackFamily e ω B,
    (pullbackFamily_cardEQ he (fun b hb ↦ (hAD.1 b hb).1)).trans hB, hAD.pullback he⟩

end LO.FirstOrder.SetTheory
