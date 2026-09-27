module

public import Foundation.FirstOrder.SetTheory.KurepaBranchTraces

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

theorem injection_image_eq_iff {e T K A B : V} (he : e ∈ K ^ T) (hi : Injective e)
    (hA : A ⊆ T) (hB : B ⊆ T) : (e “ A) = (e “ B) ↔ A = B := by
  refine ⟨?_, fun hh ↦ hh ▸ rfl⟩
  intro hh
  have hs : ∀ C D, C ⊆ T → D ⊆ T → (e “ C) = (e “ D) → C ⊆ D := by
    intro C D hC _ hCD x hx
    obtain ⟨y, _, hxy⟩ := exists_of_mem_function he x (hC x hx)
    have hym : y ∈ e “ D := hCD ▸ mem_image_of_kpair_mem hx hxy
    obtain ⟨z, hz, hzy⟩ := mem_image_iff.mp hym
    exact (hi x z y hxy hzy).symm ▸ hz
  exact subset_antisymm (hs A B hA hB hh) (hs B A hB hA hh.symm)

theorem injection_preimage_cardLE {e T K α : V} (he : e ∈ K ^ T) (hi : Injective e) :
    {x ∈ T; e ‘ x ∈ α} ≤# α := by
  let X := {x ∈ T; e ‘ x ∈ α}
  obtain ⟨q, hq, hqg⟩ := graph_exists_mem_function_of_definableFunction X α
    (fun x ↦ e ‘ x) (by definability) (fun _ hx ↦ (mem_sep_iff.mp hx).2)
  refine ⟨q, hq, ?_⟩
  intro x y z hxz hyz
  have hx := (mem_of_mem_functions hq hxz).1
  have hy := (mem_of_mem_functions hq hyz).1
  have hv := ((hqg x hx z).mp hxz).symm.trans ((hqg y hy z).mp hyz)
  obtain ⟨u, _, hxu⟩ := exists_of_mem_function he x (mem_sep_iff.mp hx).1
  obtain ⟨v, _, hyv⟩ := exists_of_mem_function he y (mem_sep_iff.mp hy).1
  have huv := (value_eq_of_kpair_mem he hxu).symm.trans (hv.trans (value_eq_of_kpair_mem he hyv))
  subst v
  exact hi x y u hxu hyv

theorem image_inter_preimage {e T K A α : V} (he : e ∈ K ^ T) :
    e “ (A ∩ {x ∈ T; e ‘ x ∈ α}) = (e “ A) ∩ α := by
  apply mem_ext_iff.mpr
  intro y
  constructor
  · intro hy
    obtain ⟨x, hx, hxy⟩ := mem_image_iff.mp hy
    obtain ⟨hxA, hxP⟩ := mem_inter_iff.mp hx
    exact mem_inter_iff.mpr ⟨mem_image_of_kpair_mem hxA hxy,
      (value_eq_of_kpair_mem he hxy) ▸ (mem_sep_iff.mp hxP).2⟩
  · intro hy
    obtain ⟨hyA, hyα⟩ := mem_inter_iff.mp hy
    obtain ⟨x, hxA, hxy⟩ := mem_image_iff.mp hyA
    exact mem_image_iff.mpr ⟨x, mem_inter_iff.mpr ⟨hxA, mem_sep_iff.mpr
      ⟨(mem_of_mem_functions he hxy).1, (value_eq_of_kpair_mem he hxy).symm ▸ hyα⟩⟩, hxy⟩

/-- Code the uncountable maximal chains using any injection of the carrier into omega-one. -/
theorem IsKurepaTree.exists_kurepaFamily {R T : V} (h : IsKurepaTree R T)
    (hAC : HasChoice V) : ∃ F : V, IsKurepaFamily F := by
  let κ := hartogs (ω : V)
  obtain ⟨e, he, hi⟩ := h.carrier_cardLE hAC
  let B := uncountableTreeBranches R T
  obtain ⟨q, hq, hqg⟩ := graph_exists_mem_function_of_definableFunction B (℘ κ)
    (fun C ↦ e “ C) (by definability)
    (fun _ _ ↦ mem_power_iff.mpr (image_subset_of_mem_function he))
  have hqi : Injective q := by
    intro C D a hCa hDa
    have hC := (mem_of_mem_functions hq hCa).1
    have hD := (mem_of_mem_functions hq hDa).1
    exact (injection_image_eq_iff he hi
      (mem_uncountableTreeBranches.mp hC).1.1.1
      (mem_uncountableTreeBranches.mp hD).1.1.1).mp
      (((hqg C hC a).mp hCa).symm.trans ((hqg D hD a).mp hDa))
  refine ⟨range q, range_subset_of_mem_function hq, ?_, ?_⟩
  · exact h.2.2.2.trans ⟨q, mem_function_range_of_mem_function hq, hqi⟩
  · intro α hα
    let X := {x ∈ T; e ‘ x ∈ α}
    have hX : X ⊆ T := sep_subset
    have hXc : X ≤# (ω : V) := (injection_preimage_cardLE he hi).trans (cardLE_of_mem_hartogs hα)
    have htc := h.branchTraces_countable hAC hX hXc
    obtain ⟨r, hr, hrg⟩ := graph_exists_mem_function_of_definableFunction
      (treeBranchTraces R T X) (℘ κ) (fun a ↦ e “ a) (by definability)
      (fun _ _ ↦ mem_power_iff.mpr (image_subset_of_mem_function he))
    apply (cardLE_of_subset (Y := range r) ?_).trans ((hAC.range_cardLE hr).trans htc)
    intro a ha
    obtain ⟨A, hA, rfl⟩ := mem_ordinalTraces.mp ha
    obtain ⟨C, hCA⟩ := mem_range_iff.mp hA
    have hC := (mem_of_mem_functions hq hCA).1
    have heA := (hqg C hC A).mp hCA
    have hTrace : C ∩ X ∈ treeBranchTraces R T X := mem_treeBranchTraces.mpr ⟨C, hC, rfl⟩
    apply mem_range_of_kpair_mem ((hrg (C ∩ X) hTrace _).mpr ?_)
    rw [heA]
    exact (image_inter_preimage he).symm

end LO.FirstOrder.SetTheory
