module

public import Foundation.FirstOrder.SetTheory.CompactTopology
public import Foundation.FirstOrder.SetTheory.BorelContinuousPreimage
public import Foundation.FirstOrder.SetTheory.FiniteDefinableChoice

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Continuous images of compact subsets are compact internally in ZF.
Only finitely many cover witnesses are selected; no choice axiom is needed. -/
theorem IsContinuousMap.image_compact {f S T K : V}
    (hf : IsContinuousMap f S T) (hK : IsCompactSubset S K) :
    IsCompactSubset T (f “ K) := by
  letI : IsFunction f := IsFunction.of_mem hf.1
  refine ⟨image_subset_of_mem_function hf.1, ?_⟩
  intro C hC hCover
  obtain ⟨g, hg, hGraph⟩ := graph_exists_mem_function_of_definableFunction
    C (℘ (Topology.space S)) (fun U ↦ filterPreimage f (Topology.space S) U)
    (by definability)
    (fun U _ ↦ mem_power_iff.mpr (fun x hx ↦ (mem_filterPreimage.mp hx).1))
  have hOpen : (g “ C) ⊆ Topology.topology S := by
    intro A hA
    obtain ⟨U, hUC, hUA⟩ := mem_image_iff.mp hA
    have he := (hGraph U hUC A).mp hUA
    rw [he]
    exact hf.2 U (hC U hUC)
  have hPreCover : K ⊆ ⋃ˢ (g “ C) := by
    intro x hx
    have hxS := hK.subset_space x hx
    have hfxK : f ‘ x ∈ (f “ K) :=
      mem_image_iff.mpr ⟨x, hx,
        (IsFunction.value_eq_iff_kpair_mem
          (by simpa only [domain_eq_of_mem_function hf.1] using hxS)).mp rfl⟩
    obtain ⟨U, hUC, hfxU⟩ := mem_sUnion_iff.mp (hCover _ hfxK)
    exact mem_sUnion_iff.mpr ⟨filterPreimage f (Topology.space S) U,
      mem_image_iff.mpr ⟨U, hUC, (hGraph U hUC _).mpr rfl⟩,
      mem_filterPreimage.mpr ⟨hxS, hfxU⟩⟩
  obtain ⟨D, hDg, hD, hKD⟩ := hK.finite_subcover hOpen hPreCover
  obtain ⟨e, he, hValues⟩ := exists_function_on_finite_of_definableRelation
    (X := D) (Y := C)
    (P := fun A U ↦ A = filterPreimage f (Topology.space S) U)
    hD (by definability) (by
      intro A hA
      obtain ⟨U, hUC, hUA⟩ := mem_image_iff.mp (hDg A hA)
      exact ⟨U, hUC, (hGraph U hUC A).mp hUA⟩)
  letI : IsFunction e := IsFunction.of_mem he
  refine ⟨e “ D, image_subset_of_mem_function he,
    hD.image_of_mem_function he (subset_refl D), ?_⟩
  intro y hy
  obtain ⟨x, hxK, hxy⟩ := mem_image_iff.mp hy
  have hxS := hK.subset_space x hxK
  have hfx : f ‘ x = y := value_eq_of_kpair_mem hf.1 hxy
  obtain ⟨A, hAD, hxA⟩ := mem_sUnion_iff.mp (hKD x hxK)
  have hxPre : x ∈ filterPreimage f (Topology.space S) (e ‘ A) :=
    hValues A hAD ▸ hxA
  exact mem_sUnion_iff.mpr ⟨e ‘ A,
    mem_image_iff.mpr ⟨A, hAD,
      (IsFunction.value_eq_iff_kpair_mem
        (by simpa only [domain_eq_of_mem_function he] using hAD)).mp rfl⟩,
    hfx ▸ (mem_filterPreimage.mp hxPre).2⟩

end LO.FirstOrder.SetTheory
