module

public import Foundation.FirstOrder.SetTheory.BooleanCompleteHomomorphism

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- Full Boolean completeness transports through an isomorphism. A target
family has a literal definable preimage family; surjectivity identifies its
image with the target family. No section or internal choice is selected. -/
theorem IsBooleanIsomorphism.complete_of_source
    {f B D j m c z o J M C Z O : V}
    (hf : IsBooleanIsomorphism f B D j m c z o J M C Z O)
    (hB : IsCompleteBooleanAlgebraOn B j m c z o)
    (hD : IsBooleanAlgebraOn D J M C Z O) :
    IsCompleteBooleanAlgebraOn D J M C Z O := by
  have hHom := hf.1.1
  refine ⟨hD, ?_⟩
  intro H hHD
  let A : V := {a ∈ B; f ‘ a ∈ H}
  have hAB : A ⊆ B := sep_subset
  have hImage : (f “ A) = H := by
    ext y
    constructor
    · intro hy
      obtain ⟨a, ha, hay⟩ := mem_image_iff.mp hy
      exact (value_eq_of_kpair_mem hHom.mem_function hay) ▸ (mem_sep_iff.mp ha).2
    · intro hy
      obtain ⟨a, haB, hay⟩ := function_range_preimage hHom.mem_function (hf.2.symm ▸ hHD y hy)
      obtain ⟨t, _, hat⟩ := exists_of_mem_function hHom.mem_function a haB
      have hty : t = y := (value_eq_of_kpair_mem hHom.mem_function hat).symm.trans hay
      exact mem_image_iff.mpr ⟨a, mem_sep_iff.mpr ⟨haB, hay.symm ▸ hy⟩, hty ▸ hat⟩
  obtain ⟨⟨s, hs⟩, ⟨t, ht⟩⟩ := hB.2 A hAB
  exact ⟨⟨f ‘ s, hImage ▸ hf.preserves_join hB.1 hD hAB hs⟩,
    ⟨f ‘ t, hImage ▸ hf.preserves_meet hB.1 hD hAB ht⟩⟩

/-- Full completeness reflects through an isomorphism. Joins and meets of
an arbitrary source family's image have individual source preimages; order
reflection verifies their universal bounds. No family of preimages is
chosen, so this needs no internal choice principle. -/
theorem IsBooleanIsomorphism.complete_of_target
    {f B D j m c z o J M C Z O : V}
    (hf : IsBooleanIsomorphism f B D j m c z o J M C Z O)
    (hB : IsBooleanAlgebraOn B j m c z o)
    (hD : IsCompleteBooleanAlgebraOn D J M C Z O) :
    IsCompleteBooleanAlgebraOn B j m c z o := by
  have hHom := hf.1.1
  refine ⟨hB, ?_⟩
  intro H hHB
  have hImageSub : (f “ H) ⊆ D := image_subset_of_mem_function hHom.mem_function
  obtain ⟨⟨s, hs⟩, ⟨t, ht⟩⟩ := hD.2 _ hImageSub
  obtain ⟨a, ha, has⟩ := function_range_preimage hHom.mem_function (hf.2.symm ▸ hs.1.1)
  obtain ⟨b, hb, hbt⟩ := function_range_preimage hHom.mem_function (hf.2.symm ▸ ht.1.1)
  refine ⟨⟨a, ⟨⟨ha, ?_⟩, ?_⟩⟩, ⟨b, ⟨⟨hb, ?_⟩, ?_⟩⟩⟩
  · intro x hx
    apply (hHom.order_iff_of_injective hB hD.1 hf.1.2 (hHB x hx) ha).mp
    rw [has]
    exact hs.1.2 _ (function_value_mem_image hHom.mem_function (hHB x hx) hx)
  · intro u hu
    apply (hHom.order_iff_of_injective hB hD.1 hf.1.2 ha hu.1).mp
    rw [has]
    apply hs.2 _ ⟨hHom.value_mem hu.1, ?_⟩
    intro y hy
    obtain ⟨x, hx, hxy⟩ := mem_image_iff.mp hy
    rw [← value_eq_of_kpair_mem hHom.mem_function hxy]
    exact hHom.preserves_order hB hD.1 (hHB x hx) hu.1 (hu.2 x hx)
  · intro x hx
    apply (hHom.order_iff_of_injective hB hD.1 hf.1.2 hb (hHB x hx)).mp
    rw [hbt]
    exact ht.1.2 _ (function_value_mem_image hHom.mem_function (hHB x hx) hx)
  · intro u hu
    apply (hHom.order_iff_of_injective hB hD.1 hf.1.2 hu.1 hb).mp
    rw [hbt]
    apply ht.2 _ ⟨hHom.value_mem hu.1, ?_⟩
    intro y hy
    obtain ⟨x, hx, hxy⟩ := mem_image_iff.mp hy
    rw [← value_eq_of_kpair_mem hHom.mem_function hxy]
    exact hHom.preserves_order hB hD.1 hu.1 (hHB x hx) (hu.2 x hx)

end LO.FirstOrder.SetTheory
