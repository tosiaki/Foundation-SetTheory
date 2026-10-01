module

public import Foundation.FirstOrder.SetTheory.MeasurableCardinal

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Intersect the complements of the singletons in a small set. -/
theorem IsUltrafilterOn.small_complement_mem {U κ A : V}
    (hU : IsUltrafilterOn U κ) (hc : IsCardinalCompleteFilterOn U κ κ)
    (hnp : ¬ IsPrincipalFilterOn U κ) (hAC : HasChoice V)
    (hA : A ⊆ κ) (hsmall : A <# κ) : κ \ A ∈ U := by
  have hs (x : V) (hx : x ∈ A) : κ \ ({x} : V) ∈ U := by
    apply (hU.complement_mem_iff (fun y hy ↦ (mem_singleton_iff.mp hy) ▸ hA x hx)).mpr
    intro hh
    exact hnp (hU.isPrincipal_iff_singleton_mem.mpr ⟨x, hA x hx, hh⟩)
  obtain ⟨f, hf, hgraph⟩ := graph_exists_mem_function_of_definableFunction A U
    (fun x ↦ κ \ ({x} : V)) (by definability) hs
  have hv (x : V) (hx : x ∈ A) : f ‘ x = κ \ ({x} : V) :=
    value_eq_of_kpair_mem hf ((hgraph x hx _).mpr rfl)
  have hrsmall : range f <# κ :=
    ⟨(hAC.range_cardLE hf).trans hsmall.1, fun hh ↦ hsmall.2 (hh.trans (hAC.range_cardLE hf))⟩
  have hi := hc.2 (range f) (range_subset_of_mem_function hf) hrsmall
  have he : intersectionWithin κ (range f) = κ \ A := by
    apply mem_ext_iff.mpr
    intro x
    constructor
    · intro hx
      obtain ⟨hxκ, hxI⟩ := mem_intersectionWithin.mp hx
      refine mem_sdiff_iff.mpr ⟨hxκ, ?_⟩
      intro hxA
      have hh := hxI _ (value_mem_range hf hxA)
      rw [hv x hxA] at hh
      exact (mem_sdiff_iff.mp hh).2 (mem_singleton_iff.mpr rfl)
    · intro hx
      obtain ⟨hxκ, hxA⟩ := mem_sdiff_iff.mp hx
      refine mem_intersectionWithin.mpr ⟨hxκ, ?_⟩
      intro C hC
      obtain ⟨y, hyC⟩ := mem_range_iff.mp hC
      have hy := (mem_of_mem_functions hf hyC).1
      rw [← value_eq_of_kpair_mem hf hyC, hv y hy]
      exact mem_sdiff_iff.mpr ⟨hxκ, fun hxy ↦ hxA ((mem_singleton_iff.mp hxy).symm ▸ hy)⟩
  exact he ▸ hi

theorem IsUltrafilterOn.member_cardEQ_of_cardinalComplete {U κ A : V}
    (hU : IsUltrafilterOn U κ) (hc : IsCardinalCompleteFilterOn U κ κ)
    (hnp : ¬ IsPrincipalFilterOn U κ) (hAC : HasChoice V) (hA : A ∈ U) : A ≋ κ := by
  have hs := hU.1.subset_space A hA
  have hle := cardLE_of_subset hs
  refine ⟨hle, ?_⟩
  by_contra hn
  exact hU.1.complement_not_mem hA (hU.small_complement_mem hc hnp hAC hs ⟨hle, hn⟩)

end LO.FirstOrder.SetTheory
