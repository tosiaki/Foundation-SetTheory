module

public import Foundation.FirstOrder.SetTheory.FilterCompleteness

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

noncomputable def filterPreimage (f X C : V) : V := {x ∈ X; f ‘ x ∈ C}

@[simp] theorem mem_filterPreimage {f X C x : V} :
    x ∈ filterPreimage f X C ↔ x ∈ X ∧ f ‘ x ∈ C := mem_sep_iff

instance filterPreimage.definable : ℒₛₑₜ-function₃[V] filterPreimage := by
  have hd : ℒₛₑₜ-relation₄[V] (fun A f X C ↦ ∀ x, x ∈ A ↔ x ∈ X ∧ f ‘ x ∈ C) := by definability
  apply hd.of_iff
  intro v
  change v 0 = filterPreimage (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff, mem_filterPreimage]

noncomputable def filterPushforward (U f X Y : V) : V :=
  {C ∈ ℘ Y; filterPreimage f X C ∈ U}

@[simp] theorem mem_filterPushforward {U f X Y C : V} :
    C ∈ filterPushforward U f X Y ↔ C ⊆ Y ∧ filterPreimage f X C ∈ U := by
  simp only [filterPushforward, mem_sep_iff, mem_power_iff]

instance filterPushforward.definable : ℒₛₑₜ-function₄[V] filterPushforward := by
  have hd : ℒₛₑₜ-relation₅[V] (fun W U f X Y ↦ ∀ C,
      C ∈ W ↔ C ⊆ Y ∧ filterPreimage f X C ∈ U) := by definability
  apply hd.of_iff
  intro v
  change v 0 = filterPushforward (v 1) (v 2) (v 3) (v 4) ↔ _
  simp only [mem_ext_iff, mem_filterPushforward]

theorem IsUltrafilterOn.pushforward {U f X Y : V}
    (hU : IsUltrafilterOn U X) (hf : f ∈ Y ^ X) :
    IsUltrafilterOn (filterPushforward U f X Y) Y := by
  have he : filterPreimage f X (∅ : V) = ∅ := by ext x; simp
  have ht : filterPreimage f X Y = X := by
    ext x
    simp only [mem_filterPreimage]
    exact ⟨And.left, fun hx ↦ ⟨hx, range_subset_of_mem_function hf _ (value_mem_range hf hx)⟩⟩
  refine ⟨?_, ?_⟩
  · constructor
    · intro C hC; exact (mem_filterPushforward.mp hC).1
    · exact mem_filterPushforward.mpr ⟨subset_refl Y, ht.symm ▸ hU.1.space_mem⟩
    · intro hh
      exact hU.1.empty_not_mem (he ▸ (mem_filterPushforward.mp hh).2)
    · intro C hC D hD
      obtain ⟨hCY, hCU⟩ := mem_filterPushforward.mp hC
      obtain ⟨_, hDU⟩ := mem_filterPushforward.mp hD
      have hi : filterPreimage f X (C ∩ D) = filterPreimage f X C ∩ filterPreimage f X D := by
        ext x; simp only [mem_filterPreimage, mem_inter_iff]; tauto
      exact mem_filterPushforward.mpr ⟨fun x hx ↦ hCY x (mem_inter_iff.mp hx).1,
        hi.symm ▸ hU.1.inter_mem _ hCU _ hDU⟩
    · intro C hC D hCD hDY
      refine mem_filterPushforward.mpr ⟨hDY, hU.1.upward _ (mem_filterPushforward.mp hC).2 _ ?_ ?_⟩
      · intro x hx
        obtain ⟨hxX, hxC⟩ := mem_filterPreimage.mp hx
        exact mem_filterPreimage.mpr ⟨hxX, hCD _ hxC⟩
      · intro x hx; exact (mem_filterPreimage.mp hx).1
  · intro C hCY
    have hsub : filterPreimage f X C ⊆ X := fun x hx ↦ (mem_filterPreimage.mp hx).1
    rcases hU.2 _ hsub with hh | hh
    · exact Or.inl (mem_filterPushforward.mpr ⟨hCY, hh⟩)
    · right
      have hc : filterPreimage f X (Y \ C) = X \ filterPreimage f X C := by
        ext x
        have hv (hx : x ∈ X) := range_subset_of_mem_function hf _ (value_mem_range hf hx)
        simp only [mem_filterPreimage, mem_sdiff_iff]
        tauto
      exact mem_filterPushforward.mpr ⟨fun x hx ↦ (mem_sdiff_iff.mp hx).1, hc.symm ▸ hh⟩

theorem IsUltrafilterOn.pushforward_sigmaComplete {U f X Y : V}
    (hU : IsUltrafilterOn U X) (hσ : IsSigmaCompleteFilterOn U X) (hf : f ∈ Y ^ X) :
    IsSigmaCompleteFilterOn (filterPushforward U f X Y) Y := by
  refine ⟨(hU.pushforward hf).1, ?_⟩
  intro H hH hsmall
  obtain ⟨g, hg, hgraph⟩ := graph_exists_mem_function_of_definableFunction H U
    (fun C ↦ filterPreimage f X C) (by definability)
    (fun C hC ↦ (mem_filterPushforward.mp (hH C hC)).2)
  have hv (C : V) (hC : C ∈ H) : g ‘ C = filterPreimage f X C :=
    value_eq_of_kpair_mem hg ((hgraph C hC _).mpr rfl)
  have hi := hσ.2 (range g) (range_subset_of_mem_function hg)
    (range_cardLE_omega_of_mem_function_of_cardLE_omega hsmall hg)
  have he : filterPreimage f X (intersectionWithin Y H) = intersectionWithin X (range g) := by
    apply mem_ext_iff.mpr
    intro x
    constructor
    · intro hx
      obtain ⟨hxX, hxI⟩ := mem_filterPreimage.mp hx
      refine mem_intersectionWithin.mpr ⟨hxX, ?_⟩
      intro D hD
      obtain ⟨C, hCD⟩ := mem_range_iff.mp hD
      have hC := (mem_of_mem_functions hg hCD).1
      rw [← value_eq_of_kpair_mem hg hCD, hv C hC]
      exact mem_filterPreimage.mpr ⟨hxX, (mem_intersectionWithin.mp hxI).2 C hC⟩
    · intro hx
      obtain ⟨hxX, hxI⟩ := mem_intersectionWithin.mp hx
      refine mem_filterPreimage.mpr ⟨hxX, mem_intersectionWithin.mpr
        ⟨range_subset_of_mem_function hf _ (value_mem_range hf hxX), ?_⟩⟩
      intro C hC
      have hh := hxI _ (value_mem_range hg hC)
      rw [hv C hC] at hh
      exact (mem_filterPreimage.mp hh).2
  exact mem_filterPushforward.mpr ⟨fun x hx ↦ (mem_intersectionWithin.mp hx).1, he.symm ▸ hi⟩

theorem IsUltrafilterOn.pushforward_nonprincipal {U f X Y : V}
    (hU : IsUltrafilterOn U X) (hf : f ∈ Y ^ X)
    (hfib : ∀ y ∈ Y, filterPreimage f X {y} ∉ U) :
    ¬ IsPrincipalFilterOn (filterPushforward U f X Y) Y := by
  intro hp
  obtain ⟨y, hy, hsing⟩ := (hU.pushforward hf).isPrincipal_iff_singleton_mem.mp hp
  exact hfib y hy (mem_filterPushforward.mp hsing).2

end LO.FirstOrder.SetTheory
