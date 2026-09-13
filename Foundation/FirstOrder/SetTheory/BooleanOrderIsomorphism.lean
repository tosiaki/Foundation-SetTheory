module

public import Foundation.FirstOrder.SetTheory.BooleanHomomorphism

@[expose] public section

namespace LO.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

theorem IsBooleanIsomorphism.isOrderIso {f B D j m c z o J M C Z O : V}
    (hf : IsBooleanIsomorphism f B D j m c z o J M C Z O)
    (hB : IsBooleanAlgebraOn B j m c z o) (hD : IsBooleanAlgebraOn D J M C Z O) :
    IsOrderIso (booleanOrder B m c z) B (booleanOrder D M C Z) D f :=
  ⟨hf.1.1.1, hf.1.2, hf.2, fun _ ha _ hb ↦ (hf.1.1.order_iff_of_injective hB hD hf.1.2 ha hb).symm⟩

/-- A bijective order isomorphism preserves the Boolean structure. Surjectivity
is essential: it lets arbitrary target bounds be pulled back to the source. -/
theorem IsOrderIso.isBooleanIsomorphism {f B D j m c z o J M C Z O : V}
    (hf : IsOrderIso (booleanOrder B m c z) B (booleanOrder D M C Z) D f)
    (hB : IsBooleanAlgebraOn B j m c z o) (hD : IsBooleanAlgebraOn D J M C Z O) :
    IsBooleanIsomorphism f B D j m c z o J M C Z O := by
  have hVal : ∀ a ∈ B, f ‘ a ∈ D := fun _ ha ↦
    range_subset_of_mem_function hf.1 _ (value_mem_range hf.1 ha)
  have hPre : ∀ y ∈ D, ∃ a ∈ B, f ‘ a = y :=
    fun _ hy ↦ function_range_preimage hf.1 (hf.2.2.1.symm ▸ hy)
  have hFor : ∀ a ∈ B, ∀ b ∈ B, ⟨a, b⟩ₖ ∈ booleanOrder B m c z →
      ⟨f ‘ a, f ‘ b⟩ₖ ∈ booleanOrder D M C Z := fun a ha b hb ↦ (hf.2.2.2 a ha b hb).mp
  have hBack : ∀ a ∈ B, ∀ b ∈ B, ⟨f ‘ a, f ‘ b⟩ₖ ∈ booleanOrder D M C Z →
      ⟨a, b⟩ₖ ∈ booleanOrder B m c z := fun a ha b hb ↦ (hf.2.2.2 a ha b hb).mpr
  have hz : f ‘ z = Z := by
    apply hD.order_antisymm (hVal z hB.zero_mem) hD.zero_mem
    · obtain ⟨a, ha, he⟩ := hPre Z hD.zero_mem
      simpa only [he] using hFor z hB.zero_mem a ha (hB.zero_le ha)
    · exact hD.zero_le (hVal z hB.zero_mem)
  have ho : f ‘ o = O := by
    apply hD.order_antisymm (hVal o hB.one_mem) hD.one_mem
    · exact hD.le_one (hVal o hB.one_mem)
    · obtain ⟨a, ha, he⟩ := hPre O hD.one_mem
      rw [← he]
      exact hFor a ha o hB.one_mem (hB.le_one ha)
  have hj : ∀ a ∈ B, ∀ b ∈ B, f ‘ (j ‘ ⟨a, b⟩ₖ) = J ‘ ⟨f ‘ a, f ‘ b⟩ₖ := by
    intro a ha b hb
    have hab := hB.join_mem ha hb
    have hfa := hVal a ha
    have hfb := hVal b hb
    apply hD.order_antisymm (hVal _ hab) (hD.join_mem hfa hfb)
    · obtain ⟨d, hd, he⟩ := hPre _ (hD.join_mem hfa hfb)
      have had : ⟨a, d⟩ₖ ∈ booleanOrder B m c z := by
        apply hBack a ha d hd
        rw [he]
        exact hD.le_join_left hfa hfb
      have hbd : ⟨b, d⟩ₖ ∈ booleanOrder B m c z := by
        apply hBack b hb d hd
        rw [he]
        exact hD.le_join_right hfa hfb
      rw [← he]
      exact hFor _ hab d hd (hB.join_le ha hb hd had hbd)
    · apply hD.join_le hfa hfb (hVal _ hab)
      · exact hFor a ha _ hab (hB.le_join_left ha hb)
      · exact hFor b hb _ hab (hB.le_join_right ha hb)
  have hm : ∀ a ∈ B, ∀ b ∈ B, f ‘ (m ‘ ⟨a, b⟩ₖ) = M ‘ ⟨f ‘ a, f ‘ b⟩ₖ := by
    intro a ha b hb
    have hab := hB.meet_mem ha hb
    have hfa := hVal a ha
    have hfb := hVal b hb
    apply hD.order_antisymm (hVal _ hab) (hD.meet_mem hfa hfb)
    · apply hD.le_meet hfa hfb (hVal _ hab)
      · exact hFor _ hab a ha (hB.meet_le_left ha hb)
      · exact hFor _ hab b hb (hB.meet_le_right ha hb)
    · obtain ⟨d, hd, he⟩ := hPre _ (hD.meet_mem hfa hfb)
      have hda : ⟨d, a⟩ₖ ∈ booleanOrder B m c z := by
        apply hBack d hd a ha
        rw [he]
        exact hD.meet_le_left hfa hfb
      have hdb : ⟨d, b⟩ₖ ∈ booleanOrder B m c z := by
        apply hBack d hd b hb
        rw [he]
        exact hD.meet_le_right hfa hfb
      rw [← he]
      exact hFor d hd _ hab (hB.le_meet ha hb hd hda hdb)
  have hc : ∀ a ∈ B, f ‘ (c ‘ a) = C ‘ (f ‘ a) := by
    intro a ha
    apply hD.compl_unique (hVal a ha) (hVal _ (hB.compl_mem ha))
    · rw [← hj a ha _ (hB.compl_mem ha), hB.join_compl ha, ho]
    · rw [← hm a ha _ (hB.compl_mem ha), hB.meet_compl ha, hz]
  exact ⟨⟨⟨hf.1, hz, ho, hj, hm, hc⟩, hf.2.1⟩, hf.2.2.1⟩

theorem booleanIsomorphism_iff_orderIso {f B D j m c z o J M C Z O : V}
    (hB : IsBooleanAlgebraOn B j m c z o) (hD : IsBooleanAlgebraOn D J M C Z O) :
    IsBooleanIsomorphism f B D j m c z o J M C Z O ↔
      IsOrderIso (booleanOrder B m c z) B (booleanOrder D M C Z) D f :=
  ⟨fun hf ↦ hf.isOrderIso hB hD, fun hf ↦ hf.isBooleanIsomorphism hB hD⟩

/-- The injective-homomorphism and isomorphism-onto-a-subalgebra definitions
of embedding agree, with all target operations explicitly restricted. -/
theorem booleanEmbedding_iff_isomorphism_subalgebra {f B D j m c z o J M C Z O : V}
    (hB : IsBooleanAlgebraOn B j m c z o) (hD : IsBooleanAlgebraOn D J M C Z O) :
    IsBooleanEmbedding f B D j m c z o J M C Z O ↔
      ∃ R : V, IsBooleanSubalgebraOn R D J M C Z O ∧
        IsBooleanIsomorphism f B R j m c z o (J ↾ (R ×ˢ R)) (M ↾ (R ×ˢ R)) (C ↾ R) Z O := by
  constructor
  · intro hf
    exact ⟨range f, hf.isomorphism_to_range hB hD⟩
  · rintro ⟨R, hR, hf⟩
    have hA := hR.isBooleanAlgebra_restrict hD
    have hHom := hf.1.1
    refine ⟨⟨mem_function_of_mem_function_of_subset hHom.1 hR.subset_carrier,
      hHom.map_zero, hHom.map_one, ?_, ?_, ?_⟩, hf.1.2⟩
    · intro a ha b hb
      have he := hHom.map_join ha hb
      rw [restrict_value_eq_on_domain hD.join_function hA.join_function
        (kpair_mem_iff.mpr ⟨hHom.value_mem ha, hHom.value_mem hb⟩)] at he
      exact he
    · intro a ha b hb
      have he := hHom.map_meet ha hb
      rw [restrict_value_eq_on_domain hD.meet_function hA.meet_function
        (kpair_mem_iff.mpr ⟨hHom.value_mem ha, hHom.value_mem hb⟩)] at he
      exact he
    · intro a ha
      have he := hHom.map_compl ha
      rw [restrict_value_eq_on_domain hD.compl_function hA.compl_function (hHom.value_mem ha)] at he
      exact he

end LO.FirstOrder.SetTheory
