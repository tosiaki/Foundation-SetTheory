module

public import Foundation.FirstOrder.SetTheory.BooleanHomomorphism

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- Two onto Boolean homomorphisms from one source, with identical fibers,
induce an isomorphism between their targets. The graph is bounded by the
target product and has unique image witnesses; no source representative
function or internal choice principle is used. -/
theorem exists_booleanIsomorphism_of_same_fibers
    {B D E j m c z o J M C Z O J' M' C' Z' O' f g : V}
    (hB : IsBooleanAlgebraOn B j m c z o)
    (hD : IsBooleanAlgebraOn D J M C Z O)
    (hE : IsBooleanAlgebraOn E J' M' C' Z' O')
    (hf : IsBooleanHomomorphism f B D j m c z o J M C Z O)
    (hg : IsBooleanHomomorphism g B E j m c z o J' M' C' Z' O')
    (hFOnto : range f = D) (hGOnto : range g = E)
    (hFibers : ∀ a ∈ B, ∀ b ∈ B, f ‘ a = f ‘ b ↔ g ‘ a = g ‘ b) :
    ∃ F, IsBooleanIsomorphism F D E J M C Z O J' M' C' Z' O' ∧
      ∀ a ∈ B, F ‘ (f ‘ a) = g ‘ a := by
  let F : V := {p ∈ D ×ˢ E;
    ∃ a ∈ B, f ‘ a = kpair.π₁ p ∧ g ‘ a = kpair.π₂ p}
  have hF : F ∈ E ^ D := by
    apply mem_function.intro sep_subset
    intro y hy
    obtain ⟨a, ha, hfa⟩ := function_range_preimage hf.mem_function (hFOnto.symm ▸ hy)
    refine ⟨g ‘ a, ?_, ?_⟩
    · exact mem_sep_iff.mpr ⟨kpair_mem_iff.mpr ⟨hy, hg.value_mem ha⟩,
        a, ha, by simpa only [kpair.π₁_kpair] using hfa,
        by simp only [kpair.π₂_kpair]⟩
    · intro x hx
      obtain ⟨_, b, hb, hfb, hgb⟩ := mem_sep_iff.mp hx
      simp only [kpair.π₁_kpair] at hfb
      simp only [kpair.π₂_kpair] at hgb
      have he : g ‘ b = g ‘ a := (hFibers b hb a ha).mp (hfb.trans hfa.symm)
      exact hgb.symm.trans he
  have hGraphValue (y x : V) (hy : y ∈ D) (hx : x ∈ E)
      (hWitness : ∃ a ∈ B, f ‘ a = y ∧ g ‘ a = x) : F ‘ y = x := by
    apply value_eq_of_kpair_mem hF
    refine mem_sep_iff.mpr ⟨kpair_mem_iff.mpr ⟨hy, hx⟩, ?_⟩
    simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using hWitness
  have hValue : ∀ a ∈ B, F ‘ (f ‘ a) = g ‘ a :=
    fun a ha ↦ hGraphValue _ _ (hf.value_mem ha) (hg.value_mem ha) ⟨a, ha, rfl, rfl⟩
  have hHom : IsBooleanHomomorphism F D E J M C Z O J' M' C' Z' O' := by
    refine ⟨hF, ?_, ?_, ?_, ?_, ?_⟩
    · exact hGraphValue Z Z' hD.zero_mem hE.zero_mem
        ⟨z, hB.zero_mem, hf.map_zero, hg.map_zero⟩
    · rw [← hf.map_one, hValue o hB.one_mem, hg.map_one]
    · intro x hx y hy
      obtain ⟨a, ha, rfl⟩ := function_range_preimage hf.mem_function (hFOnto.symm ▸ hx)
      obtain ⟨b, hb, rfl⟩ := function_range_preimage hf.mem_function (hFOnto.symm ▸ hy)
      rw [← hf.map_join ha hb, hValue _ (hB.join_mem ha hb),
        hValue a ha, hValue b hb, hg.map_join ha hb]
    · intro x hx y hy
      obtain ⟨a, ha, rfl⟩ := function_range_preimage hf.mem_function (hFOnto.symm ▸ hx)
      obtain ⟨b, hb, rfl⟩ := function_range_preimage hf.mem_function (hFOnto.symm ▸ hy)
      rw [← hf.map_meet ha hb, hValue _ (hB.meet_mem ha hb),
        hValue a ha, hValue b hb, hg.map_meet ha hb]
    · intro x hx
      obtain ⟨a, ha, rfl⟩ := function_range_preimage hf.mem_function (hFOnto.symm ▸ hx)
      rw [← hf.map_compl ha, hValue _ (hB.compl_mem ha), hValue a ha, hg.map_compl ha]
  have hInjective : Injective F := by
    intro y w x hyx hwx
    have hy := (mem_of_mem_functions hF hyx).1
    have hw := (mem_of_mem_functions hF hwx).1
    obtain ⟨a, ha, hfa⟩ := function_range_preimage hf.mem_function (hFOnto.symm ▸ hy)
    obtain ⟨b, hb, hfb⟩ := function_range_preimage hf.mem_function (hFOnto.symm ▸ hw)
    have hga := hValue a ha
    have hgb := hValue b hb
    rw [hfa, value_eq_of_kpair_mem hF hyx] at hga
    rw [hfb, value_eq_of_kpair_mem hF hwx] at hgb
    exact hfa.symm.trans (((hFibers a ha b hb).mpr (hga.symm.trans hgb)).trans hfb)
  have hRange : range F = E := by
    apply subset_antisymm (range_subset_of_mem_function hF)
    intro x hx
    obtain ⟨a, ha, hga⟩ := function_range_preimage hg.mem_function (hGOnto.symm ▸ hx)
    rw [← hga]
    exact hValue a ha ▸ value_mem_range hF (hf.value_mem ha)
  exact ⟨F, ⟨⟨hHom, hInjective⟩, hRange⟩, hValue⟩

end LO.FirstOrder.SetTheory
