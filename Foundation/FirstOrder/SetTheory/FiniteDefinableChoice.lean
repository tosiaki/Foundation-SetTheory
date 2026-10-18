module

public import Foundation.FirstOrder.SetTheory.FiniteSetInduction

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Finite witness selection is provable internally in ZF. Witnesses need not
be unique, and the codomain may be empty when the domain is empty. -/
theorem exists_function_on_finite_of_definableRelation {X Y : V} {P : V → V → Prop}
    (hX : IsFinite X) (hP : ℒₛₑₜ-relation[V] P)
    (hTotal : ∀ x ∈ X, ∃ y ∈ Y, P x y) :
    ∃ f ∈ Y ^ X, ∀ x ∈ X, P x (f ‘ x) := by
  classical
  letI := hP
  have h := finiteSet_induction
    (P := fun A : V ↦ A ⊆ X → ∃ f ∈ Y ^ A, ∀ x ∈ A, P x (f ‘ x))
    (by definability) ?_ ?_ hX
  · exact h (subset_refl X)
  · intro _
    refine ⟨∅, mem_function.intro ?_ ?_, ?_⟩
    · intro z hz
      exact False.elim (not_mem_empty hz)
    · intro x hx
      exact False.elim (not_mem_empty hx)
    · intro x hx
      exact False.elim (not_mem_empty hx)
  · intro x A ih hAX
    have hA : A ⊆ X := fun z hz ↦ hAX z (mem_insert.mpr (Or.inr hz))
    obtain ⟨f, hf, hValues⟩ := ih hA
    by_cases hxA : x ∈ A
    · have he : insert x A = A := by
        ext z
        exact ⟨fun hz ↦ (mem_insert.mp hz).elim (fun he ↦ he.symm ▸ hxA) id,
          fun hz ↦ mem_insert.mpr (Or.inr hz)⟩
      exact he.symm ▸ ⟨f, hf, hValues⟩
    · obtain ⟨y, hy, hxy⟩ := hTotal x (hAX x (mem_insert.mpr (Or.inl rfl)))
      letI : IsFunction f := IsFunction.of_mem hf
      have hxD : x ∉ domain f := by
        rw [domain_eq_of_mem_function hf]
        exact hxA
      let g := insert ⟨x, y⟩ₖ f
      letI : IsFunction g := IsFunction.insert f x y hxD
      have hg : g ∈ Y ^ insert x A := by
        have hh := IsFunction.mem_function g
        have hDom : domain g = insert x A := by
          simp only [g, domain_insert, domain_eq_of_mem_function hf]
        rw [hDom] at hh
        apply mem_function_of_mem_function_of_subset hh
        intro z hz
        change z ∈ range (insert ⟨x, y⟩ₖ f) at hz
        rw [range_insert] at hz
        exact (mem_insert.mp hz).elim (fun he ↦ he ▸ hy) (range_subset_of_mem_function hf z)
      refine ⟨g, hg, ?_⟩
      intro z hz
      rcases mem_insert.mp hz with rfl | hzA
      · have hgy := value_eq_of_kpair_mem hg (mem_insert.mpr (Or.inl rfl))
        exact hgy.symm ▸ hxy
      · obtain ⟨w, _, hzw⟩ := exists_of_mem_function hf z hzA
        have he := (value_eq_of_kpair_mem hg (mem_insert.mpr (Or.inr hzw))).trans
          (value_eq_of_kpair_mem hf hzw).symm
        exact he.symm ▸ hValues z hzA

end LO.FirstOrder.SetTheory
