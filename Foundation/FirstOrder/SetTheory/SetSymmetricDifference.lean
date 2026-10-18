module

public import Foundation.FirstOrder.SetTheory.Function

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- Symmetric difference of two internal sets, using their literal raw-set
operations rather than a carrier-dependent Boolean algebra. -/
noncomputable def setSymmetricDifference (A B : V) : V := (A \ B) ∪ (B \ A)

instance setSymmetricDifference.definable :
    ℒₛₑₜ-function₂[V] setSymmetricDifference := by
  unfold setSymmetricDifference
  definability

@[simp] theorem mem_setSymmetricDifference {A B x : V} :
    x ∈ setSymmetricDifference A B ↔
      (x ∈ A ∧ x ∉ B) ∨ (x ∈ B ∧ x ∉ A) := by
  simp only [setSymmetricDifference, mem_union_iff, mem_sdiff_iff]

@[simp] theorem setSymmetricDifference_self (A : V) :
    setSymmetricDifference A A = ∅ := by
  ext x
  simp only [mem_setSymmetricDifference, not_mem_empty]
  tauto

theorem setSymmetricDifference_comm (A B : V) :
    setSymmetricDifference A B = setSymmetricDifference B A := by
  ext x
  simp only [mem_setSymmetricDifference]
  tauto

@[simp] theorem setSymmetricDifference_empty_right (A : V) :
    setSymmetricDifference A ∅ = A := by
  ext x
  simp only [mem_setSymmetricDifference, not_mem_empty]
  tauto

@[simp] theorem setSymmetricDifference_empty_left (A : V) :
    setSymmetricDifference ∅ A = A := by
  rw [setSymmetricDifference_comm]
  exact setSymmetricDifference_empty_right A

theorem setSymmetricDifference_subset_union (A B : V) :
    setSymmetricDifference A B ⊆ A ∪ B := by
  intro x hx
  simp only [mem_setSymmetricDifference, mem_union_iff] at hx ⊢
  tauto

theorem setSymmetricDifference_subset {A B X : V}
    (hA : A ⊆ X) (hB : B ⊆ X) : setSymmetricDifference A B ⊆ X := by
  intro x hx
  rcases mem_setSymmetricDifference.mp hx with hx | hx
  · exact hA x hx.1
  · exact hB x hx.1

/-- The error of changing A directly to C is contained in the two
successive errors through any intermediate set B. -/
theorem setSymmetricDifference_triangle_subset (A B C : V) :
    setSymmetricDifference A C ⊆
      setSymmetricDifference A B ∪ setSymmetricDifference B C := by
  intro x hx
  simp only [mem_setSymmetricDifference, mem_union_iff] at hx ⊢
  tauto

theorem setSymmetricDifference_relative_complements {A B X : V}
    (hA : A ⊆ X) (hB : B ⊆ X) :
    setSymmetricDifference (X \ A) (X \ B) = setSymmetricDifference A B := by
  ext x
  have hxA := hA x
  have hxB := hB x
  simp only [mem_setSymmetricDifference, mem_sdiff_iff]
  tauto

theorem setSymmetricDifference_eq_sdiff_of_subset {A B : V}
    (hAB : A ⊆ B) : setSymmetricDifference A B = B \ A := by
  ext x
  have hxAB := hAB x
  simp only [mem_setSymmetricDifference, mem_sdiff_iff]
  tauto

/-- Pairwise replacement of family members controls the error of their
unions. The replacement and error graphs are supplied on the original
family, so no identity family or choice of witnesses is needed. -/
theorem setSymmetricDifference_sUnion_range_subset {H f d Y Z : V}
    (hf : f ∈ Y ^ H) (hd : d ∈ Z ^ H)
    (hValues : ∀ A ∈ H, d ‘ A = setSymmetricDifference A (f ‘ A)) :
    setSymmetricDifference (⋃ˢ H) (⋃ˢ range f) ⊆ ⋃ˢ range d := by
  intro x hx
  rcases mem_setSymmetricDifference.mp hx with ⟨hxH, hxNotF⟩ | ⟨hxF, hxNotH⟩
  · obtain ⟨A, hA, hxA⟩ := mem_sUnion_iff.mp hxH
    refine mem_sUnion_iff.mpr ⟨d ‘ A, value_mem_range hd hA, ?_⟩
    rw [hValues A hA]
    apply mem_setSymmetricDifference.mpr
    refine Or.inl ⟨hxA, ?_⟩
    intro hxFA
    exact hxNotF (mem_sUnion_iff.mpr ⟨f ‘ A, value_mem_range hf hA, hxFA⟩)
  · obtain ⟨B, hB, hxB⟩ := mem_sUnion_iff.mp hxF
    obtain ⟨A, hAB⟩ := mem_range_iff.mp hB
    have hA := (mem_of_mem_functions hf hAB).1
    have hxFA : x ∈ f ‘ A := (value_eq_of_kpair_mem hf hAB).symm ▸ hxB
    refine mem_sUnion_iff.mpr ⟨d ‘ A, value_mem_range hd hA, ?_⟩
    rw [hValues A hA]
    apply mem_setSymmetricDifference.mpr
    refine Or.inr ⟨hxFA, ?_⟩
    intro hxA
    exact hxNotH (mem_sUnion_iff.mpr ⟨A, hA, hxA⟩)

/-- A point in the difference of two unions with common internal indices
already occurs in one pairwise difference. This holds for arbitrary index
sets, not just countable sequences. -/
theorem mem_setSymmetricDifference_range_unions {I f g Y Z x : V}
    (hf : f ∈ Y ^ I) (hg : g ∈ Z ^ I)
    (hx : x ∈ setSymmetricDifference (⋃ˢ range f) (⋃ˢ range g)) :
    ∃ i ∈ I, x ∈ setSymmetricDifference (f ‘ i) (g ‘ i) := by
  rcases mem_setSymmetricDifference.mp hx with ⟨hxF, hxNotG⟩ | ⟨hxG, hxNotF⟩
  · obtain ⟨A, hA, hxA⟩ := mem_sUnion_iff.mp hxF
    obtain ⟨i, hiA⟩ := mem_range_iff.mp hA
    have hi := (mem_of_mem_functions hf hiA).1
    refine ⟨i, hi, mem_setSymmetricDifference.mpr (Or.inl ⟨?_, ?_⟩)⟩
    · exact (value_eq_of_kpair_mem hf hiA).symm ▸ hxA
    · intro hxGi
      exact hxNotG (mem_sUnion_iff.mpr ⟨g ‘ i, value_mem_range hg hi, hxGi⟩)
  · obtain ⟨A, hA, hxA⟩ := mem_sUnion_iff.mp hxG
    obtain ⟨i, hiA⟩ := mem_range_iff.mp hA
    have hi := (mem_of_mem_functions hg hiA).1
    refine ⟨i, hi, mem_setSymmetricDifference.mpr (Or.inr ⟨?_, ?_⟩)⟩
    · exact (value_eq_of_kpair_mem hg hiA).symm ▸ hxA
    · intro hxFi
      exact hxNotF (mem_sUnion_iff.mpr ⟨f ‘ i, value_mem_range hf hi, hxFi⟩)

/-- Pairwise differences of supplied internal subset families have a
definable internal graph that covers the difference of their range unions.
No countable choice or restriction on the index set is used. -/
theorem exists_setSymmetricDifference_family {I f g X : V}
    (hf : f ∈ (℘ X) ^ I) (hg : g ∈ (℘ X) ^ I) :
    ∃ d ∈ (℘ X) ^ I,
      (∀ i ∈ I, d ‘ i = setSymmetricDifference (f ‘ i) (g ‘ i)) ∧
      setSymmetricDifference (⋃ˢ range f) (⋃ˢ range g) ⊆ ⋃ˢ range d := by
  have hDef : ℒₛₑₜ-function₁[V]
      (fun i ↦ setSymmetricDifference (f ‘ i) (g ‘ i)) :=
    Language.DefinableFunction₂.comp (F := setSymmetricDifference)
      (Language.DefinableFunction₂.comp (F := value) (.const f) (.projection 0))
      (Language.DefinableFunction₂.comp (F := value) (.const g) (.projection 0))
  obtain ⟨d, hd, hGraph⟩ := graph_exists_mem_function_of_definableFunction
    I (℘ X) (fun i ↦ setSymmetricDifference (f ‘ i) (g ‘ i)) hDef (by
      intro i hi
      exact mem_power_iff.mpr (setSymmetricDifference_subset
        (mem_power_iff.mp (range_subset_of_mem_function hf _ (value_mem_range hf hi)))
        (mem_power_iff.mp (range_subset_of_mem_function hg _ (value_mem_range hg hi)))))
  have hValue i hi : d ‘ i = setSymmetricDifference (f ‘ i) (g ‘ i) :=
    value_eq_of_kpair_mem hd ((hGraph i hi _).mpr rfl)
  refine ⟨d, hd, hValue, ?_⟩
  intro x hx
  obtain ⟨i, hi, hxi⟩ := mem_setSymmetricDifference_range_unions hf hg hx
  exact mem_sUnion_iff.mpr ⟨d ‘ i, value_mem_range hd hi, (hValue i hi).symm ▸ hxi⟩

end LO.FirstOrder.SetTheory
