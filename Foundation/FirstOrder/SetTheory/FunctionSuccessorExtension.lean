module

public import Foundation.FirstOrder.SetTheory.Function

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- Append one value to a set-coded function with domain n. -/
noncomputable def functionAppend (f n y : V) : V := insert ⟨n, y⟩ₖ f

instance functionAppend.definable : ℒₛₑₜ-function₃[V] functionAppend := by
  unfold functionAppend
  definability

theorem functionAppend_mem_function {f n y Y : V}
    (hf : f ∈ Y ^ n) (hy : y ∈ Y) : functionAppend f n y ∈ Y ^ succ n := by
  letI : IsFunction f := IsFunction.of_mem hf
  have hn : n ∉ domain f := by
    rw [domain_eq_of_mem_function hf]
    exact mem_irrefl n
  letI : IsFunction (functionAppend f n y) := IsFunction.insert f n y hn
  have hd : domain (functionAppend f n y) = succ n := by
    simp only [functionAppend, domain_insert, domain_eq_of_mem_function hf]
    rfl
  have hr : range (functionAppend f n y) ⊆ Y := by
    intro z hz
    rw [functionAppend, range_insert] at hz
    exact (mem_insert.mp hz).elim (fun he ↦ he ▸ hy) (range_subset_of_mem_function hf z)
  have hh := IsFunction.mem_function (functionAppend f n y)
  rw [hd] at hh
  exact mem_function_of_mem_function_of_subset hh hr

theorem functionAppend_value_old {f n y Y i : V}
    (hf : f ∈ Y ^ n) (hy : y ∈ Y) (hi : i ∈ n) :
    (functionAppend f n y) ‘ i = f ‘ i := by
  obtain ⟨z, _, hiz⟩ := exists_of_mem_function hf i hi
  exact (value_eq_of_kpair_mem (functionAppend_mem_function hf hy)
    (mem_insert.mpr (Or.inr hiz))).trans (value_eq_of_kpair_mem hf hiz).symm

theorem functionAppend_value_last {f n y Y : V}
    (hf : f ∈ Y ^ n) (hy : y ∈ Y) : (functionAppend f n y) ‘ n = y :=
  value_eq_of_kpair_mem (functionAppend_mem_function hf hy) (mem_insert.mpr (Or.inl rfl))

end LO.FirstOrder.SetTheory
