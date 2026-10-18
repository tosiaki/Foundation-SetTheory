module

public import Foundation.FirstOrder.SetTheory.ExtendedFiniteIndexedAddition

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

theorem hasIndexedExtendedSum_singleton {μ x : V}
    (hμ : μ ∈ (extendedNonnegativeReals : V) ^ ({x} : V)) :
    HasIndexedExtendedSum μ {x} (μ ‘ x) := by
  let e := ({⟨(0 : V), x⟩ₖ} : V)
  have heFun : e ∈ ({x} : V) ^ succ (0 : V) := by
    apply mem_function.intro
    · intro z hz
      have heq := mem_singleton_iff.mp hz
      subst z
      exact kpair_mem_iff.mpr ⟨mem_succ_self 0, mem_singleton_iff.mpr rfl⟩
    · intro i hi
      have hi0 : i = 0 := (mem_succ_iff.mp hi).elim id (fun hi ↦ False.elim (not_mem_empty hi))
      subst i
      exact ⟨x, mem_singleton_iff.mpr rfl,
        fun y hy ↦ (kpair_inj (mem_singleton_iff.mp hy)).2⟩
  have he : Bijective e (succ (0 : V)) {x} := by
    refine ⟨heFun, ?_, ?_⟩
    · intro i j y hi hj
      exact ((kpair_inj (mem_singleton_iff.mp hi)).1).trans
        (kpair_inj (mem_singleton_iff.mp hj)).1.symm
    · ext y
      simp only [e, mem_range_iff, mem_singleton_iff, kpair_iff]
      constructor
      · rintro ⟨i, _, hy⟩
        exact hy
      · intro hy
        exact ⟨0, rfl, hy⟩
  obtain ⟨a, p, hp, hav, _, hSum⟩ :=
    exists_extendedFiniteSumSequence_of_bijective (ω_succ_closed zero_mem_ω) he hμ
  have he0 : e ‘ (0 : V) = x := value_eq_of_kpair_mem heFun (mem_singleton_iff.mpr rfl)
  have ha0 := range_subset_of_mem_function hp.1 _ (value_mem_range hp.1 zero_mem_ω)
  have hValue : p ‘ (succ (0 : V)) = μ ‘ x := by
    rw [hp.2.2.2 0 zero_mem_ω, hp.2.2.1,
      extendedNonnegativeRealAdd_comm zero_mem_extendedNonnegativeReals ha0,
      extendedNonnegativeRealAdd_zero_right ha0, hav 0 (mem_succ_self 0), he0]
  rwa [hValue] at hSum

end LO.FirstOrder.SetTheory
