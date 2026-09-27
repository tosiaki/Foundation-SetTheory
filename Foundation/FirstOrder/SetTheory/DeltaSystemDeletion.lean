module

public import Foundation.FirstOrder.SetTheory.DeltaSystems

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

noncomputable def deletedPointFamily (A x : V) : V :=
  repl A (fun a b ↦ b = a \ {x}) (by definability) (fun a ↦ ⟨a \ {x}, rfl, fun _ h ↦ h⟩)

@[simp] theorem mem_deletedPointFamily {A x b : V} :
    b ∈ deletedPointFamily A x ↔ ∃ a ∈ A, b = a \ {x} := by
  simp only [deletedPointFamily, mem_repl_iff]

instance deletedPointFamily.definable : ℒₛₑₜ-function₂[V] deletedPointFamily := by
  have hd : ℒₛₑₜ-relation₃[V] (fun B A x ↦ ∀ b, b ∈ B ↔ ∃ a ∈ A, b = a \ {x}) := by
    definability
  apply hd.of_iff
  intro v
  change v 0 = deletedPointFamily (v 1) (v 2) ↔ _
  simp only [mem_ext_iff, mem_deletedPointFamily]

theorem insert_deleted_point {a x : V} (hx : x ∈ a) : insert x (a \ {x}) = a := by
  apply mem_ext_iff.mpr
  intro y
  simp only [mem_insert, mem_sdiff_iff, mem_singleton_iff]
  constructor
  · rintro (rfl | ⟨hy, _⟩)
    · exact hx
    · exact hy
  · intro hy
    by_cases he : y = x
    · exact Or.inl he
    · exact Or.inr ⟨hy, he⟩

theorem deletedPointFamily_cardEQ {A x : V} (hx : ∀ a ∈ A, x ∈ a) :
    deletedPointFamily A x ≋ A := by
  obtain ⟨e, he, heg⟩ := graph_exists_mem_function_of_definableFunction A (deletedPointFamily A x)
    (fun a ↦ a \ {x}) (by definability)
    (fun a ha ↦ mem_deletedPointFamily.mpr ⟨a, ha, rfl⟩)
  have hi : Injective e := by
    intro a b c hac hbc
    have ha := (mem_of_mem_functions he hac).1
    have hb := (mem_of_mem_functions he hbc).1
    have hh := congrArg (insert x) (((heg a ha c).mp hac).symm.trans ((heg b hb c).mp hbc))
    simpa only [insert_deleted_point (hx a ha), insert_deleted_point (hx b hb)] using hh
  have hr : range e = deletedPointFamily A x := by
    apply subset_antisymm (range_subset_of_mem_function he)
    intro b hb
    obtain ⟨a, ha, hb⟩ := mem_deletedPointFamily.mp hb
    exact mem_range_of_kpair_mem ((heg a ha b).mpr hb)
  exact (CardEQ.of_bijective ⟨he, hi, hr⟩).symm

/-- Put the common point back after applying induction to the deleted family. -/
theorem lift_deleted_deltaSystem {A x K r : V}
    (hx : ∀ a ∈ A, x ∈ a) (hK : K ⊆ deletedPointFamily A x)
    (hUn : ¬ K ≤# (ω : V)) (hDelta : IsDeltaSystem K r) :
    ∃ H, H ⊆ A ∧ ¬ H ≤# (ω : V) ∧ IsDeltaSystem H (insert x r) := by
  have hInto b (hb : b ∈ K) : insert x b ∈ A := by
    obtain ⟨a, ha, rfl⟩ := mem_deletedPointFamily.mp (hK b hb)
    simpa only [insert_deleted_point (hx a ha)] using ha
  have hNot b (hb : b ∈ K) : x ∉ b := by
    obtain ⟨a, _, rfl⟩ := mem_deletedPointFamily.mp (hK b hb)
    intro hh
    exact (mem_sdiff_iff.mp hh).2 (mem_singleton_iff.mpr rfl)
  have hDelete b (hb : b ∈ K) : (insert x b) \ {x} = b := by
    apply mem_ext_iff.mpr
    intro y
    simp only [mem_sdiff_iff, mem_insert, mem_singleton_iff]
    constructor
    · rintro ⟨he | hy, hn⟩
      · exact (hn he).elim
      · exact hy
    · intro hy
      exact ⟨Or.inr hy, fun he ↦ hNot b hb (he ▸ hy)⟩
  obtain ⟨e, he, heg⟩ := graph_exists_mem_function_of_definableFunction K A
    (insert x) (by definability) hInto
  have hi : Injective e := by
    intro a b c hac hbc
    have ha := (mem_of_mem_functions he hac).1
    have hb := (mem_of_mem_functions he hbc).1
    have hh := congrArg (fun z : V ↦ z \ {x})
      (((heg a ha c).mp hac).symm.trans ((heg b hb c).mp hbc))
    simpa only [hDelete a ha, hDelete b hb] using hh
  refine ⟨range e, range_subset_of_mem_function he,
    fun hc ↦ hUn ((show K ≤# range e from ⟨e, mem_function_range_of_mem_function he, hi⟩).trans hc), ?_⟩
  intro a ha b hb hab
  obtain ⟨c, hca⟩ := mem_range_iff.mp ha
  obtain ⟨d, hdb⟩ := mem_range_iff.mp hb
  have hc := (mem_of_mem_functions he hca).1
  have hd := (mem_of_mem_functions he hdb).1
  have hca' := (heg c hc a).mp hca
  have hdb' := (heg d hd b).mp hdb
  have hcd : c ≠ d := fun hh ↦ hab (hca'.trans ((congrArg (insert x) hh).trans hdb'.symm))
  rw [hca', hdb', ← hDelta c hc d hd hcd]
  apply mem_ext_iff.mpr
  intro y
  simp only [mem_inter_iff, mem_insert]
  tauto

end LO.FirstOrder.SetTheory
