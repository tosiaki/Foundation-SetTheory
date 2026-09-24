module

public import Foundation.FirstOrder.SetTheory.SmallSubsets

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

noncomputable def predecessorsWithin (R X x : V) : V :=
  sep X (fun y ↦ ⟨y, x⟩ₖ ∈ R) (by definability)

@[simp] theorem mem_predecessorsWithin {R X x y : V} :
    y ∈ predecessorsWithin R X x ↔ y ∈ X ∧ ⟨y, x⟩ₖ ∈ R := mem_sep_iff

instance predecessorsWithin.definable : ℒₛₑₜ-function₃[V] predecessorsWithin := by
  have hd : ℒₛₑₜ-relation₄[V] (fun A R X x ↦ ∀ y, y ∈ A ↔ y ∈ X ∧ ⟨y, x⟩ₖ ∈ R) := by definability
  apply hd.of_iff
  intro v
  change v 0 = predecessorsWithin (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff, mem_predecessorsWithin]

/-- A total strict comparison with at most κ predecessors at each point
has size at most κ⁺. Transitivity is not needed for this counting fact. -/
theorem HasChoice.cardLE_hartogs_of_small_predecessors (hAC : HasChoice V)
    {R X κ : V} (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ)
    (ht : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → ⟨x, y⟩ₖ ∈ R ∨ ⟨y, x⟩ₖ ∈ R)
    (hp : ∀ x ∈ X, predecessorsWithin R X x ≤# κ) : X ≤# hartogs κ := by
  by_contra hn
  let θ := hartogs κ
  have hθ := hartogs_isCardinal κ
  have hκθ : κ ⊆ θ := hθ.1.transitive _ (hartogs_least_cardinal_above_of_isCardinal hκ).2.1
  have hωθ := subset_trans hωκ hκθ
  have hθX : θ ≤# X := by
    letI := hθ.1
    letI := (hAC.card_spec X).1.1
    rcases IsOrdinal.subset_or_supset θ (card X) with h | h
    · exact (cardLE_of_subset h).trans (hAC.card_spec X).2.le
    · exact (hn ((hAC.card_spec X).2.ge.trans (cardLE_of_subset h))).elim
  obtain ⟨e, he, hinj⟩ := hθX
  let B := range e
  have hB : B ⊆ X := range_subset_of_mem_function he
  have hθB : θ ≋ B := CardEQ.of_bijective ⟨mem_function_range_of_mem_function he, hinj, rfl⟩
  obtain ⟨q, hq, hs⟩ := graph_exists_mem_function_of_definableFunction B (℘ X)
    (predecessorsWithin R X) (by definability) (fun _ _ ↦ mem_power_iff.mpr sep_subset)
  have hv (x : V) (hx : x ∈ B) : q ‘ x = predecessorsWithin R X x :=
    value_eq_of_kpair_mem hq ((hs x hx _).mpr rfl)
  have hu : ⋃ˢ range q ≤# θ := hAC.sUnion_cardLE_of_bound hθ hωθ
    ((hAC.range_cardLE hq).trans hθB.ge) (by
      intro A hA
      obtain ⟨x, hxA⟩ := mem_range_iff.mp hA
      have hx := (mem_of_mem_functions hq hxA).1
      have heq := value_eq_of_kpair_mem hq hxA
      rw [hv x hx] at heq
      exact heq ▸ (hp x (hB x hx)).trans (cardLE_of_subset hκθ))
  have hall : B ∪ ⋃ˢ range q ≤# θ := hAC.union_cardLE_of_bound hθ hωθ hθB.ge hu
  have hex : ∃ x ∈ X, x ∉ B ∪ ⋃ˢ range q := by
    by_contra hh
    push_neg at hh
    exact hn ((cardLE_of_subset hh).trans hall)
  obtain ⟨x, hx, hxout⟩ := hex
  have hBP : B ⊆ predecessorsWithin R X x := by
    intro y hy
    have hne : y ≠ x := fun heq ↦ hxout (mem_union_iff.mpr (Or.inl (heq ▸ hy)))
    refine mem_predecessorsWithin.mpr ⟨hB y hy, ?_⟩
    rcases ht y (hB y hy) x hx hne with h | h
    · exact h
    · have hxP := mem_predecessorsWithin.mpr ⟨hx, h⟩
      have hxQ : x ∈ q ‘ y := (hv y hy).symm ▸ hxP
      exact (hxout (mem_union_iff.mpr (Or.inr
        (mem_sUnion_iff.mpr ⟨q ‘ y, value_mem_range hq hy, hxQ⟩)))).elim
  exact hartogs_not_cardLE κ (hθB.le.trans ((cardLE_of_subset hBP).trans (hp x hx)))

end LO.FirstOrder.SetTheory
