module

public import Foundation.FirstOrder.SetTheory.Topology
public import Foundation.FirstOrder.SetTheory.WellOrdering

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- In ZF a countable set has a choice function on all of its nonempty
subsets: choose the member with least natural-number code. -/
theorem exists_countablePowerChoice {X : V} (hX : X ≤# (ω : V)) :
    ∃ c ∈ X ^ nonemptySubsets X,
      ∀ A, A ⊆ X → IsNonempty A → c ‘ A ∈ A := by
  obtain ⟨e, he, hInj⟩ := hX
  let R : V → V → Prop := fun A x ↦ x ∈ X ∧ x ∈ A ∧
    ∀ y, y ∈ X → y ∈ A → e ‘ x ⊆ e ‘ y
  have hR : ℒₛₑₜ-relation[V] R := by dsimp [R]; definability
  have hUnique : ∀ A ∈ nonemptySubsets X, ∃! x, R A x := by
    intro A hA
    obtain ⟨hAX, hNe⟩ := mem_sep_iff.mp hA
    have hSub := mem_power_iff.mp hAX
    apply exists_unique_least_code_of_countable_pred he hInj
      (P := fun x ↦ x ∈ A) (by definability)
    obtain ⟨x, hx⟩ := hNe
    exact ⟨x, hSub x hx, hx⟩
  obtain ⟨c, hFunc, hDom, hGraph⟩ := replacement_graph_exists_on_of_definableRelation
    (nonemptySubsets X) R hR hUnique
  have hc : c ∈ X ^ nonemptySubsets X := by
    letI := hFunc
    apply mem_function.intro
    · intro p hp
      obtain ⟨A, hA, x, hx, rfl⟩ := mem_prod_iff.mp
        (subset_prod_of_mem_function (IsFunction.mem_function c) p hp)
      have hAN : A ∈ nonemptySubsets X := hDom ▸ hA
      exact kpair_mem_iff.mpr ⟨hAN, ((hGraph A hAN x).mp hp).1⟩
    · intro A hA
      obtain ⟨x, hx, hUnique⟩ := hUnique A hA
      exact ⟨x, (hGraph A hA x).mpr hx,
        fun y hy ↦ hUnique y ((hGraph A hA y).mp hy)⟩
  refine ⟨c, hc, ?_⟩
  intro A hAX hNe
  have hA : A ∈ nonemptySubsets X := mem_sep_iff.mpr ⟨mem_power_iff.mpr hAX, hNe⟩
  obtain ⟨x, hx, hPair⟩ := exists_of_mem_function hc A hA
  rw [value_eq_of_kpair_mem hc hPair]
  exact ((hGraph A hA x).mp hPair).2.1

end LO.FirstOrder.SetTheory
