module

public import Foundation.FirstOrder.SetTheory.Function

@[expose] public section

namespace LO.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- A nontrivial Boolean algebra internal to set theory. The carrier, join,
meet, complement, zero, and one are all sets. Binary operations are functions
on the ordered-pair product; zero and one are explicit distinguished elements.
No ambient Lean Boolean algebra structure or choice axiom is used. -/
def IsBooleanAlgebraOn (B j m c z o : V) : Prop :=
  j ∈ B ^ (B ×ˢ B) ∧ m ∈ B ^ (B ×ˢ B) ∧ c ∈ B ^ B ∧
  z ∈ B ∧ o ∈ B ∧ z ≠ o ∧
  (∀ a ∈ B, ∀ b ∈ B,
    j ‘ ⟨a, b⟩ₖ = j ‘ ⟨b, a⟩ₖ ∧
    m ‘ ⟨a, b⟩ₖ = m ‘ ⟨b, a⟩ₖ ∧
    j ‘ ⟨a, m ‘ ⟨a, b⟩ₖ⟩ₖ = a ∧
    m ‘ ⟨a, j ‘ ⟨a, b⟩ₖ⟩ₖ = a) ∧
  (∀ a ∈ B, ∀ b ∈ B, ∀ d ∈ B,
    j ‘ ⟨j ‘ ⟨a, b⟩ₖ, d⟩ₖ = j ‘ ⟨a, j ‘ ⟨b, d⟩ₖ⟩ₖ ∧
    m ‘ ⟨m ‘ ⟨a, b⟩ₖ, d⟩ₖ = m ‘ ⟨a, m ‘ ⟨b, d⟩ₖ⟩ₖ ∧
    j ‘ ⟨a, m ‘ ⟨b, d⟩ₖ⟩ₖ = m ‘ ⟨j ‘ ⟨a, b⟩ₖ, j ‘ ⟨a, d⟩ₖ⟩ₖ ∧
    m ‘ ⟨a, j ‘ ⟨b, d⟩ₖ⟩ₖ = j ‘ ⟨m ‘ ⟨a, b⟩ₖ, m ‘ ⟨a, d⟩ₖ⟩ₖ) ∧
  (∀ a ∈ B, j ‘ ⟨a, c ‘ a⟩ₖ = o ∧ m ‘ ⟨a, c ‘ a⟩ₖ = z)

instance IsBooleanAlgebraOn.definable :
    Language.DefinableRel₆ ℒₛₑₜ (IsBooleanAlgebraOn (V := V)) := by
  unfold IsBooleanAlgebraOn
  aesop (config := { maxRuleApplications := 1000, terminal := true })
    (rule_sets := [Definability])

/-- An algebra of subsets of X. The empty underlying space is allowed here;
it yields a Boolean algebra with distinct zero and one exactly when X is nonempty. -/
structure IsAlgebraOfSubsetsOn (B X : V) : Prop where
  subset_space : ∀ A ∈ B, A ⊆ X
  empty_mem : ∅ ∈ B
  space_mem : X ∈ B
  union_mem : ∀ A ∈ B, ∀ C ∈ B, A ∪ C ∈ B
  inter_mem : ∀ A ∈ B, ∀ C ∈ B, A ∩ C ∈ B
  compl_mem : ∀ A ∈ B, X \ A ∈ B

instance IsAlgebraOfSubsetsOn.definable :
    ℒₛₑₜ-relation[V] IsAlgebraOfSubsetsOn := by
  have hd : ℒₛₑₜ-relation[V] (fun B X : V ↦
      (∀ A ∈ B, A ⊆ X) ∧ ∅ ∈ B ∧ X ∈ B ∧
      (∀ A ∈ B, ∀ C ∈ B, A ∪ C ∈ B) ∧
      (∀ A ∈ B, ∀ C ∈ B, A ∩ C ∈ B) ∧
      (∀ A ∈ B, X \ A ∈ B)) := by definability
  apply hd.of_iff
  intro v
  exact ⟨fun h ↦ ⟨h.subset_space, h.empty_mem, h.space_mem,
      h.union_mem, h.inter_mem, h.compl_mem⟩,
    fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩⟩

/-- Realize a definable, closed binary operation by an internal function graph. -/
theorem exists_binaryOperation_on (B : V) (F : V → V → V)
    (hDef : ℒₛₑₜ-function₂[V] F) (hClosed : ∀ a ∈ B, ∀ b ∈ B, F a b ∈ B) :
    ∃ f : V, f ∈ B ^ (B ×ˢ B) ∧ ∀ a ∈ B, ∀ b ∈ B, f ‘ ⟨a, b⟩ₖ = F a b := by
  letI := hDef
  have hd : ℒₛₑₜ-function₁[V] (fun p ↦ F (kpair.π₁ p) (kpair.π₂ p)) := by definability
  obtain ⟨f, hf, hGraph⟩ := graph_exists_mem_function_of_definableFunction
    (B ×ˢ B) B (fun p ↦ F (kpair.π₁ p) (kpair.π₂ p)) hd (by
      intro p hp
      obtain ⟨a, ha, b, hb, rfl⟩ := mem_prod_iff.mp hp
      simpa using hClosed a ha b hb)
  refine ⟨f, hf, ?_⟩
  intro a ha b hb
  apply value_eq_of_kpair_mem hf
  apply (hGraph _ (kpair_mem_iff.mpr ⟨ha, hb⟩) _).mpr
  simp

/-- Union, intersection, and relative complement give internal Boolean algebra
operations on any algebra of subsets of a nonempty space. -/
theorem IsAlgebraOfSubsetsOn.exists_booleanAlgebra {B X : V}
    (hB : IsAlgebraOfSubsetsOn B X) (hX : IsNonempty X) :
    ∃ j m c : V, IsBooleanAlgebraOn B j m c ∅ X ∧
      (∀ A ∈ B, ∀ C ∈ B, j ‘ ⟨A, C⟩ₖ = A ∪ C) ∧
      (∀ A ∈ B, ∀ C ∈ B, m ‘ ⟨A, C⟩ₖ = A ∩ C) ∧
      (∀ A ∈ B, c ‘ A = X \ A) := by
  obtain ⟨j, hj, hjval⟩ := exists_binaryOperation_on B (fun a b ↦ a ∪ b)
    (by definability) hB.union_mem
  obtain ⟨m, hm, hmval⟩ := exists_binaryOperation_on B (fun a b ↦ a ∩ b)
    (by definability) hB.inter_mem
  obtain ⟨c, hc, hcGraph⟩ := graph_exists_mem_function_of_definableFunction
    B B (fun a ↦ X \ a) (by definability) hB.compl_mem
  have hcval : ∀ a ∈ B, c ‘ a = X \ a := fun a ha ↦
    value_eq_of_kpair_mem hc ((hcGraph a ha _).mpr rfl)
  refine ⟨j, m, c, ?_, hjval, hmval, hcval⟩
  refine ⟨hj, hm, hc, hB.empty_mem, hB.space_mem,
    (ne_empty_iff_isNonempty.mpr hX).symm, ?_, ?_, ?_⟩
  · intro a ha b hb
    simp only [hjval, hmval, ha, hb, hB.union_mem, hB.inter_mem]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ext x <;>
      simp only [mem_union_iff, mem_inter_iff] <;> tauto
  · intro a ha b hb d hd
    simp only [hjval, hmval, ha, hb, hd, hB.union_mem, hB.inter_mem]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ext x <;>
      simp only [mem_union_iff, mem_inter_iff] <;> tauto
  · intro a ha
    rw [hcval a ha, hjval a ha _ (hB.compl_mem a ha), hmval a ha _ (hB.compl_mem a ha)]
    constructor
    · ext x
      have hx := hB.subset_space a ha x
      simp only [mem_union_iff, mem_sdiff_iff]
      tauto
    · ext x
      simp only [mem_inter_iff, mem_sdiff_iff, not_mem_empty]
      tauto

theorem powerSet_isAlgebraOfSubsets (X : V) : IsAlgebraOfSubsetsOn (℘ X) X := by
  constructor
  · exact fun A hA ↦ mem_power_iff.mp hA
  · simp
  · simp
  · intro A hA C hC
    apply mem_power_iff.mpr
    intro x hx
    rcases mem_union_iff.mp hx with hx | hx
    · exact (mem_power_iff.mp hA) x hx
    · exact (mem_power_iff.mp hC) x hx
  · intro A hA C _
    exact mem_power_iff.mpr (fun x hx ↦ (mem_power_iff.mp hA) x (mem_inter_iff.mp hx).1)
  · intro A _
    exact mem_power_iff.mpr (fun x hx ↦ (mem_sdiff_iff.mp hx).1)

theorem powerSet_exists_booleanAlgebra {X : V} (hX : IsNonempty X) :
    ∃ j m c : V, IsBooleanAlgebraOn (℘ X) j m c ∅ X := by
  obtain ⟨j, m, c, h, _⟩ := (powerSet_isAlgebraOfSubsets X).exists_booleanAlgebra hX
  exact ⟨j, m, c, h⟩

end LO.FirstOrder.SetTheory
