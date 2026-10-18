module

public import Foundation.FirstOrder.SetTheory.ExtendedSetMeasure
public import Foundation.FirstOrder.SetTheory.ExtendedNonnegativeInfimum

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A countable cover with its full extended cost; repetitions count as
separate terms, even when the cover has finite range. -/
def IsCountableCoverCost (μ B A s : V) : Prop :=
  ∃ f, f ∈ B ^ (ω : V) ∧ A ⊆ ⋃ˢ (range f) ∧
    ∃ a, a ∈ (extendedNonnegativeReals : V) ^ (ω : V) ∧
      (∀ n ∈ (ω : V), a ‘ n = μ ‘ (f ‘ n)) ∧ HasExtendedNonnegativeSum a s

instance IsCountableCoverCost.definable : ℒₛₑₜ-relation₄[V] IsCountableCoverCost := by
  unfold IsCountableCoverCost
  definability

noncomputable def countableCoverCosts (μ B A : V) : V :=
  {s ∈ (extendedNonnegativeReals : V); IsCountableCoverCost μ B A s}

@[simp] theorem mem_countableCoverCosts {μ B A s : V} :
    s ∈ countableCoverCosts μ B A ↔
      s ∈ (extendedNonnegativeReals : V) ∧ IsCountableCoverCost μ B A s := mem_sep_iff

/-- The cover-infimum candidate is defined even for sets with no cover:
the infimum of the empty cost set is infinity. Outer-measure axioms are
proved separately from the source-function hypotheses. -/
noncomputable def coverOuterMeasureValue (μ B A : V) : V :=
  extendedNonnegativeInfimum (countableCoverCosts μ B A)

theorem coverOuterMeasureValue_mem (μ B A : V) :
    coverOuterMeasureValue μ B A ∈ (extendedNonnegativeReals : V) :=
  (extendedNonnegativeInfimum_spec (fun s hs ↦ (mem_countableCoverCosts.mp hs).1)).1.1

theorem coverOuterMeasureValue_le_cost {μ B A s : V}
    (hs : IsCountableCoverCost μ B A s) :
    extendedNonnegativeRealLE (coverOuterMeasureValue μ B A) s := by
  obtain ⟨f, hf, hCover, a, ha, hTerms, hSum⟩ := hs
  exact (extendedNonnegativeInfimum_spec
    (fun t ht ↦ (mem_countableCoverCosts.mp ht).1)).1.2 s
    (mem_countableCoverCosts.mpr ⟨hSum.mem_extendedNonnegativeReals,
      f, hf, hCover, a, ha, hTerms, hSum⟩)

theorem coverOuterMeasureValue_mono {μ B A C : V} (hAC : A ⊆ C) :
    extendedNonnegativeRealLE (coverOuterMeasureValue μ B A) (coverOuterMeasureValue μ B C) := by
  apply extendedNonnegativeInfimum_antitone
    (fun s hs ↦ (mem_countableCoverCosts.mp hs).1)
    (fun s hs ↦ (mem_countableCoverCosts.mp hs).1)
  intro s hs
  obtain ⟨hsE, f, hf, hCover, a, ha, hTerms, hSum⟩ := mem_countableCoverCosts.mp hs
  exact mem_countableCoverCosts.mpr ⟨hsE, f, hf, subset_trans hAC hCover, a, ha, hTerms, hSum⟩

/-- A semiring: differences have finite disjoint decompositions. Closure
under unions is deliberately not assumed. -/
def IsSemiringOfSubsetsOn (B X : V) : Prop :=
  (∀ A ∈ B, A ⊆ X) ∧ (∅ : V) ∈ B ∧
  (∀ A ∈ B, ∀ C ∈ B, A ∩ C ∈ B) ∧
  ∀ A ∈ B, ∀ C ∈ B, ∃ H, H ⊆ B ∧ IsFinite H ∧ ⋃ˢ H = A \ C ∧
    ∀ D ∈ H, ∀ E ∈ H, D ≠ E → D ∩ E = ∅

instance IsSemiringOfSubsetsOn.definable : ℒₛₑₜ-relation[V] IsSemiringOfSubsetsOn := by
  unfold IsSemiringOfSubsetsOn
  definability

/-- Cover subadditivity only evaluates the source function on members of
its domain. This is the appropriate formulation for a semiring. -/
def IsExtendedCoverSubadditiveOn (μ B : V) : Prop :=
  ∀ A ∈ B, ∀ s, IsCountableCoverCost μ B A s → extendedNonnegativeRealLE (μ ‘ A) s

instance IsExtendedCoverSubadditiveOn.definable :
    ℒₛₑₜ-relation[V] IsExtendedCoverSubadditiveOn := by
  unfold IsExtendedCoverSubadditiveOn
  definability

end LO.FirstOrder.SetTheory
