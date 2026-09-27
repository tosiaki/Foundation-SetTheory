module

public import Foundation.FirstOrder.SetTheory.WeaklyCompact
public import Foundation.FirstOrder.SetTheory.FinitePartitionRelation

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Homogeneous at each finite size; the chosen color may depend on the size. -/
def HasRamseyProperty (X : V) : Prop :=
  ∀ R B, R ∪ B = finiteSubsets X → R ∩ B = ∅ →
    ∃ H, H ⊆ X ∧ H ≋ X ∧ ∀ n ∈ (ω : V),
      subsetsOfCardinality H n ⊆ R ∨ subsetsOfCardinality H n ⊆ B

instance HasRamseyProperty.definable : ℒₛₑₜ-predicate[V] HasRamseyProperty := by
  unfold HasRamseyProperty
  definability

/-- Infinite cardinals satisfying the simultaneous finite-arity partition property. -/
def IsRamseyCardinal (κ : V) : Prop :=
  IsCardinal κ ∧ (ω : V) ⊆ κ ∧ HasRamseyProperty κ

instance IsRamseyCardinal.definable : ℒₛₑₜ-predicate[V] IsRamseyCardinal := by
  unfold IsRamseyCardinal
  definability

theorem sizedSubsets_subset_finiteSubsets {X n : V} (hn : n ∈ (ω : V)) :
    subsetsOfCardinality X n ⊆ finiteSubsets X := by
  intro s hs
  obtain ⟨hsub, he⟩ := mem_subsetsOfCardinality.mp hs
  exact mem_finiteSubsets.mpr ⟨hsub, n, hn, he⟩

/-- The Ramsey property in particular yields the symmetric two-color pair property, in ZF. -/
theorem HasRamseyProperty.pair_partition {X : V} (h : HasRamseyProperty X) :
    HasAsymmetricPairPartitionRelation X X X := by
  intro R B hp
  have hR : R ⊆ finiteSubsets X := by
    intro s hs
    exact sizedSubsets_subset_finiteSubsets two_mem_ω s
      (hp.1 ▸ mem_union_iff.mpr (Or.inl hs))
  let D := finiteSubsets X \ R
  have hu : R ∪ D = finiteSubsets X := by
    apply mem_ext_iff.mpr
    intro s
    constructor
    · intro hs
      exact (mem_union_iff.mp hs).elim (hR s) (fun hh ↦ (mem_sdiff_iff.mp hh).1)
    · intro hs
      by_cases hh : s ∈ R
      · exact mem_union_iff.mpr (Or.inl hh)
      · exact mem_union_iff.mpr (Or.inr (mem_sdiff_iff.mpr ⟨hs, hh⟩))
  have hd : R ∩ D = ∅ := by
    apply subset_antisymm _ (empty_subset _)
    intro s hs
    have hh := mem_inter_iff.mp hs
    exact ((mem_sdiff_iff.mp hh.2).2 hh.1).elim
  obtain ⟨H, hH, hsize, hh⟩ := h R D hu hd
  rcases hh 2 two_mem_ω with hr | hb
  · exact Or.inl ⟨H, hH, hsize, hr⟩
  · refine Or.inr ⟨H, hH, hsize, ?_⟩
    intro s hs
    have hnot := (mem_sdiff_iff.mp (hb s hs)).2
    exact (mem_union_iff.mp (hp.1.symm ▸ subsetsOfCardinality_mono hH s hs)).resolve_left hnot

end LO.FirstOrder.SetTheory
