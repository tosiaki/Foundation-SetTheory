module

public import Foundation.FirstOrder.SetTheory.SmallSubsetDiagonalClub

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

def IsNonstationaryInSmallSubsets (A X κ : V) : Prop :=
  A ⊆ subsetsBelowCardinality X κ ∧ ∃ C, IsClubInSmallSubsets C X κ ∧ C ∩ A = ∅

instance IsNonstationaryInSmallSubsets.definable : ℒₛₑₜ-relation₃[V] IsNonstationaryInSmallSubsets := by
  unfold IsNonstationaryInSmallSubsets
  definability

theorem nonstationaryInSmallSubsets_iff_not_stationary {A X κ : V}
    (hA : A ⊆ subsetsBelowCardinality X κ) :
    IsNonstationaryInSmallSubsets A X κ ↔ ¬ IsStationaryInSmallSubsets A X κ := by
  constructor
  · rintro ⟨_, C, hC, hd⟩ hs
    obtain ⟨a, ha⟩ := hs.2 C hC
    exact not_mem_empty (hd ▸ mem_inter_iff.mpr
      ⟨(mem_inter_iff.mp ha).2, (mem_inter_iff.mp ha).1⟩)
  · intro hn
    have h : ∃ C, IsClubInSmallSubsets C X κ ∧ ¬ IsNonempty (A ∩ C) := by
      by_contra h
      apply hn
      refine ⟨hA, fun C hC ↦ ?_⟩
      by_contra he
      exact h ⟨C, hC, he⟩
    obtain ⟨C, hC, he⟩ := h
    refine ⟨hA, C, hC, mem_ext fun a ↦ ?_⟩
    simp only [not_mem_empty, iff_false]
    intro ha
    exact he ⟨a, mem_inter_iff.mpr ⟨(mem_inter_iff.mp ha).2, (mem_inter_iff.mp ha).1⟩⟩

theorem IsNonstationaryInSmallSubsets.mono {A B X κ : V}
    (hB : IsNonstationaryInSmallSubsets B X κ) (hAB : A ⊆ B) :
    IsNonstationaryInSmallSubsets A X κ := by
  obtain ⟨hBP, C, hC, hd⟩ := hB
  refine ⟨subset_trans hAB hBP, C, hC, mem_ext fun a ↦ ?_⟩
  simp only [not_mem_empty, iff_false]
  intro ha
  exact not_mem_empty (hd ▸ mem_inter_iff.mpr
    ⟨(mem_inter_iff.mp ha).1, hAB a (mem_inter_iff.mp ha).2⟩)

theorem IsNonstationaryInSmallSubsets.union {A B X κ : V}
    (hA : IsNonstationaryInSmallSubsets A X κ) (hB : IsNonstationaryInSmallSubsets B X κ)
    (hAC : HasChoice V) (hκ : IsCardinal κ) (hr : IsRegular κ) (hω : (ω : V) ∈ κ) :
    IsNonstationaryInSmallSubsets (A ∪ B) X κ := by
  obtain ⟨hAP, C, hC, hCA⟩ := hA
  obtain ⟨hBP, E, hE, hEB⟩ := hB
  refine ⟨fun a ha ↦ (mem_union_iff.mp ha).elim (hAP a) (hBP a),
    C ∩ E, hC.inter hE hAC hκ hr hω, mem_ext fun a ↦ ?_⟩
  simp only [not_mem_empty, iff_false]
  intro ha
  obtain ⟨hCE, hAB⟩ := mem_inter_iff.mp ha
  rcases mem_union_iff.mp hAB with h | h
  · exact not_mem_empty (hCA ▸ mem_inter_iff.mpr ⟨(mem_inter_iff.mp hCE).1, h⟩)
  · exact not_mem_empty (hEB ▸ mem_inter_iff.mpr ⟨(mem_inter_iff.mp hCE).2, h⟩)

/-- Dual to diagonal intersection; the empty subset never belongs. -/
noncomputable def smallSubsetDiagonalUnion (D X κ : V) : V :=
  sep (subsetsBelowCardinality X κ) (fun a ↦ ∃ x ∈ a, a ∈ D ‘ x) (by definability)

@[simp] theorem mem_smallSubsetDiagonalUnion {a D X κ : V} :
    a ∈ smallSubsetDiagonalUnion D X κ ↔
      a ∈ subsetsBelowCardinality X κ ∧ ∃ x ∈ a, a ∈ D ‘ x := mem_sep_iff

instance smallSubsetDiagonalUnion.definable : ℒₛₑₜ-function₃[V] smallSubsetDiagonalUnion := by
  have hd : ℒₛₑₜ-relation₄[V] (fun B D X κ ↦ ∀ a, a ∈ B ↔
      a ∈ subsetsBelowCardinality X κ ∧ ∃ x ∈ a, a ∈ D ‘ x) := by definability
  apply hd.of_iff
  intro v
  change v 0 = smallSubsetDiagonalUnion (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff, mem_smallSubsetDiagonalUnion]

theorem smallSubsetDiagonalUnion_nonstationary (hAC : HasChoice V) {D X κ : V}
    (hκ : IsCardinal κ) (hr : IsRegular κ) (hω : (ω : V) ∈ κ)
    (hNS : ∀ x ∈ X, IsNonstationaryInSmallSubsets (D ‘ x) X κ) :
    IsNonstationaryInSmallSubsets (smallSubsetDiagonalUnion D X κ) X κ := by
  obtain ⟨E, hE, hChoice⟩ := hAC.select_definable_relation X (℘ (subsetsBelowCardinality X κ))
    (fun x C ↦ IsClubInSmallSubsets C X κ ∧ C ∩ (D ‘ x) = ∅) (by definability) (by
      intro x hx
      obtain ⟨_, C, hC, hd⟩ := hNS x hx
      exact ⟨C, mem_power_iff.mpr hC.1.1, hC, hd⟩)
  have hClub := smallSubsetDiagonalIntersection_club hAC hκ hr hω hE
    (fun x hx ↦ (hChoice x hx).1)
  refine ⟨fun a ha ↦ (mem_smallSubsetDiagonalUnion.mp ha).1,
    smallSubsetDiagonalIntersection E X κ, hClub, mem_ext fun a ↦ ?_⟩
  simp only [not_mem_empty, iff_false]
  intro ha
  obtain ⟨haE, haD⟩ := mem_inter_iff.mp ha
  obtain ⟨haP, x, hxa, haDx⟩ := mem_smallSubsetDiagonalUnion.mp haD
  have hxX := (mem_subsetsBelowCardinality.mp haP).1 x hxa
  exact not_mem_empty ((hChoice x hxX).2 ▸ mem_inter_iff.mpr
    ⟨(mem_smallSubsetDiagonalIntersection.mp haE).2 x hxa, haDx⟩)

end LO.FirstOrder.SetTheory
