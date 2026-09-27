module

public import Foundation.FirstOrder.SetTheory.NormalSuccessorCardinality
public import Foundation.FirstOrder.SetTheory.RationalOrderCopies

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- One internal rational labeling for every immediate-successor set. -/
def HasRationalSuccessorLabels (R T L : V) : Prop :=
  L ∈ (℘ (T ×ˢ (rationals : V))) ^ T ∧
    ∀ p ∈ T, Bijective (L ‘ p) (treeImmediateSuccessors R T p) (rationals : V)

instance HasRationalSuccessorLabels.definable : ℒₛₑₜ-relation₃[V] HasRationalSuccessorLabels := by
  unfold HasRationalSuccessorLabels
  definability

theorem IsSuslinTree.exists_rational_successor_labels {R T : V}
    (h : IsSuslinTree R T) (hN : IsNormalTree R T) (hAC : HasChoice V) :
    ∃ L, HasRationalSuccessorLabels R T L := by
  obtain ⟨L, hL, hs⟩ := hAC.select_definable_relation T (℘ (T ×ˢ (rationals : V)))
    (fun p e ↦ Bijective e (treeImmediateSuccessors R T p) (rationals : V)) (by definability) (by
      intro p hp
      obtain ⟨e, he⟩ := ((h.immediateSuccessors_cardEQ_omega hN hAC hp).trans
        rationals_cardEQ_omega.symm).exists_bijective
      refine ⟨e, mem_power_iff.mpr ?_, he⟩
      intro q hq
      obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod_iff.mp (subset_prod_of_mem_function he.mem_function q hq)
      exact kpair_mem_iff.mpr ⟨(mem_treeImmediateSuccessors.mp hx).1, hy⟩)
  exact ⟨L, hL, hs⟩

noncomputable def treeSuccessorOrder (R T L p : V) : V :=
  rationalOrderCopy (L ‘ p) (treeImmediateSuccessors R T p)

instance treeSuccessorOrder.definable : ℒₛₑₜ-function₄[V] treeSuccessorOrder := by
  have hd : ℒₛₑₜ-relation₅[V] (fun S R T L p ↦ ∀ q, q ∈ S ↔
    q ∈ treeImmediateSuccessors R T p ×ˢ treeImmediateSuccessors R T p ∧
      rationalLT ((L ‘ p) ‘ (kpair.π₁ q)) ((L ‘ p) ‘ (kpair.π₂ q))) := by definability
  apply hd.of_iff
  intro v
  change v 0 = treeSuccessorOrder (v 1) (v 2) (v 3) (v 4) ↔ _
  simp only [mem_ext_iff, treeSuccessorOrder, rationalOrderCopy, mem_sep_iff]

@[simp] theorem kpair_mem_treeSuccessorOrder {R T L p x y : V} :
    ⟨x,y⟩ₖ ∈ treeSuccessorOrder R T L p ↔
      x ∈ treeImmediateSuccessors R T p ∧ y ∈ treeImmediateSuccessors R T p ∧
      rationalLT ((L ‘ p) ‘ x) ((L ‘ p) ‘ y) := kpair_mem_rationalOrderCopy

theorem HasRationalSuccessorLabels.dense {R T L p : V}
    (h : HasRationalSuccessorLabels R T L) (hp : p ∈ T) :
    IsDenselyOrderedOn (treeSuccessorOrder R T L p) (treeImmediateSuccessors R T p) :=
  (h.2 p hp).rationalOrderCopy_dense

theorem HasRationalSuccessorLabels.noEndpoints {R T L p : V}
    (h : HasRationalSuccessorLabels R T L) (hp : p ∈ T) :
    HasNoOrderEndpoints (treeSuccessorOrder R T L p) (treeImmediateSuccessors R T p) :=
  (h.2 p hp).rationalOrderCopy_noEndpoints

end LO.FirstOrder.SetTheory
