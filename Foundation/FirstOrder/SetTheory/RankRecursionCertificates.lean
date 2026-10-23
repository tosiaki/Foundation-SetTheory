module

public import Foundation.FirstOrder.SetTheory.RankRecursion

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Restricting a definable class graph twice agrees with constructing
the smaller graph directly. The domain sets are arbitrary native sets. -/
theorem classFunctionRestriction_restrict_of_subset (G : V → V)
    (hG : ℒₛₑₜ-function₁[V] G) {A B : V} (hBA : B ⊆ A) :
    (classFunctionRestriction G hG A) ↾ B = classFunctionRestriction G hG B := by
  apply classFunctionRestriction_eq_of_graph hG
    (IsFunction.restrict (classFunctionRestriction G hG A) B)
  · rw [domain_restrict_eq, domain_classFunctionRestriction]
    exact inter_eq_right_of_subset hBA
  · intro x hx y
    simp only [kpair_mem_restrict_iff, kpair_mem_classFunctionRestriction, hx, and_true]
    exact and_iff_right (hBA x hx)

/-- A rank-recursion certificate remains a certificate after restriction
to any rank-downward-closed set. A need not lie inside the old domain:
the new domain is their intersection. No definability of F is needed. -/
theorem IsRankRecursionGraph.restrict {F : V → V → V} {f A : V}
    (hf : IsRankRecursionGraph F f)
    (hA : ∀ x ∈ A, cumulativeHierarchy (rank x) ⊆ A) :
    IsRankRecursionGraph F (f ↾ A) := by
  letI := hf.1
  refine ⟨IsFunction.restrict f A, ?_, ?_⟩
  · intro x hx y hy
    obtain ⟨hxD, hxA⟩ := mem_inter_iff.mp (domain_restrict_eq f A ▸ hx)
    rw [domain_restrict_eq]
    exact mem_inter_iff.mpr ⟨hf.2.1 x hxD y hy, hA x hxA y hy⟩
  · intro x hx
    obtain ⟨hxD, hxA⟩ := mem_inter_iff.mp (domain_restrict_eq f A ▸ hx)
    rw [restrict_restrict_of_subset (hA x hxA)]
    exact kpair_mem_restrict_iff.mpr ⟨hf.2.2 x hxD, hxA⟩

/-- Every genuine hierarchy stage is rank-downward closed. In particular,
a successor stage may be used; no limit-stage or cardinal hypothesis is
necessary for a rank-recursion certificate domain. -/
theorem cumulativeHierarchy_rank_closed {α : V} (hα : IsOrdinal α) :
    ∀ x ∈ cumulativeHierarchy α,
      cumulativeHierarchy (rank x) ⊆ cumulativeHierarchy α :=
  fun _x hx ↦ cumulativeHierarchy_subset_of_mem hα
    (rank_mem_of_mem_cumulativeHierarchy hα hx)

/-- Restrict the actual native rank-recursive solution to a set-sized
rank-downward-closed domain. The history is literally the smaller class
restriction, so the resulting set is an exact recursion certificate. -/
theorem rankRecursion_restriction_isRankRecursionGraph (F : V → V → V)
    (hF : ℒₛₑₜ-function₂[V] F) (A : V)
    (hA : ∀ x ∈ A, cumulativeHierarchy (rank x) ⊆ A) :
    IsRankRecursionGraph F
      (classFunctionRestriction (rankRecursion F hF) (rankRecursion.definable F hF) A) := by
  refine ⟨inferInstance, ?_, ?_⟩
  · simpa only [domain_classFunctionRestriction] using hA
  · intro x hx
    have hxA : x ∈ A := by simpa only [domain_classFunctionRestriction] using hx
    rw [classFunctionRestriction_restrict_of_subset _ _ (hA x hxA)]
    apply kpair_mem_classFunctionRestriction.mpr
    exact ⟨hxA, (rankRecursion_eq F hF x).symm⟩

/-- Values on the supplied domain occur as actual ordered pairs in the
certificate graph, not merely as values of a totalized lookup function. -/
theorem rankRecursion_restriction_pair (F : V → V → V)
    (hF : ℒₛₑₜ-function₂[V] F) {A x : V} (hx : x ∈ A) :
    ⟨x, rankRecursion F hF x⟩ₖ ∈
      classFunctionRestriction (rankRecursion F hF) (rankRecursion.definable F hF) A :=
  kpair_mem_classFunctionRestriction.mpr ⟨hx, rfl⟩

/-- A canonical certificate domain contains x and all lower-rank sets.
This construction applies to every native x, not just HF objects. -/
theorem rankRecursion_stage_isRankRecursionGraph (F : V → V → V)
    (hF : ℒₛₑₜ-function₂[V] F) (x : V) :
    IsRankRecursionGraph F
      (classFunctionRestriction (rankRecursion F hF) (rankRecursion.definable F hF)
        (cumulativeHierarchy (succ (rank x)))) := by
  letI := rank_isOrdinal x
  exact rankRecursion_restriction_isRankRecursionGraph F hF _
    (cumulativeHierarchy_rank_closed (IsOrdinal.succ (α := rank x)))

theorem rankRecursion_stage_pair (F : V → V → V)
    (hF : ℒₛₑₜ-function₂[V] F) (x : V) :
    ⟨x, rankRecursion F hF x⟩ₖ ∈
      classFunctionRestriction (rankRecursion F hF) (rankRecursion.definable F hF)
        (cumulativeHierarchy (succ (rank x))) :=
  rankRecursion_restriction_pair F hF (mem_cumulativeHierarchy_succ_rank x)

end LO.FirstOrder.SetTheory

