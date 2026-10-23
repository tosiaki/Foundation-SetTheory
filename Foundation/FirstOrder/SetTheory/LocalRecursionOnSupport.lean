module

public import Foundation.FirstOrder.SetTheory.LocalRecursionCertificates

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Local certificate soundness needs decreasing ranks only at nodes in
the supplied graph's domain. No global rank decrease, definability of R,
external well-foundedness or standardness of the support is assumed. -/
theorem IsLocalRecursionGraph.value_eq_rankRecursion_on
    {R : V → V → Prop} {F : V → V → V} {f p : V}
    (hf : IsLocalRecursionGraph R F f) (hF : ℒₛₑₜ-function₂[V] F)
    (hRank : ∀ p ∈ domain f, ∀ q, R q p → rank q ∈ rank p)
    (hLocal : IsPredecessorLocal R F) (hp : p ∈ domain f) :
    f ‘ p = rankRecursion F hF p := by
  have hAll : ∀ p : V, True → p ∈ domain f → f ‘ p = rankRecursion F hF p := by
    apply classRelation_induction (fun _ : V ↦ True) rankPrecedes
      rankTrueClass_definable rankPrecedes.definable rankPrecedes_isWellFoundedClassRelation
      (fun p ↦ p ∈ domain f → f ‘ p = rankRecursion F hF p) (by definability)
    intro p _ ih hp
    let history := classFunctionRestriction (rankRecursion F hF) (rankRecursion.definable F hF)
      (cumulativeHierarchy (rank p))
    have hAgree : F p f = F p history := by
      apply hLocal p f history hf.1 (classFunctionRestriction.isFunction _ _ _)
      intro q hqp
      exact (ih q trivial (hRank p hp q hqp) (hf.2.1 p hp q hqp)).trans
        (rankRecursion_history_value F hF (hRank p hp q hqp)).symm
    calc
      f ‘ p = F p f := value_eq_of_kpair_mem hf.1.mem_function (hf.2.2 p hp)
      _ = F p history := hAgree
      _ = rankRecursion F hF p := (rankRecursion_eq F hF p).symm
  exact hAll p trivial hp

theorem IsLocalRecursionGraph.pair_eq_rankRecursion_on
    {R : V → V → Prop} {F : V → V → V} {f p y : V}
    (hf : IsLocalRecursionGraph R F f) (hF : ℒₛₑₜ-function₂[V] F)
    (hRank : ∀ p ∈ domain f, ∀ q, R q p → rank q ∈ rank p)
    (hLocal : IsPredecessorLocal R F) (hpy : ⟨p,y⟩ₖ ∈ f) :
    y = rankRecursion F hF p :=
  (value_eq_of_kpair_mem hf.1.mem_function hpy).symm.trans
    (hf.value_eq_rankRecursion_on hF hRank hLocal (mem_domain_of_kpair_mem hpy))

/-- Converting a rank certificate to a local one likewise needs rank
decrease only at the actual certificate nodes. This supports raw programs
whose reads decrease on HF inputs but not on arbitrary infinite sets. -/
theorem IsRankRecursionGraph.to_local_on
    {R : V → V → Prop} {F : V → V → V} {f : V} (hf : IsRankRecursionGraph F f)
    (hRank : ∀ p ∈ domain f, ∀ q, R q p → rank q ∈ rank p)
    (hLocal : IsPredecessorLocal R F) : IsLocalRecursionGraph R F f := by
  letI := hf.1
  refine ⟨hf.1,?_,?_⟩
  · intro p hp q hqp
    exact hf.2.1 p hp q
      ((mem_cumulativeHierarchy_iff_rank_lt (rank_isOrdinal p)).mpr (hRank p hp q hqp))
  · intro p hp
    have hAgree : F p f = F p (f ↾ (cumulativeHierarchy (rank p))) := by
      apply hLocal p f _ hf.1 (IsFunction.restrict _ _)
      intro q hqp
      have hq : q ∈ cumulativeHierarchy (rank p) :=
        (mem_cumulativeHierarchy_iff_rank_lt (rank_isOrdinal p)).mpr (hRank p hp q hqp)
      obtain ⟨y,hqy⟩ := mem_domain_iff.mp (hf.2.1 p hp q hq)
      exact (value_eq_of_kpair_mem hf.1.mem_function hqy).trans
        (value_eq_of_kpair_mem (IsFunction.restrict f (cumulativeHierarchy (rank p))).mem_function
          (kpair_mem_restrict_iff.mpr ⟨hqy,hq⟩)).symm
    rw [hAgree]
    exact hf.2.2 p hp

end LO.FirstOrder.SetTheory
