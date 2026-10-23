module

public import Foundation.FirstOrder.SetTheory.InternalSetHFFunctionBounds
public import Foundation.FirstOrder.SetTheory.RankRecursionCertificates

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Rank recursion preserves hereditary finiteness when its step does.
The exact history is a native function on V(rank x), which is itself HF
at an HF argument. Its values are HF by native rank induction, including
at internally nonstandard finite ranks. No external recursion is used. -/
theorem rankRecursion_mem_cumulativeHierarchy_omega (F : V → V → V)
    (hF : ℒₛₑₜ-function₂[V] F)
    (hStep : ∀ x ∈ cumulativeHierarchy (ω : V), ∀ h ∈ cumulativeHierarchy (ω : V),
      F x h ∈ cumulativeHierarchy (ω : V))
    {x : V} (hx : x ∈ cumulativeHierarchy (ω : V)) :
    rankRecursion F hF x ∈ cumulativeHierarchy (ω : V) := by
  have hAll : ∀ x : V, True → x ∈ cumulativeHierarchy (ω : V) →
      rankRecursion F hF x ∈ cumulativeHierarchy (ω : V) := by
    apply classRelation_induction (fun _ : V ↦ True) rankPrecedes
      rankTrueClass_definable rankPrecedes.definable rankPrecedes_isWellFoundedClassRelation
      (fun x ↦ x ∈ cumulativeHierarchy (ω : V) →
        rankRecursion F hF x ∈ cumulativeHierarchy (ω : V)) (by definability)
    intro x _ ih hx
    have hDom := cumulativeHierarchy_mem_cumulativeHierarchy_omega_of_mem_omega
      (rank_mem_omega_of_mem_cumulativeHierarchy_omega hx)
    have hHistory := classFunctionRestriction_mem_cumulativeHierarchy_omega
      (rankRecursion F hF) (rankRecursion.definable F hF) hDom (by
        intro y hy
        have hyHF := (cumulativeHierarchy_isTransitive IsOrdinal.ω).transitive
          _ hDom y hy
        exact ih y trivial ((mem_cumulativeHierarchy_iff_rank_lt (rank_isOrdinal x)).mp hy) hyHF)
    rw [rankRecursion_eq F hF x]
    exact hStep x hx _ hHistory
  exact hAll x trivial hx

/-- Any HF restriction of a rank-recursive solution with HF values is an
actual HF function graph, whether or not its domain is rank-closed. -/
theorem rankRecursion_restriction_mem_cumulativeHierarchy_omega (F : V → V → V)
    (hF : ℒₛₑₜ-function₂[V] F)
    (hValues : ∀ x ∈ cumulativeHierarchy (ω : V),
      rankRecursion F hF x ∈ cumulativeHierarchy (ω : V))
    {A : V} (hA : A ∈ cumulativeHierarchy (ω : V)) :
    classFunctionRestriction (rankRecursion F hF) (rankRecursion.definable F hF) A ∈
      cumulativeHierarchy (ω : V) :=
  classFunctionRestriction_mem_cumulativeHierarchy_omega (rankRecursion F hF)
    (rankRecursion.definable F hF) hA
    (fun x hx ↦ hValues x ((cumulativeHierarchy_isTransitive IsOrdinal.ω).transitive _ hA x hx))

theorem rankRecursion_history_mem_cumulativeHierarchy_omega (F : V → V → V)
    (hF : ℒₛₑₜ-function₂[V] F)
    (hValues : ∀ x ∈ cumulativeHierarchy (ω : V),
      rankRecursion F hF x ∈ cumulativeHierarchy (ω : V))
    {x : V} (hx : x ∈ cumulativeHierarchy (ω : V)) :
    classFunctionRestriction (rankRecursion F hF) (rankRecursion.definable F hF)
      (cumulativeHierarchy (rank x)) ∈ cumulativeHierarchy (ω : V) :=
  rankRecursion_restriction_mem_cumulativeHierarchy_omega F hF hValues
    (cumulativeHierarchy_mem_cumulativeHierarchy_omega_of_mem_omega
      (rank_mem_omega_of_mem_cumulativeHierarchy_omega hx))

/-- The canonical stage through succ(rank x) is an HF computation
certificate. A prior HF bound on the solution values suffices; no closure
assumption on the raw totalized step is needed for this conclusion. -/
theorem exists_hf_rankRecursionGraph_of_values (F : V → V → V)
    (hF : ℒₛₑₜ-function₂[V] F)
    (hValues : ∀ x ∈ cumulativeHierarchy (ω : V),
      rankRecursion F hF x ∈ cumulativeHierarchy (ω : V))
    {x : V} (hx : x ∈ cumulativeHierarchy (ω : V)) :
    ∃ f ∈ cumulativeHierarchy (ω : V), IsRankRecursionGraph F f ∧
      ⟨x, rankRecursion F hF x⟩ₖ ∈ f := by
  refine ⟨classFunctionRestriction (rankRecursion F hF) (rankRecursion.definable F hF)
    (cumulativeHierarchy (succ (rank x))), ?_,
    rankRecursion_stage_isRankRecursionGraph F hF x, rankRecursion_stage_pair F hF x⟩
  exact rankRecursion_restriction_mem_cumulativeHierarchy_omega F hF hValues
    (cumulativeHierarchy_mem_cumulativeHierarchy_omega_of_mem_omega
      (ω_succ_closed (rank_mem_omega_of_mem_cumulativeHierarchy_omega hx)))

/-- Stepwise HF preservation supplies an HF certificate at every HF input.
The certificate is an internal set, not an external list of computations. -/
theorem exists_hf_rankRecursionGraph (F : V → V → V)
    (hF : ℒₛₑₜ-function₂[V] F)
    (hStep : ∀ x ∈ cumulativeHierarchy (ω : V), ∀ h ∈ cumulativeHierarchy (ω : V),
      F x h ∈ cumulativeHierarchy (ω : V))
    {x : V} (hx : x ∈ cumulativeHierarchy (ω : V)) :
    ∃ f ∈ cumulativeHierarchy (ω : V), IsRankRecursionGraph F f ∧
      ⟨x, rankRecursion F hF x⟩ₖ ∈ f :=
  exists_hf_rankRecursionGraph_of_values F hF
    (fun _ hy ↦ rankRecursion_mem_cumulativeHierarchy_omega F hF hStep hy) hx

/-- Restricting certificate witnesses to HF preserves the exact graph at
HF inputs. This is not a syntactic boundedness or proof-production claim. -/
theorem rankRecursion_eq_iff_hf (F : V → V → V) (hF : ℒₛₑₜ-function₂[V] F)
    (hValues : ∀ x ∈ cumulativeHierarchy (ω : V),
      rankRecursion F hF x ∈ cumulativeHierarchy (ω : V))
    {x : V} (hx : x ∈ cumulativeHierarchy (ω : V)) (y : V) :
    y = rankRecursion F hF x ↔
      ∃ f ∈ cumulativeHierarchy (ω : V), IsRankRecursionGraph F f ∧ ⟨x, y⟩ₖ ∈ f := by
  constructor
  · rintro rfl
    exact exists_hf_rankRecursionGraph_of_values F hF hValues hx
  · rintro ⟨f, _hf, hGraph, hxy⟩
    exact (rankRecursion_eq_iff F hF x y).mpr ⟨f, hGraph, hxy⟩

end LO.FirstOrder.SetTheory
