module

public import Foundation.FirstOrder.SetTheory.RankStageFunctionBounds
public import Foundation.FirstOrder.SetTheory.RankRecursionHF
public import Foundation.FirstOrder.SetTheory.InternalSetNegationDefinitions
public import Foundation.FirstOrder.SetTheory.InternalSetSyntaxRankBounds

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- The total negation step preserves hereditary finiteness even on
malformed input codes and nonfunctional histories. Total lookups stay HF
without requiring their indices to belong to the history domain. -/
theorem internalSetNegStep_mem_cumulativeHierarchy_omega {p h : V}
    (hp : p ∈ cumulativeHierarchy (ω : V))
    (hh : h ∈ cumulativeHierarchy (ω : V)) :
    internalSetNegStep p h ∈ cumulativeHierarchy (ω : V) := by
  classical
  have hPayload := IsOrdinal.ω.kpair_snd_mem_cumulativeHierarchy hp
  have hValue (x : V) : h ‘ x ∈ cumulativeHierarchy (ω : V) :=
    IsOrdinal.ω.value_mem_cumulativeHierarchy hh x
  unfold internalSetNegStep
  split_ifs
  · exact isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy
      (mem_cumulativeHierarchy_omega_of_mem_omega (ofNat_mem_ω 1)) hPayload
  · exact isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy
      (mem_cumulativeHierarchy_omega_of_mem_omega (ofNat_mem_ω 0)) hPayload
  · exact internalSetFalsum_mem_cumulativeHierarchy_omega
  · exact internalSetVerum_mem_cumulativeHierarchy_omega
  · exact internalSetOr_mem_cumulativeHierarchy_omega (hValue _) (hValue _)
  · exact internalSetAnd_mem_cumulativeHierarchy_omega (hValue _) (hValue _)
  · exact internalSetExs_mem_cumulativeHierarchy_omega (hValue _)
  · exact internalSetAll_mem_cumulativeHierarchy_omega (hValue _)
  · exact isLimitOrdinal_omega.empty_mem_cumulativeHierarchy

/-- HF preservation is native rank induction through the actual total
negation computation, not external induction on a quoted formula. -/
theorem internalSetNeg_mem_cumulativeHierarchy_omega {p : V}
    (hp : p ∈ cumulativeHierarchy (ω : V)) :
    internalSetNeg p ∈ cumulativeHierarchy (ω : V) :=
  rankRecursion_mem_cumulativeHierarchy_omega internalSetNegStep internalSetNegStep.definable
    (fun _ hx _ hh ↦ internalSetNegStep_mem_cumulativeHierarchy_omega hx hh) hp

/-- The original negation graph admits an actual HF computation
certificate at every HF input, including malformed codes. -/
theorem exists_hf_internalSetNeg_certificate {p : V}
    (hp : p ∈ cumulativeHierarchy (ω : V)) :
    ∃ f ∈ cumulativeHierarchy (ω : V), IsRankRecursionGraph internalSetNegStep f ∧
      ⟨p, internalSetNeg p⟩ₖ ∈ f :=
  exists_hf_rankRecursionGraph_of_values internalSetNegStep internalSetNegStep.definable
    (fun _ hx ↦ internalSetNeg_mem_cumulativeHierarchy_omega hx) hp

theorem internalSetNeg_eq_iff_hf_certificate {p : V}
    (hp : p ∈ cumulativeHierarchy (ω : V)) (y : V) :
    y = internalSetNeg p ↔
      ∃ f ∈ cumulativeHierarchy (ω : V), IsRankRecursionGraph internalSetNegStep f ∧
        ⟨p, y⟩ₖ ∈ f :=
  rankRecursion_eq_iff_hf internalSetNegStep internalSetNegStep.definable
    (fun _ hx ↦ internalSetNeg_mem_cumulativeHierarchy_omega hx) hp y

/-- This is an exact finite-witness replacement for the existing fixed
graph at HF arguments. The certificate-checking formula is not thereby
declared syntactically bounded, and no native derivation is produced. -/
theorem eval_internalSetNeg_dfn_iff_hf_certificate {p y : V}
    (hp : p ∈ cumulativeHierarchy (ω : V)) :
    V ⊧/![y,p] internalSetNeg.dfn ↔
      ∃ f ∈ cumulativeHierarchy (ω : V), IsRankRecursionGraph internalSetNegStep f ∧
        ⟨p, y⟩ₖ ∈ f := by
  simpa using internalSetNeg_eq_iff_hf_certificate hp y

end LO.FirstOrder.SetTheory

