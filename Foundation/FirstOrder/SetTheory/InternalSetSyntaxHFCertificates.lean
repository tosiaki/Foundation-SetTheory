module

public import Foundation.FirstOrder.SetTheory.RankRecursionHF
public import Foundation.FirstOrder.SetTheory.InternalSetCodeNameGrammar
public import Foundation.FirstOrder.SetTheory.InternalSetHFName
public import Foundation.FirstOrder.SetTheory.InternalSetNegationHF

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Raw total name compilers return HF formula codes, even when their
input is not a valid presentation. This does not identify names with
the values of malformed raw inputs. -/
theorem internalSetCodeName_mem_cumulativeHierarchy_omega (p : V) :
    internalSetCodeName p ∈ cumulativeHierarchy (ω : V) :=
  (internalSetCodeName_formula p).mem_cumulativeHierarchy_omega_of_free_codes
    (fun _ h ↦ (not_mem_empty h).elim)

theorem internalSetHFName_mem_cumulativeHierarchy_omega (c : V) :
    internalSetHFName c ∈ cumulativeHierarchy (ω : V) :=
  (internalSetHFName_formula c).mem_cumulativeHierarchy_omega_of_free_codes
    (fun _ h ↦ (not_mem_empty h).elim)

/-- An HF native input has an actual HF computation graph for the
unchanged rank-recursive operation. No external trace is substituted. -/
theorem exists_hf_internalSetHFDecode_certificate {p : V}
    (hp : p ∈ cumulativeHierarchy (ω : V)) :
    ∃ f ∈ cumulativeHierarchy (ω : V), IsRankRecursionGraph internalSetHFDecodeStep f ∧
      ⟨p, internalSetHFDecode p⟩ₖ ∈ f :=
  exists_hf_rankRecursionGraph_of_values internalSetHFDecodeStep internalSetHFDecodeStep.definable
    (fun x _hx ↦ internalSetHFDecode_mem_cumulativeHierarchy_omega x) hp

theorem internalSetHFDecode_eq_iff_hf_certificate {p : V}
    (hp : p ∈ cumulativeHierarchy (ω : V)) (y : V) :
    y = internalSetHFDecode p ↔
      ∃ f ∈ cumulativeHierarchy (ω : V), IsRankRecursionGraph internalSetHFDecodeStep f ∧ ⟨p,y⟩ₖ ∈ f :=
  rankRecursion_eq_iff_hf internalSetHFDecodeStep internalSetHFDecodeStep.definable
    (fun x _hx ↦ internalSetHFDecode_mem_cumulativeHierarchy_omega x) hp y

/-- Exact HF-witness replacement for the existing fixed graph at HF
inputs. This does not assert that the verifier is bounded syntax, or
that evaluation of the graph produces a native proof. -/
theorem eval_internalSetHFDecode_dfn_iff_hf_certificate {p y : V}
    (hp : p ∈ cumulativeHierarchy (ω : V)) :
    V ⊧/![y,p] internalSetHFDecode.dfn ↔
      ∃ f ∈ cumulativeHierarchy (ω : V), IsRankRecursionGraph internalSetHFDecodeStep f ∧ ⟨p,y⟩ₖ ∈ f := by
  simpa using internalSetHFDecode_eq_iff_hf_certificate hp y

/-- An HF native input has an actual HF computation graph for the
unchanged rank-recursive operation. No external trace is substituted. -/
theorem exists_hf_internalSetHFName_certificate {p : V}
    (hp : p ∈ cumulativeHierarchy (ω : V)) :
    ∃ f ∈ cumulativeHierarchy (ω : V), IsRankRecursionGraph internalSetHFNameStep f ∧
      ⟨p, internalSetHFName p⟩ₖ ∈ f :=
  exists_hf_rankRecursionGraph_of_values internalSetHFNameStep internalSetHFNameStep.definable
    (fun x _hx ↦ internalSetHFName_mem_cumulativeHierarchy_omega x) hp

theorem internalSetHFName_eq_iff_hf_certificate {p : V}
    (hp : p ∈ cumulativeHierarchy (ω : V)) (y : V) :
    y = internalSetHFName p ↔
      ∃ f ∈ cumulativeHierarchy (ω : V), IsRankRecursionGraph internalSetHFNameStep f ∧ ⟨p,y⟩ₖ ∈ f :=
  rankRecursion_eq_iff_hf internalSetHFNameStep internalSetHFNameStep.definable
    (fun x _hx ↦ internalSetHFName_mem_cumulativeHierarchy_omega x) hp y

/-- Exact HF-witness replacement for the existing fixed graph at HF
inputs. This does not assert that the verifier is bounded syntax, or
that evaluation of the graph produces a native proof. -/
theorem eval_internalSetHFName_dfn_iff_hf_certificate {p y : V}
    (hp : p ∈ cumulativeHierarchy (ω : V)) :
    V ⊧/![y,p] internalSetHFName.dfn ↔
      ∃ f ∈ cumulativeHierarchy (ω : V), IsRankRecursionGraph internalSetHFNameStep f ∧ ⟨p,y⟩ₖ ∈ f := by
  simpa using internalSetHFName_eq_iff_hf_certificate hp y

/-- An HF native input has an actual HF computation graph for the
unchanged rank-recursive operation. No external trace is substituted. -/
theorem exists_hf_internalSetCodeName_certificate {p : V}
    (hp : p ∈ cumulativeHierarchy (ω : V)) :
    ∃ f ∈ cumulativeHierarchy (ω : V), IsRankRecursionGraph internalSetCodeNameStep f ∧
      ⟨p, internalSetCodeName p⟩ₖ ∈ f :=
  exists_hf_rankRecursionGraph_of_values internalSetCodeNameStep internalSetCodeNameStep.definable
    (fun x _hx ↦ internalSetCodeName_mem_cumulativeHierarchy_omega x) hp

theorem internalSetCodeName_eq_iff_hf_certificate {p : V}
    (hp : p ∈ cumulativeHierarchy (ω : V)) (y : V) :
    y = internalSetCodeName p ↔
      ∃ f ∈ cumulativeHierarchy (ω : V), IsRankRecursionGraph internalSetCodeNameStep f ∧ ⟨p,y⟩ₖ ∈ f :=
  rankRecursion_eq_iff_hf internalSetCodeNameStep internalSetCodeNameStep.definable
    (fun x _hx ↦ internalSetCodeName_mem_cumulativeHierarchy_omega x) hp y

/-- Exact HF-witness replacement for the existing fixed graph at HF
inputs. This does not assert that the verifier is bounded syntax, or
that evaluation of the graph produces a native proof. -/
theorem eval_internalSetCodeName_dfn_iff_hf_certificate {p y : V}
    (hp : p ∈ cumulativeHierarchy (ω : V)) :
    V ⊧/![y,p] internalSetCodeName.dfn ↔
      ∃ f ∈ cumulativeHierarchy (ω : V), IsRankRecursionGraph internalSetCodeNameStep f ∧ ⟨p,y⟩ₖ ∈ f := by
  simpa using internalSetCodeName_eq_iff_hf_certificate hp y

end LO.FirstOrder.SetTheory

