module

public import Foundation.FirstOrder.SetTheory.InternalSetTaitTraces
public import Foundation.FirstOrder.SetTheory.InternalSetTaitRuleQuotation

@[expose] public section
namespace LO.FirstOrder
open SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

local notation "qf" => SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
  SetSyntaxQuotation.setRelCode (SetSyntaxQuotation.natCode (V := V))
local notation "qs" => quoteInternalSetSequent (V := V)

/-- Every external finite-set derivation has an external finite trace of
native sequent codes. The native theory must contain the quotations of
the actual external axioms used by the schema. This is serialization,
not yet conversion to a native proof or a formalized D1 theorem. -/
theorem Derivation2.exists_internalSetTaitTrace {S : Schema ℒₛₑₜ}
    {Γ : Finset (SyntacticFormula ℒₛₑₜ)} (d : S ⟹₂ Γ) {T : V}
    (hS : ∀ φ ∈ S, qf φ ∈ T) :
    ∃ l : List V, IsInternalSetTaitTrace T l ∧ qs Γ ∈ l := by
  classical
  induction d with
  | closed Γ φ hφ hNeg =>
    refine ⟨[qs Γ], ?_, by simp⟩
    exact (isInternalSetTaitTrace_nil T).snoc
      (IsInternalSetTaitRule.quote_closed hφ hNeg)
  | @axm Γ φ hAx hφ =>
    refine ⟨[qs Γ], ?_, by simp⟩
    exact (isInternalSetTaitTrace_nil T).snoc
      (IsInternalSetTaitRule.quote_axm hφ (hS φ hAx))
  | @verum Γ hTop =>
    refine ⟨[qs Γ], ?_, by simp⟩
    exact (isInternalSetTaitTrace_nil T).snoc
      (IsInternalSetTaitRule.quote_verum hTop)
  | @and Γ φ ψ hAnd _dp _dq ihp ihq =>
    obtain ⟨l, hl, hp⟩ := ihp
    obtain ⟨k, hk, hq⟩ := ihq
    refine ⟨(l ++ k) ++ [qs Γ], (hl.append hk).snoc ?_, by simp⟩
    apply IsInternalSetTaitRule.quote_and hAnd
    · exact mem_internalSetTaitTraceLabels.mpr (List.mem_append.mpr (Or.inl hp))
    · exact mem_internalSetTaitTraceLabels.mpr (List.mem_append.mpr (Or.inr hq))
  | @or Γ φ ψ hOr _dp ih =>
    obtain ⟨l, hl, hp⟩ := ih
    refine ⟨l ++ [qs Γ], hl.snoc ?_, by simp⟩
    exact IsInternalSetTaitRule.quote_or hOr (mem_internalSetTaitTraceLabels.mpr hp)
  | @all Γ φ hAll _dp ih =>
    obtain ⟨l, hl, hp⟩ := ih
    refine ⟨l ++ [qs Γ], hl.snoc ?_, by simp⟩
    exact IsInternalSetTaitRule.quote_all hAll (mem_internalSetTaitTraceLabels.mpr hp)
  | @exs Γ φ hExs t _dp ih =>
    obtain ⟨l, hl, hp⟩ := ih
    refine ⟨l ++ [qs Γ], hl.snoc ?_, by simp⟩
    exact IsInternalSetTaitRule.quote_exs t hExs (mem_internalSetTaitTraceLabels.mpr hp)
  | @wk Δ Γ _dp hSubset ih =>
    obtain ⟨l, hl, hp⟩ := ih
    refine ⟨l ++ [qs Γ], hl.snoc ?_, by simp⟩
    exact IsInternalSetTaitRule.quote_wk (mem_internalSetTaitTraceLabels.mpr hp) hSubset
  | @shift Γ _dp ih =>
    obtain ⟨l, hl, hp⟩ := ih
    refine ⟨l ++ [qs (Γ.image Rewriting.shift)], hl.snoc ?_, by simp⟩
    exact IsInternalSetTaitRule.quote_shift Γ (mem_internalSetTaitTraceLabels.mpr hp)
  | @cut Γ φ _dp _dn ihp ihn =>
    obtain ⟨l, hl, hp⟩ := ihp
    obtain ⟨k, hk, hn⟩ := ihn
    refine ⟨(l ++ k) ++ [qs Γ], (hl.append hk).snoc ?_, by simp⟩
    apply IsInternalSetTaitRule.quote_cut φ
    · exact mem_internalSetTaitTraceLabels.mpr (List.mem_append.mpr (Or.inl hp))
    · exact mem_internalSetTaitTraceLabels.mpr (List.mem_append.mpr (Or.inr hn))

end LO.FirstOrder

