module

public import Foundation.FirstOrder.SetTheory.InternalSetTaitRules
public import Foundation.FirstOrder.Basic.Calculus2

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

local notation "qf" => SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
  SetSyntaxQuotation.setRelCode (SetSyntaxQuotation.natCode (V := V))
local notation "qt" => SetSyntaxQuotation.quoteTerm SetSyntaxQuotation.setFuncCode
  (SetSyntaxQuotation.natCode (V := V))
local notation "qs" => quoteInternalSetSequent (V := V)

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem quoted_member {Γ : Finset (SyntacticFormula ℒₛₑₜ)}
    {φ : SyntacticFormula ℒₛₑₜ} (hφ : φ ∈ Γ) : qf φ ∈ qs Γ :=
  mem_quoteInternalSetSequent.mpr ⟨φ, hφ, rfl⟩

/-- Native sequent shift agrees exactly with image under external
free-variable shift. No graph for an arbitrary external map is selected. -/
theorem internalSetShiftSequent_quoteInternalSetSequent
    (Γ : Finset (SyntacticFormula ℒₛₑₜ)) :
    internalSetShiftSequent (qs Γ) = qs (Γ.image Rewriting.shift) := by
  classical
  ext q
  rw [mem_internalSetShiftSequent, mem_quoteInternalSetSequent]
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨φ, hφ, rfl⟩ := mem_quoteInternalSetSequent.mp hp
    exact ⟨Rewriting.shift φ, Finset.mem_image.mpr ⟨φ, hφ, rfl⟩,
      internalSetSyntacticShift_quoteFormula φ⟩
  · rintro ⟨ψ, hψ, rfl⟩
    obtain ⟨φ, hφ, rfl⟩ := Finset.mem_image.mp hψ
    exact ⟨qf φ, quoted_member hφ, (internalSetSyntacticShift_quoteFormula φ).symm⟩

namespace IsInternalSetTaitRule

/-- Local quotation of the external closed-sequent rule. -/
theorem quote_closed {T H : V} {Γ : Finset (SyntacticFormula ℒₛₑₜ)}
    {φ : SyntacticFormula ℒₛₑₜ} (hφ : φ ∈ Γ) (hNeg : ∼φ ∈ Γ) :
    IsInternalSetTaitRule T H (qs Γ) := by
  refine ⟨quoteInternalSetSequent_isSequent Γ, Or.inl ⟨qf φ, quoted_member hφ, ?_⟩⟩
  rw [internalSetNeg_quoteFormula]
  exact quoted_member hNeg

/-- The native axiom membership is explicit. This does not assert a
correspondence between any unspecified external and native theories. -/
theorem quote_axm {T H : V} {Γ : Finset (SyntacticFormula ℒₛₑₜ)}
    {φ : SyntacticFormula ℒₛₑₜ} (hφ : φ ∈ Γ) (hT : qf φ ∈ T) :
    IsInternalSetTaitRule T H (qs Γ) := by
  refine ⟨quoteInternalSetSequent_isSequent Γ, ?_⟩
  right; left
  exact ⟨qf φ, quoted_member hφ, hT⟩

theorem quote_verum {T H : V} {Γ : Finset (SyntacticFormula ℒₛₑₜ)}
    (hTop : (⊤ : SyntacticFormula ℒₛₑₜ) ∈ Γ) :
    IsInternalSetTaitRule T H (qs Γ) := by
  refine ⟨quoteInternalSetSequent_isSequent Γ, ?_⟩
  right; right; left
  exact quoted_member hTop

theorem quote_and {T H : V} {Γ : Finset (SyntacticFormula ℒₛₑₜ)}
    {φ ψ : SyntacticFormula ℒₛₑₜ} (hAnd : φ ⋏ ψ ∈ Γ)
    (hφ : qs (insert φ Γ) ∈ H) (hψ : qs (insert ψ Γ) ∈ H) :
    IsInternalSetTaitRule T H (qs Γ) := by
  refine ⟨quoteInternalSetSequent_isSequent Γ, ?_⟩
  right; right; right; left
  exact ⟨qf φ, qf ψ, quoted_member hAnd,
    by simpa only [quoteInternalSetSequent_insert] using hφ,
    by simpa only [quoteInternalSetSequent_insert] using hψ⟩

theorem quote_or {T H : V} {Γ : Finset (SyntacticFormula ℒₛₑₜ)}
    {φ ψ : SyntacticFormula ℒₛₑₜ} (hOr : φ ⋎ ψ ∈ Γ)
    (hPrem : qs (insert φ (insert ψ Γ)) ∈ H) :
    IsInternalSetTaitRule T H (qs Γ) := by
  refine ⟨quoteInternalSetSequent_isSequent Γ, ?_⟩
  right; right; right; right; left
  exact ⟨qf φ, qf ψ, quoted_member hOr,
    by simpa only [quoteInternalSetSequent_insert] using hPrem⟩

/-- The eigenvariable premise shifts the whole context and opens the
bound variable, exactly as external Derivation2.all does. -/
theorem quote_all {T H : V} {Γ : Finset (SyntacticFormula ℒₛₑₜ)}
    {φ : SyntacticSemiformula ℒₛₑₜ 1} (hAll : ∀⁰ φ ∈ Γ)
    (hPrem : qs (insert (Rewriting.free φ) (Γ.image Rewriting.shift)) ∈ H) :
    IsInternalSetTaitRule T H (qs Γ) := by
  refine ⟨quoteInternalSetSequent_isSequent Γ, ?_⟩
  right; right; right; right; right; left
  refine ⟨qf φ, quoted_member hAll, ?_⟩
  have hFree : internalSetSyntacticFree (qf φ) = qf (Rewriting.free φ) :=
    internalSetSyntacticFree_quoteFormula φ
  rw [hFree, internalSetShiftSequent_quoteInternalSetSequent]
  simpa only [quoteInternalSetSequent_insert] using hPrem

theorem quote_exs {T H : V} {Γ : Finset (SyntacticFormula ℒₛₑₜ)}
    {φ : SyntacticSemiformula ℒₛₑₜ 1} (t : SyntacticTerm ℒₛₑₜ)
    (hExs : ∃⁰ φ ∈ Γ) (hPrem : qs (insert (φ/[t]) Γ) ∈ H) :
    IsInternalSetTaitRule T H (qs Γ) := by
  refine ⟨quoteInternalSetSequent_isSequent Γ, ?_⟩
  right; right; right; right; right; right; left
  refine ⟨qf φ, qt t, quoted_member hExs,
    IsInternalSetTerm.quoteTerm SetSyntaxQuotation.natCode (fun i ↦ ofNat_mem_ω i) t, ?_⟩
  have hSubst : internalSetSyntacticSubst (qt t) (qf φ) = qf (φ/[t]) :=
    internalSetSyntacticSubst_quoteFormula t φ
  rw [hSubst]
  simpa only [quoteInternalSetSequent_insert] using hPrem

theorem quote_wk {T H : V} {Γ Δ : Finset (SyntacticFormula ℒₛₑₜ)}
    (hPrem : qs Δ ∈ H) (hSubset : Δ ⊆ Γ) :
    IsInternalSetTaitRule T H (qs Γ) := by
  refine ⟨quoteInternalSetSequent_isSequent Γ, ?_⟩
  right; right; right; right; right; right; right; left
  refine ⟨qs Δ, hPrem, ?_⟩
  intro p hp
  obtain ⟨φ, hφ, rfl⟩ := mem_quoteInternalSetSequent.mp hp
  exact quoted_member (hSubset hφ)

theorem quote_shift {T H : V} (Γ : Finset (SyntacticFormula ℒₛₑₜ))
    (hPrem : qs Γ ∈ H) :
    IsInternalSetTaitRule T H (qs (Γ.image Rewriting.shift)) := by
  refine ⟨quoteInternalSetSequent_isSequent _, ?_⟩
  right; right; right; right; right; right; right; right; left
  exact ⟨qs Γ, hPrem, quoteInternalSetSequent_isSequent Γ,
    (internalSetShiftSequent_quoteInternalSetSequent Γ).symm⟩

theorem quote_cut {T H : V} {Γ : Finset (SyntacticFormula ℒₛₑₜ)}
    (φ : SyntacticFormula ℒₛₑₜ)
    (hPos : qs (insert φ Γ) ∈ H) (hNeg : qs (insert (∼φ) Γ) ∈ H) :
    IsInternalSetTaitRule T H (qs Γ) := by
  refine ⟨quoteInternalSetSequent_isSequent Γ, ?_⟩
  right; right; right; right; right; right; right; right; right
  exact ⟨qf φ,
    IsInternalSetFormula.quoteFormula SetSyntaxQuotation.natCode (fun i ↦ ofNat_mem_ω i) φ,
    by simpa only [quoteInternalSetSequent_insert] using hPos,
    by simpa only [quoteInternalSetSequent_insert, internalSetNeg_quoteFormula] using hNeg⟩

end IsInternalSetTaitRule
end LO.FirstOrder.SetTheory

