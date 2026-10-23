module

public import Foundation.FirstOrder.SetTheory.InternalSetFreeBounds
public import Foundation.FirstOrder.SetTheory.InternalSetTaitTraceQuotation

@[expose] public section
namespace LO.FirstOrder

/-- The external free-variable supremum is the least strict upper bound
on all occurring natural-number free names. -/
theorem Semiformula.fvSup_le_iff {L : Language} {n : ℕ}
    (φ : SyntacticSemiformula L n) (k : ℕ) :
    φ.fvSup ≤ k ↔ ∀ x ∈ φ.freeVariables, x < k := by
  constructor
  · intro h x hx
    exact lt_of_lt_of_le (Semiformula.lt_fvSup_of_fvar? hx) h
  · intro h
    rcases φ.freeVariables.eq_empty_or_nonempty with hEmpty | hNonempty
    · simp [Semiformula.fvSup, hEmpty]
    · obtain ⟨x, hMax⟩ := Finset.max_of_nonempty hNonempty
      have hx := Finset.mem_of_max hMax
      simpa [Semiformula.fvSup, hMax, WithBot.recBotCoe] using
        (Nat.succ_le_iff.mpr (h x hx))

namespace SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- Quoted term validity depends only on the names that actually occur.
The free-name coding need not be injective and need not map unused names
into the native free context. -/
theorem isInternalSetTerm_quoteTerm_iff {ξ : Type*} [DecidableEq ξ]
    (freeCode : ξ → V) (X : V) {n : ℕ} (t : Semiterm ℒₛₑₜ ξ n) :
    IsInternalSetTerm X (n : V)
      (SetSyntaxQuotation.quoteTerm SetSyntaxQuotation.setFuncCode freeCode t) ↔
      ∀ x ∈ t.freeVariables, freeCode x ∈ X := by
  cases t with
  | bvar i =>
    have hi : ((i : ℕ) : V) ∈ (n : V) :=
      (SetSyntaxQuotation.natCode_mem_iff (i : ℕ) n).mpr i.isLt
    rw [quoteSetTerm_bvar]
    simp [hi]
  | fvar x =>
    rw [quoteSetTerm_fvar]
    simp
  | func f _ => exact Empty.elim f

variable [V ⊧ₘ* 𝗭𝗙]

/-- Occurrence-sensitive quotation validity, in either direction, for
every native free context X and every external bound-context length. -/
theorem isInternalSetFormula_quoteFormula_iff {ξ : Type*} [DecidableEq ξ]
    (freeCode : ξ → V) (X : V) {n : ℕ} (φ : Semiformula ℒₛₑₜ ξ n) :
    IsInternalSetFormula X (n : V)
      (SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
        SetSyntaxQuotation.setRelCode freeCode φ) ↔
      ∀ x ∈ φ.freeVariables, freeCode x ∈ X := by
  induction φ using Semiformula.rec' with
  | @hverum n => simp
  | @hfalsum n => simp
  | @hrel n k r v =>
    cases r <;> rw [quoteSetFormula_rel, isInternalSetFormula_rel_iff] <;>
      simp [isInternalSetTerm_quoteTerm_iff, SetSyntaxQuotation.setRelCode,
        Semiformula.freeVariables_rel, Fin.exists_fin_two, or_imp, forall_and]
  | @hnrel n k r v =>
    cases r <;> rw [quoteSetFormula_nrel, isInternalSetFormula_nrel_iff] <;>
      simp [isInternalSetTerm_quoteTerm_iff, SetSyntaxQuotation.setRelCode,
        Semiformula.freeVariables_nrel, Fin.exists_fin_two, or_imp, forall_and]
  | @hand n p q ihp ihq =>
    simp [ihp, ihq, or_imp, forall_and]
  | @hor n p q ihp ihq =>
    simp [ihp, ihq, or_imp, forall_and]
  | @hall n p ih =>
    rw [quoteSetFormula_all, isInternalSetFormula_all_iff]
    simpa only [ofNat_mem_ω, true_and, Semiformula.freeVariables_all, num_succ_def] using ih
  | @hexs n p ih =>
    rw [quoteSetFormula_exs, isInternalSetFormula_exs_iff]
    simpa only [ofNat_mem_ω, true_and, Semiformula.freeVariables_exs, num_succ_def] using ih

/-- For quoted natural free names, a quoted finite native free context
contains exactly the external names below its bound. -/
theorem isInternalSetFormula_quoteFormula_natCast_iff {n : ℕ}
    (φ : SyntacticSemiformula ℒₛₑₜ n) (k : ℕ) :
    IsInternalSetFormula (k : V) (n : V)
      (SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
        SetSyntaxQuotation.setRelCode SetSyntaxQuotation.natCode φ) ↔ φ.fvSup ≤ k := by
  rw [isInternalSetFormula_quoteFormula_iff]
  change (∀ x ∈ φ.freeVariables,
    SetSyntaxQuotation.natCode (V := V) x ∈ SetSyntaxQuotation.natCode k) ↔ _
  simpa only [SetSyntaxQuotation.natCode_mem_iff] using (φ.fvSup_le_iff k).symm

/-- The least native free bound of an external formula's quotation is
the quotation of its external free-variable supremum. Minimality only
uses standard-index extraction below this specified quoted finite ordinal;
arbitrary internal natural numbers are not assumed to be standard. -/
theorem isInternalSetLeastFreeBound_quoteFormula {n : ℕ}
    (φ : SyntacticSemiformula ℒₛₑₜ n) :
    IsInternalSetLeastFreeBound (n : V)
      (SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
        SetSyntaxQuotation.setRelCode SetSyntaxQuotation.natCode φ) (φ.fvSup : V) := by
  refine ⟨ofNat_mem_ω _, (isInternalSetFormula_quoteFormula_natCast_iff φ _).mpr le_rfl, ?_⟩
  intro j hj hForm
  obtain ⟨i, rfl⟩ := (mem_natCast_iff_exists_fin φ.fvSup j).mp hj
  have hBound := (isInternalSetFormula_quoteFormula_natCast_iff φ (i : ℕ)).mp hForm
  exact (Nat.not_le_of_gt i.isLt) hBound

/-- Uniqueness applies to an arbitrary native candidate bound k, without
requiring k itself to be externally standard in the statement. -/
theorem IsInternalSetLeastFreeBound.eq_quote_fvSup {n : ℕ}
    {φ : SyntacticSemiformula ℒₛₑₜ n} {k : V}
    (h : IsInternalSetLeastFreeBound (n : V)
      (SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
        SetSyntaxQuotation.setRelCode SetSyntaxQuotation.natCode φ) k) :
    k = (φ.fvSup : V) :=
  h.unique (isInternalSetLeastFreeBound_quoteFormula φ)

theorem isInternalSetLeastFreeBound_quoteFormula_iff {n : ℕ}
    (φ : SyntacticSemiformula ℒₛₑₜ n) (k : V) :
    IsInternalSetLeastFreeBound (n : V)
      (SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
        SetSyntaxQuotation.setRelCode SetSyntaxQuotation.natCode φ) k ↔
      k = (φ.fvSup : V) := by
  constructor
  · exact IsInternalSetLeastFreeBound.eq_quote_fvSup
  · rintro rfl
    exact isInternalSetLeastFreeBound_quoteFormula φ

end SetTheory
end LO.FirstOrder
