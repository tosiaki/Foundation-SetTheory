module

public import Foundation.FirstOrder.SetTheory.InternalSetBoundRenaming
public import Foundation.FirstOrder.SetTheory.InternalSetNegationDefinitions
public import Foundation.FirstOrder.SetTheory.InternalSetNegationSemantics
public import Foundation.FirstOrder.SetTheory.SetSentenceNames

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- A finite formula pattern with a distinguished n-ary formula parameter.
The pattern is external and fixed, but its parameter will be an arbitrary
native formula code. A hole specifies only a finite bound-variable tuple. -/
inductive InternalSetFormulaTemplate (n : ℕ) : ℕ → Type where
  | rel {m} (r : (ℒₛₑₜ).Rel 2) (i j : Fin m) : InternalSetFormulaTemplate n m
  | hole {m} (σ : Fin n → Fin m) : InternalSetFormulaTemplate n m
  | neg {m} : InternalSetFormulaTemplate n m → InternalSetFormulaTemplate n m
  | and {m} : InternalSetFormulaTemplate n m → InternalSetFormulaTemplate n m →
      InternalSetFormulaTemplate n m
  | or {m} : InternalSetFormulaTemplate n m → InternalSetFormulaTemplate n m →
      InternalSetFormulaTemplate n m
  | all {m} : InternalSetFormulaTemplate n (m + 1) → InternalSetFormulaTemplate n m
  | exs {m} : InternalSetFormulaTemplate n (m + 1) → InternalSetFormulaTemplate n m

namespace InternalSetFormulaTemplate

def imp {n m} (a b : InternalSetFormulaTemplate n m) : InternalSetFormulaTemplate n m :=
  .or (.neg a) b

def iff {n m} (a b : InternalSetFormulaTemplate n m) : InternalSetFormulaTemplate n m :=
  .and (imp a b) (imp b a)

/-- Instantiate a pattern in the existing external syntax. -/
def instantiate {n : ℕ} : {m : ℕ} → InternalSetFormulaTemplate n m →
    SyntacticSemiformula ℒₛₑₜ n → SyntacticSemiformula ℒₛₑₜ m
  | _, .rel r i j, _ => .rel r ![#i, #j]
  | _, .hole σ, φ => Rew.subst (fun i ↦ #(σ i)) ▹ φ
  | _, .neg a, φ => ∼(a.instantiate φ)
  | _, .and a b, φ => a.instantiate φ ⋏ b.instantiate φ
  | _, .or a b, φ => a.instantiate φ ⋎ b.instantiate φ
  | _, .all a, φ => ∀⁰ (a.instantiate φ)
  | _, .exs a, φ => ∃⁰ (a.instantiate φ)

/-- One fixed output-first graph formula for each finite pattern. -/
def dfn {n : ℕ} : {m : ℕ} → InternalSetFormulaTemplate n m → Semisentence ℒₛₑₜ 2
  | _, .rel r i j => f“y p. !internalSetRel.dfn y
      (!((setRelCodeExpr 2 r).name))
      (!internalSetBvar.dfn (!((SetCodeExpr.nat i.val).name)))
      (!internalSetBvar.dfn (!((SetCodeExpr.nat j.val).name)))”
  | _, .hole σ => internalSetBoundRename.dfn σ
  | _, .neg a => f“y p. !internalSetNeg.dfn y (!(dfn a) p)”
  | _, .and a b => f“y p. !internalSetAnd.dfn y (!(dfn a) p) (!(dfn b) p)”
  | _, .or a b => f“y p. !internalSetOr.dfn y (!(dfn a) p) (!(dfn b) p)”
  | _, .all a => f“y p. !internalSetAll.dfn y (!(dfn a) p)”
  | _, .exs a => f“y p. !internalSetExs.dfn y (!(dfn a) p)”

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A total native operation on the supplied code, including malformed
inputs. Its uniformity does not depend on quotation of that input. -/
noncomputable def nativeValue {n : ℕ} : {m : ℕ} → InternalSetFormulaTemplate n m → V → V
  | _, .rel r i j, _ => internalSetRel (SetSyntaxQuotation.setRelCode 2 r)
      (internalSetBvar (i.val : V)) (internalSetBvar (j.val : V))
  | _, .hole σ, p => internalSetBoundRename σ p
  | _, .neg a, p => internalSetNeg (a.nativeValue p)
  | _, .and a b, p => internalSetAnd (a.nativeValue p) (b.nativeValue p)
  | _, .or a b, p => internalSetOr (a.nativeValue p) (b.nativeValue p)
  | _, .all a, p => internalSetAll (a.nativeValue p)
  | _, .exs a, p => internalSetExs (a.nativeValue p)

instance defined {n m} (a : InternalSetFormulaTemplate n m) :
    ℒₛₑₜ-function₁[V] a.nativeValue via a.dfn := by
  induction a with
  | rel r i j =>
    exact ⟨fun v ↦ by simp [dfn, nativeValue]⟩
  | hole σ => exact internalSetBoundRename.defined σ
  | neg a ih =>
    letI := ih
    exact ⟨fun v ↦ by simp [dfn, nativeValue]⟩
  | and a b iha ihb =>
    letI := iha
    letI := ihb
    exact ⟨fun v ↦ by simp [dfn, nativeValue]⟩
  | or a b iha ihb =>
    letI := iha
    letI := ihb
    exact ⟨fun v ↦ by simp [dfn, nativeValue]⟩
  | all a ih =>
    letI := ih
    exact ⟨fun v ↦ by simp [dfn, nativeValue]⟩
  | exs a ih =>
    letI := ih
    exact ⟨fun v ↦ by simp [dfn, nativeValue]⟩

instance definable {n m} (a : InternalSetFormulaTemplate n m) :
    ℒₛₑₜ-function₁[V] a.nativeValue := (defined a).to_definable

/-- Grammar preservation for an arbitrary native source code. -/
theorem formula {n m} (a : InternalSetFormulaTemplate n m) {p : V}
    (hp : IsInternalSetFormula (ω : V) (n : V) p) :
    IsInternalSetFormula (ω : V) (m : V) (a.nativeValue p) := by
  induction a with
  | @rel m r i j =>
    apply isInternalSetFormula_rel_iff.mpr
    refine ⟨ofNat_mem_ω m, ?_, ?_, ?_⟩
    · cases r <;> simp [SetSyntaxQuotation.setRelCode]
    · exact isInternalSetTerm_bvar_iff.mpr ⟨ofNat_mem_ω m,
        (SetSyntaxQuotation.natCode_mem_iff i.val m).mpr i.isLt⟩
    · exact isInternalSetTerm_bvar_iff.mpr ⟨ofNat_mem_ω m,
        (SetSyntaxQuotation.natCode_mem_iff j.val m).mpr j.isLt⟩
  | hole σ => exact hp.boundRename σ
  | neg a ih => exact ih.neg
  | and a b iha ihb => exact isInternalSetFormula_and_iff.mpr ⟨iha, ihb⟩
  | or a b iha ihb => exact isInternalSetFormula_or_iff.mpr ⟨iha, ihb⟩
  | @all m a ih =>
    exact isInternalSetFormula_all_iff.mpr
      ⟨ofNat_mem_ω m, by simpa only [num_succ_def] using ih⟩
  | @exs m a ih =>
    exact isInternalSetFormula_exs_iff.mpr
      ⟨ofNat_mem_ω m, by simpa only [num_succ_def] using ih⟩

/-- The native operation agrees literally with external instantiation.
External induction is used only for the fixed template, not for p. -/
theorem quoteFormula {n m} (a : InternalSetFormulaTemplate n m)
    (φ : SyntacticSemiformula ℒₛₑₜ n) :
    a.nativeValue (V := V) (SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
      SetSyntaxQuotation.setRelCode SetSyntaxQuotation.natCode φ) =
    SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
      SetSyntaxQuotation.setRelCode SetSyntaxQuotation.natCode (a.instantiate φ) := by
  induction a with
  | rel r i j => simp [nativeValue, instantiate, internalSetRel, internalSetBvar]
  | hole σ => exact internalSetBoundRename_quoteFormula σ φ
  | neg a ih =>
    simp only [nativeValue, instantiate, ih, internalSetNeg_quoteFormula]
  | and a b iha ihb => simp only [nativeValue, instantiate, quoteSetFormula_and, iha, ihb]
  | or a b iha ihb => simp only [nativeValue, instantiate, quoteSetFormula_or, iha, ihb]
  | all a ih => simp only [nativeValue, instantiate, quoteSetFormula_all, ih]
  | exs a ih => simp only [nativeValue, instantiate, quoteSetFormula_exs, ih]

end InternalSetFormulaTemplate
end LO.FirstOrder.SetTheory
