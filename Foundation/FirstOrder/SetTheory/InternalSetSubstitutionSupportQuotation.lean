module

public import Foundation.FirstOrder.SetTheory.InternalSetSubstitutionQuotationMaps
public import Foundation.FirstOrder.SetTheory.InternalSetSubstitution
public import Foundation.FirstOrder.Basic.Syntax.Rew

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- External rewriting compatibility on a supplied finite free support.
The native maps retain their actual domains and typing, but neither the
source-name membership nor the free action is prescribed at unused names.
In particular X may be a finite native context, or even the empty set. -/
structure IsInternalSetRewQuotationOn {ξ ζ : Type*} (D : Finset ξ) (X Y M : V)
    (sourceCode : ξ → V) (targetCode : ζ → V) {n l : ℕ}
    (R : Rew ℒₛₑₜ ξ n ζ l) (b f : V) : Prop where
  sourceNames : ∀ x ∈ D, sourceCode x ∈ X
  bound : b ∈ internalSetTerms Y M ^ (n : V)
  free : f ∈ internalSetTerms Y M ^ X
  bound_value : ∀ i : Fin n, b ‘ ((i : ℕ) : V) =
    SetSyntaxQuotation.quoteTerm SetSyntaxQuotation.setFuncCode targetCode (R (.bvar i))
  free_value : ∀ x ∈ D, f ‘ (sourceCode x) =
    SetSyntaxQuotation.quoteTerm SetSyntaxQuotation.setFuncCode targetCode (R (.fvar x))

theorem IsInternalSetRewQuotation.toOn {ξ ζ : Type*} {X Y M b f : V}
    {sourceCode : ξ → V} {targetCode : ζ → V} {n l : ℕ}
    {R : Rew ℒₛₑₜ ξ n ζ l}
    (hR : IsInternalSetRewQuotation X Y M sourceCode targetCode R b f) (D : Finset ξ) :
    IsInternalSetRewQuotationOn D X Y M sourceCode targetCode R b f :=
  ⟨fun x _ ↦ hR.sourceNames x, hR.bound, hR.free, hR.bound_value,
    fun x _ ↦ hR.free_value x⟩

namespace IsInternalSetRewQuotationOn
variable {ξ ζ : Type*} {D E : Finset ξ} {X Y M b f : V}
    {sourceCode : ξ → V} {targetCode : ζ → V} {n l : ℕ}
    {R : Rew ℒₛₑₜ ξ n ζ l}

/-- Restricting the external support imposes fewer compatibility conditions. -/
theorem restrict (hR : IsInternalSetRewQuotationOn D X Y M sourceCode targetCode R b f)
    (hED : E ⊆ D) : IsInternalSetRewQuotationOn E X Y M sourceCode targetCode R b f :=
  ⟨fun x hx ↦ hR.sourceNames x (hED hx), hR.bound, hR.free, hR.bound_value,
    fun x hx ↦ hR.free_value x (hED hx)⟩

/-- Only free names actually occurring in the external term are needed. -/
theorem term [DecidableEq ξ]
    (hR : IsInternalSetRewQuotationOn D X Y M sourceCode targetCode R b f)
    (t : Semiterm ℒₛₑₜ ξ n) (hSupport : t.freeVariables ⊆ D) :
    internalSetTermSubst b f
      (SetSyntaxQuotation.quoteTerm SetSyntaxQuotation.setFuncCode sourceCode t) =
      SetSyntaxQuotation.quoteTerm SetSyntaxQuotation.setFuncCode targetCode (R t) := by
  cases t with
  | bvar i =>
    simpa only [quoteSetTerm_bvar, internalSetTermSubst_bvar] using hR.bound_value i
  | fvar x =>
    simpa only [quoteSetTerm_fvar, internalSetTermSubst_fvar] using
      hR.free_value x (hSupport (by simp))
  | func g _ => exact Empty.elim g

/-- Binder lifting preserves the same external free support. The bound
action is lifted at every index, and the free action only on D. -/
theorem q (hR : IsInternalSetRewQuotationOn D X Y M sourceCode targetCode R b f)
    (hM : M ∈ (ω : V)) :
    IsInternalSetRewQuotationOn D X Y (succ M) sourceCode targetCode R.q
      (internalSetBoundLift Y M b) (internalSetShiftMap Y M f) := by
  refine ⟨hR.sourceNames,
    internalSetBoundLift_mem_function (ofNat_mem_ω n) hM hR.bound,
    internalSetShiftMap_mem_function hR.free, ?_, ?_⟩
  · intro i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp only [Fin.val_zero, cast_zero_def]
      rw [internalSetBoundLift_zero (ofNat_mem_ω n) hM hR.bound]
      simp only [Rew.q_bvar_zero, quoteSetTerm_bvar, Fin.val_zero, cast_zero_def]
    · change (internalSetBoundLift Y M b) ‘ (succ ((j : ℕ) : V)) = _
      rw [internalSetBoundLift_succ (i := ((j : ℕ) : V)) (ofNat_mem_ω n) hM hR.bound
        (by simpa only [SetSyntaxQuotation.natCode] using
          ((SetSyntaxQuotation.natCode_mem_iff (j : ℕ) n).mpr j.isLt)),
        hR.bound_value, internalSetTermShift_quoteTerm]
      simp only [Rew.q_bvar_succ]
  · intro x hx
    rw [internalSetShiftMap_value hR.free (hR.sourceNames x hx), hR.free_value x hx,
      internalSetTermShift_quoteTerm]
    simp only [Rew.q_fvar]

variable [V ⊧ₘ* 𝗭𝗙]

theorem at_zero (hR : IsInternalSetRewQuotationOn D X Y M sourceCode targetCode R b f) :
    IsInternalSetRewQuotationOn D X Y (internalSetSubstContextAt Y M b f 0)
      sourceCode targetCode R (internalSetSubstBoundAt Y M b f 0)
      (internalSetSubstFreeAt Y M b f 0) := by
  simpa only [internalSetSubstContextAt_zero, internalSetSubstBoundAt_zero,
    internalSetSubstFreeAt_zero] using hR

theorem at_succ {m b₀ f₀ k : V}
    (hR : IsInternalSetRewQuotationOn D X Y (internalSetSubstContextAt Y m b₀ f₀ k)
      sourceCode targetCode R (internalSetSubstBoundAt Y m b₀ f₀ k)
      (internalSetSubstFreeAt Y m b₀ f₀ k))
    (hk : k ∈ (ω : V)) (hM : internalSetSubstContextAt Y m b₀ f₀ k ∈ (ω : V)) :
    IsInternalSetRewQuotationOn D X Y (internalSetSubstContextAt Y m b₀ f₀ (succ k))
      sourceCode targetCode R.q (internalSetSubstBoundAt Y m b₀ f₀ (succ k))
      (internalSetSubstFreeAt Y m b₀ f₀ (succ k)) := by
  rw [internalSetSubstContextAt_succ Y m b₀ f₀ hk,
    internalSetSubstBoundAt_succ Y m b₀ f₀ hk, internalSetSubstFreeAt_succ Y m b₀ f₀ hk]
  exact hR.q hM

end IsInternalSetRewQuotationOn

variable [V ⊧ₘ* 𝗭𝗙]

/-- Local-support quotation compatibility at any native binder depth.
External structural induction proves this quotation bridge only; native
substitution itself is already defined uniformly on all internal codes. -/
theorem internalSetSubstAt_quoteFormula_on {ξ ζ : Type*} [DecidableEq ξ]
    (sourceCode : ξ → V) (targetCode : ζ → V) {D : Finset ξ}
    {X Y m b f k : V} {n l : ℕ}
    (R : Rew ℒₛₑₜ ξ n ζ l) (hk : k ∈ (ω : V))
    (hm : internalSetSubstContextAt Y m b f k ∈ (ω : V))
    (hR : IsInternalSetRewQuotationOn D X Y (internalSetSubstContextAt Y m b f k)
      sourceCode targetCode R (internalSetSubstBoundAt Y m b f k)
        (internalSetSubstFreeAt Y m b f k))
    (φ : Semiformula ℒₛₑₜ ξ n) (hSupport : φ.freeVariables ⊆ D) :
    internalSetSubstAt Y m b f k
      (SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
        SetSyntaxQuotation.setRelCode sourceCode φ) =
      SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
        SetSyntaxQuotation.setRelCode targetCode (R ▹ φ) := by
  induction φ generalizing l k with
  | rel r v =>
    have hTerms (i) := hR.term (v i) (fun x hx ↦
      hSupport (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩))
    cases r <;> simp only [Semiformula.rew_rel, quoteSetFormula_rel,
      internalSetSubstAt_rel hk, hTerms]
  | nrel r v =>
    have hTerms (i) := hR.term (v i) (fun x hx ↦
      hSupport (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩))
    cases r <;> simp only [Semiformula.rew_nrel, quoteSetFormula_nrel,
      internalSetSubstAt_nrel hk, hTerms]
  | verum =>
    change internalSetSubstAt Y m b f k internalSetVerum = internalSetVerum
    exact internalSetSubstAt_verum hk
  | falsum =>
    change internalSetSubstAt Y m b f k internalSetFalsum = internalSetFalsum
    exact internalSetSubstAt_falsum hk
  | and φ ψ ihφ ihψ =>
    change internalSetSubstAt Y m b f k (internalSetAnd _ _) = internalSetAnd _ _
    rw [internalSetSubstAt_and hk,
      ihφ R hk hm hR (fun _ hx ↦ hSupport (Finset.mem_union_left _ hx)),
      ihψ R hk hm hR (fun _ hx ↦ hSupport (Finset.mem_union_right _ hx))]
    rfl
  | or φ ψ ihφ ihψ =>
    change internalSetSubstAt Y m b f k (internalSetOr _ _) = internalSetOr _ _
    rw [internalSetSubstAt_or hk,
      ihφ R hk hm hR (fun _ hx ↦ hSupport (Finset.mem_union_left _ hx)),
      ihψ R hk hm hR (fun _ hx ↦ hSupport (Finset.mem_union_right _ hx))]
    rfl
  | all φ ih =>
    change internalSetSubstAt Y m b f k (internalSetAll _) = internalSetAll _
    rw [internalSetSubstAt_all hk]
    have hms : internalSetSubstContextAt Y m b f (succ k) ∈ (ω : V) := by
      rw [internalSetSubstContextAt_succ Y m b f hk]
      exact ω_succ_closed hm
    exact congrArg internalSetAll
      (ih R.q (ω_succ_closed hk) hms (hR.at_succ hk hm) hSupport)
  | exs φ ih =>
    change internalSetSubstAt Y m b f k (internalSetExs _) = internalSetExs _
    rw [internalSetSubstAt_exs hk]
    have hms : internalSetSubstContextAt Y m b f (succ k) ∈ (ω : V) := by
      rw [internalSetSubstContextAt_succ Y m b f hk]
      exact ω_succ_closed hm
    exact congrArg internalSetExs
      (ih R.q (ω_succ_closed hk) hms (hR.at_succ hk hm) hSupport)

/-- Finite-context substitution needs agreement only on actual free names.
There is no native graph assumption for an arbitrary external function. -/
theorem internalSetSubst_quoteFormula_on {ξ ζ : Type*} [DecidableEq ξ]
    (sourceCode : ξ → V) (targetCode : ζ → V) {D : Finset ξ}
    {X Y m b f : V} {n l : ℕ}
    (R : Rew ℒₛₑₜ ξ n ζ l) (hm : m ∈ (ω : V))
    (hR : IsInternalSetRewQuotationOn D X Y m sourceCode targetCode R b f)
    (φ : Semiformula ℒₛₑₜ ξ n) (hSupport : φ.freeVariables ⊆ D) :
    internalSetSubst Y m b f
      (SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
        SetSyntaxQuotation.setRelCode sourceCode φ) =
      SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
        SetSyntaxQuotation.setRelCode targetCode (R ▹ φ) :=
  internalSetSubstAt_quoteFormula_on sourceCode targetCode R zero_mem_ω
    (by simpa only [internalSetSubstContextAt_zero] using hm) hR.at_zero φ hSupport

end LO.FirstOrder.SetTheory
