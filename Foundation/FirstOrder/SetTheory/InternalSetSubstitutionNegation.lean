module

public import Foundation.FirstOrder.SetTheory.InternalSetSyntacticOperations
public import Foundation.FirstOrder.SetTheory.InternalSetNegation
public import Foundation.FirstOrder.SetTheory.InternalSetFormulaInduction

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Simultaneous native substitution commutes with NNF negation at every
native natural binder depth. This is a constructor identity: the maps and
their target context may be arbitrary raw values. Their typedness is
needed separately for output grammar, not for this equality. -/
theorem internalSetSubstAt_neg {X n p Y m b f k : V}
    (hp : IsInternalSetFormula X n p) (hk : k ∈ (ω : V)) :
    internalSetSubstAt Y m b f k (internalSetNeg p) =
      internalSetNeg (internalSetSubstAt Y m b f k p) := by
  have hAll : ∀ k ∈ (ω : V),
      internalSetSubstAt Y m b f k (internalSetNeg p) =
        internalSetNeg (internalSetSubstAt Y m b f k p) := by
    refine IsInternalSetFormula.induction
      (fun _ p ↦ ∀ k ∈ (ω : V),
        internalSetSubstAt Y m b f k (internalSetNeg p) =
          internalSetNeg (internalSetSubstAt Y m b f k p)) (by definability)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hp
    · intro n r t u _hn _hr _ht _hu k hk
      rw [internalSetNeg_rel,internalSetSubstAt_nrel hk,
        internalSetSubstAt_rel hk,internalSetNeg_rel]
    · intro n r t u _hn _hr _ht _hu k hk
      rw [internalSetNeg_nrel,internalSetSubstAt_rel hk,
        internalSetSubstAt_nrel hk,internalSetNeg_nrel]
    · intro n _hn k hk
      rw [internalSetNeg_verum,internalSetSubstAt_falsum hk,
        internalSetSubstAt_verum hk,internalSetNeg_verum]
    · intro n _hn k hk
      rw [internalSetNeg_falsum,internalSetSubstAt_verum hk,
        internalSetSubstAt_falsum hk,internalSetNeg_falsum]
    · intro n p q _hp _hq ihp ihq k hk
      rw [internalSetNeg_and,internalSetSubstAt_or hk,
        internalSetSubstAt_and hk,internalSetNeg_and,ihp k hk,ihq k hk]
    · intro n p q _hp _hq ihp ihq k hk
      rw [internalSetNeg_or,internalSetSubstAt_and hk,
        internalSetSubstAt_or hk,internalSetNeg_or,ihp k hk,ihq k hk]
    · intro n p _hn _hp ih k hk
      rw [internalSetNeg_all,internalSetSubstAt_exs hk,
        internalSetSubstAt_all hk,internalSetNeg_all,ih (succ k) (ω_succ_closed hk)]
    · intro n p _hn _hp ih k hk
      rw [internalSetNeg_exs,internalSetSubstAt_all hk,
        internalSetSubstAt_exs hk,internalSetNeg_exs,ih (succ k) (ω_succ_closed hk)]
  exact hAll k hk

/-- The initial-depth substitution identity has no typing assumptions on
its supplied maps or their target context. -/
theorem internalSetSubst_neg {X n p Y m b f : V}
    (hp : IsInternalSetFormula X n p) :
    internalSetSubst Y m b f (internalSetNeg p) =
      internalSetNeg (internalSetSubst Y m b f p) :=
  internalSetSubstAt_neg hp zero_mem_ω

/-- Free-name shifting commutes with negation on every grammatical native
input. Usual zero-context output-grammar guards remain separate. -/
theorem internalSetSyntacticShift_neg {X n p : V} (hp : IsInternalSetFormula X n p) :
    internalSetSyntacticShift (internalSetNeg p) =
      internalSetNeg (internalSetSyntacticShift p) :=
  internalSetSubst_neg hp

/-- Opening a bound variable commutes with native NNF negation. -/
theorem internalSetSyntacticFree_neg {X n p : V} (hp : IsInternalSetFormula X n p) :
    internalSetSyntacticFree (internalSetNeg p) =
      internalSetNeg (internalSetSyntacticFree p) :=
  internalSetSubst_neg hp

/-- The substituted term may be an arbitrary raw value for this syntax
identity. Its typing is required separately by existential proof rules. -/
theorem internalSetSyntacticSubst_neg (t : V) {X n p : V}
    (hp : IsInternalSetFormula X n p) :
    internalSetSyntacticSubst t (internalSetNeg p) =
      internalSetNeg (internalSetSyntacticSubst t p) :=
  internalSetSubst_neg hp

end LO.FirstOrder.SetTheory
