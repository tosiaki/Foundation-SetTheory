module

public import Foundation.FirstOrder.SetTheory.SetProvabilityHBL3
public import Foundation.FirstOrder.SetTheory.SetProvabilityConsistency
public import Foundation.FirstOrder.SetTheory.SetTheoryDiagonal

@[expose] public section
namespace LO.FirstOrder.SetTheory
open ProvabilityAbstraction LO.Entailment

/-- Make the composed base inclusion available to the operator interface. -/
instance zf_weakerThan_zfc_inaccessible : 𝗭𝗙 ⪯ ZermeloFraenkelChoiceInaccessible :=
  WeakerThan.trans (inferInstanceAs (𝗭𝗙 ⪯ 𝗭𝗙𝗖))
    (inferInstanceAs (𝗭𝗙𝗖 ⪯ ZermeloFraenkelChoiceInaccessible))

/-- The original consistency sentence is unprovable once its concrete
operator has HBL and a fixed point. Only the explicit consistency
hypothesis is used; no inaccessible-model reflection is inferred. -/
theorem setConsistency_unprovable_of_operator {T : Theory ℒₛₑₜ}
    [𝗭𝗙 ⪯ T] [Entailment.Consistent T]
    (B : ProvabilityOperator 𝗭𝗙 T) [B.HBL]
    (hFix : B.HasGodelFixedPoint) {c : Sentence ℒₛₑₜ}
    (hEq : 𝗭𝗙 ⊢ c ⭤ B.con) : T ⊬ c := by
  intro hc
  apply B.con_unprovable hFix
  have hEqT : T ⊢ c ⭤ B.con := WeakerThan.pbl hEq
  cl_prover [hc,hEqT]

theorem setZFConsistency_unprovable [Entailment.Consistent (𝗭𝗙)] :
    𝗭𝗙 ⊬ setZFConsistency :=
  setConsistency_unprovable_of_operator setZFProvabilityOperator
    setZFProvabilityOperator_hasGodelFixedPoint setZFConsistency_iff_operator_con

theorem setZFCConsistency_unprovable [Entailment.Consistent (𝗭𝗙𝗖)] :
    𝗭𝗙𝗖 ⊬ setZFCConsistency :=
  setConsistency_unprovable_of_operator setZFCProvabilityOperator
    setZFCProvabilityOperator_hasGodelFixedPoint setZFCConsistency_iff_operator_con

theorem setZFIConsistency_unprovable
    [Entailment.Consistent ZermeloFraenkelInaccessible] :
    ZermeloFraenkelInaccessible ⊬ setZFIConsistency :=
  setConsistency_unprovable_of_operator setZFIProvabilityOperator
    setZFIProvabilityOperator_hasGodelFixedPoint setZFIConsistency_iff_operator_con

theorem setZFCIConsistency_unprovable
    [Entailment.Consistent ZermeloFraenkelChoiceInaccessible] :
    ZermeloFraenkelChoiceInaccessible ⊬ setZFCIConsistency :=
  setConsistency_unprovable_of_operator setZFCIProvabilityOperator
    setZFCIProvabilityOperator_hasGodelFixedPoint setZFCIConsistency_iff_operator_con

/-- For the requested relative-consistency obstruction, only the native
rank-model reflection/internal base-consistency theorem remains to be
supplied. The conclusion is unprovability, not external falsity. -/
theorem zf_inaccessible_relative_consistency_unprovable_of_reflection
    [Entailment.Consistent ZermeloFraenkelInaccessible]
    (hReflection : ZermeloFraenkelInaccessible ⊢ setZFConsistency) :
    𝗭𝗙 ⊬ setZFConsistency ➝ setZFIConsistency := by
  intro h
  apply setZFIConsistency_unprovable
  exact (WeakerThan.pbl h) ⨀ hReflection

theorem zfc_inaccessible_relative_consistency_unprovable_of_reflection
    [Entailment.Consistent ZermeloFraenkelChoiceInaccessible]
    (hReflection : ZermeloFraenkelChoiceInaccessible ⊢ setZFCConsistency) :
    𝗭𝗙𝗖 ⊬ setZFCConsistency ➝ setZFCIConsistency := by
  intro h
  apply setZFCIConsistency_unprovable
  exact (WeakerThan.pbl h) ⨀ hReflection

end LO.FirstOrder.SetTheory
