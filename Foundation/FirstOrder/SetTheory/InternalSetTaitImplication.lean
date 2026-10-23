module

public import Foundation.FirstOrder.SetTheory.InternalSetTaitClosure
public import Foundation.FirstOrder.SetTheory.InternalSetPropositionalRules

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

@[simp] theorem isInternalSetSequent_singleton_iff {p : V} :
    IsInternalSetSequent ({p} : V) ↔ IsInternalSetOpenFormula p := by
  constructor
  · intro h
    exact h.2 p (by simp)
  · intro h
    simpa only [insert_empty_eq] using isInternalSetSequent_empty.insert h

theorem internalSetNeg_imp {X n p q : V} (hp : IsInternalSetFormula X n p) :
    internalSetNeg (internalSetImp p q) = internalSetAnd p (internalSetNeg q) := by
  rw [internalSetImp, internalSetNeg_or, internalSetNeg_neg hp]

/-- Modus ponens for the actual native finite Tait checker. The supplied
proofs may have nonstandard internal lengths; they are merged by native
induction. Only the fixed logical steps below are adjoined afterward. -/
theorem InternalSetTaitProvable.modusPonens {T p q : V}
    (hpq : InternalSetTaitProvable T ({internalSetImp p q} : V))
    (hp : InternalSetTaitProvable T ({p} : V)) :
    InternalSetTaitProvable T ({q} : V) := by
  have hP : IsInternalSetOpenFormula p := isInternalSetSequent_singleton_iff.mp hp.sequent
  have hImp : IsInternalSetOpenFormula (internalSetImp p q) :=
    isInternalSetSequent_singleton_iff.mp hpq.sequent
  have hQ : IsInternalSetOpenFormula q := (isInternalSetFormula_or_iff.mp hImp).2
  let Γ : V := insert (internalSetNeg p) ({q} : V)
  let Δ : V := insert (internalSetNeg (internalSetImp p q)) Γ
  have hΓ : IsInternalSetSequent Γ := (isInternalSetSequent_singleton_iff.mpr hQ).insert hP.neg
  have hΔ : IsInternalSetSequent Δ := hΓ.insert hImp.neg
  have hPos : InternalSetTaitProvable T (insert p Δ) :=
    internalSetTaitProvable_closed (p := p) (hΔ.insert hP) (by simp) (by simp [Δ, Γ])
  have hNeg : InternalSetTaitProvable T (insert (internalSetNeg q) Δ) :=
    internalSetTaitProvable_closed (p := q) (hΔ.insert hQ.neg) (by simp [Δ, Γ]) (by simp)
  have hPrincipal : internalSetAnd p (internalSetNeg q) ∈ Δ := by
    rw [← internalSetNeg_imp hP]
    simp [Δ]
  have hΔProof : InternalSetTaitProvable T Δ := hPos.and_rule hNeg hΔ hPrincipal
  have hImpΓ : InternalSetTaitProvable T (insert (internalSetImp p q) Γ) :=
    hpq.weaken (hΓ.insert hImp) (by simp)
  have hΓProof : InternalSetTaitProvable T Γ := hImpΓ.cut hΔProof hΓ hImp
  have hPQ : InternalSetTaitProvable T (insert p ({q} : V)) :=
    hp.weaken ((isInternalSetSequent_singleton_iff.mpr hQ).insert hP) (by simp)
  exact hPQ.cut hΓProof (isInternalSetSequent_singleton_iff.mpr hQ) hP

/-- Empty-sequent provability and falsum-singleton provability agree for
every native axiom set. The reverse direction is a real cut with the
one-line verum proof, not an identification of the two sequents. -/
theorem internalSetTaitProvable_falsum_iff {T : V} :
    InternalSetTaitProvable T ({internalSetFalsum} : V) ↔
      InternalSetTaitProvable T (∅ : V) := by
  have hF : IsInternalSetOpenFormula (internalSetFalsum : V) :=
    isInternalSetFormula_falsum_iff.mpr zero_mem_ω
  have hTop : IsInternalSetOpenFormula (internalSetVerum : V) :=
    isInternalSetFormula_verum_iff.mpr zero_mem_ω
  constructor
  · intro h
    have hPos : InternalSetTaitProvable T (insert internalSetFalsum (∅ : V)) := by
      simpa only [insert_empty_eq] using h
    have hNeg : InternalSetTaitProvable T (insert (internalSetNeg internalSetFalsum) (∅ : V)) := by
      simpa only [internalSetNeg_falsum, insert_empty_eq] using
        internalSetTaitProvable_verum (T := T) (isInternalSetSequent_singleton_iff.mpr hTop) (by simp)
    exact hPos.cut hNeg isInternalSetSequent_empty hF
  · intro h
    exact h.weaken (isInternalSetSequent_singleton_iff.mpr hF) (empty_subset _)

theorem internalSetTaitConsistent_iff_not_provable_falsum {T : V} :
    InternalSetTaitConsistent T ↔ ¬ InternalSetTaitProvable T ({internalSetFalsum} : V) :=
  not_congr internalSetTaitProvable_falsum_iff.symm

end LO.FirstOrder.SetTheory
