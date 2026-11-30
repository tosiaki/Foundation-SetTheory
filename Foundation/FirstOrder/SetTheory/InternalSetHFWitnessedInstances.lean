module

public import Foundation.FirstOrder.SetTheory.InternalSetHFExistentialWitnesses
public import Foundation.FirstOrder.SetTheory.InternalSetNativeRuleProjection

@[expose] public section
namespace LO.FirstOrder.SetTheory
open SetSyntaxQuotation
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Evidence for a membership-bounded matrix with a finite external
prefix of unrestricted existential quantifiers. The witnesses belong to
the model's HF, so they need not be externally finite or quotable. -/
inductive HFWitnessedInstance (V : Type*) [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙] :
    {n : ℕ} → Semisentence ℒₛₑₜ n → (Fin n → V) → Prop
  | bounded {n} {φ : Semisentence ℒₛₑₜ n} {e : Fin n → V} (hφ : IsMembershipBounded φ)
      (h : V ⊧/e φ) : HFWitnessedInstance V φ e
  | exs {n} {φ : Semisentence ℒₛₑₜ (n + 1)} {e : Fin n → V} {d : V}
      (hd : d ∈ cumulativeHierarchy (ω : V)) (h : HFWitnessedInstance V φ (d :> e)) :
      HFWitnessedInstance V (∃⁰ φ) e

namespace HFWitnessedInstance

/-- Eliminate the temporary HF names by actual existential inference
before discharging the name assumptions for the outer parameters. -/
theorem namedConsequences {n} {φ : Semisentence ℒₛₑₜ n} {e : Fin n → V}
    (h : HFWitnessedInstance V φ e) (C : V)
    (hc : (fun i : Fin n ↦ internalSetHFDecode (C ‘ (i.val : V))) = e) :
    InternalSetNamedConsequences (internalSetZFAxioms : V) (n : V)
      (internalSetHFNameAssignment (n : V) C) (quoteSetSemisentence φ) := by
  induction h generalizing C with
  | bounded hφ h =>
    exact internalSetZFNamedConsequences_hf_membershipBounded hφ C (hc.symm ▸ h)
  | @exs n φ e d hd _ ih =>
    obtain ⟨D,_,hD⟩ := exists_internalSetHFDecode_code_of_mem_cumulativeHierarchy_omega hd
    have hC := internalSetHFDecode_rawPrepend_values (n := n) C D
    rw [hD,hc] at hC
    have hw := ih (internalSetRawAssignmentPrepend (n : V) D C) hC
    have hp : IsInternalSetFormula (∅ : V) (succ (n : V)) (quoteSetSemisentence φ) := by
      simpa only [num_succ_def] using isInternalSetFormula_quoteSetSemisentence (∅ : V) φ
    apply internalSetZFNamedConsequences_exs_hf (d := D) hp
    simpa only [num_succ_def] using hw

/-- Only parameters (not witnesses) need supplied positive naming
proofs, and the arbitrary native side context is left unchanged. -/
theorem nativeRule {n : ℕ} {φ : Semisentence ℒₛₑₜ n} {e : Fin n → V}
    (h : HFWitnessedInstance V φ e) (c : Fin n → V) (hc : ∀ i, internalSetHFDecode (c i) = e i)
    {b Γ : V} (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ (n : V))
    (hΓ : IsInternalSetSequent Γ)
    (hNames : ∀ i : Fin n, InternalSetTaitProvable (internalSetZFAxioms : V)
      (insert (internalSetSyntacticSubst (b ‘ (i.val : V)) (internalSetHFName (c i))) Γ)) :
    InternalSetTaitProvable (internalSetZFAxioms : V) (insert (nativeRuleInstance b φ) Γ) := by
  let A := quoteInternalFiniteSet c Finset.univ
  have hA (i : Fin n) : c i ∈ A := mem_quoteInternalFiniteSet.mpr ⟨i,Finset.mem_univ i,rfl⟩
  let C := quoteInternalAssignment A c
  have hRead (i : Fin n) : C ‘ (i.val : V) = c i := quoteInternalAssignment_value c hA i
  have hn := h.namedConsequences C (funext fun i ↦ (congrArg internalSetHFDecode (hRead i)).trans (hc i))
  apply hn.of_instances (ofNat_mem_ω n) (fun _ hi ↦ internalSetHFNameAssignment_formula hi) hb hΓ
  intro i hi
  obtain ⟨j,rfl⟩ := (mem_natCast_iff_exists_fin n i).mp hi
  rw [internalSetHFNameAssignment_value hi,hRead]
  exact hNames j

end HFWitnessedInstance
end LO.FirstOrder.SetTheory
