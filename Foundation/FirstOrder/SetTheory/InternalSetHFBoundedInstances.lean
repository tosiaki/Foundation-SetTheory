module

public import Foundation.FirstOrder.SetTheory.InternalSetNamedConsequencesInstances
public import Foundation.FirstOrder.SetTheory.InternalSetHFBoundedProofs
public import Foundation.FirstOrder.SetTheory.FiniteSetQuotation

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Apply the fixed external bounded compiler to actual positive HF-name
instances. Only the fixed external parameter vector is quoted; its raw
presentations, native term labels, side context and proof graphs may be
internally nonstandard. The native finite guard family is discharged by
cuts, without choosing a family of proof witnesses. -/
theorem internalSetZFProvable_hf_membershipBounded_instances {n : ℕ}
    {φ : Semisentence ℒₛₑₜ n} (hφ : IsMembershipBounded φ)
    (c b : Fin n → V)
    (hEval : V ⊧/(fun i ↦ internalSetHFDecode (c i)) φ)
    (hB : ∀ i, IsInternalSetTerm (ω : V) (0 : V) (b i))
    {Γ : V} (hΓ : IsInternalSetSequent Γ)
    (hNames : ∀ i, InternalSetTaitProvable (internalSetZFAxioms : V)
      (insert (internalSetSyntacticSubst (b i) (internalSetHFName (c i))) Γ)) :
    InternalSetTaitProvable (internalSetZFAxioms : V)
      (insert (internalSetSubst (ω : V) 0
        (quoteInternalAssignment (internalSetTerms (ω : V) (0 : V)) b)
        internalSetFreeIdentityMap (SetSyntaxQuotation.quoteSetSemisentence φ)) Γ) := by
  let C : V := quoteInternalAssignment (quoteInternalFiniteSet c Finset.univ) c
  have hc : ∀ i, c i ∈ quoteInternalFiniteSet c Finset.univ := by
    intro i
    exact mem_quoteInternalFiniteSet.mpr ⟨i,Finset.mem_univ i,rfl⟩
  have hReads (i : Fin n) : C ‘ ((i : ℕ) : V) = c i :=
    quoteInternalAssignment_value c hc i
  have he : (fun i : Fin n ↦ internalSetHFDecode (C ‘ ((i : ℕ) : V))) =
      (fun i ↦ internalSetHFDecode (c i)) := by
    funext i
    rw [hReads]
  have hNC := internalSetZFNamedConsequences_hf_membershipBounded hφ C
    (by simpa only [he] using hEval)
  have hb : ∀ i, b i ∈ internalSetTerms (ω : V) (0 : V) := by
    intro i
    exact mem_internalSetTerms.mpr (hB i)
  apply hNC.of_instances (ofNat_mem_ω n)
    (fun _ hi ↦ internalSetHFNameAssignment_formula hi)
    (quoteInternalAssignment_valid b hb).2 hΓ
  intro i hi
  obtain ⟨j,rfl⟩ := (mem_natCast_iff_exists_fin n i).mp hi
  rw [internalSetHFNameAssignment_value hi,
    quoteInternalAssignment_value_fin b hb j,hReads]
  exact hNames j

end LO.FirstOrder.SetTheory
