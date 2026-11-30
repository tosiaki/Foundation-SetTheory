module

public import Foundation.FirstOrder.SetTheory.OmegaClassIteration

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Native omega iteration is definable simultaneously in a parameter
of the step and in the initial value. This is not a choice of unrelated
iteration graphs: the unique graph certificate determines the result. -/
theorem omegaClassIteration_parameter_definable (F : V → V → V)
    (hF : ℒₛₑₜ-function₂[V] F) :
    ℒₛₑₜ-function₂[V] (fun p x ↦
      omegaClassIteration (F p) (by letI := hF; definability) x) := by
  have hR : ℒₛₑₜ-relation₃[V] (fun f p x ↦ IsOmegaClassIteration (F p) x f) := by
    letI := hF
    unfold IsOmegaClassIteration
    definability
  apply hR.of_iff
  intro v
  change v 0 = omegaClassIteration (F (v 1)) _ (v 2) ↔
    IsOmegaClassIteration (F (v 1)) (v 2) (v 0)
  constructor
  · intro h
    rw [h]
    exact omegaClassIteration_spec _ _ _
  · intro h
    exact h.unique (omegaClassIteration_spec _ _ _)

end LO.FirstOrder.SetTheory
