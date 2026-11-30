module

public import Foundation.FirstOrder.SetTheory.GodelBasicOperationPresentations

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

noncomputable def godelDoubletonFunctionCertificate (ξ : Type*) :
    MembershipBoundedFunctionCertificate (V := V) ξ
      (fun v : Fin 2 → V ↦ doubleton (v 0) (v 1)) :=
  (godelDoubletonPresentation ξ).certificate

/-- Kuratowski pairing is composed from genuine doubleton eliminators,
not from existentially quantified intermediate graph witnesses. -/
noncomputable def godelKPairFunctionCertificate (ξ : Type*) :
    MembershipBoundedFunctionCertificate (V := V) ξ
      (fun v : Fin 2 → V ↦ ⟨v 0,v 1⟩ₖ) := by
  let C := godelDoubletonFunctionCertificate (V := V) ξ
  let S : MembershipBoundedFunctionCertificate ξ
      (fun v : Fin 2 → V ↦ doubleton (v 0) (v 0)) :=
    C.comp (G := fun _ (v : Fin 2 → V) ↦ v 0)
      (fun _ ↦ MembershipBoundedFunctionCertificate.projection ξ 0)
  let G : Fin 2 → (Fin 2 → V) → V :=
    ![(fun v ↦ doubleton (v 0) (v 0)),(fun v ↦ doubleton (v 0) (v 1))]
  let D : ∀ i, MembershipBoundedFunctionCertificate ξ (G i) :=
    Fin.cases S (fun j ↦ Fin.cases C (fun k ↦ Fin.elim0 k) j)
  apply (C.comp D).congr
  intro v
  change doubleton (doubleton (v 0) (v 0)) (doubleton (v 0) (v 1)) = ⟨v 0,v 1⟩ₖ
  unfold kpair
  rw [pair_eq_doubleton,pair_eq_doubleton]
  rfl

end LO.FirstOrder.SetTheory
