module

public import Foundation.FirstOrder.SetTheory.FormulaParameterCapture
public import Foundation.FirstOrder.SetTheory.MembershipBoundedRewriting

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- Finite parameter capture preserves the literal bounded fragment.
The positive bound arity supplies an unused fallback term when erasing
free names which do not occur; no extra quantifiers are inserted. -/
theorem IsMembershipBounded.captureParameters {n : ℕ}
    {φ : SyntacticSemiformula ℒₛₑₜ (n + 1)} (hφ : IsMembershipBounded φ) :
    IsMembershipBounded (Semiformula.captureParameters φ) := by
  let ψ := Rew.fixitr (n + 1) φ.fvSup ▹ φ
  have hψ : IsMembershipBounded ψ := hφ.rew (Rew.fixitr (n + 1) φ.fvSup)
  have hFree : ψ.freeVariables = ∅ := Semiformula.captureParameters_no_free φ
  have hPos : 0 < n + 1 + φ.fvSup := by omega
  let σ : Rew ℒₛₑₜ ℕ (n + 1 + φ.fvSup) Empty (n + 1 + φ.fvSup) :=
    Rew.bind Semiterm.bvar (fun _ ↦ #⟨0,hPos⟩)
  have hComp : σ.comp Rew.emb = Rew.id := by
    apply Rew.ext
    · intro i
      simp [σ,Rew.comp_app]
    · intro i
      exact Empty.elim i
  have hErase : σ ▹ ψ = ψ.toEmpty hFree := by
    conv_lhs => rw [← Semiformula.emb_toEmpty ψ hFree]
    rw [← TransitiveRewriting.comp_app,hComp]
    simp
  have hBounded := hψ.rew σ
  rw [hErase] at hBounded
  exact hBounded.rew (Rew.map (Fin.cast (Nat.add_comm (n + 1) φ.fvSup)) Empty.elim)

end LO.FirstOrder.SetTheory
