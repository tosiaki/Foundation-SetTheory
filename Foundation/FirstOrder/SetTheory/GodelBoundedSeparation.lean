module

public import Foundation.FirstOrder.SetTheory.GodelBoundedFormulaCompilation
public import Foundation.FirstOrder.SetTheory.MembershipBoundedParameterCapture

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- Closure under the ten operations implies ambient bounded Separation.
The class need not be transitive or even definable. A redundant singleton
coordinate makes range uniformly extract the distinguished variable,
including when there are no other parameters. -/
theorem IsClosedUnderGodelOperations.exists_bounded_separation {U : V → Prop}
    (hU : IsClosedUnderGodelOperations U) {n : ℕ}
    (φ : Semisentence ℒₛₑₜ (n + 1)) (hφ : IsMembershipBounded φ)
    {X : V} (hX : U X) (e : Fin n → V) (he : ∀ i, U (e i)) :
    ∃ Y : V, U Y ∧ ∀ z : V, z ∈ Y ↔ z ∈ X ∧ V ⊧/(z :> e) φ := by
  let σ : Fin (n + 1) → Semiterm ℒₛₑₜ Empty (n + 2) :=
    Fin.cases #0 (fun i ↦ #(i.succ.succ))
  let ψ := φ.subst σ
  have hψ : IsMembershipBounded ψ := hφ.subst σ
  obtain ⟨E,hE⟩ := exists_godelBoundedTupleExpr (V := V) ψ hψ
  let A : Fin (n + 2) → V := X :> ({X} : V) :> (fun i ↦ {e i})
  have hAU : ∀ i, U (A i) := by
    intro i
    exact Fin.cases hX (Fin.cases (hU.doubleton hX hX)
      (fun j ↦ hU.doubleton (he j) (he j))) i
  have hR : U (E.eval A) := hU.expression_mem E A hAU
  have hInterpret (v : Fin (n + 2) → V) (hv : ∀ i, v i ∈ A i) :
      V ⊧/v ψ ↔ V ⊧/(v 0 :> e) φ := by
    have hParams (i : Fin n) : v i.succ.succ = e i := mem_singleton_iff.mp (hv i.succ.succ)
    have hValues : (fun i ↦ (σ i).valm V v Empty.elim) = (v 0 :> e) := by
      funext i
      exact Fin.cases rfl (fun j ↦ hParams j) i
    change Semiformula.Evalbm V v (φ.subst σ) ↔ _
    rw [Semiformula.eval_substs,hValues]
  refine ⟨range (E.eval A),by simpa only [domain_inverse] using hU.domain (hU.inverse hR),?_⟩
  intro z
  constructor
  · intro hz
    obtain ⟨p,hp⟩ := mem_range_iff.mp hz
    obtain ⟨v,hv,hCode,hφv⟩ := (hE A ⟨p,z⟩ₖ).mp hp
    have hzv : z = v 0 := by
      change ⟨p,z⟩ₖ = ⟨godelTupleCode (fun i : Fin (n + 1) ↦ v i.succ),v 0⟩ₖ at hCode
      exact (kpair_iff.mp hCode).2
    rw [hzv]
    exact ⟨hv 0,(hInterpret v hv).mp hφv⟩
  · rintro ⟨hz,hφz⟩
    let v : Fin (n + 2) → V := z :> X :> e
    have hv : ∀ i, v i ∈ A i := by
      intro i
      exact Fin.cases hz (Fin.cases (mem_singleton_iff.mpr rfl)
        (fun j ↦ mem_singleton_iff.mpr rfl)) i
    apply mem_range_iff.mpr
    refine ⟨godelTupleCode (X :> e),?_⟩
    apply (hE A ⟨godelTupleCode (X :> e),z⟩ₖ).mpr
    exact ⟨v,hv,rfl,(hInterpret v hv).mpr hφz⟩

/-- Full free-name version: arbitrary assignments are allowed, while
only the finitely many names occurring in the formula are used by the
finite-operation construction. This is a schema, not uniform native
truth for internally coded formulas. -/
theorem IsClosedUnderGodelOperations.exists_syntactic_bounded_separation
    {U : V → Prop} (hU : IsClosedUnderGodelOperations U)
    (φ : SyntacticSemiformula ℒₛₑₜ 1) (hφ : IsMembershipBounded φ)
    {X : V} (hX : U X) (ε : ℕ → V) (hε : ∀ i, U (ε i)) :
    ∃ Y : V, U Y ∧ ∀ z : V,
      z ∈ Y ↔ z ∈ X ∧ Semiformula.Evalm V ![z] ε φ := by
  let p : Fin φ.fvSup → V := fun i ↦ ε i.val
  obtain ⟨Y,hY,hMem⟩ := hU.exists_bounded_separation
    (Semiformula.captureParameters φ) hφ.captureParameters hX p (fun i ↦ hε i.val)
  refine ⟨Y,hY,?_⟩
  intro z
  apply (hMem z).trans
  apply and_congr Iff.rfl
  simpa only [Matrix.appendr_cons,Matrix.appendr_nil,p] using
    Semiformula.eval_captureParameters (standardStructure V) φ ![z] ε

end LO.FirstOrder.SetTheory
