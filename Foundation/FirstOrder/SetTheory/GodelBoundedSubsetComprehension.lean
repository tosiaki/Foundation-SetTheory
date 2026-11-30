module

public import Foundation.FirstOrder.SetTheory.GodelBoundedFormulaCompilation
public import Foundation.FirstOrder.SetTheory.MembershipBoundedRewriting

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- A fixed bounded formula has one finite expression for its subset
comprehension, uniformly in the carrier and every displayed parameter.
An unused carrier coordinate makes range extraction work also at n=0. -/
theorem exists_godelBoundedSubsetExpr {n : ℕ}
    (φ : Semisentence ℒₛₑₜ (n + 1)) (hφ : IsMembershipBounded φ) :
    ∃ E : GodelExpr (Fin (n + 1)), ∀ (X : V) (e : Fin n → V) (z : V),
      z ∈ E.eval (X :> e) ↔ z ∈ X ∧ V ⊧/(z :> e) φ := by
  let τ : Fin (n + 1) → Semiterm ℒₛₑₜ Empty (n + 2) :=
    Fin.cases #0 (fun i ↦ #(i.succ.succ))
  obtain ⟨E,hE⟩ := exists_godelBoundedTupleExpr (V := V) (φ.subst τ) (hφ.subst τ)
  let σ : Fin (n + 2) → GodelExpr (Fin (n + 1)) :=
    Fin.cases (.var 0) (Fin.cases (GodelExpr.singleton (.var 0))
      (fun i ↦ GodelExpr.singleton (.var i.succ)))
  let F : GodelExpr (Fin (n + 1)) := (E.subst σ).range
  refine ⟨F,?_⟩
  intro X e z
  let box : Fin (n + 2) → V := X :> ({X} : V) :> (fun i ↦ {e i})
  have hValues : (fun i ↦ (σ i).eval (X :> e)) = box := by
    funext i
    exact Fin.cases rfl (fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j) i
  have hValue : F.eval (X :> e) = range (E.eval box) := by
    change (E.subst σ).range.eval (X :> e) = _
    rw [GodelExpr.eval_range,GodelExpr.eval_subst,hValues]
  have hInterpret (v : Fin (n + 2) → V) (hv : ∀ i, v i ∈ box i) :
      V ⊧/v (φ.subst τ) ↔ V ⊧/(v 0 :> e) φ := by
    have hParams (i : Fin n) : v i.succ.succ = e i := mem_singleton_iff.mp (hv i.succ.succ)
    have hTerms : (fun i ↦ (τ i).valm V v Empty.elim) = v 0 :> e := by
      funext i
      exact Fin.cases rfl (fun j ↦ hParams j) i
    change Semiformula.Evalbm V v (φ.subst τ) ↔ _
    rw [Semiformula.eval_substs,hTerms]
  rw [hValue,mem_range_iff]
  constructor
  · rintro ⟨p,hp⟩
    obtain ⟨v,hv,hCode,hφ⟩ := (hE box ⟨p,z⟩ₖ).mp hp
    have hzv : z = v 0 := by
      change ⟨p,z⟩ₖ = ⟨godelTupleCode (fun i : Fin (n + 1) ↦ v i.succ),v 0⟩ₖ at hCode
      exact (kpair_inj hCode).2
    rw [hzv]
    exact ⟨hv 0,(hInterpret v hv).mp hφ⟩
  · rintro ⟨hz,hφ⟩
    let v : Fin (n + 2) → V := z :> X :> e
    have hv : ∀ i, v i ∈ box i :=
      Fin.cases hz (Fin.cases (mem_singleton_iff.mpr rfl)
        (fun _ ↦ mem_singleton_iff.mpr rfl))
    refine ⟨godelTupleCode (X :> e),?_⟩
    apply (hE box ⟨godelTupleCode (X :> e),z⟩ₖ).mpr
    exact ⟨v,hv,rfl,(hInterpret v hv).mpr hφ⟩

end LO.FirstOrder.SetTheory
