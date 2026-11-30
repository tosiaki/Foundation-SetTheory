module

public import Foundation.FirstOrder.SetTheory.MembershipBoundedSetRelativization
public import Foundation.FirstOrder.SetTheory.MembershipBoundedRewriting
public import Foundation.FirstOrder.SetTheory.GodelBoundedFormulaCompilation

@[expose] public section
namespace LO.FirstOrder.SetTheory

private def carrierFormulaRew (n : ℕ) :
    Rew ℒₛₑₜ (Option Empty) (n + 1) Empty (n + 2) :=
  Rew.bind (Fin.cases #0 (fun i ↦ #(i.succ.succ))) (fun _ ↦ #1)

private def carrierFormula {n : ℕ} (φ : Semisentence ℒₛₑₜ (n + 1)) :
    Semisentence ℒₛₑₜ (n + 2) := carrierFormulaRew n ▹ φ.relativizeToSet

private theorem carrierFormula_bounded {n : ℕ}
    (φ : Semisentence ℒₛₑₜ (n + 1)) : IsMembershipBounded (carrierFormula φ) :=
  φ.relativizeToSet_membershipBounded.rew (carrierFormulaRew n)

variable {V : Type*} [SetStructure V]

private theorem eval_carrierFormula {n : ℕ}
    (φ : Semisentence ℒₛₑₜ (n + 1)) (A : V) (e : Fin n → V) (z : V) :
    V ⊧/(z :> A :> e) (carrierFormula φ) ↔
      evalInSet A (z :> e) Empty.elim φ := by
  rw [carrierFormula,Semiformula.eval_rew]
  have hb : (Semiterm.val (standardStructure V) (z :> A :> e) Empty.elim ∘
      carrierFormulaRew n ∘ Semiterm.bvar) = z :> e := by
    funext i
    exact Fin.cases rfl (fun _ ↦ rfl) i
  have hf : (Semiterm.val (standardStructure V) (z :> A :> e) Empty.elim ∘
      carrierFormulaRew n ∘ Semiterm.fvar) = setRelativizedAssignment A Empty.elim := by
    funext i
    cases i with
    | none => rfl
    | some i => exact Empty.elim i
  rw [hb,hf]
  rfl

variable [Nonempty V] [V ⊧ₘ* 𝗭]

/-- Every fixed formula over the membership structure on A has a
uniform finite Gödel-expression comprehension. The expression takes
only A and the displayed finite tuple as inputs. Carrier and parameters
need not be transitive or belong to A for this semantic identity. -/
theorem exists_godelRelativizedSubsetExpr {n : ℕ}
    (φ : Semisentence ℒₛₑₜ (n + 1)) :
    ∃ E : GodelExpr (Fin (n + 1)), ∀ (A : V) (e : Fin n → V) (z : V),
      z ∈ E.eval (A :> e) ↔ z ∈ A ∧ evalInSet A (z :> e) Empty.elim φ := by
  obtain ⟨E,hE⟩ := exists_godelBoundedTupleExpr (V := V)
    (carrierFormula φ) (carrierFormula_bounded φ)
  let σ : Fin (n + 2) → GodelExpr (Fin (n + 1)) :=
    Fin.cases (.var 0) (Fin.cases (GodelExpr.singleton (.var 0))
      (fun i ↦ GodelExpr.singleton (.var i.succ)))
  let F : GodelExpr (Fin (n + 1)) := (E.subst σ).range
  refine ⟨F,?_⟩
  intro A e z
  let box : Fin (n + 2) → V := A :> ({A} : V) :> (fun i ↦ {e i})
  have hValues : (fun i ↦ (σ i).eval (A :> e)) = box := by
    funext i
    exact Fin.cases rfl (fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j) i
  have hValue : F.eval (A :> e) = range (E.eval box) := by
    change (E.subst σ).range.eval (A :> e) = _
    rw [GodelExpr.eval_range,GodelExpr.eval_subst,hValues]
  have hInterpret (v : Fin (n + 2) → V) (hv : ∀ i, v i ∈ box i) :
      V ⊧/v (carrierFormula φ) ↔ evalInSet A (v 0 :> e) Empty.elim φ := by
    have hCarrier : v 1 = A := mem_singleton_iff.mp (hv 1)
    have hParams (i : Fin n) : v i.succ.succ = e i := mem_singleton_iff.mp (hv i.succ.succ)
    have hvEq : v = v 0 :> A :> e := by
      funext i
      exact Fin.cases rfl (fun j ↦ Fin.cases hCarrier hParams j) i
    rw [hvEq]
    exact eval_carrierFormula φ A e (v 0)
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
    let v : Fin (n + 2) → V := z :> A :> e
    have hv : ∀ i, v i ∈ box i :=
      Fin.cases hz (Fin.cases (mem_singleton_iff.mpr rfl)
        (fun _ ↦ mem_singleton_iff.mpr rfl))
    refine ⟨godelTupleCode (A :> e),?_⟩
    apply (hE box ⟨godelTupleCode (A :> e),z⟩ₖ).mpr
    exact ⟨v,hv,rfl,(hInterpret v hv).mpr hφ⟩

/-- A class closed under the ten operations admits Separation for
every fixed formula relativized to any one of its carrier sets. The
class itself need not be transitive or definable. -/
theorem IsClosedUnderGodelOperations.exists_setFormula_separation
    {U : V → Prop} (hU : IsClosedUnderGodelOperations U) {n : ℕ}
    (φ : Semisentence ℒₛₑₜ (n + 1)) {A : V} (hA : U A)
    (e : Fin n → V) (he : ∀ i, U (e i)) :
    ∃ B : V, U B ∧ ∀ z : V,
      z ∈ B ↔ z ∈ A ∧ evalInSet A (z :> e) Empty.elim φ := by
  obtain ⟨E,hE⟩ := exists_godelRelativizedSubsetExpr (V := V) φ
  refine ⟨E.eval (A :> e),hU.expression_mem E (A :> e) (Fin.cases hA he),hE A e⟩

end LO.FirstOrder.SetTheory
