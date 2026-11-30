module

public import Foundation.FirstOrder.SetTheory.InternalGodelEqualityCompilationCertificates
public import Foundation.FirstOrder.SetTheory.NativeAssignmentTruthVerification
public import Foundation.FirstOrder.SetTheory.InternalGodelLocalGeneration
import Mathlib.Tactic.FinCases

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- The fixed local query [A,n,c,d,v] computes equality of the full
outputs, by first certifying actual compiled syntax, then checking truth
at the original assignment v in A. -/
def internalGodelFullOutputEqualityFormula : Semisentence ℒₛₑₜ 5 :=
  ∃⁰ (internalGodelSetEqualityCompileVerifier.subst ![#0,#2,#3,#4] ⋏
    nativeAssignmentTruthVerificationFormula.subst ![#1,#2,#0,#5])

theorem internalGodelFullOutputEqualityFormula_sigmaOne :
    IsLevyFormula 𝚺 1 internalGodelFullOutputEqualityFormula :=
  ((internalGodelSetEqualityCompileVerifier_sigmaOne.rew (Rew.subst ![#0,#2,#3,#4])).and
    (nativeAssignmentTruthVerificationFormula_sigmaOne.rew (Rew.subst ![#1,#2,#0,#5]))).exs

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Eight stages suffice to answer a full equality query. The parameter
assignment graph is already present by stage three, and the compiled
syntax and its finite witness are HF. No primitive closure of M is needed. -/
theorem evalInSet_internalGodelFullOutputEqualityFormula_of_advance_eight_subset
    {α M n c d v : V} (hα : IsOrdinal α) (hω : (ω : V) ⊆ constructibleHierarchy α)
    (hM : IsTransitive M)
    (hBound : constructibleHierarchy (constructibleStageAdvance α 8) ⊆ M)
    (hc : IsInternalGodelExpression (succ n) c) (hd : IsInternalGodelExpression (succ n) d)
    (hv : IsInternalAssignment (constructibleHierarchy α) n v) :
    evalInSet M ![constructibleHierarchy α,n,c,d,v] Empty.elim internalGodelFullOutputEqualityFormula ↔
      internalGodelEval (internalGodelInputAssignment (constructibleHierarchy α) n v) c =
        internalGodelEval (internalGodelInputAssignment (constructibleHierarchy α) n v) d := by
  let A := constructibleHierarchy α
  have hUp {k : ℕ} (hk : k ≤ 8) :
      constructibleHierarchy (constructibleStageAdvance α k) ⊆ M :=
    subset_trans (constructibleHierarchy_advance_mono hα hk) hBound
  have hHF : cumulativeHierarchy (ω : V) ⊆ M :=
    subset_trans (cumulativeHierarchy_omega_subset_constructibleHierarchy_of_omega_subset hα hω)
      (hUp (show 0 ≤ 8 by decide))
  have hAM : A ∈ M := hUp (show 1 ≤ 8 by decide) _ (constructibleHierarchy_mem_succ hα)
  have hnM : n ∈ M := hHF _ (mem_cumulativeHierarchy_omega_of_mem_omega hv.1)
  have hcM : c ∈ M := hHF _ (internalGodelExpression_mem_cumulativeHierarchy_omega hc)
  have hdM : d ∈ M := hHF _ (internalGodelExpression_mem_cumulativeHierarchy_omega hd)
  have hvM : v ∈ M := hUp (show 3 ≤ 8 by decide) _
    (hv.mem_constructibleHierarchy_advance_three hα hω (subset_refl A))
  let σ : Fin 4 → Semiterm ℒₛₑₜ Empty 6 := ![#0,#2,#3,#4]
  let τ : Fin 4 → Semiterm ℒₛₑₜ Empty 6 := ![#1,#2,#0,#5]
  have hRead (q : V) (hq : q ∈ M) :
      evalInSet M (q :> ![A,n,c,d,v]) Empty.elim
        (internalGodelSetEqualityCompileVerifier.subst σ ⋏ nativeAssignmentTruthVerificationFormula.subst τ) ↔
      q = internalGodelSetEqualityCompile n c d ∧ IsInternalAssignment A n v ∧
        InternalSetEval A ∅ ∅ v q := by
    let e : Fin 6 → V := q :> ![A,n,c,d,v]
    have he : ∀ i, e i ∈ M :=
      Fin.cases hq (Fin.cases hAM (Fin.cases hnM (Fin.cases hcM
        (Fin.cases hdM (Fin.cases hvM (fun i ↦ Fin.elim0 i))))))
    have hσ : (fun i ↦ (σ i).valm V e Empty.elim) = ![q,n,c,d] := by
      funext i
      fin_cases i <;> rfl
    have hτ : (fun i ↦ (τ i).valm V e Empty.elim) = ![A,n,q,v] := by
      funext i
      fin_cases i <;> rfl
    have hC := evalInSet_closed_subst M internalGodelSetEqualityCompileVerifier σ e he
    have hT := evalInSet_closed_subst M nativeAssignmentTruthVerificationFormula τ e he
    rw [hσ] at hC
    rw [hτ] at hT
    have hCE := evalInSet_internalGodelSetEqualityCompileVerifier_of_hf_subset hM hHF
      ![q,n,c,d] (Fin.cases hq (Fin.cases hnM (Fin.cases hcM (Fin.cases hdM
        (fun i ↦ Fin.elim0 i))))) hc hd
    have hTE := evalInSet_nativeAssignmentTruthVerificationFormula_of_advance_eight_subset
      hα hω hM hBound hnM hq hvM
    exact (evalInSet_and_iff M e Empty.elim _ _).trans
      (and_congr (hC.trans hCE) (hT.trans hTE))
  change evalInSet M ![A,n,c,d,v] Empty.elim internalGodelFullOutputEqualityFormula ↔ _
  simp only [internalGodelFullOutputEqualityFormula,evalInSet_exs_iff]
  constructor
  · rintro ⟨q,hq,h⟩
    obtain ⟨rfl,_hv,hEval⟩ := (hRead q hq).mp h
    exact (internalGodelSetEqualityCompile_eval hc hd (constructibleHierarchy_isTransitive hα) hv).mp hEval
  · intro h
    let q := internalGodelSetEqualityCompile n c d
    have hq : q ∈ M := hHF _ (internalGodelSetEqualityCompile_mem_cumulativeHierarchy_omega hc hd)
    exact ⟨q,hq,(hRead q hq).mpr ⟨rfl,hv,
      (internalGodelSetEqualityCompile_eval hc hd (constructibleHierarchy_isTransitive hα) hv).mpr h⟩⟩

/-- As a pointwise subset test, compare c with its intersection with
the distinguished carrier variable. No ambient output is used as an
element parameter of the original carrier. -/
theorem evalInSet_internalGodelFullOutputEqualityFormula_subset_of_advance_eight_subset
    {α M n c v : V} (hα : IsOrdinal α) (hω : (ω : V) ⊆ constructibleHierarchy α)
    (hM : IsTransitive M)
    (hBound : constructibleHierarchy (constructibleStageAdvance α 8) ⊆ M)
    (hc : IsInternalGodelExpression (succ n) c)
    (hv : IsInternalAssignment (constructibleHierarchy α) n v) :
    evalInSet M ![constructibleHierarchy α,n,c,internalGodelBinary 4 c (internalGodelVar 0),v]
      Empty.elim internalGodelFullOutputEqualityFormula ↔
      internalGodelEval (internalGodelInputAssignment (constructibleHierarchy α) n v) c ⊆
        constructibleHierarchy α := by
  have h0 : (0 : V) ∈ succ n := by
    letI := IsOrdinal.nat hv.1
    simpa only [zero_def] using
      (IsOrdinal.empty_mem_iff_nonempty.mpr ⟨n,mem_succ_self n⟩ : (∅ : V) ∈ succ n)
  have hVar := isInternalGodelExpression_var_iff.mpr ⟨hc.arity_mem_omega,h0⟩
  have hTag : (4 : V) ∈ (5 : V) :=
    (mem_natCast_iff_exists_fin 5 _).mpr ⟨(4 : Fin 5),rfl⟩
  have hD := isInternalGodelExpression_binary_iff.mpr ⟨hTag,hc,hVar⟩
  rw [evalInSet_internalGodelFullOutputEqualityFormula_of_advance_eight_subset hα hω hM hBound hc hD hv,
    internalGodelEval_binary,internalGodelBinaryValue_four,internalGodelEval_var,
    internalGodelInputAssignment_zero hv]
  constructor
  · intro he x hx
    rw [he] at hx
    exact (mem_inter_iff.mp hx).2
  · intro hSub
    apply mem_ext
    intro x
    exact ⟨fun hx ↦ mem_inter_iff.mpr ⟨hx,hSub x hx⟩,fun hx ↦ (mem_inter_iff.mp hx).1⟩

end LO.FirstOrder.SetTheory
