module

public import Foundation.FirstOrder.SetTheory.NativeAssignmentTruthVerification
public import Foundation.FirstOrder.SetTheory.AssignmentPrependBounded
public import Foundation.FirstOrder.SetTheory.LocalSetFormulaEvaluation
public import Foundation.FirstOrder.SetTheory.DefinablePowerSet
import Mathlib.Tactic.FinCases

@[expose] public section
namespace LO.FirstOrder.SetTheory

def finiteDefGrammarCore : Semisentence ℒₛₑₜ 6 :=
  boundedNumeralGraph 0 #3 ⋏ boundedInsertGraph #2 #4 #4 ⋏
    boundedInternalSetFormulaWitness.subst ![#3,#2,#5,#1,#0]

private theorem finiteDefGrammarCore_bounded : IsMembershipBounded finiteDefGrammarCore :=
  .and (boundedNumeralGraph_membershipBounded _ _)
    (.and (boundedInsertGraph_membershipBounded _ _ _)
      (boundedInternalSetFormulaWitness_membershipBounded.subst _))

/-- Auxiliary slots n,p. Parsing witnesses are actual HF syntax. -/
def finiteDefGrammarFormula : Semisentence ℒₛₑₜ 2 :=
  ∃⁰ (∃⁰ (∃⁰ (∃⁰ finiteDefGrammarCore)))

def finiteDefAssignmentGuard : Semisentence ℒₛₑₜ 3 :=
  boundedNaturalGraph #1 ⋏ boundedFunctionGraph #2 #1 #0

private theorem finiteDefAssignmentGuard_bounded : IsMembershipBounded finiteDefAssignmentGuard :=
  .and (boundedNaturalGraph_membershipBounded _) (boundedFunctionGraph_membershipBounded _ _ _)

/-- Auxiliary slots A,n,p,v,x. The two witnesses are the exact prepended
assignment and succ n; they are not arbitrary semantic input graphs. -/
def finiteDefPointTruthFormula : Semisentence ℒₛₑₜ 5 :=
  ∃⁰ (∃⁰ (boundedAssignmentPrependWitness.subst ![#1,#2,#3,#6,#5,#0] ⋏
    nativeAssignmentTruthVerificationFormula.subst ![#2,#0,#4,#1]))

def finiteDefMemberBody : Semisentence ℒₛₑₜ 5 :=
  finiteDefAssignmentGuard.subst ![#4,#2,#0] ⋏
    finiteDefGrammarFormula.subst ![#2,#1] ⋏
    membershipBall #4 (.rel Language.Set.Rel.mem ![#0,#4] ⭤
      finiteDefPointTruthFormula.subst ![#5,#3,#2,#1,#0])

/-- A uniform native Def-membership checker with only B,A as parameters.
The candidate B is arbitrary in the local carrier, not a parameter of A.
No generated output, whole truth relation, or operation hull is named. -/
def finiteDefMemberFormula : Semisentence ℒₛₑₜ 2 :=
  membershipBall #0 (.rel Language.Set.Rel.mem ![#0,#2]) ⋏
    (∃⁰ (∃⁰ (∃⁰ finiteDefMemberBody)))

variable {V : Type*} [SetStructure V]

@[simp] private theorem finiteDef_val_cons {ξ : Type*} {n j : ℕ}
    (t : Semiterm ℒₛₑₜ ξ n) (v : Fin j → Semiterm ℒₛₑₜ ξ n)
    (e : Fin n → V) (ε : ξ → V) :
    (fun i ↦ ((t :> v) i).valm V e ε) =
      (t.valm V e ε :> fun i ↦ (v i).valm V e ε) := by
  funext i
  cases i using Fin.cases <;> rfl

@[simp] private theorem finiteDef_val_empty {ξ : Type*} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) :
    (fun i ↦ ((![] : Fin 0 → Semiterm ℒₛₑₜ ξ n) i).valm V e ε) = ![] :=
  Subsingleton.elim _ _

variable [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem finiteDefGrammarCore_eval (e : Fin 6 → V) :
    V ⊧/e finiteDefGrammarCore ↔ e 3 = (0 : V) ∧ e 2 = succ (e 4) ∧
      V ⊧/![e 3,e 2,e 5,e 1,e 0] boundedInternalSetFormulaWitness := by
  simp only [finiteDefGrammarCore,LogicalConnective.HomClass.map_and,
    LogicalConnective.Prop.and_eq,eval_boundedNumeralGraph_iff,
    eval_boundedInsertGraph_iff,Semiformula.eval_substs,
    finiteDef_val_cons,finiteDef_val_empty,Semiterm.val_bvar,succ]
  rfl

private theorem finiteDefGrammarFormula_local {M n p : V}
    (hM : IsTransitive M) (hHF : cumulativeHierarchy (ω : V) ⊆ M)
    (hnM : n ∈ M) (hpM : p ∈ M) :
    evalInSet M ![n,p] Empty.elim finiteDefGrammarFormula ↔
      IsInternalSetFormula (∅ : V) (succ n) p := by
  simp only [finiteDefGrammarFormula,evalInSet_exs_iff]
  constructor
  · rintro ⟨z,hz,N,hN,C,hC,U,hU,hLocal⟩
    have he : ∀ i, (U :> C :> N :> z :> ![n,p]) i ∈ M :=
      Fin.cases hU (Fin.cases hC (Fin.cases hN (Fin.cases hz
        (Fin.cases hnM (Fin.cases hpM (fun i ↦ Fin.elim0 i))))))
    have hActual := (finiteDefGrammarCore_bounded.evalInSet_iff
      (fun a ha b hb ↦ hM.transitive a ha b hb) _ Empty.elim he
      (fun i ↦ nomatch i)).mp hLocal
    obtain ⟨hz0,hNs,hParse⟩ := (finiteDefGrammarCore_eval _).mp hActual
    have hp := boundedInternalSetFormulaWitness_sound hParse
    simpa only [Matrix.cons_val,hz0,hNs,zero_def] using hp
  · intro hp
    obtain ⟨C,hC,U,hU,hParse⟩ := hp.exists_hf_bounded_certificate_of_free_codes (empty_subset _)
    have hz : (0 : V) ∈ M := hHF _ (mem_cumulativeHierarchy_omega_of_mem_omega (ofNat_mem_ω 0))
    have hN : succ n ∈ M := hHF _ (mem_cumulativeHierarchy_omega_of_mem_omega hp.context_mem_omega)
    refine ⟨0,hz,succ n,hN,C,hHF _ hC,U,hHF _ hU,?_⟩
    have he : ∀ i, (U :> C :> succ n :> (0 : V) :> ![n,p]) i ∈ M :=
      Fin.cases (hHF _ hU) (Fin.cases (hHF _ hC) (Fin.cases hN (Fin.cases hz
        (Fin.cases hnM (Fin.cases hpM (fun i ↦ Fin.elim0 i))))))
    apply (finiteDefGrammarCore_bounded.evalInSet_iff
      (fun a ha b hb ↦ hM.transitive a ha b hb) _ Empty.elim he
      (fun i ↦ nomatch i)).mpr
    apply (finiteDefGrammarCore_eval _).mpr
    refine ⟨rfl,rfl,?_⟩
    simpa only [Matrix.cons_val,zero_def] using hParse

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem finiteDefAssignmentGuard_local {M : V} (hM : IsTransitive M)
    (e : Fin 3 → V) (he : ∀ i, e i ∈ M) :
    evalInSet M e Empty.elim finiteDefAssignmentGuard ↔
      IsInternalAssignment (e 0) (e 1) (e 2) := by
  rw [finiteDefAssignmentGuard_bounded.evalInSet_iff
    (fun a ha b hb ↦ hM.transitive a ha b hb) e Empty.elim he (fun i ↦ nomatch i)]
  simp only [finiteDefAssignmentGuard,LogicalConnective.HomClass.map_and,
    LogicalConnective.Prop.and_eq,eval_boundedNaturalGraph_iff,
    eval_boundedFunctionGraph_iff,Semiterm.val_bvar]
  rfl

private theorem finiteDefPointTruthFormula_local {α M n p v x : V}
    (hα : IsOrdinal α) (hω : (ω : V) ⊆ constructibleHierarchy α)
    (hM : IsTransitive M)
    (hBound : constructibleHierarchy (constructibleStageAdvance α 8) ⊆ M)
    (hpM : p ∈ M) (hv : IsInternalAssignment (constructibleHierarchy α) n v)
    (hx : x ∈ constructibleHierarchy α) :
    evalInSet M ![constructibleHierarchy α,n,p,v,x] Empty.elim finiteDefPointTruthFormula ↔
      InternalSetEval (constructibleHierarchy α) ∅ ∅
        (assignmentPrepend (constructibleHierarchy α) n x v) p := by
  let A := constructibleHierarchy α
  have hUp {k : ℕ} (hk : k ≤ 8) :
      constructibleHierarchy (constructibleStageAdvance α k) ⊆ M :=
    subset_trans (constructibleHierarchy_advance_mono hα hk) hBound
  have hHF : cumulativeHierarchy (ω : V) ⊆ M :=
    subset_trans (cumulativeHierarchy_omega_subset_constructibleHierarchy_of_omega_subset hα hω)
      (hUp (show 0 ≤ 8 by decide))
  have hA : A ∈ M := hUp (show 1 ≤ 8 by decide) _ (constructibleHierarchy_mem_succ hα)
  have hn : n ∈ M := hHF _ (mem_cumulativeHierarchy_omega_of_mem_omega hv.1)
  have hvM : v ∈ M := hUp (show 3 ≤ 8 by decide) _
    (hv.mem_constructibleHierarchy_advance_three hα hω (subset_refl _))
  have hxM : x ∈ M := hUp (show 0 ≤ 8 by decide) _ hx
  let σ : Fin 6 → Semiterm ℒₛₑₜ Empty 7 := ![#1,#2,#3,#6,#5,#0]
  let τ : Fin 4 → Semiterm ℒₛₑₜ Empty 7 := ![#2,#0,#4,#1]
  have hRead (g N : V) (hg : g ∈ M) (hN : N ∈ M) :
      evalInSet M (N :> g :> ![A,n,p,v,x]) Empty.elim
        (boundedAssignmentPrependWitness.subst σ ⋏ nativeAssignmentTruthVerificationFormula.subst τ) ↔
      (N = succ n ∧ g = assignmentPrepend A n x v) ∧
        IsInternalAssignment A N g ∧ InternalSetEval A ∅ ∅ g p := by
    let e : Fin 7 → V := N :> g :> ![A,n,p,v,x]
    have he : ∀ i, e i ∈ M :=
      Fin.cases hN (Fin.cases hg (Fin.cases hA (Fin.cases hn
        (Fin.cases hpM (Fin.cases hvM (Fin.cases hxM (fun i ↦ Fin.elim0 i)))))))
    have hσ : (fun i ↦ (σ i).valm V e Empty.elim) = ![g,A,n,x,v,N] := by
      funext i
      fin_cases i <;> rfl
    have hτ : (fun i ↦ (τ i).valm V e Empty.elim) = ![A,N,p,g] := by
      funext i
      fin_cases i <;> rfl
    have hP := evalInSet_closed_subst M boundedAssignmentPrependWitness σ e he
    rw [hσ] at hP
    have hPE := (boundedAssignmentPrependWitness_membershipBounded.evalInSet_iff
      (fun a ha b hb ↦ hM.transitive a ha b hb) ![g,A,n,x,v,N] Empty.elim
      (Fin.cases hg (Fin.cases hA (Fin.cases hn (Fin.cases hxM
        (Fin.cases hvM (Fin.cases hN (fun i ↦ Fin.elim0 i))))))) (fun i ↦ nomatch i)).trans
      (eval_boundedAssignmentPrependWitness_iff ![g,A,n,x,v,N])
    have hT := evalInSet_closed_subst M nativeAssignmentTruthVerificationFormula τ e he
    rw [hτ] at hT
    have hTE := evalInSet_nativeAssignmentTruthVerificationFormula_of_advance_eight_subset
      hα hω hM hBound hN hpM hg
    exact (evalInSet_and_iff M e Empty.elim _ _).trans
      (and_congr (hP.trans hPE) (hT.trans hTE))
  change evalInSet M ![A,n,p,v,x] Empty.elim finiteDefPointTruthFormula ↔ _
  simp only [finiteDefPointTruthFormula,evalInSet_exs_iff]
  constructor
  · rintro ⟨g,hg,N,hN,h⟩
    obtain ⟨⟨hN,rfl⟩,_hAssign,hTruth⟩ := (hRead g N hg hN).mp h
    exact hTruth
  · intro hTruth
    let g := assignmentPrepend A n x v
    have hgValid : IsInternalAssignment A (succ n) g := hv.prepend hx
    have hg : g ∈ M := hUp (show 3 ≤ 8 by decide) _
      (hgValid.mem_constructibleHierarchy_advance_three hα hω (subset_refl _))
    have hN : succ n ∈ M := hHF _ (mem_cumulativeHierarchy_omega_of_mem_omega (ω_succ_closed hv.1))
    exact ⟨g,hg,succ n,hN,(hRead g (succ n) hg hN).mpr ⟨⟨rfl,rfl⟩,hgValid,hTruth⟩⟩

private theorem finiteDefMemberBody_local {α M B n p v : V}
    (hα : IsOrdinal α) (hω : (ω : V) ⊆ constructibleHierarchy α)
    (hM : IsTransitive M)
    (hBound : constructibleHierarchy (constructibleStageAdvance α 8) ⊆ M)
    (hB : B ∈ M) (hn : n ∈ M) (hp : p ∈ M) (hvM : v ∈ M) :
    evalInSet M (v :> p :> n :> ![B,constructibleHierarchy α]) Empty.elim finiteDefMemberBody ↔
      IsInternalAssignment (constructibleHierarchy α) n v ∧
      IsInternalSetFormula (∅ : V) (succ n) p ∧
        ∀ x ∈ constructibleHierarchy α, x ∈ B ↔
          InternalSetEval (constructibleHierarchy α) ∅ ∅
            (assignmentPrepend (constructibleHierarchy α) n x v) p := by
  let A := constructibleHierarchy α
  have hUp {k : ℕ} (hk : k ≤ 8) :
      constructibleHierarchy (constructibleStageAdvance α k) ⊆ M :=
    subset_trans (constructibleHierarchy_advance_mono hα hk) hBound
  have hHF : cumulativeHierarchy (ω : V) ⊆ M :=
    subset_trans (cumulativeHierarchy_omega_subset_constructibleHierarchy_of_omega_subset hα hω)
      (hUp (show 0 ≤ 8 by decide))
  have hA : A ∈ M := hUp (show 1 ≤ 8 by decide) _ (constructibleHierarchy_mem_succ hα)
  let e : Fin 5 → V := v :> p :> n :> ![B,A]
  have he : ∀ i, e i ∈ M :=
    Fin.cases hvM (Fin.cases hp (Fin.cases hn (Fin.cases hB
      (Fin.cases hA (fun i ↦ Fin.elim0 i)))))
  have hAssign : evalInSet M e Empty.elim
      (finiteDefAssignmentGuard.subst ![#4,#2,#0]) ↔ IsInternalAssignment A n v := by
    let σ : Fin 3 → Semiterm ℒₛₑₜ Empty 5 := ![#4,#2,#0]
    have hσ : (fun i ↦ (σ i).valm V e Empty.elim) = ![A,n,v] := by
      funext i
      fin_cases i <;> rfl
    have hS := evalInSet_closed_subst M finiteDefAssignmentGuard σ e he
    rw [hσ] at hS
    exact hS.trans (finiteDefAssignmentGuard_local hM ![A,n,v]
      (Fin.cases hA (Fin.cases hn (Fin.cases hvM (fun i ↦ Fin.elim0 i)))))
  have hGrammar : evalInSet M e Empty.elim
      (finiteDefGrammarFormula.subst ![#2,#1]) ↔ IsInternalSetFormula (∅ : V) (succ n) p := by
    let σ : Fin 2 → Semiterm ℒₛₑₜ Empty 5 := ![#2,#1]
    have hσ : (fun i ↦ (σ i).valm V e Empty.elim) = ![n,p] := by
      funext i
      fin_cases i <;> rfl
    have hS := evalInSet_closed_subst M finiteDefGrammarFormula σ e he
    rw [hσ] at hS
    exact hS.trans (finiteDefGrammarFormula_local hM hHF hn hp)
  rw [finiteDefMemberBody,evalInSet_and_iff,hAssign]
  apply and_congr_right
  intro hv
  rw [evalInSet_and_iff,hGrammar,
    evalInSet_membershipBall hM e he #4]
  apply and_congr_right
  intro _hFormula
  apply forall₂_congr
  intro x hx
  have hxM : x ∈ M := hM.transitive A hA x hx
  have hxe : ∀ i, (x :> e) i ∈ M := Fin.cases hxM he
  rw [evalInSet_iff_iff (x :> e) hxe]
  have hMem : evalInSet M (x :> e) Empty.elim
      (.rel Language.Set.Rel.mem ![#0,#4]) ↔ x ∈ B := by
    rw [evalInSet_rel_iff]
    rfl
  rw [hMem]
  let σ : Fin 5 → Semiterm ℒₛₑₜ Empty 6 := ![#5,#3,#2,#1,#0]
  have hσ : (fun i ↦ (σ i).valm V (x :> e) Empty.elim) = ![A,n,p,v,x] := by
    funext i
    fin_cases i <;> rfl
  have hS := evalInSet_closed_subst M finiteDefPointTruthFormula σ (x :> e) hxe
  rw [hσ] at hS
  exact iff_congr Iff.rfl (hS.trans (finiteDefPointTruthFormula_local hα hω hM hBound hp hv hx))


/-- Closure-free exact local Def recognition. B is any member of M.
Neither B nor Def(L_alpha) is required to be a member of L_alpha. -/
theorem evalInSet_finiteDefMemberFormula_of_advance_eight_subset {α M B : V}
    (hα : IsOrdinal α) (hω : (ω : V) ⊆ constructibleHierarchy α)
    (hM : IsTransitive M)
    (hBound : constructibleHierarchy (constructibleStageAdvance α 8) ⊆ M)
    (hB : B ∈ M) :
    evalInSet M ![B,constructibleHierarchy α] Empty.elim finiteDefMemberFormula ↔
      B ∈ definablePowerSet (constructibleHierarchy α) := by
  let A := constructibleHierarchy α
  have hUp {k : ℕ} (hk : k ≤ 8) :
      constructibleHierarchy (constructibleStageAdvance α k) ⊆ M :=
    subset_trans (constructibleHierarchy_advance_mono hα hk) hBound
  have hHF : cumulativeHierarchy (ω : V) ⊆ M :=
    subset_trans (cumulativeHierarchy_omega_subset_constructibleHierarchy_of_omega_subset hα hω)
      (hUp (show 0 ≤ 8 by decide))
  have hA : A ∈ M := hUp (show 1 ≤ 8 by decide) _ (constructibleHierarchy_mem_succ hα)
  have hSub : evalInSet M ![B,A] Empty.elim
      (membershipBall #0 (.rel Language.Set.Rel.mem ![#0,#2])) ↔ B ⊆ A :=
    ((IsMembershipBounded.ball #0 (.rel _ _)).evalInSet_iff
      (fun a ha b hb ↦ hM.transitive a ha b hb) ![B,A] Empty.elim
      (Fin.cases hB (Fin.cases hA (fun i ↦ Fin.elim0 i))) (fun i ↦ nomatch i)).trans (by
        simp only [eval_membershipBall,Semiformula.eval_rel₂,Semiterm.val_bvar]
        rfl)
  change evalInSet M ![B,A] Empty.elim finiteDefMemberFormula ↔ B ∈ definablePowerSet A
  rw [finiteDefMemberFormula,evalInSet_and_iff,hSub,mem_definablePowerSet_iff]
  apply and_congr_right
  intro _hBA
  simp only [evalInSet_exs_iff]
  constructor
  · rintro ⟨n,hn,p,hp,v,hv,hLocal⟩
    obtain ⟨hAssign,hGrammar,hTruth⟩ := (finiteDefMemberBody_local hα hω hM hBound hB hn hp hv).mp hLocal
    exact ⟨n,p,v,hGrammar,hAssign,hTruth⟩
  · rintro ⟨n,p,v,hGrammar,hAssign,hTruth⟩
    have hn : n ∈ M := hHF _ (mem_cumulativeHierarchy_omega_of_mem_omega hAssign.1)
    have hp : p ∈ M := hHF _ (hGrammar.mem_cumulativeHierarchy_omega_of_free_codes (empty_subset _))
    have hv : v ∈ M := hUp (show 3 ≤ 8 by decide) _
      (hAssign.mem_constructibleHierarchy_advance_three hα hω (subset_refl _))
    exact ⟨n,hn,p,hp,v,hv,(finiteDefMemberBody_local hα hω hM hBound hB hn hp hv).mpr ⟨hAssign,hGrammar,hTruth⟩⟩

/-- The same constant-parameter statement for an arbitrary displayed
assignment, making the candidate/carrier argument positions explicit. -/
theorem evalInSet_finiteDefMemberFormula_of_advance_eight_subset_of_eq {α M : V}
    (hα : IsOrdinal α) (hω : (ω : V) ⊆ constructibleHierarchy α)
    (hM : IsTransitive M)
    (hBound : constructibleHierarchy (constructibleStageAdvance α 8) ⊆ M)
    (e : Fin 2 → V) (he : ∀ i, e i ∈ M) (hA : e 1 = constructibleHierarchy α) :
    evalInSet M e Empty.elim finiteDefMemberFormula ↔ e 0 ∈ definablePowerSet (e 1) := by
  have hEnv : e = ![e 0,constructibleHierarchy α] := by
    funext i
    fin_cases i
    · rfl
    · exact hA
  rw [hEnv]
  exact evalInSet_finiteDefMemberFormula_of_advance_eight_subset hα hω hM hBound (he 0)

end LO.FirstOrder.SetTheory
