module

public import Foundation.FirstOrder.SetTheory.InternalGodelParameterAmalgamationLocal
public import Foundation.FirstOrder.SetTheory.InternalGodelReindexingCertificates
public import Foundation.FirstOrder.SetTheory.InternalGodelFullOutputEqualityLocal
import Mathlib.Tactic.FinCases

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- Independent full-output equality, with slots A,n,c,v,m,d,w.
The witnesses choose a common parameter graph, two index maps, and the
two actual reindexed codes. No output set is passed as a parameter. -/
def internalGodelIndependentEqualityFormula : Semisentence ℒₛₑₜ 7 :=
  ∃⁰ ∃⁰ ∃⁰ ∃⁰ ∃⁰ ∃⁰
    (internalGodelParameterAmalgamationFormula.subst ![#6,#7,#10,#9,#12,#5,#4,#3,#2] ⋏
      (internalGodelReindexVerifier.subst ![#1,#3,#8] ⋏
        (internalGodelReindexVerifier.subst ![#0,#2,#11] ⋏
          internalGodelFullOutputEqualityFormula.subst ![#6,#5,#1,#0,#4])))

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Every independently parameterized full-output equality query is
decided at advance eight. Soundness does not depend on which common
assignment was supplied; completeness chooses an actual native one.
Neither output is assumed to be an element of the ambient carrier. -/
theorem evalInSet_internalGodelIndependentEqualityFormula_of_advance_eight_subset
    {α M n c v m d w : V} (hα : IsOrdinal α)
    (hω : (ω : V) ⊆ constructibleHierarchy α) (hM : IsTransitive M)
    (hBound : constructibleHierarchy (constructibleStageAdvance α 8) ⊆ M)
    (hc : IsInternalGodelExpression (succ n) c)
    (hv : IsInternalAssignment (constructibleHierarchy α) n v)
    (hd : IsInternalGodelExpression (succ m) d)
    (hw : IsInternalAssignment (constructibleHierarchy α) m w) :
    evalInSet M ![constructibleHierarchy α,n,c,v,m,d,w] Empty.elim
      internalGodelIndependentEqualityFormula ↔
      internalGodelEval (internalGodelInputAssignment (constructibleHierarchy α) n v) c =
        internalGodelEval (internalGodelInputAssignment (constructibleHierarchy α) m w) d := by
  let A := constructibleHierarchy α
  let Equal := internalGodelEval (internalGodelInputAssignment A n v) c =
    internalGodelEval (internalGodelInputAssignment A m w) d
  have hUp {k : ℕ} (hk : k ≤ 8) :
      constructibleHierarchy (constructibleStageAdvance α k) ⊆ M :=
    subset_trans (constructibleHierarchy_advance_mono hα hk) hBound
  have hHF : cumulativeHierarchy (ω : V) ⊆ M :=
    subset_trans (cumulativeHierarchy_omega_subset_constructibleHierarchy_of_omega_subset hα hω)
      (hUp (show 0 ≤ 8 by decide))
  have hAM : A ∈ M := hUp (show 1 ≤ 8 by decide) _ (constructibleHierarchy_mem_succ hα)
  have hNat {k : V} (hk : k ∈ (ω : V)) : k ∈ M :=
    hHF _ (mem_cumulativeHierarchy_omega_of_mem_omega hk)
  have hAssign {k u : V} (hu : IsInternalAssignment A k u) : u ∈ M :=
    hUp (show 3 ≤ 8 by decide) _ (hu.mem_constructibleHierarchy_advance_three hα hω (subset_refl A))
  have hCode {k r : V} (hr : IsInternalGodelExpression k r) : r ∈ M :=
    hHF _ (internalGodelExpression_mem_cumulativeHierarchy_omega hr)
  let σA : Fin 9 → Semiterm ℒₛₑₜ Empty 13 := ![#6,#7,#10,#9,#12,#5,#4,#3,#2]
  let σL : Fin 3 → Semiterm ℒₛₑₜ Empty 13 := ![#1,#3,#8]
  let σR : Fin 3 → Semiterm ℒₛₑₜ Empty 13 := ![#0,#2,#11]
  let σE : Fin 5 → Semiterm ℒₛₑₜ Empty 13 := ![#6,#5,#1,#0,#4]
  have hRead (k u ρ χ p q : V)
      (hkM : k ∈ M) (huM : u ∈ M) (hρM : ρ ∈ M) (hχM : χ ∈ M)
      (hpM : p ∈ M) (hqM : q ∈ M) :
      evalInSet M (q :> p :> χ :> ρ :> u :> k :> ![A,n,c,v,m,d,w]) Empty.elim
        (internalGodelParameterAmalgamationFormula.subst σA ⋏
          (internalGodelReindexVerifier.subst σL ⋏
            (internalGodelReindexVerifier.subst σR ⋏
              internalGodelFullOutputEqualityFormula.subst σE))) ↔
        IsInternalGodelParameterAmalgamation A n m v w k u ρ χ ∧
          p = internalGodelReindex ρ c ∧ q = internalGodelReindex χ d ∧ Equal := by
    let e : Fin 13 → V := q :> p :> χ :> ρ :> u :> k :> ![A,n,c,v,m,d,w]
    have he : ∀ i, e i ∈ M :=
      Fin.cases hqM (Fin.cases hpM (Fin.cases hχM (Fin.cases hρM (Fin.cases huM
        (Fin.cases hkM (Fin.cases hAM (Fin.cases (hNat hv.1) (Fin.cases (hCode hc)
          (Fin.cases (hAssign hv) (Fin.cases (hNat hw.1) (Fin.cases (hCode hd)
            (Fin.cases (hAssign hw) (fun i ↦ Fin.elim0 i)))))))))))))
    have ha : (fun i ↦ (σA i).valm V e Empty.elim) = ![A,n,m,v,w,k,u,ρ,χ] := by
      funext i
      fin_cases i <;> rfl
    have hl : (fun i ↦ (σL i).valm V e Empty.elim) = ![p,ρ,c] := by
      funext i
      fin_cases i <;> rfl
    have hr : (fun i ↦ (σR i).valm V e Empty.elim) = ![q,χ,d] := by
      funext i
      fin_cases i <;> rfl
    have hq : (fun i ↦ (σE i).valm V e Empty.elim) = ![A,k,p,q,u] := by
      funext i
      fin_cases i <;> rfl
    have hAE : ∀ i, (![A,n,m,v,w,k,u,ρ,χ] : Fin 9 → V) i ∈ M :=
      Fin.cases hAM (Fin.cases (hNat hv.1) (Fin.cases (hNat hw.1) (Fin.cases (hAssign hv)
        (Fin.cases (hAssign hw) (Fin.cases hkM (Fin.cases huM (Fin.cases hρM
          (Fin.cases hχM (fun i ↦ Fin.elim0 i)))))))))
    have hA := evalInSet_closed_subst M internalGodelParameterAmalgamationFormula σA e he
    rw [ha] at hA
    have hAmExact := hA.trans (evalInSet_internalGodelParameterAmalgamationFormula_of_advance_four_subset
      hα hω hM (hUp (show 4 ≤ 8 by decide)) hAE)
    have hL := evalInSet_closed_subst M internalGodelReindexVerifier σL e he
    have hR := evalInSet_closed_subst M internalGodelReindexVerifier σR e he
    have hE := evalInSet_closed_subst M internalGodelFullOutputEqualityFormula σE e he
    rw [hl] at hL
    rw [hr] at hR
    rw [hq] at hE
    change evalInSet M e Empty.elim _ ↔ _
    rw [evalInSet_and_iff,hAmExact]
    refine and_congr_right (fun hAm ↦ ?_)
    obtain ⟨_,_,hu,hρ,hχ,hρEq,hχEq⟩ := hAm
    have hρHF := internalGodelReindexMap_mem_cumulativeHierarchy_omega
      (ω_succ_closed hv.1) (ω_succ_closed hu.1) hρ
    have hχHF := internalGodelReindexMap_mem_cumulativeHierarchy_omega
      (ω_succ_closed hw.1) (ω_succ_closed hu.1) hχ
    have hpExact := hL.trans (evalInSet_internalGodelReindexVerifier_of_hf_subset hM hHF
      ![p,ρ,c] (Fin.cases hpM (Fin.cases hρM (Fin.cases (hCode hc) (fun i ↦ Fin.elim0 i)))) hc hρHF)
    have hqExact := hR.trans (evalInSet_internalGodelReindexVerifier_of_hf_subset hM hHF
      ![q,χ,d] (Fin.cases hqM (Fin.cases hχM (Fin.cases (hCode hd) (fun i ↦ Fin.elim0 i)))) hd hχHF)
    rw [evalInSet_and_iff,hpExact]
    refine and_congr_right (fun hp ↦ ?_)
    rw [evalInSet_and_iff,hqExact]
    refine and_congr_right (fun hq' ↦ ?_)
    change p = internalGodelReindex ρ c at hp
    change q = internalGodelReindex χ d at hq'
    rw [hE,hp,hq',
      evalInSet_internalGodelFullOutputEqualityFormula_of_advance_eight_subset hα hω hM hBound
        (hc.reindex (ω_succ_closed hu.1) hρ) (hd.reindex (ω_succ_closed hu.1) hχ) hu]
    unfold Equal
    rw [hc.eval_reindex (fun i hi ↦ (hρEq i hi).symm),
      hd.eval_reindex (fun i hi ↦ (hχEq i hi).symm)]
  change evalInSet M ![A,n,c,v,m,d,w] Empty.elim internalGodelIndependentEqualityFormula ↔ Equal
  simp only [internalGodelIndependentEqualityFormula,evalInSet_exs_iff]
  constructor
  · rintro ⟨k,hk,u,hu,ρ,hρ,χ,hχ,p,hp,q,hq,h⟩
    exact ((hRead k u ρ χ p q hk hu hρ hχ hp hq).mp h).2.2.2
  · intro hEqual
    obtain ⟨k,u,ρ,χ,hu,hρ,hχ,hρEq,hχEq⟩ := hv.amalgamate_godelInputs hw
    let p := internalGodelReindex ρ c
    let q := internalGodelReindex χ d
    have hkM := hNat hu.1
    have huM := hAssign hu
    have hρM : ρ ∈ M := hHF _ (internalGodelReindexMap_mem_cumulativeHierarchy_omega
      (ω_succ_closed hv.1) (ω_succ_closed hu.1) hρ)
    have hχM : χ ∈ M := hHF _ (internalGodelReindexMap_mem_cumulativeHierarchy_omega
      (ω_succ_closed hw.1) (ω_succ_closed hu.1) hχ)
    have hpM : p ∈ M := hCode (hc.reindex (ω_succ_closed hu.1) hρ)
    have hqM : q ∈ M := hCode (hd.reindex (ω_succ_closed hu.1) hχ)
    exact ⟨k,hkM,u,huM,ρ,hρM,χ,hχM,p,hpM,q,hqM,
      (hRead k u ρ χ p q hkM huM hρM hχM hpM hqM).mpr
        ⟨⟨hv,hw,hu,hρ,hχ,hρEq,hχEq⟩,rfl,rfl,hEqual⟩⟩

end LO.FirstOrder.SetTheory
