module

public import Foundation.FirstOrder.SetTheory.InternalGodelIndependentEqualityRelation
public import Foundation.FirstOrder.SetTheory.LocalSetCollection
import Mathlib.Tactic.FinCases

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- A member of the presentation pool is decoded and checked in its original
native assignment. The output is neither a parameter nor bounded by the carrier. -/
def internalGodelPresentationPoolMembershipFormula : Semisentence ℒₛₑₜ 2 :=
  ∃⁰ ∃⁰ ∃⁰ internalGodelPresentationFormula.subst ![#3,#4,#2,#1,#0]

theorem internalGodelPresentationPoolMembershipFormula_sigmaOne :
    IsLevyFormula 𝚺 1 internalGodelPresentationPoolMembershipFormula :=
  (internalGodelPresentationFormula_sigmaOne.rew (Rew.subst ![#3,#4,#2,#1,#0])).exs.exs.exs

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

theorem internalGodelPresentationCode_mem_pool_iff {A n c v : V} :
    internalGodelPresentationCode n c v ∈ internalGodelPresentationPool A ↔
      IsInternalGodelExpression (succ n) c ∧ IsInternalAssignment A n v := by
  rw [mem_internalGodelPresentationPool_iff]
  constructor
  · rintro ⟨B,h⟩
    exact ⟨(isInternalGodelPresentationOf_code_iff.mp h).1,(isInternalGodelPresentationOf_code_iff.mp h).2.1⟩
  · rintro ⟨hc,hv⟩
    exact ⟨_,isInternalGodelPresentationOf_code_iff.mpr ⟨hc,hv,rfl⟩⟩

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem presentation_coordinates_mem {M x y : V} (hM : IsTransitive M)
    (hPair : (⟨x,y⟩ₖ : V) ∈ M) : x ∈ M ∧ y ∈ M := by
  have hDoubleton : doubleton x y ∈ M :=
    hM.transitive _ hPair _ (by simp [SetTheory.kpair,← pair_eq_doubleton])
  exact ⟨hM.transitive _ hDoubleton _ (by simp),hM.transitive _ hDoubleton _ (by simp)⟩

theorem evalInSet_internalGodelPresentationPoolMembershipFormula_of_hf_subset
    {M p A : V} (hM : IsTransitive M) (hHF : cumulativeHierarchy (ω : V) ⊆ M)
    (hp : p ∈ M) (hA : A ∈ M) :
    evalInSet M ![p,A] Empty.elim internalGodelPresentationPoolMembershipFormula ↔
      p ∈ internalGodelPresentationPool A := by
  have hAt (n c v : V) (hn : n ∈ M) (hc : c ∈ M) (hv : v ∈ M) :
      evalInSet M (v :> c :> n :> ![p,A]) Empty.elim
        (internalGodelPresentationFormula.subst ![#3,#4,#2,#1,#0]) ↔
        p = internalGodelPresentationCode n c v ∧ IsInternalGodelExpression (succ n) c ∧
          IsInternalAssignment A n v := by
    let e : Fin 5 → V := v :> c :> n :> ![p,A]
    let σ : Fin 5 → Semiterm ℒₛₑₜ Empty 5 := ![#3,#4,#2,#1,#0]
    have he : ∀ i, e i ∈ M :=
      Fin.cases hv (Fin.cases hc (Fin.cases hn (Fin.cases hp (Fin.cases hA (fun i ↦ Fin.elim0 i)))))
    have hEnv : (fun i ↦ (σ i).valm V e Empty.elim) = ![p,A,n,c,v] := by
      funext i
      fin_cases i <;> rfl
    have h := evalInSet_closed_subst M internalGodelPresentationFormula σ e he
    rw [hEnv] at h
    exact h.trans (evalInSet_internalGodelPresentationFormula_of_hf_subset hM hHF hp hA hn hc hv)
  simp only [internalGodelPresentationPoolMembershipFormula,evalInSet_exs_iff]
  constructor
  · rintro ⟨n,hn,c,hc,v,hv,h⟩
    obtain ⟨rfl,hcT,hvT⟩ := (hAt n c v hn hc hv).mp h
    exact internalGodelPresentationCode_mem_pool_iff.mpr ⟨hcT,hvT⟩
  · intro h
    obtain ⟨B,n,c,v,hP,hcT,hvT,_⟩ := mem_internalGodelPresentationPool_iff.mp h
    have hn := hHF _ (mem_cumulativeHierarchy_omega_of_mem_omega hvT.1)
    have hc := hHF _ (internalGodelExpression_mem_cumulativeHierarchy_omega hcT)
    have hpCode : internalGodelPresentationCode n c v ∈ M := hP ▸ hp
    have hv : v ∈ M := (presentation_coordinates_mem hM
      (by simpa only [internalGodelPresentationCode,internalGodelSubsetQuery] using hpCode)).2
    exact ⟨n,hn,c,hc,v,hv,(hAt n c v hn hc hv).mpr ⟨hP,hcT,hvT⟩⟩

/-- The whole pool, not just its individual rows, is a member six stages later. -/
theorem internalGodelPresentationPool_mem_constructibleHierarchy_advance_six
    {α : V} (hα : IsOrdinal α) (hω : (ω : V) ⊆ constructibleHierarchy α) :
    internalGodelPresentationPool (constructibleHierarchy α) ∈
      constructibleHierarchy (constructibleStageAdvance α 6) := by
  change _ ∈ constructibleHierarchy (succ (constructibleStageAdvance α 5))
  rw [constructibleHierarchy_succ (constructibleStageAdvance_isOrdinal hα 5)]
  apply mem_definablePowerSet_of_evalInSet internalGodelPresentationPoolMembershipFormula ![constructibleHierarchy α]
  · intro i
    fin_cases i
    exact constructibleHierarchy_advance_mono hα (show 1 ≤ 5 by decide) _ (constructibleHierarchy_mem_succ hα)
  · exact internalGodelPresentationPool_subset_constructibleHierarchy_advance_five hα hω
  · intro p hp
    exact (evalInSet_internalGodelPresentationPoolMembershipFormula_of_hf_subset
      (constructibleHierarchy_isTransitive (constructibleStageAdvance_isOrdinal hα 5))
      (subset_trans (cumulativeHierarchy_omega_subset_constructibleHierarchy_of_omega_subset hα hω)
        (constructibleHierarchy_advance_mono hα (show 0 ≤ 5 by decide))) hp
      (constructibleHierarchy_advance_mono hα (show 1 ≤ 5 by decide) _ (constructibleHierarchy_mem_succ hα))).symm

def internalGodelPresentationPoolFormula : Semisentence ℒₛₑₜ 2 :=
  localSetCollectionFormula internalGodelPresentationPoolMembershipFormula

theorem evalInSet_internalGodelPresentationPoolFormula_of_hf_subset
    {M D A : V} (hM : IsTransitive M) (hHF : cumulativeHierarchy (ω : V) ⊆ M)
    (hD : D ∈ M) (hA : A ∈ M) (hPool : internalGodelPresentationPool A ⊆ M) :
    evalInSet M ![D,A] Empty.elim internalGodelPresentationPoolFormula ↔
      D = internalGodelPresentationPool A :=
  evalInSet_localSetCollectionFormula_eq internalGodelPresentationPoolMembershipFormula hM hD hA hPool
    (fun _p hp ↦ evalInSet_internalGodelPresentationPoolMembershipFormula_of_hf_subset hM hHF hp hA)

/-- Equality to the full pool is already exact at+5 when the proposed output is in M.
Existence of that output is a separate+6 assertion. -/
theorem evalInSet_internalGodelPresentationPoolFormula_of_advance_five_subset
    {α M D : V} (hα : IsOrdinal α) (hω : (ω : V) ⊆ constructibleHierarchy α)
    (hM : IsTransitive M) (hBound : constructibleHierarchy (constructibleStageAdvance α 5) ⊆ M)
    (hD : D ∈ M) :
    evalInSet M ![D,constructibleHierarchy α] Empty.elim internalGodelPresentationPoolFormula ↔
      D = internalGodelPresentationPool (constructibleHierarchy α) := by
  exact evalInSet_internalGodelPresentationPoolFormula_of_hf_subset hM
    (subset_trans (cumulativeHierarchy_omega_subset_constructibleHierarchy_of_omega_subset hα hω)
      (subset_trans (constructibleHierarchy_advance_mono hα (show 0 ≤ 5 by decide)) hBound)) hD
    (hBound _ (constructibleHierarchy_advance_mono hα (show 1 ≤ 5 by decide) _ (constructibleHierarchy_mem_succ hα)))
    (subset_trans (internalGodelPresentationPool_subset_constructibleHierarchy_advance_five hα hω) hBound)

theorem existsUnique_evalInSet_internalGodelPresentationPoolFormula_of_advance_six_subset
    {α M : V} (hα : IsOrdinal α) (hω : (ω : V) ⊆ constructibleHierarchy α)
    (hM : IsTransitive M) (hBound : constructibleHierarchy (constructibleStageAdvance α 6) ⊆ M) :
    ∃! D : V, D ∈ M ∧ evalInSet M ![D,constructibleHierarchy α] Empty.elim
      internalGodelPresentationPoolFormula := by
  have hA := hBound _ (constructibleHierarchy_advance_mono hα (show 1 ≤ 6 by decide) _
    (constructibleHierarchy_mem_succ hα))
  have hPool := hBound _ (internalGodelPresentationPool_mem_constructibleHierarchy_advance_six hα hω)
  have hHF := subset_trans (cumulativeHierarchy_omega_subset_constructibleHierarchy_of_omega_subset hα hω)
    (subset_trans (constructibleHierarchy_advance_mono hα (show 0 ≤ 6 by decide)) hBound)
  exact existsUnique_evalInSet_localSetCollectionFormula internalGodelPresentationPoolMembershipFormula hM hA hPool
    (fun p hp ↦ evalInSet_internalGodelPresentationPoolMembershipFormula_of_hf_subset hM hHF hp hA)

theorem internalGodelPresentationPool_mem_constructibleHierarchy_limit
    {α δ : V} (hδ : IsLimitOrdinal δ) (hαδ : α ∈ δ) (hωα : (ω : V) ⊆ α) :
    internalGodelPresentationPool (constructibleHierarchy α) ∈ constructibleHierarchy δ := by
  have hα := hδ.1.of_mem hαδ
  exact constructibleHierarchy_subset_of_mem hδ.1 (constructibleStageAdvance_mem_limit hδ hαδ 6) _
    (internalGodelPresentationPool_mem_constructibleHierarchy_advance_six hα
      (subset_trans hωα (ordinal_subset_constructibleHierarchy hα)))

end LO.FirstOrder.SetTheory
