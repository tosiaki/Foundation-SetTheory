module

public import Foundation.FirstOrder.SetTheory.InternalGodelIndependentEqualityLocal
public import Foundation.FirstOrder.SetTheory.InternalGodelIndependentEqualityRelation
public import Foundation.FirstOrder.SetTheory.LocalSetCollection
import Mathlib.Tactic.FinCases

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- Row predicate on [z,A]. The two presentations are decoded and
guarded separately before their independently parameterized comparison. -/
def internalGodelIndependentEqualityQueryFormula : Semisentence ℒₛₑₜ 2 :=
  ∃⁰ ∃⁰ ∃⁰ ∃⁰ ∃⁰ ∃⁰ ∃⁰ ∃⁰
    (boundedKPairGraph #8 #7 #6 ⋏
      (internalGodelPresentationFormula.subst ![#7,#9,#5,#4,#3] ⋏
        (internalGodelPresentationFormula.subst ![#6,#9,#2,#1,#0] ⋏
          internalGodelIndependentEqualityFormula.subst ![#9,#5,#4,#3,#2,#1,#0])))

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Exact local membership for arbitrary rows, including malformed
pairs, invalid native expressions, and wrong assignment graphs. -/
theorem evalInSet_internalGodelIndependentEqualityQueryFormula_of_advance_eight_subset
    {α M z : V} (hα : IsOrdinal α) (hω : (ω : V) ⊆ constructibleHierarchy α)
    (hM : IsTransitive M)
    (hBound : constructibleHierarchy (constructibleStageAdvance α 8) ⊆ M)
    (hz : z ∈ M) :
    evalInSet M ![z,constructibleHierarchy α] Empty.elim
      internalGodelIndependentEqualityQueryFormula ↔
      z ∈ internalGodelIndependentEqualityQueries (constructibleHierarchy α) := by
  let A := constructibleHierarchy α
  have hUp {k : ℕ} (hk : k ≤ 8) :
      constructibleHierarchy (constructibleStageAdvance α k) ⊆ M :=
    subset_trans (constructibleHierarchy_advance_mono hα hk) hBound
  have hAM : A ∈ M := hUp (show 1 ≤ 8 by decide) _ (constructibleHierarchy_mem_succ hα)
  have hHF : cumulativeHierarchy (ω : V) ⊆ M :=
    subset_trans (cumulativeHierarchy_omega_subset_constructibleHierarchy_of_omega_subset hα hω)
      (hUp (show 0 ≤ 8 by decide))
  let σL : Fin 5 → Semiterm ℒₛₑₜ Empty 10 := ![#7,#9,#5,#4,#3]
  let σR : Fin 5 → Semiterm ℒₛₑₜ Empty 10 := ![#6,#9,#2,#1,#0]
  let σE : Fin 7 → Semiterm ℒₛₑₜ Empty 10 := ![#9,#5,#4,#3,#2,#1,#0]
  have hAt (p q n c v m d w : V)
      (hp : p ∈ M) (hq : q ∈ M) (hn : n ∈ M) (hc : c ∈ M) (hv : v ∈ M)
      (hm : m ∈ M) (hd : d ∈ M) (hw : w ∈ M) :
      evalInSet M (w :> d :> m :> v :> c :> n :> q :> p :> ![z,A]) Empty.elim
        (boundedKPairGraph #8 #7 #6 ⋏ (internalGodelPresentationFormula.subst σL ⋏
          (internalGodelPresentationFormula.subst σR ⋏ internalGodelIndependentEqualityFormula.subst σE))) ↔
        z = ⟨p,q⟩ₖ ∧
          (p = internalGodelPresentationCode n c v ∧ IsInternalGodelExpression (succ n) c ∧
            IsInternalAssignment A n v) ∧
          (q = internalGodelPresentationCode m d w ∧ IsInternalGodelExpression (succ m) d ∧
            IsInternalAssignment A m w) ∧
          internalGodelEval (internalGodelInputAssignment A n v) c =
            internalGodelEval (internalGodelInputAssignment A m w) d := by
    let e : Fin 10 → V := w :> d :> m :> v :> c :> n :> q :> p :> ![z,A]
    have he : ∀ i, e i ∈ M := Fin.cases hw (Fin.cases hd (Fin.cases hm (Fin.cases hv
      (Fin.cases hc (Fin.cases hn (Fin.cases hq (Fin.cases hp (Fin.cases hz
        (Fin.cases hAM (fun i ↦ Fin.elim0 i))))))))))
    have hPair : evalInSet M e Empty.elim (boundedKPairGraph #8 #7 #6) ↔ z = ⟨p,q⟩ₖ :=
      ((boundedKPairGraph_membershipBounded (#8 : Semiterm ℒₛₑₜ Empty 10) #7 #6).evalInSet_iff
        (fun a ha b hb ↦ hM.transitive a ha b hb) e Empty.elim he (fun i ↦ nomatch i)).trans
        (eval_boundedKPairGraph_iff _ _ _ e Empty.elim)
    have hl : (fun i ↦ (σL i).valm V e Empty.elim) = ![p,A,n,c,v] := by
      funext i
      fin_cases i <;> rfl
    have hr : (fun i ↦ (σR i).valm V e Empty.elim) = ![q,A,m,d,w] := by
      funext i
      fin_cases i <;> rfl
    have hqE : (fun i ↦ (σE i).valm V e Empty.elim) = ![A,n,c,v,m,d,w] := by
      funext i
      fin_cases i <;> rfl
    have hL := evalInSet_closed_subst M internalGodelPresentationFormula σL e he
    have hR := evalInSet_closed_subst M internalGodelPresentationFormula σR e he
    have hE := evalInSet_closed_subst M internalGodelIndependentEqualityFormula σE e he
    rw [hl] at hL
    rw [hr] at hR
    rw [hqE] at hE
    have hLeft := hL.trans (evalInSet_internalGodelPresentationFormula_of_hf_subset hM hHF hp hAM hn hc hv)
    have hRight := hR.trans (evalInSet_internalGodelPresentationFormula_of_hf_subset hM hHF hq hAM hm hd hw)
    change evalInSet M e Empty.elim _ ↔ _
    rw [evalInSet_and_iff,hPair]
    apply and_congr_right
    intro _
    rw [evalInSet_and_iff,hLeft]
    apply and_congr_right
    rintro ⟨_,hcT,hvT⟩
    rw [evalInSet_and_iff,hRight]
    apply and_congr_right
    rintro ⟨_,hdT,hwT⟩
    exact hE.trans (evalInSet_internalGodelIndependentEqualityFormula_of_advance_eight_subset
      hα hω hM hBound hcT hvT hdT hwT)
  simp only [internalGodelIndependentEqualityQueryFormula,evalInSet_exs_iff]
  rw [mem_internalGodelIndependentEqualityQueries_iff]
  change _ ↔ ∃ p q B : V, z = ⟨p,q⟩ₖ ∧
    IsInternalGodelPresentationOf A p B ∧ IsInternalGodelPresentationOf A q B
  constructor
  · rintro ⟨p,hp,q,hq,n,hn,c,hc,v,hv,m,hm,d,hd,w,hw,h⟩
    obtain ⟨hPair,⟨hpC,hcT,hvT⟩,⟨hqC,hdT,hwT⟩,hEq⟩ :=
      (hAt p q n c v m d w hp hq hn hc hv hm hd hw).mp h
    exact ⟨p,q,_,hPair,⟨n,c,v,hpC,hcT,hvT,rfl⟩,⟨m,d,w,hqC,hdT,hwT,hEq⟩⟩
  · rintro ⟨p,q,B,hPair,⟨n,c,v,rfl,hc,hv,hLeft⟩,⟨m,d,w,rfl,hd,hw,hRight⟩⟩
    have hpM := hUp (show 5 ≤ 8 by decide) _
      (internalGodelPresentationCode_mem_constructibleHierarchy_advance_five hα hω hc hv)
    have hqM := hUp (show 5 ≤ 8 by decide) _
      (internalGodelPresentationCode_mem_constructibleHierarchy_advance_five hα hω hd hw)
    have hnM := hHF _ (mem_cumulativeHierarchy_omega_of_mem_omega hv.1)
    have hmM := hHF _ (mem_cumulativeHierarchy_omega_of_mem_omega hw.1)
    have hcM := hHF _ (internalGodelExpression_mem_cumulativeHierarchy_omega hc)
    have hdM := hHF _ (internalGodelExpression_mem_cumulativeHierarchy_omega hd)
    have hvM := hUp (show 3 ≤ 8 by decide) _ (hv.mem_constructibleHierarchy_advance_three hα hω (subset_refl A))
    have hwM := hUp (show 3 ≤ 8 by decide) _ (hw.mem_constructibleHierarchy_advance_three hα hω (subset_refl A))
    exact ⟨_,hpM,_,hqM,n,hnM,c,hcM,v,hvM,m,hmM,d,hdM,w,hwM,
      (hAt _ _ n c v m d w hpM hqM hnM hcM hvM hmM hdM hwM).mpr
        ⟨hPair,⟨rfl,hc,hv⟩,⟨rfl,hd,hw⟩,hLeft.symm.trans hRight⟩⟩

/-- All independent full-output comparisons form an actual set at
advance nine. Native row encoding uses only advance seven. -/
theorem internalGodelIndependentEqualityQueries_mem_constructibleHierarchy_advance_nine
    {α : V} (hα : IsOrdinal α) (hω : (ω : V) ⊆ constructibleHierarchy α) :
    internalGodelIndependentEqualityQueries (constructibleHierarchy α) ∈
      constructibleHierarchy (constructibleStageAdvance α 9) := by
  change _ ∈ constructibleHierarchy (succ (constructibleStageAdvance α 8))
  rw [constructibleHierarchy_succ (constructibleStageAdvance_isOrdinal hα 8)]
  apply mem_definablePowerSet_of_evalInSet internalGodelIndependentEqualityQueryFormula
    ![constructibleHierarchy α]
  · intro i
    fin_cases i
    exact constructibleHierarchy_advance_mono hα (show 1 ≤ 8 by decide) _ (constructibleHierarchy_mem_succ hα)
  · exact subset_trans (internalGodelIndependentEqualityQueries_subset_constructibleHierarchy_advance_seven hα hω)
      (constructibleHierarchy_advance_mono hα (show 7 ≤ 8 by decide))
  · intro z hz
    exact (evalInSet_internalGodelIndependentEqualityQueryFormula_of_advance_eight_subset hα hω
      (constructibleHierarchy_isTransitive (constructibleStageAdvance_isOrdinal hα 8))
      (subset_refl _) hz).symm

/-- The local graph of the entire comparison relation has a unique
output once that relation is a member of the ambient carrier. -/
def internalGodelIndependentEqualityQueriesFormula : Semisentence ℒₛₑₜ 2 :=
  localSetCollectionFormula internalGodelIndependentEqualityQueryFormula

theorem existsUnique_evalInSet_internalGodelIndependentEqualityQueriesFormula_of_advance_nine_subset
    {α M : V} (hα : IsOrdinal α) (hω : (ω : V) ⊆ constructibleHierarchy α)
    (hM : IsTransitive M)
    (hBound : constructibleHierarchy (constructibleStageAdvance α 9) ⊆ M) :
    ∃! D : V, D ∈ M ∧ evalInSet M ![D,constructibleHierarchy α] Empty.elim
      internalGodelIndependentEqualityQueriesFormula := by
  have hA := hBound _ (constructibleHierarchy_advance_mono hα (show 1 ≤ 9 by decide) _
    (constructibleHierarchy_mem_succ hα))
  have hD := hBound _ (internalGodelIndependentEqualityQueries_mem_constructibleHierarchy_advance_nine hα hω)
  have hEight := subset_trans (constructibleHierarchy_advance_mono hα (show 8 ≤ 9 by decide)) hBound
  exact existsUnique_evalInSet_localSetCollectionFormula internalGodelIndependentEqualityQueryFormula hM hA hD
    (fun z hz ↦ evalInSet_internalGodelIndependentEqualityQueryFormula_of_advance_eight_subset
      hα hω hM hEight hz)

theorem internalGodelIndependentEqualityQueries_mem_constructibleHierarchy_limit
    {α δ : V} (hδ : IsLimitOrdinal δ) (hαδ : α ∈ δ) (hωα : (ω : V) ⊆ α) :
    internalGodelIndependentEqualityQueries (constructibleHierarchy α) ∈ constructibleHierarchy δ := by
  have hα := hδ.1.of_mem hαδ
  exact constructibleHierarchy_subset_of_mem hδ.1 (constructibleStageAdvance_mem_limit hδ hαδ 9) _
    (internalGodelIndependentEqualityQueries_mem_constructibleHierarchy_advance_nine hα
      (subset_trans hωα (ordinal_subset_constructibleHierarchy hα)))

end LO.FirstOrder.SetTheory
