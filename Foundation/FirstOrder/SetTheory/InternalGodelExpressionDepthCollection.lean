module

public import Foundation.FirstOrder.SetTheory.InternalGodelExpressionDepthCertificates
public import Foundation.FirstOrder.SetTheory.InternalGodelFullOutputEqualityCollection

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A depth-table row is the actual native pair [depth,code], with some
native finite arity certifying the code's grammar. -/
def IsInternalGodelDepthTableRow (z : V) : Prop :=
  ∃ d c n : V, z = ⟨d,c⟩ₖ ∧ IsInternalGodelExpression n c ∧ d = internalGodelExpressionDepth c

instance IsInternalGodelDepthTableRow.definable :
    ℒₛₑₜ-predicate[V] IsInternalGodelDepthTableRow := by
  unfold IsInternalGodelDepthTableRow
  definability

/-- The whole genuine graph is a subset of HF; arity is not stored in
the row, and neither a global satisfaction set nor an HF universe is a parameter. -/
noncomputable def internalGodelExpressionDepthTable : V :=
  sep (cumulativeHierarchy (ω : V)) IsInternalGodelDepthTableRow
    IsInternalGodelDepthTableRow.definable

theorem internalGodelDepthTableRow_mem_cumulativeHierarchy_omega {z : V}
    (hz : IsInternalGodelDepthTableRow z) : z ∈ cumulativeHierarchy (ω : V) := by
  obtain ⟨d,c,n,rfl,hc,rfl⟩ := hz
  exact isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy
    (mem_cumulativeHierarchy_omega_of_mem_omega (internalGodelExpressionDepth_mem_omega hc))
    hc.mem_cumulativeHierarchy_omega

theorem mem_internalGodelExpressionDepthTable_iff {z : V} :
    z ∈ (internalGodelExpressionDepthTable : V) ↔ IsInternalGodelDepthTableRow z := by
  unfold internalGodelExpressionDepthTable
  rw [mem_sep_iff]
  exact ⟨And.right,fun h ↦ ⟨internalGodelDepthTableRow_mem_cumulativeHierarchy_omega h,h⟩⟩

theorem internalGodelExpressionDepthTable_row_iff {d c : V} :
    (⟨d,c⟩ₖ : V) ∈ (internalGodelExpressionDepthTable : V) ↔
      (∃ n : V, IsInternalGodelExpression n c) ∧ d = internalGodelExpressionDepth c := by
  rw [mem_internalGodelExpressionDepthTable_iff]
  constructor
  · rintro ⟨d',c',n,hPair,hc,hd⟩
    obtain ⟨rfl,rfl⟩ := kpair_iff.mp hPair
    exact ⟨⟨n,hc⟩,hd⟩
  · rintro ⟨⟨n,hc⟩,hd⟩
    exact ⟨d,c,n,rfl,hc,hd⟩

theorem internalGodelExpressionDepthTable_code_iff {n c : V}
    (hc : IsInternalGodelExpression n c) (d : V) :
    (⟨d,c⟩ₖ : V) ∈ (internalGodelExpressionDepthTable : V) ↔ d = internalGodelExpressionDepth c :=
  internalGodelExpressionDepthTable_row_iff.trans
    ⟨And.right,fun h ↦ ⟨⟨n,hc⟩,h⟩⟩

/-- Literal row recognition: first check the native pair, then the
native grammar certificate, and finally the exact native depth certificate. -/
def internalGodelExpressionDepthTableFormula : Semisentence ℒₛₑₜ 1 :=
  ∃⁰ ∃⁰ ∃⁰ (boundedKPairGraph #3 #2 #1 ⋏
    (internalGodelExpressionGrammarFormula.subst ![#0,#1] ⋏
      internalGodelExpressionDepthVerifier.subst ![#2,#1]))

/-- Exact on every raw row in M, including rows with malformed syntax.
Only transitivity and inclusion of HF are required of the local carrier. -/
theorem evalInSet_internalGodelExpressionDepthTableFormula_of_hf_subset {M z : V}
    (hM : IsTransitive M) (hHF : cumulativeHierarchy (ω : V) ⊆ M) (hz : z ∈ M) :
    evalInSet M ![z] Empty.elim internalGodelExpressionDepthTableFormula ↔
      IsInternalGodelDepthTableRow z := by
  let σG : Fin 2 → Semiterm ℒₛₑₜ Empty 4 := ![#0,#1]
  let σD : Fin 2 → Semiterm ℒₛₑₜ Empty 4 := ![#2,#1]
  have hRead (d c n : V) (hd : d ∈ M) (hc : c ∈ M) (hn : n ∈ M) :
      evalInSet M (n :> c :> d :> ![z]) Empty.elim
        (boundedKPairGraph #3 #2 #1 ⋏
          (internalGodelExpressionGrammarFormula.subst σG ⋏
            internalGodelExpressionDepthVerifier.subst σD)) ↔
      z = ⟨d,c⟩ₖ ∧ IsInternalGodelExpression n c ∧ d = internalGodelExpressionDepth c := by
    let e : Fin 4 → V := n :> c :> d :> ![z]
    have he : ∀ i, e i ∈ M :=
      Fin.cases hn (Fin.cases hc (Fin.cases hd (Fin.cases hz (fun i ↦ Fin.elim0 i))))
    have hPair := (boundedKPairGraph_membershipBounded
      (#3 : Semiterm ℒₛₑₜ Empty 4) #2 #1).evalInSet_iff
        (fun a ha b hb ↦ hM.transitive a ha b hb) e Empty.elim he (fun i ↦ nomatch i)
    have hPairExact := hPair.trans (eval_boundedKPairGraph_iff #3 #2 #1 e Empty.elim)
    have hEnvG : (fun i ↦ (σG i).valm V e Empty.elim) = ![n,c] := by
      funext i
      fin_cases i <;> rfl
    have hEnvD : (fun i ↦ (σD i).valm V e Empty.elim) = ![d,c] := by
      funext i
      fin_cases i <;> rfl
    have hG := evalInSet_closed_subst M internalGodelExpressionGrammarFormula σG e he
    have hD := evalInSet_closed_subst M internalGodelExpressionDepthVerifier σD e he
    rw [hEnvG] at hG
    rw [hEnvD] at hD
    have hGE := hG.trans (evalInSet_internalGodelExpressionGrammarFormula_of_hf_subset hM hHF
      ![n,c] (Fin.cases hn (Fin.cases hc (fun i ↦ Fin.elim0 i))))
    have hPrefix :
        evalInSet M e Empty.elim
          (boundedKPairGraph #3 #2 #1 ⋏
            (internalGodelExpressionGrammarFormula.subst σG ⋏
              internalGodelExpressionDepthVerifier.subst σD)) ↔
        z = ⟨d,c⟩ₖ ∧ IsInternalGodelExpression n c ∧
          evalInSet M ![d,c] Empty.elim internalGodelExpressionDepthVerifier := by
      simp only [evalInSet_and_iff,hPairExact,hGE,hD]
      rfl
    rw [hPrefix]
    exact and_congr_right (fun _hPair ↦ and_congr_right (fun hCode ↦
      evalInSet_internalGodelExpressionDepthVerifier_of_hf_subset hM hHF ![d,c]
        (Fin.cases hd (Fin.cases hc (fun i ↦ Fin.elim0 i))) hCode))
  simp only [internalGodelExpressionDepthTableFormula,evalInSet_exs_iff]
  constructor
  · rintro ⟨d,hd,c,hc,n,hn,h⟩
    obtain ⟨hPair,hCode,hDepth⟩ := (hRead d c n hd hc hn).mp h
    exact ⟨d,c,n,hPair,hCode,hDepth⟩
  · rintro ⟨d,c,n,hPair,hCode,hDepth⟩
    have hParts : d ∈ M ∧ c ∈ M :=
      kpair_components_mem_of_mem_transitive (U := fun x : V ↦ x ∈ M)
        (fun a ha b hb ↦ hM.transitive a ha b hb) (hPair ▸ hz)
    have hn : n ∈ M := hHF _ (mem_cumulativeHierarchy_omega_of_mem_omega hCode.arity_mem_omega)
    exact ⟨d,hParts.1,c,hParts.2,n,hn,
      (hRead d c n hParts.1 hParts.2 hn).mpr ⟨hPair,hCode,hDepth⟩⟩

/-- One actual Def step collects the whole HF graph over L_alpha.
There are no set parameters, so no successor is spent admitting HF,
a truth graph, or a tuple of codes as a parameter. -/
theorem internalGodelExpressionDepthTable_mem_constructibleHierarchy_succ {α : V}
    (hα : IsOrdinal α) (hω : (ω : V) ⊆ constructibleHierarchy α) :
    (internalGodelExpressionDepthTable : V) ∈ constructibleHierarchy (succ α) := by
  have hHF := cumulativeHierarchy_omega_subset_constructibleHierarchy_of_omega_subset hα hω
  rw [constructibleHierarchy_succ hα]
  apply mem_definablePowerSet_of_evalInSet internalGodelExpressionDepthTableFormula
    (Fin.elim0 : Fin 0 → V)
  · intro i
    exact Fin.elim0 i
  · intro z hz
    exact hHF _ (internalGodelDepthTableRow_mem_cumulativeHierarchy_omega
      (mem_internalGodelExpressionDepthTable_iff.mp hz))
  · intro z hz
    exact mem_internalGodelExpressionDepthTable_iff.trans
      (evalInSet_internalGodelExpressionDepthTableFormula_of_hf_subset
        (constructibleHierarchy_isTransitive hα) hHF hz).symm

end LO.FirstOrder.SetTheory
