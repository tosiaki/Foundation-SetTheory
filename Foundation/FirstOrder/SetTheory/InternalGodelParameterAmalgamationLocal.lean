module

public import Foundation.FirstOrder.SetTheory.InternalGodelParameterAmalgamation
public import Foundation.FirstOrder.SetTheory.AssignmentPrependBounded
public import Foundation.FirstOrder.SetTheory.NativeFiniteDefinability
public import Foundation.FirstOrder.SetTheory.InternalSetHFFunctionBounds
public import Foundation.FirstOrder.SetTheory.NativeAssignmentTruthFamilies
import Mathlib.Tactic.FinCases

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- Check a reindexing of two supplied assignment graphs, including coordinate zero.
All value witnesses are bounded by the actual common assignment carrier. -/
def boundedGodelAssignmentReindex {ξ : Type*} {j : ℕ}
    (f g ρ D E B : Semiterm ℒₛₑₜ ξ j) : Semiformula ℒₛₑₜ ξ j :=
  boundedFunctionGraph ρ D E ⋏
    membershipBall D (membershipBex (Rew.bShift E)
      (membershipBex (Rew.bShift (Rew.bShift B))
        (boundedPairMemGraph (Rew.bShift (Rew.bShift (Rew.bShift ρ))) #2 #1 ⋏
          (boundedValueGraph #0 (Rew.bShift (Rew.bShift (Rew.bShift f))) #2 ⋏
            boundedValueGraph #0 (Rew.bShift (Rew.bShift (Rew.bShift g))) #1))))

theorem boundedGodelAssignmentReindex_membershipBounded {ξ : Type*} {j : ℕ}
    (f g ρ D E B : Semiterm ℒₛₑₜ ξ j) :
    IsMembershipBounded (boundedGodelAssignmentReindex f g ρ D E B) :=
  .and (boundedFunctionGraph_membershipBounded _ _ _)
    (.ball _ (.bex _ (.bex _ (.and (boundedPairMemGraph_membershipBounded _ _ _)
      (.and (boundedValueGraph_membershipBounded _ _ _) (boundedValueGraph_membershipBounded _ _ _))))))

/-- Seven auxiliaries N,M,K,B,gv,gw,gu precede the original arguments
A,n,m,v,w,k,u,rho,chi. Their reversed order occupies coordinates zero through six. -/
def boundedInternalGodelParameterAmalgamationWitness : Semisentence ℒₛₑₜ 16 :=
  boundedNaturalGraph #8 ⋏ (boundedNaturalGraph #9 ⋏ (boundedNaturalGraph #12 ⋏
  (boundedFunctionGraph #10 #8 #7 ⋏ (boundedFunctionGraph #11 #9 #7 ⋏
  (boundedFunctionGraph #13 #12 #7 ⋏ (boundedInsertGraph #3 #7 #7 ⋏
  ((boundedAssignmentPrependWitness.subst ![#2,#3,#8,#7,#10,#6]) ⋏
  ((boundedAssignmentPrependWitness.subst ![#1,#3,#9,#7,#11,#5]) ⋏
  ((boundedAssignmentPrependWitness.subst ![#0,#3,#12,#7,#13,#4]) ⋏
  (boundedGodelAssignmentReindex #2 #0 #14 #6 #4 #3 ⋏
    boundedGodelAssignmentReindex #1 #0 #15 #5 #4 #3))))))))))

theorem boundedInternalGodelParameterAmalgamationWitness_membershipBounded :
    IsMembershipBounded boundedInternalGodelParameterAmalgamationWitness :=
  .and (boundedNaturalGraph_membershipBounded _) (.and (boundedNaturalGraph_membershipBounded _)
    (.and (boundedNaturalGraph_membershipBounded _) (.and (boundedFunctionGraph_membershipBounded _ _ _)
      (.and (boundedFunctionGraph_membershipBounded _ _ _) (.and (boundedFunctionGraph_membershipBounded _ _ _)
        (.and (boundedInsertGraph_membershipBounded _ _ _)
          (.and (boundedAssignmentPrependWitness_membershipBounded.subst _)
            (.and (boundedAssignmentPrependWitness_membershipBounded.subst _)
              (.and (boundedAssignmentPrependWitness_membershipBounded.subst _)
                (.and (boundedGodelAssignmentReindex_membershipBounded _ _ _ _ _ _)
                  (boundedGodelAssignmentReindex_membershipBounded _ _ _ _ _ _)))))))))))

def internalGodelParameterAmalgamationFormula : Semisentence ℒₛₑₜ 9 :=
  ∃⁰ ∃⁰ ∃⁰ ∃⁰ ∃⁰ ∃⁰ ∃⁰ boundedInternalGodelParameterAmalgamationWitness

theorem internalGodelParameterAmalgamationFormula_sigmaOne :
    IsLevyFormula 𝚺 1 internalGodelParameterAmalgamationFormula :=
  (IsLevyFormula.of_bounded 𝚷 boundedInternalGodelParameterAmalgamationWitness_membershipBounded).sigma.exs.exs.exs.exs.exs.exs

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

theorem eval_boundedGodelAssignmentReindex_iff {ξ : Type*} {j : ℕ}
    (f g ρ D E B : Semiterm ℒₛₑₜ ξ j) (e : Fin j → V) (ε : ξ → V)
    (hf : f.valm V e ε ∈ B.valm V e ε ^ D.valm V e ε)
    (_hg : g.valm V e ε ∈ B.valm V e ε ^ E.valm V e ε) :
    Semiformula.Evalm V e ε (boundedGodelAssignmentReindex f g ρ D E B) ↔
      ρ.valm V e ε ∈ E.valm V e ε ^ D.valm V e ε ∧
        ∀ i ∈ D.valm V e ε,
          (g.valm V e ε) ‘ ((ρ.valm V e ε) ‘ i) = (f.valm V e ε) ‘ i := by
  have hEval : Semiformula.Evalm V e ε (boundedGodelAssignmentReindex f g ρ D E B) ↔
      ρ.valm V e ε ∈ E.valm V e ε ^ D.valm V e ε ∧
        ∀ i ∈ D.valm V e ε, ∃ a ∈ E.valm V e ε, ∃ b ∈ B.valm V e ε,
          ⟨i,a⟩ₖ ∈ ρ.valm V e ε ∧ b = (f.valm V e ε) ‘ i ∧ b = (g.valm V e ε) ‘ a := by
    simp only [boundedGodelAssignmentReindex,LogicalConnective.HomClass.map_and,
      LogicalConnective.Prop.and_eq,eval_boundedFunctionGraph_iff,eval_membershipBall,
      eval_membershipBex,eval_boundedPairMemGraph_iff,eval_boundedValueGraph_iff,Semiterm.val_bShift,
      Semiterm.val_bvar,Matrix.cons_val]
  rw [hEval]
  constructor
  · rintro ⟨hρ,h⟩
    refine ⟨hρ,fun i hi ↦ ?_⟩
    obtain ⟨a,_ha,b,_hb,hia,hf',hg'⟩ := h i hi
    rw [value_eq_of_kpair_mem hρ hia]
    exact hg'.symm.trans hf'
  · rintro ⟨hρ,h⟩
    refine ⟨hρ,fun i hi ↦ ⟨(ρ.valm V e ε) ‘ i,
      range_subset_of_mem_function hρ _ (value_mem_range hρ hi),
      (f.valm V e ε) ‘ i,range_subset_of_mem_function hf _ (value_mem_range hf hi),
      ?_,rfl,(h i hi).symm⟩⟩
    letI := IsFunction.of_mem hρ
    exact (IsFunction.value_eq_iff_kpair_mem (by simpa only [domain_eq_of_mem_function hρ] using hi)).mp rfl

/-- The same data as native input amalgamation, retaining both original assignment guards. -/
def IsInternalGodelParameterAmalgamation (A n m v w k u ρ χ : V) : Prop :=
  IsInternalAssignment A n v ∧ IsInternalAssignment A m w ∧ IsInternalAssignment A k u ∧
    ρ ∈ (succ k) ^ (succ n) ∧ χ ∈ (succ k) ^ (succ m) ∧
      (∀ i ∈ succ n, (internalGodelInputAssignment A k u) ‘ (ρ ‘ i) =
        (internalGodelInputAssignment A n v) ‘ i) ∧
      (∀ i ∈ succ m, (internalGodelInputAssignment A k u) ‘ (χ ‘ i) =
        (internalGodelInputAssignment A m w) ‘ i)

private theorem amalgamation_carrier_eq (A : V) : insert A A = A ∪ ({A} : V) := by
  ext x
  simp only [mem_insert,mem_union_iff,mem_singleton_iff,or_comm]

private theorem amalgamation_witness_eval (e : Fin 16 → V) :
    V ⊧/e boundedInternalGodelParameterAmalgamationWitness ↔
      e 6 = succ (e 8) ∧ e 5 = succ (e 9) ∧ e 4 = succ (e 12) ∧
        e 3 = insert (e 7) (e 7) ∧
        e 2 = internalGodelInputAssignment (e 7) (e 8) (e 10) ∧
        e 1 = internalGodelInputAssignment (e 7) (e 9) (e 11) ∧
        e 0 = internalGodelInputAssignment (e 7) (e 12) (e 13) ∧
        IsInternalGodelParameterAmalgamation (e 7) (e 8) (e 9) (e 10) (e 11) (e 12) (e 13) (e 14) (e 15) := by
  have hBase : V ⊧/e boundedInternalGodelParameterAmalgamationWitness ↔
      e 8 ∈ (ω : V) ∧ e 9 ∈ (ω : V) ∧ e 12 ∈ (ω : V) ∧
      e 10 ∈ (e 7) ^ (e 8) ∧ e 11 ∈ (e 7) ^ (e 9) ∧ e 13 ∈ (e 7) ^ (e 12) ∧
      e 3 = insert (e 7) (e 7) ∧
      (e 6 = succ (e 8) ∧ e 2 = assignmentPrepend (e 3) (e 8) (e 7) (e 10)) ∧
      (e 5 = succ (e 9) ∧ e 1 = assignmentPrepend (e 3) (e 9) (e 7) (e 11)) ∧
      (e 4 = succ (e 12) ∧ e 0 = assignmentPrepend (e 3) (e 12) (e 7) (e 13)) ∧
      (V ⊧/e (boundedGodelAssignmentReindex #2 #0 #14 #6 #4 #3)) ∧
      (V ⊧/e (boundedGodelAssignmentReindex #1 #0 #15 #5 #4 #3)) := by
    simp only [boundedInternalGodelParameterAmalgamationWitness,LogicalConnective.HomClass.map_and,
      LogicalConnective.Prop.and_eq,eval_boundedNaturalGraph_iff,eval_boundedFunctionGraph_iff,
      eval_boundedInsertGraph_iff,Semiformula.eval_substs,eval_boundedAssignmentPrependWitness_iff,
      Semiterm.val_bvar,Matrix.cons_val]
  rw [hBase]
  constructor
  · rintro ⟨hn,hm,hk,hv,hw,hu,hB,⟨hN,hv'⟩,⟨hM,hw'⟩,⟨hK,hu'⟩,hρ,hχ⟩
    have hvA : IsInternalAssignment (e 7) (e 8) (e 10) := ⟨hn,hv⟩
    have hwA : IsInternalAssignment (e 7) (e 9) (e 11) := ⟨hm,hw⟩
    have huA : IsInternalAssignment (e 7) (e 12) (e 13) := ⟨hk,hu⟩
    have hvEq : e 2 = internalGodelInputAssignment (e 7) (e 8) (e 10) := by
      simpa only [internalGodelInputAssignment,hB,amalgamation_carrier_eq] using hv'
    have hwEq : e 1 = internalGodelInputAssignment (e 7) (e 9) (e 11) := by
      simpa only [internalGodelInputAssignment,hB,amalgamation_carrier_eq] using hw'
    have huEq : e 0 = internalGodelInputAssignment (e 7) (e 12) (e 13) := by
      simpa only [internalGodelInputAssignment,hB,amalgamation_carrier_eq] using hu'
    have hvF : e 2 ∈ (e 3) ^ (e 6) := by
      simpa only [hvEq,hB,hN,amalgamation_carrier_eq] using (internalGodelInputAssignment_valid hvA).2
    have hwF : e 1 ∈ (e 3) ^ (e 5) := by
      simpa only [hwEq,hB,hM,amalgamation_carrier_eq] using (internalGodelInputAssignment_valid hwA).2
    have huF : e 0 ∈ (e 3) ^ (e 4) := by
      simpa only [huEq,hB,hK,amalgamation_carrier_eq] using (internalGodelInputAssignment_valid huA).2
    have hρ' := (eval_boundedGodelAssignmentReindex_iff #2 #0 #14 #6 #4 #3 e Empty.elim hvF huF).mp hρ
    have hχ' := (eval_boundedGodelAssignmentReindex_iff #1 #0 #15 #5 #4 #3 e Empty.elim hwF huF).mp hχ
    refine ⟨hN,hM,hK,hB,hvEq,hwEq,huEq,hvA,hwA,huA,?_,?_,?_,?_⟩
    · simpa only [Semiterm.val_bvar,hN,hK] using hρ'.1
    · simpa only [Semiterm.val_bvar,hM,hK] using hχ'.1
    · simpa only [Semiterm.val_bvar,hN,hvEq,huEq] using hρ'.2
    · simpa only [Semiterm.val_bvar,hM,hwEq,huEq] using hχ'.2
  · rintro ⟨hN,hM,hK,hB,hvEq,hwEq,huEq,hvA,hwA,huA,hρ,hχ,hρV,hχV⟩
    have hvF : e 2 ∈ (e 3) ^ (e 6) := by
      simpa only [hvEq,hB,hN,amalgamation_carrier_eq] using (internalGodelInputAssignment_valid hvA).2
    have hwF : e 1 ∈ (e 3) ^ (e 5) := by
      simpa only [hwEq,hB,hM,amalgamation_carrier_eq] using (internalGodelInputAssignment_valid hwA).2
    have huF : e 0 ∈ (e 3) ^ (e 4) := by
      simpa only [huEq,hB,hK,amalgamation_carrier_eq] using (internalGodelInputAssignment_valid huA).2
    refine ⟨hvA.1,hwA.1,huA.1,hvA.2,hwA.2,huA.2,hB,
      ⟨hN,?_⟩,⟨hM,?_⟩,⟨hK,?_⟩,?_,?_⟩
    · simpa only [internalGodelInputAssignment,hB,amalgamation_carrier_eq] using hvEq
    · simpa only [internalGodelInputAssignment,hB,amalgamation_carrier_eq] using hwEq
    · simpa only [internalGodelInputAssignment,hB,amalgamation_carrier_eq] using huEq
    · apply (eval_boundedGodelAssignmentReindex_iff #2 #0 #14 #6 #4 #3 e Empty.elim hvF huF).mpr
      simpa only [Semiterm.val_bvar,hN,hK,hvEq,huEq] using And.intro hρ hρV
    · apply (eval_boundedGodelAssignmentReindex_iff #1 #0 #15 #5 #4 #3 e Empty.elim hwF huF).mpr
      simpa only [Semiterm.val_bvar,hM,hK,hwEq,huEq] using And.intro hχ hχV

/-- Local exactness uses only transitivity and containment of the actual seven witnesses. -/
theorem evalInSet_internalGodelParameterAmalgamationFormula_of_witnesses
    {M A n m v w k u ρ χ : V} (hM : IsTransitive M)
    (he : ∀ i, (![A,n,m,v,w,k,u,ρ,χ] : Fin 9 → V) i ∈ M)
    (hW : ∀ i, (![succ n,succ m,succ k,insert A A,
      internalGodelInputAssignment A n v,internalGodelInputAssignment A m w,
      internalGodelInputAssignment A k u] : Fin 7 → V) i ∈ M) :
    evalInSet M ![A,n,m,v,w,k,u,ρ,χ] Empty.elim internalGodelParameterAmalgamationFormula ↔
      IsInternalGodelParameterAmalgamation A n m v w k u ρ χ := by
  have hLeaf (N P K B f g h : V) (hN : N ∈ M) (hP : P ∈ M) (hK : K ∈ M)
      (hB : B ∈ M) (hf : f ∈ M) (hg : g ∈ M) (hh : h ∈ M) :
      evalInSet M (h :> g :> f :> B :> K :> P :> N :> ![A,n,m,v,w,k,u,ρ,χ]) Empty.elim
        boundedInternalGodelParameterAmalgamationWitness ↔
      N = succ n ∧ P = succ m ∧ K = succ k ∧ B = insert A A ∧
        f = internalGodelInputAssignment A n v ∧ g = internalGodelInputAssignment A m w ∧
        h = internalGodelInputAssignment A k u ∧ IsInternalGodelParameterAmalgamation A n m v w k u ρ χ := by
    let e : Fin 16 → V := h :> g :> f :> B :> K :> P :> N :> ![A,n,m,v,w,k,u,ρ,χ]
    have hArgs : ∀ i, e i ∈ M := Fin.cases hh (Fin.cases hg (Fin.cases hf
      (Fin.cases hB (Fin.cases hK (Fin.cases hP (Fin.cases hN he))))))
    exact (boundedInternalGodelParameterAmalgamationWitness_membershipBounded.evalInSet_iff
      (fun a ha b hb ↦ hM.transitive a ha b hb) e Empty.elim hArgs (fun i ↦ nomatch i)).trans
      (amalgamation_witness_eval e)
  simp only [internalGodelParameterAmalgamationFormula,evalInSet_exs_iff]
  constructor
  · rintro ⟨N,hN,P,hP,K,hK,B,hB,f,hf,g,hg,h,hh,hEval⟩
    exact ((hLeaf N P K B f g h hN hP hK hB hf hg hh).mp hEval).2.2.2.2.2.2.2
  · intro h
    exact ⟨succ n,hW 0,succ m,hW 1,succ k,hW 2,insert A A,hW 3,
      internalGodelInputAssignment A n v,hW 4,internalGodelInputAssignment A m w,hW 5,
      internalGodelInputAssignment A k u,hW 6,
      (hLeaf _ _ _ _ _ _ _ (hW 0) (hW 1) (hW 2) (hW 3) (hW 4) (hW 5) (hW 6)).mpr
        ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,h⟩⟩

variable [V ⊧ₘ* 𝗭𝗙]

private theorem amalgamation_map_hf {n k ρ : V} (hn : n ∈ (ω : V))
    (hk : k ∈ (ω : V)) (hρ : ρ ∈ k ^ n) : ρ ∈ cumulativeHierarchy (ω : V) := by
  apply (IsFunction.of_mem hρ).mem_cumulativeHierarchy_of_finite_domain isLimitOrdinal_omega
    (by rw [domain_eq_of_mem_function hρ]; exact mem_cumulativeHierarchy_omega_of_mem_omega hn)
    (by rw [domain_eq_of_mem_function hρ]; exact IsFinite.of_mem_ω hn)
  intro i hi
  have hin : i ∈ n := by simpa only [domain_eq_of_mem_function hρ] using hi
  exact mem_cumulativeHierarchy_omega_of_mem_omega
    (IsOrdinal.ω.transitive _ hk _ (range_subset_of_mem_function hρ _ (value_mem_range hρ hin)))

private theorem amalgamation_witnesses_mem {α n m v w k u ρ χ : V}
    (hα : IsOrdinal α) (hω : (ω : V) ⊆ constructibleHierarchy α)
    (h : IsInternalGodelParameterAmalgamation (constructibleHierarchy α) n m v w k u ρ χ) :
    ∀ i, (![succ n,succ m,succ k,insert (constructibleHierarchy α) (constructibleHierarchy α),
      internalGodelInputAssignment (constructibleHierarchy α) n v,
      internalGodelInputAssignment (constructibleHierarchy α) m w,
      internalGodelInputAssignment (constructibleHierarchy α) k u] : Fin 7 → V) i ∈
        constructibleHierarchy (constructibleStageAdvance α 4) := by
  let A := constructibleHierarchy α
  have hA : A ∈ constructibleHierarchy (succ α) := constructibleHierarchy_mem_succ hα
  have hSub : A ∪ ({A} : V) ⊆ constructibleHierarchy (succ α) := by
    intro x hx
    rcases mem_union_iff.mp hx with hx | hx
    · exact constructibleHierarchy_advance_mono hα (show 0 ≤ 1 by decide) x hx
    · exact (mem_singleton_iff.mp hx) ▸ hA
  have hB : insert A A ∈ constructibleHierarchy (succ (succ α)) := by
    rw [constructibleHierarchy_succ hα.succ]
    apply mem_definablePowerSet_of_evalInSet (Semiformula.rel Language.Set.Rel.mem ![#0,#1] ⋎
      Semiformula.rel Language.Set.Rel.eq ![#0,#1]) ![A]
    · intro i; fin_cases i; exact hA
    · exact (amalgamation_carrier_eq A).symm ▸ hSub
    · intro x hx
      rw [evalInSet_or_iff,evalInSet_rel_iff,evalInSet_rel_iff]
      change x ∈ insert A A ↔ (x ∈ A ∨ x = A)
      rw [mem_insert]
      exact or_comm
  have hω' : (ω : V) ⊆ constructibleHierarchy (succ α) :=
    subset_trans hω (constructibleHierarchy_advance_mono hα (show 0 ≤ 1 by decide))
  have hInput {q f : V} (hf : IsInternalAssignment A q f) :
      internalGodelInputAssignment A q f ∈ constructibleHierarchy (constructibleStageAdvance α 4) := by
    simpa only [constructibleStageAdvance] using
      (internalGodelInputAssignment_valid hf).mem_constructibleHierarchy_advance_three hα.succ hω' hSub
  have hNat {q : V} (hq : q ∈ (ω : V)) : succ q ∈
      constructibleHierarchy (constructibleStageAdvance α 4) :=
    constructibleHierarchy_advance_mono hα (show 0 ≤ 4 by decide) _
      (cumulativeHierarchy_omega_subset_constructibleHierarchy_of_omega_subset hα hω _
        (mem_cumulativeHierarchy_omega_of_mem_omega (ω_succ_closed hq)))
  exact Fin.cases (hNat h.1.1) (Fin.cases (hNat h.2.1.1) (Fin.cases (hNat h.2.2.1.1)
    (Fin.cases (constructibleHierarchy_advance_mono hα (show 2 ≤ 4 by decide) _ hB)
      (Fin.cases (hInput h.1) (Fin.cases (hInput h.2.1)
        (Fin.cases (hInput h.2.2.1) (fun i ↦ Fin.elim0 i)))))))

/-- The actual prepend graphs cost four stages, regardless of native parameter lengths. -/
theorem evalInSet_internalGodelParameterAmalgamationFormula_of_advance_four_subset
    {α M n m v w k u ρ χ : V} (hα : IsOrdinal α)
    (hω : (ω : V) ⊆ constructibleHierarchy α) (hM : IsTransitive M)
    (hBound : constructibleHierarchy (constructibleStageAdvance α 4) ⊆ M)
    (he : ∀ i, (![constructibleHierarchy α,n,m,v,w,k,u,ρ,χ] : Fin 9 → V) i ∈ M) :
    evalInSet M ![constructibleHierarchy α,n,m,v,w,k,u,ρ,χ] Empty.elim
      internalGodelParameterAmalgamationFormula ↔
      IsInternalGodelParameterAmalgamation (constructibleHierarchy α) n m v w k u ρ χ := by
  constructor
  · intro hEval
    -- Soundness needs no assumption that the proposed witnesses are genuine.
    have hTransfer : ∀ (N P K B f g h : V), N ∈ M → P ∈ M → K ∈ M → B ∈ M →
        f ∈ M → g ∈ M → h ∈ M →
        evalInSet M (h :> g :> f :> B :> K :> P :> N :>
          ![constructibleHierarchy α,n,m,v,w,k,u,ρ,χ]) Empty.elim
          boundedInternalGodelParameterAmalgamationWitness →
        IsInternalGodelParameterAmalgamation (constructibleHierarchy α) n m v w k u ρ χ := by
      intro N P K B f g h hN hP hK hB hf hg hh hEval
      let e : Fin 16 → V := h :> g :> f :> B :> K :> P :> N :>
        ![constructibleHierarchy α,n,m,v,w,k,u,ρ,χ]
      have hArgs : ∀ i, e i ∈ M := Fin.cases hh (Fin.cases hg (Fin.cases hf
        (Fin.cases hB (Fin.cases hK (Fin.cases hP (Fin.cases hN he))))))
      have hAmbient := (boundedInternalGodelParameterAmalgamationWitness_membershipBounded.evalInSet_iff
        (fun a ha b hb ↦ hM.transitive a ha b hb) e Empty.elim hArgs (fun i ↦ nomatch i)).mp hEval
      exact ((amalgamation_witness_eval e).mp hAmbient).2.2.2.2.2.2.2
    simp only [internalGodelParameterAmalgamationFormula,evalInSet_exs_iff] at hEval
    obtain ⟨N,hN,P,hP,K,hK,B,hB,f,hf,g,hg,h,hh,hEval⟩ := hEval
    exact hTransfer N P K B f g h hN hP hK hB hf hg hh hEval
  · intro h
    apply (evalInSet_internalGodelParameterAmalgamationFormula_of_witnesses hM he ?_).mpr h
    intro i
    exact hBound _ (amalgamation_witnesses_mem hα hω h i)

theorem exists_internalGodelParameterAmalgamation_with_bounds
    {α n m v w : V} (hα : IsOrdinal α) (hω : (ω : V) ⊆ constructibleHierarchy α)
    (hv : IsInternalAssignment (constructibleHierarchy α) n v)
    (hw : IsInternalAssignment (constructibleHierarchy α) m w) :
    ∃ k u ρ χ : V, IsInternalGodelParameterAmalgamation (constructibleHierarchy α) n m v w k u ρ χ ∧
      u ∈ constructibleHierarchy (constructibleStageAdvance α 3) ∧
        ρ ∈ cumulativeHierarchy (ω : V) ∧ χ ∈ cumulativeHierarchy (ω : V) := by
  obtain ⟨k,u,ρ,χ,hu,hρ,hχ,hρV,hχV⟩ := hv.amalgamate_godelInputs hw
  exact ⟨k,u,ρ,χ,⟨hv,hw,hu,hρ,hχ,hρV,hχV⟩,
    hu.mem_constructibleHierarchy_advance_three hα hω (subset_refl _),
    amalgamation_map_hf (ω_succ_closed hv.1) (ω_succ_closed hu.1) hρ,
    amalgamation_map_hf (ω_succ_closed hw.1) (ω_succ_closed hu.1) hχ⟩

theorem exists_evalInSet_internalGodelParameterAmalgamationFormula_of_advance_four_subset
    {α M n m v w : V} (hα : IsOrdinal α) (hω : (ω : V) ⊆ constructibleHierarchy α)
    (hM : IsTransitive M) (hBound : constructibleHierarchy (constructibleStageAdvance α 4) ⊆ M)
    (hv : IsInternalAssignment (constructibleHierarchy α) n v)
    (hw : IsInternalAssignment (constructibleHierarchy α) m w) :
    ∃ k u ρ χ : V,
      (∀ i, (![constructibleHierarchy α,n,m,v,w,k,u,ρ,χ] : Fin 9 → V) i ∈ M) ∧
      evalInSet M ![constructibleHierarchy α,n,m,v,w,k,u,ρ,χ] Empty.elim
        internalGodelParameterAmalgamationFormula := by
  obtain ⟨k,u,ρ,χ,h,hU,hρHF,hχHF⟩ := exists_internalGodelParameterAmalgamation_with_bounds hα hω hv hw
  have hUp {j : ℕ} (hj : j ≤ 4) : constructibleHierarchy (constructibleStageAdvance α j) ⊆ M :=
    subset_trans (constructibleHierarchy_advance_mono hα hj) hBound
  have hHF : cumulativeHierarchy (ω : V) ⊆ M :=
    subset_trans (cumulativeHierarchy_omega_subset_constructibleHierarchy_of_omega_subset hα hω)
      (hUp (show 0 ≤ 4 by decide))
  have he : ∀ i, (![constructibleHierarchy α,n,m,v,w,k,u,ρ,χ] : Fin 9 → V) i ∈ M :=
    Fin.cases (hUp (show 1 ≤ 4 by decide) _ (constructibleHierarchy_mem_succ hα))
      (Fin.cases (hHF _ (mem_cumulativeHierarchy_omega_of_mem_omega hv.1))
        (Fin.cases (hHF _ (mem_cumulativeHierarchy_omega_of_mem_omega hw.1))
          (Fin.cases (hUp (show 3 ≤ 4 by decide) _
            (hv.mem_constructibleHierarchy_advance_three hα hω (subset_refl _)))
            (Fin.cases (hUp (show 3 ≤ 4 by decide) _
              (hw.mem_constructibleHierarchy_advance_three hα hω (subset_refl _)))
              (Fin.cases (hHF _ (mem_cumulativeHierarchy_omega_of_mem_omega h.2.2.1.1))
                (Fin.cases (hUp (show 3 ≤ 4 by decide) _ hU)
                  (Fin.cases (hHF _ hρHF) (Fin.cases (hHF _ hχHF) (fun i ↦ Fin.elim0 i)))))))))
  exact ⟨k,u,ρ,χ,he,
    (evalInSet_internalGodelParameterAmalgamationFormula_of_advance_four_subset hα hω hM hBound he).mpr h⟩

end LO.FirstOrder.SetTheory
