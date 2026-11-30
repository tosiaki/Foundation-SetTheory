module

public import Foundation.FirstOrder.SetTheory.InternalSetDeterministicBodyComposition
public import Foundation.FirstOrder.SetTheory.InternalSetBodyLiftCertificates
public import Foundation.FirstOrder.SetTheory.InternalSetEnumeratorGraphCertificates
import Mathlib.Tactic.FinCases

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- Literal production of the fixed binary composition program. Arguments
are y,X,n,t,p,W. The thirteen auxiliaries are the next two contexts, lifted
source, reversed bound map, shifted input map, two intermediate bodies,
and the six unchanged inner certificate supports. -/
def boundedInternalSetBinaryBodyWitness
    (φF φ0 φ1 : Semisentence ℒₛₑₜ 6) : Semisentence ℒₛₑₜ 6 :=
  membershipBex #5 (membershipBex #6 (membershipBex #7 (membershipBex #8
    (membershipBex #9 (membershipBex #10 (membershipBex #11 (membershipBex #12
      (membershipBex #13 (membershipBex #14 (membershipBex #15 (membershipBex #16
        (membershipBex #17
          (boundedInsertGraph #12 #15 #15 ⋏ boundedInsertGraph #11 #12 #12 ⋏
            (boundedInternalSetBodyLiftWitness 2).subst ![#10,#14,#15,#17,#5] ⋏
              boundedInternalSetBinaryBoundArgumentMapWitness.subst ![#9,#4] ⋏
                boundedInternalSetShiftMapContainerWitness.subst ![#8,#14,#15,#16,#3] ⋏
                  φF.subst ![#7,#14,#11,#9,#10,#2] ⋏
                    φ1.subst ![#6,#14,#12,#8,#7,#1] ⋏
                      φ0.subst ![#13,#14,#15,#16,#6,#0])))))))))))))

theorem boundedInternalSetBinaryBodyWitness_membershipBounded
    {φF φ0 φ1 : Semisentence ℒₛₑₜ 6}
    (hF : IsMembershipBounded φF) (h0 : IsMembershipBounded φ0)
    (h1 : IsMembershipBounded φ1) :
    IsMembershipBounded (boundedInternalSetBinaryBodyWitness φF φ0 φ1) :=
  .bex #5 (.bex #6 (.bex #7 (.bex #8 (.bex #9 (.bex #10 (.bex #11
    (.bex #12 (.bex #13 (.bex #14 (.bex #15 (.bex #16 (.bex #17
      (.and (boundedInsertGraph_membershipBounded _ _ _)
        (.and (boundedInsertGraph_membershipBounded _ _ _)
          (.and ((boundedInternalSetBodyLiftWitness_membershipBounded 2).subst _)
            (.and (boundedInternalSetBinaryBoundArgumentMapWitness_membershipBounded.subst _)
              (.and (boundedInternalSetShiftMapContainerWitness_membershipBounded.subst _)
                (.and (hF.subst _) (.and (h1.subst _) (h0.subst _))))))))))))))))))))

/-- Literal production after repeating the first argument. Arguments
are y,X,n,t,p,W; the selected map and its two inner supports remain fixed. -/
def boundedInternalSetRepeatFirstBodyWitness (φ : Semisentence ℒₛₑₜ 6) :
    Semisentence ℒₛₑₜ 6 :=
  membershipBex #5 (membershipBex #6 (membershipBex #7
    (boundedInternalSetBinaryRepeatArgumentMapWitness.subst ![#2,#6,#1] ⋏
      φ.subst ![#3,#4,#5,#2,#7,#0])))

theorem boundedInternalSetRepeatFirstBodyWitness_membershipBounded
    {φ : Semisentence ℒₛₑₜ 6} (hφ : IsMembershipBounded φ) :
    IsMembershipBounded (boundedInternalSetRepeatFirstBodyWitness φ) :=
  .bex #5 (.bex #6 (.bex #7
    (.and (boundedInternalSetBinaryRepeatArgumentMapWitness_membershipBounded.subst _)
      (hφ.subst _))))

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

omit [Nonempty V] [V ⊧ₘ* 𝗭] in
@[simp] private theorem binary_val_terms_cons (t : Semiterm ℒₛₑₜ ξ n)
    (v : Fin j → Semiterm ℒₛₑₜ ξ n) (e : Fin n → V) (ε : ξ → V) :
    (fun i ↦ ((t :> v) i).valm V e ε) =
      (t.valm V e ε :> fun i ↦ (v i).valm V e ε) := by
  funext i
  cases i using Fin.cases <;> rfl

omit [Nonempty V] [V ⊧ₘ* 𝗭] in
@[simp] private theorem binary_val_terms_empty (e : Fin n → V) (ε : ξ → V) :
    (fun i ↦ ((![] : Fin 0 → Semiterm ℒₛₑₜ ξ n) i).valm V e ε) = ![] :=
  Subsingleton.elim _ _

theorem eval_boundedInternalSetBinaryBodyWitness_iff
    (φF φ0 φ1 : Semisentence ℒₛₑₜ 6) (e : Fin 6 → V) :
    V ⊧/e (boundedInternalSetBinaryBodyWitness φF φ0 φ1) ↔
      ∃ N ∈ e 5, ∃ NN ∈ e 5, ∃ L ∈ e 5, ∃ U ∈ e 5, ∃ S ∈ e 5,
        ∃ R ∈ e 5, ∃ Q ∈ e 5, ∃ WL ∈ e 5, ∃ WU ∈ e 5, ∃ WS ∈ e 5,
          ∃ WF ∈ e 5, ∃ W1 ∈ e 5, ∃ W0 ∈ e 5,
            N = succ (e 2) ∧ NN = succ N ∧
              (V ⊧/![L,e 1,e 2,e 4,WL] (boundedInternalSetBodyLiftWitness 2)) ∧
                (V ⊧/![U,WU] boundedInternalSetBinaryBoundArgumentMapWitness) ∧
                  (V ⊧/![S,e 1,e 2,e 3,WS] boundedInternalSetShiftMapContainerWitness) ∧
                    (V ⊧/![R,e 1,NN,U,L,WF] φF) ∧
                      (V ⊧/![Q,e 1,N,S,R,W1] φ1) ∧
                        V ⊧/![e 0,e 1,e 2,e 3,Q,W0] φ0 := by
  have hLift (ρ : Fin 19 → V) :
      V ⊧/ρ ((boundedInternalSetBodyLiftWitness 2).subst ![#10,#14,#15,#17,#5]) ↔
        V ⊧/![ρ 10,ρ 14,ρ 15,ρ 17,ρ 5] (boundedInternalSetBodyLiftWitness 2) := by
    rw [Semiformula.eval_substs]
    have hArgs : (fun i ↦ (![#10,#14,#15,#17,#5] i :
        Semiterm ℒₛₑₜ Empty 19).valm V ρ Empty.elim) = ![ρ 10,ρ 14,ρ 15,ρ 17,ρ 5] := by
      funext i
      fin_cases i <;> rfl
    rw [hArgs]
  have hBound (ρ : Fin 19 → V) :
      V ⊧/ρ ((boundedInternalSetBinaryBoundArgumentMapWitness).subst ![#9,#4]) ↔
        V ⊧/![ρ 9,ρ 4] (boundedInternalSetBinaryBoundArgumentMapWitness) := by
    rw [Semiformula.eval_substs]
    have hArgs : (fun i ↦ (![#9,#4] i :
        Semiterm ℒₛₑₜ Empty 19).valm V ρ Empty.elim) = ![ρ 9,ρ 4] := by
      funext i
      fin_cases i <;> rfl
    rw [hArgs]
  have hShift (ρ : Fin 19 → V) :
      V ⊧/ρ ((boundedInternalSetShiftMapContainerWitness).subst ![#8,#14,#15,#16,#3]) ↔
        V ⊧/![ρ 8,ρ 14,ρ 15,ρ 16,ρ 3] (boundedInternalSetShiftMapContainerWitness) := by
    rw [Semiformula.eval_substs]
    have hArgs : (fun i ↦ (![#8,#14,#15,#16,#3] i :
        Semiterm ℒₛₑₜ Empty 19).valm V ρ Empty.elim) = ![ρ 8,ρ 14,ρ 15,ρ 16,ρ 3] := by
      funext i
      fin_cases i <;> rfl
    rw [hArgs]
  have hF (ρ : Fin 19 → V) :
      V ⊧/ρ ((φF).subst ![#7,#14,#11,#9,#10,#2]) ↔
        V ⊧/![ρ 7,ρ 14,ρ 11,ρ 9,ρ 10,ρ 2] (φF) := by
    rw [Semiformula.eval_substs]
    have hArgs : (fun i ↦ (![#7,#14,#11,#9,#10,#2] i :
        Semiterm ℒₛₑₜ Empty 19).valm V ρ Empty.elim) = ![ρ 7,ρ 14,ρ 11,ρ 9,ρ 10,ρ 2] := by
      funext i
      fin_cases i <;> rfl
    rw [hArgs]
  have h1 (ρ : Fin 19 → V) :
      V ⊧/ρ ((φ1).subst ![#6,#14,#12,#8,#7,#1]) ↔
        V ⊧/![ρ 6,ρ 14,ρ 12,ρ 8,ρ 7,ρ 1] (φ1) := by
    rw [Semiformula.eval_substs]
    have hArgs : (fun i ↦ (![#6,#14,#12,#8,#7,#1] i :
        Semiterm ℒₛₑₜ Empty 19).valm V ρ Empty.elim) = ![ρ 6,ρ 14,ρ 12,ρ 8,ρ 7,ρ 1] := by
      funext i
      fin_cases i <;> rfl
    rw [hArgs]
  have h0 (ρ : Fin 19 → V) :
      V ⊧/ρ ((φ0).subst ![#13,#14,#15,#16,#6,#0]) ↔
        V ⊧/![ρ 13,ρ 14,ρ 15,ρ 16,ρ 6,ρ 0] (φ0) := by
    rw [Semiformula.eval_substs]
    have hArgs : (fun i ↦ (![#13,#14,#15,#16,#6,#0] i :
        Semiterm ℒₛₑₜ Empty 19).valm V ρ Empty.elim) = ![ρ 13,ρ 14,ρ 15,ρ 16,ρ 6,ρ 0] := by
      funext i
      fin_cases i <;> rfl
    rw [hArgs]
  simp only [boundedInternalSetBinaryBodyWitness,eval_membershipBex,
    LogicalConnective.HomClass.map_and,LogicalConnective.Prop.and_eq,
    Semiterm.val_bvar,Matrix.cons_val,hLift,hBound,hShift,hF,h1,h0,
    eval_boundedInsertGraph_iff,SetTheory.succ]

omit [Nonempty V] [V ⊧ₘ* 𝗭] in
theorem eval_boundedInternalSetRepeatFirstBodyWitness_iff
    (φ : Semisentence ℒₛₑₜ 6) (e : Fin 6 → V) :
    V ⊧/e (boundedInternalSetRepeatFirstBodyWitness φ) ↔
      ∃ r ∈ e 5, ∃ WR ∈ e 5, ∃ WB ∈ e 5,
        (V ⊧/![r,e 3,WR] boundedInternalSetBinaryRepeatArgumentMapWitness) ∧
          V ⊧/![e 0,e 1,e 2,r,e 4,WB] φ := by
  have hMap (ρ : Fin 9 → V) :
      V ⊧/ρ (boundedInternalSetBinaryRepeatArgumentMapWitness.subst ![#2,#6,#1]) ↔
        V ⊧/![ρ 2,ρ 6,ρ 1] boundedInternalSetBinaryRepeatArgumentMapWitness := by
    rw [Semiformula.eval_substs]
    have hArgs : (fun i ↦ (![#2,#6,#1] i :
        Semiterm ℒₛₑₜ Empty 9).valm V ρ Empty.elim) = ![ρ 2,ρ 6,ρ 1] := by
      funext i
      fin_cases i <;> rfl
    rw [hArgs]
  have hBody (ρ : Fin 9 → V) :
      V ⊧/ρ (φ.subst ![#3,#4,#5,#2,#7,#0]) ↔
        V ⊧/![ρ 3,ρ 4,ρ 5,ρ 2,ρ 7,ρ 0] φ := by
    rw [Semiformula.eval_substs]
    have hArgs : (fun i ↦ (![#3,#4,#5,#2,#7,#0] i :
        Semiterm ℒₛₑₜ Empty 9).valm V ρ Empty.elim) = ![ρ 3,ρ 4,ρ 5,ρ 2,ρ 7,ρ 0] := by
      funext i
      fin_cases i <;> rfl
    rw [hArgs]
  simp only [boundedInternalSetRepeatFirstBodyWitness,eval_membershipBex,
    LogicalConnective.HomClass.map_and,LogicalConnective.Prop.and_eq,
    Semiterm.val_bvar,Matrix.cons_val,hMap,hBody]

attribute [local irreducible] boundedInternalSetBinaryBodyWitness boundedInternalSetRepeatFirstBodyWitness

variable [V ⊧ₘ* 𝗭𝗙]
variable {k : V} {BF B0 B1 : V → V → V → V → V}
variable {φF φ0 φ1 : Semisentence ℒₛₑₜ 6}

/-- Raw soundness fixes the complete output syntax without any semantic
operation, grammar, or deterministic-elimination hypothesis. -/
theorem boundedInternalSetBinaryBodyWitness_sound
    (hF : IsInternalSetBoundedSourceProduction (2 : V) BF φF)
    (h0 : IsInternalSetBoundedSourceProduction k B0 φ0)
    (h1 : IsInternalSetBoundedSourceProduction k B1 φ1)
    {y X n t p W : V}
    (h : V ⊧/![y,X,n,t,p,W] (boundedInternalSetBinaryBodyWitness φF φ0 φ1)) :
    y = internalSetBinaryBodyComposition BF B0 B1 X n t p := by
  obtain ⟨N,_hN,NN,_hNN,L,_hL,U,_hU,S,_hS,R,_hR,Q,_hQ,
    WL,_hWL,WU,_hWU,WS,_hWS,WF,_hWF,W1,_hW1,W0,_hW0,
    rfl,rfl,hLift,hBound,hShift,hOuter,hInner,hFinal⟩ :=
      (eval_boundedInternalSetBinaryBodyWitness_iff φF φ0 φ1 _).mp h
  have hL := (boundedInternalSetBodyLiftWitness_sound 2 hLift).2.2.2
  have hU := boundedInternalSetBinaryBoundArgumentMapWitness_sound hBound
  have hS := boundedInternalSetShiftMapContainerWitness_sound hShift
  have hR := hF.sound hOuter
  have hQ := h1.sound hInner
  have hy := h0.sound hFinal
  simpa only [internalSetBinaryBodyComposition,internalSetNativeContext,
    internalSetNativeMapLift,hL,hU,hS,hR,hQ] using hy

omit [V ⊧ₘ* 𝗭𝗙] in
/-- Outer-support enlargement never rebuilds or enlarges an inner support. -/
theorem boundedInternalSetBinaryBodyWitness_mono_support
    {y X n t p W D : V} (hWD : W ⊆ D)
    (h : V ⊧/![y,X,n,t,p,W] (boundedInternalSetBinaryBodyWitness φF φ0 φ1)) :
    V ⊧/![y,X,n,t,p,D] (boundedInternalSetBinaryBodyWitness φF φ0 φ1) := by
  obtain ⟨N,hN,NN,hNN,L,hL,U,hU,S,hS,R,hR,Q,hQ,
    WL,hWL,WU,hWU,WS,hWS,WF,hWF,W1,hW1,W0,hW0,hRest⟩ :=
      (eval_boundedInternalSetBinaryBodyWitness_iff φF φ0 φ1 _).mp h
  exact (eval_boundedInternalSetBinaryBodyWitness_iff φF φ0 φ1 _).mpr
    ⟨N,hWD _ hN,NN,hWD _ hNN,L,hWD _ hL,U,hWD _ hU,S,hWD _ hS,
      R,hWD _ hR,Q,hWD _ hQ,WL,hWD _ hWL,WU,hWD _ hWU,WS,hWD _ hWS,
      WF,hWD _ hWF,W1,hWD _ hW1,W0,hWD _ hW0,hRest⟩

theorem boundedInternalSetRepeatFirstBodyWitness_sound
    (hF : IsInternalSetBoundedSourceProduction (2 : V) BF φF)
    {y X n t p W : V}
    (h : V ⊧/![y,X,n,t,p,W] (boundedInternalSetRepeatFirstBodyWitness φF)) :
    y = BF X n (internalSetBinaryRepeatArgumentMap t) p := by
  obtain ⟨r,_hr,WR,_hWR,WB,_hWB,hMap,hBody⟩ :=
    (eval_boundedInternalSetRepeatFirstBodyWitness_iff φF _).mp h
  have hr := boundedInternalSetBinaryRepeatArgumentMapWitness_sound hMap
  simpa only [hr] using hF.sound hBody

omit [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙] in
theorem boundedInternalSetRepeatFirstBodyWitness_mono_support
    {y X n t p W D : V} (hWD : W ⊆ D)
    (h : V ⊧/![y,X,n,t,p,W] (boundedInternalSetRepeatFirstBodyWitness φF)) :
    V ⊧/![y,X,n,t,p,D] (boundedInternalSetRepeatFirstBodyWitness φF) := by
  obtain ⟨r,hr,WR,hWR,WB,hWB,hRest⟩ :=
    (eval_boundedInternalSetRepeatFirstBodyWitness_iff φF _).mp h
  exact (eval_boundedInternalSetRepeatFirstBodyWitness_iff φF _).mpr
    ⟨r,hWD _ hr,WR,hWD _ hWR,WB,hWD _ hWB,hRest⟩

private theorem binary_certificate_finite_hf {j : ℕ} (a : Fin j → V)
    (ha : ∀ i, a i ∈ cumulativeHierarchy (ω : V)) :
    quoteInternalFiniteSet a Finset.univ ∈ cumulativeHierarchy (ω : V) :=
  (quoteInternalFiniteSet_isFinite a Finset.univ).mem_cumulativeHierarchy_omega (by
    intro x hx
    obtain ⟨i,_hi,rfl⟩ := mem_quoteInternalFiniteSet.mp hx
    exact ha i)

/-- Repeating a supplied argument map retains the bounded-source
production contract; no semantic body hypotheses are needed. -/
theorem internalSetRepeatFirstBody_production
    (hF : IsInternalSetBoundedSourceProduction (2 : V) BF φF) :
    IsInternalSetBoundedSourceProduction (2 : V)
      (fun X n t p ↦ BF X n (internalSetBinaryRepeatArgumentMap t) p)
      (boundedInternalSetRepeatFirstBodyWitness φF) := by
  refine ⟨boundedInternalSetRepeatFirstBodyWitness_membershipBounded hF.bounded,
    boundedInternalSetRepeatFirstBodyWitness_sound hF,
    boundedInternalSetRepeatFirstBodyWitness_mono_support,?_⟩
  intro X n t p hX ht htHF hp
  have hr := internalSetBinaryRepeatArgumentMap_mem_function ht
  have hrHF := internalSetBinaryRepeatArgumentMap_mem_cumulativeHierarchy_omega htHF
  obtain ⟨hyHF,WB,hWB,hBody⟩ := hF.complete hX hr hrHF hp
  obtain ⟨WR,hWR,hMap⟩ := exists_hf_boundedInternalSetBinaryRepeatArgumentMapWitness htHF
  let values : Fin 3 → V := ![internalSetBinaryRepeatArgumentMap t,WR,WB]
  have hValues : ∀ i, values i ∈ cumulativeHierarchy (ω : V) := by
    simp only [Fin.forall_fin_succ]
    exact ⟨hrHF,hWR,hWB,fun i ↦ Fin.elim0 i⟩
  let W := quoteInternalFiniteSet values Finset.univ
  have hW : W ∈ cumulativeHierarchy (ω : V) := binary_certificate_finite_hf values hValues
  have hMem (i : Fin 3) : values i ∈ W :=
    mem_quoteInternalFiniteSet.mpr ⟨i,Finset.mem_univ i,rfl⟩
  exact ⟨hyHF,W,hW,(eval_boundedInternalSetRepeatFirstBodyWitness_iff φF _).mpr
    ⟨internalSetBinaryRepeatArgumentMap t,hMem 0,WR,hMem 1,WB,hMem 2,hMap,hBody⟩⟩

/-- Named binary composition preserves finite production for bounded
sources. Semantic body contracts supply only the two intermediate grammar
facts. The raw checker and its soundness remain independent of them. -/
theorem internalSetBinaryBodyComposition_production
    {F G1 : V → V}
    (hBF : IsInternalSetDeterministicBody (2 : V) F BF)
    (hB1 : IsInternalSetDeterministicBody k G1 B1)
    (hF : IsInternalSetBoundedSourceProduction (2 : V) BF φF)
    (h0 : IsInternalSetBoundedSourceProduction k B0 φ0)
    (h1 : IsInternalSetBoundedSourceProduction k B1 φ1) :
    IsInternalSetBoundedSourceProduction k (internalSetBinaryBodyComposition BF B0 B1)
      (boundedInternalSetBinaryBodyWitness φF φ0 φ1) := by
  refine ⟨boundedInternalSetBinaryBodyWitness_membershipBounded hF.bounded h0.bounded h1.bounded,
    boundedInternalSetBinaryBodyWitness_sound hF h0 h1,
    boundedInternalSetBinaryBodyWitness_mono_support,?_⟩
  intro X n t p hX ht htHF hp
  have hn : n ∈ (ω : V) :=
    IsOrdinal.ω.transitive (succ n) hp.formula.context_mem_omega n (mem_succ_self n)
  have hnHF := mem_cumulativeHierarchy_omega_of_mem_omega hn
  have hN := ω_succ_closed hn
  have hNN := ω_succ_closed hN
  have hNHF := mem_cumulativeHierarchy_omega_of_mem_omega hN
  have hNNHF := mem_cumulativeHierarchy_omega_of_mem_omega hNN
  let L := internalSetBoundedBodyLift 2 X n p
  let U : V := internalSetBinaryBoundArgumentMap
  let S := internalSetShiftMap X n t
  let R := BF X (internalSetNativeContext 2 n) U L
  let Q := B1 X (succ n) S R
  have hL : IsInternalBoundedFormula X (succ (internalSetNativeContext 2 n)) L :=
    internalSetBoundedBodyLift_bounded hn hp 2
  have hU : U ∈ internalSetTerms X (internalSetNativeContext 2 n) ^ (2 : V) :=
    internalSetBinaryBoundArgumentMap_mem_function hn
  have hUHF : U ∈ cumulativeHierarchy (ω : V) :=
    internalSetBinaryBoundArgumentMap_mem_cumulativeHierarchy_omega
  have hS : S ∈ internalSetTerms X (succ n) ^ k := internalSetShiftMap_mem_function ht
  have hSHF : S ∈ cumulativeHierarchy (ω : V) :=
    internalSetShiftMap_mem_cumulativeHierarchy_omega hX hnHF htHF
  have hLHF : L ∈ cumulativeHierarchy (ω : V) :=
    internalSetBoundedBodyLift_mem_cumulativeHierarchy_omega 2 hX hn hp.formula
  have hR : IsInternalBoundedFormula X (internalSetNativeContext 2 n) R := hBF.bounded hU hL
  have hQ : IsInternalBoundedFormula X (succ n) Q := hB1.bounded hS hR
  obtain ⟨hRHF,WF,hWF,hOuter⟩ := hF.complete hX hU hUHF hL
  obtain ⟨hQHF,W1,hW1,hInner⟩ := h1.complete hX hS hSHF hR
  obtain ⟨hyHF,W0,hW0,hFinal⟩ := h0.complete hX ht htHF hQ
  obtain ⟨WL,hWL,hLift⟩ := exists_hf_boundedInternalSetBodyLiftWitness 2 hX hn hp.formula
  obtain ⟨WU,hWU,hBound⟩ := exists_hf_boundedInternalSetBinaryBoundArgumentMapWitness (V := V)
  obtain ⟨WS,hWS,hShift⟩ := exists_hf_boundedInternalSetShiftMapContainerWitness hX hnHF htHF
  let values : Fin 13 → V :=
    ![succ n,succ (succ n),L,U,S,R,Q,WL,WU,WS,WF,W1,W0]
  have hValues : ∀ i, values i ∈ cumulativeHierarchy (ω : V) := by
    simp only [Fin.forall_fin_succ]
    exact ⟨hNHF,hNNHF,hLHF,hUHF,hSHF,hRHF,hQHF,hWL,hWU,hWS,hWF,hW1,hW0,
      fun i ↦ Fin.elim0 i⟩
  let W := quoteInternalFiniteSet values Finset.univ
  have hW : W ∈ cumulativeHierarchy (ω : V) := binary_certificate_finite_hf values hValues
  have hMem (i : Fin 13) : values i ∈ W :=
    mem_quoteInternalFiniteSet.mpr ⟨i,Finset.mem_univ i,rfl⟩
  change B0 X n t Q ∈ cumulativeHierarchy (ω : V) ∧
    ∃ W ∈ cumulativeHierarchy (ω : V),
      V ⊧/![B0 X n t Q,X,n,t,p,W] (boundedInternalSetBinaryBodyWitness φF φ0 φ1)
  refine ⟨hyHF,W,hW,(eval_boundedInternalSetBinaryBodyWitness_iff φF φ0 φ1 _).mpr ?_⟩
  exact ⟨succ n,hMem 0,succ (succ n),hMem 1,L,hMem 2,U,hMem 3,S,hMem 4,
    R,hMem 5,Q,hMem 6,WL,hMem 7,WU,hMem 8,WS,hMem 9,WF,hMem 10,W1,hMem 11,W0,hMem 12,
    rfl,rfl,hLift,hBound,hShift,hOuter,hInner,hFinal⟩

theorem internalGodelRepeatFirstDoubletonBody_production :
    IsInternalSetBoundedSourceProduction (2 : V) internalGodelRepeatFirstDoubletonBody
      (boundedInternalSetRepeatFirstBodyWitness
        (boundedInternalSetDeterministicBodyWitness boundedInternalGodelDoubletonEnumerationWitness)) :=
  internalSetRepeatFirstBody_production internalGodelDoubletonBody_production

/-- The three explicit Doubleton calls produce the Kuratowski pair body.
This is a bounded-source producer, not a full-source enumerator. -/
theorem internalGodelKPairBody_production :
    IsInternalSetBoundedSourceProduction (2 : V) internalGodelKPairBody
      (boundedInternalSetBinaryBodyWitness
        (boundedInternalSetDeterministicBodyWitness boundedInternalGodelDoubletonEnumerationWitness)
        (boundedInternalSetRepeatFirstBodyWitness
          (boundedInternalSetDeterministicBodyWitness boundedInternalGodelDoubletonEnumerationWitness))
        (boundedInternalSetDeterministicBodyWitness boundedInternalGodelDoubletonEnumerationWitness)) :=
  internalSetBinaryBodyComposition_production
    internalGodelDoubletonBody_deterministic internalGodelDoubletonBody_deterministic
    internalGodelDoubletonBody_production internalGodelRepeatFirstDoubletonBody_production
    internalGodelDoubletonBody_production

theorem internalGodelKPairBody_complete {X n t p : V}
    (hX : X ∈ cumulativeHierarchy (ω : V))
    (ht : t ∈ internalSetTerms X n ^ (2 : V))
    (hp : IsInternalBoundedFormula X (succ n) p) :
    internalGodelKPairBody X n t p ∈ cumulativeHierarchy (ω : V) ∧
      ∃ W ∈ cumulativeHierarchy (ω : V),
        V ⊧/![internalGodelKPairBody X n t p,X,n,t,p,W]
          (boundedInternalSetBinaryBodyWitness
            (boundedInternalSetDeterministicBodyWitness boundedInternalGodelDoubletonEnumerationWitness)
            (boundedInternalSetRepeatFirstBodyWitness
              (boundedInternalSetDeterministicBodyWitness boundedInternalGodelDoubletonEnumerationWitness))
            (boundedInternalSetDeterministicBodyWitness boundedInternalGodelDoubletonEnumerationWitness)) :=
  internalGodelKPairBody_production.complete_of_native_arity (ofNat_mem_ω 2) hX ht hp

theorem internalGodelKPairBody_eq_iff_hf_bounded_certificate {X n t p : V}
    (hX : X ∈ cumulativeHierarchy (ω : V))
    (ht : t ∈ internalSetTerms X n ^ (2 : V))
    (hp : IsInternalBoundedFormula X (succ n) p) (y : V) :
    y = internalGodelKPairBody X n t p ↔
      ∃ W ∈ cumulativeHierarchy (ω : V),
        V ⊧/![y,X,n,t,p,W]
          (boundedInternalSetBinaryBodyWitness
            (boundedInternalSetDeterministicBodyWitness boundedInternalGodelDoubletonEnumerationWitness)
            (boundedInternalSetRepeatFirstBodyWitness
              (boundedInternalSetDeterministicBodyWitness boundedInternalGodelDoubletonEnumerationWitness))
            (boundedInternalSetDeterministicBodyWitness boundedInternalGodelDoubletonEnumerationWitness)) :=
  internalGodelKPairBody_production.eq_iff_hf_certificate hX ht
    (internalSetTypedTermMap_mem_cumulativeHierarchy_omega hX (ofNat_mem_ω 2) ht) hp y

end LO.FirstOrder.SetTheory
