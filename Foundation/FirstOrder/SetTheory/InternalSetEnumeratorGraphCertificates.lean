module

public import Foundation.FirstOrder.SetTheory.InternalSetDeterministicOperationGraph
public import Foundation.FirstOrder.SetTheory.InternalSetShiftMapBounded
public import Foundation.FirstOrder.SetTheory.InternalSetGuardedConstructorCertificates
public import Foundation.FirstOrder.SetTheory.InternalSetNegationContainerBounded
public import Foundation.FirstOrder.SetTheory.InternalSetNegationHF
public import Foundation.FirstOrder.SetTheory.InternalSetEnumeratorWrapperCertificates
import Mathlib.Tactic.FinCases

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- Normalize the four local shift-map auxiliaries inside an extensible
outer support. The inner transitive support is retained literally when
the outer support is enlarged. Arguments are shifted map,X,n,t,C. -/
def boundedInternalSetShiftMapContainerWitness : Semisentence ℒₛₑₜ 5 :=
  membershipBex #4 (membershipBex #5 (membershipBex #6 (membershipBex #7
    (boundedInternalSetShiftMapWitness.subst ![#4,#5,#6,#7,#3,#2,#1,#0]))))

theorem boundedInternalSetShiftMapContainerWitness_membershipBounded :
    IsMembershipBounded boundedInternalSetShiftMapContainerWitness :=
  .bex #4 (.bex #5 (.bex #6 (.bex #7
    (boundedInternalSetShiftMapWitness_membershipBounded.subst _))))

/-- The fixed eleven-register graph-production core, before its register
values are membership-bounded by the common support. -/
def boundedInternalSetEnumeratorGraphCore (φ : Semisentence ℒₛₑₜ 6) : Semisentence ℒₛₑₜ 17 :=
  boundedInsertGraph #10 #13 #13 ⋏ boundedNumeralGraph 0 #9 ⋏
    boundedTaggedKPairGraph 0 #8 #9 ⋏
    boundedInternalSetShiftMapContainerWitness.subst ![#7,#12,#13,#15,#16] ⋏
    (boundedInternalSetEnumeratorMemWitness φ).subst ![#6,#12,#10,#8,#7,#16] ⋏
    boundedInternalSetMembershipBallWitness.subst ![#5,#14,#6,#16] ⋏
    boundedInternalSetTermShiftContainerWitness.subst ![#4,#14,#16] ⋏
    boundedNumeralGraph 1 #3 ⋏ boundedInternalSetNRelGraph #2 #3 #8 #4 ⋏
    φ.subst ![#1,#12,#13,#15,#2,#16] ⋏
    boundedInternalSetNegContainerWitness.subst ![#0,#1,#16] ⋏
    boundedInternalSetAndGraph #11 #5 #0

theorem boundedInternalSetEnumeratorGraphCore_membershipBounded {φ : Semisentence ℒₛₑₜ 6}
    (hφ : IsMembershipBounded φ) : IsMembershipBounded (boundedInternalSetEnumeratorGraphCore φ) :=
  .and (boundedInsertGraph_membershipBounded _ _ _)
    (.and (boundedNumeralGraph_membershipBounded _ _)
      (.and (boundedTaggedKPairGraph_membershipBounded _ _ _)
        (.and (boundedInternalSetShiftMapContainerWitness_membershipBounded.subst _)
          (.and ((boundedInternalSetEnumeratorMemWitness_membershipBounded hφ).subst _)
            (.and (boundedInternalSetMembershipBallWitness_membershipBounded.subst _)
              (.and (boundedInternalSetTermShiftContainerWitness_membershipBounded.subst _)
                (.and (boundedNumeralGraph_membershipBounded _ _)
                  (.and (boundedInternalSetNRelGraph_membershipBounded _ _ _ _)
                    (.and (hφ.subst _)
                      (.and (boundedInternalSetNegContainerWitness_membershipBounded.subst _)
                        (boundedInternalSetAndGraph_membershipBounded _ _ _)))))))))))

/-- Literal production of the unchanged full equality-graph wrapper.
Arguments are output,X,n,z,t,C. The eleven named intermediate values
follow the fixed raw program; no semantic formula is chosen. -/
def boundedInternalSetEnumeratorGraphWitness (φ : Semisentence ℒₛₑₜ 6) : Semisentence ℒₛₑₜ 6 :=
  membershipBex #5 (membershipBex #6 (membershipBex #7 (membershipBex #8
    (membershipBex #9 (membershipBex #10 (membershipBex #11 (membershipBex #12
      (membershipBex #13 (membershipBex #14 (membershipBex #15 (boundedInternalSetEnumeratorGraphCore φ)))))))))))

theorem boundedInternalSetEnumeratorGraphWitness_membershipBounded {φ : Semisentence ℒₛₑₜ 6}
    (hφ : IsMembershipBounded φ) : IsMembershipBounded (boundedInternalSetEnumeratorGraphWitness φ) :=
  .bex #5 (.bex #6 (.bex #7 (.bex #8 (.bex #9 (.bex #10 (.bex #11 (.bex #12
    (.bex #13 (.bex #14 (.bex #15 (boundedInternalSetEnumeratorGraphCore_membershipBounded hφ)))))))))))

variable {V : Type*} [SetStructure V]

@[simp] private theorem val_terms_cons {ξ : Type*} {n k : ℕ}
    (t : Semiterm ℒₛₑₜ ξ n) (v : Fin k → Semiterm ℒₛₑₜ ξ n)
    (e : Fin n → V) (ε : ξ → V) :
    (fun i ↦ ((t :> v) i).valm V e ε) =
      (t.valm V e ε :> fun i ↦ (v i).valm V e ε) := by
  funext i
  cases i using Fin.cases <;> rfl

@[simp] private theorem val_terms_nil {ξ : Type*} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) :
    (fun i ↦ ((![] : Fin 0 → Semiterm ℒₛₑₜ ξ n) i).valm V e ε) = ![] :=
  Subsingleton.elim _ _

theorem eval_boundedInternalSetShiftMapContainerWitness_iff (e : Fin 5 → V) :
    V ⊧/e boundedInternalSetShiftMapContainerWitness ↔
      ∃ D ∈ e 4, ∃ T ∈ e 4, ∃ N ∈ e 4, ∃ U ∈ e 4,
        V ⊧/![e 0,e 1,e 2,e 3,D,T,N,U] boundedInternalSetShiftMapWitness := by
  have hSub (ρ : Fin 9 → V) :
      V ⊧/ρ (boundedInternalSetShiftMapWitness.subst ![#4,#5,#6,#7,#3,#2,#1,#0]) ↔
        V ⊧/![ρ 4,ρ 5,ρ 6,ρ 7,ρ 3,ρ 2,ρ 1,ρ 0] boundedInternalSetShiftMapWitness := by
    rw [Semiformula.eval_substs]
    have hEnv : (fun i ↦ (![#4,#5,#6,#7,#3,#2,#1,#0] i :
        Semiterm ℒₛₑₜ Empty 9).valm V ρ Empty.elim) =
        ![ρ 4,ρ 5,ρ 6,ρ 7,ρ 3,ρ 2,ρ 1,ρ 0] := by
      funext i
      fin_cases i <;> rfl
    rw [hEnv]
  simp only [boundedInternalSetShiftMapContainerWitness,eval_membershipBex,
    Semiterm.val_bvar,Matrix.cons_val,hSub]

theorem boundedInternalSetShiftMapContainerWitness_mono_support {w X n t C D : V}
    (hCD : C ⊆ D)
    (h : V ⊧/![w,X,n,t,C] boundedInternalSetShiftMapContainerWitness) :
    V ⊧/![w,X,n,t,D] boundedInternalSetShiftMapContainerWitness := by
  obtain ⟨A,hA,T,hT,N,hN,U,hU,hBody⟩ :=
    (eval_boundedInternalSetShiftMapContainerWitness_iff _).mp h
  exact (eval_boundedInternalSetShiftMapContainerWitness_iff _).mpr
    ⟨A,hCD _ hA,T,hCD _ hT,N,hCD _ hN,U,hCD _ hU,hBody⟩

variable [Nonempty V] [V ⊧ₘ* 𝗭]

theorem boundedInternalSetShiftMapContainerWitness_sound {w X n t C : V}
    (h : V ⊧/![w,X,n,t,C] boundedInternalSetShiftMapContainerWitness) :
    w = internalSetShiftMap X n t := by
  obtain ⟨_A,_hA,_T,_hT,_N,_hN,_U,_hU,hBody⟩ :=
    (eval_boundedInternalSetShiftMapContainerWitness_iff _).mp h
  exact boundedInternalSetShiftMapWitness_sound hBody

variable [V ⊧ₘ* 𝗭𝗙]

theorem exists_hf_boundedInternalSetShiftMapContainerWitness {X n t : V}
    (hX : X ∈ cumulativeHierarchy (ω : V)) (hn : n ∈ cumulativeHierarchy (ω : V))
    (ht : t ∈ cumulativeHierarchy (ω : V)) :
    ∃ C ∈ cumulativeHierarchy (ω : V),
      V ⊧/![internalSetShiftMap X n t,X,n,t,C] boundedInternalSetShiftMapContainerWitness := by
  obtain ⟨D,hD,T,hT,N,hN,U,hU,hBody⟩ := exists_hf_boundedInternalSetShiftMapWitness hX hn ht
  let values : Fin 4 → V := ![D,T,N,U]
  have hValues : ∀ i, values i ∈ cumulativeHierarchy (ω : V) := by
    simp only [Fin.forall_fin_succ]
    exact ⟨hD,hT,hN,hU,fun i ↦ Fin.elim0 i⟩
  let C := quoteInternalFiniteSet values Finset.univ
  have hC : C ∈ cumulativeHierarchy (ω : V) :=
    (quoteInternalFiniteSet_isFinite values Finset.univ).mem_cumulativeHierarchy_omega (by
      intro z hz
      obtain ⟨i,_hi,rfl⟩ := mem_quoteInternalFiniteSet.mp hz
      exact hValues i)
  have hMem (i : Fin 4) : values i ∈ C := mem_quoteInternalFiniteSet.mpr ⟨i,Finset.mem_univ i,rfl⟩
  exact ⟨C,hC,(eval_boundedInternalSetShiftMapContainerWitness_iff _).mpr
    ⟨D,hMem 0,T,hMem 1,N,hMem 2,U,hMem 3,hBody⟩⟩

theorem internalSetShiftMap_eq_iff_hf_container_certificate {X n t : V}
    (hX : X ∈ cumulativeHierarchy (ω : V)) (hn : n ∈ cumulativeHierarchy (ω : V))
    (ht : t ∈ cumulativeHierarchy (ω : V)) (w : V) :
    w = internalSetShiftMap X n t ↔ ∃ C ∈ cumulativeHierarchy (ω : V),
      V ⊧/![w,X,n,t,C] boundedInternalSetShiftMapContainerWitness := by
  constructor
  · rintro rfl
    exact exists_hf_boundedInternalSetShiftMapContainerWitness hX hn ht
  · rintro ⟨_C,_hC,h⟩
    exact boundedInternalSetShiftMapContainerWitness_sound h

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem eval_boundedEnumeratorGraphCore_iff (φ : Semisentence ℒₛₑₜ 6)
    (e : Fin 17 → V) :
    V ⊧/e (boundedInternalSetEnumeratorGraphCore φ) ↔
      e 10 = succ (e 13) ∧ e 9 = (0 : V) ∧ e 8 = internalSetBvar (e 9) ∧
      (V ⊧/![e 7,e 12,e 13,e 15,e 16] boundedInternalSetShiftMapContainerWitness) ∧
      (V ⊧/![e 6,e 12,e 10,e 8,e 7,e 16] (boundedInternalSetEnumeratorMemWitness φ)) ∧
      (V ⊧/![e 5,e 14,e 6,e 16] boundedInternalSetMembershipBallWitness) ∧
      (V ⊧/![e 4,e 14,e 16] boundedInternalSetTermShiftContainerWitness) ∧
      e 3 = (1 : V) ∧ e 2 = internalSetNRel (e 3) (e 8) (e 4) ∧
      (V ⊧/![e 1,e 12,e 13,e 15,e 2,e 16] φ) ∧
      (V ⊧/![e 0,e 1,e 16] boundedInternalSetNegContainerWitness) ∧
      e 11 = internalSetAnd (e 5) (e 0) := by
  simp only [boundedInternalSetEnumeratorGraphCore,LogicalConnective.HomClass.map_and,
    LogicalConnective.Prop.and_eq,Semiformula.eval_substs,val_terms_cons,val_terms_nil,
    Semiterm.val_bvar,eval_boundedInsertGraph_iff,eval_boundedNumeralGraph_iff,
    eval_boundedTaggedKPairGraph_iff,eval_boundedInternalSetNRelGraph_iff,
    eval_boundedInternalSetAndGraph_iff,SetTheory.succ,internalSetBvar,cast_zero_def,cast_one_def]

omit [V ⊧ₘ* 𝗭𝗙] in
theorem eval_boundedInternalSetEnumeratorGraphWitness_iff
    (φ : Semisentence ℒₛₑₜ 6) (e : Fin 6 → V) :
    V ⊧/e (boundedInternalSetEnumeratorGraphWitness φ) ↔
      ∃ N ∈ e 5, ∃ z0 ∈ e 5, ∃ b ∈ e 5, ∃ s ∈ e 5, ∃ q ∈ e 5,
        ∃ A ∈ e 5, ∃ sz ∈ e 5, ∃ o ∈ e 5, ∃ r ∈ e 5, ∃ v ∈ e 5, ∃ w ∈ e 5,
          N = succ (e 2) ∧ z0 = (0 : V) ∧ b = internalSetBvar z0 ∧
          (V ⊧/![s,e 1,e 2,e 4,e 5] boundedInternalSetShiftMapContainerWitness) ∧
          (V ⊧/![q,e 1,N,b,s,e 5] (boundedInternalSetEnumeratorMemWitness φ)) ∧
          (V ⊧/![A,e 3,q,e 5] boundedInternalSetMembershipBallWitness) ∧
          (V ⊧/![sz,e 3,e 5] boundedInternalSetTermShiftContainerWitness) ∧
          o = (1 : V) ∧ r = internalSetNRel o b sz ∧
          (V ⊧/![v,e 1,e 2,e 4,r,e 5] φ) ∧
          (V ⊧/![w,v,e 5] boundedInternalSetNegContainerWitness) ∧
          e 0 = internalSetAnd A w := by
  simp only [boundedInternalSetEnumeratorGraphWitness,eval_membershipBex,
    Semiterm.val_bvar,Matrix.cons_val,eval_boundedEnumeratorGraphCore_iff]

attribute [local irreducible] boundedInternalSetEnumeratorGraphWitness

variable {k : V} {E : V → V → V → V → V} {φ : Semisentence ℒₛₑₜ 6}

theorem boundedInternalSetEnumeratorGraphWitness_sound
    (hP : IsInternalSetEnumeratorProduction k E φ) {y X n z t C : V}
    (h : V ⊧/![y,X,n,z,t,C] (boundedInternalSetEnumeratorGraphWitness φ)) :
    y = internalSetEnumeratorGraph E X n z t := by
  have hData := (eval_boundedInternalSetEnumeratorGraphWitness_iff _ _).mp h
  dsimp only [Matrix.cons_val] at hData
  obtain ⟨N,_hN,z0,_hz0,b,_hb,s,_hs,q,_hq,A,_hA,sz,_hsz,o,_ho,r,_hr,v,_hv,w,_hw,
      rfl,rfl,rfl,hS,hM,hA,hZS,rfl,rfl,hV,hW,hy⟩ := hData
  have hs := boundedInternalSetShiftMapContainerWitness_sound hS
  have hq := boundedInternalSetEnumeratorMemWitness_sound hP hM
  have hA := boundedInternalSetMembershipBallWitness_sound hA
  have hsz := boundedInternalSetTermShiftContainerWitness_sound hZS
  have hv := hP.sound hV
  have hw := (boundedInternalSetNegContainerWitness_sound hW).2
  simpa only [internalSetEnumeratorGraph,hs,hq,hA,hsz,hv,hw] using hy

theorem boundedInternalSetEnumeratorGraphWitness_mono_support
    (hP : IsInternalSetEnumeratorProduction k E φ) {y X n z t C D : V}
    (hCD : C ⊆ D)
    (h : V ⊧/![y,X,n,z,t,C] (boundedInternalSetEnumeratorGraphWitness φ)) :
    V ⊧/![y,X,n,z,t,D] (boundedInternalSetEnumeratorGraphWitness φ) := by
  have hData := (eval_boundedInternalSetEnumeratorGraphWitness_iff _ _).mp h
  dsimp only [Matrix.cons_val] at hData
  obtain ⟨N,hN,z0,hz0,b,hb,s,hs,q,hq,A,hA,sz,hsz,o,ho,r,hr,v,hv,w,hw,
      hNEq,h0,hbEq,hS,hM,hAeq,hZS,h1,hrEq,hV,hW,hy⟩ := hData
  apply (eval_boundedInternalSetEnumeratorGraphWitness_iff _ ![y,X,n,z,t,D]).mpr
  dsimp only [Matrix.cons_val]
  exact ⟨N,hCD _ hN,z0,hCD _ hz0,b,hCD _ hb,s,hCD _ hs,q,hCD _ hq,A,hCD _ hA,
    sz,hCD _ hsz,o,hCD _ ho,r,hCD _ hr,v,hCD _ hv,w,hCD _ hw,hNEq,h0,hbEq,
    boundedInternalSetShiftMapContainerWitness_mono_support hCD hS,
    boundedInternalSetEnumeratorMemWitness_mono_support hP hCD hM,
    boundedInternalSetMembershipBallWitness_mono_support hCD hAeq,
    boundedInternalSetTermShiftContainerWitness_mono_support hCD hZS,h1,hrEq,hP.mono hCD hV,
    boundedInternalSetNegContainerWitness_mono_support hCD hW,hy⟩

private theorem graph_certificate_names_hf {X : V}
    (hX : X ∈ cumulativeHierarchy (ω : V)) : X ⊆ cumulativeHierarchy (ω : V) :=
  fun x hx ↦ (cumulativeHierarchy_isTransitive IsOrdinal.ω).transitive X hX x hx

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem graph_certificate_zero {X n : V} (hn : n ∈ (ω : V)) :
    IsInternalSetTerm X (succ n) (internalSetBvar (0 : V)) := by
  apply isInternalSetTerm_bvar_iff.mpr
  refine ⟨ω_succ_closed hn,?_⟩
  letI := IsOrdinal.nat hn
  have h : (∅ : V) ∈ succ n := IsOrdinal.empty_mem_iff_nonempty.mpr ⟨n,mem_succ_self n⟩
  simpa only [zero_def] using h

private theorem graph_certificate_finite_hf {m : ℕ} (v : Fin m → V)
    (hv : ∀ i, v i ∈ cumulativeHierarchy (ω : V)) :
    quoteInternalFiniteSet v Finset.univ ∈ cumulativeHierarchy (ω : V) :=
  (quoteInternalFiniteSet_isFinite v Finset.univ).mem_cumulativeHierarchy_omega (by
    intro x hx
    obtain ⟨i,_hi,rfl⟩ := mem_quoteInternalFiniteSet.mp hx
    exact hv i)

/-- The actual supplied map being HF is enough to construct the shifted
map certificate. No native arity assumption or semantic operation is
needed in this more general completion statement. -/
theorem internalSetEnumeratorGraph_complete_of_mapHF
    (hP : IsInternalSetEnumeratorProduction k E φ) {X n z t : V}
    (hX : X ∈ cumulativeHierarchy (ω : V)) (hz : IsInternalSetTerm X n z)
    (ht : t ∈ internalSetTerms X n ^ k) (htHF : t ∈ cumulativeHierarchy (ω : V)) :
    internalSetEnumeratorGraph E X n z t ∈ cumulativeHierarchy (ω : V) ∧
      ∃ C ∈ cumulativeHierarchy (ω : V),
        V ⊧/![internalSetEnumeratorGraph E X n z t,X,n,z,t,C]
          (boundedInternalSetEnumeratorGraphWitness φ) := by
  let N := succ n
  let b := internalSetBvar (0 : V)
  let s := internalSetShiftMap X n t
  let q := internalSetEnumeratorMem E X N b s
  let A := internalSetMembershipBall z q
  let sz := internalSetTermShift z
  let r := internalSetNRel (1 : V) b sz
  let v := E X n t r
  let w := internalSetNeg v
  have hNames := graph_certificate_names_hf hX
  have hnHF := mem_cumulativeHierarchy_omega_of_mem_omega hz.1
  have hNω : N ∈ (ω : V) := ω_succ_closed hz.1
  have hN : N ∈ cumulativeHierarchy (ω : V) := mem_cumulativeHierarchy_omega_of_mem_omega hNω
  have h0 : (0 : V) ∈ cumulativeHierarchy (ω : V) :=
    mem_cumulativeHierarchy_omega_of_mem_omega zero_mem_ω
  have h1 : (1 : V) ∈ cumulativeHierarchy (ω : V) :=
    mem_cumulativeHierarchy_omega_of_mem_omega one_mem_ω
  have hbTerm : IsInternalSetTerm X N b := graph_certificate_zero hz.1
  have hb : b ∈ cumulativeHierarchy (ω : V) := hbTerm.mem_cumulativeHierarchy_omega_of_free_codes hNames
  have hzHF := hz.mem_cumulativeHierarchy_omega_of_free_codes hNames
  have hszTerm : IsInternalSetTerm X N sz := hz.shift
  have hsz : sz ∈ cumulativeHierarchy (ω : V) := hszTerm.mem_cumulativeHierarchy_omega_of_free_codes hNames
  have hs : s ∈ cumulativeHierarchy (ω : V) :=
    internalSetShiftMap_mem_cumulativeHierarchy_omega hX hnHF htHF
  have hsTyped : s ∈ internalSetTerms X N ^ k := internalSetShiftMap_mem_function ht
  obtain ⟨hq,CM,hCM,hM⟩ := internalSetEnumeratorMem_complete hP hX hbTerm hsTyped
  have hA : A ∈ cumulativeHierarchy (ω : V) :=
    internalSetMembershipBall_mem_cumulativeHierarchy_omega hzHF hq
  have hrTerm : IsInternalSetFormula X N r :=
    isInternalSetFormula_nrel_iff.mpr ⟨hNω,by simp,hbTerm,hszTerm⟩
  have hr : r ∈ cumulativeHierarchy (ω : V) := hrTerm.mem_cumulativeHierarchy_omega_of_free_codes hNames
  obtain ⟨hv,CE,hCE,hE⟩ := hP.complete hX ht hrTerm
  have hw : w ∈ cumulativeHierarchy (ω : V) := internalSetNeg_mem_cumulativeHierarchy_omega hv
  have hOutput : internalSetEnumeratorGraph E X n z t ∈ cumulativeHierarchy (ω : V) :=
    internalSetAnd_mem_cumulativeHierarchy_omega hA hw
  obtain ⟨CS,hCS,hS⟩ := exists_hf_boundedInternalSetShiftMapContainerWitness hX hnHF htHF
  obtain ⟨CA,hCA,hBall⟩ := exists_hf_boundedInternalSetMembershipBallWitness hzHF hq
  obtain ⟨CZ,hCZ,hShift⟩ := exists_hf_boundedInternalSetTermShiftContainerWitness hzHF
  obtain ⟨CW,hCW,hNeg⟩ := exists_hf_boundedInternalSetNegContainerWitness hv
  let supports : Fin 6 → V := ![CS,CM,CA,CZ,CE,CW]
  have hSupports : ∀ i, supports i ∈ cumulativeHierarchy (ω : V) := by
    simp only [Fin.forall_fin_succ]
    exact ⟨hCS,hCM,hCA,hCZ,hCE,hCW,fun i ↦ Fin.elim0 i⟩
  let values : Fin 11 → V := ![N,0,b,s,q,A,sz,1,r,v,w]
  have hValues : ∀ i, values i ∈ cumulativeHierarchy (ω : V) := by
    simp only [Fin.forall_fin_succ]
    exact ⟨hN,h0,hb,hs,hq,hA,hsz,h1,hr,hv,hw,fun i ↦ Fin.elim0 i⟩
  let U := quoteInternalFiniteSet supports Finset.univ
  let S := quoteInternalFiniteSet values Finset.univ
  let C := (⋃ˢ U) ∪ S
  have hC : C ∈ cumulativeHierarchy (ω : V) :=
    isLimitOrdinal_omega.union_mem_cumulativeHierarchy
      (isLimitOrdinal_omega.sUnion_mem_cumulativeHierarchy
        (graph_certificate_finite_hf supports hSupports))
      (graph_certificate_finite_hf values hValues)
  have hSub (i : Fin 6) : supports i ⊆ C := fun x hx ↦
    mem_union_iff.mpr (.inl (mem_sUnion_iff.mpr
      ⟨supports i,mem_quoteInternalFiniteSet.mpr ⟨i,Finset.mem_univ i,rfl⟩,hx⟩))
  have hMem (i : Fin 11) : values i ∈ C :=
    mem_union_iff.mpr (.inr (mem_quoteInternalFiniteSet.mpr ⟨i,Finset.mem_univ i,rfl⟩))
  refine ⟨hOutput,C,hC,?_⟩
  apply (eval_boundedInternalSetEnumeratorGraphWitness_iff _
    ![internalSetEnumeratorGraph E X n z t,X,n,z,t,C]).mpr
  dsimp only [Matrix.cons_val]
  exact ⟨N,hMem 0,0,hMem 1,b,hMem 2,s,hMem 3,q,hMem 4,A,hMem 5,
    sz,hMem 6,1,hMem 7,r,hMem 8,v,hMem 9,w,hMem 10,rfl,rfl,rfl,
    boundedInternalSetShiftMapContainerWitness_mono_support (hSub 0) hS,
    boundedInternalSetEnumeratorMemWitness_mono_support hP (hSub 1) hM,
    boundedInternalSetMembershipBallWitness_mono_support (hSub 2) hBall,
    boundedInternalSetTermShiftContainerWitness_mono_support (hSub 3) hShift,rfl,rfl,
    hP.mono (hSub 4) hE,boundedInternalSetNegContainerWitness_mono_support (hSub 5) hNeg,rfl⟩

/-- Finite native arity supplies the required actual mapHF bound.
The arity is not identified with an externally standard natural. -/
theorem internalSetEnumeratorGraph_complete
    (hP : IsInternalSetEnumeratorProduction k E φ) (hk : k ∈ (ω : V))
    {X n z t : V} (hX : X ∈ cumulativeHierarchy (ω : V))
    (hz : IsInternalSetTerm X n z) (ht : t ∈ internalSetTerms X n ^ k) :
    internalSetEnumeratorGraph E X n z t ∈ cumulativeHierarchy (ω : V) ∧
      ∃ C ∈ cumulativeHierarchy (ω : V),
        V ⊧/![internalSetEnumeratorGraph E X n z t,X,n,z,t,C]
          (boundedInternalSetEnumeratorGraphWitness φ) :=
  internalSetEnumeratorGraph_complete_of_mapHF hP hX hz ht
    (internalSetTypedTermMap_mem_cumulativeHierarchy_omega hX hk ht)

theorem internalSetEnumeratorGraph_mem_cumulativeHierarchy_omega
    (hP : IsInternalSetEnumeratorProduction k E φ) (hk : k ∈ (ω : V))
    {X n z t : V} (hX : X ∈ cumulativeHierarchy (ω : V))
    (hz : IsInternalSetTerm X n z) (ht : t ∈ internalSetTerms X n ^ k) :
    internalSetEnumeratorGraph E X n z t ∈ cumulativeHierarchy (ω : V) :=
  (internalSetEnumeratorGraph_complete hP hk hX hz ht).1

theorem exists_hf_boundedInternalSetEnumeratorGraphWitness
    (hP : IsInternalSetEnumeratorProduction k E φ) (hk : k ∈ (ω : V))
    {X n z t : V} (hX : X ∈ cumulativeHierarchy (ω : V))
    (hz : IsInternalSetTerm X n z) (ht : t ∈ internalSetTerms X n ^ k) :
    ∃ C ∈ cumulativeHierarchy (ω : V),
      V ⊧/![internalSetEnumeratorGraph E X n z t,X,n,z,t,C]
        (boundedInternalSetEnumeratorGraphWitness φ) :=
  (internalSetEnumeratorGraph_complete hP hk hX hz ht).2

theorem internalSetEnumeratorGraph_eq_iff_hf_bounded_certificate
    (hP : IsInternalSetEnumeratorProduction k E φ) (hk : k ∈ (ω : V))
    {X n z t : V} (hX : X ∈ cumulativeHierarchy (ω : V))
    (hz : IsInternalSetTerm X n z) (ht : t ∈ internalSetTerms X n ^ k) (y : V) :
    y = internalSetEnumeratorGraph E X n z t ↔ ∃ C ∈ cumulativeHierarchy (ω : V),
      V ⊧/![y,X,n,z,t,C] (boundedInternalSetEnumeratorGraphWitness φ) := by
  constructor
  · rintro rfl
    exact exists_hf_boundedInternalSetEnumeratorGraphWitness hP hk hX hz ht
  · rintro ⟨_C,_hC,h⟩
    exact boundedInternalSetEnumeratorGraphWitness_sound hP h

/-- Grammar is supplied separately by the deterministic enumerator's
existing semantic contract, not inferred from the production contract. -/
theorem boundedInternalSetEnumeratorGraphWitness_output_bounded {F : V → V}
    (hP : IsInternalSetEnumeratorProduction k E φ)
    (hE : IsInternalSetDeterministicEnumerator k F E) {y X n z t C : V}
    (h : V ⊧/![y,X,n,z,t,C] (boundedInternalSetEnumeratorGraphWitness φ))
    (hz : IsInternalSetTerm X n z) (ht : t ∈ internalSetTerms X n ^ k) :
    IsInternalBoundedFormula X n y := by
  rw [boundedInternalSetEnumeratorGraphWitness_sound hP h]
  exact hE.graph_bounded hz ht

/-- The accepted literal graph expresses actual full ambient equality
when the supplied enumerator also has its independent semantic contract.
No definability assumption on E or the operation F is used. -/
theorem eval_internalSetEnumeratorGraph_of_production_certificate {F : V → V}
    (hP : IsInternalSetEnumeratorProduction k E φ)
    (hE : IsInternalSetDeterministicEnumerator k F E) {y X n z t C M ε v : V}
    (h : V ⊧/![y,X,n,z,t,C] (boundedInternalSetEnumeratorGraphWitness φ))
    (hz : IsInternalSetTerm X n z) (ht : t ∈ internalSetTerms X n ^ k)
    (hM : IsTransitive M) (hC : IsClosedUnderGodelOperations (fun x ↦ x ∈ M))
    (hε : ε ∈ M ^ X) (hv : IsInternalAssignment M n v) :
    InternalSetEval M X ε v y ↔
      internalSetTermValue ε v z = F (internalSetSubstitutionValues M ε v t) := by
  rw [boundedInternalSetEnumeratorGraphWitness_sound hP h]
  exact hE.graph_eval hz ht hM hC hε hv

end LO.FirstOrder.SetTheory
