module

public import Foundation.FirstOrder.SetTheory.InternalSetSubstStateBounded
public import Foundation.FirstOrder.SetTheory.InternalSetGuardedElimination
public import Foundation.FirstOrder.SetTheory.FiniteSetQuotation
import Mathlib.Tactic.FinCases

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- Normalize the eleven unchanged state witnesses into a common outer
support, in order value,packed iteration seed,depth,support. Inner finite
iteration supports remain literal registers and are never enlarged. -/
def boundedInternalSetSubstStateContainerWitness : Semisentence ℒₛₑₜ 4 :=
  membershipBex #3 (membershipBex #4 (membershipBex #5
    (membershipBex #6 (membershipBex #7 (membershipBex #8
      (membershipBex #9 (membershipBex #10 (membershipBex #11
        (membershipBex #12 (membershipBex #13
          (boundedInternalSetSubstStateWitness.subst
            ![#11,#12,#13,#10,#9,#8,#7,#6,#5,#4,#3,#2,#1,#0])))))))))))

theorem boundedInternalSetSubstStateContainerWitness_membershipBounded :
    IsMembershipBounded boundedInternalSetSubstStateContainerWitness :=
  .bex #3 (.bex #4 (.bex #5 (.bex #6 (.bex #7 (.bex #8
    (.bex #9 (.bex #10 (.bex #11 (.bex #12 (.bex #13
      (boundedInternalSetSubstStateWitness_membershipBounded.subst _)))))))))))

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

omit [Nonempty V] [V ⊧ₘ* 𝗭] in
@[simp] theorem eval_boundedInternalSetSubstStateContainerWitness_iff (e : Fin 4 → V) :
    V ⊧/e boundedInternalSetSubstStateContainerWitness ↔
      ∃ Y ∈ e 3, ∃ m ∈ e 3, ∃ b ∈ e 3, ∃ f ∈ e 3,
        ∃ t ∈ e 3, ∃ u ∈ e 3, ∃ r ∈ e 3, ∃ a ∈ e 3,
          ∃ h ∈ e 3, ∃ K ∈ e 3, ∃ U ∈ e 3,
            V ⊧/![e 0,e 1,e 2,Y,m,b,f,t,u,r,a,h,K,U] boundedInternalSetSubstStateWitness := by
  have hInner (ρ : Fin 15 → V) :
      V ⊧/ρ (boundedInternalSetSubstStateWitness.subst
          ![#11,#12,#13,#10,#9,#8,#7,#6,#5,#4,#3,#2,#1,#0]) ↔
        V ⊧/![ρ 11,ρ 12,ρ 13,ρ 10,ρ 9,ρ 8,ρ 7,ρ 6,ρ 5,ρ 4,ρ 3,ρ 2,ρ 1,ρ 0]
          boundedInternalSetSubstStateWitness := by
    rw [Semiformula.eval_substs]
    have hEnv : (fun i ↦ (![#11,#12,#13,#10,#9,#8,#7,#6,#5,#4,#3,#2,#1,#0] i :
        Semiterm ℒₛₑₜ Empty 15).valm V ρ Empty.elim) =
        ![ρ 11,ρ 12,ρ 13,ρ 10,ρ 9,ρ 8,ρ 7,ρ 6,ρ 5,ρ 4,ρ 3,ρ 2,ρ 1,ρ 0] := by
      funext i
      fin_cases i <;> rfl
    rw [hEnv]
  simp only [boundedInternalSetSubstStateContainerWitness,eval_membershipBex,
    Semiterm.val_bvar,Matrix.cons_val,hInner]

attribute [local irreducible] boundedInternalSetSubstStateContainerWitness

omit [Nonempty V] [V ⊧ₘ* 𝗭] in
theorem boundedInternalSetSubstStateContainerWitness_mono_support {v s d C D : V}
    (hCD : C ⊆ D) (h : V ⊧/![v,s,d,C] boundedInternalSetSubstStateContainerWitness) :
    V ⊧/![v,s,d,D] boundedInternalSetSubstStateContainerWitness := by
  obtain ⟨Y,hY,m,hm,b,hb,f,hf,t,ht,u,hu,r,hr,a,ha,H,hH,K,hK,U,hU,hState⟩ :=
    (eval_boundedInternalSetSubstStateContainerWitness_iff _).mp h
  exact (eval_boundedInternalSetSubstStateContainerWitness_iff _).mpr
    ⟨Y,hCD _ hY,m,hCD _ hm,b,hCD _ hb,f,hCD _ hf,t,hCD _ ht,u,hCD _ hu,
      r,hCD _ hr,a,hCD _ ha,H,hCD _ hH,K,hCD _ hK,U,hCD _ hU,hState⟩

variable [V ⊧ₘ* 𝗭𝗙]

theorem boundedInternalSetSubstStateContainerWitness_sound {v s d C : V}
    (h : V ⊧/![v,s,d,C] boundedInternalSetSubstStateContainerWitness) :
    IsInternalSetSubstStateValue v s d := by
  obtain ⟨Y,_hY,m,_hm,b,_hb,f,_hf,t,_ht,u,_hu,r,_hr,a,_ha,H,_hH,K,_hK,U,_hU,hState⟩ :=
    (eval_boundedInternalSetSubstStateContainerWitness_iff _).mp h
  exact boundedInternalSetSubstStateWitness_sound hState

private theorem guarded_state_finite_hf {j : ℕ} (a : Fin j → V)
    (ha : ∀ i, a i ∈ cumulativeHierarchy (ω : V)) :
    quoteInternalFiniteSet a Finset.univ ∈ cumulativeHierarchy (ω : V) :=
  (quoteInternalFiniteSet_isFinite a Finset.univ).mem_cumulativeHierarchy_omega (by
    intro x hx
    obtain ⟨i,_hi,rfl⟩ := mem_quoteInternalFiniteSet.mp hx
    exact ha i)

theorem exists_hf_boundedInternalSetSubstStateContainerWitness {s d : V}
    (hs : s ∈ cumulativeHierarchy (ω : V)) (hd : d ∈ (ω : V)) :
    ∃ C ∈ cumulativeHierarchy (ω : V),
      V ⊧/![internalSetSubstState (kpair.π₁ s) (kpair.π₁ (kpair.π₂ s))
        (kpair.π₁ (kpair.π₂ (kpair.π₂ s))) (kpair.π₂ (kpair.π₂ (kpair.π₂ s))) d,s,d,C]
          boundedInternalSetSubstStateContainerWitness := by
  obtain ⟨Y,hY,m,hm,b,hb,f,hf,t,ht,u,hu,r,hr,a,ha,H,hH,K,hK,U,hU,hState⟩ :=
    exists_hf_boundedInternalSetSubstStateWitness hs hd
  let values : Fin 11 → V := ![Y,m,b,f,t,u,r,a,H,K,U]
  have hValues : ∀ i, values i ∈ cumulativeHierarchy (ω : V) := by
    simp only [Fin.forall_fin_succ]
    exact ⟨hY,hm,hb,hf,ht,hu,hr,ha,hH,hK,hU,fun i ↦ Fin.elim0 i⟩
  let C := quoteInternalFiniteSet values Finset.univ
  have hMem (i : Fin 11) : values i ∈ C :=
    mem_quoteInternalFiniteSet.mpr ⟨i,Finset.mem_univ i,rfl⟩
  refine ⟨C,guarded_state_finite_hf values hValues,?_⟩
  exact (eval_boundedInternalSetSubstStateContainerWitness_iff _).mpr
    ⟨Y,hMem 0,m,hMem 1,b,hMem 2,f,hMem 3,t,hMem 4,u,hMem 5,r,hMem 6,a,hMem 7,
      H,hMem 8,K,hMem 9,U,hMem 10,hState⟩

/-- Simultaneous actual context and argument-map production. Arguments
are N,T,q,d,C. Only the ordinary-name/context/map tail of q is stored:
the distinguished hole name is not required to be HF. -/
def boundedInternalSetGuardedStateWitness : Semisentence ℒₛₑₜ 5 :=
  membershipBex #4 (membershipBex #5 (membershipBex #6
    (membershipBex #7 (membershipBex #8 (membershipBex #9
      (membershipBex #10 (membershipBex #11 (membershipBex #12
        (membershipBex #13 (membershipBex #14
          (boundedPi2Graph #10 #13 ⋏ boundedPi1Graph #9 #10 ⋏
            boundedPi2Graph #8 #10 ⋏ boundedPi1Graph #7 #8 ⋏
            boundedPi2Graph #6 #8 ⋏ boundedNumeralGraph 0 #5 ⋏
            boundedKPairGraph #4 #5 #6 ⋏ boundedKPairGraph #3 #7 #4 ⋏
            boundedKPairGraph #2 #9 #3 ⋏
            boundedInternalSetSubstStateContainerWitness.subst ![#1,#2,#14,#15] ⋏
            boundedPi2Graph #0 #1 ⋏ boundedPi1Graph #11 #1 ⋏ boundedPi2Graph #12 #0)))))))))))

theorem boundedInternalSetGuardedStateWitness_membershipBounded :
    IsMembershipBounded boundedInternalSetGuardedStateWitness :=
  .bex #4 (.bex #5 (.bex #6 (.bex #7 (.bex #8 (.bex #9
    (.bex #10 (.bex #11 (.bex #12 (.bex #13 (.bex #14
      (.and (boundedPi2Graph_membershipBounded _ _)
        (.and (boundedPi1Graph_membershipBounded _ _)
          (.and (boundedPi2Graph_membershipBounded _ _)
            (.and (boundedPi1Graph_membershipBounded _ _)
              (.and (boundedPi2Graph_membershipBounded _ _)
                (.and (boundedNumeralGraph_membershipBounded _ _)
                  (.and (boundedKPairGraph_membershipBounded _ _ _)
                    (.and (boundedKPairGraph_membershipBounded _ _ _)
                      (.and (boundedKPairGraph_membershipBounded _ _ _)
                        (.and (boundedInternalSetSubstStateContainerWitness_membershipBounded.subst _)
                          (.and (boundedPi2Graph_membershipBounded _ _)
                            (.and (boundedPi1Graph_membershipBounded _ _)
                              (boundedPi2Graph_membershipBounded _ _)))))))))))))))))))))))

omit [V ⊧ₘ* 𝗭𝗙] in
@[simp] theorem eval_boundedInternalSetGuardedStateWitness_iff (e : Fin 5 → V) :
    V ⊧/e boundedInternalSetGuardedStateWitness ↔
      ∃ A ∈ e 4, ∃ X ∈ e 4, ∃ B ∈ e 4, ∃ n ∈ e 4, ∃ t ∈ e 4,
        ∃ z ∈ e 4, ∃ P ∈ e 4, ∃ R ∈ e 4, ∃ a ∈ e 4, ∃ v ∈ e 4, ∃ J ∈ e 4,
          A = kpair.π₂ (e 2) ∧ X = kpair.π₁ A ∧ B = kpair.π₂ A ∧
            n = kpair.π₁ B ∧ t = kpair.π₂ B ∧ z = (0 : V) ∧
            P = ⟨z,t⟩ₖ ∧ R = ⟨n,P⟩ₖ ∧ a = ⟨X,R⟩ₖ ∧
            (V ⊧/![v,a,e 3,e 4] boundedInternalSetSubstStateContainerWitness) ∧
            J = kpair.π₂ v ∧ e 0 = kpair.π₁ v ∧ e 1 = kpair.π₂ J := by
  have hInner (ρ : Fin 16 → V) :
      V ⊧/ρ (boundedInternalSetSubstStateContainerWitness.subst ![#1,#2,#14,#15]) ↔
        V ⊧/![ρ 1,ρ 2,ρ 14,ρ 15] boundedInternalSetSubstStateContainerWitness := by
    rw [Semiformula.eval_substs]
    have hEnv : (fun i ↦ (![#1,#2,#14,#15] i : Semiterm ℒₛₑₜ Empty 16).valm V ρ Empty.elim) =
        ![ρ 1,ρ 2,ρ 14,ρ 15] := by
      funext i
      fin_cases i <;> rfl
    rw [hEnv]
  simp only [boundedInternalSetGuardedStateWitness,eval_membershipBex,Semiterm.val_bvar,
    Matrix.cons_val,LogicalConnective.HomClass.map_and,LogicalConnective.Prop.and_eq,
    eval_boundedPi1Graph_iff,eval_boundedPi2Graph_iff,eval_boundedNumeralGraph_iff,
    eval_boundedKPairGraph_iff,cast_zero_def,hInner]

attribute [local irreducible] boundedInternalSetGuardedStateWitness

theorem boundedInternalSetGuardedStateWitness_sound {N T q d C : V}
    (h : V ⊧/![N,T,q,d,C] boundedInternalSetGuardedStateWitness) :
    d ∈ (ω : V) ∧ N = internalSetGuardedEliminationContextAt q d ∧
      T = internalSetGuardedEliminationTermsAt q d := by
  have hData := (eval_boundedInternalSetGuardedStateWitness_iff _).mp h
  dsimp only [Matrix.cons_val] at hData
  obtain ⟨A,_hA,X,_hX,B,_hB,n,_hn,t,_ht,z,_hz,P,_hP,R,_hR,a,_ha,v,_hv,J,_hJ,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,hState,rfl,hN,hT⟩ := hData
  have hValue := boundedInternalSetSubstStateContainerWitness_sound hState
  simp only [IsInternalSetSubstStateValue,kpair.π₁_kpair,kpair.π₂_kpair] at hValue
  refine ⟨hValue.1,?_,?_⟩
  · simpa only [hValue.2,internalSetGuardedEliminationContextAt,internalSetSubstContextAt] using hN
  · simpa only [hValue.2,internalSetGuardedEliminationTermsAt,internalSetSubstFreeAt] using hT

omit [V ⊧ₘ* 𝗭𝗙] in
theorem boundedInternalSetGuardedStateWitness_mono_support {N T q d C D : V}
    (hCD : C ⊆ D) (h : V ⊧/![N,T,q,d,C] boundedInternalSetGuardedStateWitness) :
    V ⊧/![N,T,q,d,D] boundedInternalSetGuardedStateWitness := by
  have hData := (eval_boundedInternalSetGuardedStateWitness_iff _).mp h
  dsimp only [Matrix.cons_val] at hData
  obtain ⟨A,hA,X,hX,B,hB,n,hn,t,ht,z,hz,P,hP,R,hR,a,ha,v,hv,J,hJ,
    hAEq,hXEq,hBEq,hnEq,htEq,hzEq,hPEq,hREq,haEq,hState,hJEq,hN,hT⟩ := hData
  apply (eval_boundedInternalSetGuardedStateWitness_iff ![N,T,q,d,D]).mpr
  dsimp only [Matrix.cons_val]
  exact ⟨A,hCD _ hA,X,hCD _ hX,B,hCD _ hB,n,hCD _ hn,t,hCD _ ht,z,hCD _ hz,
    P,hCD _ hP,R,hCD _ hR,a,hCD _ ha,v,hCD _ hv,J,hCD _ hJ,
    hAEq,hXEq,hBEq,hnEq,htEq,hzEq,hPEq,hREq,haEq,
    boundedInternalSetSubstStateContainerWitness_mono_support hCD hState,hJEq,hN,hT⟩

/-- Native finite iteration needs only the HF ordinary-data tail, not
HF of the whole seed or its erased hole marker. No external enumeration
of the native depth, choice of certificates, or full omega table is used. -/
theorem internalSetGuardedState_complete {q d : V}
    (hTail : kpair.π₂ q ∈ cumulativeHierarchy (ω : V)) (hd : d ∈ (ω : V)) :
    internalSetGuardedEliminationContextAt q d ∈ cumulativeHierarchy (ω : V) ∧
      internalSetGuardedEliminationTermsAt q d ∈ cumulativeHierarchy (ω : V) ∧
        ∃ C ∈ cumulativeHierarchy (ω : V),
          V ⊧/![internalSetGuardedEliminationContextAt q d,
            internalSetGuardedEliminationTermsAt q d,q,d,C] boundedInternalSetGuardedStateWitness := by
  let A := kpair.π₂ q
  let X := kpair.π₁ A
  let B := kpair.π₂ A
  let n := kpair.π₁ B
  let t := kpair.π₂ B
  let P := (⟨(0 : V),t⟩ₖ : V)
  let R := (⟨n,P⟩ₖ : V)
  let a := (⟨X,R⟩ₖ : V)
  let v := internalSetSubstState X n ∅ t d
  let J := kpair.π₂ v
  have hX : X ∈ cumulativeHierarchy (ω : V) := IsOrdinal.ω.kpair_fst_mem_cumulativeHierarchy hTail
  have hB : B ∈ cumulativeHierarchy (ω : V) := IsOrdinal.ω.kpair_snd_mem_cumulativeHierarchy hTail
  have hn := IsOrdinal.ω.kpair_fst_mem_cumulativeHierarchy hB
  have ht := IsOrdinal.ω.kpair_snd_mem_cumulativeHierarchy hB
  have h0 : (0 : V) ∈ cumulativeHierarchy (ω : V) :=
    mem_cumulativeHierarchy_omega_of_mem_omega zero_mem_ω
  have hP := isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy h0 ht
  have hR := isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy hn hP
  have ha := isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy hX hR
  have hv : v ∈ cumulativeHierarchy (ω : V) :=
    internalSetSubstState_mem_cumulativeHierarchy_omega hX hn
      isLimitOrdinal_omega.empty_mem_cumulativeHierarchy ht hd
  have hJ : J ∈ cumulativeHierarchy (ω : V) := IsOrdinal.ω.kpair_snd_mem_cumulativeHierarchy hv
  have hN : internalSetGuardedEliminationContextAt q d ∈ cumulativeHierarchy (ω : V) := by
    change kpair.π₁ v ∈ cumulativeHierarchy (ω : V)
    exact IsOrdinal.ω.kpair_fst_mem_cumulativeHierarchy hv
  have hT : internalSetGuardedEliminationTermsAt q d ∈ cumulativeHierarchy (ω : V) := by
    change kpair.π₂ J ∈ cumulativeHierarchy (ω : V)
    exact IsOrdinal.ω.kpair_snd_mem_cumulativeHierarchy hJ
  obtain ⟨CS,hCS,hState⟩ := exists_hf_boundedInternalSetSubstStateContainerWitness ha hd
  have hState' : V ⊧/![v,a,d,CS] boundedInternalSetSubstStateContainerWitness := by
    simpa only [a,R,P,kpair.π₁_kpair,kpair.π₂_kpair,zero_def] using hState
  let values : Fin 11 → V := ![A,X,B,n,t,0,P,R,a,v,J]
  have hValues : ∀ i, values i ∈ cumulativeHierarchy (ω : V) := by
    simp only [Fin.forall_fin_succ]
    exact ⟨hTail,hX,hB,hn,ht,h0,hP,hR,ha,hv,hJ,fun i ↦ Fin.elim0 i⟩
  let C := CS ∪ quoteInternalFiniteSet values Finset.univ
  have hC : C ∈ cumulativeHierarchy (ω : V) :=
    isLimitOrdinal_omega.union_mem_cumulativeHierarchy hCS (guarded_state_finite_hf values hValues)
  have hSub : CS ⊆ C := fun x hx ↦ mem_union_iff.mpr (.inl hx)
  have hMem (i : Fin 11) : values i ∈ C :=
    mem_union_iff.mpr (.inr (mem_quoteInternalFiniteSet.mpr ⟨i,Finset.mem_univ i,rfl⟩))
  refine ⟨hN,hT,C,hC,?_⟩
  apply (eval_boundedInternalSetGuardedStateWitness_iff _).mpr
  dsimp only [Matrix.cons_val]
  exact ⟨A,hMem 0,X,hMem 1,B,hMem 2,n,hMem 3,t,hMem 4,0,hMem 5,P,hMem 6,R,hMem 7,
    a,hMem 8,v,hMem 9,J,hMem 10,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    boundedInternalSetSubstStateContainerWitness_mono_support hSub hState',rfl,rfl,rfl⟩

theorem internalSetGuardedState_eq_iff_hf_bounded_certificate {q d N T : V}
    (hTail : kpair.π₂ q ∈ cumulativeHierarchy (ω : V)) (hd : d ∈ (ω : V)) :
    (N = internalSetGuardedEliminationContextAt q d ∧ T = internalSetGuardedEliminationTermsAt q d) ↔
      ∃ C ∈ cumulativeHierarchy (ω : V), V ⊧/![N,T,q,d,C] boundedInternalSetGuardedStateWitness := by
  constructor
  · rintro ⟨rfl,rfl⟩
    exact (internalSetGuardedState_complete hTail hd).2.2
  · rintro ⟨C,_hC,h⟩
    exact (boundedInternalSetGuardedStateWitness_sound h).2

end LO.FirstOrder.SetTheory
