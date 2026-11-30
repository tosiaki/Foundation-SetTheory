module

public import Foundation.FirstOrder.SetTheory.InternalSetNativeIdentityMapCertificates
public import Foundation.FirstOrder.SetTheory.InternalSetBodyTermMapCertificates
public import Foundation.FirstOrder.SetTheory.InternalSetBoundedTemplateCertificates

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- Output,free names,native tail context,substituted term,native body,
common container. All eleven named parsing/map/packing auxiliaries and the
eight sparse-substitution auxiliaries are membership-bounded. -/
def boundedInternalSetBodyInstantiationWitness : Semisentence ℒₛₑₜ 6 :=
  membershipBex #5 (membershipBex #6 (membershipBex #7 (membershipBex #8
    (membershipBex #9 (membershipBex #10 (membershipBex #11 (membershipBex #12
      (membershipBex #13 (membershipBex #14 (membershipBex #15
        (boundedNaturalGraph #13 ⋏
          (boundedInternalSetTermGraph #12 #13 #14 ⋏
            (boundedInsertGraph #10 #13 #13 ⋏
              (boundedInternalSetFormulaWitness.subst ![#12,#10,#15,#9,#8] ⋏
                ((boundedInternalSetTaggedIdentityMap 1).subst ![#7,#12,#6] ⋏
                  (boundedInternalSetBodyTermMap.subst ![#5,#13,#14,#10,#4,#3] ⋏
                    (boundedNumeralGraph 0 #3 ⋏
                      (boundedKPairGraph #2 #5 #7 ⋏
                        (boundedKPairGraph #1 #13 #2 ⋏
                          (boundedKPairGraph #0 #12 #1 ⋏
                            boundedInternalSetSubstContainerWitness.subst ![#11,#0,#15,#3,#16]))))))))))))))))))))

theorem boundedInternalSetBodyInstantiationWitness_membershipBounded :
    IsMembershipBounded boundedInternalSetBodyInstantiationWitness :=
  .bex #5 (.bex #6 (.bex #7 (.bex #8 (.bex #9 (.bex #10 (.bex #11 (.bex #12
    (.bex #13 (.bex #14 (.bex #15
      (.and (boundedNaturalGraph_membershipBounded _)
        (.and (boundedInternalSetTermGraph_membershipBounded _ _ _)
          (.and (boundedInsertGraph_membershipBounded _ _ _)
            (.and (boundedInternalSetFormulaWitness_membershipBounded.subst _)
              (.and ((boundedInternalSetTaggedIdentityMap_membershipBounded 1).subst _)
                (.and (boundedInternalSetBodyTermMap_membershipBounded.subst _)
                  (.and (boundedNumeralGraph_membershipBounded _ _)
                    (.and (boundedKPairGraph_membershipBounded _ _ _)
                      (.and (boundedKPairGraph_membershipBounded _ _ _)
                        (.and (boundedKPairGraph_membershipBounded _ _ _)
                          (boundedInternalSetSubstContainerWitness_membershipBounded.subst _)))))))))))))))))))))

/-- A single actual common container witnesses this native compiler.
Only its leading existential is unrestricted. -/
def internalSetBodyInstantiationVerifier : Semisentence ℒₛₑₜ 5 :=
  ∃⁰ boundedInternalSetBodyInstantiationWitness.subst ![#1,#2,#3,#4,#5,#0]

theorem internalSetBodyInstantiationVerifier_sigmaOne :
    IsLevyFormula 𝚺 1 internalSetBodyInstantiationVerifier :=
  (IsLevyFormula.of_bounded 𝚷
    (boundedInternalSetBodyInstantiationWitness_membershipBounded.subst _)).sigma

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

@[simp] theorem eval_boundedInternalSetBodyInstantiationWitness_iff (e : Fin 6 → V) :
    V ⊧/e boundedInternalSetBodyInstantiationWitness ↔
      ∃ N ∈ e 5, ∃ C ∈ e 5, ∃ U ∈ e 5, ∃ f ∈ e 5, ∃ Rf ∈ e 5,
        ∃ b ∈ e 5, ∃ Rb ∈ e 5, ∃ z ∈ e 5,
          ∃ u ∈ e 5, ∃ v ∈ e 5, ∃ s ∈ e 5,
            e 2 ∈ (ω : V) ∧ IsInternalSetTerm (e 1) (e 2) (e 3) ∧ N = succ (e 2) ∧
            (V ⊧/![e 1,N,e 4,C,U] boundedInternalSetFormulaWitness) ∧
            (V ⊧/![f,e 1,Rf] (boundedInternalSetTaggedIdentityMap 1)) ∧
            (V ⊧/![b,e 2,e 3,N,Rb,z] boundedInternalSetBodyTermMap) ∧
            z = ∅ ∧ u = ⟨b,f⟩ₖ ∧ v = ⟨e 2,u⟩ₖ ∧ s = ⟨e 1,v⟩ₖ ∧
            (V ⊧/![e 0,s,e 4,z,e 5] boundedInternalSetSubstContainerWitness) := by
  have hParse (ρ : Fin 17 → V) :
      V ⊧/ρ (boundedInternalSetFormulaWitness.subst ![#12,#10,#15,#9,#8]) ↔
        V ⊧/![ρ 12,ρ 10,ρ 15,ρ 9,ρ 8] boundedInternalSetFormulaWitness := by
    rw [Semiformula.eval_substs]
    have hEnv : (fun i ↦ (![#12,#10,#15,#9,#8] i :
        Semiterm ℒₛₑₜ Empty 17).valm V ρ Empty.elim) = ![ρ 12,ρ 10,ρ 15,ρ 9,ρ 8] := by
      funext i
      fin_cases i <;> rfl
    rw [hEnv]
  have hFree (ρ : Fin 17 → V) :
      V ⊧/ρ ((boundedInternalSetTaggedIdentityMap 1).subst ![#7,#12,#6]) ↔
        V ⊧/![ρ 7,ρ 12,ρ 6] (boundedInternalSetTaggedIdentityMap 1) := by
    rw [Semiformula.eval_substs]
    have hEnv : (fun i ↦ (![#7,#12,#6] i :
        Semiterm ℒₛₑₜ Empty 17).valm V ρ Empty.elim) = ![ρ 7,ρ 12,ρ 6] := by
      funext i
      fin_cases i <;> rfl
    rw [hEnv]
  have hBound (ρ : Fin 17 → V) :
      V ⊧/ρ (boundedInternalSetBodyTermMap.subst ![#5,#13,#14,#10,#4,#3]) ↔
        V ⊧/![ρ 5,ρ 13,ρ 14,ρ 10,ρ 4,ρ 3] boundedInternalSetBodyTermMap := by
    rw [Semiformula.eval_substs]
    have hEnv : (fun i ↦ (![#5,#13,#14,#10,#4,#3] i :
        Semiterm ℒₛₑₜ Empty 17).valm V ρ Empty.elim) = ![ρ 5,ρ 13,ρ 14,ρ 10,ρ 4,ρ 3] := by
      funext i
      fin_cases i <;> rfl
    rw [hEnv]
  have hSubst (ρ : Fin 17 → V) :
      V ⊧/ρ (boundedInternalSetSubstContainerWitness.subst ![#11,#0,#15,#3,#16]) ↔
        V ⊧/![ρ 11,ρ 0,ρ 15,ρ 3,ρ 16] boundedInternalSetSubstContainerWitness := by
    rw [Semiformula.eval_substs]
    have hEnv : (fun i ↦ (![#11,#0,#15,#3,#16] i :
        Semiterm ℒₛₑₜ Empty 17).valm V ρ Empty.elim) = ![ρ 11,ρ 0,ρ 15,ρ 3,ρ 16] := by
      funext i
      fin_cases i <;> rfl
    rw [hEnv]
  simp [-Defined.eval_iff,boundedInternalSetBodyInstantiationWitness,
    eval_boundedNaturalGraph_iff,eval_boundedInternalSetTermGraph_iff,
    eval_boundedInsertGraph_iff,SetTheory.succ,eval_boundedNumeralGraph_iff,
    eval_boundedKPairGraph_iff,hParse,hFree,hBound,hSubst,zero_def,
    -eval_boundedInternalSetFormulaWitness_iff,-eval_boundedInternalSetTaggedIdentityMap_iff,
    -eval_boundedInternalSetBodyTermMap_iff]

variable [V ⊧ₘ* 𝗭𝗙]

/-- Acceptance computes the unchanged body-substitution operation on
the exact arbitrary native source context and body. -/
theorem boundedInternalSetBodyInstantiationWitness_sound {y X n t p W : V}
    (h : V ⊧/![y,X,n,t,p,W] boundedInternalSetBodyInstantiationWitness) :
    X ∈ cumulativeHierarchy (ω : V) ∧ IsInternalSetTerm X n t ∧
      IsInternalSetFormula X (succ n) p ∧ y = internalSetBoundedInstantiateBody X n t p := by
  obtain ⟨N,_hN,C,_hC,U,_hU,f,_hf,Rf,_hRf,b,_hb,Rb,_hRb,z,_hz,
      u,_hu,v,_hv,s,_hs,_hn,ht,rfl,hParse,hFree,hBound,rfl,rfl,rfl,rfl,hSubst⟩ :=
    (eval_boundedInternalSetBodyInstantiationWitness_iff _).mp h
  have hF : f = internalSetFreeIdentity X := boundedInternalSetFreeIdentityMap_sound hFree
  have hB : b = internalSetTermCons X n n t (internalSetBoundIdentity n) :=
    boundedInternalSetBodyTermMap_sound hBound ht
  obtain ⟨a,_ha,A,_hA,B,_hB,U',_hU',c,_hc,D,_hD,E,_hE,g,_hg,hBody⟩ :=
    (eval_boundedInternalSetSubstContainerWitness_iff _).mp hSubst
  have hResult := boundedInternalSetSubstWitness_sound hBody
  have hSeedHF : (⟨X,⟨n,⟨b,f⟩ₖ⟩ₖ⟩ₖ : V) ∈ cumulativeHierarchy (ω : V) := hResult.1
  have hX : X ∈ cumulativeHierarchy (ω : V) := by
    simpa only [kpair.π₁_kpair] using IsOrdinal.ω.kpair_fst_mem_cumulativeHierarchy hSeedHF
  refine ⟨hX,ht,boundedInternalSetFormulaWitness_sound hParse,?_⟩
  simpa only [internalSetBoundedInstantiateBody,internalSetSubst,internalSetSubstAt,
    hF,hB,zero_def] using hResult.2.2.2

/-- Accepted output has the exact native grammar of body substitution. -/
theorem boundedInternalSetBodyInstantiationWitness_output_formula {y X n t p W : V}
    (h : V ⊧/![y,X,n,t,p,W] boundedInternalSetBodyInstantiationWitness) :
    IsInternalSetFormula X n y := by
  obtain ⟨_hX,ht,hp,rfl⟩ := boundedInternalSetBodyInstantiationWitness_sound h
  exact internalSetBoundedInstantiateBody_formula ht hp

theorem boundedInternalSetBodyInstantiationWitness_output_bounded {y X n t p W : V}
    (h : V ⊧/![y,X,n,t,p,W] boundedInternalSetBodyInstantiationWitness)
    (hp : IsInternalBoundedFormula X (succ n) p) : IsInternalBoundedFormula X n y := by
  obtain ⟨_hX,ht,_hp,rfl⟩ := boundedInternalSetBodyInstantiationWitness_sound h
  exact internalSetBoundedInstantiateBody_bounded ht hp

/-- A bounded certificate for arbitrary native body syntax retains its
exact evaluation. The output code need not be in the semantic carrier. -/
theorem internalSetEval_of_bodyInstantiationWitness {y X n t p W A ε v : V}
    (h : V ⊧/![y,X,n,t,p,W] boundedInternalSetBodyInstantiationWitness)
    (hε : ε ∈ A ^ X) (hv : IsInternalAssignment A n v) :
    InternalSetEval A X ε v y ↔
      InternalSetEval A X ε (assignmentPrepend A n (internalSetTermValue ε v t) v) p := by
  obtain ⟨_hX,ht,hp,rfl⟩ := boundedInternalSetBodyInstantiationWitness_sound h
  exact internalSetEval_boundedInstantiateBody ht hp hε hv


/-- Actual HF certificates for native body instantiation. The source
context may be internally nonstandard. The whole free-name set is HF,
as required by the unchanged sparse-substitution seed. -/
theorem exists_hf_boundedInternalSetBodyInstantiationWitness {X n t p : V}
    (hX : X ∈ cumulativeHierarchy (ω : V)) (ht : IsInternalSetTerm X n t)
    (hp : IsInternalSetFormula X (succ n) p) :
    ∃ W ∈ cumulativeHierarchy (ω : V),
      V ⊧/![internalSetBoundedInstantiateBody X n t p,X,n,t,p,W]
        boundedInternalSetBodyInstantiationWitness := by
  have hn := ht.1
  have hNames : X ⊆ cumulativeHierarchy (ω : V) :=
    fun x hx ↦ (cumulativeHierarchy_isTransitive IsOrdinal.ω).transitive X hX x hx
  have hTerm := ht.mem_cumulativeHierarchy_omega_of_free_codes hNames
  have hpHF := hp.mem_cumulativeHierarchy_omega_of_free_codes hNames
  obtain ⟨C,hC,U,hU,hParse⟩ := hp.exists_hf_bounded_certificate_of_free_codes hNames
  let N := succ n
  let f := internalSetFreeIdentity X
  let Rf := range f
  let b := internalSetTermCons X n n t (internalSetBoundIdentity n)
  let Rb := range b
  let z : V := ∅
  let u : V := ⟨b,f⟩ₖ
  let v : V := ⟨n,u⟩ₖ
  let s : V := ⟨X,v⟩ₖ
  have hN : N ∈ cumulativeHierarchy (ω : V) :=
    mem_cumulativeHierarchy_omega_of_mem_omega (ω_succ_closed hn)
  have hf : f ∈ cumulativeHierarchy (ω : V) :=
    internalSetFreeIdentity_mem_cumulativeHierarchy_omega hX
  have hRf : Rf ∈ cumulativeHierarchy (ω : V) :=
    internalSetFreeIdentity_range_mem_cumulativeHierarchy_omega hX
  have hb : b ∈ cumulativeHierarchy (ω : V) :=
    internalSetBodyTermMap_mem_cumulativeHierarchy_omega hn ht hTerm
  have hRb : Rb ∈ cumulativeHierarchy (ω : V) :=
    internalSetBodyTermMap_range_mem_cumulativeHierarchy_omega hn ht hTerm
  have hz : z ∈ cumulativeHierarchy (ω : V) := isLimitOrdinal_omega.empty_mem_cumulativeHierarchy
  have hu : u ∈ cumulativeHierarchy (ω : V) :=
    isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy hb hf
  have hv : v ∈ cumulativeHierarchy (ω : V) :=
    isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy
      (mem_cumulativeHierarchy_omega_of_mem_omega hn) hu
  have hs : s ∈ cumulativeHierarchy (ω : V) :=
    isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy hX hv
  obtain ⟨a,ha,A,hA,B,hB,U',hU',c,hc,D,hD,E,hE,g,hg,hSubst⟩ :=
    exists_hf_boundedInternalSetSubstWitness hs hpHF zero_mem_ω
  let values : Fin 19 → V := ![N,C,U,f,Rf,b,Rb,z,u,v,s,a,A,B,U',c,D,E,g]
  have hValues : ∀ i, values i ∈ cumulativeHierarchy (ω : V) := by
    simp only [Fin.forall_fin_succ]
    exact ⟨hN,hC,hU,hf,hRf,hb,hRb,hz,hu,hv,hs,ha,hA,hB,hU',hc,hD,hE,hg,
      fun i ↦ Fin.elim0 i⟩
  let W := quoteInternalFiniteSet values Finset.univ
  have hW : W ∈ cumulativeHierarchy (ω : V) :=
    (quoteInternalFiniteSet_isFinite values Finset.univ).mem_cumulativeHierarchy_omega (by
      intro x hx
      obtain ⟨i,_hi,rfl⟩ := mem_quoteInternalFiniteSet.mp hx
      exact hValues i)
  have hMem (i : Fin 19) : values i ∈ W :=
    mem_quoteInternalFiniteSet.mpr ⟨i,Finset.mem_univ i,rfl⟩
  refine ⟨W,hW,(eval_boundedInternalSetBodyInstantiationWitness_iff _).mpr
    ⟨N,hMem 0,C,hMem 1,U,hMem 2,f,hMem 3,Rf,hMem 4,b,hMem 5,Rb,hMem 6,
      z,hMem 7,u,hMem 8,v,hMem 9,s,hMem 10,hn,ht,rfl,hParse,
      boundedInternalSetFreeIdentityMap_complete X,
      boundedInternalSetBodyTermMap_complete hn ht,rfl,rfl,rfl,rfl,?_⟩⟩
  apply (eval_boundedInternalSetSubstContainerWitness_iff _).mpr
  refine ⟨a,hMem 11,A,hMem 12,B,hMem 13,U',hMem 14,c,hMem 15,D,hMem 16,E,hMem 17,g,hMem 18,?_⟩
  simpa only [internalSetBoundedInstantiateBody,internalSetSubst,internalSetSubstAt,
    s,v,u,b,f,z,zero_def] using hSubst

@[simp] theorem eval_internalSetBodyInstantiationVerifier_iff (e : Fin 5 → V) :
    V ⊧/e internalSetBodyInstantiationVerifier ↔
      e 1 ∈ cumulativeHierarchy (ω : V) ∧ IsInternalSetTerm (e 1) (e 2) (e 3) ∧
        IsInternalSetFormula (e 1) (succ (e 2)) (e 4) ∧
        e 0 = internalSetBoundedInstantiateBody (e 1) (e 2) (e 3) (e 4) := by
  have hShape : V ⊧/e internalSetBodyInstantiationVerifier ↔
      ∃ W, V ⊧/![e 0,e 1,e 2,e 3,e 4,W] boundedInternalSetBodyInstantiationWitness := by
    simp only [internalSetBodyInstantiationVerifier,Semiformula.eval_ex]
    apply exists_congr
    intro W
    rw [Semiformula.eval_substs]
    have hEnv : (fun i ↦ (![#1,#2,#3,#4,#5,#0] i :
        Semiterm ℒₛₑₜ Empty 6).valm V (W :> e) Empty.elim) =
        ![e 0,e 1,e 2,e 3,e 4,W] := by
      funext i
      fin_cases i <;> rfl
    rw [hEnv]
  rw [hShape]
  constructor
  · rintro ⟨W,h⟩
    exact boundedInternalSetBodyInstantiationWitness_sound h
  · rintro ⟨hX,ht,hp,hy⟩
    obtain ⟨W,_hW,h⟩ := exists_hf_boundedInternalSetBodyInstantiationWitness hX ht hp
    exact ⟨W,hy.symm ▸ h⟩

omit [V ⊧ₘ* 𝗭𝗙] in
/-- Shared-container enlargement preserves all named auxiliaries and
the sparse substitution certificate. -/
theorem boundedInternalSetBodyInstantiationWitness_mono_support {y X n t p W D : V}
    (hWD : W ⊆ D)
    (h : V ⊧/![y,X,n,t,p,W] boundedInternalSetBodyInstantiationWitness) :
    V ⊧/![y,X,n,t,p,D] boundedInternalSetBodyInstantiationWitness := by
  obtain ⟨N,hN,C,hC,U,hU,f,hf,Rf,hRf,b,hb,Rb,hRb,z,hz,u,hu,v,hv,s,hs,
      hn,ht,hNEq,hParse,hFree,hBound,hzEq,huEq,hvEq,hsEq,hSubst⟩ :=
    (eval_boundedInternalSetBodyInstantiationWitness_iff _).mp h
  exact (eval_boundedInternalSetBodyInstantiationWitness_iff _).mpr
    ⟨N,hWD _ hN,C,hWD _ hC,U,hWD _ hU,f,hWD _ hf,Rf,hWD _ hRf,b,hWD _ hb,
      Rb,hWD _ hRb,z,hWD _ hz,u,hWD _ hu,v,hWD _ hv,s,hWD _ hs,
      hn,ht,hNEq,hParse,hFree,hBound,hzEq,huEq,hvEq,hsEq,
      boundedInternalSetSubstContainerWitness_mono_support hWD hSubst⟩

/-- The unchanged native result is actually HF under the explicit
whole-free-name-set premise. -/
theorem internalSetBoundedInstantiateBody_mem_cumulativeHierarchy_omega {X n t p : V}
    (hX : X ∈ cumulativeHierarchy (ω : V)) (ht : IsInternalSetTerm X n t)
    (hp : IsInternalSetFormula X (succ n) p) :
    internalSetBoundedInstantiateBody X n t p ∈ cumulativeHierarchy (ω : V) := by
  have hNames : X ⊆ cumulativeHierarchy (ω : V) :=
    fun x hx ↦ (cumulativeHierarchy_isTransitive IsOrdinal.ω).transitive X hX x hx
  exact internalSetSubst_mem_cumulativeHierarchy_omega hX
    (mem_cumulativeHierarchy_omega_of_mem_omega ht.1)
    (internalSetBodyTermMap_mem_cumulativeHierarchy_omega ht.1 ht
      (ht.mem_cumulativeHierarchy_omega_of_free_codes hNames))
    (internalSetFreeIdentity_mem_cumulativeHierarchy_omega hX)
    (hp.mem_cumulativeHierarchy_omega_of_free_codes hNames)

/-- Local soundness transfers only the literal bounded matrix out of a
transitive carrier. No local theory or general Sigma-one absoluteness
assumption is used. -/
theorem evalInSet_internalSetBodyInstantiationVerifier_sound {M : V}
    (hM : IsTransitive M) (e : Fin 5 → V) (he : ∀ i, e i ∈ M) :
    evalInSet M e Empty.elim internalSetBodyInstantiationVerifier →
      e 1 ∈ cumulativeHierarchy (ω : V) ∧ IsInternalSetTerm (e 1) (e 2) (e 3) ∧
        IsInternalSetFormula (e 1) (succ (e 2)) (e 4) ∧
        e 0 = internalSetBoundedInstantiateBody (e 1) (e 2) (e 3) (e 4) := by
  intro h
  simp only [internalSetBodyInstantiationVerifier,evalInSet_exs_iff] at h
  obtain ⟨W,hW,hBody⟩ := h
  have hEnv : ∀ i, (W :> e) i ∈ M := Fin.cases hW he
  have hBounded := boundedInternalSetBodyInstantiationWitness_membershipBounded.subst
    (![#1,#2,#3,#4,#5,#0] : Fin 6 → Semiterm ℒₛₑₜ Empty 6)
  have hActual := (hBounded.evalInSet_iff
    (fun a ha b hb ↦ hM.transitive a ha b hb) _ Empty.elim hEnv
    (fun i ↦ nomatch i)).mp hBody
  apply (eval_internalSetBodyInstantiationVerifier_iff e).mp
  simp only [internalSetBodyInstantiationVerifier,Semiformula.eval_ex]
  exact ⟨W,hActual⟩

/-- Every actual HF container belongs to any transitive carrier including
HF by inclusion. This gives exact local recognition with the whole HF
free-name-set premise retained on the right. -/
theorem evalInSet_internalSetBodyInstantiationVerifier_of_hf_subset {M : V}
    (hM : IsTransitive M) (hHF : cumulativeHierarchy (ω : V) ⊆ M)
    (e : Fin 5 → V) (he : ∀ i, e i ∈ M) :
    evalInSet M e Empty.elim internalSetBodyInstantiationVerifier ↔
      e 1 ∈ cumulativeHierarchy (ω : V) ∧ IsInternalSetTerm (e 1) (e 2) (e 3) ∧
        IsInternalSetFormula (e 1) (succ (e 2)) (e 4) ∧
        e 0 = internalSetBoundedInstantiateBody (e 1) (e 2) (e 3) (e 4) := by
  constructor
  · exact evalInSet_internalSetBodyInstantiationVerifier_sound hM e he
  · rintro ⟨hX,ht,hp,hy⟩
    obtain ⟨W,hW,hAccept⟩ := exists_hf_boundedInternalSetBodyInstantiationWitness hX ht hp
    have hActual : V ⊧/(W :> e)
        (boundedInternalSetBodyInstantiationWitness.subst ![#1,#2,#3,#4,#5,#0]) := by
      rw [Semiformula.eval_substs]
      have hEnv : (fun i ↦ (![#1,#2,#3,#4,#5,#0] i :
          Semiterm ℒₛₑₜ Empty 6).valm V (W :> e) Empty.elim) =
          ![e 0,e 1,e 2,e 3,e 4,W] := by
        funext i
        fin_cases i <;> rfl
      rw [hEnv,hy]
      exact hAccept
    simp only [internalSetBodyInstantiationVerifier,evalInSet_exs_iff]
    refine ⟨W,hHF _ hW,?_⟩
    have hEnv : ∀ i, (W :> e) i ∈ M := Fin.cases (hHF _ hW) he
    exact ((boundedInternalSetBodyInstantiationWitness_membershipBounded.subst _).evalInSet_iff
      (fun a ha b hb ↦ hM.transitive a ha b hb) _ Empty.elim hEnv
      (fun i ↦ nomatch i)).mpr hActual

end LO.FirstOrder.SetTheory
