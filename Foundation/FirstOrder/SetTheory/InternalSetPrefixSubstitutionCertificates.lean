module

public import Foundation.FirstOrder.SetTheory.InternalSetPrefixTermMapCertificates
public import Foundation.FirstOrder.SetTheory.InternalSetBodyInstantiationCertificates

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- Output,free names,native tail context,source formula,common container.
The fixed external prefix map does not restrict native formula depth or the
native tail. All twelve named auxiliaries and eight sparse-substitution
auxiliaries are bounded by the one supplied container. -/
def boundedInternalSetPrefixSubstitutionWitness {k l : ℕ} (σ : Fin k → Fin l) :
    Semisentence ℒₛₑₜ 5 :=
  membershipBex #4 (membershipBex #5 (membershipBex #6 (
  membershipBex #7 (membershipBex #8 (membershipBex #9 (
    membershipBex #10 (membershipBex #11 (membershipBex #12 (
      membershipBex #13 (membershipBex #14 (membershipBex #15 (
          (boundedNaturalGraph #14 ⋏
            ((boundedInternalSetPrefixTermMap σ).subst ![#5,#14,#11,#10,#4] ⋏
              (boundedInternalSetFormulaWitness.subst ![#13,#11,#15,#9,#8] ⋏
                ((boundedInternalSetTaggedIdentityMap 1).subst ![#7,#13,#6] ⋏
                  (boundedNumeralGraph 0 #3 ⋏
                    (boundedKPairGraph #2 #5 #7 ⋏
                      (boundedKPairGraph #1 #10 #2 ⋏
                        (boundedKPairGraph #0 #13 #1 ⋏
                          boundedInternalSetSubstContainerWitness.subst ![#12,#0,#15,#3,#16]))))))))))))))))))))

theorem boundedInternalSetPrefixSubstitutionWitness_membershipBounded {k l : ℕ}
    (σ : Fin k → Fin l) : IsMembershipBounded (boundedInternalSetPrefixSubstitutionWitness σ) :=
  (.bex #4 (.bex #5 (.bex #6
  (.bex #7 (.bex #8 (.bex #9
    (.bex #10 (.bex #11 (.bex #12
      (.bex #13 (.bex #14 (.bex #15
          (.and (boundedNaturalGraph_membershipBounded _)
            (.and ((boundedInternalSetPrefixTermMap_membershipBounded σ).subst _)
              (.and (boundedInternalSetFormulaWitness_membershipBounded.subst _)
                (.and ((boundedInternalSetTaggedIdentityMap_membershipBounded 1).subst _)
                  (.and (boundedNumeralGraph_membershipBounded _ _)
                    (.and (boundedKPairGraph_membershipBounded _ _ _)
                      (.and (boundedKPairGraph_membershipBounded _ _ _)
                        (.and (boundedKPairGraph_membershipBounded _ _ _)
                          (boundedInternalSetSubstContainerWitness_membershipBounded.subst _)))))))))))))))))))))

/-- Only the common-container existential is unrestricted. -/
def internalSetPrefixSubstitutionVerifier {k l : ℕ} (σ : Fin k → Fin l) :
    Semisentence ℒₛₑₜ 4 :=
  ∃⁰ (boundedInternalSetPrefixSubstitutionWitness σ).subst ![#1,#2,#3,#4,#0]

theorem internalSetPrefixSubstitutionVerifier_sigmaOne {k l : ℕ} (σ : Fin k → Fin l) :
    IsLevyFormula 𝚺 1 (internalSetPrefixSubstitutionVerifier σ) :=
  (IsLevyFormula.of_bounded 𝚷
    ((boundedInternalSetPrefixSubstitutionWitness_membershipBounded σ).subst _)).sigma

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

@[simp] theorem eval_boundedInternalSetPrefixSubstitutionWitness_iff {k l : ℕ}
    (σ : Fin k → Fin l) (e : Fin 5 → V) :
    V ⊧/e (boundedInternalSetPrefixSubstitutionWitness σ) ↔
      ∃ K ∈ e 4, ∃ L ∈ e 4, ∃ C ∈ e 4, ∃ U ∈ e 4, ∃ f ∈ e 4, ∃ Rf ∈ e 4,
        ∃ b ∈ e 4, ∃ Rb ∈ e 4, ∃ z ∈ e 4, ∃ u ∈ e 4, ∃ v ∈ e 4, ∃ s ∈ e 4,
          e 2 ∈ (ω : V) ∧
          (V ⊧/![b,e 2,K,L,Rb] (boundedInternalSetPrefixTermMap σ)) ∧
          (V ⊧/![e 1,K,e 3,C,U] boundedInternalSetFormulaWitness) ∧
          (V ⊧/![f,e 1,Rf] (boundedInternalSetTaggedIdentityMap 1)) ∧
          z = ∅ ∧ u = ⟨b,f⟩ₖ ∧ v = ⟨L,u⟩ₖ ∧ s = ⟨e 1,v⟩ₖ ∧
          (V ⊧/![e 0,s,e 3,z,e 4] boundedInternalSetSubstContainerWitness) := by
  have hMap (ρ : Fin 17 → V) :
      V ⊧/ρ ((boundedInternalSetPrefixTermMap σ).subst ![#5,#14,#11,#10,#4]) ↔
        V ⊧/![ρ 5,ρ 14,ρ 11,ρ 10,ρ 4] (boundedInternalSetPrefixTermMap σ) := by
    rw [Semiformula.eval_substs]
    have hEnv : (fun i ↦ (![#5,#14,#11,#10,#4] i :
        Semiterm ℒₛₑₜ Empty 17).valm V ρ Empty.elim) = ![ρ 5,ρ 14,ρ 11,ρ 10,ρ 4] := by
      funext i
      fin_cases i <;> rfl
    rw [hEnv]
  have hParse (ρ : Fin 17 → V) :
      V ⊧/ρ (boundedInternalSetFormulaWitness.subst ![#13,#11,#15,#9,#8]) ↔
        V ⊧/![ρ 13,ρ 11,ρ 15,ρ 9,ρ 8] boundedInternalSetFormulaWitness := by
    rw [Semiformula.eval_substs]
    have hEnv : (fun i ↦ (![#13,#11,#15,#9,#8] i :
        Semiterm ℒₛₑₜ Empty 17).valm V ρ Empty.elim) = ![ρ 13,ρ 11,ρ 15,ρ 9,ρ 8] := by
      funext i
      fin_cases i <;> rfl
    rw [hEnv]
  have hFree (ρ : Fin 17 → V) :
      V ⊧/ρ ((boundedInternalSetTaggedIdentityMap 1).subst ![#7,#13,#6]) ↔
        V ⊧/![ρ 7,ρ 13,ρ 6] (boundedInternalSetTaggedIdentityMap 1) := by
    rw [Semiformula.eval_substs]
    have hEnv : (fun i ↦ (![#7,#13,#6] i :
        Semiterm ℒₛₑₜ Empty 17).valm V ρ Empty.elim) = ![ρ 7,ρ 13,ρ 6] := by
      funext i
      fin_cases i <;> rfl
    rw [hEnv]
  have hSubst (ρ : Fin 17 → V) :
      V ⊧/ρ (boundedInternalSetSubstContainerWitness.subst ![#12,#0,#15,#3,#16]) ↔
        V ⊧/![ρ 12,ρ 0,ρ 15,ρ 3,ρ 16] boundedInternalSetSubstContainerWitness := by
    rw [Semiformula.eval_substs]
    have hEnv : (fun i ↦ (![#12,#0,#15,#3,#16] i :
        Semiterm ℒₛₑₜ Empty 17).valm V ρ Empty.elim) = ![ρ 12,ρ 0,ρ 15,ρ 3,ρ 16] := by
      funext i
      fin_cases i <;> rfl
    rw [hEnv]
  simp [-Defined.eval_iff,boundedInternalSetPrefixSubstitutionWitness,
    eval_boundedNaturalGraph_iff,eval_boundedNumeralGraph_iff,eval_boundedKPairGraph_iff,
    hMap,hParse,hFree,hSubst,zero_def,-eval_boundedInternalSetPrefixTermMap_iff,
    -eval_boundedInternalSetFormulaWitness_iff,-eval_boundedInternalSetTaggedIdentityMap_iff]

variable [V ⊧ₘ* 𝗭𝗙]

/-- Prefix reindexing preserves grammar even for unrestricted native
source formulas. Boundedness of a body is a separate property. -/
theorem internalSetBoundedPrefixSubst_formula {k l : ℕ} (σ : Fin k → Fin l)
    {X n p : V} (hn : n ∈ (ω : V))
    (hp : IsInternalSetFormula X (internalSetNativeContext k n) p) :
    IsInternalSetFormula X (internalSetNativeContext l n)
      (internalSetBoundedPrefixSubst X n σ p) :=
  hp.subst (internalSetNativeContext_mem_omega hn l)
    (internalSetPrefixTermMap_mem_function σ hn)
    (internalSetFreeIdentity_mem_function (internalSetNativeContext_mem_omega hn l))

/-- The native map and sparse computation determine the unchanged
prefix-substitution operation, not merely semantic agreement on a carrier. -/
theorem boundedInternalSetPrefixSubstitutionWitness_sound {k l : ℕ}
    (σ : Fin k → Fin l) {y X n p W : V}
    (h : V ⊧/![y,X,n,p,W] (boundedInternalSetPrefixSubstitutionWitness σ)) :
    X ∈ cumulativeHierarchy (ω : V) ∧ n ∈ (ω : V) ∧
      IsInternalSetFormula X (internalSetNativeContext k n) p ∧
      y = internalSetBoundedPrefixSubst X n σ p := by
  obtain ⟨K,_hK,L,_hL,C,_hC,U,_hU,f,_hf,Rf,_hRf,b,_hb,Rb,_hRb,z,_hz,
      u,_hu,v,_hv,s,_hs,hn,hMap,hParse,hFree,rfl,rfl,rfl,rfl,hSubst⟩ :=
    (eval_boundedInternalSetPrefixSubstitutionWitness_iff σ _).mp h
  have hMapData := boundedInternalSetPrefixTermMap_sound (X := X) σ hMap
  obtain ⟨_hn,rfl,rfl,hB⟩ := hMapData
  have hF : f = internalSetFreeIdentity X := boundedInternalSetFreeIdentityMap_sound hFree
  obtain ⟨a,_ha,A,_hA,B,_hB,U',_hU',c,_hc,D,_hD,E,_hE,g,_hg,hBody⟩ :=
    (eval_boundedInternalSetSubstContainerWitness_iff _).mp hSubst
  have hResult := boundedInternalSetSubstWitness_sound hBody
  have hSeedHF :
      (⟨X,⟨internalSetNativeContext l n,⟨b,f⟩ₖ⟩ₖ⟩ₖ : V) ∈ cumulativeHierarchy (ω : V) :=
    hResult.1
  have hX : X ∈ cumulativeHierarchy (ω : V) := by
    simpa only [kpair.π₁_kpair] using IsOrdinal.ω.kpair_fst_mem_cumulativeHierarchy hSeedHF
  refine ⟨hX,hn,boundedInternalSetFormulaWitness_sound hParse,?_⟩
  simpa only [internalSetBoundedPrefixSubst,internalSetSubst,internalSetSubstAt,
    hB,hF,internalSetPrefixTermMap,zero_def] using hResult.2.2.2

theorem boundedInternalSetPrefixSubstitutionWitness_output_formula {k l : ℕ}
    (σ : Fin k → Fin l) {y X n p W : V}
    (h : V ⊧/![y,X,n,p,W] (boundedInternalSetPrefixSubstitutionWitness σ)) :
    IsInternalSetFormula X (internalSetNativeContext l n) y := by
  obtain ⟨_hX,hn,hp,rfl⟩ := boundedInternalSetPrefixSubstitutionWitness_sound σ h
  exact internalSetBoundedPrefixSubst_formula σ hn hp

theorem boundedInternalSetPrefixSubstitutionWitness_output_bounded {k l : ℕ}
    (σ : Fin k → Fin l) {y X n p W : V}
    (h : V ⊧/![y,X,n,p,W] (boundedInternalSetPrefixSubstitutionWitness σ))
    (hp : IsInternalBoundedFormula X (internalSetNativeContext k n) p) :
    IsInternalBoundedFormula X (internalSetNativeContext l n) y := by
  obtain ⟨_hX,hn,_hp,rfl⟩ := boundedInternalSetPrefixSubstitutionWitness_sound σ h
  exact internalSetBoundedPrefixSubst_bounded σ hn hp

/-- Exact native evaluation allows every finite reindexing, including
duplication and deletion, over an arbitrary semantic carrier. -/
theorem internalSetEval_of_prefixSubstitutionWitness {k l : ℕ}
    (σ : Fin k → Fin l) {y X n p W A ε v : V}
    (h : V ⊧/![y,X,n,p,W] (boundedInternalSetPrefixSubstitutionWitness σ))
    (hε : ε ∈ A ^ X) (hv : IsInternalAssignment A n v)
    {w : Fin l → V} (hw : ∀ i, w i ∈ A) :
    InternalSetEval A X ε (internalAssignmentPrefix A n w v) y ↔
      InternalSetEval A X ε (internalAssignmentPrefix A n (fun i ↦ w (σ i)) v) p := by
  obtain ⟨_hX,_hn,hp,rfl⟩ := boundedInternalSetPrefixSubstitutionWitness_sound σ h
  exact internalSetEval_boundedPrefixSubst σ hp hε hv hw


/-- Actual finite certificate containers exist for every native source
formula with a whole HF free-name set. The fixed reindexing can duplicate
or discard prefix variables; it need not be injective or surjective. -/
theorem exists_hf_boundedInternalSetPrefixSubstitutionWitness {k l : ℕ}
    (σ : Fin k → Fin l) {X n p : V}
    (hX : X ∈ cumulativeHierarchy (ω : V)) (hn : n ∈ (ω : V))
    (hp : IsInternalSetFormula X (internalSetNativeContext k n) p) :
    ∃ W ∈ cumulativeHierarchy (ω : V),
      V ⊧/![internalSetBoundedPrefixSubst X n σ p,X,n,p,W]
        (boundedInternalSetPrefixSubstitutionWitness σ) := by
  have hNames : X ⊆ cumulativeHierarchy (ω : V) :=
    fun x hx ↦ (cumulativeHierarchy_isTransitive IsOrdinal.ω).transitive X hX x hx
  have hpHF := hp.mem_cumulativeHierarchy_omega_of_free_codes hNames
  obtain ⟨C,hC,U,hU,hParse⟩ := hp.exists_hf_bounded_certificate_of_free_codes hNames
  let K := internalSetNativeContext k n
  let L := internalSetNativeContext l n
  let f := internalSetFreeIdentity X
  let Rf := range f
  let b := internalSetPrefixTermMap X n σ
  let Rb := range b
  let z : V := ∅
  let u : V := ⟨b,f⟩ₖ
  let v : V := ⟨L,u⟩ₖ
  let s : V := ⟨X,v⟩ₖ
  have hK : K ∈ cumulativeHierarchy (ω : V) :=
    mem_cumulativeHierarchy_omega_of_mem_omega (internalSetNativeContext_mem_omega hn k)
  have hL : L ∈ cumulativeHierarchy (ω : V) :=
    mem_cumulativeHierarchy_omega_of_mem_omega (internalSetNativeContext_mem_omega hn l)
  have hf : f ∈ cumulativeHierarchy (ω : V) :=
    internalSetFreeIdentity_mem_cumulativeHierarchy_omega hX
  have hRf : Rf ∈ cumulativeHierarchy (ω : V) :=
    internalSetFreeIdentity_range_mem_cumulativeHierarchy_omega hX
  have hb : b ∈ cumulativeHierarchy (ω : V) :=
    internalSetPrefixTermMap_mem_cumulativeHierarchy_omega σ hn
  have hRb : Rb ∈ cumulativeHierarchy (ω : V) :=
    internalSetPrefixTermMap_range_mem_cumulativeHierarchy_omega σ hn
  have hz : z ∈ cumulativeHierarchy (ω : V) := isLimitOrdinal_omega.empty_mem_cumulativeHierarchy
  have hu : u ∈ cumulativeHierarchy (ω : V) :=
    isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy hb hf
  have hv : v ∈ cumulativeHierarchy (ω : V) :=
    isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy hL hu
  have hs : s ∈ cumulativeHierarchy (ω : V) :=
    isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy hX hv
  obtain ⟨a,ha,A,hA,B,hB,U',hU',c,hc,D,hD,E,hE,g,hg,hSubst⟩ :=
    exists_hf_boundedInternalSetSubstWitness hs hpHF zero_mem_ω
  let values : Fin 20 → V := ![K,L,C,U,f,Rf,b,Rb,z,u,v,s,a,A,B,U',c,D,E,g]
  have hValues : ∀ i, values i ∈ cumulativeHierarchy (ω : V) := by
    simp only [Fin.forall_fin_succ]
    exact ⟨hK,hL,hC,hU,hf,hRf,hb,hRb,hz,hu,hv,hs,ha,hA,hB,hU',hc,hD,hE,hg,
      fun i ↦ Fin.elim0 i⟩
  let W := quoteInternalFiniteSet values Finset.univ
  have hW : W ∈ cumulativeHierarchy (ω : V) :=
    (quoteInternalFiniteSet_isFinite values Finset.univ).mem_cumulativeHierarchy_omega (by
      intro x hx
      obtain ⟨i,_hi,rfl⟩ := mem_quoteInternalFiniteSet.mp hx
      exact hValues i)
  have hMem (i : Fin 20) : values i ∈ W :=
    mem_quoteInternalFiniteSet.mpr ⟨i,Finset.mem_univ i,rfl⟩
  refine ⟨W,hW,(eval_boundedInternalSetPrefixSubstitutionWitness_iff σ _).mpr
    ⟨K,hMem 0,L,hMem 1,C,hMem 2,U,hMem 3,f,hMem 4,Rf,hMem 5,b,hMem 6,Rb,hMem 7,
      z,hMem 8,u,hMem 9,v,hMem 10,s,hMem 11,hn,
      boundedInternalSetPrefixTermMap_complete σ hn,hParse,
      boundedInternalSetFreeIdentityMap_complete X,rfl,rfl,rfl,rfl,?_⟩⟩
  apply (eval_boundedInternalSetSubstContainerWitness_iff _).mpr
  refine ⟨a,hMem 12,A,hMem 13,B,hMem 14,U',hMem 15,c,hMem 16,D,hMem 17,E,hMem 18,g,hMem 19,?_⟩
  simpa only [internalSetBoundedPrefixSubst,internalSetSubst,internalSetSubstAt,
    s,v,u,b,f,L,internalSetPrefixTermMap,z,zero_def] using hSubst

@[simp] theorem eval_internalSetPrefixSubstitutionVerifier_iff {k l : ℕ}
    (σ : Fin k → Fin l) (e : Fin 4 → V) :
    V ⊧/e (internalSetPrefixSubstitutionVerifier σ) ↔
      e 1 ∈ cumulativeHierarchy (ω : V) ∧ e 2 ∈ (ω : V) ∧
        IsInternalSetFormula (e 1) (internalSetNativeContext k (e 2)) (e 3) ∧
        e 0 = internalSetBoundedPrefixSubst (e 1) (e 2) σ (e 3) := by
  have hShape : V ⊧/e (internalSetPrefixSubstitutionVerifier σ) ↔
      ∃ W, V ⊧/![e 0,e 1,e 2,e 3,W] (boundedInternalSetPrefixSubstitutionWitness σ) := by
    simp only [internalSetPrefixSubstitutionVerifier,Semiformula.eval_ex]
    apply exists_congr
    intro W
    rw [Semiformula.eval_substs]
    have hEnv : (fun i ↦ (![#1,#2,#3,#4,#0] i :
        Semiterm ℒₛₑₜ Empty 5).valm V (W :> e) Empty.elim) = ![e 0,e 1,e 2,e 3,W] := by
      funext i
      fin_cases i <;> rfl
    rw [hEnv]
  rw [hShape]
  constructor
  · rintro ⟨W,h⟩
    exact boundedInternalSetPrefixSubstitutionWitness_sound σ h
  · rintro ⟨hX,hn,hp,hy⟩
    obtain ⟨W,_hW,h⟩ := exists_hf_boundedInternalSetPrefixSubstitutionWitness σ hX hn hp
    exact ⟨W,hy.symm ▸ h⟩

omit [V ⊧ₘ* 𝗭𝗙] in
/-- The entire syntax certificate composes by enlarging its container;
neither map support nor source parsing depends on its precise contents. -/
theorem boundedInternalSetPrefixSubstitutionWitness_mono_support {k l : ℕ}
    (σ : Fin k → Fin l) {y X n p W D : V} (hWD : W ⊆ D)
    (h : V ⊧/![y,X,n,p,W] (boundedInternalSetPrefixSubstitutionWitness σ)) :
    V ⊧/![y,X,n,p,D] (boundedInternalSetPrefixSubstitutionWitness σ) := by
  obtain ⟨K,hK,L,hL,C,hC,U,hU,f,hf,Rf,hRf,b,hb,Rb,hRb,z,hz,u,hu,v,hv,s,hs,
      hn,hMap,hParse,hFree,hzEq,huEq,hvEq,hsEq,hSubst⟩ :=
    (eval_boundedInternalSetPrefixSubstitutionWitness_iff σ _).mp h
  exact (eval_boundedInternalSetPrefixSubstitutionWitness_iff σ _).mpr
    ⟨K,hWD _ hK,L,hWD _ hL,C,hWD _ hC,U,hWD _ hU,f,hWD _ hf,Rf,hWD _ hRf,
      b,hWD _ hb,Rb,hWD _ hRb,z,hWD _ hz,u,hWD _ hu,v,hWD _ hv,s,hWD _ hs,
      hn,hMap,hParse,hFree,hzEq,huEq,hvEq,hsEq,
      boundedInternalSetSubstContainerWitness_mono_support hWD hSubst⟩

/-- The actual unchanged output has an actual HF code. The whole
free-name-set premise is not replaced by pointwise HF membership. -/
theorem internalSetBoundedPrefixSubst_mem_cumulativeHierarchy_omega {k l : ℕ}
    (σ : Fin k → Fin l) {X n p : V}
    (hX : X ∈ cumulativeHierarchy (ω : V)) (hn : n ∈ (ω : V))
    (hp : IsInternalSetFormula X (internalSetNativeContext k n) p) :
    internalSetBoundedPrefixSubst X n σ p ∈ cumulativeHierarchy (ω : V) := by
  have hNames : X ⊆ cumulativeHierarchy (ω : V) :=
    fun x hx ↦ (cumulativeHierarchy_isTransitive IsOrdinal.ω).transitive X hX x hx
  exact internalSetSubst_mem_cumulativeHierarchy_omega hX
    (mem_cumulativeHierarchy_omega_of_mem_omega (internalSetNativeContext_mem_omega hn l))
    (internalSetPrefixTermMap_mem_cumulativeHierarchy_omega σ hn)
    (internalSetFreeIdentity_mem_cumulativeHierarchy_omega hX)
    (hp.mem_cumulativeHierarchy_omega_of_free_codes hNames)

/-- Structural local soundness transfers only the literal bounded
matrix out of the transitive carrier; no local ZF or blanket Sigma-one
upward-absoluteness assumption is needed. -/
theorem evalInSet_internalSetPrefixSubstitutionVerifier_sound {k l : ℕ}
    (σ : Fin k → Fin l) {M : V} (hM : IsTransitive M)
    (e : Fin 4 → V) (he : ∀ i, e i ∈ M) :
    evalInSet M e Empty.elim (internalSetPrefixSubstitutionVerifier σ) →
      e 1 ∈ cumulativeHierarchy (ω : V) ∧ e 2 ∈ (ω : V) ∧
        IsInternalSetFormula (e 1) (internalSetNativeContext k (e 2)) (e 3) ∧
        e 0 = internalSetBoundedPrefixSubst (e 1) (e 2) σ (e 3) := by
  intro h
  simp only [internalSetPrefixSubstitutionVerifier,evalInSet_exs_iff] at h
  obtain ⟨W,hW,hBody⟩ := h
  have hEnv : ∀ i, (W :> e) i ∈ M := Fin.cases hW he
  have hBounded := (boundedInternalSetPrefixSubstitutionWitness_membershipBounded σ).subst
    (![#1,#2,#3,#4,#0] : Fin 5 → Semiterm ℒₛₑₜ Empty 5)
  have hActual := (hBounded.evalInSet_iff
    (fun a ha b hb ↦ hM.transitive a ha b hb) _ Empty.elim hEnv
    (fun i ↦ nomatch i)).mp hBody
  apply (eval_internalSetPrefixSubstitutionVerifier_iff σ e).mp
  simp only [internalSetPrefixSubstitutionVerifier,Semiformula.eval_ex]
  exact ⟨W,hActual⟩

/-- Actual HF certificates give exact local verification in every
transitive carrier containing HF by inclusion, with all named inputs in it.
The external finite reindexing is fixed; the native body remains arbitrary. -/
theorem evalInSet_internalSetPrefixSubstitutionVerifier_of_hf_subset {k l : ℕ}
    (σ : Fin k → Fin l) {M : V} (hM : IsTransitive M)
    (hHF : cumulativeHierarchy (ω : V) ⊆ M) (e : Fin 4 → V) (he : ∀ i, e i ∈ M) :
    evalInSet M e Empty.elim (internalSetPrefixSubstitutionVerifier σ) ↔
      e 1 ∈ cumulativeHierarchy (ω : V) ∧ e 2 ∈ (ω : V) ∧
        IsInternalSetFormula (e 1) (internalSetNativeContext k (e 2)) (e 3) ∧
        e 0 = internalSetBoundedPrefixSubst (e 1) (e 2) σ (e 3) := by
  constructor
  · exact evalInSet_internalSetPrefixSubstitutionVerifier_sound σ hM e he
  · rintro ⟨hX,hn,hp,hy⟩
    obtain ⟨W,hW,hAccept⟩ := exists_hf_boundedInternalSetPrefixSubstitutionWitness σ hX hn hp
    have hActual : V ⊧/(W :> e)
        ((boundedInternalSetPrefixSubstitutionWitness σ).subst ![#1,#2,#3,#4,#0]) := by
      rw [Semiformula.eval_substs]
      have hEnv : (fun i ↦ (![#1,#2,#3,#4,#0] i :
          Semiterm ℒₛₑₜ Empty 5).valm V (W :> e) Empty.elim) = ![e 0,e 1,e 2,e 3,W] := by
        funext i
        fin_cases i <;> rfl
      rw [hEnv,hy]
      exact hAccept
    simp only [internalSetPrefixSubstitutionVerifier,evalInSet_exs_iff]
    refine ⟨W,hHF _ hW,?_⟩
    have hEnv : ∀ i, (W :> e) i ∈ M := Fin.cases (hHF _ hW) he
    exact (((boundedInternalSetPrefixSubstitutionWitness_membershipBounded σ).subst _).evalInSet_iff
      (fun a ha b hb ↦ hM.transitive a ha b hb) _ Empty.elim hEnv
      (fun i ↦ nomatch i)).mpr hActual

end LO.FirstOrder.SetTheory
