module

public import Foundation.FirstOrder.SetTheory.InternalSetFreeClosureMapBounded
public import Foundation.FirstOrder.SetTheory.InternalSetSubstitutionBounded
public import Foundation.FirstOrder.SetTheory.InternalSetClosedBoundRenameBounded
public import Foundation.FirstOrder.SetTheory.RankStageFunctionBounds

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- Arguments y,p,k,W. Five seed/map auxiliaries and the eight existing
substitution auxiliaries are membership-bounded. The map is checked
intrinsically, without replacing any raw total operation. -/
def boundedInternalSetFreeClosureBodyWitness : Semisentence ℒₛₑₜ 4 :=
  membershipBex #3 (membershipBex #4 (membershipBex #5 (membershipBex #6 (membershipBex #7
    (boundedNumeralGraph 0 #4 ⋏
      (boundedInternalSetFreeClosureMapGraph #3 #7 ⋏
        (boundedKPairGraph #2 #4 #3 ⋏
          (boundedKPairGraph #1 #7 #2 ⋏
            (boundedKPairGraph #0 #4 #1 ⋏
              boundedInternalSetSubstContainerWitness.subst ![#5,#0,#6,#4,#8])))))))))

theorem boundedInternalSetFreeClosureBodyWitness_membershipBounded :
    IsMembershipBounded boundedInternalSetFreeClosureBodyWitness :=
  .bex #3 (.bex #4 (.bex #5 (.bex #6 (.bex #7
    (.and (boundedNumeralGraph_membershipBounded _ _)
      (.and (boundedInternalSetFreeClosureMapGraph_membershipBounded _ _)
        (.and (boundedKPairGraph_membershipBounded _ _ _)
          (.and (boundedKPairGraph_membershipBounded _ _ _)
            (.and (boundedKPairGraph_membershipBounded _ _ _)
              (boundedInternalSetSubstContainerWitness_membershipBounded.subst _))))))))))

/-- The graph deliberately covers arbitrary HF p and k, including malformed
codes and nonordinal HF contexts. Naturalness is imposed only by later
universal-closure grammar checks, not by this total-operation compiler. -/
def internalSetFreeClosureBodyCertificateGraph : Semisentence ℒₛₑₜ 3 :=
  ∃⁰ boundedInternalSetFreeClosureBodyWitness.subst ![#1,#2,#3,#0]

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

omit [Nonempty V] [V ⊧ₘ* 𝗭] in
@[simp] private theorem val_terms_cons (t : Semiterm ℒₛₑₜ ξ n)
    (v : Fin k → Semiterm ℒₛₑₜ ξ n) (e : Fin n → V) (ε : ξ → V) :
    (fun i ↦ ((t :> v) i).valm V e ε) =
      (t.valm V e ε :> fun i ↦ (v i).valm V e ε) := by
  funext i
  cases i using Fin.cases <;> rfl

omit [Nonempty V] [V ⊧ₘ* 𝗭] in
@[simp] private theorem val_terms_nil (e : Fin n → V) (ε : ξ → V) :
    (fun i ↦ ((![] : Fin 0 → Semiterm ℒₛₑₜ ξ n) i).valm V e ε) = ![] :=
  Subsingleton.elim _ _

theorem eval_boundedInternalSetFreeClosureBodyWitness_iff (e : Fin 4 → V) :
    V ⊧/e boundedInternalSetFreeClosureBodyWitness ↔
      ∃ z ∈ e 3, ∃ f ∈ e 3, ∃ u ∈ e 3, ∃ v ∈ e 3, ∃ s ∈ e 3,
        z = ∅ ∧ f = internalSetFreeClosureMap (e 2) ∧ u = ⟨z,f⟩ₖ ∧
          v = ⟨e 2,u⟩ₖ ∧ s = ⟨z,v⟩ₖ ∧
            V ⊧/![e 0,s,e 1,z,e 3] boundedInternalSetSubstContainerWitness := by
  simp [-Defined.eval_iff,boundedInternalSetFreeClosureBodyWitness,
    eval_boundedNumeralGraph_iff,eval_boundedInternalSetFreeClosureMapGraph_iff,
    eval_boundedKPairGraph_iff,Matrix.constant_eq_singleton,zero_def]

omit [Nonempty V] [V ⊧ₘ* 𝗭] in
private theorem subst_container_mono {y s p k W D : V} (hWD : W ⊆ D)
    (h : V ⊧/![y,s,p,k,W] boundedInternalSetSubstContainerWitness) :
    V ⊧/![y,s,p,k,D] boundedInternalSetSubstContainerWitness := by
  obtain ⟨a,ha,A,hA,B,hB,C,hC,c,hc,E,hE,F,hF,g,hg,hBody⟩ :=
    (eval_boundedInternalSetSubstContainerWitness_iff ![y,s,p,k,W]).mp h
  exact (eval_boundedInternalSetSubstContainerWitness_iff ![y,s,p,k,D]).mpr
    ⟨a,hWD _ ha,A,hWD _ hA,B,hWD _ hB,C,hWD _ hC,c,hWD _ hc,
      E,hWD _ hE,F,hWD _ hF,g,hWD _ hg,hBody⟩

theorem boundedInternalSetFreeClosureBodyWitness_mono_support {y p k W D : V}
    (hWD : W ⊆ D) (h : V ⊧/![y,p,k,W] boundedInternalSetFreeClosureBodyWitness) :
    V ⊧/![y,p,k,D] boundedInternalSetFreeClosureBodyWitness := by
  obtain ⟨z,hz,f,hf,u,hu,v,hv,s,hs,hZero,hMap,huEq,hvEq,hsEq,hSubst⟩ :=
    (eval_boundedInternalSetFreeClosureBodyWitness_iff ![y,p,k,W]).mp h
  exact (eval_boundedInternalSetFreeClosureBodyWitness_iff ![y,p,k,D]).mpr
    ⟨z,hWD _ hz,f,hWD _ hf,u,hWD _ hu,v,hWD _ hv,s,hWD _ hs,
      hZero,hMap,huEq,hvEq,hsEq,subst_container_mono hWD hSubst⟩

variable [V ⊧ₘ* 𝗭𝗙]

theorem boundedInternalSetFreeClosureBodyWitness_sound {y p k W : V}
    (h : V ⊧/![y,p,k,W] boundedInternalSetFreeClosureBodyWitness) :
    p ∈ cumulativeHierarchy (ω : V) ∧ k ∈ cumulativeHierarchy (ω : V) ∧
      y = internalSetFreeClosureBody p k := by
  obtain ⟨z,_hz,f,_hf,u,_hu,v,_hv,s,_hs,hZero,hMap,huEq,hvEq,hsEq,hSubst⟩ :=
    (eval_boundedInternalSetFreeClosureBodyWitness_iff ![y,p,k,W]).mp h
  obtain ⟨a,_ha,A,_hA,B,_hB,C,_hC,c,_hc,D,_hD,E,_hE,g,_hg,hBody⟩ :=
    (eval_boundedInternalSetSubstContainerWitness_iff ![y,s,p,z,W]).mp hSubst
  have hResult := boundedInternalSetSubstWitness_sound hBody
  dsimp only [Matrix.cons_val] at hResult
  have hvHF : v ∈ cumulativeHierarchy (ω : V) := by
    simpa only [hsEq,kpair.π₂_kpair] using
      (IsOrdinal.ω.kpair_snd_mem_cumulativeHierarchy hResult.1)
  have hkHF : k ∈ cumulativeHierarchy (ω : V) := by
    simpa only [hvEq,kpair.π₁_kpair] using
      (IsOrdinal.ω.kpair_fst_mem_cumulativeHierarchy hvHF)
  refine ⟨hResult.2.1,hkHF,?_⟩
  simpa only [hsEq,hvEq,huEq,hZero,hMap,internalSetFreeClosureBody,
    internalSetSubst,internalSetSubstAt,zero_def] using hResult.2.2.2

private noncomputable def freeClosureSeed (k : V) : V :=
  ⟨∅,⟨k,⟨∅,internalSetFreeClosureMap k⟩ₖ⟩ₖ⟩ₖ

private theorem freeClosureSeed_hf {k : V} (hk : k ∈ cumulativeHierarchy (ω : V)) :
    freeClosureSeed k ∈ cumulativeHierarchy (ω : V) :=
  isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy
    isLimitOrdinal_omega.empty_mem_cumulativeHierarchy
    (isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy hk
      (isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy
        isLimitOrdinal_omega.empty_mem_cumulativeHierarchy
        (internalSetFreeClosureMap_mem_cumulativeHierarchy_omega hk)))

theorem internalSetFreeClosureBody_mem_cumulativeHierarchy_omega {p k : V}
    (hp : p ∈ cumulativeHierarchy (ω : V)) (hk : k ∈ cumulativeHierarchy (ω : V)) :
    internalSetFreeClosureBody p k ∈ cumulativeHierarchy (ω : V) :=
  internalSetSubstPackedAt_mem_cumulativeHierarchy_omega (freeClosureSeed_hf hk) hp zero_mem_ω

/-- Thirteen actual HF auxiliaries fit in one HF container. No enumeration
of the possibly internally nonstandard finite input syntax is used. -/
theorem exists_hf_boundedInternalSetFreeClosureBodyWitness {p k : V}
    (hp : p ∈ cumulativeHierarchy (ω : V)) (hk : k ∈ cumulativeHierarchy (ω : V)) :
    ∃ W ∈ cumulativeHierarchy (ω : V),
      V ⊧/![internalSetFreeClosureBody p k,p,k,W] boundedInternalSetFreeClosureBodyWitness := by
  let z : V := ∅
  let f : V := internalSetFreeClosureMap k
  let u : V := ⟨z,f⟩ₖ
  let v : V := ⟨k,u⟩ₖ
  let s : V := ⟨z,v⟩ₖ
  have hz : z ∈ cumulativeHierarchy (ω : V) := isLimitOrdinal_omega.empty_mem_cumulativeHierarchy
  have hf : f ∈ cumulativeHierarchy (ω : V) := internalSetFreeClosureMap_mem_cumulativeHierarchy_omega hk
  have hu : u ∈ cumulativeHierarchy (ω : V) := isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy hz hf
  have hv : v ∈ cumulativeHierarchy (ω : V) := isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy hk hu
  have hs : s ∈ cumulativeHierarchy (ω : V) := isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy hz hv
  obtain ⟨a,ha,A,hA,B,hB,C,hC,c,hc,D,hD,E,hE,g,hg,hSubst⟩ :=
    exists_hf_boundedInternalSetSubstWitness hs hp zero_mem_ω
  let values : Fin 13 → V := ![z,f,u,v,s,a,A,B,C,c,D,E,g]
  have hValues : ∀ i, values i ∈ cumulativeHierarchy (ω : V) := by
    simp only [Fin.forall_fin_succ]
    exact ⟨hz,hf,hu,hv,hs,ha,hA,hB,hC,hc,hD,hE,hg,fun i ↦ Fin.elim0 i⟩
  let W := quoteInternalFiniteSet values Finset.univ
  have hW : W ∈ cumulativeHierarchy (ω : V) :=
    (quoteInternalFiniteSet_isFinite values Finset.univ).mem_cumulativeHierarchy_omega (by
      intro x hx
      obtain ⟨i,_hi,rfl⟩ := mem_quoteInternalFiniteSet.mp hx
      exact hValues i)
  have hMem (i : Fin 13) : values i ∈ W := mem_quoteInternalFiniteSet.mpr ⟨i,Finset.mem_univ i,rfl⟩
  refine ⟨W,hW,(eval_boundedInternalSetFreeClosureBodyWitness_iff
    ![internalSetFreeClosureBody p k,p,k,W]).mpr
    ⟨z,hMem 0,f,hMem 1,u,hMem 2,v,hMem 3,s,hMem 4,rfl,rfl,rfl,rfl,rfl,?_⟩⟩
  apply (eval_boundedInternalSetSubstContainerWitness_iff
    ![internalSetFreeClosureBody p k,s,p,z,W]).mpr
  refine ⟨a,hMem 5,A,hMem 6,B,hMem 7,C,hMem 8,c,hMem 9,D,hMem 10,E,hMem 11,g,hMem 12,?_⟩
  simpa only [internalSetFreeClosureBody,internalSetSubst,internalSetSubstAt,s,v,u,z,f,zero_def] using hSubst

@[simp] theorem eval_internalSetFreeClosureBodyCertificateGraph_iff (e : Fin 3 → V) :
    V ⊧/e internalSetFreeClosureBodyCertificateGraph ↔
      e 1 ∈ cumulativeHierarchy (ω : V) ∧ e 2 ∈ cumulativeHierarchy (ω : V) ∧
        e 0 = internalSetFreeClosureBody (e 1) (e 2) := by
  have hEval : V ⊧/e internalSetFreeClosureBodyCertificateGraph ↔
      ∃ W, V ⊧/![e 0,e 1,e 2,W] boundedInternalSetFreeClosureBodyWitness := by
    simp [internalSetFreeClosureBodyCertificateGraph,Matrix.constant_eq_singleton]
  rw [hEval]
  constructor
  · rintro ⟨_W,hAccept⟩
    exact boundedInternalSetFreeClosureBodyWitness_sound hAccept
  · rintro ⟨hp,hk,hy⟩
    obtain ⟨W,_hW,hAccept⟩ := exists_hf_boundedInternalSetFreeClosureBodyWitness hp hk
    exact ⟨W,hy.symm ▸ hAccept⟩

instance internalSetFreeClosureBodyCertificateGraph.defined :
    ℒₛₑₜ-relation₃[V] (fun y p k ↦ p ∈ cumulativeHierarchy (ω : V) ∧
      k ∈ cumulativeHierarchy (ω : V) ∧ y = internalSetFreeClosureBody p k)
      via internalSetFreeClosureBodyCertificateGraph :=
  ⟨eval_internalSetFreeClosureBodyCertificateGraph_iff⟩

theorem eval_internalSetFreeClosureBodyCertificateGraph_iff_original {y p k : V}
    (hp : p ∈ cumulativeHierarchy (ω : V)) (hk : k ∈ cumulativeHierarchy (ω : V)) :
    V ⊧/![y,p,k] internalSetFreeClosureBodyCertificateGraph ↔
      V ⊧/![y,p,k] internalSetFreeClosureBody.dfn := by simp [hp,hk]

end LO.FirstOrder.SetTheory
