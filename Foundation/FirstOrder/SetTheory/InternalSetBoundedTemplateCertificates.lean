module

public import Foundation.FirstOrder.SetTheory.InternalSetBoundedFormulaInstantiation
public import Foundation.FirstOrder.SetTheory.InternalSetFixedSyntaxDefinability
public import Foundation.FirstOrder.SetTheory.InternalSetBoundRenameBounded
public import Foundation.FirstOrder.SetTheory.InternalSetHFFunctionBounds
public import Foundation.FirstOrder.SetTheory.NativeAssignmentTruthVerification
public import Foundation.FirstOrder.SetTheory.BoundedSetRelations

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- A native finite map is checked through its actual range and the
native term predicate, without naming the possibly infinite set of terms.
Arguments b,K,R,X,n. -/
def boundedInternalSetTemplateTermMap : Semisentence ℒₛₑₜ 5 :=
  boundedRangeGraph #2 #0 ⋏
    (boundedFunctionGraph #0 #1 #2 ⋏
      membershipBall #2 (boundedInternalSetTermGraph #4 #5 #0))

theorem boundedInternalSetTemplateTermMap_membershipBounded :
    IsMembershipBounded boundedInternalSetTemplateTermMap :=
  .and (boundedRangeGraph_membershipBounded _ _)
    (.and (boundedFunctionGraph_membershipBounded _ _ _)
      (.ball #2 (boundedInternalSetTermGraph_membershipBounded _ _ _)))

/-- Fixed-template instantiation with a supplied native term map.
Arguments y,X,n,b,W; all seven packing auxiliaries and all eight sparse
substitution auxiliaries are membership-bounded by W. -/
def boundedInternalSetTemplateInstantiationWitness {k : ℕ}
    (φ : Semisentence ℒₛₑₜ k) : Semisentence ℒₛₑₜ 5 :=
  membershipBex #4 (membershipBex #5 (membershipBex #6 (membershipBex #7
    (membershipBex #8 (membershipBex #9 (membershipBex #10
      (boundedNaturalGraph #9 ⋏
        (boundedNumeralGraph k #6 ⋏
          (boundedInternalSetTemplateTermMap.subst ![#10,#6,#5,#8,#9] ⋏
            (boundedNumeralGraph 0 #4 ⋏
              (boundedSetCodeExprGraph (setFormulaCodeExpr φ) #3 ⋏
                (boundedKPairGraph #2 #10 #4 ⋏
                  (boundedKPairGraph #1 #9 #2 ⋏
                    (boundedKPairGraph #0 #8 #1 ⋏
                      boundedInternalSetSubstContainerWitness.subst ![#7,#0,#3,#4,#11]))))))))))))))

theorem boundedInternalSetTemplateInstantiationWitness_membershipBounded {k : ℕ}
    (φ : Semisentence ℒₛₑₜ k) :
    IsMembershipBounded (boundedInternalSetTemplateInstantiationWitness φ) :=
  .bex #4 (.bex #5 (.bex #6 (.bex #7 (.bex #8 (.bex #9 (.bex #10
    (.and (boundedNaturalGraph_membershipBounded _)
      (.and (boundedNumeralGraph_membershipBounded _ _)
        (.and (boundedInternalSetTemplateTermMap_membershipBounded.subst _)
          (.and (boundedNumeralGraph_membershipBounded _ _)
            (.and (boundedSetCodeExprGraph_membershipBounded _ _)
              (.and (boundedKPairGraph_membershipBounded _ _ _)
                (.and (boundedKPairGraph_membershipBounded _ _ _)
                  (.and (boundedKPairGraph_membershipBounded _ _ _)
                    (boundedInternalSetSubstContainerWitness_membershipBounded.subst _)))))))))))))))

/-- Only the container is existentially supplied. Its checking matrix
is literally bounded, rather than a semantic correctness specification. -/
def internalSetTemplateInstantiationVerifier {k : ℕ}
    (φ : Semisentence ℒₛₑₜ k) : Semisentence ℒₛₑₜ 4 :=
  ∃⁰ (boundedInternalSetTemplateInstantiationWitness φ).subst ![#1,#2,#3,#4,#0]

theorem internalSetTemplateInstantiationVerifier_sigmaOne {k : ℕ}
    (φ : Semisentence ℒₛₑₜ k) :
    IsLevyFormula 𝚺 1 (internalSetTemplateInstantiationVerifier φ) :=
  (IsLevyFormula.of_bounded 𝚷
    ((boundedInternalSetTemplateInstantiationWitness_membershipBounded φ).subst _)).sigma

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

omit [Nonempty V] [V ⊧ₘ* 𝗭] in
@[simp] private theorem val_terms_cons {ξ : Type*} {n l : ℕ}
    (t : Semiterm ℒₛₑₜ ξ n) (v : Fin l → Semiterm ℒₛₑₜ ξ n)
    (e : Fin n → V) (ε : ξ → V) :
    (fun i ↦ ((t :> v) i).valm V e ε) =
      (t.valm V e ε :> fun i ↦ (v i).valm V e ε) := by
  funext i
  cases i using Fin.cases <;> rfl

omit [Nonempty V] [V ⊧ₘ* 𝗭] in
@[simp] private theorem val_terms_nil {ξ : Type*} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) :
    (fun i : Fin 0 ↦ ((![] : Fin 0 → Semiterm ℒₛₑₜ ξ n) i).valm V e ε) = ![] := by
  funext i
  exact Fin.elim0 i

@[simp] theorem eval_boundedInternalSetTemplateTermMap_iff (e : Fin 5 → V) :
    V ⊧/e boundedInternalSetTemplateTermMap ↔
      e 2 = range (e 0) ∧ e 0 ∈ (e 2) ^ (e 1) ∧
        ∀ t ∈ e 2, IsInternalSetTerm (e 3) (e 4) t := by
  simp [boundedInternalSetTemplateTermMap,eval_boundedRangeGraph_iff,
    eval_boundedFunctionGraph_iff,eval_boundedInternalSetTermGraph_iff]

theorem boundedInternalSetTemplateTermMap_sound {b K R X n : V}
    (h : V ⊧/![b,K,R,X,n] boundedInternalSetTemplateTermMap) :
    b ∈ internalSetTerms X n ^ K := by
  obtain ⟨_hR,hb,hTerms⟩ := (eval_boundedInternalSetTemplateTermMap_iff _).mp h
  apply mem_function.intro
  · intro z hz
    obtain ⟨i,hi,t,ht,rfl⟩ := mem_prod_iff.mp (subset_prod_of_mem_function hb z hz)
    exact kpair_mem_iff.mpr ⟨hi,mem_internalSetTerms.mpr (hTerms t ht)⟩
  · exact exists_unique_of_mem_function hb

theorem boundedInternalSetTemplateTermMap_complete {b K X n : V}
    (hb : b ∈ internalSetTerms X n ^ K) :
    V ⊧/![b,K,range b,X,n] boundedInternalSetTemplateTermMap := by
  apply (eval_boundedInternalSetTemplateTermMap_iff _).mpr
  refine ⟨rfl,?_,?_⟩
  · simpa only [domain_eq_of_mem_function hb] using (IsFunction.of_mem hb).mem_function
  · intro t ht
    exact mem_internalSetTerms.mp (range_subset_of_mem_function hb t ht)

@[simp] theorem eval_boundedInternalSetTemplateInstantiationWitness_iff {k : ℕ}
    (φ : Semisentence ℒₛₑₜ k) (e : Fin 5 → V) :
    V ⊧/e (boundedInternalSetTemplateInstantiationWitness φ) ↔
      ∃ K ∈ e 4, ∃ R ∈ e 4, ∃ z ∈ e 4, ∃ P ∈ e 4,
        ∃ u ∈ e 4, ∃ v ∈ e 4, ∃ s ∈ e 4,
          e 2 ∈ (ω : V) ∧ K = (k : V) ∧
          (V ⊧/![e 3,K,R,e 1,e 2] boundedInternalSetTemplateTermMap) ∧
          z = ∅ ∧ P = SetSyntaxQuotation.quoteSetSemisentence φ ∧
          u = ⟨e 3,z⟩ₖ ∧ v = ⟨e 2,u⟩ₖ ∧ s = ⟨e 1,v⟩ₖ ∧
          (V ⊧/![e 0,s,P,z,e 4] boundedInternalSetSubstContainerWitness) := by
  have hMap (ρ : Fin 12 → V) :
      V ⊧/ρ (boundedInternalSetTemplateTermMap.subst ![#10,#6,#5,#8,#9]) ↔
        V ⊧/![ρ 10,ρ 6,ρ 5,ρ 8,ρ 9] boundedInternalSetTemplateTermMap := by
    rw [Semiformula.eval_substs]
    have hEnv : (fun i ↦ (![#10,#6,#5,#8,#9] i : Semiterm ℒₛₑₜ Empty 12).valm
        V ρ Empty.elim) = ![ρ 10,ρ 6,ρ 5,ρ 8,ρ 9] := by
      funext i
      fin_cases i <;> rfl
    rw [hEnv]
  have hSubst (ρ : Fin 12 → V) :
      V ⊧/ρ (boundedInternalSetSubstContainerWitness.subst ![#7,#0,#3,#4,#11]) ↔
        V ⊧/![ρ 7,ρ 0,ρ 3,ρ 4,ρ 11] boundedInternalSetSubstContainerWitness := by
    rw [Semiformula.eval_substs]
    have hEnv : (fun i ↦ (![#7,#0,#3,#4,#11] i : Semiterm ℒₛₑₜ Empty 12).valm
        V ρ Empty.elim) = ![ρ 7,ρ 0,ρ 3,ρ 4,ρ 11] := by
      funext i
      fin_cases i <;> rfl
    rw [hEnv]
  simp [-Defined.eval_iff,boundedInternalSetTemplateInstantiationWitness,eval_boundedNaturalGraph_iff,
    eval_boundedNumeralGraph_iff,eval_boundedSetCodeExprGraph_iff,value_setFormulaCodeExpr,
    eval_boundedKPairGraph_iff,hMap,hSubst,zero_def,
    -eval_boundedInternalSetTemplateTermMap_iff]

variable [V ⊧ₘ* 𝗭𝗙]

/-- The underlying deterministic syntax construction takes a native term
map, so the target bound context is not restricted to an external arity. -/
noncomputable def internalSetBoundedTemplateInstance {k : ℕ}
    (φ : Semisentence ℒₛₑₜ k) (X n b : V) : V :=
  internalSetSubst X n b ∅ (SetSyntaxQuotation.quoteSetSemisentence φ)

theorem internalSetBoundedTemplateInstance_definable {k : ℕ}
    (φ : Semisentence ℒₛₑₜ k) :
    ℒₛₑₜ-function₃[V] (internalSetBoundedTemplateInstance φ : V → V → V → V) :=
  Language.DefinableFunction₅.comp (F := internalSetSubst)
    (.projection 0) (.projection 1) (.projection 2)
    (.const (∅ : V)) (.const (SetSyntaxQuotation.quoteSetSemisentence φ))

theorem internalSetBoundedTemplateInstance_bounded {k : ℕ}
    {φ : Semisentence ℒₛₑₜ k} (hφ : IsMembershipBounded φ) {X n b : V}
    (hn : n ∈ (ω : V)) (hb : b ∈ internalSetTerms X n ^ (k : V)) :
    IsInternalBoundedFormula X n (internalSetBoundedTemplateInstance φ X n b) :=
  (isInternalBoundedFormula_quoteSetSemisentence hφ (∅ : V)).subst hn hb
    (IsInternalAssignment.empty (internalSetTerms X n)).2

/-- Exact agreement with the existing fixed-template instantiation.
No replacement definition or semantic choice is introduced. -/
theorem internalSetBoundedInstantiateFormula_eq_templateInstance {k : ℕ}
    (X n : V) (φ : Semisentence ℒₛₑₜ k) (t : Fin k → V) :
    internalSetBoundedInstantiateFormula X n φ t =
      internalSetBoundedTemplateInstance φ X n
        (quoteInternalAssignment (internalSetTerms X n) t) := rfl

theorem boundedInternalSetTemplateInstantiationWitness_sound {k : ℕ}
    {φ : Semisentence ℒₛₑₜ k} {y X n b W : V}
    (h : V ⊧/![y,X,n,b,W] (boundedInternalSetTemplateInstantiationWitness φ)) :
    X ∈ cumulativeHierarchy (ω : V) ∧ n ∈ (ω : V) ∧
      b ∈ internalSetTerms X n ^ (k : V) ∧
      y = internalSetBoundedTemplateInstance φ X n b := by
  obtain ⟨K,_hK,R,_hR,z,_hz,P,_hP,u,_hu,v,_hv,s,_hs,hn,rfl,hMap,rfl,rfl,rfl,rfl,rfl,hSubst⟩ :=
    (eval_boundedInternalSetTemplateInstantiationWitness_iff φ _).mp h
  obtain ⟨a,_ha,A,_hA,B,_hB,U,_hU,c,_hc,D,_hD,E,_hE,g,_hg,hBody⟩ :=
    (eval_boundedInternalSetSubstContainerWitness_iff _).mp hSubst
  have hResult := boundedInternalSetSubstWitness_sound hBody
  have hSeedHF : (⟨X,⟨n,⟨b,(∅ : V)⟩ₖ⟩ₖ⟩ₖ : V) ∈ cumulativeHierarchy (ω : V) := hResult.1
  have hXHF : X ∈ cumulativeHierarchy (ω : V) := by
    simpa only [kpair.π₁_kpair] using IsOrdinal.ω.kpair_fst_mem_cumulativeHierarchy hSeedHF
  refine ⟨hXHF,hn,
    boundedInternalSetTemplateTermMap_sound hMap,?_⟩
  simpa only [internalSetBoundedTemplateInstance,internalSetSubst,internalSetSubstAt,
    zero_def] using hResult.2.2.2

private theorem template_map_hf {k : ℕ} {X n b : V}
    (hX : X ∈ cumulativeHierarchy (ω : V)) (hn : n ∈ (ω : V))
    (hb : b ∈ internalSetTerms X n ^ (k : V)) :
    b ∈ cumulativeHierarchy (ω : V) ∧ range b ∈ cumulativeHierarchy (ω : V) := by
  have hD : domain b ∈ cumulativeHierarchy (ω : V) := by
    rw [domain_eq_of_mem_function hb]
    exact mem_cumulativeHierarchy_omega_of_mem_omega (ofNat_mem_ω k)
  have hFinite := isFinite_of_mem_cumulativeHierarchy_omega hD
  have hValues (i : V) (hi : i ∈ domain b) : b ‘ i ∈ cumulativeHierarchy (ω : V) := by
    have hiK : i ∈ (k : V) := domain_eq_of_mem_function hb ▸ hi
    have hTerm := range_subset_of_mem_function hb _ (value_mem_range hb hiK)
    exact (cumulativeHierarchy_isTransitive IsOrdinal.ω).transitive
      (internalSetTerms X n)
      (internalSetTerms_mem_cumulativeHierarchy_omega hX
        (mem_cumulativeHierarchy_omega_of_mem_omega hn)) _ hTerm
  exact ⟨(IsFunction.of_mem hb).mem_cumulativeHierarchy_of_finite_domain
      isLimitOrdinal_omega hD hFinite hValues,
    (IsFunction.of_mem hb).range_mem_cumulativeHierarchy_of_finite_domain
      isLimitOrdinal_omega hFinite hValues⟩

/-- Actual HF witnesses exist under the explicit HF target-name-set
premise inherited from the existing sparse substitution checker. Mere
pointwise HF membership of the names is not substituted for this premise. -/
theorem exists_hf_boundedInternalSetTemplateInstantiationWitness {k : ℕ}
    (φ : Semisentence ℒₛₑₜ k) {X n b : V}
    (hX : X ∈ cumulativeHierarchy (ω : V)) (hn : n ∈ (ω : V))
    (hb : b ∈ internalSetTerms X n ^ (k : V)) :
    ∃ W ∈ cumulativeHierarchy (ω : V),
      V ⊧/![internalSetBoundedTemplateInstance φ X n b,X,n,b,W]
        (boundedInternalSetTemplateInstantiationWitness φ) := by
  let K : V := k
  let R := range b
  let z : V := ∅
  let P := SetSyntaxQuotation.quoteSetSemisentence (V := V) φ
  let u : V := ⟨b,z⟩ₖ
  let v : V := ⟨n,u⟩ₖ
  let s : V := ⟨X,v⟩ₖ
  have hK : K ∈ cumulativeHierarchy (ω : V) := mem_cumulativeHierarchy_omega_of_mem_omega (ofNat_mem_ω k)
  have hR : R ∈ cumulativeHierarchy (ω : V) := (template_map_hf hX hn hb).2
  have hz : z ∈ cumulativeHierarchy (ω : V) := isLimitOrdinal_omega.empty_mem_cumulativeHierarchy
  have hP : P ∈ cumulativeHierarchy (ω : V) := by
    change SetSyntaxQuotation.quoteSetSemisentence φ ∈ cumulativeHierarchy (ω : V)
    rw [← value_setFormulaCodeExpr φ]
    exact (setFormulaCodeExpr φ).value_mem_cumulativeHierarchy_omega
  have hu : u ∈ cumulativeHierarchy (ω : V) :=
    isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy (template_map_hf hX hn hb).1 hz
  have hv : v ∈ cumulativeHierarchy (ω : V) :=
    isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy
      (mem_cumulativeHierarchy_omega_of_mem_omega hn) hu
  have hs : s ∈ cumulativeHierarchy (ω : V) :=
    isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy hX hv
  obtain ⟨a,ha,A,hA,B,hB,U,hU,c,hc,D,hD,E,hE,g,hg,hSubst⟩ :=
    exists_hf_boundedInternalSetSubstWitness hs hP zero_mem_ω
  let values : Fin 15 → V := ![K,R,z,P,u,v,s,a,A,B,U,c,D,E,g]
  have hValues : ∀ i, values i ∈ cumulativeHierarchy (ω : V) := by
    simp only [Fin.forall_fin_succ]
    exact ⟨hK,hR,hz,hP,hu,hv,hs,ha,hA,hB,hU,hc,hD,hE,hg,fun i ↦ Fin.elim0 i⟩
  let W := quoteInternalFiniteSet values Finset.univ
  have hW : W ∈ cumulativeHierarchy (ω : V) :=
    (quoteInternalFiniteSet_isFinite values Finset.univ).mem_cumulativeHierarchy_omega (by
      intro x hx
      obtain ⟨i,_hi,rfl⟩ := mem_quoteInternalFiniteSet.mp hx
      exact hValues i)
  have hMem (i : Fin 15) : values i ∈ W :=
    mem_quoteInternalFiniteSet.mpr ⟨i,Finset.mem_univ i,rfl⟩
  refine ⟨W,hW,(eval_boundedInternalSetTemplateInstantiationWitness_iff φ _).mpr
    ⟨K,hMem 0,R,hMem 1,z,hMem 2,P,hMem 3,u,hMem 4,v,hMem 5,s,hMem 6,
      hn,rfl,boundedInternalSetTemplateTermMap_complete hb,rfl,rfl,rfl,rfl,rfl,?_⟩⟩
  apply (eval_boundedInternalSetSubstContainerWitness_iff _).mpr
  refine ⟨a,hMem 7,A,hMem 8,B,hMem 9,U,hMem 10,c,hMem 11,D,hMem 12,E,hMem 13,g,hMem 14,?_⟩
  simpa only [internalSetBoundedTemplateInstance,internalSetSubst,internalSetSubstAt,
    s,v,u,z,P,zero_def] using hSubst

@[simp] theorem eval_internalSetTemplateInstantiationVerifier_iff {k : ℕ}
    (φ : Semisentence ℒₛₑₜ k) (e : Fin 4 → V) :
    V ⊧/e (internalSetTemplateInstantiationVerifier φ) ↔
      e 1 ∈ cumulativeHierarchy (ω : V) ∧ e 2 ∈ (ω : V) ∧
        e 3 ∈ internalSetTerms (e 1) (e 2) ^ (k : V) ∧
        e 0 = internalSetBoundedTemplateInstance φ (e 1) (e 2) (e 3) := by
  have hShape : V ⊧/e (internalSetTemplateInstantiationVerifier φ) ↔
      ∃ W, V ⊧/![e 0,e 1,e 2,e 3,W] (boundedInternalSetTemplateInstantiationWitness φ) := by
    simp [internalSetTemplateInstantiationVerifier,Semiformula.eval_substs,closedSetTermIndex]
  rw [hShape]
  constructor
  · rintro ⟨W,h⟩
    exact boundedInternalSetTemplateInstantiationWitness_sound h
  · rintro ⟨hX,hn,hb,hy⟩
    obtain ⟨W,_hW,h⟩ := exists_hf_boundedInternalSetTemplateInstantiationWitness φ hX hn hb
    exact ⟨W,hy.symm ▸ h⟩


omit [V ⊧ₘ* 𝗭𝗙] in
/-- Shared-container growth preserves the literal checker. This is the
support rule needed when composing finite syntax-production steps. -/
theorem boundedInternalSetTemplateInstantiationWitness_mono_support {k : ℕ}
    (φ : Semisentence ℒₛₑₜ k) {y X n b W D : V} (hWD : W ⊆ D)
    (h : V ⊧/![y,X,n,b,W] (boundedInternalSetTemplateInstantiationWitness φ)) :
    V ⊧/![y,X,n,b,D] (boundedInternalSetTemplateInstantiationWitness φ) := by
  obtain ⟨K,hK,R,hR,z,hz,P,hP,u,hu,v,hv,s,hs,
      hn,hKEq,hMap,hzEq,hPEq,huEq,hvEq,hsEq,hSubst⟩ :=
    (eval_boundedInternalSetTemplateInstantiationWitness_iff φ _).mp h
  exact (eval_boundedInternalSetTemplateInstantiationWitness_iff φ _).mpr
    ⟨K,hWD _ hK,R,hWD _ hR,z,hWD _ hz,P,hWD _ hP,u,hWD _ hu,v,hWD _ hv,s,hWD _ hs,
      hn,hKEq,hMap,hzEq,hPEq,huEq,hvEq,hsEq,
      boundedInternalSetSubstContainerWitness_mono_support hWD hSubst⟩

/-- Output HF membership is actual native syntax membership, not a
claim that an unbounded graph is locally absolute. -/
theorem internalSetBoundedTemplateInstance_mem_cumulativeHierarchy_omega {k : ℕ}
    (φ : Semisentence ℒₛₑₜ k) {X n b : V}
    (hX : X ∈ cumulativeHierarchy (ω : V)) (hn : n ∈ (ω : V))
    (hb : b ∈ internalSetTerms X n ^ (k : V)) :
    internalSetBoundedTemplateInstance φ X n b ∈ cumulativeHierarchy (ω : V) := by
  apply internalSetSubst_mem_cumulativeHierarchy_omega hX
    (mem_cumulativeHierarchy_omega_of_mem_omega hn) (template_map_hf hX hn hb).1
    isLimitOrdinal_omega.empty_mem_cumulativeHierarchy
  rw [← value_setFormulaCodeExpr φ]
  exact (setFormulaCodeExpr φ).value_mem_cumulativeHierarchy_omega

theorem boundedInternalSetTemplateInstantiationWitness_sound_of_quote {k : ℕ}
    {φ : Semisentence ℒₛₑₜ k} {y X n W : V} {t : Fin k → V}
    (h : V ⊧/![y,X,n,quoteInternalAssignment (internalSetTerms X n) t,W]
      (boundedInternalSetTemplateInstantiationWitness φ)) :
    y = internalSetBoundedInstantiateFormula X n φ t := by
  exact (boundedInternalSetTemplateInstantiationWitness_sound h).2.2.2.trans
    (internalSetBoundedInstantiateFormula_eq_templateInstance X n φ t).symm

/-- An accepted production of a fixed bounded predicate has its exact
ambient meaning over any transitive carrier with the original assignment.
The formula code itself need not belong to that carrier. -/
theorem internalSetEval_of_boundedTemplateInstantiationWitness {k : ℕ}
    {φ : Semisentence ℒₛₑₜ k} (hφ : IsMembershipBounded φ)
    {y X n W A ε v : V} {t : Fin k → V}
    (h : V ⊧/![y,X,n,quoteInternalAssignment (internalSetTerms X n) t,W]
      (boundedInternalSetTemplateInstantiationWitness φ))
    (hA : IsTransitive A) (ht : ∀ i, IsInternalSetTerm X n (t i))
    (hε : ε ∈ A ^ X) (hv : IsInternalAssignment A n v) :
    InternalSetEval A X ε v y ↔
      Semiformula.Evalm V (fun i ↦ internalSetTermValue ε v (t i)) Empty.elim φ := by
  rw [boundedInternalSetTemplateInstantiationWitness_sound_of_quote h]
  exact internalSetEval_boundedInstantiateFormula hA hφ ht hε hv

/-- Local upward soundness uses only literal bounded-matrix transfer,
not a Sigma-one absoluteness theorem for an arbitrary structure. -/
theorem evalInSet_internalSetTemplateInstantiationVerifier_sound {k : ℕ}
    (φ : Semisentence ℒₛₑₜ k) {M : V} (hM : IsTransitive M)
    (e : Fin 4 → V) (he : ∀ i, e i ∈ M) :
    evalInSet M e Empty.elim (internalSetTemplateInstantiationVerifier φ) →
      e 1 ∈ cumulativeHierarchy (ω : V) ∧ e 2 ∈ (ω : V) ∧
        e 3 ∈ internalSetTerms (e 1) (e 2) ^ (k : V) ∧
        e 0 = internalSetBoundedTemplateInstance φ (e 1) (e 2) (e 3) := by
  intro h
  simp only [internalSetTemplateInstantiationVerifier,evalInSet_exs_iff] at h
  obtain ⟨W,hW,hBody⟩ := h
  have hEnv : ∀ i, (W :> e) i ∈ M := Fin.cases hW he
  have hBounded := (boundedInternalSetTemplateInstantiationWitness_membershipBounded φ).subst
    (![#1,#2,#3,#4,#0] : Fin 5 → Semiterm ℒₛₑₜ Empty 5)
  have hActual := (hBounded.evalInSet_iff
    (fun a ha b hb ↦ hM.transitive a ha b hb) _ Empty.elim hEnv
    (fun i ↦ nomatch i)).mp hBody
  apply (eval_internalSetTemplateInstantiationVerifier_iff φ e).mp
  simp only [internalSetTemplateInstantiationVerifier,Semiformula.eval_ex]
  exact ⟨W,hActual⟩

/-- Actual HF certificate containers give exact local verification in
any transitive carrier containing HF by inclusion. The stronger HF premise
on the whole target name set remains explicit in the right-hand side. -/
theorem evalInSet_internalSetTemplateInstantiationVerifier_of_hf_subset {k : ℕ}
    (φ : Semisentence ℒₛₑₜ k) {M : V} (hM : IsTransitive M)
    (hHF : cumulativeHierarchy (ω : V) ⊆ M)
    (e : Fin 4 → V) (he : ∀ i, e i ∈ M) :
    evalInSet M e Empty.elim (internalSetTemplateInstantiationVerifier φ) ↔
      e 1 ∈ cumulativeHierarchy (ω : V) ∧ e 2 ∈ (ω : V) ∧
        e 3 ∈ internalSetTerms (e 1) (e 2) ^ (k : V) ∧
        e 0 = internalSetBoundedTemplateInstance φ (e 1) (e 2) (e 3) := by
  constructor
  · exact evalInSet_internalSetTemplateInstantiationVerifier_sound φ hM e he
  · rintro ⟨hX,hn,hb,hy⟩
    obtain ⟨W,hW,hAccept⟩ := exists_hf_boundedInternalSetTemplateInstantiationWitness φ hX hn hb
    have hActual : V ⊧/(W :> e)
        ((boundedInternalSetTemplateInstantiationWitness φ).subst ![#1,#2,#3,#4,#0]) := by
      rw [Semiformula.eval_substs]
      have hEnv : (fun i ↦ (![#1,#2,#3,#4,#0] i :
          Semiterm ℒₛₑₜ Empty 5).valm V (W :> e) Empty.elim) =
          ![e 0,e 1,e 2,e 3,W] := by
        funext i
        fin_cases i <;> rfl
      rw [hEnv,hy]
      exact hAccept
    simp only [internalSetTemplateInstantiationVerifier,evalInSet_exs_iff]
    refine ⟨W,hHF _ hW,?_⟩
    have hEnv : ∀ i, (W :> e) i ∈ M := Fin.cases (hHF _ hW) he
    exact (((boundedInternalSetTemplateInstantiationWitness_membershipBounded φ).subst _).evalInSet_iff
      (fun a ha b hb ↦ hM.transitive a ha b hb) _ Empty.elim hEnv
      (fun i ↦ nomatch i)).mpr hActual

end LO.FirstOrder.SetTheory
