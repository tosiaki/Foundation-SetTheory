module

public import Foundation.FirstOrder.SetTheory.InternalSetDeterministicBodyElimination
public import Foundation.FirstOrder.SetTheory.InternalSetBoundedBodyProduction
public import Foundation.FirstOrder.SetTheory.InternalSetBodyInstantiationCertificates
public import Foundation.FirstOrder.SetTheory.InternalSetGuardedHistoryCertificates
import Mathlib.Tactic.FinCases

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- Literal production of the named bound-output body compiler.
Arguments y,X,n,t,p,W. The ten auxiliaries are the enlarged free context,
one, hole code, instantiated source, argument pair, seed tail, seed,
zero, and actual instantiation/guarded certificate supports. Both inner
supports remain literal; no semantic formula witness is selected. -/
def boundedInternalSetDeterministicBodyWitness (φ : Semisentence ℒₛₑₜ 6) :
    Semisentence ℒₛₑₜ 6 :=
  membershipBex #5 (membershipBex #6 (membershipBex #7 (membershipBex #8
    (membershipBex #9 (membershipBex #10 (membershipBex #11 (membershipBex #12
      (membershipBex #13 (membershipBex #14
        (boundedInsertGraph #9 #11 #11 ⋏
          boundedNumeralGraph 1 #8 ⋏ boundedKPairGraph #7 #8 #11 ⋏
            boundedKPairGraph #5 #12 #13 ⋏ boundedKPairGraph #4 #11 #5 ⋏
              boundedKPairGraph #3 #11 #4 ⋏ boundedNumeralGraph 0 #2 ⋏
                boundedInternalSetBodyInstantiationWitness.subst ![#6,#9,#12,#7,#14,#1] ⋏
                  (boundedInternalSetGuardedHistoryOutputWitness φ).subst
                    ![#10,#3,#6,#2,#0]))))))))))

theorem boundedInternalSetDeterministicBodyWitness_membershipBounded
    {φ : Semisentence ℒₛₑₜ 6} (hφ : IsMembershipBounded φ) :
    IsMembershipBounded (boundedInternalSetDeterministicBodyWitness φ) :=
  .bex #5 (.bex #6 (.bex #7 (.bex #8 (.bex #9 (.bex #10 (.bex #11 (.bex #12
    (.bex #13 (.bex #14
      (.and (boundedInsertGraph_membershipBounded _ _ _)
        (.and (boundedNumeralGraph_membershipBounded _ _)
          (.and (boundedKPairGraph_membershipBounded _ _ _)
            (.and (boundedKPairGraph_membershipBounded _ _ _)
              (.and (boundedKPairGraph_membershipBounded _ _ _)
                (.and (boundedKPairGraph_membershipBounded _ _ _)
                  (.and (boundedNumeralGraph_membershipBounded _ _)
                    (.and (boundedInternalSetBodyInstantiationWitness_membershipBounded.subst _)
                      ((boundedInternalSetGuardedHistoryOutputWitness_membershipBounded hφ).subst _))))))))))))))))))

def internalSetDeterministicBodyVerifier (φ : Semisentence ℒₛₑₜ 6) :
    Semisentence ℒₛₑₜ 5 :=
  ∃⁰ (boundedInternalSetDeterministicBodyWitness φ).subst ![#1,#2,#3,#4,#5,#0]

theorem internalSetDeterministicBodyVerifier_sigmaOne
    {φ : Semisentence ℒₛₑₜ 6} (hφ : IsMembershipBounded φ) :
    IsLevyFormula 𝚺 1 (internalSetDeterministicBodyVerifier φ) :=
  (IsLevyFormula.of_bounded 𝚷
    ((boundedInternalSetDeterministicBodyWitness_membershipBounded hφ).subst _)).sigma

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

omit [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙] in
@[simp] private theorem val_terms_cons (t : Semiterm ℒₛₑₜ ξ n)
    (v : Fin j → Semiterm ℒₛₑₜ ξ n) (e : Fin n → V) (ε : ξ → V) :
    (fun i ↦ ((t :> v) i).valm V e ε) =
      (t.valm V e ε :> fun i ↦ (v i).valm V e ε) := by
  funext i
  cases i using Fin.cases <;> rfl

omit [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙] in
@[simp] private theorem val_terms_empty (e : Fin n → V) (ε : ξ → V) :
    (fun i ↦ ((![] : Fin 0 → Semiterm ℒₛₑₜ ξ n) i).valm V e ε) = ![] :=
  Subsingleton.elim _ _

omit [V ⊧ₘ* 𝗭𝗙] in
theorem eval_boundedInternalSetDeterministicBodyWitness_iff
    (φ : Semisentence ℒₛₑₜ 6) (e : Fin 6 → V) :
    V ⊧/e (boundedInternalSetDeterministicBodyWitness φ) ↔
      ∃ Y ∈ e 5, ∃ one ∈ e 5, ∃ hole ∈ e 5, ∃ source ∈ e 5,
        ∃ nt ∈ e 5, ∃ tail ∈ e 5, ∃ seed ∈ e 5, ∃ zero ∈ e 5,
          ∃ WI ∈ e 5, ∃ WG ∈ e 5,
            Y = insert (e 1) (e 1) ∧ one = (1 : V) ∧ hole = ⟨one,e 1⟩ₖ ∧
              nt = ⟨e 2,e 3⟩ₖ ∧ tail = ⟨e 1,nt⟩ₖ ∧ seed = ⟨e 1,tail⟩ₖ ∧ zero = (0 : V) ∧
                (V ⊧/![source,Y,e 2,hole,e 4,WI] boundedInternalSetBodyInstantiationWitness) ∧
                  V ⊧/![e 0,seed,source,zero,WG] (boundedInternalSetGuardedHistoryOutputWitness φ) := by
  have hInst (ρ : Fin 16 → V) :
      V ⊧/ρ (boundedInternalSetBodyInstantiationWitness.subst ![#6,#9,#12,#7,#14,#1]) ↔
        V ⊧/![ρ 6,ρ 9,ρ 12,ρ 7,ρ 14,ρ 1] boundedInternalSetBodyInstantiationWitness := by
    rw [Semiformula.eval_substs]
    have hArgs : (fun i ↦ (![#6,#9,#12,#7,#14,#1] i :
        Semiterm ℒₛₑₜ Empty 16).valm V ρ Empty.elim) = ![ρ 6,ρ 9,ρ 12,ρ 7,ρ 14,ρ 1] := by
      funext i
      fin_cases i <;> rfl
    rw [hArgs]
  have hGuard (ρ : Fin 16 → V) :
      V ⊧/ρ ((boundedInternalSetGuardedHistoryOutputWitness φ).subst ![#10,#3,#6,#2,#0]) ↔
        V ⊧/![ρ 10,ρ 3,ρ 6,ρ 2,ρ 0] (boundedInternalSetGuardedHistoryOutputWitness φ) := by
    rw [Semiformula.eval_substs]
    have hArgs : (fun i ↦ (![#10,#3,#6,#2,#0] i :
        Semiterm ℒₛₑₜ Empty 16).valm V ρ Empty.elim) = ![ρ 10,ρ 3,ρ 6,ρ 2,ρ 0] := by
      funext i
      fin_cases i <;> rfl
    rw [hArgs]
  simp only [boundedInternalSetDeterministicBodyWitness,eval_membershipBex,
    LogicalConnective.HomClass.map_and,LogicalConnective.Prop.and_eq,
    Semiterm.val_bvar,Matrix.cons_val,hInst,hGuard,
    eval_boundedInsertGraph_iff,eval_boundedNumeralGraph_iff,eval_boundedKPairGraph_iff,
    cast_zero_def,cast_one_def]

attribute [local irreducible] boundedInternalSetDeterministicBodyWitness

variable {k : V} {E : V → V → V → V → V} {φ : Semisentence ℒₛₑₜ 6}
variable [ℒₛₑₜ-function₄[V] E]

/-- Exact raw soundness uses the two actual literal certificates, not
semantic existence or deterministic correctness of an operation. -/
theorem boundedInternalSetDeterministicBodyWitness_sound
    (hP : IsInternalSetEnumeratorProduction k E φ) {y X n t p W : V}
    (h : V ⊧/![y,X,n,t,p,W] (boundedInternalSetDeterministicBodyWitness φ)) :
    y = internalSetDeterministicBodyElimination E X n t p := by
  obtain ⟨Y,_hY,one,_hOne,hole,_hHole,source,_hSource,nt,_hnt,tail,_hTail,
    seed,_hSeed,zero,_hZero,WI,_hWI,WG,_hWG,rfl,rfl,rfl,rfl,rfl,rfl,rfl,hInst,hGuard⟩ :=
    (eval_boundedInternalSetDeterministicBodyWitness_iff φ _).mp h
  have hSource := (boundedInternalSetBodyInstantiationWitness_sound hInst).2.2.2
  have hOutput := (boundedInternalSetGuardedHistoryOutputWitness_sound hP hGuard).2.2
  rw [hSource] at hOutput
  exact hOutput

omit [V ⊧ₘ* 𝗭𝗙] in
/-- Arbitrary enlargement of the outer support preserves the original
inner certificates exactly; it does not need enlarged-support transitivity. -/
theorem boundedInternalSetDeterministicBodyWitness_mono_support
    {y X n t p W D : V} (hWD : W ⊆ D)
    (h : V ⊧/![y,X,n,t,p,W] (boundedInternalSetDeterministicBodyWitness φ)) :
    V ⊧/![y,X,n,t,p,D] (boundedInternalSetDeterministicBodyWitness φ) := by
  obtain ⟨Y,hY,one,hOne,hole,hHole,source,hSource,nt,hnt,tail,hTail,
    seed,hSeed,zero,hZero,WI,hWI,WG,hWG,hEq⟩ :=
    (eval_boundedInternalSetDeterministicBodyWitness_iff φ _).mp h
  exact (eval_boundedInternalSetDeterministicBodyWitness_iff φ _).mpr
    ⟨Y,hWD _ hY,one,hWD _ hOne,hole,hWD _ hHole,source,hWD _ hSource,nt,hWD _ hnt,
      tail,hWD _ hTail,seed,hWD _ hSeed,zero,hWD _ hZero,WI,hWD _ hWI,WG,hWD _ hWG,hEq⟩

private theorem body_certificate_finite_hf {j : ℕ} (a : Fin j → V)
    (ha : ∀ i, a i ∈ cumulativeHierarchy (ω : V)) :
    quoteInternalFiniteSet a Finset.univ ∈ cumulativeHierarchy (ω : V) :=
  (quoteInternalFiniteSet_isFinite a Finset.univ).mem_cumulativeHierarchy_omega (by
    intro x hx
    obtain ⟨i,_hi,rfl⟩ := mem_quoteInternalFiniteSet.mp hx
    exact ha i)

/-- Completeness retains actual mapHF for arbitrary native arity.
It is not inferred from typing (in particular when the arity is infinite).
The source is bounded; no full-source production contract is asserted. -/
theorem internalSetDeterministicBody_complete
    {F : V → V} (hP : IsInternalSetEnumeratorProduction k E φ)
    (hE : IsInternalSetDeterministicEnumerator k F E) {X n t p : V}
    (hX : X ∈ cumulativeHierarchy (ω : V))
    (ht : t ∈ internalSetTerms X n ^ k) (htHF : t ∈ cumulativeHierarchy (ω : V))
    (hp : IsInternalBoundedFormula X (succ n) p) :
    internalSetDeterministicBodyElimination E X n t p ∈ cumulativeHierarchy (ω : V) ∧
      ∃ W ∈ cumulativeHierarchy (ω : V),
        V ⊧/![internalSetDeterministicBodyElimination E X n t p,X,n,t,p,W]
          (boundedInternalSetDeterministicBodyWitness φ) := by
  have hn : n ∈ (ω : V) :=
    IsOrdinal.ω.transitive (succ n) hp.formula.context_mem_omega n (mem_succ_self n)
  have hY : insert X X ∈ cumulativeHierarchy (ω : V) :=
    isLimitOrdinal_omega.insert_mem_cumulativeHierarchy hX hX
  have hHole : IsInternalSetTerm (insert X X) n (internalSetFvar X) :=
    isInternalSetTerm_fvar_iff.mpr ⟨hn,by simp⟩
  have hpY : IsInternalBoundedFormula (insert X X) (succ n) p :=
    hp.mono_free (fun i hi ↦ by simp [hi])
  let source := internalSetDeterministicBodySource X n p
  let nt := ⟨n,t⟩ₖ
  let tail := ⟨X,nt⟩ₖ
  let seed := internalSetGuardedEliminationSeed X X n t
  have hnHF := mem_cumulativeHierarchy_omega_of_mem_omega hn
  have hnt : nt ∈ cumulativeHierarchy (ω : V) :=
    isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy hnHF htHF
  have hTail : tail ∈ cumulativeHierarchy (ω : V) :=
    isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy hX hnt
  have hSeed : seed ∈ cumulativeHierarchy (ω : V) :=
    isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy hX hTail
  have hSource : source ∈ cumulativeHierarchy (ω : V) :=
    internalSetBoundedInstantiateBody_mem_cumulativeHierarchy_omega hY hHole hpY.formula
  obtain ⟨WI,hWI,hInst⟩ := exists_hf_boundedInternalSetBodyInstantiationWitness hY hHole hpY.formula
  have hSourceTyped : IsInternalBoundedFormula (insert X X)
      (internalSetGuardedEliminationContextAt seed (0 : V)) source := by
    simpa only [internalSetGuardedEliminationContextAt_zero,seed,internalSetGuardedEliminationSeed,
      kpair.π₁_kpair,kpair.π₂_kpair] using internalSetDeterministicBodySource_bounded hp
  have hTail' : kpair.π₂ seed ∈ cumulativeHierarchy (ω : V) := by
    simpa only [seed,internalSetGuardedEliminationSeed,kpair.π₂_kpair] using hTail
  obtain ⟨WG,hWG,hGuard⟩ :=
    internalSetGuardedHistoryOutput_complete hP hE hn ht hTail' hSource zero_mem_ω hSourceTyped
  let values : Fin 10 → V := ![insert X X,(1 : V),internalSetFvar X,source,nt,tail,seed,(0 : V),WI,WG]
  have hOne : (1 : V) ∈ cumulativeHierarchy (ω : V) :=
    mem_cumulativeHierarchy_omega_of_mem_omega (ofNat_mem_ω 1)
  have hHoleHF := internalSetFvar_mem_cumulativeHierarchy_omega hX
  have hZero : (0 : V) ∈ cumulativeHierarchy (ω : V) :=
    mem_cumulativeHierarchy_omega_of_mem_omega zero_mem_ω
  have hValues : ∀ i, values i ∈ cumulativeHierarchy (ω : V) := by
    simp only [Fin.forall_fin_succ]
    exact ⟨hY,hOne,hHoleHF,hSource,hnt,hTail,hSeed,hZero,hWI,hWG,fun i ↦ Fin.elim0 i⟩
  let W := quoteInternalFiniteSet values Finset.univ
  have hMem (i : Fin 10) : values i ∈ W :=
    mem_quoteInternalFiniteSet.mpr ⟨i,Finset.mem_univ i,rfl⟩
  have hOut := (internalSetDeterministicBodyElimination_bounded hE ht hp).formula.mem_cumulativeHierarchy_omega_of_free_codes
    ((cumulativeHierarchy_isTransitive IsOrdinal.ω).transitive X hX)
  refine ⟨hOut,W,body_certificate_finite_hf values hValues,?_⟩
  apply (eval_boundedInternalSetDeterministicBodyWitness_iff φ _).mpr
  exact ⟨insert X X,hMem 0,(1 : V),hMem 1,internalSetFvar X,hMem 2,source,hMem 3,
    nt,hMem 4,tail,hMem 5,seed,hMem 6,(0 : V),hMem 7,WI,hMem 8,WG,hMem 9,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,hInst,hGuard⟩

/-- The stronger existing enumerator contract is an input. The constructed
body compiler itself is packaged only with bounded-source completeness. -/
theorem internalSetDeterministicBodyElimination_production
    {F : V → V} (hP : IsInternalSetEnumeratorProduction k E φ)
    (hE : IsInternalSetDeterministicEnumerator k F E) :
    IsInternalSetBoundedSourceProduction k (internalSetDeterministicBodyElimination E)
      (boundedInternalSetDeterministicBodyWitness φ) := by
  refine ⟨boundedInternalSetDeterministicBodyWitness_membershipBounded hP.bounded,
    fun h ↦ boundedInternalSetDeterministicBodyWitness_sound hP h,
    fun hWD h ↦ boundedInternalSetDeterministicBodyWitness_mono_support hWD h,?_⟩
  intro X n t p hX ht htHF hp
  exact internalSetDeterministicBody_complete hP hE hX ht htHF hp

theorem internalSetDeterministicBody_eq_iff_hf_bounded_certificate
    {F : V → V} (hP : IsInternalSetEnumeratorProduction k E φ)
    (hE : IsInternalSetDeterministicEnumerator k F E) {X n t p : V}
    (hX : X ∈ cumulativeHierarchy (ω : V))
    (ht : t ∈ internalSetTerms X n ^ k) (htHF : t ∈ cumulativeHierarchy (ω : V))
    (hp : IsInternalBoundedFormula X (succ n) p) (y : V) :
    y = internalSetDeterministicBodyElimination E X n t p ↔
      ∃ W ∈ cumulativeHierarchy (ω : V),
        V ⊧/![y,X,n,t,p,W] (boundedInternalSetDeterministicBodyWitness φ) :=
  (internalSetDeterministicBodyElimination_production hP hE).eq_iff_hf_certificate hX ht htHF hp y

/-- Local soundness uses only transfer of the literal bounded matrix.
No local ZF or semantic correctness of F is assumed. -/
theorem evalInSet_internalSetDeterministicBodyVerifier_sound
    (hP : IsInternalSetEnumeratorProduction k E φ) {M : V}
    (hM : IsTransitive M) (e : Fin 5 → V) (he : ∀ i, e i ∈ M) :
    evalInSet M e Empty.elim (internalSetDeterministicBodyVerifier φ) →
      e 0 = internalSetDeterministicBodyElimination E (e 1) (e 2) (e 3) (e 4) := by
  intro h
  simp only [internalSetDeterministicBodyVerifier,evalInSet_exs_iff] at h
  obtain ⟨W,hW,hBody⟩ := h
  have hEnv : ∀ i, (W :> e) i ∈ M := Fin.cases hW he
  have hBounded := (boundedInternalSetDeterministicBodyWitness_membershipBounded hP.bounded).subst
    (![#1,#2,#3,#4,#5,#0] : Fin 6 → Semiterm ℒₛₑₜ Empty 6)
  have hActual := (hBounded.evalInSet_iff
    (fun a ha b hb ↦ hM.transitive a ha b hb) _ Empty.elim hEnv (fun i ↦ nomatch i)).mp hBody
  rw [Semiformula.eval_substs] at hActual
  have hArgs : (fun i ↦ (![#1,#2,#3,#4,#5,#0] i :
      Semiterm ℒₛₑₜ Empty 6).valm V (W :> e) Empty.elim) = ![e 0,e 1,e 2,e 3,e 4,W] := by
    funext i
    fin_cases i <;> rfl
  rw [hArgs] at hActual
  exact boundedInternalSetDeterministicBodyWitness_sound hP hActual

theorem evalInSet_internalSetDeterministicBodyVerifier_of_hf_subset
    {F : V → V} (hP : IsInternalSetEnumeratorProduction k E φ)
    (hE : IsInternalSetDeterministicEnumerator k F E) {M : V}
    (hM : IsTransitive M) (hHF : cumulativeHierarchy (ω : V) ⊆ M)
    (e : Fin 5 → V) (he : ∀ i, e i ∈ M)
    (hX : e 1 ∈ cumulativeHierarchy (ω : V))
    (ht : e 3 ∈ internalSetTerms (e 1) (e 2) ^ k)
    (htHF : e 3 ∈ cumulativeHierarchy (ω : V))
    (hp : IsInternalBoundedFormula (e 1) (succ (e 2)) (e 4)) :
    evalInSet M e Empty.elim (internalSetDeterministicBodyVerifier φ) ↔
      e 0 = internalSetDeterministicBodyElimination E (e 1) (e 2) (e 3) (e 4) := by
  constructor
  · exact evalInSet_internalSetDeterministicBodyVerifier_sound hP hM e he
  · intro hy
    obtain ⟨W,hW,hAccept⟩ :=
      (internalSetDeterministicBody_eq_iff_hf_bounded_certificate hP hE hX ht htHF hp (e 0)).mp hy
    have hActual : V ⊧/(W :> e)
        ((boundedInternalSetDeterministicBodyWitness φ).subst ![#1,#2,#3,#4,#5,#0]) := by
      rw [Semiformula.eval_substs]
      have hArgs : (fun i ↦ (![#1,#2,#3,#4,#5,#0] i :
          Semiterm ℒₛₑₜ Empty 6).valm V (W :> e) Empty.elim) = ![e 0,e 1,e 2,e 3,e 4,W] := by
        funext i
        fin_cases i <;> rfl
      rw [hArgs]
      exact hAccept
    simp only [internalSetDeterministicBodyVerifier,evalInSet_exs_iff]
    refine ⟨W,hHF _ hW,?_⟩
    have hEnv : ∀ i, (W :> e) i ∈ M := Fin.cases (hHF _ hW) he
    exact (((boundedInternalSetDeterministicBodyWitness_membershipBounded hP.bounded).subst _).evalInSet_iff
      (fun a ha b hb ↦ hM.transitive a ha b hb) _ Empty.elim hEnv (fun i ↦ nomatch i)).mpr hActual

/-- A concrete named Doubleton body, not an existential certificate. -/
noncomputable def internalGodelDoubletonBody (X n t p : V) : V :=
  internalSetDeterministicBodyElimination internalGodelDoubletonEnumeration X n t p

instance internalGodelDoubletonBody.definable : ℒₛₑₜ-function₄[V] internalGodelDoubletonBody := by
  change ℒₛₑₜ-function₄[V] (internalSetDeterministicBodyElimination internalGodelDoubletonEnumeration)
  infer_instance

theorem internalGodelDoubletonBody_production :
    IsInternalSetBoundedSourceProduction (2 : V) internalGodelDoubletonBody
      (boundedInternalSetDeterministicBodyWitness boundedInternalGodelDoubletonEnumerationWitness) :=
  internalSetDeterministicBodyElimination_production internalGodelDoubletonEnumeration_production
    internalGodelDoubletonEnumeration_deterministic

theorem internalGodelDoubletonBody_eliminates {X n t p : V}
    (ht : t ∈ internalSetTerms X n ^ (2 : V))
    (hp : IsInternalBoundedFormula X (succ n) p) :
    IsInternalSetBoundedFunctionElimination
      (fun w ↦ doubleton (w ‘ (0 : V)) (w ‘ (1 : V))) X n t p
      (internalGodelDoubletonBody X n t p) := by
  letI : ℒₛₑₜ-function₁[V] (fun w : V ↦ doubleton (w ‘ (0 : V)) (w ‘ (1 : V))) := by
    definability
  exact internalSetDeterministicBodyElimination_eliminates
    internalGodelDoubletonEnumeration_deterministic ht hp

theorem internalGodelDoubletonBody_complete {X n t p : V}
    (hX : X ∈ cumulativeHierarchy (ω : V)) (ht : t ∈ internalSetTerms X n ^ (2 : V))
    (hp : IsInternalBoundedFormula X (succ n) p) :
    internalGodelDoubletonBody X n t p ∈ cumulativeHierarchy (ω : V) ∧
      ∃ W ∈ cumulativeHierarchy (ω : V),
        V ⊧/![internalGodelDoubletonBody X n t p,X,n,t,p,W]
          (boundedInternalSetDeterministicBodyWitness boundedInternalGodelDoubletonEnumerationWitness) :=
  internalGodelDoubletonBody_production.complete_of_native_arity (ofNat_mem_ω 2) hX ht hp

end LO.FirstOrder.SetTheory

