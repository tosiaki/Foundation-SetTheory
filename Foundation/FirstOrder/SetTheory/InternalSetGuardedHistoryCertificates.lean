module

public import Foundation.FirstOrder.SetTheory.InternalSetGuardedHistoryBounds
public import Foundation.FirstOrder.SetTheory.InternalSetGuardedHistoryTyped
import Mathlib.Tactic.FinCases

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- Whole sparse-history verification, an actual requested row, and an
HF decoder for the common support. Arguments y,q,p,d,h,A,B,C,c,D,E,f.
The seed remains a parameter and need not be HF. -/
def boundedInternalSetGuardedHistoryOutputCore (φ : Semisentence ℒₛₑₜ 6) :
    Semisentence ℒₛₑₜ 12 :=
  (boundedInternalSetGuardedHistory φ).subst ![#4,#1,#5,#6,#7] ⋏
    boundedHFDecodeWitness.subst ![#7,#8,#9,#10,#11] ⋏
      membershipBex #7 (boundedPairMemGraph #5 #3 #0 ⋏ boundedPairMemGraph #0 #4 #1)

theorem boundedInternalSetGuardedHistoryOutputCore_membershipBounded
    {φ : Semisentence ℒₛₑₜ 6} (hφ : IsMembershipBounded φ) :
    IsMembershipBounded (boundedInternalSetGuardedHistoryOutputCore φ) :=
  .and ((boundedInternalSetGuardedHistory_membershipBounded hφ).subst _)
    (.and (boundedHFDecodeWitness_membershipBounded.subst _)
      (.bex #7 (.and (boundedPairMemGraph_membershipBounded _ _ _)
        (boundedPairMemGraph_membershipBounded _ _ _))))

/-- All eight actual histories/support/decoder auxiliaries are bounded
by W. Only the leading support W in the verifier is unrestricted. -/
def boundedInternalSetGuardedHistoryOutputWitness (φ : Semisentence ℒₛₑₜ 6) :
    Semisentence ℒₛₑₜ 5 :=
  membershipBex #4 (membershipBex #5 (membershipBex #6 (membershipBex #7
    (membershipBex #8 (membershipBex #9 (membershipBex #10 (membershipBex #11
      ((boundedInternalSetGuardedHistoryOutputCore φ).subst
        ![#8,#9,#10,#11,#7,#6,#5,#4,#3,#2,#1,#0]))))))))

theorem boundedInternalSetGuardedHistoryOutputWitness_membershipBounded
    {φ : Semisentence ℒₛₑₜ 6} (hφ : IsMembershipBounded φ) :
    IsMembershipBounded (boundedInternalSetGuardedHistoryOutputWitness φ) :=
  .bex #4 (.bex #5 (.bex #6 (.bex #7 (.bex #8 (.bex #9 (.bex #10 (.bex #11
    ((boundedInternalSetGuardedHistoryOutputCore_membershipBounded hφ).subst _))))))))

/-- A literal Sigma-one verifier for a requested whole sparse computation. -/
def internalSetGuardedHistoryOutputVerifier (φ : Semisentence ℒₛₑₜ 6) :
    Semisentence ℒₛₑₜ 4 :=
  ∃⁰ (boundedInternalSetGuardedHistoryOutputWitness φ).subst ![#1,#2,#3,#4,#0]

theorem internalSetGuardedHistoryOutputVerifier_sigmaOne
    {φ : Semisentence ℒₛₑₜ 6} (hφ : IsMembershipBounded φ) :
    IsLevyFormula 𝚺 1 (internalSetGuardedHistoryOutputVerifier φ) :=
  (IsLevyFormula.of_bounded 𝚷
    ((boundedInternalSetGuardedHistoryOutputWitness_membershipBounded hφ).subst _)).sigma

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
theorem eval_boundedInternalSetGuardedHistoryOutputCore_iff
    (φ : Semisentence ℒₛₑₜ 6) (e : Fin 12 → V) :
    V ⊧/e (boundedInternalSetGuardedHistoryOutputCore φ) ↔
      (V ⊧/![e 4,e 1,e 5,e 6,e 7] (boundedInternalSetGuardedHistory φ)) ∧
        (V ⊧/![e 7,e 8,e 9,e 10,e 11] boundedHFDecodeWitness) ∧
          ∃ r ∈ e 7, ⟨e 2,r⟩ₖ ∈ e 4 ∧ ⟨e 3,e 0⟩ₖ ∈ r := by
  simp only [boundedInternalSetGuardedHistoryOutputCore,
    LogicalConnective.HomClass.map_and,LogicalConnective.Prop.and_eq,
    Semiformula.eval_substs,eval_membershipBex,eval_boundedPairMemGraph_iff,
    Semiterm.val_bvar,Matrix.cons_val,val_terms_cons,val_terms_empty]

attribute [local irreducible] boundedInternalSetGuardedHistoryOutputCore

omit [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙] in
theorem eval_boundedInternalSetGuardedHistoryOutputWitness_iff
    (φ : Semisentence ℒₛₑₜ 6) (e : Fin 5 → V) :
    V ⊧/e (boundedInternalSetGuardedHistoryOutputWitness φ) ↔
      ∃ h ∈ e 4, ∃ A ∈ e 4, ∃ B ∈ e 4, ∃ C ∈ e 4,
        ∃ c ∈ e 4, ∃ D ∈ e 4, ∃ E ∈ e 4, ∃ f ∈ e 4,
          V ⊧/![e 0,e 1,e 2,e 3,h,A,B,C,c,D,E,f]
            (boundedInternalSetGuardedHistoryOutputCore φ) := by
  simp only [boundedInternalSetGuardedHistoryOutputWitness,eval_membershipBex,
    Semiformula.eval_substs,Semiterm.val_bvar,Matrix.cons_val,val_terms_cons,val_terms_empty]

attribute [local irreducible] boundedInternalSetGuardedHistoryOutputWitness

/-- Decoding the actual common support prevents an arbitrary infinite
source from being smuggled into a purported finite computation. Every
requested outer and inner row is checked rather than using a default lookup. -/
theorem boundedInternalSetGuardedHistoryOutputCore_sound
    {k : V} {E : V → V → V → V → V} [ℒₛₑₜ-function₄[V] E]
    {φ : Semisentence ℒₛₑₜ 6} (hP : IsInternalSetEnumeratorProduction k E φ)
    (e : Fin 12 → V)
    (h : V ⊧/e (boundedInternalSetGuardedHistoryOutputCore φ)) :
    e 2 ∈ cumulativeHierarchy (ω : V) ∧ e 3 ∈ (ω : V) ∧
      e 0 = internalSetGuardedEliminationPackedAt E (e 1) (e 3) (e 2) := by
  obtain ⟨hHistory,hHF,r,_hr,hpr,hdy⟩ :=
    (eval_boundedInternalSetGuardedHistoryOutputCore_iff φ e).mp h
  have hSparse := boundedInternalSetGuardedHistory_sound hP
    (boundedHFDecodeWitness_output_mem_cumulativeHierarchy_omega hHF) hHistory
  have hp := mem_domain_of_kpair_mem hpr
  have hr : (e 4) ‘ (e 2) = r := value_eq_of_kpair_mem hSparse.1.1.mem_function hpr
  have hd : e 3 ∈ domain ((e 4) ‘ (e 2)) :=
    hr.symm ▸ mem_domain_of_kpair_mem hdy
  exact ⟨hSparse.2.1 _ hp,hSparse.2.2 _ hp _ hd,hSparse.row_pair_eq hpr hdy⟩

theorem boundedInternalSetGuardedHistoryOutputWitness_sound
    {k : V} {E : V → V → V → V → V} [ℒₛₑₜ-function₄[V] E]
    {φ : Semisentence ℒₛₑₜ 6} (hP : IsInternalSetEnumeratorProduction k E φ)
    {y q p d W : V}
    (h : V ⊧/![y,q,p,d,W] (boundedInternalSetGuardedHistoryOutputWitness φ)) :
    p ∈ cumulativeHierarchy (ω : V) ∧ d ∈ (ω : V) ∧
      y = internalSetGuardedEliminationPackedAt E q d p := by
  obtain ⟨h,_hh,A,_hA,B,_hB,C,_hC,c,_hc,D,_hD,Z,_hZ,f,_hf,hCore⟩ :=
    (eval_boundedInternalSetGuardedHistoryOutputWitness_iff φ _).mp h
  exact boundedInternalSetGuardedHistoryOutputCore_sound hP _ hCore

private theorem guarded_history_finite_hf {j : ℕ} (a : Fin j → V)
    (ha : ∀ i, a i ∈ cumulativeHierarchy (ω : V)) :
    quoteInternalFiniteSet a Finset.univ ∈ cumulativeHierarchy (ω : V) :=
  (quoteInternalFiniteSet_isFinite a Finset.univ).mem_cumulativeHierarchy_omega (by
    intro x hx
    obtain ⟨i,_hi,rfl⟩ := mem_quoteInternalFiniteSet.mp hx
    exact ha i)

/-- Whole-history existence from actual pointwise productions, without
requiring HF of the seed or its marker. Source/read/body assumptions must
be discharged by the pointwise producer, not inferred from this packaging. -/
theorem exists_hf_boundedInternalSetGuardedHistoryOutputWitness
    {k : V} {E : V → V → V → V → V} {φ : Semisentence ℒₛₑₜ 6}
    (hP : IsInternalSetEnumeratorProduction k E φ) {y q p d h r : V}
    (hh : IsInternalSetGuardedEliminationSparseGraph E q h)
    (hHF : h ∈ cumulativeHierarchy (ω : V))
    (hpr : ⟨p,r⟩ₖ ∈ h) (hdy : ⟨d,y⟩ₖ ∈ r)
    (hLocal : ∀ a ∈ domain h, ∀ l ∈ domain (h ‘ a),
      ∃ C ∈ cumulativeHierarchy (ω : V),
        V ⊧/![(h ‘ a) ‘ l,q,a,h,l,C] (boundedInternalSetGuardedEliminationStepWitness φ)) :
    ∃ W ∈ cumulativeHierarchy (ω : V),
      V ⊧/![y,q,p,d,W] (boundedInternalSetGuardedHistoryOutputWitness φ) := by
  obtain ⟨A,hA,B,hB,C,hC,hHistory⟩ :=
    exists_hf_boundedInternalSetGuardedHistory hP hh hHF hLocal
  obtain ⟨c,hc,D,hD,Z,hZ,f,hf,hDecode⟩ := exists_hf_boundedHFMembershipWitness hC
  let values : Fin 8 → V := ![h,A,B,C,c,D,Z,f]
  let W := quoteInternalFiniteSet values Finset.univ
  have hValues : ∀ i, values i ∈ cumulativeHierarchy (ω : V) := by
    simp only [Fin.forall_fin_succ]
    exact ⟨hHF,hA,hB,hC,hc,hD,hZ,hf,fun i ↦ Fin.elim0 i⟩
  have hMem (i : Fin 8) : values i ∈ W :=
    mem_quoteInternalFiniteSet.mpr ⟨i,Finset.mem_univ i,rfl⟩
  have hIndexed : V ⊧/![h,A,B,C] boundedIndexedFunction :=
    ((eval_boundedInternalSetGuardedHistory_iff φ _).mp hHistory).2.2.2.1
  have hrC : r ∈ C := (boundedIndexedFunction_actual_row hIndexed hpr).2.1
  refine ⟨W,guarded_history_finite_hf values hValues,?_⟩
  apply (eval_boundedInternalSetGuardedHistoryOutputWitness_iff φ _).mpr
  refine ⟨h,hMem 0,A,hMem 1,B,hMem 2,C,hMem 3,c,hMem 4,D,hMem 5,Z,hMem 6,f,hMem 7,?_⟩
  exact (eval_boundedInternalSetGuardedHistoryOutputCore_iff φ _).mpr
    ⟨hHistory,hDecode,r,hrC,hpr,hdy⟩

/-- Structural soundness transfers only the literal bounded matrix.
It needs actual parameters in a transitive carrier, not local ZF or HF
inclusion in that carrier. Ambient native recursion uses definability of E. -/
theorem evalInSet_internalSetGuardedHistoryOutputVerifier_sound
    {k : V} {E : V → V → V → V → V} [ℒₛₑₜ-function₄[V] E]
    {φ : Semisentence ℒₛₑₜ 6} (hP : IsInternalSetEnumeratorProduction k E φ)
    {M : V} (hM : IsTransitive M) (e : Fin 4 → V) (he : ∀ i, e i ∈ M) :
    evalInSet M e Empty.elim (internalSetGuardedHistoryOutputVerifier φ) →
      e 2 ∈ cumulativeHierarchy (ω : V) ∧ e 3 ∈ (ω : V) ∧
        e 0 = internalSetGuardedEliminationPackedAt E (e 1) (e 3) (e 2) := by
  intro h
  simp only [internalSetGuardedHistoryOutputVerifier,evalInSet_exs_iff] at h
  obtain ⟨W,hW,hBody⟩ := h
  have hEnv : ∀ i, (W :> e) i ∈ M := Fin.cases hW he
  have hBounded := (boundedInternalSetGuardedHistoryOutputWitness_membershipBounded hP.bounded).subst
    (![#1,#2,#3,#4,#0] : Fin 5 → Semiterm ℒₛₑₜ Empty 5)
  have hActual := (hBounded.evalInSet_iff
    (fun a ha b hb ↦ hM.transitive a ha b hb) _ Empty.elim hEnv (fun i ↦ nomatch i)).mp hBody
  rw [Semiformula.eval_substs] at hActual
  have hArgs : (fun i ↦ (![#1,#2,#3,#4,#0] i :
      Semiterm ℒₛₑₜ Empty 5).valm V (W :> e) Empty.elim) = ![e 0,e 1,e 2,e 3,W] := by
    funext i
    fin_cases i <;> rfl
  rw [hArgs] at hActual
  exact boundedInternalSetGuardedHistoryOutputWitness_sound hP hActual


/-- A typed native source has a whole literal sparse certificate. The
ordinary-data tail is HF; neither the hole marker nor the whole seed is required to be HF.
Definability of E is for ambient native recursion, not syntax selection. -/
theorem internalSetGuardedHistoryOutput_complete
    {k : V} {E : V → V → V → V → V} [ℒₛₑₜ-function₄[V] E]
    {F : V → V} {φ : Semisentence ℒₛₑₜ 6}
    (hP : IsInternalSetEnumeratorProduction k E φ)
    (hE : IsInternalSetDeterministicEnumerator k F E)
    {s X n t d p : V} (hn : n ∈ (ω : V))
    (ht : t ∈ internalSetTerms X n ^ k)
    (hTail : kpair.π₂ (internalSetGuardedEliminationSeed s X n t) ∈ cumulativeHierarchy (ω : V))
    (hpHF : p ∈ cumulativeHierarchy (ω : V)) (hd : d ∈ (ω : V))
    (hp : IsInternalBoundedFormula (insert s X)
      (internalSetGuardedEliminationContextAt (internalSetGuardedEliminationSeed s X n t) d) p) :
    ∃ W ∈ cumulativeHierarchy (ω : V),
      V ⊧/![internalSetGuardedEliminationAt E s X n t d p,
        internalSetGuardedEliminationSeed s X n t,p,d,W]
        (boundedInternalSetGuardedHistoryOutputWitness φ) := by
  have hX : X ∈ cumulativeHierarchy (ω : V) := by
    simpa only [internalSetGuardedEliminationSeed,kpair.π₁_kpair,kpair.π₂_kpair] using
      IsOrdinal.ω.kpair_fst_mem_cumulativeHierarchy hTail
  have hNames : X ⊆ cumulativeHierarchy (ω : V) :=
    (cumulativeHierarchy_isTransitive IsOrdinal.ω).transitive X hX
  obtain ⟨h,hHF,hh,⟨r,hpr,hdy⟩,hRows⟩ :=
    exists_hf_internalSetGuardedHistory_row_certificates hP hE hn ht hTail hpHF hd hp hNames
  exact exists_hf_boundedInternalSetGuardedHistoryOutputWitness hP hh hHF hpr hdy hRows

theorem internalSetGuardedHistoryOutput_eq_iff_hf_bounded_certificate
    {k : V} {E : V → V → V → V → V} [ℒₛₑₜ-function₄[V] E]
    {F : V → V} {φ : Semisentence ℒₛₑₜ 6}
    (hP : IsInternalSetEnumeratorProduction k E φ)
    (hE : IsInternalSetDeterministicEnumerator k F E)
    {s X n t d p : V} (hn : n ∈ (ω : V))
    (ht : t ∈ internalSetTerms X n ^ k)
    (hTail : kpair.π₂ (internalSetGuardedEliminationSeed s X n t) ∈ cumulativeHierarchy (ω : V))
    (hpHF : p ∈ cumulativeHierarchy (ω : V)) (hd : d ∈ (ω : V))
    (hp : IsInternalBoundedFormula (insert s X)
      (internalSetGuardedEliminationContextAt (internalSetGuardedEliminationSeed s X n t) d) p)
    (y : V) :
    y = internalSetGuardedEliminationAt E s X n t d p ↔
      ∃ W ∈ cumulativeHierarchy (ω : V),
        V ⊧/![y,internalSetGuardedEliminationSeed s X n t,p,d,W]
          (boundedInternalSetGuardedHistoryOutputWitness φ) := by
  constructor
  · rintro rfl
    exact internalSetGuardedHistoryOutput_complete hP hE hn ht hTail hpHF hd hp
  · rintro ⟨W,_hW,h⟩
    exact (boundedInternalSetGuardedHistoryOutputWitness_sound hP h).2.2

/-- Exact local verification is obtained from the actual HF certificate.
Only a bounded formula is transferred. The carrier may be any transitive
set containing HF and the actual parameters; local ZF is not required. -/
theorem evalInSet_internalSetGuardedHistoryOutputVerifier_of_hf_subset
    {k : V} {E : V → V → V → V → V} [ℒₛₑₜ-function₄[V] E]
    {F : V → V} {φ : Semisentence ℒₛₑₜ 6}
    (hP : IsInternalSetEnumeratorProduction k E φ)
    (hE : IsInternalSetDeterministicEnumerator k F E)
    {M s X n t : V} (hM : IsTransitive M) (hHF : cumulativeHierarchy (ω : V) ⊆ M)
    (e : Fin 4 → V) (he : ∀ i, e i ∈ M)
    (hSeed : e 1 = internalSetGuardedEliminationSeed s X n t)
    (hn : n ∈ (ω : V)) (ht : t ∈ internalSetTerms X n ^ k)
    (hTail : kpair.π₂ (e 1) ∈ cumulativeHierarchy (ω : V))
    (hpHF : e 2 ∈ cumulativeHierarchy (ω : V)) (hd : e 3 ∈ (ω : V))
    (hp : IsInternalBoundedFormula (insert s X)
      (internalSetGuardedEliminationContextAt (e 1) (e 3)) (e 2)) :
    evalInSet M e Empty.elim (internalSetGuardedHistoryOutputVerifier φ) ↔
      e 0 = internalSetGuardedEliminationPackedAt E (e 1) (e 3) (e 2) := by
  constructor
  · intro h
    exact (evalInSet_internalSetGuardedHistoryOutputVerifier_sound hP hM e he h).2.2
  · intro hy
    have hTail' : kpair.π₂ (internalSetGuardedEliminationSeed s X n t) ∈
        cumulativeHierarchy (ω : V) := hSeed ▸ hTail
    have hp' : IsInternalBoundedFormula (insert s X)
        (internalSetGuardedEliminationContextAt (internalSetGuardedEliminationSeed s X n t) (e 3)) (e 2) :=
      hSeed ▸ hp
    have hy' : e 0 = internalSetGuardedEliminationAt E s X n t (e 3) (e 2) := by
      simpa only [internalSetGuardedEliminationAt,hSeed] using hy
    obtain ⟨W,hW,hAccept⟩ :=
      (internalSetGuardedHistoryOutput_eq_iff_hf_bounded_certificate hP hE hn ht hTail' hpHF hd hp' (e 0)).mp hy'
    rw [← hSeed] at hAccept
    have hActual : V ⊧/(W :> e)
        ((boundedInternalSetGuardedHistoryOutputWitness φ).subst ![#1,#2,#3,#4,#0]) := by
      rw [Semiformula.eval_substs]
      have hArgs : (fun i ↦ (![#1,#2,#3,#4,#0] i :
          Semiterm ℒₛₑₜ Empty 5).valm V (W :> e) Empty.elim) = ![e 0,e 1,e 2,e 3,W] := by
        funext i
        fin_cases i <;> rfl
      rw [hArgs]
      exact hAccept
    simp only [internalSetGuardedHistoryOutputVerifier,evalInSet_exs_iff]
    refine ⟨W,hHF _ hW,?_⟩
    have hEnv : ∀ i, (W :> e) i ∈ M := Fin.cases (hHF _ hW) he
    exact (((boundedInternalSetGuardedHistoryOutputWitness_membershipBounded hP.bounded).subst _).evalInSet_iff
      (fun a ha b hb ↦ hM.transitive a ha b hb) _ Empty.elim hEnv (fun i ↦ nomatch i)).mpr hActual

end LO.FirstOrder.SetTheory

