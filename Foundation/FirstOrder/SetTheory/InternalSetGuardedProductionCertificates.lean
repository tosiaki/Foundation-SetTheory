module

public import Foundation.FirstOrder.SetTheory.InternalSetGuardedStateCertificates
public import Foundation.FirstOrder.SetTheory.InternalSetGuardedEliminationStepCertificates
public import Foundation.FirstOrder.SetTheory.InternalSetGuardedEliminationSparse
import Mathlib.Tactic.FinCases

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- An actual guarded step, with native state iteration and the current
step checked by literal bounded matrices. Arguments are y,q,p,H,d,C.
The hole is extracted through a member of the seed rather than through C:
an HF witness container therefore does not impose HF on the hole marker.
The seed is required to be a pair, but no grammar assumption is made by
this syntax. In particular accepted malformed sources still have exact
raw output. -/
def boundedInternalSetGuardedEliminationStepWitness
    (φ : Semisentence ℒₛₑₜ 6) : Semisentence ℒₛₑₜ 6 :=
  membershipBex #1 (membershipBex #0
    (membershipBex #7 (membershipBex #8 (membershipBex #9 (membershipBex #10
      (boundedKPairGraph #7 #4 #3 ⋏
        (boundedPi1Graph #2 #3 ⋏
          (boundedInternalSetGuardedStateWitness.subst ![#1,#0,#7,#10,#11] ⋏
            (boundedInternalSetGuardedEliminationCurrentStepWitness φ).subst
              ![#6,#4,#2,#1,#0,#8,#9,#10,#11]))))))))

theorem boundedInternalSetGuardedEliminationStepWitness_membershipBounded
    {φ : Semisentence ℒₛₑₜ 6} (hφ : IsMembershipBounded φ) :
    IsMembershipBounded (boundedInternalSetGuardedEliminationStepWitness φ) :=
  .bex #1 (.bex #0 (.bex #7 (.bex #8 (.bex #9 (.bex #10
    (.and (boundedKPairGraph_membershipBounded _ _ _)
      (.and (boundedPi1Graph_membershipBounded _ _)
        (.and (boundedInternalSetGuardedStateWitness_membershipBounded.subst _)
          ((boundedInternalSetGuardedEliminationCurrentStepWitness_membershipBounded hφ).subst _)))))))))

/-- One unrestricted support witness; the checking matrix itself is
membership-bounded. This certifies one actual step, not an entire sparse
recursion graph. -/
def internalSetGuardedEliminationStepVerifier
    (φ : Semisentence ℒₛₑₜ 6) : Semisentence ℒₛₑₜ 5 :=
  ∃⁰ (boundedInternalSetGuardedEliminationStepWitness φ).subst ![#1,#2,#3,#4,#5,#0]

theorem internalSetGuardedEliminationStepVerifier_sigmaOne
    {φ : Semisentence ℒₛₑₜ 6} (hφ : IsMembershipBounded φ) :
    IsLevyFormula 𝚺 1 (internalSetGuardedEliminationStepVerifier φ) :=
  (IsLevyFormula.of_bounded 𝚷
    ((boundedInternalSetGuardedEliminationStepWitness_membershipBounded hφ).subst _)).sigma

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

omit [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙] in
@[simp] private theorem val_terms_cons (t : Semiterm ℒₛₑₜ ξ n)
    (v : Fin k → Semiterm ℒₛₑₜ ξ n) (e : Fin n → V) (ε : ξ → V) :
    (fun i ↦ ((t :> v) i).valm V e ε) =
      (t.valm V e ε :> fun i ↦ (v i).valm V e ε) := by
  funext i
  cases i using Fin.cases <;> rfl

omit [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙] in
@[simp] private theorem val_terms_empty (e : Fin n → V) (ε : ξ → V) :
    (fun i ↦ ((![] : Fin 0 → Semiterm ℒₛₑₜ ξ n) i).valm V e ε) = ![] :=
  Subsingleton.elim _ _

omit [V ⊧ₘ* 𝗭𝗙] in
theorem eval_boundedInternalSetGuardedEliminationStepWitness_iff
    (φ : Semisentence ℒₛₑₜ 6) (e : Fin 6 → V) :
    V ⊧/e (boundedInternalSetGuardedEliminationStepWitness φ) ↔
      ∃ a ∈ e 1, ∃ s ∈ a, ∃ tail ∈ e 5, ∃ X ∈ e 5, ∃ N ∈ e 5, ∃ b ∈ e 5,
        e 1 = ⟨s,tail⟩ₖ ∧ X = kpair.π₁ tail ∧
          (V ⊧/![N,b,e 1,e 4,e 5] boundedInternalSetGuardedStateWitness) ∧
            V ⊧/![e 0,s,X,N,b,e 2,e 3,e 4,e 5]
              (boundedInternalSetGuardedEliminationCurrentStepWitness φ) := by
  have hState (ρ : Fin 12 → V) :
      V ⊧/ρ (boundedInternalSetGuardedStateWitness.subst ![#1,#0,#7,#10,#11]) ↔
        V ⊧/![ρ 1,ρ 0,ρ 7,ρ 10,ρ 11] boundedInternalSetGuardedStateWitness := by
    rw [Semiformula.eval_substs]
    have hArgs : (fun i ↦ (![#1,#0,#7,#10,#11] i :
        Semiterm ℒₛₑₜ Empty 12).valm V ρ Empty.elim) = ![ρ 1,ρ 0,ρ 7,ρ 10,ρ 11] := by
      funext i
      fin_cases i <;> rfl
    rw [hArgs]
  have hStep (ρ : Fin 12 → V) :
      V ⊧/ρ ((boundedInternalSetGuardedEliminationCurrentStepWitness φ).subst
        ![#6,#4,#2,#1,#0,#8,#9,#10,#11]) ↔
          V ⊧/![ρ 6,ρ 4,ρ 2,ρ 1,ρ 0,ρ 8,ρ 9,ρ 10,ρ 11]
            (boundedInternalSetGuardedEliminationCurrentStepWitness φ) := by
    rw [Semiformula.eval_substs]
    have hArgs : (fun i ↦ (![#6,#4,#2,#1,#0,#8,#9,#10,#11] i :
        Semiterm ℒₛₑₜ Empty 12).valm V ρ Empty.elim) =
          ![ρ 6,ρ 4,ρ 2,ρ 1,ρ 0,ρ 8,ρ 9,ρ 10,ρ 11] := by
      funext i
      fin_cases i <;> rfl
    rw [hArgs]
  simp only [boundedInternalSetGuardedEliminationStepWitness,eval_membershipBex,
    LogicalConnective.HomClass.map_and,LogicalConnective.Prop.and_eq,
    Semiterm.val_bvar,Matrix.cons_val,eval_boundedKPairGraph_iff,
    eval_boundedPi1Graph_iff,hState,hStep]

attribute [local irreducible] boundedInternalSetGuardedEliminationStepWitness

variable {k : V} {E : V → V → V → V → V} {φ : Semisentence ℒₛₑₜ 6}

/-- Exact raw soundness does not assume source grammar, a functional
history, a semantic enumerator, or HF on the seed or any input. -/
theorem boundedInternalSetGuardedEliminationStepWitness_sound
    (hP : IsInternalSetEnumeratorProduction k E φ) {y q p H d C : V}
    (h : V ⊧/![y,q,p,H,d,C] (boundedInternalSetGuardedEliminationStepWitness φ)) :
    d ∈ (ω : V) ∧ y = internalSetGuardedEliminationStepAt E q p H d := by
  have hData := (eval_boundedInternalSetGuardedEliminationStepWitness_iff φ _).mp h
  dsimp only [Matrix.cons_val] at hData
  obtain ⟨a,_ha,s,_hs,tail,_hTail,X,_hX,N,_hN,b,_hb,hq,hXEq,hState,hStep⟩ := hData
  have hStateEq := boundedInternalSetGuardedStateWitness_sound hState
  have hValue := boundedInternalSetGuardedEliminationCurrentStepWitness_sound hP hStep
  refine ⟨hStateEq.1,?_⟩
  rw [hValue,hStateEq.2.1,hStateEq.2.2,hXEq]
  have hsEq : kpair.π₁ q = s := by simp only [hq,kpair.π₁_kpair]
  have htEq : kpair.π₂ q = tail := by simp only [hq,kpair.π₂_kpair]
  rw [← hsEq,← htEq]
  exact internalSetGuardedEliminationCurrentStep_eq_stepAt E q p H d

theorem boundedInternalSetGuardedEliminationStepWitness_mono_support
    (hP : IsInternalSetEnumeratorProduction k E φ) {y q p H d C D : V} (hCD : C ⊆ D)
    (h : V ⊧/![y,q,p,H,d,C] (boundedInternalSetGuardedEliminationStepWitness φ)) :
    V ⊧/![y,q,p,H,d,D] (boundedInternalSetGuardedEliminationStepWitness φ) := by
  have hData := (eval_boundedInternalSetGuardedEliminationStepWitness_iff φ _).mp h
  dsimp only [Matrix.cons_val] at hData
  obtain ⟨a,ha,s,hs,tail,hTail,X,hX,N,hN,b,hb,hq,hXEq,hState,hStep⟩ := hData
  apply (eval_boundedInternalSetGuardedEliminationStepWitness_iff φ ![y,q,p,H,d,D]).mpr
  dsimp only [Matrix.cons_val]
  exact ⟨a,ha,s,hs,tail,hCD _ hTail,X,hCD _ hX,N,hCD _ hN,b,hCD _ hb,hq,hXEq,
    boundedInternalSetGuardedStateWitness_mono_support hCD hState,
    boundedInternalSetGuardedEliminationCurrentStepWitness_mono_support hP hCD hStep⟩

/-- Agreement is needed only at the actual recursive reads. A binder's
read is its body (three second projections), at the successor depth; the
guard is not treated as a recursively compiled source. This is a bridge
for a supplied sparse history, not a claim that this one-step matrix
checks all of that history's rows. -/
theorem boundedInternalSetGuardedEliminationStepWitness_eq_packedAt
    [ℒₛₑₜ-function₄[V] E] (hP : IsInternalSetEnumeratorProduction k E φ)
    {y q p H d C : V}
    (h : V ⊧/![y,q,p,H,d,C] (boundedInternalSetGuardedEliminationStepWitness φ))
    (hp : p ∈ cumulativeHierarchy (ω : V))
    (hAgree : ∀ a l, internalSetGuardedEliminationRead a l p d →
      (H ‘ a) ‘ l = internalSetGuardedEliminationPackedAt E q l a) :
    y = internalSetGuardedEliminationPackedAt E q d p := by
  obtain ⟨hd,hy⟩ := boundedInternalSetGuardedEliminationStepWitness_sound hP h
  exact hy.trans (internalSetGuardedEliminationPackedAt_eq_of_read_agreement E hp hd hAgree).symm

private theorem guarded_production_finite_hf {j : ℕ} (a : Fin j → V)
    (ha : ∀ i, a i ∈ cumulativeHierarchy (ω : V)) :
    quoteInternalFiniteSet a Finset.univ ∈ cumulativeHierarchy (ω : V) :=
  (quoteInternalFiniteSet_isFinite a Finset.univ).mem_cumulativeHierarchy_omega (by
    intro x hx
    obtain ⟨i,_hi,rfl⟩ := mem_quoteInternalFiniteSet.mp hx
    exact ha i)

/-- Actual packed-seed completeness retains sourceHF and the ordinary
data-tailHF bound. It does not require HF of the seed or its hole marker,
does not assume an externally standard finite arity, and does not collect
the complete omega-indexed table. The actual current mapHF is obtained
from the native state certificate. Recursive values and the binder body's
grammar are explicit premises rather than inferred from outputHF. -/
theorem internalSetGuardedEliminationStep_complete_of_reads
    (hP : IsInternalSetEnumeratorProduction k E φ) {s X n t q p H d : V}
    (hSeed : q = internalSetGuardedEliminationSeed s X n t)
    (hTail : kpair.π₂ q ∈ cumulativeHierarchy (ω : V)) (hd : d ∈ (ω : V))
    (hp : IsInternalBoundedFormula (insert s X) (internalSetGuardedEliminationContextAt q d) p)
    (hpHF : p ∈ cumulativeHierarchy (ω : V))
    (hb : internalSetGuardedEliminationTermsAt q d ∈
      internalSetTerms X (internalSetGuardedEliminationContextAt q d) ^ k)
    (hReadHF : ∀ a l, internalSetGuardedEliminationRead a l p d →
      (H ‘ a) ‘ l ∈ cumulativeHierarchy (ω : V))
    (hBody : (kpair.π₁ p = (6 : V) ∨ kpair.π₁ p = (7 : V)) →
      IsInternalSetFormula X (succ (internalSetGuardedEliminationContextAt q d))
        ((H ‘ (kpair.π₂ (kpair.π₂ (kpair.π₂ p)))) ‘ (succ d))) :
    internalSetGuardedEliminationStepAt E q p H d ∈ cumulativeHierarchy (ω : V) ∧
      ∃ C ∈ cumulativeHierarchy (ω : V),
        V ⊧/![internalSetGuardedEliminationStepAt E q p H d,q,p,H,d,C]
          (boundedInternalSetGuardedEliminationStepWitness φ) := by
  let N := internalSetGuardedEliminationContextAt q d
  let b := internalSetGuardedEliminationTermsAt q d
  obtain ⟨hN,hbHF,CS,hCS,hState⟩ := internalSetGuardedState_complete hTail hd
  have hsEq : kpair.π₁ q = s := by
    simp only [hSeed,internalSetGuardedEliminationSeed,kpair.π₁_kpair]
  have hXEq : kpair.π₁ (kpair.π₂ q) = X := by
    simp only [hSeed,internalSetGuardedEliminationSeed,kpair.π₁_kpair,kpair.π₂_kpair]
  have hX : X ∈ cumulativeHierarchy (ω : V) :=
    hXEq ▸ IsOrdinal.ω.kpair_fst_mem_cumulativeHierarchy hTail
  have hEq : internalSetGuardedEliminationCurrentStep E s X N b p H d =
      internalSetGuardedEliminationStepAt E q p H d := by
    simpa only [hsEq,hXEq] using internalSetGuardedEliminationCurrentStep_eq_stepAt E q p H d
  obtain ⟨hOutput,CT,hCT,hStep⟩ :=
    internalSetGuardedEliminationCurrentStep_complete_of_reads hP hX hp hpHF hd hb hbHF hReadHF hBody
  rw [hEq] at hOutput hStep
  let values : Fin 4 → V := ![kpair.π₂ q,X,N,b]
  have hValues : ∀ i, values i ∈ cumulativeHierarchy (ω : V) := by
    simp only [Fin.forall_fin_succ]
    exact ⟨hTail,hX,hN,hbHF,fun i ↦ Fin.elim0 i⟩
  let C := (CS ∪ CT) ∪ quoteInternalFiniteSet values Finset.univ
  have hC : C ∈ cumulativeHierarchy (ω : V) :=
    isLimitOrdinal_omega.union_mem_cumulativeHierarchy
      (isLimitOrdinal_omega.union_mem_cumulativeHierarchy hCS hCT)
      (guarded_production_finite_hf values hValues)
  have hCSSub : CS ⊆ C := fun x hx ↦ mem_union_iff.mpr (.inl (mem_union_iff.mpr (.inl hx)))
  have hCTSub : CT ⊆ C := fun x hx ↦ mem_union_iff.mpr (.inl (mem_union_iff.mpr (.inr hx)))
  have hMem (i : Fin 4) : values i ∈ C :=
    mem_union_iff.mpr (.inr (mem_quoteInternalFiniteSet.mpr ⟨i,Finset.mem_univ i,rfl⟩))
  have hPair : q = ⟨s,kpair.π₂ q⟩ₖ := by
    simp only [hSeed,internalSetGuardedEliminationSeed,kpair.π₂_kpair]
  have hA : ({s} : V) ∈ q := by
    rw [hPair]
    simp [kpair]
  refine ⟨hOutput,C,hC,?_⟩
  apply (eval_boundedInternalSetGuardedEliminationStepWitness_iff φ
    ![internalSetGuardedEliminationStepAt E q p H d,q,p,H,d,C]).mpr
  dsimp only [Matrix.cons_val]
  exact ⟨{s},hA,s,mem_singleton_iff.mpr rfl,kpair.π₂ q,hMem 0,X,hMem 1,
    N,hMem 2,b,hMem 3,hPair,hXEq.symm,
    boundedInternalSetGuardedStateWitness_mono_support hCSSub hState,
    boundedInternalSetGuardedEliminationCurrentStepWitness_mono_support hP hCTSub hStep⟩

theorem internalSetGuardedEliminationStep_eq_iff_hf_bounded_certificate
    (hP : IsInternalSetEnumeratorProduction k E φ) {s X n t q p H d : V}
    (hSeed : q = internalSetGuardedEliminationSeed s X n t)
    (hTail : kpair.π₂ q ∈ cumulativeHierarchy (ω : V)) (hd : d ∈ (ω : V))
    (hp : IsInternalBoundedFormula (insert s X) (internalSetGuardedEliminationContextAt q d) p)
    (hpHF : p ∈ cumulativeHierarchy (ω : V))
    (hb : internalSetGuardedEliminationTermsAt q d ∈
      internalSetTerms X (internalSetGuardedEliminationContextAt q d) ^ k)
    (hReadHF : ∀ a l, internalSetGuardedEliminationRead a l p d →
      (H ‘ a) ‘ l ∈ cumulativeHierarchy (ω : V))
    (hBody : (kpair.π₁ p = (6 : V) ∨ kpair.π₁ p = (7 : V)) →
      IsInternalSetFormula X (succ (internalSetGuardedEliminationContextAt q d))
        ((H ‘ (kpair.π₂ (kpair.π₂ (kpair.π₂ p)))) ‘ (succ d))) (y : V) :
    y = internalSetGuardedEliminationStepAt E q p H d ↔
      ∃ C ∈ cumulativeHierarchy (ω : V),
        V ⊧/![y,q,p,H,d,C] (boundedInternalSetGuardedEliminationStepWitness φ) := by
  constructor
  · rintro rfl
    exact (internalSetGuardedEliminationStep_complete_of_reads hP hSeed hTail hd hp hpHF hb hReadHF hBody).2
  · rintro ⟨_C,_hC,h⟩
    exact (boundedInternalSetGuardedEliminationStepWitness_sound hP h).2

/-- The only transfer used is the proved absoluteness of this literal
membership-bounded matrix. No local ZF or blanket Sigma-one transfer is
assumed, and the carrier need not contain HF for soundness. -/
theorem evalInSet_internalSetGuardedEliminationStepVerifier_sound
    (hP : IsInternalSetEnumeratorProduction k E φ) {M : V} (hM : IsTransitive M)
    (e : Fin 5 → V) (he : ∀ i, e i ∈ M) :
    evalInSet M e Empty.elim (internalSetGuardedEliminationStepVerifier φ) →
      e 4 ∈ (ω : V) ∧ e 0 = internalSetGuardedEliminationStepAt E (e 1) (e 2) (e 3) (e 4) := by
  intro h
  simp only [internalSetGuardedEliminationStepVerifier,evalInSet_exs_iff] at h
  obtain ⟨C,hC,hBody⟩ := h
  have hEnv : ∀ i, (C :> e) i ∈ M := Fin.cases hC he
  have hBounded := (boundedInternalSetGuardedEliminationStepWitness_membershipBounded hP.bounded).subst
    (![#1,#2,#3,#4,#5,#0] : Fin 6 → Semiterm ℒₛₑₜ Empty 6)
  have hActual := (hBounded.evalInSet_iff
    (fun a ha b hb ↦ hM.transitive a ha b hb) _ Empty.elim hEnv (fun i ↦ nomatch i)).mp hBody
  rw [Semiformula.eval_substs] at hActual
  have hArgs : (fun i ↦ (![#1,#2,#3,#4,#5,#0] i :
      Semiterm ℒₛₑₜ Empty 6).valm V (C :> e) Empty.elim) = ![e 0,e 1,e 2,e 3,e 4,C] := by
    funext i
    fin_cases i <;> rfl
  rw [hArgs] at hActual
  exact boundedInternalSetGuardedEliminationStepWitness_sound hP hActual

/-- HF inclusion supplies the actual local certificate. Only that
membership-bounded matrix is transferred; the transitive carrier is not
required to model ZF or to be a particular hierarchy stage. This statement
is one-step exactness under the explicit actual packed-seed and read guards. -/
theorem evalInSet_internalSetGuardedEliminationStepVerifier_of_hf_subset
    (hP : IsInternalSetEnumeratorProduction k E φ) {M s X n t : V}
    (hM : IsTransitive M) (hHF : cumulativeHierarchy (ω : V) ⊆ M)
    (e : Fin 5 → V) (he : ∀ i, e i ∈ M)
    (hSeed : e 1 = internalSetGuardedEliminationSeed s X n t)
    (hTail : kpair.π₂ (e 1) ∈ cumulativeHierarchy (ω : V)) (hd : e 4 ∈ (ω : V))
    (hp : IsInternalBoundedFormula (insert s X)
      (internalSetGuardedEliminationContextAt (e 1) (e 4)) (e 2))
    (hpHF : e 2 ∈ cumulativeHierarchy (ω : V))
    (hb : internalSetGuardedEliminationTermsAt (e 1) (e 4) ∈
      internalSetTerms X (internalSetGuardedEliminationContextAt (e 1) (e 4)) ^ k)
    (hReadHF : ∀ a l, internalSetGuardedEliminationRead a l (e 2) (e 4) →
      ((e 3) ‘ a) ‘ l ∈ cumulativeHierarchy (ω : V))
    (hBody : (kpair.π₁ (e 2) = (6 : V) ∨ kpair.π₁ (e 2) = (7 : V)) →
      IsInternalSetFormula X (succ (internalSetGuardedEliminationContextAt (e 1) (e 4)))
        (((e 3) ‘ (kpair.π₂ (kpair.π₂ (kpair.π₂ (e 2))))) ‘ (succ (e 4)))) :
    evalInSet M e Empty.elim (internalSetGuardedEliminationStepVerifier φ) ↔
      e 0 = internalSetGuardedEliminationStepAt E (e 1) (e 2) (e 3) (e 4) := by
  constructor
  · intro h
    exact (evalInSet_internalSetGuardedEliminationStepVerifier_sound hP hM e he h).2
  · intro hy
    obtain ⟨C,hC,hAccept⟩ :=
      (internalSetGuardedEliminationStep_eq_iff_hf_bounded_certificate hP hSeed hTail hd hp hpHF
        hb hReadHF hBody (e 0)).mp hy
    have hActual : V ⊧/(C :> e)
        ((boundedInternalSetGuardedEliminationStepWitness φ).subst ![#1,#2,#3,#4,#5,#0]) := by
      rw [Semiformula.eval_substs]
      have hArgs : (fun i ↦ (![#1,#2,#3,#4,#5,#0] i :
          Semiterm ℒₛₑₜ Empty 6).valm V (C :> e) Empty.elim) = ![e 0,e 1,e 2,e 3,e 4,C] := by
        funext i
        fin_cases i <;> rfl
      rw [hArgs]
      exact hAccept
    simp only [internalSetGuardedEliminationStepVerifier,evalInSet_exs_iff]
    refine ⟨C,hHF _ hC,?_⟩
    have hEnv : ∀ i, (C :> e) i ∈ M := Fin.cases (hHF _ hC) he
    exact (((boundedInternalSetGuardedEliminationStepWitness_membershipBounded hP.bounded).subst _).evalInSet_iff
      (fun a ha b hb ↦ hM.transitive a ha b hb) _ Empty.elim hEnv (fun i ↦ nomatch i)).mpr hActual

end LO.FirstOrder.SetTheory
