module

public import Foundation.FirstOrder.SetTheory.InternalSetGuardedProductionCertificates
public import Foundation.FirstOrder.SetTheory.InternalSetGuardedReadBounded
public import Foundation.FirstOrder.SetTheory.IndexedFunctionGraphBounded
import Mathlib.Tactic.FinCases

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- Literal verification of every actual row of a sparse guarded
computation. Arguments are h,q,A,B,C. The transitive support C bounds
nodes, results, row sets, exact inner domains and local certificates.
The seed q is a parameter, not a member of C. No source grammar or HF
test is hidden here, and an empty history may have an arbitrary seed.
Native-natural indices are supplied by the accepted one-step matrix,
rather than checked a second time by an independent natural-number test. -/
def boundedInternalSetGuardedHistory (φ : Semisentence ℒₛₑₜ 6) : Semisentence ℒₛₑₜ 5 :=
  IsTransitive.dfn.subst ![#4] ⋏
    isSubsetOf.subst ![#2,#4] ⋏ isSubsetOf.subst ![#3,#4] ⋏
    boundedIndexedFunctionGraph #0 #2 #3 #4 ⋏
    membershipBall #2 (membershipBall #5 (membershipBall #6
      ((boundedPairMemGraph #3 #2 #1 ⋏ boundedDomainGraph #0 #1) ➝
        membershipBall #0
          (boundedInternalSetGuardedReadClosed.subst ![#4,#3,#0,#8] ⋏
            membershipBall #7
              (boundedPairMemGraph #3 #1 #0 ➝
                (boundedInternalSetGuardedEliminationStepWitness φ).subst ![#0,#6,#4,#5,#1,#9])))))

theorem boundedInternalSetGuardedHistory_membershipBounded
    {φ : Semisentence ℒₛₑₜ 6} (hφ : IsMembershipBounded φ) :
    IsMembershipBounded (boundedInternalSetGuardedHistory φ) :=
  .and (isTransitive_membershipBounded.subst _)
    (.and (isSubsetOf_membershipBounded.subst _)
      (.and (isSubsetOf_membershipBounded.subst _)
        (.and (boundedIndexedFunctionGraph_membershipBounded _ _ _ _)
          (.ball #2 (.ball #5 (.ball #6
            ((IsMembershipBounded.and (boundedPairMemGraph_membershipBounded _ _ _)
              (boundedDomainGraph_membershipBounded _ _)).imp
              (.ball #0 (.and (boundedInternalSetGuardedReadClosed_membershipBounded.subst _)
                (.ball #7 ((boundedPairMemGraph_membershipBounded _ _ _).imp
                  ((boundedInternalSetGuardedEliminationStepWitness_membershipBounded hφ).subst _))))))))))))

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

theorem eval_boundedInternalSetGuardedHistory_iff
    (φ : Semisentence ℒₛₑₜ 6) (e : Fin 5 → V) :
    V ⊧/e (boundedInternalSetGuardedHistory φ) ↔
      IsTransitive (e 4) ∧ e 2 ⊆ e 4 ∧ e 3 ⊆ e 4 ∧
        (V ⊧/![e 0,e 2,e 3,e 4] boundedIndexedFunction) ∧
        ∀ p ∈ e 2, ∀ r ∈ e 4, ∀ D ∈ e 4, ⟨p,r⟩ₖ ∈ e 0 → D = domain r →
          ∀ d ∈ D, (V ⊧/![e 0,p,d,e 4] boundedInternalSetGuardedReadClosed) ∧
            ∀ y ∈ e 3, ⟨d,y⟩ₖ ∈ r →
              V ⊧/![y,e 1,p,e 0,d,e 4] (boundedInternalSetGuardedEliminationStepWitness φ) := by
  have hTrans : V ⊧/e (IsTransitive.dfn.subst ![#4]) ↔ IsTransitive (e 4) := by simp
  have hA : V ⊧/e (isSubsetOf.subst ![#2,#4]) ↔ e 2 ⊆ e 4 := by
    rw [Semiformula.eval_substs]
    have hArgs : (fun i ↦ (![#2,#4] i : Semiterm ℒₛₑₜ Empty 5).valm V e Empty.elim) =
        ![e 2,e 4] := by
      funext i
      fin_cases i <;> rfl
    rw [hArgs]
    simp
  have hB : V ⊧/e (isSubsetOf.subst ![#3,#4]) ↔ e 3 ⊆ e 4 := by
    rw [Semiformula.eval_substs]
    have hArgs : (fun i ↦ (![#3,#4] i : Semiterm ℒₛₑₜ Empty 5).valm V e Empty.elim) =
        ![e 3,e 4] := by
      funext i
      fin_cases i <;> rfl
    rw [hArgs]
    simp
  have hIndexed : V ⊧/e (boundedIndexedFunctionGraph #0 #2 #3 #4) ↔
      V ⊧/![e 0,e 2,e 3,e 4] boundedIndexedFunction := by
    simp only [eval_boundedIndexedFunctionGraph_iff,eval_boundedIndexedFunction_iff,
      Semiterm.val_bvar,Matrix.cons_val]
  have hRead (ρ : Fin 9 → V) :
      V ⊧/ρ (boundedInternalSetGuardedReadClosed.subst ![#4,#3,#0,#8]) ↔
        V ⊧/![ρ 4,ρ 3,ρ 0,ρ 8] boundedInternalSetGuardedReadClosed := by
    rw [Semiformula.eval_substs]
    have hArgs : (fun i ↦ (![#4,#3,#0,#8] i : Semiterm ℒₛₑₜ Empty 9).valm V ρ Empty.elim) =
        ![ρ 4,ρ 3,ρ 0,ρ 8] := by
      funext i
      fin_cases i <;> rfl
    rw [hArgs]
  have hStep (ρ : Fin 10 → V) :
      V ⊧/ρ ((boundedInternalSetGuardedEliminationStepWitness φ).subst ![#0,#6,#4,#5,#1,#9]) ↔
        V ⊧/![ρ 0,ρ 6,ρ 4,ρ 5,ρ 1,ρ 9] (boundedInternalSetGuardedEliminationStepWitness φ) := by
    rw [Semiformula.eval_substs]
    have hArgs : (fun i ↦ (![#0,#6,#4,#5,#1,#9] i : Semiterm ℒₛₑₜ Empty 10).valm V ρ Empty.elim) =
        ![ρ 0,ρ 6,ρ 4,ρ 5,ρ 1,ρ 9] := by
      funext i
      fin_cases i <;> rfl
    rw [hArgs]
  simp only [boundedInternalSetGuardedHistory,LogicalConnective.HomClass.map_and,
    LogicalConnective.HomClass.map_imply,LogicalConnective.Prop.and_eq,LogicalConnective.Prop.arrow_eq,and_imp,
    eval_membershipBall,Semiterm.val_bvar,Matrix.cons_val,eval_boundedPairMemGraph_iff,
    eval_boundedDomainGraph_iff,hTrans,hA,hB,hIndexed,hRead,hStep]

attribute [local irreducible] boundedInternalSetGuardedHistory

/-- Local certificate extraction uses actual outer and inner rows.
It needs neither enumerator soundness nor HF of any support or input. -/
theorem boundedInternalSetGuardedHistory_local {φ : Semisentence ℒₛₑₜ 6}
    {h q A B C p d : V}
    (hAccept : V ⊧/![h,q,A,B,C] (boundedInternalSetGuardedHistory φ))
    (hp : p ∈ A) (hd : d ∈ domain (h ‘ p)) :
    (V ⊧/![p,d,C] boundedInternalSetGuardedReadSupport) ∧
      V ⊧/![(h ‘ p) ‘ d,q,p,h,d,C] (boundedInternalSetGuardedEliminationStepWitness φ) := by
  obtain ⟨_hTrans,_hAC,_hBC,hIndexed,hRows⟩ :=
    (eval_boundedInternalSetGuardedHistory_iff φ _).mp hAccept
  have hOuter : h ∈ C ^ A := ((eval_boundedIndexedFunction_iff _).mp hIndexed).1
  obtain ⟨r,hr,D,hD,y,hy,hpr,hDom,hdy,hValue⟩ := boundedIndexedFunction_pair hIndexed hp hd
  have hrEq : h ‘ p = r := value_eq_of_kpair_mem hOuter hpr
  have hdD : d ∈ D := by simpa only [hDom,← hrEq] using hd
  obtain ⟨hRead,hSteps⟩ := hRows p hp r hr D hD hpr hDom d hdD
  have hSupport := ((eval_boundedInternalSetGuardedReadClosed_iff _).mp hRead).1
  exact ⟨hSupport,hValue ▸ hSteps y hy hdy⟩

variable [V ⊧ₘ* 𝗭𝗙]
variable {k : V} {E : V → V → V → V → V} {φ : Semisentence ℒₛₑₜ 6}

/-- Raw soundness is an actual sparse recurrence and native depth
statement, with no HF, grammar, semantic-enumerator or seed-shape premise.
This is not yet an equality with the reference native recursion. -/
theorem boundedInternalSetGuardedHistory_sound_raw
    (hP : IsInternalSetEnumeratorProduction k E φ) {h q A B C : V}
    (hAccept : V ⊧/![h,q,A,B,C] (boundedInternalSetGuardedHistory φ)) :
    IsIndexedLocalRecursionGraph internalSetGuardedEliminationRead
      (internalSetGuardedEliminationStepAt E q) h ∧
      ∀ p ∈ domain h, domain (h ‘ p) ⊆ (ω : V) := by
  obtain ⟨hTrans,_hAC,_hBC,hIndexed,hRows⟩ :=
    (eval_boundedInternalSetGuardedHistory_iff φ _).mp hAccept
  have hOuter : h ∈ C ^ A := ((eval_boundedIndexedFunction_iff _).mp hIndexed).1
  have hDomain : domain h = A := domain_eq_of_mem_function hOuter
  have hAt (p : V) (hp : p ∈ A) (d : V) (hd : d ∈ domain (h ‘ p)) :
      d ∈ (ω : V) ∧
        (∀ a l, internalSetGuardedEliminationRead a l p d →
          a ∈ domain h ∧ l ∈ domain (h ‘ a)) ∧
        ⟨d,internalSetGuardedEliminationStepAt E q p h d⟩ₖ ∈ h ‘ p := by
    obtain ⟨r,hr,D,hD,y,hy,hpr,hDom,hdy,_hValue⟩ := boundedIndexedFunction_pair hIndexed hp hd
    have hrEq : h ‘ p = r := value_eq_of_kpair_mem hOuter hpr
    have hdD : d ∈ D := by simpa only [hDom,← hrEq] using hd
    obtain ⟨hRead,hSteps⟩ := hRows p hp r hr D hD hpr hDom d hdD
    have hdC : d ∈ C := hTrans.transitive D hD d hdD
    obtain ⟨hdNat,hStep⟩ := boundedInternalSetGuardedEliminationStepWitness_sound hP (hSteps y hy hdy)
    exact ⟨hdNat,boundedInternalSetGuardedReadClosed_sound hOuter hdC hRead,
      hrEq.symm ▸ (hStep ▸ hdy)⟩
  refine ⟨⟨IsFunction.of_mem hOuter,?_⟩,?_⟩
  · intro p hp
    have hpA : p ∈ A := hDomain ▸ hp
    refine ⟨IsFunction.of_mem (boundedIndexedFunction_row hIndexed hpA).2.2,?_⟩
    intro d hd
    exact (hAt p hpA d hd).2
  · intro p hp d hd
    exact (hAt p (hDomain ▸ hp) d hd).1

/-- HF of the support supplies HF of the actual source-node domain.
The seed remains outside this bound and need not itself be HF. -/
theorem boundedInternalSetGuardedHistory_sound
    (hP : IsInternalSetEnumeratorProduction k E φ) {h q A B C : V}
    (hC : C ∈ cumulativeHierarchy (ω : V))
    (hAccept : V ⊧/![h,q,A,B,C] (boundedInternalSetGuardedHistory φ)) :
    IsInternalSetGuardedEliminationSparseGraph E q h := by
  obtain ⟨_hTrans,hAC,_hBC,hIndexed,_hRows⟩ :=
    (eval_boundedInternalSetGuardedHistory_iff φ _).mp hAccept
  have hDomain : domain h = A :=
    domain_eq_of_mem_function ((eval_boundedIndexedFunction_iff _).mp hIndexed).1
  obtain ⟨hRaw,hNat⟩ := boundedInternalSetGuardedHistory_sound_raw hP hAccept
  refine ⟨hRaw,?_,hNat⟩
  intro p hp
  exact (cumulativeHierarchy_isTransitive IsOrdinal.ω).transitive C hC p (hAC p (hDomain ▸ hp))

/-- A raw sparse graph is accepted once its actual read and step
certificates fit the supplied support. No HF, source grammar, native
standardness or enumerator correctness premise is needed for this direction. -/
theorem boundedInternalSetGuardedHistory_complete {h q A B C : V}
    (hh : IsIndexedLocalRecursionGraph internalSetGuardedEliminationRead
      (internalSetGuardedEliminationStepAt E q) h)
    (hIndexed : V ⊧/![h,A,B,C] boundedIndexedFunction)
    (hTrans : IsTransitive C) (hAC : A ⊆ C) (hBC : B ⊆ C)
    (hLocal : ∀ p ∈ A, ∀ d ∈ domain (h ‘ p),
      (V ⊧/![p,d,C] boundedInternalSetGuardedReadSupport) ∧
        V ⊧/![(h ‘ p) ‘ d,q,p,h,d,C] (boundedInternalSetGuardedEliminationStepWitness φ)) :
    V ⊧/![h,q,A,B,C] (boundedInternalSetGuardedHistory φ) := by
  have hOuter : h ∈ C ^ A := ((eval_boundedIndexedFunction_iff _).mp hIndexed).1
  have hDomain : domain h = A := domain_eq_of_mem_function hOuter
  apply (eval_boundedInternalSetGuardedHistory_iff φ _).mpr
  refine ⟨hTrans,hAC,hBC,hIndexed,?_⟩
  intro p hp r _hr D _hD hpr hD d hd
  have hrEq : h ‘ p = r := value_eq_of_kpair_mem hOuter hpr
  have hdRow : d ∈ domain (h ‘ p) := by simpa only [hrEq,← hD] using hd
  have hpDom : p ∈ domain h := hDomain.symm ▸ hp
  have hRow := (hh.2 p hpDom).2 d hdRow
  obtain ⟨hSupport,hStep⟩ := hLocal p hp d hdRow
  refine ⟨boundedInternalSetGuardedReadClosed_complete hOuter hSupport hRow.1,?_⟩
  intro y _hy hdy
  have hRowFun := (boundedIndexedFunction_row hIndexed hp).2.2
  have hValue : (h ‘ p) ‘ d = y := value_eq_of_kpair_mem hRowFun (hrEq.symm ▸ hdy)
  exact hValue ▸ hStep

theorem boundedInternalSetGuardedHistory_iff
    (hP : IsInternalSetEnumeratorProduction k E φ) (h q A B C : V) :
    (V ⊧/![h,q,A,B,C] (boundedInternalSetGuardedHistory φ)) ↔
      IsTransitive C ∧ A ⊆ C ∧ B ⊆ C ∧
        (V ⊧/![h,A,B,C] boundedIndexedFunction) ∧
        IsIndexedLocalRecursionGraph internalSetGuardedEliminationRead
          (internalSetGuardedEliminationStepAt E q) h ∧
        ∀ p ∈ A, ∀ d ∈ domain (h ‘ p),
          (V ⊧/![p,d,C] boundedInternalSetGuardedReadSupport) ∧
            V ⊧/![(h ‘ p) ‘ d,q,p,h,d,C] (boundedInternalSetGuardedEliminationStepWitness φ) := by
  constructor
  · intro hAccept
    obtain ⟨hTrans,hAC,hBC,hIndexed,_hRows⟩ :=
      (eval_boundedInternalSetGuardedHistory_iff φ _).mp hAccept
    exact ⟨hTrans,hAC,hBC,hIndexed,(boundedInternalSetGuardedHistory_sound_raw hP hAccept).1,
      fun p hp d hd ↦ boundedInternalSetGuardedHistory_local hAccept hp hd⟩
  · rintro ⟨hTrans,hAC,hBC,hIndexed,hRaw,hLocal⟩
    exact boundedInternalSetGuardedHistory_complete hRaw hIndexed hTrans hAC hBC hLocal

/-- The checker explicitly requires transitivity, so enlargement must
supply that property for the new support. No HF property is required,
and no arbitrary raw totalized lookup is asserted monotone. -/
theorem boundedInternalSetGuardedHistory_mono_support
    (hP : IsInternalSetEnumeratorProduction k E φ) {h q A B C D : V}
    (hCD : C ⊆ D) (hTransD : IsTransitive D)
    (hAccept : V ⊧/![h,q,A,B,C] (boundedInternalSetGuardedHistory φ)) :
    V ⊧/![h,q,A,B,D] (boundedInternalSetGuardedHistory φ) := by
  obtain ⟨_hTrans,hAC,hBC,hIndexed,_hRows⟩ :=
    (eval_boundedInternalSetGuardedHistory_iff φ _).mp hAccept
  have hIndexedD : V ⊧/![h,A,B,D] boundedIndexedFunction :=
    boundedIndexedFunction_mono_support (subset_refl B) hCD hIndexed
  apply boundedInternalSetGuardedHistory_complete
    (boundedInternalSetGuardedHistory_sound_raw hP hAccept).1 hIndexedD hTransD
    (fun p hp ↦ hCD p (hAC p hp)) (fun y hy ↦ hCD y (hBC y hy))
  intro p hp d hd
  obtain ⟨hSupport,hStep⟩ := boundedInternalSetGuardedHistory_local hAccept hp hd
  exact ⟨boundedInternalSetGuardedReadSupport_mono hCD hSupport,
    boundedInternalSetGuardedEliminationStepWitness_mono_support hP hCD hStep⟩

end LO.FirstOrder.SetTheory
