module

public import Foundation.FirstOrder.SetTheory.InternalSetBoundedStepConsumers
public import Foundation.FirstOrder.SetTheory.InternalSetGuardedHistoryCertificates
import Mathlib.Tactic.FinCases

@[expose] public section
namespace LO.FirstOrder.SetTheory

/- Literal sparse-history consumers of a bounded-source producer.
   Old matrices and stronger APIs are unchanged. Actual typed child results
   retain bounded grammar; HF never substitutes for that grammar. -/
attribute [local irreducible] boundedInternalSetGuardedHistory
  boundedInternalSetGuardedHistoryOutputCore boundedInternalSetGuardedHistoryOutputWitness
  boundedInternalSetGuardedEliminationStepWitness

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]
variable {k : V} {E : V → V → V → V → V} {F : V → V}
variable {φ : Semisentence ℒₛₑₜ 6}

theorem boundedInternalSetGuardedHistory_sound_raw_of_boundedSource
    (hP : IsInternalSetBoundedSourceProduction k E φ) {h q A B C : V}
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
    obtain ⟨hdNat,hStep⟩ := boundedInternalSetGuardedEliminationStepWitness_sound_of_boundedSource hP (hSteps y hy hdy)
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


theorem boundedInternalSetGuardedHistory_sound_of_boundedSource
    (hP : IsInternalSetBoundedSourceProduction k E φ) {h q A B C : V}
    (hC : C ∈ cumulativeHierarchy (ω : V))
    (hAccept : V ⊧/![h,q,A,B,C] (boundedInternalSetGuardedHistory φ)) :
    IsInternalSetGuardedEliminationSparseGraph E q h := by
  obtain ⟨_hTrans,hAC,_hBC,hIndexed,_hRows⟩ :=
    (eval_boundedInternalSetGuardedHistory_iff φ _).mp hAccept
  have hDomain : domain h = A :=
    domain_eq_of_mem_function ((eval_boundedIndexedFunction_iff _).mp hIndexed).1
  obtain ⟨hRaw,hNat⟩ := boundedInternalSetGuardedHistory_sound_raw_of_boundedSource hP hAccept
  refine ⟨hRaw,?_,hNat⟩
  intro p hp
  exact (cumulativeHierarchy_isTransitive IsOrdinal.ω).transitive C hC p (hAC p (hDomain ▸ hp))


theorem boundedInternalSetGuardedHistory_iff_of_boundedSource
    (hP : IsInternalSetBoundedSourceProduction k E φ) (h q A B C : V) :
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
    exact ⟨hTrans,hAC,hBC,hIndexed,(boundedInternalSetGuardedHistory_sound_raw_of_boundedSource hP hAccept).1,
      fun p hp d hd ↦ boundedInternalSetGuardedHistory_local hAccept hp hd⟩
  · rintro ⟨hTrans,hAC,hBC,hIndexed,hRaw,hLocal⟩
    exact boundedInternalSetGuardedHistory_complete hRaw hIndexed hTrans hAC hBC hLocal


theorem boundedInternalSetGuardedHistory_mono_support_of_boundedSource
    (hP : IsInternalSetBoundedSourceProduction k E φ) {h q A B C D : V}
    (hCD : C ⊆ D) (hTransD : IsTransitive D)
    (hAccept : V ⊧/![h,q,A,B,C] (boundedInternalSetGuardedHistory φ)) :
    V ⊧/![h,q,A,B,D] (boundedInternalSetGuardedHistory φ) := by
  obtain ⟨_hTrans,hAC,hBC,hIndexed,_hRows⟩ :=
    (eval_boundedInternalSetGuardedHistory_iff φ _).mp hAccept
  have hIndexedD : V ⊧/![h,A,B,D] boundedIndexedFunction :=
    boundedIndexedFunction_mono_support (subset_refl B) hCD hIndexed
  apply boundedInternalSetGuardedHistory_complete
    (boundedInternalSetGuardedHistory_sound_raw_of_boundedSource hP hAccept).1 hIndexedD hTransD
    (fun p hp ↦ hCD p (hAC p hp)) (fun y hy ↦ hCD y (hBC y hy))
  intro p hp d hd
  obtain ⟨hSupport,hStep⟩ := boundedInternalSetGuardedHistory_local hAccept hp hd
  exact ⟨boundedInternalSetGuardedReadSupport_mono hCD hSupport,
    boundedInternalSetGuardedEliminationStepWitness_mono_support_of_boundedSource hP hCD hStep⟩


omit [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙] in
private theorem bounded_history_eval_definable {n l : ℕ} (φ : Semisentence ℒₛₑₜ n)
    (a : (Fin l → V) → Fin n → V)
    (ha : ∀ i, Language.DefinableFunction ℒₛₑₜ (fun v ↦ a v i)) :
    Language.Definable ℒₛₑₜ (fun v : Fin l → V ↦ V ⊧/(a v) φ) := by
  have hφ : Defined (fun e : Fin n → V ↦ V ⊧/e φ) φ := ⟨fun _ ↦ Iff.rfl⟩
  exact Language.Definable.substitution hφ.to_definable ha

/-- The indexing product also contains unused pairs. They impose no
certificate obligation. The seed is a parameter, not an HF support requirement. -/
private def BoundedHistoryLocalAccepted (φ : Semisentence ℒₛₑₜ 6) (h q A i C : V) : Prop :=
  (kpair.π₁ i ∈ A ∧ kpair.π₂ i ∈ domain (h ‘ (kpair.π₁ i))) →
    (V ⊧/![kpair.π₁ i,kpair.π₂ i,C] boundedInternalSetGuardedReadSupport) ∧
      V ⊧/![(h ‘ (kpair.π₁ i)) ‘ (kpair.π₂ i),q,kpair.π₁ i,h,kpair.π₂ i,C]
        (boundedInternalSetGuardedEliminationStepWitness φ)

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem boundedHistoryLocalAccepted_definable (φ : Semisentence ℒₛₑₜ 6) (h q A : V) :
    ℒₛₑₜ-relation[V] (BoundedHistoryLocalAccepted φ h q A) := by
  have hRead : Language.Definable ℒₛₑₜ (fun v : Fin 2 → V ↦
      V ⊧/![kpair.π₁ (v 0),kpair.π₂ (v 0),v 1] boundedInternalSetGuardedReadSupport) :=
    bounded_history_eval_definable boundedInternalSetGuardedReadSupport
      (fun v ↦ ![kpair.π₁ (v 0),kpair.π₂ (v 0),v 1]) (by
        simp only [Fin.forall_fin_succ]
        exact ⟨by definability,by definability,by definability,fun i ↦ Fin.elim0 i⟩)
  have hStep : Language.Definable ℒₛₑₜ (fun v : Fin 2 → V ↦
      V ⊧/![(h ‘ (kpair.π₁ (v 0))) ‘ (kpair.π₂ (v 0)),q,kpair.π₁ (v 0),h,kpair.π₂ (v 0),v 1]
        (boundedInternalSetGuardedEliminationStepWitness φ)) :=
    bounded_history_eval_definable (boundedInternalSetGuardedEliminationStepWitness φ)
      (fun v ↦ ![(h ‘ (kpair.π₁ (v 0))) ‘ (kpair.π₂ (v 0)),
        q,kpair.π₁ (v 0),h,kpair.π₂ (v 0),v 1]) (by
          simp only [Fin.forall_fin_succ]
          exact ⟨by definability,by definability,by definability,by definability,
            by definability,by definability,fun i ↦ Fin.elim0 i⟩)
  exact Language.Definable.imp (by definability) (Language.Definable.and hRead hStep)

private theorem boundedHistoryLocalAccepted_mono {k : V} {E : V → V → V → V → V}
    {φ : Semisentence ℒₛₑₜ 6} (hP : IsInternalSetBoundedSourceProduction k E φ)
    {h q A i C D : V} (hCD : C ⊆ D)
    (hAccept : BoundedHistoryLocalAccepted φ h q A i C) :
    BoundedHistoryLocalAccepted φ h q A i D := by
  intro hActual
  obtain ⟨hRead,hStep⟩ := hAccept hActual
  exact ⟨boundedInternalSetGuardedReadSupport_mono hCD hRead,
    boundedInternalSetGuardedEliminationStepWitness_mono_support_of_boundedSource hP hCD hStep⟩

/-- Pointwise HF certificates at actual stored rows amalgamate into one
HF support by native finite definable choice. No external enumeration of
native syntax or full omega-indexed table is used. Source, map, read and
binder-body guards are needed by the caller producing the pointwise
certificates; this theorem does not infer them from HF of the output. -/
theorem exists_hf_internalSetGuardedHistoryLocalSupport_of_boundedSource
    {k : V} {E : V → V → V → V → V} {φ : Semisentence ℒₛₑₜ 6}
    (hP : IsInternalSetBoundedSourceProduction k E φ) {q h : V}
    (hh : IsInternalSetGuardedEliminationSparseGraph E q h)
    (hHF : h ∈ cumulativeHierarchy (ω : V))
    (hLocal : ∀ p ∈ domain h, ∀ d ∈ domain (h ‘ p),
      ∃ C ∈ cumulativeHierarchy (ω : V),
        V ⊧/![(h ‘ p) ‘ d,q,p,h,d,C] (boundedInternalSetGuardedEliminationStepWitness φ)) :
    ∃ C ∈ cumulativeHierarchy (ω : V),
      ∀ p ∈ domain h, ∀ d ∈ domain (h ‘ p),
        (V ⊧/![p,d,C] boundedInternalSetGuardedReadSupport) ∧
          V ⊧/![(h ‘ p) ‘ d,q,p,h,d,C] (boundedInternalSetGuardedEliminationStepWitness φ) := by
  let A := domain h
  -- This existing index-bound operation is generic in the nested history.
  let D := A ×ˢ internalSetSubstHistoryIndexBound h
  have hD : D ∈ cumulativeHierarchy (ω : V) :=
    isLimitOrdinal_omega.prod_mem_cumulativeHierarchy
      (IsOrdinal.ω.domain_mem_cumulativeHierarchy hHF)
      (internalSetSubstHistoryIndexBound_mem_cumulativeHierarchy_omega hHF)
  have hTotal : ∀ i ∈ D, ∃ C ∈ cumulativeHierarchy (ω : V),
      BoundedHistoryLocalAccepted φ h q A i C := by
    intro i _hi
    classical
    by_cases hActual : kpair.π₁ i ∈ A ∧ kpair.π₂ i ∈ domain (h ‘ (kpair.π₁ i))
    · have hp : kpair.π₁ i ∈ cumulativeHierarchy (ω : V) := hh.2.1 _ hActual.1
      have hd : kpair.π₂ i ∈ (ω : V) := hh.2.2 _ hActual.1 _ hActual.2
      obtain ⟨R,hR,hRead⟩ := exists_hf_boundedInternalSetGuardedReadSupport hp
        (mem_cumulativeHierarchy_omega_of_mem_omega hd)
      obtain ⟨S,hS,hStep⟩ := hLocal _ hActual.1 _ hActual.2
      refine ⟨R ∪ S,isLimitOrdinal_omega.union_mem_cumulativeHierarchy hR hS,?_⟩
      intro _hActual
      exact ⟨boundedInternalSetGuardedReadSupport_mono
        (fun x hx ↦ mem_union_iff.mpr (.inl hx)) hRead,
        boundedInternalSetGuardedEliminationStepWitness_mono_support_of_boundedSource hP
          (fun x hx ↦ mem_union_iff.mpr (.inr hx)) hStep⟩
    · exact ⟨∅,isLimitOrdinal_omega.empty_mem_cumulativeHierarchy,fun hi ↦ (hActual hi).elim⟩
  obtain ⟨C,hC,hAll⟩ := exists_hf_common_support (BoundedHistoryLocalAccepted φ h q A)
    (boundedHistoryLocalAccepted_definable φ h q A) (isFinite_of_mem_cumulativeHierarchy_omega hD)
    (fun _ _ _ _ hCD hAccept ↦ boundedHistoryLocalAccepted_mono hP hCD hAccept) hTotal
  refine ⟨C,hC,?_⟩
  intro p hp d hd
  have hPair : ⟨p,d⟩ₖ ∈ D :=
    kpair_mem_iff.mpr ⟨hp,mem_internalSetSubstHistoryIndexBound hh.1.1 hp hd⟩
  have hAccepted := hAll ⟨p,d⟩ₖ hPair
  have hGuard : kpair.π₁ ⟨p,d⟩ₖ ∈ A ∧
      kpair.π₂ ⟨p,d⟩ₖ ∈ domain (h ‘ (kpair.π₁ ⟨p,d⟩ₖ)) := by
    simpa only [kpair.π₁_kpair,kpair.π₂_kpair] using And.intro hp hd
  simpa only [kpair.π₁_kpair,kpair.π₂_kpair] using hAccepted hGuard

/-- A supplied HF sparse graph with actual HF one-step certificates has
a literal whole-history certificate. The support bounds rows, domains,
read intermediates and all step witnesses, without requiring seed membership. -/
theorem exists_hf_boundedInternalSetGuardedHistory_of_boundedSource
    {k : V} {E : V → V → V → V → V} {φ : Semisentence ℒₛₑₜ 6}
    (hP : IsInternalSetBoundedSourceProduction k E φ) {q h : V}
    (hh : IsInternalSetGuardedEliminationSparseGraph E q h)
    (hHF : h ∈ cumulativeHierarchy (ω : V))
    (hLocal : ∀ p ∈ domain h, ∀ d ∈ domain (h ‘ p),
      ∃ C ∈ cumulativeHierarchy (ω : V),
        V ⊧/![(h ‘ p) ‘ d,q,p,h,d,C] (boundedInternalSetGuardedEliminationStepWitness φ)) :
    ∃ A ∈ cumulativeHierarchy (ω : V), ∃ B ∈ cumulativeHierarchy (ω : V),
      ∃ C ∈ cumulativeHierarchy (ω : V),
        V ⊧/![h,q,A,B,C] (boundedInternalSetGuardedHistory φ) := by
  obtain ⟨L,hL,hLocal⟩ := exists_hf_internalSetGuardedHistoryLocalSupport_of_boundedSource hP hh hHF hLocal
  let A := domain h
  let B := indexedFunctionValuesBound h
  let C₀ := indexedFunctionRowsBound h
  have hA : A ∈ cumulativeHierarchy (ω : V) := IsOrdinal.ω.domain_mem_cumulativeHierarchy hHF
  have hB : B ∈ cumulativeHierarchy (ω : V) := indexedFunctionValuesBound_mem_cumulativeHierarchy_omega hHF
  have hC₀ : C₀ ∈ cumulativeHierarchy (ω : V) := indexedFunctionRowsBound_mem_cumulativeHierarchy_omega hHF
  let S := ((A ∪ B) ∪ C₀) ∪ L
  have hS : S ∈ cumulativeHierarchy (ω : V) :=
    isLimitOrdinal_omega.union_mem_cumulativeHierarchy
      (isLimitOrdinal_omega.union_mem_cumulativeHierarchy
        (isLimitOrdinal_omega.union_mem_cumulativeHierarchy hA hB) hC₀) hL
  obtain ⟨C,hC,hTrans,hSC⟩ := exists_hf_transitive_support hS
  have hSC' : S ⊆ C := hTrans.transitive S hSC
  have hAC : A ⊆ C := subset_trans (by intro x hx; simp [S,hx]) hSC'
  have hBC : B ⊆ C := subset_trans (by intro x hx; simp [S,hx]) hSC'
  have hC₀C : C₀ ⊆ C := subset_trans (by intro x hx; simp [S,hx]) hSC'
  have hLC : L ⊆ C := subset_trans (by intro x hx; simp [S,hx]) hSC'
  have hIndexed₀ : V ⊧/![h,A,B,C₀] boundedIndexedFunction :=
    boundedIndexedFunction_canonical hh.1.1 (fun p hp ↦ (hh.1.2 p hp).1)
  have hIndexed : V ⊧/![h,A,B,C] boundedIndexedFunction :=
    boundedIndexedFunction_mono_support (subset_refl B) hC₀C hIndexed₀
  refine ⟨A,hA,B,hB,C,hC,?_⟩
  apply boundedInternalSetGuardedHistory_complete hh.1 hIndexed hTrans hAC hBC
  intro p hp d hd
  obtain ⟨hRead,hStep⟩ := hLocal p hp d hd
  exact ⟨boundedInternalSetGuardedReadSupport_mono hLC hRead,
    boundedInternalSetGuardedEliminationStepWitness_mono_support_of_boundedSource hP hLC hStep⟩



theorem internalSetGuardedEliminationTypedHistory_row_guards_of_boundedSource
    [ℒₛₑₜ-function₄[V] E]
    (hE : IsInternalSetDeterministicEnumerator k F E)
    {s X n t h p d : V} (hn : n ∈ (ω : V))
    (ht : t ∈ internalSetTerms X n ^ k)
    (hh : IsInternalSetGuardedEliminationSparseGraph E (internalSetGuardedEliminationSeed s X n t) h)
    (hTyped : IsInternalSetGuardedEliminationTypedHistory (insert s X)
      (internalSetGuardedEliminationSeed s X n t) h)
    (hHF : h ∈ cumulativeHierarchy (ω : V))
    (hp : p ∈ domain h) (hd : d ∈ domain (h ‘ p)) :
    p ∈ cumulativeHierarchy (ω : V) ∧ d ∈ (ω : V) ∧
      IsInternalBoundedFormula (insert s X)
        (internalSetGuardedEliminationContextAt (internalSetGuardedEliminationSeed s X n t) d) p ∧
      internalSetGuardedEliminationTermsAt (internalSetGuardedEliminationSeed s X n t) d ∈
        internalSetTerms X
          (internalSetGuardedEliminationContextAt (internalSetGuardedEliminationSeed s X n t) d) ^ k ∧
      (∀ a l, internalSetGuardedEliminationRead a l p d →
        (h ‘ a) ‘ l ∈ cumulativeHierarchy (ω : V)) ∧
      ((kpair.π₁ p = (6 : V) ∨ kpair.π₁ p = (7 : V)) →
        IsInternalBoundedFormula X
          (succ (internalSetGuardedEliminationContextAt (internalSetGuardedEliminationSeed s X n t) d))
          ((h ‘ (kpair.π₂ (kpair.π₂ (kpair.π₂ p)))) ‘ (succ d))) := by
  have hdNat := hh.2.2 p hp d hd
  refine ⟨hh.2.1 p hp,hdNat,hTyped p hp d hd,
    internalSetGuardedEliminationTermsAt_mem_function hn ht hdNat,?_,?_⟩
  · intro a l _hRead
    exact IsOrdinal.ω.value_mem_cumulativeHierarchy
      (IsOrdinal.ω.value_mem_cumulativeHierarchy hHF a) l
  · intro hTag
    have hRead : internalSetGuardedEliminationRead
        (kpair.π₂ (kpair.π₂ (kpair.π₂ p))) (succ d) p d :=
      Or.inr ⟨hTag,rfl,rfl⟩
    obtain ⟨hChild,hNext⟩ := ((hh.1.2 p hp).2 d hd).1 _ _ hRead
    have hBounded := internalSetGuardedEliminationTypedHistory_value_bounded hE hn ht hh hTyped hChild hNext
    rw [internalSetGuardedEliminationContextAt_succ _ hdNat] at hBounded
    exact hBounded


theorem exists_hf_internalSetGuardedHistory_row_certificates_of_boundedSource
    [ℒₛₑₜ-function₄[V] E]
    {φ : Semisentence ℒₛₑₜ 6}
    (hP : IsInternalSetBoundedSourceProduction k E φ)
    (hE : IsInternalSetDeterministicEnumerator k F E)
    {s X n t d p : V} (hn : n ∈ (ω : V))
    (ht : t ∈ internalSetTerms X n ^ k)
    (hTail : kpair.π₂ (internalSetGuardedEliminationSeed s X n t) ∈ cumulativeHierarchy (ω : V))
    (hpHF : p ∈ cumulativeHierarchy (ω : V)) (hd : d ∈ (ω : V))
    (hp : IsInternalBoundedFormula (insert s X)
      (internalSetGuardedEliminationContextAt (internalSetGuardedEliminationSeed s X n t) d) p)
    (hNames : X ⊆ cumulativeHierarchy (ω : V)) :
    ∃ h ∈ cumulativeHierarchy (ω : V),
      IsInternalSetGuardedEliminationSparseGraph E (internalSetGuardedEliminationSeed s X n t) h ∧
      (∃ r, ⟨p,r⟩ₖ ∈ h ∧ ⟨d,internalSetGuardedEliminationAt E s X n t d p⟩ₖ ∈ r) ∧
      ∀ a ∈ domain h, ∀ l ∈ domain (h ‘ a), ∃ C ∈ cumulativeHierarchy (ω : V),
        V ⊧/![(h ‘ a) ‘ l,internalSetGuardedEliminationSeed s X n t,a,h,l,C]
          (boundedInternalSetGuardedEliminationStepWitness φ) := by
  obtain ⟨h,hHF,hh,hTyped,hRoot⟩ :=
    exists_hf_internalSetGuardedEliminationTypedHistoryAt hE hn ht hpHF hd hp hNames
  refine ⟨h,hHF,hh,hRoot,?_⟩
  intro a ha l hl
  obtain ⟨haHF,hlNat,haTyped,hMap,hReadHF,hBody⟩ :=
    internalSetGuardedEliminationTypedHistory_row_guards_of_boundedSource hE hn ht hh hTyped hHF ha hl
  obtain ⟨_hOutput,C,hC,hAccept⟩ :=
    internalSetGuardedEliminationStep_complete_of_reads_of_boundedSource hP rfl hTail hlNat haTyped haHF hMap hReadHF hBody
  have hValue : (h ‘ a) ‘ l =
      internalSetGuardedEliminationStepAt E (internalSetGuardedEliminationSeed s X n t) a h l :=
    value_eq_of_kpair_mem (hh.1.2 a ha).1.mem_function ((hh.1.2 a ha).2 l hl).2
  exact ⟨C,hC,hValue.symm ▸ hAccept⟩


private theorem bounded_history_finite_hf {j : ℕ} (a : Fin j → V)
    (ha : ∀ i, a i ∈ cumulativeHierarchy (ω : V)) :
    quoteInternalFiniteSet a Finset.univ ∈ cumulativeHierarchy (ω : V) :=
  (quoteInternalFiniteSet_isFinite a Finset.univ).mem_cumulativeHierarchy_omega (by
    intro x hx
    obtain ⟨i,_hi,rfl⟩ := mem_quoteInternalFiniteSet.mp hx
    exact ha i)

theorem boundedInternalSetGuardedHistoryOutputCore_sound_of_boundedSource
    {k : V} {E : V → V → V → V → V} [ℒₛₑₜ-function₄[V] E]
    {φ : Semisentence ℒₛₑₜ 6} (hP : IsInternalSetBoundedSourceProduction k E φ)
    (e : Fin 12 → V)
    (h : V ⊧/e (boundedInternalSetGuardedHistoryOutputCore φ)) :
    e 2 ∈ cumulativeHierarchy (ω : V) ∧ e 3 ∈ (ω : V) ∧
      e 0 = internalSetGuardedEliminationPackedAt E (e 1) (e 3) (e 2) := by
  obtain ⟨hHistory,hHF,r,_hr,hpr,hdy⟩ :=
    (eval_boundedInternalSetGuardedHistoryOutputCore_iff φ e).mp h
  have hSparse := boundedInternalSetGuardedHistory_sound_of_boundedSource hP
    (boundedHFDecodeWitness_output_mem_cumulativeHierarchy_omega hHF) hHistory
  have hp := mem_domain_of_kpair_mem hpr
  have hr : (e 4) ‘ (e 2) = r := value_eq_of_kpair_mem hSparse.1.1.mem_function hpr
  have hd : e 3 ∈ domain ((e 4) ‘ (e 2)) :=
    hr.symm ▸ mem_domain_of_kpair_mem hdy
  exact ⟨hSparse.2.1 _ hp,hSparse.2.2 _ hp _ hd,hSparse.row_pair_eq hpr hdy⟩


theorem boundedInternalSetGuardedHistoryOutputWitness_sound_of_boundedSource
    {k : V} {E : V → V → V → V → V} [ℒₛₑₜ-function₄[V] E]
    {φ : Semisentence ℒₛₑₜ 6} (hP : IsInternalSetBoundedSourceProduction k E φ)
    {y q p d W : V}
    (h : V ⊧/![y,q,p,d,W] (boundedInternalSetGuardedHistoryOutputWitness φ)) :
    p ∈ cumulativeHierarchy (ω : V) ∧ d ∈ (ω : V) ∧
      y = internalSetGuardedEliminationPackedAt E q d p := by
  obtain ⟨h,_hh,A,_hA,B,_hB,C,_hC,c,_hc,D,_hD,Z,_hZ,f,_hf,hCore⟩ :=
    (eval_boundedInternalSetGuardedHistoryOutputWitness_iff φ _).mp h
  exact boundedInternalSetGuardedHistoryOutputCore_sound_of_boundedSource hP _ hCore


theorem exists_hf_boundedInternalSetGuardedHistoryOutputWitness_of_boundedSource
    {k : V} {E : V → V → V → V → V} {φ : Semisentence ℒₛₑₜ 6}
    (hP : IsInternalSetBoundedSourceProduction k E φ) {y q p d h r : V}
    (hh : IsInternalSetGuardedEliminationSparseGraph E q h)
    (hHF : h ∈ cumulativeHierarchy (ω : V))
    (hpr : ⟨p,r⟩ₖ ∈ h) (hdy : ⟨d,y⟩ₖ ∈ r)
    (hLocal : ∀ a ∈ domain h, ∀ l ∈ domain (h ‘ a),
      ∃ C ∈ cumulativeHierarchy (ω : V),
        V ⊧/![(h ‘ a) ‘ l,q,a,h,l,C] (boundedInternalSetGuardedEliminationStepWitness φ)) :
    ∃ W ∈ cumulativeHierarchy (ω : V),
      V ⊧/![y,q,p,d,W] (boundedInternalSetGuardedHistoryOutputWitness φ) := by
  obtain ⟨A,hA,B,hB,C,hC,hHistory⟩ :=
    exists_hf_boundedInternalSetGuardedHistory_of_boundedSource hP hh hHF hLocal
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
  refine ⟨W,bounded_history_finite_hf values hValues,?_⟩
  apply (eval_boundedInternalSetGuardedHistoryOutputWitness_iff φ _).mpr
  refine ⟨h,hMem 0,A,hMem 1,B,hMem 2,C,hMem 3,c,hMem 4,D,hMem 5,Z,hMem 6,f,hMem 7,?_⟩
  exact (eval_boundedInternalSetGuardedHistoryOutputCore_iff φ _).mpr
    ⟨hHistory,hDecode,r,hrC,hpr,hdy⟩


theorem evalInSet_internalSetGuardedHistoryOutputVerifier_sound_of_boundedSource
    {k : V} {E : V → V → V → V → V} [ℒₛₑₜ-function₄[V] E]
    {φ : Semisentence ℒₛₑₜ 6} (hP : IsInternalSetBoundedSourceProduction k E φ)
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
  exact boundedInternalSetGuardedHistoryOutputWitness_sound_of_boundedSource hP hActual



theorem internalSetGuardedHistoryOutput_complete_of_boundedSource
    {k : V} {E : V → V → V → V → V} [ℒₛₑₜ-function₄[V] E]
    {F : V → V} {φ : Semisentence ℒₛₑₜ 6}
    (hP : IsInternalSetBoundedSourceProduction k E φ)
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
    exists_hf_internalSetGuardedHistory_row_certificates_of_boundedSource hP hE hn ht hTail hpHF hd hp hNames
  exact exists_hf_boundedInternalSetGuardedHistoryOutputWitness_of_boundedSource hP hh hHF hpr hdy hRows


theorem internalSetGuardedHistoryOutput_eq_iff_hf_bounded_certificate_of_boundedSource
    {k : V} {E : V → V → V → V → V} [ℒₛₑₜ-function₄[V] E]
    {F : V → V} {φ : Semisentence ℒₛₑₜ 6}
    (hP : IsInternalSetBoundedSourceProduction k E φ)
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
    exact internalSetGuardedHistoryOutput_complete_of_boundedSource hP hE hn ht hTail hpHF hd hp
  · rintro ⟨W,_hW,h⟩
    exact (boundedInternalSetGuardedHistoryOutputWitness_sound_of_boundedSource hP h).2.2


theorem evalInSet_internalSetGuardedHistoryOutputVerifier_of_hf_subset_of_boundedSource
    {k : V} {E : V → V → V → V → V} [ℒₛₑₜ-function₄[V] E]
    {F : V → V} {φ : Semisentence ℒₛₑₜ 6}
    (hP : IsInternalSetBoundedSourceProduction k E φ)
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
    exact (evalInSet_internalSetGuardedHistoryOutputVerifier_sound_of_boundedSource hP hM e he h).2.2
  · intro hy
    have hTail' : kpair.π₂ (internalSetGuardedEliminationSeed s X n t) ∈
        cumulativeHierarchy (ω : V) := hSeed ▸ hTail
    have hp' : IsInternalBoundedFormula (insert s X)
        (internalSetGuardedEliminationContextAt (internalSetGuardedEliminationSeed s X n t) (e 3)) (e 2) :=
      hSeed ▸ hp
    have hy' : e 0 = internalSetGuardedEliminationAt E s X n t (e 3) (e 2) := by
      simpa only [internalSetGuardedEliminationAt,hSeed] using hy
    obtain ⟨W,hW,hAccept⟩ :=
      (internalSetGuardedHistoryOutput_eq_iff_hf_bounded_certificate_of_boundedSource hP hE hn ht hTail' hpHF hd hp' (e 0)).mp hy'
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
