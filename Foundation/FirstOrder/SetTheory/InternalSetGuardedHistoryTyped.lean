module

public import Foundation.FirstOrder.SetTheory.InternalSetGuardedEliminationSparse
public import Foundation.FirstOrder.SetTheory.InternalSetGuardedProductionCertificates

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Every actual stored source row is typed at its own native depth.
This predicate does not impose typing at absent node/depth pairs. -/
def IsInternalSetGuardedEliminationTypedHistory (Y seed h : V) : Prop :=
  ∀ p ∈ domain h, ∀ d ∈ domain (h ‘ p),
    IsInternalBoundedFormula Y (internalSetGuardedEliminationContextAt seed d) p

variable (E : V → V → V → V → V) [ℒₛₑₜ-function₄[V] E]

/-- The actual reference computation restricted to a supplied requested
pair domain. No semantic witness or complete omega-indexed row is selected.
Typing and dependency closure are hypotheses of the subsequent theorems,
not modifications of this deterministic native restriction. -/
noncomputable def internalSetGuardedEliminationTypedRestriction (seed D : V) : V :=
  indexedLocalRecursionRestriction
    (fun p d ↦ internalSetGuardedEliminationPackedAt E seed d p)
    (Language.DefinableFunction₃.comp (F := internalSetGuardedEliminationPackedAt E)
      (.const seed) (.projection 1) (.projection 0)) D

theorem internalSetGuardedEliminationTypedRestriction_domain (seed D : V) :
    domain (internalSetGuardedEliminationTypedRestriction E seed D) = domain D := by
  unfold internalSetGuardedEliminationTypedRestriction
  exact indexedLocalRecursionRestriction_domain _ _ _

theorem internalSetGuardedEliminationTypedRestriction_row_domain
    {seed D p : V} (hp : p ∈ domain D) :
    domain ((internalSetGuardedEliminationTypedRestriction E seed D) ‘ p) =
      indexedLocalRecursionFiber D p := by
  unfold internalSetGuardedEliminationTypedRestriction
  exact indexedLocalRecursionRestriction_row_domain _ _ hp

theorem internalSetGuardedEliminationTypedRestriction_value
    {seed D p d : V} (hpd : ⟨p,d⟩ₖ ∈ D) :
    ((internalSetGuardedEliminationTypedRestriction E seed D) ‘ p) ‘ d =
      internalSetGuardedEliminationPackedAt E seed d p := by
  unfold internalSetGuardedEliminationTypedRestriction
  exact indexedLocalRecursionRestriction_value _ _ hpd

theorem internalSetGuardedEliminationTypedRestriction_pair
    {seed D p d : V} (hpd : ⟨p,d⟩ₖ ∈ D) :
    ∃ r, ⟨p,r⟩ₖ ∈ internalSetGuardedEliminationTypedRestriction E seed D ∧
      ⟨d,internalSetGuardedEliminationPackedAt E seed d p⟩ₖ ∈ r := by
  unfold internalSetGuardedEliminationTypedRestriction
  exact indexedLocalRecursionRestriction_pair _ _ hpd

/-- Exact fiber domains retain the source typing of every requested pair. -/
theorem internalSetGuardedEliminationTypedRestriction_typed
    {Y seed D : V} (hTyped : IsInternalSetGuardedEliminationTypedDependencyDomain Y seed D) :
    IsInternalSetGuardedEliminationTypedHistory Y seed
      (internalSetGuardedEliminationTypedRestriction E seed D) := by
  intro p hp d hd
  have hpD : p ∈ domain D := (internalSetGuardedEliminationTypedRestriction_domain E seed D) ▸ hp
  have hpd : ⟨p,d⟩ₖ ∈ D := mem_indexedLocalRecursionFiber.mp
    ((internalSetGuardedEliminationTypedRestriction_row_domain E hpD) ▸ hd)
  exact hTyped.2 p d hpd

/-- HF requires both an actual HF pair domain and pointwise HF reference
outputs on that domain. It is not inferred from a support bound. -/
theorem internalSetGuardedEliminationTypedRestriction_mem_cumulativeHierarchy_omega
    {seed D : V} (hD : D ∈ cumulativeHierarchy (ω : V))
    (hValues : ∀ p d, ⟨p,d⟩ₖ ∈ D →
      internalSetGuardedEliminationPackedAt E seed d p ∈ cumulativeHierarchy (ω : V)) :
    internalSetGuardedEliminationTypedRestriction E seed D ∈ cumulativeHierarchy (ω : V) := by
  unfold internalSetGuardedEliminationTypedRestriction
  exact indexedLocalRecursionRestriction_mem_cumulativeHierarchy_omega _ _ hD hValues

/-- Sparse graph soundness depends only on the raw dependency domain;
no semantic correctness of the supplied enumerator is needed. -/
theorem internalSetGuardedEliminationTypedRestriction_sparse
    {seed D : V} (hDom : IsInternalSetGuardedEliminationDependencyDomain D) :
    IsInternalSetGuardedEliminationSparseGraph E seed
      (internalSetGuardedEliminationTypedRestriction E seed D) := by
  let G := fun p d : V ↦ internalSetGuardedEliminationPackedAt E seed d p
  let hG : ℒₛₑₜ-function₂[V] G :=
    Language.DefinableFunction₃.comp (F := internalSetGuardedEliminationPackedAt E)
      (.const seed) (.projection 1) (.projection 0)
  change IsInternalSetGuardedEliminationSparseGraph E seed
    (indexedLocalRecursionRestriction G hG D)
  have hParts {p d : V} (hpd : ⟨p,d⟩ₖ ∈ D) :
      p ∈ cumulativeHierarchy (ω : V) ∧ d ∈ (ω : V) :=
    kpair_mem_iff.mp (hDom.1 _ hpd)
  refine ⟨indexedLocalRecursionRestriction_isGraph _ _ G hG D hDom.2 ?_,?_,?_⟩
  · intro p d hpd H hAgree
    exact internalSetGuardedEliminationPackedAt_eq_of_read_agreement E
      (hParts hpd).1 (hParts hpd).2 hAgree
  · intro p hp
    have hpD : p ∈ domain D := (indexedLocalRecursionRestriction_domain G hG D) ▸ hp
    obtain ⟨d,hpd⟩ := mem_domain_iff.mp hpD
    exact (hParts hpd).1
  · intro p hp d hd
    have hpD : p ∈ domain D := (indexedLocalRecursionRestriction_domain G hG D) ▸ hp
    exact (hParts (mem_indexedLocalRecursionFiber.mp
      ((indexedLocalRecursionRestriction_row_domain G hG hpD) ▸ hd))).2

variable {E}
variable {k : V} {F : V → V}

/-- A typed source has an actual HF sparse history whose source typing
is retained on every actual row. The domain is constructed by the prior
fixed Separation trim and the history is the explicit restriction above.
Only pointwise HF ordinary names are needed here, not a marker-HF bound. -/
theorem exists_hf_internalSetGuardedEliminationTypedHistoryAt
    (hE : IsInternalSetDeterministicEnumerator k F E)
    {s X n t d p : V} (hn : n ∈ (ω : V))
    (ht : t ∈ internalSetTerms X n ^ k)
    (hpHF : p ∈ cumulativeHierarchy (ω : V)) (hd : d ∈ (ω : V))
    (hp : IsInternalBoundedFormula (insert s X)
      (internalSetGuardedEliminationContextAt (internalSetGuardedEliminationSeed s X n t) d) p)
    (hNames : X ⊆ cumulativeHierarchy (ω : V)) :
    ∃ h ∈ cumulativeHierarchy (ω : V),
      IsInternalSetGuardedEliminationSparseGraph E (internalSetGuardedEliminationSeed s X n t) h ∧
      IsInternalSetGuardedEliminationTypedHistory (insert s X) (internalSetGuardedEliminationSeed s X n t) h ∧
      ∃ r, ⟨p,r⟩ₖ ∈ h ∧ ⟨d,internalSetGuardedEliminationAt E s X n t d p⟩ₖ ∈ r := by
  obtain ⟨D,hD,hTyped,hRoot⟩ :=
    exists_hf_internalSetGuardedEliminationTypedDependencyDomain hpHF hd hp
  have hValues : ∀ q l, ⟨q,l⟩ₖ ∈ D →
      internalSetGuardedEliminationPackedAt E (internalSetGuardedEliminationSeed s X n t) l q ∈
        cumulativeHierarchy (ω : V) := by
    intro q l hql
    have hl : l ∈ (ω : V) := (kpair_mem_iff.mp (hTyped.1.1 _ hql)).2
    exact internalSetGuardedElimination_mem_cumulativeHierarchy_omegaAt hE hn ht hl
      (hTyped.2 q l hql) hNames
  exact ⟨internalSetGuardedEliminationTypedRestriction E (internalSetGuardedEliminationSeed s X n t) D,
    internalSetGuardedEliminationTypedRestriction_mem_cumulativeHierarchy_omega E hD hValues,
    internalSetGuardedEliminationTypedRestriction_sparse E hTyped.1,
    internalSetGuardedEliminationTypedRestriction_typed E hTyped,
    internalSetGuardedEliminationTypedRestriction_pair E hRoot⟩

/-- Every stored output of a typed sparse history has the native bounded
output grammar, without definability of the semantic operation F. -/
theorem internalSetGuardedEliminationTypedHistory_value_bounded
    (hE : IsInternalSetDeterministicEnumerator k F E)
    {s X n t h p d : V} (hn : n ∈ (ω : V))
    (ht : t ∈ internalSetTerms X n ^ k)
    (hh : IsInternalSetGuardedEliminationSparseGraph E (internalSetGuardedEliminationSeed s X n t) h)
    (hTyped : IsInternalSetGuardedEliminationTypedHistory (insert s X)
      (internalSetGuardedEliminationSeed s X n t) h)
    (hp : p ∈ domain h) (hd : d ∈ domain (h ‘ p)) :
    IsInternalBoundedFormula X
      (internalSetGuardedEliminationContextAt (internalSetGuardedEliminationSeed s X n t) d)
      ((h ‘ p) ‘ d) := by
  rw [hh.value_eq hp hd]
  exact internalSetGuardedElimination_boundedAt hE hn ht (hh.2.2 p hp d hd) (hTyped p hp d hd)

/-- The exact per-row guards needed by the one-step production theorem.
Only the actual history is HF; no complete depth table, marker-HF bound,
or current-map-HF assumption is substituted for a typing premise. -/
theorem internalSetGuardedEliminationTypedHistory_row_guards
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
        IsInternalSetFormula X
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
    have hFull := (internalSetGuardedEliminationTypedHistory_value_bounded hE hn ht hh hTyped hChild hNext).formula
    rw [internalSetGuardedEliminationContextAt_succ _ hdNat] at hFull
    exact hFull

/-- One actual HF typed sparse history carries an HF local step
certificate at every actual row. SourceHF and read-value typing are
derived from the retained typed domain, never from mere supportHF.
The data-tailHF premise may bound X,n,t without bounding the hole marker. -/
theorem exists_hf_internalSetGuardedHistory_row_certificates
    {φ : Semisentence ℒₛₑₜ 6}
    (hP : IsInternalSetEnumeratorProduction k E φ)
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
    internalSetGuardedEliminationTypedHistory_row_guards hE hn ht hh hTyped hHF ha hl
  obtain ⟨_hOutput,C,hC,hAccept⟩ :=
    internalSetGuardedEliminationStep_complete_of_reads hP rfl hTail hlNat haTyped haHF hMap hReadHF hBody
  have hValue : (h ‘ a) ‘ l =
      internalSetGuardedEliminationStepAt E (internalSetGuardedEliminationSeed s X n t) a h l :=
    value_eq_of_kpair_mem (hh.1.2 a ha).1.mem_function ((hh.1.2 a ha).2 l hl).2
  exact ⟨C,hC,hValue.symm ▸ hAccept⟩

end LO.FirstOrder.SetTheory

