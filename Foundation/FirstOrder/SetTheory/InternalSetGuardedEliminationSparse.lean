module

public import Foundation.FirstOrder.SetTheory.InternalSetGuardedEliminationDomains
public import Foundation.FirstOrder.SetTheory.InternalSetGuardedEliminationCorrectness
public import Foundation.FirstOrder.SetTheory.IndexedLocalRecursionCertificates

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A sparse guarded computation stores only requested native depths at
HF formula nodes. Its recurrence is the literal raw compiler step. No
correctness hypothesis on the enumerator occurs in this graph predicate,
and this predicate is not claimed membership-bounded. -/
def IsInternalSetGuardedEliminationSparseGraph
    (E : V → V → V → V → V) (seed h : V) : Prop :=
  IsIndexedLocalRecursionGraph internalSetGuardedEliminationRead
    (internalSetGuardedEliminationStepAt E seed) h ∧
    domain h ⊆ cumulativeHierarchy (ω : V) ∧
      ∀ p ∈ domain h, domain (h ‘ p) ⊆ (ω : V)

instance IsInternalSetGuardedEliminationSparseGraph.definable
    (E : V → V → V → V → V) [ℒₛₑₜ-function₄[V] E] (seed : V) :
    ℒₛₑₜ-predicate[V] (IsInternalSetGuardedEliminationSparseGraph E seed) := by
  letI : ℒₛₑₜ-function₃[V] (internalSetGuardedEliminationStepAt E seed) :=
    Language.DefinableFunction₄.comp (F := internalSetGuardedEliminationStepAt E)
      (.const seed) (.projection 0) (.projection 1) (.projection 2)
  unfold IsInternalSetGuardedEliminationSparseGraph
  definability

variable (E : V → V → V → V → V) [ℒₛₑₜ-function₄[V] E]

private theorem guarded_sparse_reference_definable (seed : V) :
    ℒₛₑₜ-function₂[V] (fun p d : V ↦ internalSetGuardedEliminationPackedAt E seed d p) :=
  Language.DefinableFunction₃.comp (F := internalSetGuardedEliminationPackedAt E)
    (.const seed) (.projection 1) (.projection 0)

variable {E}

/-- Soundness is entirely a native rank-recursion fact. The seed,
histories, and enumerator need no semantic correctness premise. -/
theorem IsInternalSetGuardedEliminationSparseGraph.value_eq {seed h p d : V}
    (hh : IsInternalSetGuardedEliminationSparseGraph E seed h)
    (hp : p ∈ domain h) (hd : d ∈ domain (h ‘ p)) :
    (h ‘ p) ‘ d = internalSetGuardedEliminationPackedAt E seed d p := by
  apply hh.1.value_eq (fun p d ↦ internalSetGuardedEliminationPackedAt E seed d p)
    (guarded_sparse_reference_definable E seed) ?_ ?_ hp hd
  · intro p hp d _hd q l hRead
    exact internalSetGuardedEliminationRead_rank_lt_of_hf (hh.2.1 p hp) hRead
  · intro p hp d hd hAgree
    exact internalSetGuardedEliminationPackedAt_eq_of_read_agreement E
      (hh.2.1 p hp) (hh.2.2 p hp d hd) hAgree

/-- Genuine outer and inner graph rows determine the exact raw output,
not a totalized lookup at an absent node or depth. -/
theorem IsInternalSetGuardedEliminationSparseGraph.row_pair_eq {seed h p d r y : V}
    (hh : IsInternalSetGuardedEliminationSparseGraph E seed h)
    (hpr : ⟨p,r⟩ₖ ∈ h) (hdy : ⟨d,y⟩ₖ ∈ r) :
    y = internalSetGuardedEliminationPackedAt E seed d p := by
  have hp := mem_domain_of_kpair_mem hpr
  have hr : h ‘ p = r := value_eq_of_kpair_mem hh.1.1.mem_function hpr
  have hdy' : ⟨d,y⟩ₖ ∈ h ‘ p := hr.symm ▸ hdy
  exact (value_eq_of_kpair_mem (hh.1.2 p hp).1.mem_function hdy').symm.trans
    (hh.value_eq hp (mem_domain_of_kpair_mem hdy'))

variable (E)

/-- Actual HF sparse extraction needs only an HF dependency-closed pair
domain and HF reference values at its requested rows. This general form
does not assume that arbitrary malformed compiler inputs yield HF. -/
theorem exists_hf_internalSetGuardedEliminationSparseGraph_of_domain
    (seed : V) {D p d : V} (hD : D ∈ cumulativeHierarchy (ω : V))
    (hDom : IsInternalSetGuardedEliminationDependencyDomain D)
    (hValues : ∀ q l, ⟨q,l⟩ₖ ∈ D →
      internalSetGuardedEliminationPackedAt E seed l q ∈ cumulativeHierarchy (ω : V))
    (hpd : ⟨p,d⟩ₖ ∈ D) :
    ∃ h ∈ cumulativeHierarchy (ω : V), IsInternalSetGuardedEliminationSparseGraph E seed h ∧
      ∃ r, ⟨p,r⟩ₖ ∈ h ∧ ⟨d,internalSetGuardedEliminationPackedAt E seed d p⟩ₖ ∈ r := by
  let G := fun p d : V ↦ internalSetGuardedEliminationPackedAt E seed d p
  have hG := guarded_sparse_reference_definable E seed
  let h := indexedLocalRecursionRestriction G hG D
  have hParts {q l : V} (hql : ⟨q,l⟩ₖ ∈ D) :
      q ∈ cumulativeHierarchy (ω : V) ∧ l ∈ (ω : V) :=
    kpair_mem_iff.mp (hDom.1 _ hql)
  have hGraph : IsIndexedLocalRecursionGraph internalSetGuardedEliminationRead
      (internalSetGuardedEliminationStepAt E seed) h :=
    indexedLocalRecursionRestriction_isGraph _ _ G hG D hDom.2 (by
      intro q l hql H hAgree
      exact internalSetGuardedEliminationPackedAt_eq_of_read_agreement E
        (hParts hql).1 (hParts hql).2 hAgree)
  refine ⟨h,indexedLocalRecursionRestriction_mem_cumulativeHierarchy_omega G hG hD hValues,
    ⟨hGraph,?_,?_⟩,indexedLocalRecursionRestriction_pair G hG hpd⟩
  · intro q hq
    have hqD : q ∈ domain D := by
      simpa only [h,indexedLocalRecursionRestriction_domain] using hq
    obtain ⟨l,hql⟩ := mem_domain_iff.mp hqD
    exact (hParts hql).1
  · intro q hq l hl
    have hqD : q ∈ domain D := by
      simpa only [h,indexedLocalRecursionRestriction_domain] using hq
    have hql : ⟨q,l⟩ₖ ∈ D := mem_indexedLocalRecursionFiber.mp
      (indexedLocalRecursionRestriction_row_domain G hG hqD ▸ hl)
    exact (hParts hql).2

variable {E}
variable {k : V} {F : V → V}

/-- Typed HF dependency domains make every requested reference output
HF by native bounded grammar. Definability of the semantic operation F
is not needed. Neither the seed nor the whole name set is required HF. -/
theorem exists_hf_internalSetGuardedEliminationSparseGraphAt
    (hE : IsInternalSetDeterministicEnumerator k F E)
    {s X n t d p : V} (hn : n ∈ (ω : V))
    (ht : t ∈ internalSetTerms X n ^ k) (hd : d ∈ (ω : V))
    (hp : IsInternalBoundedFormula (insert s X)
      (internalSetGuardedEliminationContextAt (internalSetGuardedEliminationSeed s X n t) d) p)
    (hpHF : p ∈ cumulativeHierarchy (ω : V))
    (hNames : X ⊆ cumulativeHierarchy (ω : V)) :
    ∃ h ∈ cumulativeHierarchy (ω : V),
      IsInternalSetGuardedEliminationSparseGraph E (internalSetGuardedEliminationSeed s X n t) h ∧
      ∃ r, ⟨p,r⟩ₖ ∈ h ∧ ⟨d,internalSetGuardedEliminationAt E s X n t d p⟩ₖ ∈ r := by
  obtain ⟨D,hD,hTyped,hpd⟩ :=
    exists_hf_internalSetGuardedEliminationTypedDependencyDomain hpHF hd hp
  apply exists_hf_internalSetGuardedEliminationSparseGraph_of_domain E
    (internalSetGuardedEliminationSeed s X n t) hD hTyped.1 ?_ hpd
  intro q l hql
  have hl : l ∈ (ω : V) := (kpair_mem_iff.mp (hTyped.1.1 _ hql)).2
  exact internalSetGuardedElimination_mem_cumulativeHierarchy_omegaAt hE hn ht hl
    (hTyped.2 q l hql) hNames

/-- Exact actual-HF sparse presentation at an arbitrary native depth.
The recurrence certificate is not a literal bounded production checker. -/
theorem internalSetGuardedEliminationAt_eq_iff_hf_sparse_certificate
    (hE : IsInternalSetDeterministicEnumerator k F E)
    {s X n t d p : V} (hn : n ∈ (ω : V))
    (ht : t ∈ internalSetTerms X n ^ k) (hd : d ∈ (ω : V))
    (hp : IsInternalBoundedFormula (insert s X)
      (internalSetGuardedEliminationContextAt (internalSetGuardedEliminationSeed s X n t) d) p)
    (hpHF : p ∈ cumulativeHierarchy (ω : V))
    (hNames : X ⊆ cumulativeHierarchy (ω : V)) (y : V) :
    y = internalSetGuardedEliminationAt E s X n t d p ↔
      ∃ h ∈ cumulativeHierarchy (ω : V),
        IsInternalSetGuardedEliminationSparseGraph E (internalSetGuardedEliminationSeed s X n t) h ∧
        ∃ r, ⟨p,r⟩ₖ ∈ h ∧ ⟨d,y⟩ₖ ∈ r := by
  constructor
  · rintro rfl
    exact exists_hf_internalSetGuardedEliminationSparseGraphAt hE hn ht hd hp hpHF hNames
  · rintro ⟨h,_hHF,hh,r,hpr,hdy⟩
    exact hh.row_pair_eq hpr hdy

/-- An HF hole name and pointwise HF ordinary names put the source code
in HF. They do not force the whole name set or the full depth table HF. -/
theorem exists_hf_internalSetGuardedEliminationSparseGraph
    (hE : IsInternalSetDeterministicEnumerator k F E)
    {s X n t p : V} (hs : s ∈ cumulativeHierarchy (ω : V))
    (hNames : X ⊆ cumulativeHierarchy (ω : V))
    (hp : IsInternalBoundedFormula (insert s X) n p)
    (ht : t ∈ internalSetTerms X n ^ k) :
    ∃ h ∈ cumulativeHierarchy (ω : V),
      IsInternalSetGuardedEliminationSparseGraph E (internalSetGuardedEliminationSeed s X n t) h ∧
      ∃ r, ⟨p,r⟩ₖ ∈ h ∧ ⟨(0 : V),internalSetGuardedElimination E s X n t p⟩ₖ ∈ r := by
  have hpHF : p ∈ cumulativeHierarchy (ω : V) :=
    hp.formula.mem_cumulativeHierarchy_omega_of_free_codes (by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact hs
      · exact hNames x hx)
  have hp' : IsInternalBoundedFormula (insert s X)
      (internalSetGuardedEliminationContextAt (internalSetGuardedEliminationSeed s X n t) 0) p := by
    simpa only [internalSetGuardedEliminationContextAt_zero,internalSetGuardedEliminationSeed,
      kpair.π₁_kpair,kpair.π₂_kpair] using hp
  exact exists_hf_internalSetGuardedEliminationSparseGraphAt hE
    hp.context_mem_omega ht zero_mem_ω hp' hpHF hNames

theorem internalSetGuardedElimination_eq_iff_hf_sparse_certificate
    (hE : IsInternalSetDeterministicEnumerator k F E)
    {s X n t p : V} (hs : s ∈ cumulativeHierarchy (ω : V))
    (hNames : X ⊆ cumulativeHierarchy (ω : V))
    (hp : IsInternalBoundedFormula (insert s X) n p)
    (ht : t ∈ internalSetTerms X n ^ k) (y : V) :
    y = internalSetGuardedElimination E s X n t p ↔
      ∃ h ∈ cumulativeHierarchy (ω : V),
        IsInternalSetGuardedEliminationSparseGraph E (internalSetGuardedEliminationSeed s X n t) h ∧
        ∃ r, ⟨p,r⟩ₖ ∈ h ∧ ⟨(0 : V),y⟩ₖ ∈ r := by
  constructor
  · rintro rfl
    exact exists_hf_internalSetGuardedEliminationSparseGraph hE hs hNames hp ht
  · rintro ⟨h,_hHF,hh,r,hpr,hdy⟩
    exact hh.row_pair_eq hpr hdy

end LO.FirstOrder.SetTheory

