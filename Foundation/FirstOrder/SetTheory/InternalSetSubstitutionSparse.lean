module

public import Foundation.FirstOrder.SetTheory.IndexedLocalRecursionCertificates
public import Foundation.FirstOrder.SetTheory.InternalSetSubstitutionHF

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A requested pair domain consists of HF formula nodes and native
natural depths, and contains every actual child/depth read. It need not
be a product: quantifiers may increase the second coordinate. -/
def IsInternalSetSubstDependencyDomain (D : V) : Prop :=
  D ⊆ (cumulativeHierarchy (ω : V) ×ˢ (ω : V)) ∧
    ∀ p k, ⟨p,k⟩ₖ ∈ D → ∀ q l, internalSetSubstRead q l p k → ⟨q,l⟩ₖ ∈ D

instance IsInternalSetSubstDependencyDomain.definable :
    ℒₛₑₜ-predicate[V] (IsInternalSetSubstDependencyDomain : V → Prop) := by
  unfold IsInternalSetSubstDependencyDomain
  definability

omit [V ⊧ₘ* 𝗭𝗙] in
theorem IsInternalSetSubstDependencyDomain.empty :
    IsInternalSetSubstDependencyDomain (∅ : V) := by
  constructor
  · intro x hx
    exact (not_mem_empty hx).elim
  · intro p k hpk
    exact (not_mem_empty hpk).elim

omit [V ⊧ₘ* 𝗭𝗙] in
theorem IsInternalSetSubstDependencyDomain.union {D E : V}
    (hD : IsInternalSetSubstDependencyDomain D)
    (hE : IsInternalSetSubstDependencyDomain E) :
    IsInternalSetSubstDependencyDomain (D ∪ E) := by
  constructor
  · intro x hx
    rcases mem_union_iff.mp hx with hx | hx
    · exact hD.1 x hx
    · exact hE.1 x hx
  · intro p k hpk q l hRead
    rcases mem_union_iff.mp hpk with hpk | hpk
    · exact mem_union_iff.mpr (Or.inl (hD.2 p k hpk q l hRead))
    · exact mem_union_iff.mpr (Or.inr (hE.2 p k hpk q l hRead))

omit [V ⊧ₘ* 𝗭𝗙] in
theorem IsInternalSetSubstDependencyDomain.insert {D p k : V}
    (hD : IsInternalSetSubstDependencyDomain D)
    (hp : p ∈ cumulativeHierarchy (ω : V)) (hk : k ∈ (ω : V))
    (hReads : ∀ q l, internalSetSubstRead q l p k → ⟨q,l⟩ₖ ∈ D) :
    IsInternalSetSubstDependencyDomain (insert ⟨p,k⟩ₖ D) := by
  constructor
  · intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact kpair_mem_iff.mpr ⟨hp,hk⟩
    · exact hD.1 x hx
  · intro q l hql u v hRead
    rcases mem_insert.mp hql with hEq | hql
    · obtain ⟨rfl,rfl⟩ := kpair_inj hEq
      exact mem_insert.mpr (Or.inr (hReads u v hRead))
    · exact mem_insert.mpr (Or.inr (hD.2 q l hql u v hRead))

/-- Every requested native finite computation has an HF dependency-closed
pair domain. Native rank induction combines only the one or two actual
child domains. No uniform depth table, external enumeration, or choice
of a family of certificates is used. -/
theorem exists_hf_internalSetSubstDependencyDomain {p k : V}
    (hp : p ∈ cumulativeHierarchy (ω : V)) (hk : k ∈ (ω : V)) :
    ∃ D ∈ cumulativeHierarchy (ω : V),
      IsInternalSetSubstDependencyDomain D ∧ ⟨p,k⟩ₖ ∈ D := by
  have hAll : ∀ p : V, True → p ∈ cumulativeHierarchy (ω : V) →
      ∀ k ∈ (ω : V), ∃ D ∈ cumulativeHierarchy (ω : V),
        IsInternalSetSubstDependencyDomain D ∧ ⟨p,k⟩ₖ ∈ D := by
    apply classRelation_induction (fun _ : V ↦ True) rankPrecedes
      rankTrueClass_definable rankPrecedes.definable rankPrecedes_isWellFoundedClassRelation
      (fun p ↦ p ∈ cumulativeHierarchy (ω : V) → ∀ k ∈ (ω : V),
        ∃ D ∈ cumulativeHierarchy (ω : V),
          IsInternalSetSubstDependencyDomain D ∧ ⟨p,k⟩ₖ ∈ D) (by definability)
    intro p _ ih hp k hk
    have hRoot : ⟨p,k⟩ₖ ∈ cumulativeHierarchy (ω : V) :=
      isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy hp
        (mem_cumulativeHierarchy_omega_of_mem_omega hk)
    have hAdjoin (D : V) (hD : D ∈ cumulativeHierarchy (ω : V))
        (hDom : IsInternalSetSubstDependencyDomain D)
        (hReads : ∀ q l, internalSetSubstRead q l p k → ⟨q,l⟩ₖ ∈ D) :
        ∃ E ∈ cumulativeHierarchy (ω : V),
          IsInternalSetSubstDependencyDomain E ∧ ⟨p,k⟩ₖ ∈ E :=
      ⟨insert ⟨p,k⟩ₖ D,isLimitOrdinal_omega.insert_mem_cumulativeHierarchy hRoot hD,
        hDom.insert hp hk hReads,mem_insert.mpr (Or.inl rfl)⟩
    have hChild (q l : V) (hRead : internalSetSubstRead q l p k) :
        ∃ D ∈ cumulativeHierarchy (ω : V),
          IsInternalSetSubstDependencyDomain D ∧ ⟨q,l⟩ₖ ∈ D := by
      have hRank := internalSetSubstRead_rank_lt_of_hf hp hRead
      have hq : q ∈ cumulativeHierarchy (ω : V) :=
        (mem_cumulativeHierarchy_iff_rank_lt IsOrdinal.ω).mpr
          (IsOrdinal.ω.transitive _ (rank_mem_omega_of_mem_cumulativeHierarchy_omega hp) _ hRank)
      have hl : l ∈ (ω : V) := by
        rcases hRead with ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩
        · exact hk
        · exact ω_succ_closed hk
      exact ih q trivial hRank hq l hl
    classical
    by_cases hBinary : kpair.π₁ p = (4 : V) ∨ kpair.π₁ p = (5 : V)
    · obtain ⟨D,hD,hDom,hLeft⟩ := hChild _ k (Or.inl ⟨hBinary,Or.inl rfl,rfl⟩)
      obtain ⟨E,hE,hEom,hRight⟩ := hChild _ k (Or.inl ⟨hBinary,Or.inr rfl,rfl⟩)
      apply hAdjoin (D ∪ E) (isLimitOrdinal_omega.union_mem_cumulativeHierarchy hD hE)
        (hDom.union hEom)
      intro q l hRead
      rcases hRead with ⟨_,hTarget,rfl⟩ | ⟨hTag,_,_⟩
      · rcases hTarget with rfl | rfl
        · exact mem_union_iff.mpr (Or.inl hLeft)
        · exact mem_union_iff.mpr (Or.inr hRight)
      · rcases hBinary with h4 | h5 <;> rcases hTag with h6 | h7 <;>
          simp_all
    · by_cases hUnary : kpair.π₁ p = (6 : V) ∨ kpair.π₁ p = (7 : V)
      · obtain ⟨D,hD,hDom,hChildMem⟩ := hChild _ (succ k) (Or.inr ⟨hUnary,rfl,rfl⟩)
        apply hAdjoin D hD hDom
        intro q l hRead
        rcases hRead with ⟨hTag,_,_⟩ | ⟨_,rfl,rfl⟩
        · exact (hBinary hTag).elim
        · exact hChildMem
      · apply hAdjoin ∅ isLimitOrdinal_omega.empty_mem_cumulativeHierarchy
          IsInternalSetSubstDependencyDomain.empty
        intro q l hRead
        rcases hRead with ⟨hTag,_,_⟩ | ⟨hTag,_,_⟩
        · exact (hBinary hTag).elim
        · exact (hUnary hTag).elim
  exact hAll p trivial hp k hk

/-- A concrete sparse substitution certificate. Stored nodes are HF and
stored depths are native-natural; the recurrence verifier itself does not
claim syntactic membership-boundedness. -/
def IsInternalSetSubstSparseGraph (s h : V) : Prop :=
  IsIndexedLocalRecursionGraph internalSetSubstRead (internalSetSubstStepAt s) h ∧
    domain h ⊆ cumulativeHierarchy (ω : V) ∧
      ∀ p ∈ domain h, domain (h ‘ p) ⊆ (ω : V)

instance IsInternalSetSubstSparseGraph.definable (s : V) :
    ℒₛₑₜ-predicate[V] (IsInternalSetSubstSparseGraph s) := by
  letI : ℒₛₑₜ-function₃[V] (internalSetSubstStepAt s) :=
    Language.DefinableFunction₄.comp (F := internalSetSubstStepAt)
      (Language.DefinableFunction.const s) (Language.DefinableFunction.projection 0)
      (Language.DefinableFunction.projection 1) (Language.DefinableFunction.projection 2)
  unfold IsInternalSetSubstSparseGraph
  definability

private theorem packed_reference_definable (s : V) :
    ℒₛₑₜ-function₂[V] (fun p k : V ↦ internalSetSubstPackedAt s k p) :=
  Language.DefinableFunction₃.comp (F := internalSetSubstPackedAt)
    (Language.DefinableFunction.const s) (Language.DefinableFunction.projection 1)
    (Language.DefinableFunction.projection 0)

theorem IsInternalSetSubstSparseGraph.value_eq {s h p k : V}
    (hh : IsInternalSetSubstSparseGraph s h)
    (hp : p ∈ domain h) (hk : k ∈ domain (h ‘ p)) :
    (h ‘ p) ‘ k = internalSetSubstPackedAt s k p := by
  apply hh.1.value_eq (fun p k ↦ internalSetSubstPackedAt s k p)
    (packed_reference_definable s) ?_ ?_ hp hk
  · intro p hp k _hk q l hRead
    exact internalSetSubstRead_rank_lt_of_hf (hh.2.1 p hp) hRead
  · intro p hp k hk hAgree
    exact internalSetSubstPackedAt_eq_of_read_agreement
      (hh.2.1 p hp) (hh.2.2 p hp k hk) hAgree

theorem IsInternalSetSubstSparseGraph.row_pair_eq {s h p k r y : V}
    (hh : IsInternalSetSubstSparseGraph s h)
    (hpr : ⟨p,r⟩ₖ ∈ h) (hky : ⟨k,y⟩ₖ ∈ r) :
    y = internalSetSubstPackedAt s k p := by
  have hp := mem_domain_of_kpair_mem hpr
  have hr : h ‘ p = r := value_eq_of_kpair_mem hh.1.1.mem_function hpr
  have hky' : ⟨k,y⟩ₖ ∈ h ‘ p := hr.symm ▸ hky
  exact (value_eq_of_kpair_mem (hh.1.2 p hp).1.mem_function hky').symm.trans
    (hh.value_eq hp (mem_domain_of_kpair_mem hky'))

theorem exists_hf_internalSetSubstSparseGraph {s p k : V}
    (hs : s ∈ cumulativeHierarchy (ω : V))
    (hp : p ∈ cumulativeHierarchy (ω : V)) (hk : k ∈ (ω : V)) :
    ∃ h ∈ cumulativeHierarchy (ω : V), IsInternalSetSubstSparseGraph s h ∧
      ∃ r, ⟨p,r⟩ₖ ∈ h ∧ ⟨k,internalSetSubstPackedAt s k p⟩ₖ ∈ r := by
  obtain ⟨D,hD,hDom,hpk⟩ := exists_hf_internalSetSubstDependencyDomain hp hk
  let G := fun p k : V ↦ internalSetSubstPackedAt s k p
  have hG := packed_reference_definable s
  let h := indexedLocalRecursionRestriction G hG D
  have hParts {q l : V} (hql : ⟨q,l⟩ₖ ∈ D) :
      q ∈ cumulativeHierarchy (ω : V) ∧ l ∈ (ω : V) :=
    kpair_mem_iff.mp (hDom.1 _ hql)
  have hGraph : IsIndexedLocalRecursionGraph internalSetSubstRead (internalSetSubstStepAt s) h :=
    indexedLocalRecursionRestriction_isGraph _ _ G hG D hDom.2 (by
      intro q l hql h hAgree
      exact internalSetSubstPackedAt_eq_of_read_agreement (hParts hql).1 (hParts hql).2 hAgree)
  refine ⟨h,indexedLocalRecursionRestriction_mem_cumulativeHierarchy_omega G hG hD
    (fun q l hql ↦ internalSetSubstPackedAt_mem_cumulativeHierarchy_omega
      hs (hParts hql).1 (hParts hql).2),⟨hGraph,?_,?_⟩,
    indexedLocalRecursionRestriction_pair G hG hpk⟩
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

/-- Exact HF certificate presentation of each requested output. This is
semantic sparse certification, not yet the full literal bounded checker. -/
theorem internalSetSubstPackedAt_eq_iff_hf_sparse_certificate {s p k : V}
    (hs : s ∈ cumulativeHierarchy (ω : V))
    (hp : p ∈ cumulativeHierarchy (ω : V)) (hk : k ∈ (ω : V)) (y : V) :
    y = internalSetSubstPackedAt s k p ↔
      ∃ h ∈ cumulativeHierarchy (ω : V), IsInternalSetSubstSparseGraph s h ∧
        ∃ r, ⟨p,r⟩ₖ ∈ h ∧ ⟨k,y⟩ₖ ∈ r := by
  constructor
  · rintro rfl
    exact exists_hf_internalSetSubstSparseGraph hs hp hk
  · rintro ⟨h,_hHF,hh,r,hpr,hky⟩
    exact hh.row_pair_eq hpr hky

end LO.FirstOrder.SetTheory

