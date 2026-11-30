module

public import Foundation.FirstOrder.SetTheory.InternalSetQuantifierTupleRules
public import Foundation.FirstOrder.SetTheory.InternalSetUnivClosure
public import Foundation.FirstOrder.SetTheory.InternalSetSubstitutionIdentity
public import Foundation.FirstOrder.SetTheory.InternalGodelTuples

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A tuple at an arbitrary native successor arity is the prepend of its
head to its tail. The tail uses the existing successor-index graph. -/
theorem IsInternalAssignment.exists_prepend {A n b : V} (hn : n ∈ (ω : V))
    (hb : IsInternalAssignment A (succ n) b) :
    ∃ t ∈ A, ∃ v, IsInternalAssignment A n v ∧ b = assignmentPrepend A n t v := by
  letI := IsOrdinal.nat hn
  have hzero : (0 : V) ∈ succ n := IsOrdinal.empty_mem_iff_nonempty.mpr ⟨n,mem_succ_self n⟩
  have hsucc {i : V} (hi : i ∈ n) : succ i ∈ succ n := by
    letI := IsOrdinal.of_mem hi
    exact mem_succ_iff.mpr (IsOrdinal.subset_iff.mp (IsOrdinal.succ_subset_of_mem hi))
  have hread {i : V} (hi : i ∈ succ n) := range_subset_of_mem_function hb.2 _ (value_mem_range hb.2 hi)
  let v := internalGodelAssignmentTail n b
  have htail : IsInternalAssignment A n v := by
    refine ⟨hn, mem_function.intro ?_ ?_⟩
    · intro p hp
      obtain ⟨i,hi,rfl⟩ := mem_classFunctionRestriction.mp hp
      exact kpair_mem_iff.mpr ⟨hi,hread (hsucc hi)⟩
    · intro i hi
      exact ⟨b ‘ (succ i),kpair_mem_classFunctionRestriction.mpr ⟨hi,rfl⟩,fun y hy ↦
        (kpair_mem_classFunctionRestriction.mp hy).2⟩
  refine ⟨b ‘ (0 : V),hread hzero,v,htail,?_⟩
  apply function_ext hb.2 (htail.prepend (hread hzero)).2
  intro i hi y hy hiy
  have he := value_eq_of_kpair_mem hb.2 hiy
  apply pair_mem_assignmentPrepend.mpr
  refine ⟨⟨hi,hy⟩,?_⟩
  rcases internalAssignmentIndex_cases hn hi with rfl | ⟨j,hj,rfl⟩
  · exact Or.inl ⟨rfl,he.symm⟩
  · exact Or.inr ⟨j,hj,rfl,he.symm.trans (internalGodelAssignmentTail_value hj).symm⟩

/-- Universal elimination for an arbitrary native tuple. Both its arity
and its terms may be nonstandard, and unrelated side formulas are retained. -/
theorem InternalSetTaitProvable.allClosure_elim_terms {T Γ n p b : V}
    (h : InternalSetTaitProvable T (insert (internalSetAllClosure p n) Γ))
    (hp : IsInternalSetFormula (ω : V) n p)
    (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ n) :
    InternalSetTaitProvable T (insert (internalSetSubst (ω : V) 0 b internalSetFreeIdentityMap p) Γ) := by
  let P := fun n : V ↦ ∀ p b : V, IsInternalSetFormula (ω : V) n p →
    b ∈ internalSetTerms (ω : V) (0 : V) ^ n →
    InternalSetTaitProvable T (insert (internalSetAllClosure p n) Γ) →
    InternalSetTaitProvable T (insert (internalSetSubst (ω : V) 0 b internalSetFreeIdentityMap p) Γ)
  have hP : ℒₛₑₜ-predicate[V] P := by unfold P; definability
  have hh : ∀ k ∈ (ω : V), P k := by
    apply naturalNumber_induction (P := P) hP
    · intro q a hq ha h0
      rw [internalSetAllClosure_zero] at h0
      rw [internalSetSubst_eq_self hq (D := (ω : V))
        ⟨zero_mem_ω,ha,internalSetFreeIdentityMap_mem_function,subset_refl _,
          fun _ hi ↦ (not_mem_empty hi).elim,fun _ hi ↦ internalSetFreeIdentityMap_value hi⟩]
      exact h0
    · intro k hk ih q a hq ha h1
      rw [internalSetAllClosure_succ_commute q hk] at h1
      obtain ⟨t,ht,v,hv,rfl⟩ := (show IsInternalAssignment (internalSetTerms (ω : V) 0)
        (succ k) a from ⟨ω_succ_closed hk,ha⟩).exists_prepend hk
      exact (ih _ v (isInternalSetFormula_all_iff.mpr ⟨hk,hq⟩) hv.2 h1).all_elim_subst
        hq hv.2 (mem_internalSetTerms.mp ht)
  exact hh n hp.context_mem_omega p b hp hb h

/-- Closing the free variables, then instantiating the resulting bound
variables by b, is exactly the original matrix with the free action b. -/
theorem internalSetSubst_freeClosureBody_terms {k p b : V} (hk : k ∈ (ω : V))
    (hp : IsInternalSetFormula k (0 : V) p) (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ k) :
    internalSetSubst (ω : V) 0 b internalSetFreeIdentityMap (internalSetFreeClosureBody p k) =
      internalSetSubst (ω : V) 0 ∅ b p := by
  apply internalSetSubst_comp hp (D₁ := k) (D₂ := ω) (D₃ := k)
  refine ⟨hk,zero_mem_ω,zero_mem_ω,(IsInternalAssignment.empty _).2,internalSetFreeClosureMap_mem_function hk,
    hb,internalSetFreeIdentityMap_mem_function,(IsInternalAssignment.empty _).2,hb,
    subset_refl _,empty_subset _,subset_refl _,fun _ hi ↦ (not_mem_empty hi).elim,?_⟩
  intro i hi
  rw [internalSetFreeClosureMap_value hi,internalSetTermSubst_bvar]

/-- A recognized universal closure can therefore be used with any tuple
of open terms indexed by its native free-name bound. -/
theorem IsInternalSetUnivClosure.elim_terms {T Γ p q k b : V} (hq : IsInternalSetUnivClosure q p)
    (hk : IsInternalSetLeastFreeBound (0 : V) p k)
    (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ k) (h : InternalSetTaitProvable T (insert q Γ)) :
    InternalSetTaitProvable T (insert (internalSetSubst (ω : V) 0 ∅ b p) Γ) := by
  have he : q = internalSetAllClosure (internalSetFreeClosureBody p k) k := hq.unique ⟨k,hk,rfl⟩
  rw [he] at h
  exact (internalSetSubst_freeClosureBody_terms hk.1 hk.2.1 hb) ▸
    h.allClosure_elim_terms ((hk.2.1.freeClosureBody hk.1).mono_free (empty_subset _)) hb

end LO.FirstOrder.SetTheory
