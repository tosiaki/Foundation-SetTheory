module

public import Foundation.FirstOrder.SetTheory.InternalSetNativeTupleInstantiation
public import Foundation.FirstOrder.SetTheory.InternalSetTaitRelativizedQuantifiers
public import Foundation.FirstOrder.SetTheory.InternalSetTaitContextualTransport

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Eliminate one interpreted binder. The proof that the witness is in
the interpreted domain is allowed to use the same side assumptions. -/
theorem InternalSetTaitProvable.guarded_all_elim_term {T Γ G p t : V}
    (h : InternalSetTaitProvable T (insert (internalSetRelativize G (internalSetAll p)) Γ))
    (hG : IsInternalSetFormula (∅ : V) (1 : V) G)
    (hp : IsInternalSetFormula (ω : V) (1 : V) p) (ht : IsInternalSetTerm (ω : V) 0 t)
    (htG : InternalSetTaitProvable T (insert (internalSetSyntacticSubst t G) Γ)) :
    InternalSetTaitProvable T (insert (internalSetRelativize G (internalSetSyntacticSubst t p)) Γ) := by
  rw [internalSetRelativize_all] at h
  have hG' := hG.mono_free (empty_subset (ω : V))
  have h1 := h.all_elim_context (isInternalSetFormula_or_iff.mpr ⟨hG'.neg,hp.relativize hG'⟩) ht
  have heq : internalSetSyntacticSubst t (internalSetOr (internalSetNeg G) (internalSetRelativize G p)) =
      internalSetOr (internalSetSyntacticSubst t (internalSetNeg G))
        (internalSetSyntacticSubst t (internalSetRelativize G p)) := internalSetSubstAt_or zero_mem_ω
  rw [heq,internalSetSyntacticSubst_neg t hG',internalSetSyntacticSubst_relativize hp hG ht] at h1
  exact h1.modusPonens_context htG

/-- Apply a relativized universal closure to any native tuple of terms for
which the domain guards have been proved. There is no need for a chosen
sequence of proofs: only the guard used at the current step is read. -/
theorem InternalSetTaitProvable.allClosure_elim_guarded_terms {T Γ n G p b : V}
    (h : InternalSetTaitProvable T (insert (internalSetRelativize G (internalSetAllClosure p n)) Γ))
    (hG : IsInternalSetFormula (∅ : V) (1 : V) G) (hp : IsInternalSetFormula (ω : V) n p)
    (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ n)
    (hts : ∀ i ∈ n, InternalSetTaitProvable T (insert (internalSetSyntacticSubst (b ‘ i) G) Γ)) :
    InternalSetTaitProvable T (insert (internalSetRelativize G
      (internalSetSubst (ω : V) 0 b internalSetFreeIdentityMap p)) Γ) := by
  let P := fun n : V ↦ ∀ p b : V, IsInternalSetFormula (ω : V) n p →
    b ∈ internalSetTerms (ω : V) (0 : V) ^ n →
    (∀ i ∈ n, InternalSetTaitProvable T (insert (internalSetSyntacticSubst (b ‘ i) G) Γ)) →
    InternalSetTaitProvable T (insert (internalSetRelativize G (internalSetAllClosure p n)) Γ) →
    InternalSetTaitProvable T (insert (internalSetRelativize G
      (internalSetSubst (ω : V) 0 b internalSetFreeIdentityMap p)) Γ)
  have hP : ℒₛₑₜ-predicate[V] P := by unfold P; definability
  have hh : ∀ k ∈ (ω : V), P k := by
    apply naturalNumber_induction (P := P) hP
    · intro q a hq ha _ h0
      rw [internalSetAllClosure_zero] at h0
      rw [internalSetSubst_eq_self hq (D := (ω : V))
        ⟨zero_mem_ω,ha,internalSetFreeIdentityMap_mem_function,subset_refl _,
          fun _ hi ↦ (not_mem_empty hi).elim,fun _ hi ↦ internalSetFreeIdentityMap_value hi⟩]
      exact h0
    · intro k hk ih q a hq ha hTerms h1
      letI := IsOrdinal.nat hk
      obtain ⟨t,ht,v,hv,rfl⟩ := (show IsInternalAssignment (internalSetTerms (ω : V) 0)
        (succ k) a from ⟨ω_succ_closed hk,ha⟩).exists_prepend hk
      have hHead := hTerms (0 : V) (IsOrdinal.empty_mem_iff_nonempty.mpr ⟨k,mem_succ_self k⟩)
      rw [assignmentPrepend_zero hv ht] at hHead
      have hTail (i : V) (hi : i ∈ k) := by
        letI := IsOrdinal.of_mem hi
        have hh := hTerms (succ i) (mem_succ_iff.mpr (IsOrdinal.subset_iff.mp (IsOrdinal.succ_subset_of_mem hi)))
        rw [assignmentPrepend_succ hv ht hi] at hh
        exact hh
      rw [internalSetAllClosure_succ_commute q hk] at h1
      have hAll := isInternalSetFormula_all_iff.mpr ⟨hk,hq⟩
      have h1' := ih _ v hAll hv.2 hTail h1
      let s := internalSetSubstAt (ω : V) 0 v internalSetFreeIdentityMap (1 : V) q
      have heq : internalSetSubst (ω : V) 0 v internalSetFreeIdentityMap (internalSetAll q) =
          internalSetAll s := internalSetSubstAt_all zero_mem_ω
      have hSub := hAll.subst zero_mem_ω hv.2 internalSetFreeIdentityMap_mem_function
      rw [heq] at h1' hSub
      have hElim := h1'.guarded_all_elim_term hG (isInternalSetFormula_all_iff.mp hSub).2
        (mem_internalSetTerms.mp ht) hHead
      have he : internalSetSyntacticSubst t s =
          internalSetSubst (ω : V) 0 (internalSetBoundCons k t v) internalSetFreeIdentityMap q :=
        internalSetSyntacticSubst_substBody hq hv.2 (mem_internalSetTerms.mp ht)
      rw [he] at hElim
      exact hElim
  exact hh n hp.context_mem_omega p b hp hb hts h

/-- Apply a closed interpreted axiom at a tuple of new, possibly
nonstandard parameters, retaining all guard proofs in the same context. -/
theorem IsInternalSetUnivClosure.elim_guarded_terms {T Γ G p q k b : V}
    (hq : IsInternalSetUnivClosure q p) (hk : IsInternalSetLeastFreeBound (0 : V) p k)
    (hG : IsInternalSetFormula (∅ : V) (1 : V) G) (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ k)
    (h : InternalSetTaitProvable T (insert (internalSetRelativize G q) Γ))
    (hts : ∀ i ∈ k, InternalSetTaitProvable T (insert (internalSetSyntacticSubst (b ‘ i) G) Γ)) :
    InternalSetTaitProvable T (insert (internalSetRelativize G (internalSetSubst (ω : V) 0 ∅ b p)) Γ) := by
  rw [hq.unique (show IsInternalSetUnivClosure (internalSetAllClosure (internalSetFreeClosureBody p k) k) p from ⟨k,hk,rfl⟩)] at h
  have hi := h.allClosure_elim_guarded_terms hG
    ((hk.2.1.freeClosureBody hk.1).mono_free (empty_subset _)) hb hts
  rwa [internalSetSubst_freeClosureBody_terms hk.1 hk.2.1 hb] at hi

/-- A native prefix of variable guards supplies all tuple guards when the
tuple uses only names below this prefix. Repetitions in the tuple are harmless. -/
theorem IsInternalSetUnivClosure.elim_guarded_terms_in_prefix {T G p q k b j : V}
    (hq : IsInternalSetUnivClosure q p) (hk : IsInternalSetLeastFreeBound (0 : V) p k)
    (hG : IsInternalSetFormula (∅ : V) (1 : V) G) (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ k)
    (hj : j ∈ (ω : V)) (hbj : ∀ i ∈ k, ∃ l ∈ j, b ‘ i = internalSetFvar l)
    (h : InternalSetTaitProvable T ({internalSetRelativize G q} : V)) :
    InternalSetTaitProvable T (insert (internalSetRelativize G (internalSetSubst (ω : V) 0 ∅ b p))
      (internalSetGuardPrefix G j)) := by
  have hΓ := internalSetGuardPrefix_sequent hG hj
  have hWeak := h.weaken (hΓ.insert (isInternalSetSequent_singleton_iff.mp h.sequent))
    (fun x hx ↦ mem_insert.mpr (Or.inl (mem_singleton_iff.mp hx)))
  apply hq.elim_guarded_terms hk hG hb hWeak
  intro i hi
  obtain ⟨l,hl,he⟩ := hbj i hi
  rw [he]
  have ht : IsInternalSetTerm (ω : V) 0 (internalSetFvar l) :=
    isInternalSetTerm_fvar_iff.mpr ⟨zero_mem_ω,IsOrdinal.ω.transitive j hj l hl⟩
  exact internalSetTaitProvable_closed
    (hΓ.insert ((hG.mono_free (empty_subset _)).syntacticSubst ht))
    (mem_insert.mpr (Or.inl rfl)) (mem_insert.mpr (Or.inr (internalSetGuardAt_mem_guardPrefix G hl)))

end LO.FirstOrder.SetTheory
