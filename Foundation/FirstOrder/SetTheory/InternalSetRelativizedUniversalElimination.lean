module

public import Foundation.FirstOrder.SetTheory.InternalSetRelativizedUniversalClosure
public import Foundation.FirstOrder.SetTheory.InternalSetTaitUniversalOpening

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

private theorem openBinder_step {T G k p : V}
    (hG : IsInternalSetFormula (∅ : V) (1 : V) G)
    (hk : k ∈ (ω : V)) (hp : IsInternalSetFormula ∅ (succ k) p)
    (h : InternalSetTaitProvable T (insert (internalSetRelativize G (internalSetOpenBinders k
      (internalSetAll p))) (internalSetGuardPrefix G k))) :
    InternalSetTaitProvable T (insert (internalSetRelativize G (internalSetOpenBinders (succ k) p))
      (internalSetGuardPrefix G (succ k))) := by
  rw [internalSetOpenBinders_all,internalSetRelativize_all] at h
  have hq := hp.openBindersBody hk
  have hh := h.guarded_all_open_context hG (hq.relativize (hG.mono_free (empty_subset _)))
  rwa [internalSetSyntacticFree_relativize hq hG,internalSetSyntacticFree_openBindersBody hk hp,
    ← internalSetGuardPrefix_succ hG hk] at hh

/-- Eliminate an internally finite block of restricted universal quantifiers.
Every exposed parameter receives its own guard, in de Bruijn order. -/
theorem internalSetTaitProvable_open_relativized_allClosure {T G k p : V}
    (hG : IsInternalSetFormula (∅ : V) (1 : V) G) (hp : IsInternalSetFormula ∅ k p)
    (h : InternalSetTaitProvable T ({internalSetRelativize G (internalSetAllClosure p k)} : V)) :
    InternalSetTaitProvable T (insert (internalSetRelativize G (internalSetOpenBinders k p))
      (internalSetGuardPrefix G k)) := by
  let P := fun k : V ↦ ∀ p : V, IsInternalSetFormula (∅ : V) k p →
    InternalSetTaitProvable T ({internalSetRelativize G (internalSetAllClosure p k)} : V) →
      InternalSetTaitProvable T (insert (internalSetRelativize G (internalSetOpenBinders k p))
        (internalSetGuardPrefix G k))
  have hP : ℒₛₑₜ-predicate[V] P := by unfold P; definability
  have hh : ∀ i ∈ (ω : V), P i := by
    apply naturalNumber_induction (P := P) hP
    · intro s hs h0
      simpa only [internalSetOpenBinders_zero hs,internalSetGuardPrefix_zero,
        internalSetAllClosure_zero,insert_empty_eq] using h0
    · intro i hi ih s hs h1
      rw [internalSetAllClosure_succ_commute s hi] at h1
      exact openBinder_step hG hi hs (ih _ (isInternalSetFormula_all_iff.mpr ⟨hi,hs⟩) h1)
  exact hh k hp.context_mem_omega p hp h

/-- An exact proof-theoretic equivalence at the native least free-name bound.
Neither the number of parameters nor the matrix is assumed standard. -/
theorem IsInternalSetUnivClosure.provable_relativize_iff_matrix {T G q p k : V}
    (hq : IsInternalSetUnivClosure q p) (hk : IsInternalSetLeastFreeBound (0 : V) p k)
    (hG : IsInternalSetFormula (∅ : V) (1 : V) G) :
    InternalSetTaitProvable T ({internalSetRelativize G q} : V) ↔
      InternalSetTaitProvable T (insert (internalSetRelativize G p) (internalSetGuardPrefix G k)) := by
  obtain ⟨j,hj,rfl⟩ := hq
  obtain rfl := hj.unique hk
  have hb := hk.2.1.freeClosureBody hk.1
  simpa only [internalSetOpenBinders_freeClosureBody hk.1 hk.2.1] using
    (show InternalSetTaitProvable T ({internalSetRelativize G
        (internalSetAllClosure (internalSetFreeClosureBody p j) j)} : V) ↔ _ from
      ⟨internalSetTaitProvable_open_relativized_allClosure hG hb,
        internalSetTaitProvable_relativize_allClosure hG hb⟩)

end LO.FirstOrder.SetTheory
