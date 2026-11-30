module

public import Foundation.FirstOrder.SetTheory.InternalSetTaitRelativizedQuantifiers
public import Foundation.FirstOrder.SetTheory.InternalSetFiniteFreeActions
public import Foundation.FirstOrder.SetTheory.InternalSetUnivClosure

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Expose the k bound variables as the first k free variables in the same
order. We use this only on bodies with no existing free variables. -/
noncomputable def internalSetOpenBinders (k p : V) : V :=
  internalSetSubst ω 0 (internalSetFiniteFreeIdentityMap k) internalSetFreeIdentityMap p

instance internalSetOpenBinders.definable : ℒₛₑₜ-function₂[V] internalSetOpenBinders := by
  unfold internalSetOpenBinders internalSetFiniteFreeIdentityMap
  definability

private theorem openMapTyped {k : V} (hk : k ∈ (ω : V)) :
    internalSetFiniteFreeIdentityMap k ∈ internalSetTerms (ω : V) 0 ^ k :=
  internalSetFiniteFreeIdentityMap_mem_function zero_mem_ω (fun i hi ↦ IsOrdinal.ω.transitive k hk i hi)

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem emptyMapTyped (X n : V) : (∅ : V) ∈ internalSetTerms X n ^ (0 : V) :=
  (IsInternalAssignment.empty _).2

theorem internalSetOpenBinders_zero {p : V} (hp : IsInternalSetSentence p) :
    internalSetOpenBinders 0 p = p := by
  apply internalSetSubst_eq_self hp
  exact ⟨zero_mem_ω,openMapTyped zero_mem_ω,internalSetFreeIdentityMap_mem_function,
    empty_subset _,fun _ hi ↦ (not_mem_empty hi).elim,fun _ hi ↦ (not_mem_empty hi).elim⟩

/-- Simultaneously exposing all the binders of the native closure body
recovers the actual open matrix, even at a nonstandard finite arity. -/
theorem internalSetOpenBinders_freeClosureBody {k p : V}
    (hk : k ∈ (ω : V)) (hp : IsInternalSetFormula k (0 : V) p) :
    internalSetOpenBinders k (internalSetFreeClosureBody p k) = p := by
  have hkw : k ⊆ (ω : V) := fun x hx ↦ IsOrdinal.ω.transitive k hk x hx
  have hComp : InternalSetSubstMapsComposeOn k 0 ∅ k ∅ (internalSetFreeClosureMap k) k
      ω 0 (internalSetFiniteFreeIdentityMap k) internalSetFreeIdentityMap ω
      0 ∅ internalSetFreeIdentityMap ω := by
    refine ⟨hk,zero_mem_ω,zero_mem_ω,emptyMapTyped _ _,internalSetFreeClosureMap_mem_function hk,
      openMapTyped hk,internalSetFreeIdentityMap_mem_function,emptyMapTyped _ _,
      internalSetFreeIdentityMap_mem_function,subset_refl _,empty_subset _,hkw,
      fun _ hi ↦ (not_mem_empty hi).elim,?_⟩
    intro x hx
    rw [internalSetFreeClosureMap_value hx,internalSetTermSubst_bvar,
      internalSetFiniteFreeIdentityMap_value hx,internalSetFreeIdentityMap_value (hkw x hx)]
  exact (internalSetSubst_comp hp hComp).trans (internalSetSubst_eq_self hp
    ⟨zero_mem_ω,emptyMapTyped _ _,internalSetFreeIdentityMap_mem_function,hkw,
      fun _ hi ↦ (not_mem_empty hi).elim,fun x hx ↦ internalSetFreeIdentityMap_value (hkw x hx)⟩)

/-- The binder nested under the existing opening is exposed as fresh name
zero; every previously exposed binder gets its successor as a free name. -/
theorem internalSetSyntacticFree_openBindersBody {k p : V} (hk : k ∈ (ω : V)) (hp : IsInternalSetFormula ∅ (succ k) p) :
    internalSetSyntacticFree (internalSetSubstAt ω 0 (internalSetFiniteFreeIdentityMap k)
      internalSetFreeIdentityMap (1 : V) p) = internalSetOpenBinders (succ k) p := by
  rw [internalSetSyntacticFree_substBody (hp.mono_free (empty_subset _)) (openMapTyped hk)
    internalSetFreeIdentityMap_mem_function]
  apply internalSetSubst_eq_of_agree hp zero_mem_ω zero_mem_ω
    (internalSetOpenedBoundMap_mem_function hk (openMapTyped hk)) (openMapTyped (ω_succ_closed hk))
    (internalSetOpenedFreeMap_mem_function internalSetFreeIdentityMap_mem_function)
    internalSetFreeIdentityMap_mem_function (empty_subset _) (empty_subset _) _ (fun _ hi ↦ (not_mem_empty hi).elim)
  intro i hi
  rw [internalSetFiniteFreeIdentityMap_value hi]
  rcases internalAssignmentIndex_cases hk hi with rfl | ⟨j,hj,rfl⟩
  · exact internalSetOpenedBoundMap_zero hk (openMapTyped hk)
  · rw [internalSetOpenedBoundMap_succ hk (openMapTyped hk) hj,internalSetFiniteFreeIdentityMap_value hj,
      internalSetTermFreeShift_fvar (IsOrdinal.ω.transitive k hk j hj)]

theorem internalSetOpenBinders_all (k p : V) :
    internalSetOpenBinders k (internalSetAll p) =
      internalSetAll (internalSetSubstAt ω 0 (internalSetFiniteFreeIdentityMap k)
        internalSetFreeIdentityMap (1 : V) p) :=
  internalSetSubstAt_all zero_mem_ω

theorem IsInternalSetFormula.openBindersBody {k p : V} (hp : IsInternalSetFormula ∅ (succ k) p)
    (hk : k ∈ (ω : V)) : IsInternalSetFormula (ω : V) 1 (internalSetSubstAt ω 0
      (internalSetFiniteFreeIdentityMap k) internalSetFreeIdentityMap (1 : V) p) := by
  have hOld := isInternalSetFormula_all_iff.mpr ⟨hk,hp.mono_free (empty_subset (ω : V))⟩
  have hNew := hOld.subst zero_mem_ω (openMapTyped hk) internalSetFreeIdentityMap_mem_function
  change IsInternalSetFormula (ω : V) 0 (internalSetOpenBinders k (internalSetAll p)) at hNew
  rw [internalSetOpenBinders_all] at hNew
  exact (isInternalSetFormula_all_iff.mp hNew).2

private theorem openAll_intro {T G k p : V} (hG : IsInternalSetFormula (∅ : V) (1 : V) G)
    (hk : k ∈ (ω : V)) (hp : IsInternalSetFormula ∅ (succ k) p)
    (h : InternalSetTaitProvable T (insert (internalSetRelativize G (internalSetOpenBinders (succ k) p))
      (internalSetGuardPrefix G (succ k)))) :
    InternalSetTaitProvable T (insert (internalSetRelativize G (internalSetOpenBinders k (internalSetAll p)))
      (internalSetGuardPrefix G k)) := by
  let b := internalSetFiniteFreeIdentityMap k
  let f := (internalSetFreeIdentityMap : V)
  let q := internalSetSubstAt (ω : V) 0 b f (1 : V) p
  have hq : IsInternalSetFormula (ω : V) 1 q := hp.openBindersBody hk
  rw [internalSetOpenBinders_all,internalSetRelativize_all]
  apply InternalSetTaitProvable.guarded_all_intro_context hG (hq.relativize (hG.mono_free (empty_subset _)))
    (internalSetGuardPrefix_sequent hG hk)
  rw [internalSetSyntacticFree_relativize hq hG,show internalSetSyntacticFree q = _ from
    internalSetSyntacticFree_openBindersBody hk hp]
  rw [internalSetGuardPrefix_succ hG hk] at h
  have heq (a b D : V) : insert a (insert b D) = insert b (insert a D) := by ext; simp [or_left_comm]
  rwa [heq] at h

/-- Close all k guarded free variables of an exposed body. The induction
takes place in the model's own ω, rather than over externally given codes. -/
theorem internalSetTaitProvable_relativize_allClosure {T G k p : V}
    (hG : IsInternalSetFormula (∅ : V) (1 : V) G)
    (hp : IsInternalSetFormula ∅ k p)
    (h : InternalSetTaitProvable T (insert (internalSetRelativize G (internalSetOpenBinders k p))
      (internalSetGuardPrefix G k))) :
    InternalSetTaitProvable T ({internalSetRelativize G (internalSetAllClosure p k)} : V) := by
  let P := fun k : V ↦ ∀ p : V, IsInternalSetFormula (∅ : V) k p →
    InternalSetTaitProvable T (insert (internalSetRelativize G (internalSetOpenBinders k p)) (internalSetGuardPrefix G k)) →
      InternalSetTaitProvable T ({internalSetRelativize G (internalSetAllClosure p k)} : V)
  have hP : ℒₛₑₜ-predicate[V] P := by unfold P; definability
  have hh : ∀ k ∈ (ω : V), P k := by
    apply naturalNumber_induction (P := P) hP
    · intro s hs h0
      simpa only [internalSetOpenBinders_zero hs,internalSetGuardPrefix_zero,
        internalSetAllClosure_zero,insert_empty_eq] using h0
    · intro i hi ih s hs h1
      rw [internalSetAllClosure_succ_commute s hi]
      exact ih _ (isInternalSetFormula_all_iff.mpr ⟨hi,hs⟩) (openAll_intro hG hi hs h1)
  exact hh k hp.context_mem_omega p hp h

/-- To prove the relativization of any recognized native universal closure,
it is enough to prove its open matrix under guards for the parameters in
its actual free-name bound. No standardness hypothesis on that bound. -/
theorem IsInternalSetUnivClosure.provable_relativize_of_matrix {T G q p : V}
    (hq : IsInternalSetUnivClosure q p) (hG : IsInternalSetFormula (∅ : V) (1 : V) G)
    (h : ∀ k : V, IsInternalSetLeastFreeBound (0 : V) p k →
      InternalSetTaitProvable T (insert (internalSetRelativize G p) (internalSetGuardPrefix G k))) :
    InternalSetTaitProvable T ({internalSetRelativize G q} : V) := by
  obtain ⟨k,hk,rfl⟩ := hq
  apply internalSetTaitProvable_relativize_allClosure hG (hk.2.1.freeClosureBody hk.1)
  rw [internalSetOpenBinders_freeClosureBody hk.1 hk.2.1]
  exact h k hk

end LO.FirstOrder.SetTheory
