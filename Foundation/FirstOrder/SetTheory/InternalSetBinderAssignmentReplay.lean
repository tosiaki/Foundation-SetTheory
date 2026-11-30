module

public import Foundation.FirstOrder.SetTheory.ConstructibleNativeOneQuantifierReflectionSentence
public import Foundation.FirstOrder.SetTheory.InternalSetSatisfactionReplay

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- Conditions on the old tuple and its extension. In particular the new
value is not required to be in the range of the old assignment. -/
def nativeBinderAssignmentGuard : Semisentence ℒₛₑₜ 4 :=
  f“n v w q. n ∈ !isω ∧ v ∈ !function.dfn (!range.dfn v) n ∧ !internalSetIntrinsicPrepend.dfn q w v”

/-- One extension works for *all* free assignments and terms. This is
why crossing a constructibility-guarded binder need not change the free
environment or assume a previously fixed carrier contains its witness. -/
def nativeBinderAssignmentLaws : Semisentence ℒₛₑₜ 4 :=
  f“n v w q. q ∈ !function.dfn (!range.dfn q) (!succ.dfn n) ∧
    !value.dfn q (!isEmpty) = w ∧
    (∀ i ∈ n, !value.dfn q (!succ.dfn i) = !value.dfn v i) ∧
    ∀ X ε t, !IsInternalSetTerm.dfn X n t →
      !internalSetTermValue.dfn ε q (!internalSetTermShift.dfn t) = !internalSetTermValue.dfn ε v t”

theorem zf_proves_nativeBinderAssignment :
    𝗭𝗙 ⊢ ∀⁰* (nativeBinderAssignmentGuard ➝ nativeBinderAssignmentLaws) := by
  apply provable_of_models.{0} 𝗭𝗙
  intro M _ _ _
  letI : M ⊧ₘ* 𝗭 := models_of_subtheory (inferInstanceAs (M ⊧ₘ* 𝗭𝗙))
  simp only [models_iff,Semiformula.eval_allClosure]
  intro e
  simp [nativeBinderAssignmentGuard,nativeBinderAssignmentLaws,isEmpty_iff_eq_empty]
  intro hn hv hq
  let A := insert (e 2) (range (e 1))
  have ht : IsInternalAssignment A (e 0) (e 1) :=
    ⟨hn,mem_function_of_mem_function_of_subset hv (fun _ h ↦ mem_insert.mpr (.inr h))⟩
  have hw : e 2 ∈ A := mem_insert.mpr (.inl rfl)
  rw [hq,internalSetIntrinsicPrepend_eq ht hw]
  exact ⟨mem_function_range_of_mem_function (ht.prepend hw).2,
    by simpa only [zero_def] using assignmentPrepend_zero ht hw,
    fun _ hi ↦ assignmentPrepend_succ ht hw hi,fun _ _ _ h ↦ internalSetTermValue_shift h ht hw⟩

/-- The extension need not be available as an input to the proof: for
every new witness the same tuple realizes every old term and the new head. -/
def nativeBinderAssignmentExists : Semisentence ℒₛₑₜ 3 :=
  f“n v w. n ∈ !isω → v ∈ !function.dfn (!range.dfn v) n →
    ∃ q, !nativeBinderAssignmentGuard n v w q ∧ !nativeBinderAssignmentLaws n v w q”

theorem zf_proves_nativeBinderAssignmentExists : 𝗭𝗙 ⊢ ∀⁰* nativeBinderAssignmentExists := by
  apply provable_of_models.{0} 𝗭𝗙
  intro M _ _ _
  letI : M ⊧ₘ* 𝗭 := models_of_subtheory (inferInstanceAs (M ⊧ₘ* 𝗭𝗙))
  have hl := models_of_provable (inferInstanceAs (M ⊧ₘ* 𝗭𝗙)) zf_proves_nativeBinderAssignment
  simp only [models_iff,Semiformula.eval_allClosure] at hl ⊢
  intro e
  let q := internalSetIntrinsicPrepend (e 2) (e 1)
  simp [nativeBinderAssignmentExists]
  intro hn hv
  have hg : M ⊧/![e 0,e 1,e 2,q] nativeBinderAssignmentGuard := by
    simp [nativeBinderAssignmentGuard,hn,hv,q]
  refine ⟨q,?_,?_⟩
  · exact hg
  · have hh := hl ![e 0,e 1,e 2,q]
    simp at hh
    exact hh hg

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A proof transformation at arbitrary native open terms, keeping the
entire side context. The new variable and all older free labels may be
nonstandard. Only the arity of the rule, not that of the tuple v, is four. -/
theorem nativeZFReplay_binderAssignment {Γ b : V}
    (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ (4 : V))
    (hg : InternalSetTaitProvable (internalSetZFAxioms : V)
      (insert (nativeRuleInstance b nativeBinderAssignmentGuard) Γ)) :
    InternalSetTaitProvable (internalSetZFAxioms : V)
      (insert (nativeRuleInstance b nativeBinderAssignmentLaws) Γ) := by
  have hΓ : IsInternalSetSequent Γ := hg.sequent.subset (by intro x hx; simp [hx])
  have h := nativeZFRule_replay _ zf_proves_nativeBinderAssignment hΓ hb
  rw [nativeRuleInstance_imp] at h
  exact h.modusPonens_context hg

end LO.FirstOrder.SetTheory
