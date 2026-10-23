module

public import Foundation.FirstOrder.SetTheory.InternalSetNameRelations
public import Foundation.FirstOrder.SetTheory.InternalSetTaitPropositionalClosure

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A native formula follows from a native family of unary names. All
term assignments, contexts, and parameter indices are native sets; there
is no external enumeration of the possibly nonstandard parameter set.
The negative name instances are already members of the supplied context.
This is a relation of actual derivability, not a truth predicate. -/
def InternalSetNamedConsequences (T n a p : V) : Prop :=
  ∀ b Γ, b ∈ internalSetTerms (ω : V) (0 : V) ^ n →
    IsInternalSetSequent Γ →
    (∀ i ∈ n, internalSetNeg (internalSetSyntacticSubst (b ‘ i) (a ‘ i)) ∈ Γ) →
      InternalSetTaitProvable T
        (insert (internalSetSubst (ω : V) (0 : V) b internalSetFreeIdentityMap p) Γ)

instance InternalSetNamedConsequences.definable :
    ℒₛₑₜ-relation₄[V] InternalSetNamedConsequences := by
  unfold InternalSetNamedConsequences
  definability

theorem InternalSetNamedConsequences.mono {T U n a p : V}
    (h : InternalSetNamedConsequences T n a p) (hTU : T ⊆ U) :
    InternalSetNamedConsequences U n a p := by
  intro b Γ hb hΓ hNames
  exact (h b Γ hb hΓ hNames).mono hTU

/-- Truth is derived by the native verum rule, independently of the
number or grammaticality of the unused name guards. -/
theorem InternalSetNamedConsequences.verum (T n a : V) :
    InternalSetNamedConsequences T n a internalSetVerum := by
  intro b Γ _hb hΓ _hNames
  rw [internalSetSubst,internalSetSubstAt_verum zero_mem_ω]
  exact internalSetTaitProvable_verum
    (hΓ.insert (isInternalSetFormula_verum_iff.mpr zero_mem_ω)) (by simp)

/-- Conjunction retains the same arbitrary native parameter assignment
and side context in its two actual premise derivations. -/
theorem InternalSetNamedConsequences.and {T n a p q : V}
    (hp : InternalSetNamedConsequences T n a p)
    (hq : InternalSetNamedConsequences T n a q) :
    InternalSetNamedConsequences T n a (internalSetAnd p q) := by
  intro b Γ hb hΓ hNames
  rw [internalSetSubst,internalSetSubstAt_and zero_mem_ω]
  exact (hp b Γ hb hΓ hNames).and_intro_context (hq b Γ hb hΓ hNames)

theorem InternalSetNamedConsequences.or_left {T n a p q : V}
    (hp : InternalSetNamedConsequences T n a p)
    (hq : IsInternalSetFormula (∅ : V) n q) :
    InternalSetNamedConsequences T n a (internalSetOr p q) := by
  intro b Γ hb hΓ hNames
  rw [internalSetSubst,internalSetSubstAt_or zero_mem_ω]
  exact (hp b Γ hb hΓ hNames).or_intro_left_context
    ((hq.mono_free (empty_subset (ω : V))).subst zero_mem_ω hb
      internalSetFreeIdentityMap_mem_function)

theorem InternalSetNamedConsequences.or_right {T n a p q : V}
    (hq : InternalSetNamedConsequences T n a q)
    (hp : IsInternalSetFormula (∅ : V) n p) :
    InternalSetNamedConsequences T n a (internalSetOr p q) := by
  intro b Γ hb hΓ hNames
  rw [internalSetSubst,internalSetSubstAt_or zero_mem_ω]
  exact (hq b Γ hb hΓ hNames).or_intro_right_context
    ((hp.mono_free (empty_subset (ω : V))).subst zero_mem_ω hb
      internalSetFreeIdentityMap_mem_function)

/-- Import a genuine signed positive atomic diagram. Its two guards
are absorbed into the context by weakening, not by backwards inference
of grammar or by a semantic claim about the names. -/
theorem InternalSetNamedConsequences.rel {T n a r i j : V}
    (hi : i ∈ n) (hj : j ∈ n)
    (h : InternalSetNameRel T r (a ‘ i) (a ‘ j)) :
    InternalSetNamedConsequences T n a
      (internalSetRel r (internalSetBvar i) (internalSetBvar j)) := by
  intro b Γ hb hΓ hNames
  have hsi := mem_internalSetTerms.mp
    (range_subset_of_mem_function hb _ (value_mem_range hb hi))
  have hsj := mem_internalSetTerms.mp
    (range_subset_of_mem_function hb _ (value_mem_range hb hj))
  have hAtom := h (b ‘ i) (b ‘ j) hsi hsj
  rw [internalSetSubst,internalSetSubstAt_rel zero_mem_ω,
    internalSetSubstBoundAt_zero,internalSetTermSubst_bvar,internalSetTermSubst_bvar]
  apply hAtom.weaken (hΓ.insert (hAtom.sequent.2 _ (by simp)))
  intro z hz
  rcases mem_insert.mp hz with rfl | hz
  · exact mem_insert.mpr (Or.inr (hNames i hi))
  rcases mem_insert.mp hz with rfl | hz
  · exact mem_insert.mpr (Or.inr (hNames j hj))
  · exact mem_insert.mpr (Or.inl (mem_singleton_iff.mp hz))

/-- Negative diagrams produce the literal native negative atom, not a
host negation of provability. Native bound indices may be nonstandard. -/
theorem InternalSetNamedConsequences.nrel {T n a r i j : V}
    (hi : i ∈ n) (hj : j ∈ n)
    (h : InternalSetNameNRel T r (a ‘ i) (a ‘ j)) :
    InternalSetNamedConsequences T n a
      (internalSetNRel r (internalSetBvar i) (internalSetBvar j)) := by
  intro b Γ hb hΓ hNames
  have hsi := mem_internalSetTerms.mp
    (range_subset_of_mem_function hb _ (value_mem_range hb hi))
  have hsj := mem_internalSetTerms.mp
    (range_subset_of_mem_function hb _ (value_mem_range hb hj))
  have hAtom := h (b ‘ i) (b ‘ j) hsi hsj
  rw [internalSetSubst,internalSetSubstAt_nrel zero_mem_ω,
    internalSetSubstBoundAt_zero,internalSetTermSubst_bvar,internalSetTermSubst_bvar]
  apply hAtom.weaken (hΓ.insert (hAtom.sequent.2 _ (by simp)))
  intro z hz
  rcases mem_insert.mp hz with rfl | hz
  · exact mem_insert.mpr (Or.inr (hNames i hi))
  rcases mem_insert.mp hz with rfl | hz
  · exact mem_insert.mpr (Or.inr (hNames j hj))
  · exact mem_insert.mpr (Or.inl (mem_singleton_iff.mp hz))

end LO.FirstOrder.SetTheory
