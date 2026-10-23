module

public import Foundation.FirstOrder.SetTheory.InternalSetNamedConsequences
public import Foundation.FirstOrder.SetTheory.InternalSetFiniteWitnessBounds

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Discharge an internally finite family of side formulas by actual
native cuts. Induction is over a definable native predicate, not over an
external enumeration or a choice of proofs for the family. -/
theorem InternalSetTaitProvable.discharge_finite_context {T Γ Δ : V}
    (h : InternalSetTaitProvable T (Γ ∪ Δ)) (hΔ : IsFinite Δ)
    (hNeg : ∀ p ∈ Δ, InternalSetTaitProvable T (insert (internalSetNeg p) Γ)) :
    InternalSetTaitProvable T Γ := by
  have hAll := finiteSet_induction
    (P := fun Δ : V ↦ InternalSetTaitProvable T (Γ ∪ Δ) →
      (∀ p ∈ Δ, InternalSetTaitProvable T (insert (internalSetNeg p) Γ)) →
      InternalSetTaitProvable T Γ) (by definability) ?_ ?_ hΔ
  · exact hAll h hNeg
  · intro h _
    simpa only [union_empty] using h
  · intro p S ih h hNeg
    have hΓS : IsInternalSetSequent (Γ ∪ S) := h.sequent.subset (by
      intro q hq
      rcases mem_union_iff.mp hq with hq | hq
      · exact mem_union_iff.mpr (.inl hq)
      · exact mem_union_iff.mpr (.inr (mem_insert.mpr (.inr hq))))
    have hp : IsInternalSetOpenFormula p := h.sequent.2 p
      (mem_union_iff.mpr (.inr (by simp)))
    have hP : InternalSetTaitProvable T (insert p (Γ ∪ S)) := by
      have he : Γ ∪ insert p S = insert p (Γ ∪ S) := by
        ext q
        simp [or_left_comm]
      exact he ▸ h
    have hN := (hNeg p (by simp)).weaken (hΓS.insert hp.neg) (by
      intro q hq
      rcases mem_insert.mp hq with rfl | hq
      · simp
      · exact mem_insert.mpr (.inr (mem_union_iff.mpr (.inl hq))))
    exact ih (hP.cut hN hΓS hp)
      (fun q hq ↦ hNeg q (mem_insert.mpr (.inr hq)))

/-- The full negative name-guard family on a native parameter domain.
Raw assignments need not be functions; their total reads are preserved. -/
noncomputable def internalSetNameGuards (n a b : V) : V :=
  range (classFunctionRestriction
    (fun i ↦ internalSetNeg (internalSetSyntacticSubst (b ‘ i) (a ‘ i)))
    (by definability) n)

theorem mem_internalSetNameGuards {n a b p : V} :
    p ∈ internalSetNameGuards n a b ↔
      ∃ i ∈ n, p = internalSetNeg (internalSetSyntacticSubst (b ‘ i) (a ‘ i)) := by
  simp only [internalSetNameGuards,mem_range_iff,kpair_mem_classFunctionRestriction]

instance internalSetNameGuards.definable :
    ℒₛₑₜ-function₃[V] internalSetNameGuards := by
  have hd : ℒₛₑₜ-relation₄[V] (fun G n a b ↦ ∀ p,
      p ∈ G ↔ ∃ i ∈ n,
        p = internalSetNeg (internalSetSyntacticSubst (b ‘ i) (a ‘ i))) := by definability
  apply hd.of_iff
  intro e
  simp only [mem_ext_iff,mem_internalSetNameGuards]
  rfl

theorem internalSetNameGuards_isFinite {n a b : V} (hn : n ∈ (ω : V)) :
    IsFinite (internalSetNameGuards n a b) := by
  apply (classFunctionRestriction.isFunction _ _ _).range_isFinite
  simpa only [domain_classFunctionRestriction] using IsFinite.of_mem_ω hn

theorem internalSetNameGuards_sequent {n a b : V} (hn : n ∈ (ω : V))
    (ha : ∀ i ∈ n, IsInternalSetFormula (∅ : V) (1 : V) (a ‘ i))
    (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ n) :
    IsInternalSetSequent (internalSetNameGuards n a b) := by
  refine ⟨internalSetNameGuards_isFinite hn,?_⟩
  intro p hp
  obtain ⟨i,hi,rfl⟩ := mem_internalSetNameGuards.mp hp
  have ht : IsInternalSetTerm (ω : V) (0 : V) (b ‘ i) :=
    mem_internalSetTerms.mp (range_subset_of_mem_function hb _ (value_mem_range hb hi))
  exact (((ha i hi).mono_free (empty_subset (ω : V))).syntacticSubst ht).neg

/-- Positive native name instances discharge all guards of a compiled
consequence at once. This works at every native finite arity and uses
neither an external list of parameters nor a family choice of proofs. -/
theorem InternalSetNamedConsequences.of_instances {T n a p b Γ : V}
    (h : InternalSetNamedConsequences T n a p) (hn : n ∈ (ω : V))
    (ha : ∀ i ∈ n, IsInternalSetFormula (∅ : V) (1 : V) (a ‘ i))
    (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ n)
    (hΓ : IsInternalSetSequent Γ)
    (hNames : ∀ i ∈ n, InternalSetTaitProvable T
      (insert (internalSetSyntacticSubst (b ‘ i) (a ‘ i)) Γ)) :
    InternalSetTaitProvable T
      (insert (internalSetSubst (ω : V) 0 b internalSetFreeIdentityMap p) Γ) := by
  let Δ : V := internalSetNameGuards n a b
  let P : V := internalSetSubst (ω : V) 0 b internalSetFreeIdentityMap p
  have hΔ : IsInternalSetSequent Δ := internalSetNameGuards_sequent hn ha hb
  have hCompiled : InternalSetTaitProvable T (insert P (Γ ∪ Δ)) := h b (Γ ∪ Δ)
    hb (hΓ.union hΔ) (by
      intro i hi
      exact mem_union_iff.mpr (.inr (mem_internalSetNameGuards.mpr ⟨i,hi,rfl⟩)))
  have hP : IsInternalSetOpenFormula P := hCompiled.sequent.2 P (by simp)
  have he : insert P (Γ ∪ Δ) = insert P Γ ∪ Δ := by
    ext q
    simp
  apply (he ▸ hCompiled).discharge_finite_context (internalSetNameGuards_isFinite hn)
  intro q hq
  obtain ⟨i,hi,rfl⟩ := mem_internalSetNameGuards.mp hq
  have ht : IsInternalSetTerm (ω : V) (0 : V) (b ‘ i) :=
    mem_internalSetTerms.mp (range_subset_of_mem_function hb _ (value_mem_range hb hi))
  have hA := ((ha i hi).mono_free (empty_subset (ω : V))).syntacticSubst ht
  rw [internalSetNeg_neg hA]
  exact (hNames i hi).weaken ((hΓ.insert hP).insert hA) (by
    intro q hq
    rcases mem_insert.mp hq with rfl | hq
    · simp
    · simp [hq])

end LO.FirstOrder.SetTheory
