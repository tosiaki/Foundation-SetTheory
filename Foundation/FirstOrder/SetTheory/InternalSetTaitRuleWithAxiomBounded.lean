module

public import Foundation.FirstOrder.SetTheory.InternalSetTaitRuleBounded

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

private theorem split_axiom_disjunct {S A B C : Prop} :
    S ∧ (A ∨ B ∨ C) ↔ (S ∧ (A ∨ C)) ∨ (S ∧ B) := by
  constructor
  · rintro ⟨hS,hA | hB | hC⟩
    · exact .inl ⟨hS,.inl hA⟩
    · exact .inr ⟨hS,hB⟩
    · exact .inl ⟨hS,.inr hC⟩
  · rintro (⟨hS,hA | hC⟩ | ⟨hS,hB⟩)
    · exact ⟨hS,.inl hA⟩
    · exact ⟨hS,.inr (.inr hC)⟩
    · exact ⟨hS,.inr (.inl hB)⟩

private def nonaxiomClause : Semisentence ℒₛₑₜ 4 :=
  boundedInternalSetTaitIdentityClause ⋎ boundedInternalSetTaitVerumClause ⋎
    boundedInternalSetTaitAndClause ⋎ boundedInternalSetTaitOrClause ⋎
    boundedInternalSetTaitAllClause ⋎ boundedInternalSetTaitExsClause ⋎
    boundedInternalSetTaitWeakeningClause ⋎ boundedInternalSetTaitShiftClause ⋎
    boundedInternalSetTaitCutClause

private theorem eval_nonaxiom_theory (e : Fin 4 → V) :
    (V ⊧/e nonaxiomClause) ↔ V ⊧/![(∅ : V),e 1,e 2,e 3] nonaxiomClause := by
  simp only [nonaxiomClause,LogicalConnective.HomClass.map_or,LogicalConnective.Prop.or_eq,
    eval_boundedInternalSetTaitIdentityClause_iff,eval_boundedInternalSetTaitVerumClause_iff,
    eval_boundedInternalSetTaitAndClause_iff,eval_boundedInternalSetTaitOrClause_iff,
    eval_boundedInternalSetTaitAllClause_iff,eval_boundedInternalSetTaitExsClause_iff,
    eval_boundedInternalSetTaitWeakeningClause_iff,eval_boundedInternalSetTaitShiftClause_iff,
    eval_boundedInternalSetTaitCutClause_iff]
  rfl

omit [Nonempty V] [V ⊧ₘ* 𝗭] in
@[simp] private theorem val_terms_cons (t : Semiterm ℒₛₑₜ ξ n)
    (v : Fin k → Semiterm ℒₛₑₜ ξ n) (e : Fin n → V) (ε : ξ → V) :
    (fun i ↦ ((t :> v) i).valm V e ε) =
      (t.valm V e ε :> fun i ↦ (v i).valm V e ε) := by
  funext i
  cases i using Fin.cases <;> rfl

omit [Nonempty V] [V ⊧ₘ* 𝗭] in
@[simp] private theorem val_terms_nil (e : Fin n → V) (ε : ξ → V) :
    (fun i ↦ ((![] : Fin 0 → Semiterm ℒₛₑₜ ξ n) i).valm V e ε) = ![] :=
  Subsingleton.elim _ _

omit [Nonempty V] [V ⊧ₘ* 𝗭] in
private theorem eval_split (ax : Semisentence ℒₛₑₜ 3) (e : Fin 4 → V) :
    V ⊧/e (boundedInternalSetTaitRuleWitnessWithAxiom ax) ↔
      ((V ⊧/![e 2,e 3] boundedInternalSetSequentContainerWitness) ∧
        V ⊧/e nonaxiomClause) ∨
      ((V ⊧/![e 2,e 3] boundedInternalSetSequentContainerWitness) ∧
        ∃ p ∈ e 2, V ⊧/![e 0,p,e 3] ax) := by
  have hSeq : (V ⊧/e (boundedInternalSetSequentContainerWitness.subst ![#2,#3])) ↔
      V ⊧/![e 2,e 3] boundedInternalSetSequentContainerWitness := by
    simp [-Defined.eval_iff,Matrix.constant_eq_singleton]
  unfold boundedInternalSetTaitRuleWitnessWithAxiom nonaxiomClause
  simp only [LogicalConnective.HomClass.map_and,LogicalConnective.HomClass.map_or,
    LogicalConnective.Prop.and_eq,LogicalConnective.Prop.or_eq]
  rw [hSeq,eval_boundedInternalSetTaitAxiomClause_iff ax e]
  exact split_axiom_disjunct

/-- The nine nonaxiom branches are exactly the existing checker at the
empty theory. Only the axiom leaf depends on the supplied predicate. -/
theorem eval_boundedInternalSetTaitRuleWitnessWithAxiom_iff
    (ax : Semisentence ℒₛₑₜ 3) (e : Fin 4 → V) :
    V ⊧/e (boundedInternalSetTaitRuleWitnessWithAxiom ax) ↔
      (V ⊧/![(∅ : V),e 1,e 2,e 3] boundedInternalSetTaitRuleWitness) ∨
        ((V ⊧/![e 2,e 3] boundedInternalSetSequentContainerWitness) ∧
          ∃ p ∈ e 2, V ⊧/![e 0,p,e 3] ax) := by
  have hEmpty : (V ⊧/![(∅ : V),e 1,e 2,e 3] boundedInternalSetTaitRuleWitness) ↔
      (V ⊧/![e 2,e 3] boundedInternalSetSequentContainerWitness) ∧
        V ⊧/![(∅ : V),e 1,e 2,e 3] nonaxiomClause := by
    rw [boundedInternalSetTaitRuleWitness,eval_split]
    simp [-Defined.eval_iff]
  rw [eval_split,hEmpty,eval_nonaxiom_theory e]

variable [V ⊧ₘ* 𝗭𝗙]

/-- The same decomposition for the old semantic rule relation. This
single propositional identity handles all nine nonaxiom constructors. -/
theorem isInternalSetTaitRule_iff_emptyTheory_or_axiom {T H Γ : V} :
    IsInternalSetTaitRule T H Γ ↔
      IsInternalSetTaitRule (∅ : V) H Γ ∨
        (IsInternalSetSequent Γ ∧ ∃ p ∈ Γ, p ∈ T) := by
  simp only [IsInternalSetTaitRule,not_mem_empty,and_false,exists_false,false_or]
  exact split_axiom_disjunct

/-- Support monotonicity reduces to the old checker and the supplied
axiom checker's monotonicity. T and H need not belong to either support. -/
theorem boundedInternalSetTaitRuleWitnessWithAxiom_mono_support
    (ax : Semisentence ℒₛₑₜ 3) {T H Γ W D : V}
    (hAxMono : ∀ p A B : V, A ⊆ B →
      (V ⊧/![T,p,A] ax) → V ⊧/![T,p,B] ax)
    (hWD : W ⊆ D) (h : V ⊧/![T,H,Γ,W] (boundedInternalSetTaitRuleWitnessWithAxiom ax)) :
    V ⊧/![T,H,Γ,D] (boundedInternalSetTaitRuleWitnessWithAxiom ax) := by
  apply (eval_boundedInternalSetTaitRuleWitnessWithAxiom_iff ax ![T,H,Γ,D]).mpr
  rcases (eval_boundedInternalSetTaitRuleWitnessWithAxiom_iff ax ![T,H,Γ,W]).mp h with h | h
  · exact .inl (boundedInternalSetTaitRuleWitness_mono_support hWD h)
  · obtain ⟨hΓ,p,hp,hAx⟩ := h
    exact .inr ⟨boundedInternalSetSequentContainerWitness_mono_support hWD hΓ,
      p,hp,hAxMono p W D hWD hAx⟩

/-- Generic soundness imposes no grammar or HF condition on the theory
or history: only accepted axiom leaves must be actual theory members. -/
theorem boundedInternalSetTaitRuleWitnessWithAxiom_sound
    (ax : Semisentence ℒₛₑₜ 3) {T H Γ W : V}
    (hAxSound : ∀ p A : V, (V ⊧/![T,p,A] ax) → p ∈ T)
    (h : V ⊧/![T,H,Γ,W] (boundedInternalSetTaitRuleWitnessWithAxiom ax)) :
    IsInternalSetTaitRule T H Γ := by
  apply isInternalSetTaitRule_iff_emptyTheory_or_axiom.mpr
  rcases (eval_boundedInternalSetTaitRuleWitnessWithAxiom_iff ax ![T,H,Γ,W]).mp h with h | h
  · exact .inl (boundedInternalSetTaitRuleWitness_sound h)
  · obtain ⟨hΓ,p,hp,hAx⟩ := h
    exact .inr ⟨boundedInternalSetSequentContainerWitness_sound hΓ,p,hp,hAxSound p W hAx⟩

/-- All nonaxiom rules reuse the old HF completeness theorem once.
For an axiom leaf, only its certificate and the sequent certificate are
unioned. No native syntax enumeration or object-level choice is used. -/
theorem exists_hf_boundedInternalSetTaitRuleWitnessWithAxiom
    (ax : Semisentence ℒₛₑₜ 3) {T H Γ : V}
    (hAxMono : ∀ p A B : V, A ⊆ B →
      (V ⊧/![T,p,A] ax) → V ⊧/![T,p,B] ax)
    (hAxHF : ∀ p ∈ T, IsInternalSetOpenFormula p →
      ∃ W ∈ cumulativeHierarchy (ω : V), V ⊧/![T,p,W] ax)
    (hRule : IsInternalSetTaitRule T H Γ) :
    ∃ W ∈ cumulativeHierarchy (ω : V),
      V ⊧/![T,H,Γ,W] (boundedInternalSetTaitRuleWitnessWithAxiom ax) := by
  rcases isInternalSetTaitRule_iff_emptyTheory_or_axiom.mp hRule with h | h
  · obtain ⟨W,hW,hAccept⟩ := exists_hf_boundedInternalSetTaitRuleWitness h
    exact ⟨W,hW,(eval_boundedInternalSetTaitRuleWitnessWithAxiom_iff ax ![T,H,Γ,W]).mpr
      (.inl hAccept)⟩
  · obtain ⟨hΓ,p,hp,hpT⟩ := h
    obtain ⟨A,hA,hAx⟩ := hAxHF p hpT (hΓ.2 p hp)
    obtain ⟨B,hB,hParse⟩ := hΓ.exists_hf_bounded_certificate
    have hW := isLimitOrdinal_omega.union_mem_cumulativeHierarchy hA hB
    exact ⟨A ∪ B,hW,
      (eval_boundedInternalSetTaitRuleWitnessWithAxiom_iff ax ![T,H,Γ,A ∪ B]).mpr
        (.inr ⟨boundedInternalSetSequentContainerWitness_mono_support
          (subset_union_right A B) hParse,p,hp,hAxMono p A (A ∪ B)
            (subset_union_left A B) hAx⟩)⟩

/-- Exact generic certificate existence under the three local axiom
checker hypotheses. This does not assert any derivability conditions. -/
theorem isInternalSetTaitRule_iff_hf_boundedWithAxiom
    (ax : Semisentence ℒₛₑₜ 3) {T H Γ : V}
    (hAxMono : ∀ p A B : V, A ⊆ B →
      (V ⊧/![T,p,A] ax) → V ⊧/![T,p,B] ax)
    (hAxSound : ∀ p A : V, (V ⊧/![T,p,A] ax) → p ∈ T)
    (hAxHF : ∀ p ∈ T, IsInternalSetOpenFormula p →
      ∃ W ∈ cumulativeHierarchy (ω : V), V ⊧/![T,p,W] ax) :
    IsInternalSetTaitRule T H Γ ↔ ∃ W ∈ cumulativeHierarchy (ω : V),
      V ⊧/![T,H,Γ,W] (boundedInternalSetTaitRuleWitnessWithAxiom ax) :=
  ⟨exists_hf_boundedInternalSetTaitRuleWitnessWithAxiom ax hAxMono hAxHF,
    fun ⟨_W,_hW,h⟩ ↦ boundedInternalSetTaitRuleWitnessWithAxiom_sound ax hAxSound h⟩

end LO.FirstOrder.SetTheory
