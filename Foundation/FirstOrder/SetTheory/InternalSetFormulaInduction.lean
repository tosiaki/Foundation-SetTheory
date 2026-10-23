module

public import Foundation.FirstOrder.SetTheory.InternalSetFormula

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Every valid native formula has one of the eight constructors, and its
immediate subformulas are valid in the appropriate native contexts.
This applies to arbitrary native codes, not only external quotations. -/
theorem IsInternalSetFormula.cases {X n p : V} (hp : IsInternalSetFormula X n p) :
    (∃ r t u, p = internalSetRel r t u ∧ r ∈ (2 : V) ∧
      IsInternalSetTerm X n t ∧ IsInternalSetTerm X n u) ∨
    (∃ r t u, p = internalSetNRel r t u ∧ r ∈ (2 : V) ∧
      IsInternalSetTerm X n t ∧ IsInternalSetTerm X n u) ∨
    p = internalSetVerum ∨ p = internalSetFalsum ∨
    (∃ a b, p = internalSetAnd a b ∧
      IsInternalSetFormula X n a ∧ IsInternalSetFormula X n b) ∨
    (∃ a b, p = internalSetOr a b ∧
      IsInternalSetFormula X n a ∧ IsInternalSetFormula X n b) ∨
    (∃ a, p = internalSetAll a ∧ IsInternalSetFormula X (succ n) a) ∨
    (∃ a, p = internalSetExs a ∧ IsInternalSetFormula X (succ n) a) := by
  have hStep : n ∈ internalSetFormulaStep X p (internalSetFormulaHistory X p) :=
    (internalSetFormulaContexts_eq X p) ▸ hp
  have hBody := (mem_sep_iff.mp hStep).2
  unfold internalSetFormulaStepBody internalSetFormulaRelClause internalSetFormulaNRelClause
    internalSetFormulaAndClause internalSetFormulaOrClause
    internalSetFormulaAllClause internalSetFormulaExsClause at hBody
  rcases hBody with h | h | h | h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · obtain ⟨a, b, heq, _, _⟩ := h
    have hab := isInternalSetFormula_and_iff.mp (heq ▸ hp)
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, b, heq, hab⟩))))
  · obtain ⟨a, b, heq, _, _⟩ := h
    have hab := isInternalSetFormula_or_iff.mp (heq ▸ hp)
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, b, heq, hab⟩)))))
  · obtain ⟨a, heq, _⟩ := h
    have ha := (isInternalSetFormula_all_iff.mp (heq ▸ hp)).2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, heq, ha⟩))))))
  · obtain ⟨a, heq, _⟩ := h
    have ha := (isInternalSetFormula_exs_iff.mp (heq ▸ hp)).2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨a, heq, ha⟩))))))

/-- Structural induction for the genuinely native formula grammar.
The induction property must be first-order definable. Internally
well-founded rank induction supplies the recursive hypotheses; no external
well-foundedness of the model or standardness of contexts is assumed. -/
theorem IsInternalSetFormula.induction {X : V} (P : V → V → Prop)
    (hP : ℒₛₑₜ-relation[V] P)
    (hRel : ∀ n r t u, n ∈ (ω : V) → r ∈ (2 : V) →
      IsInternalSetTerm X n t → IsInternalSetTerm X n u →
      P n (internalSetRel r t u))
    (hNRel : ∀ n r t u, n ∈ (ω : V) → r ∈ (2 : V) →
      IsInternalSetTerm X n t → IsInternalSetTerm X n u →
      P n (internalSetNRel r t u))
    (hVerum : ∀ n, n ∈ (ω : V) → P n internalSetVerum)
    (hFalsum : ∀ n, n ∈ (ω : V) → P n internalSetFalsum)
    (hAnd : ∀ n p q, IsInternalSetFormula X n p → IsInternalSetFormula X n q →
      P n p → P n q → P n (internalSetAnd p q))
    (hOr : ∀ n p q, IsInternalSetFormula X n p → IsInternalSetFormula X n q →
      P n p → P n q → P n (internalSetOr p q))
    (hAll : ∀ n p, n ∈ (ω : V) → IsInternalSetFormula X (succ n) p →
      P (succ n) p → P n (internalSetAll p))
    (hExs : ∀ n p, n ∈ (ω : V) → IsInternalSetFormula X (succ n) p →
      P (succ n) p → P n (internalSetExs p))
    {n p : V} (hp : IsInternalSetFormula X n p) : P n p := by
  letI := hP
  have hAllCodes : ∀ p : V, True → ∀ n, IsInternalSetFormula X n p → P n p := by
    apply classRelation_induction (fun _ : V ↦ True) rankPrecedes
      rankTrueClass_definable rankPrecedes.definable
      rankPrecedes_isWellFoundedClassRelation
      (fun p ↦ ∀ n, IsInternalSetFormula X n p → P n p) (by definability)
    intro p _ ih n hp
    have hn := hp.context_mem_omega
    rcases hp.cases with h | h | h | h | h | h | h | h
    · obtain ⟨r, t, u, rfl, hr, ht, hu⟩ := h
      exact hRel n r t u hn hr ht hu
    · obtain ⟨r, t, u, rfl, hr, ht, hu⟩ := h
      exact hNRel n r t u hn hr ht hu
    · subst p
      exact hVerum n hn
    · subst p
      exact hFalsum n hn
    · obtain ⟨a, b, rfl, ha, hb⟩ := h
      exact hAnd n a b ha hb
        (ih a trivial (rank_lt_internalSetAnd_left a b) n ha)
        (ih b trivial (rank_lt_internalSetAnd_right a b) n hb)
    · obtain ⟨a, b, rfl, ha, hb⟩ := h
      exact hOr n a b ha hb
        (ih a trivial (rank_lt_internalSetOr_left a b) n ha)
        (ih b trivial (rank_lt_internalSetOr_right a b) n hb)
    · obtain ⟨a, rfl, ha⟩ := h
      exact hAll n a hn ha (ih a trivial (rank_lt_internalSetAll a) (succ n) ha)
    · obtain ⟨a, rfl, ha⟩ := h
      exact hExs n a hn ha (ih a trivial (rank_lt_internalSetExs a) (succ n) ha)
  exact hAllCodes p trivial n hp

end LO.FirstOrder.SetTheory

