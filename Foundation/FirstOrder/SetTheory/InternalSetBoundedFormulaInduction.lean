module

public import Foundation.FirstOrder.SetTheory.InternalSetBoundedFormula

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Native structural induction for membership-bounded codes.
The property is first-order definable, and the recursion is internal rank
induction rather than external induction on a standard syntax tree. -/
theorem IsInternalBoundedFormula.induction {X : V} (P : V → V → Prop)
    (hP : ℒₛₑₜ-relation[V] P)
    (hRel : ∀ n r t u, n ∈ (ω : V) → r ∈ (2 : V) →
      IsInternalSetTerm X n t → IsInternalSetTerm X n u →
      P n (internalSetRel r t u))
    (hNRel : ∀ n r t u, n ∈ (ω : V) → r ∈ (2 : V) →
      IsInternalSetTerm X n t → IsInternalSetTerm X n u →
      P n (internalSetNRel r t u))
    (hVerum : ∀ n, n ∈ (ω : V) → P n internalSetVerum)
    (hFalsum : ∀ n, n ∈ (ω : V) → P n internalSetFalsum)
    (hAnd : ∀ n p q, IsInternalBoundedFormula X n p →
      IsInternalBoundedFormula X n q →
      P n p → P n q → P n (internalSetAnd p q))
    (hOr : ∀ n p q, IsInternalBoundedFormula X n p →
      IsInternalBoundedFormula X n q →
      P n p → P n q → P n (internalSetOr p q))
    (hBall : ∀ n t p, IsInternalSetTerm X n t →
      IsInternalBoundedFormula X (succ n) p →
      P (succ n) p → P n (internalSetMembershipBall t p))
    (hBex : ∀ n t p, IsInternalSetTerm X n t →
      IsInternalBoundedFormula X (succ n) p →
      P (succ n) p → P n (internalSetMembershipBex t p))
    {n p : V} (hp : IsInternalBoundedFormula X n p) : P n p := by
  letI := hP
  have hAllCodes : ∀ p : V, True → ∀ n, IsInternalBoundedFormula X n p → P n p := by
    apply classRelation_induction (fun _ : V ↦ True) rankPrecedes
      rankTrueClass_definable rankPrecedes.definable
      rankPrecedes_isWellFoundedClassRelation
      (fun p ↦ ∀ n, IsInternalBoundedFormula X n p → P n p) (by definability)
    intro p _ ih n hp
    have hn := hp.context_mem_omega
    rcases hp.cases with h | h | h | h | h | h | h | h
    · obtain ⟨r,t,u,rfl,hr,ht,hu⟩ := h
      exact hRel n r t u hn hr ht hu
    · obtain ⟨r,t,u,rfl,hr,ht,hu⟩ := h
      exact hNRel n r t u hn hr ht hu
    · subst p
      exact hVerum n hn
    · subst p
      exact hFalsum n hn
    · obtain ⟨a,b,rfl,ha,hb⟩ := h
      exact hAnd n a b ha hb
        (ih a trivial (rank_lt_internalSetAnd_left a b) n ha)
        (ih b trivial (rank_lt_internalSetAnd_right a b) n hb)
    · obtain ⟨a,b,rfl,ha,hb⟩ := h
      exact hOr n a b ha hb
        (ih a trivial (rank_lt_internalSetOr_left a b) n ha)
        (ih b trivial (rank_lt_internalSetOr_right a b) n hb)
    · obtain ⟨t,a,rfl,ht,ha⟩ := h
      exact hBall n t a ht ha
        (ih a trivial (rank_lt_internalSetMembershipBall_body t a) (succ n) ha)
    · obtain ⟨t,a,rfl,ht,ha⟩ := h
      exact hBex n t a ht ha
        (ih a trivial (rank_lt_internalSetMembershipBex_body t a) (succ n) ha)
  exact hAllCodes p trivial n hp

/-- Every native bounded code is a formula of the original native grammar. -/
theorem IsInternalBoundedFormula.formula {X n p : V}
    (hp : IsInternalBoundedFormula X n p) : IsInternalSetFormula X n p := by
  apply hp.induction (fun n p ↦ IsInternalSetFormula X n p) (by definability)
  · intro n r t u hn hr ht hu
    exact isInternalSetFormula_rel_iff.mpr ⟨hn,hr,ht,hu⟩
  · intro n r t u hn hr ht hu
    exact isInternalSetFormula_nrel_iff.mpr ⟨hn,hr,ht,hu⟩
  · intro n hn
    exact isInternalSetFormula_verum_iff.mpr hn
  · intro n hn
    exact isInternalSetFormula_falsum_iff.mpr hn
  · intro n p q _ _ ihp ihq
    exact isInternalSetFormula_and_iff.mpr ⟨ihp,ihq⟩
  · intro n p q _ _ ihp ihq
    exact isInternalSetFormula_or_iff.mpr ⟨ihp,ihq⟩
  · intro n t p ht _ ih
    exact internalSetMembershipBall_source_formula ht ih
  · intro n t p ht _ ih
    exact internalSetMembershipBex_source_formula ht ih

/-- Closure under native NNF negation, including bounded-quantifier
duality at internally nonstandard depths. -/
theorem IsInternalBoundedFormula.neg {X n p : V}
    (hp : IsInternalBoundedFormula X n p) :
    IsInternalBoundedFormula X n (internalSetNeg p) := by
  apply hp.induction (fun n p ↦ IsInternalBoundedFormula X n (internalSetNeg p))
    (by definability)
  · intro n r t u _ hr ht hu
    simpa only [internalSetNeg_rel] using IsInternalBoundedFormula.nrel hr ht hu
  · intro n r t u _ hr ht hu
    simpa only [internalSetNeg_nrel] using IsInternalBoundedFormula.rel hr ht hu
  · intro n hn
    simpa only [internalSetNeg_verum] using (IsInternalBoundedFormula.falsum (X := X) hn)
  · intro n hn
    simpa only [internalSetNeg_falsum] using (IsInternalBoundedFormula.verum (X := X) hn)
  · intro n p q _ _ ihp ihq
    simpa only [internalSetNeg_and] using ihp.or ihq
  · intro n p q _ _ ihp ihq
    simpa only [internalSetNeg_or] using ihp.and ihq
  · intro n t p _ _ ih
    rw [internalSetNeg_membershipBall]
    exact ih.bex ‹IsInternalSetTerm X n t›
  · intro n t p _ _ ih
    rw [internalSetNeg_membershipBex]
    exact ih.ball ‹IsInternalSetTerm X n t›


/-- The external syntactic bounded fragment embeds into the native one.
This is a quotation bridge, not the definition of native boundedness. -/
theorem IsMembershipBounded.quoteFormula {ξ : Type*} {n : ℕ}
    {φ : Semiformula ℒₛₑₜ ξ n} (hφ : IsMembershipBounded φ)
    (freeCode : ξ → V) {X : V} (hFree : ∀ x, freeCode x ∈ X) :
    IsInternalBoundedFormula X (n : V)
      (SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
        SetSyntaxQuotation.setRelCode freeCode φ) := by
  induction hφ with
  | verum =>
    rw [quoteSetFormula_verum]
    exact .verum (ofNat_mem_ω _)
  | falsum =>
    rw [quoteSetFormula_falsum]
    exact .falsum (ofNat_mem_ω _)
  | rel r v =>
    cases r <;> rw [quoteSetFormula_rel] <;>
      exact .rel (by simp [SetSyntaxQuotation.setRelCode])
        (IsInternalSetTerm.quoteTerm freeCode hFree (v 0))
        (IsInternalSetTerm.quoteTerm freeCode hFree (v 1))
  | nrel r v =>
    cases r <;> rw [quoteSetFormula_nrel] <;>
      exact .nrel (by simp [SetSyntaxQuotation.setRelCode])
        (IsInternalSetTerm.quoteTerm freeCode hFree (v 0))
        (IsInternalSetTerm.quoteTerm freeCode hFree (v 1))
  | and _ _ ihp ihq =>
    rw [quoteSetFormula_and]
    exact (ihp freeCode hFree).and (ihq freeCode hFree)
  | or _ _ ihp ihq =>
    rw [quoteSetFormula_or]
    exact (ihp freeCode hFree).or (ihq freeCode hFree)
  | ball t _ ih =>
    rw [quoteFormula_membershipBall]
    exact .ball (IsInternalSetTerm.quoteTerm freeCode hFree t) (ih freeCode hFree)
  | bex t _ ih =>
    rw [quoteFormula_membershipBex]
    exact .bex (IsInternalSetTerm.quoteTerm freeCode hFree t) (ih freeCode hFree)

theorem isInternalBoundedFormula_quoteSetSemisentence {n : ℕ}
    {φ : Semisentence ℒₛₑₜ n} (hφ : IsMembershipBounded φ) (X : V) :
    IsInternalBoundedFormula X (n : V) (SetSyntaxQuotation.quoteSetSemisentence φ) :=
  hφ.quoteFormula Empty.elim (by intro x; exact Empty.elim x)

end LO.FirstOrder.SetTheory
