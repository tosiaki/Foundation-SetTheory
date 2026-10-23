module

public import Foundation.FirstOrder.SetTheory.InternalSetClosedGraphCallSubstitution
public import Foundation.FirstOrder.SetTheory.InternalSetTaitUnaryGraphCall

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem graphArgument_term {m : ℕ} (σ : Fin 1 → Fin m) {b : V}
    (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ (m : V)) :
    IsInternalSetTerm (ω : V) (0 : V) (b ‘ ((σ 0).val : V)) :=
  mem_internalSetTerms.mp (range_subset_of_mem_function hb _
    (value_mem_range hb ((mem_natCast_iff_exists_fin m _).mpr ⟨σ 0,rfl⟩)))

/-- Eliminate the literal graph-call wrapper after a valid native tuple
substitution, retaining any side context. The native body is not quoted. -/
theorem InternalSetTaitProvable.closedGraphCall_elim {T Γ p b : V} {m : ℕ}
    (σ : Fin 1 → Fin m)
    (h : InternalSetTaitProvable T
      (insert (internalSetSubst (ω : V) 0 b internalSetFreeIdentityMap
        (internalSetClosedGraphCall σ p)) Γ))
    (hp : IsInternalSetFormula (∅ : V) (1 : V) p)
    (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ (m : V))
    (hRefl : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.refl ℒₛₑₜ) ∈ T) :
    InternalSetTaitProvable T
      (insert (internalSetSyntacticSubst (b ‘ ((σ 0).val : V)) p) Γ) := by
  rw [internalSetSubst_closedGraphCall_unary σ hp hb] at h
  exact h.unaryGraphCall_elim hp (graphArgument_term σ hb) hRefl

/-- Introduce the exact graph-call AST by actual native equality and
quantifier proof rules, including the guard's trailing verum. -/
theorem InternalSetTaitProvable.closedGraphCall_intro {T Γ p b : V} {m : ℕ}
    (σ : Fin 1 → Fin m)
    (h : InternalSetTaitProvable T
      (insert (internalSetSyntacticSubst (b ‘ ((σ 0).val : V)) p) Γ))
    (hp : IsInternalSetFormula (∅ : V) (1 : V) p)
    (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ (m : V))
    (hRefl : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.refl ℒₛₑₜ) ∈ T)
    (hSymm : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.symm ℒₛₑₜ) ∈ T)
    (hRel : ∀ r : Language.Set.Rel 2,
      SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.relExt r) ∈ T) :
    InternalSetTaitProvable T
      (insert (internalSetSubst (ω : V) 0 b internalSetFreeIdentityMap
        (internalSetClosedGraphCall σ p)) Γ) := by
  rw [internalSetSubst_closedGraphCall_unary σ hp hb]
  exact h.unaryGraphCall_intro hp (graphArgument_term σ hb) hRefl hSymm hRel

/-- Mutual derivability is not literal equality of the graph-call and
direct substitution codes. No grammatical assumption on Γ is needed:
each direction obtains it from its supplied actual native proof. -/
theorem internalSetTaitProvable_closedGraphCall_iff {T Γ p b : V} {m : ℕ}
    (σ : Fin 1 → Fin m)
    (hp : IsInternalSetFormula (∅ : V) (1 : V) p)
    (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ (m : V))
    (hRefl : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.refl ℒₛₑₜ) ∈ T)
    (hSymm : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.symm ℒₛₑₜ) ∈ T)
    (hRel : ∀ r : Language.Set.Rel 2,
      SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.relExt r) ∈ T) :
    InternalSetTaitProvable T
      (insert (internalSetSubst (ω : V) 0 b internalSetFreeIdentityMap
        (internalSetClosedGraphCall σ p)) Γ) ↔
    InternalSetTaitProvable T
      (insert (internalSetSyntacticSubst (b ‘ ((σ 0).val : V)) p) Γ) :=
  ⟨fun h ↦ h.closedGraphCall_elim σ hp hb hRefl,
    fun h ↦ h.closedGraphCall_intro σ hp hb hRefl hSymm hRel⟩

/-- The signed elimination sequent is itself natively derivable, not
merely an implication between external proof-existence statements. -/
theorem internalSetTaitProvable_closedGraphCall_elim {T Γ p b : V} {m : ℕ}
    (σ : Fin 1 → Fin m)
    (hp : IsInternalSetFormula (∅ : V) (1 : V) p)
    (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ (m : V))
    (hΓ : IsInternalSetSequent Γ)
    (hRefl : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.refl ℒₛₑₜ) ∈ T) :
    InternalSetTaitProvable T
      (insert (internalSetNeg (internalSetSubst (ω : V) 0 b internalSetFreeIdentityMap
        (internalSetClosedGraphCall σ p)))
        (insert (internalSetSyntacticSubst (b ‘ ((σ 0).val : V)) p) Γ)) := by
  rw [internalSetSubst_closedGraphCall_unary σ hp hb]
  exact internalSetTaitProvable_unaryGraphCall_elim hp (graphArgument_term σ hb) hΓ hRefl

/-- The reverse signed sequent supports transport inside larger native
proof constructions with arbitrary internally finite side contexts. -/
theorem internalSetTaitProvable_closedGraphCall_intro {T Γ p b : V} {m : ℕ}
    (σ : Fin 1 → Fin m)
    (hp : IsInternalSetFormula (∅ : V) (1 : V) p)
    (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ (m : V))
    (hΓ : IsInternalSetSequent Γ)
    (hRefl : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.refl ℒₛₑₜ) ∈ T)
    (hSymm : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.symm ℒₛₑₜ) ∈ T)
    (hRel : ∀ r : Language.Set.Rel 2,
      SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.relExt r) ∈ T) :
    InternalSetTaitProvable T
      (insert (internalSetNeg (internalSetSyntacticSubst (b ‘ ((σ 0).val : V)) p))
        (insert (internalSetSubst (ω : V) 0 b internalSetFreeIdentityMap
          (internalSetClosedGraphCall σ p)) Γ)) := by
  rw [internalSetSubst_closedGraphCall_unary σ hp hb]
  exact internalSetTaitProvable_unaryGraphCall_intro hp (graphArgument_term σ hb) hΓ hRefl hSymm hRel

/-- Direct closed bound-renaming is another exact syntax presentation of
the same argument substitution, after applying the target tuple. -/
theorem internalSetTaitProvable_closedGraphCall_closedBoundRename_iff
    {T Γ p b : V} {m : ℕ} (σ : Fin 1 → Fin m)
    (hp : IsInternalSetFormula (∅ : V) (1 : V) p)
    (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ (m : V))
    (hRefl : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.refl ℒₛₑₜ) ∈ T)
    (hSymm : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.symm ℒₛₑₜ) ∈ T)
    (hRel : ∀ r : Language.Set.Rel 2,
      SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.relExt r) ∈ T) :
    InternalSetTaitProvable T
      (insert (internalSetSubst (ω : V) 0 b internalSetFreeIdentityMap
        (internalSetClosedGraphCall σ p)) Γ) ↔
    InternalSetTaitProvable T
      (insert (internalSetSubst (ω : V) 0 b internalSetFreeIdentityMap
        (internalSetClosedBoundRename σ p)) Γ) := by
  rw [internalSetSubst_closedBoundRename_unary σ hp hb]
  exact internalSetTaitProvable_closedGraphCall_iff σ hp hb hRefl hSymm hRel

/-- Concrete ZF proves the implication from the literal substituted
graph-call code to direct scalar substitution for every native body. -/
theorem internalSetZFProvable_closedGraphCall_elim {p b : V} {m : ℕ}
    (σ : Fin 1 → Fin m)
    (hp : IsInternalSetFormula (∅ : V) (1 : V) p)
    (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ (m : V)) :
    InternalSetZFProvable (internalSetImp
      (internalSetSubst (ω : V) 0 b internalSetFreeIdentityMap
        (internalSetClosedGraphCall σ p))
      (internalSetSyntacticSubst (b ‘ ((σ 0).val : V)) p)) := by
  have hC := ((hp.closedGraphCall σ).mono_free (empty_subset (ω : V))).subst
    zero_mem_ω hb internalSetFreeIdentityMap_mem_function
  have h := internalSetTaitProvable_closedGraphCall_elim
    (Γ := (∅ : V)) σ hp hb isInternalSetSequent_empty
    (quoteSetSentence_mem_internalSetZFAxioms
      (ZermeloFraenkel.axiom_of_equality _ Theory.eqAxiom.refl))
  simpa only [insert_empty_eq] using h.imp_intro_context hC

/-- Concrete ZF proves the reverse implication, without quoting the
arbitrary native body or assuming its internal syntax length standard. -/
theorem internalSetZFProvable_closedGraphCall_intro {p b : V} {m : ℕ}
    (σ : Fin 1 → Fin m)
    (hp : IsInternalSetFormula (∅ : V) (1 : V) p)
    (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ (m : V)) :
    InternalSetZFProvable (internalSetImp
      (internalSetSyntacticSubst (b ‘ ((σ 0).val : V)) p)
      (internalSetSubst (ω : V) 0 b internalSetFreeIdentityMap
        (internalSetClosedGraphCall σ p))) := by
  have hD := (hp.mono_free (empty_subset (ω : V))).syntacticSubst (graphArgument_term σ hb)
  have h := internalSetTaitProvable_closedGraphCall_intro
    (Γ := (∅ : V)) σ hp hb isInternalSetSequent_empty
    (quoteSetSentence_mem_internalSetZFAxioms
      (ZermeloFraenkel.axiom_of_equality _ Theory.eqAxiom.refl))
    (quoteSetSentence_mem_internalSetZFAxioms
      (ZermeloFraenkel.axiom_of_equality _ Theory.eqAxiom.symm))
    (fun r ↦ quoteSetSentence_mem_internalSetZFAxioms
      (ZermeloFraenkel.axiom_of_equality _ (Theory.eqAxiom.relExt (L := ℒₛₑₜ) r)))
  simpa only [insert_empty_eq] using h.imp_intro_context hD

end LO.FirstOrder.SetTheory
