module

public import Foundation.FirstOrder.SetTheory.InternalSetNameUniqueness
public import Foundation.FirstOrder.SetTheory.InternalSetNameExistenceSeeds
public import Foundation.FirstOrder.SetTheory.InternalSetTaitPatternInstantiation

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- A fixed direct empty-set uniqueness theorem. Direct bounded variables
avoid introducing additional graph-call wrappers in this seed. -/
def setEmptyNameUniquenessSentence : Sentence ℒₛₑₜ :=
  “∀ x y, (∀ w, w ∉ x) → (∀ w, w ∉ y) → x = y”

/-- The fixed insertion functionality theorem retains the actual formula
calls. It will be used with native child-name uniqueness, not as a
semantic shortcut for arbitrary native names. -/
def setInsertFunctionalitySentence : Sentence ℒₛₑₜ :=
  f“∀ x y z w, !isInsert z x y → !isInsert w x y → z = w”

theorem zf_provable_emptyNameUniquenessSentence :
    𝗭𝗙 ⊢ setEmptyNameUniquenessSentence := by
  apply provable_of_models.{0} 𝗭𝗙 setEmptyNameUniquenessSentence
  intro M _ _ _
  letI : M ⊧ₘ* 𝗭 := models_of_subtheory (inferInstanceAs (M ⊧ₘ* 𝗭𝗙))
  simp [setEmptyNameUniquenessSentence,models_iff]
  intro x y hx hy
  apply mem_ext_iff.mpr
  intro w
  simp [hx w,hy w]

theorem zf_provable_insertFunctionalitySentence :
    𝗭𝗙 ⊢ setInsertFunctionalitySentence := by
  apply provable_of_models.{0} 𝗭𝗙 setInsertFunctionalitySentence
  intro M _ _ _
  letI : M ⊧ₘ* 𝗭 := models_of_subtheory (inferInstanceAs (M ⊧ₘ* 𝗭𝗙))
  simp [setInsertFunctionalitySentence,models_iff]

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- An actual native proof of the single fixed empty-uniqueness seed. -/
theorem internalSetZFProvable_emptyNameUniquenessSentence :
    InternalSetZFProvable
      (SetSyntaxQuotation.quoteSetSentence (V := V) setEmptyNameUniquenessSentence) :=
  internalSetZFProvable_of_provable zf_provable_emptyNameUniquenessSentence

/-- An actual native proof of the single fixed insertion-functionality seed. -/
theorem internalSetZFProvable_insertFunctionalitySentence :
    InternalSetZFProvable
      (SetSyntaxQuotation.quoteSetSentence (V := V) setInsertFunctionalitySentence) :=
  internalSetZFProvable_of_provable zf_provable_insertFunctionalitySentence

private theorem empty_unique_instance {s t : V}
    (hs : IsInternalSetTerm (ω : V) (0 : V) s)
    (ht : IsInternalSetTerm (ω : V) (0 : V) t) :
    InternalSetZFProvable (internalSetImp (internalSetSyntacticSubst s internalSetEmptyName)
      (internalSetImp (internalSetSyntacticSubst t internalSetEmptyName)
        (internalSetRel (0 : V) s t))) := by
  obtain ⟨i,hi,rfl⟩ := hs.exists_fvar_of_zero
  obtain ⟨j,hj,rfl⟩ := ht.exists_fvar_of_zero
  let c : Fin 2 → V := ![i,j]
  have hc : ∀ x, c x ∈ (ω : V) := by simp [c,Fin.forall_fin_succ,hi,hj]
  let φ : Semiformula ℒₛₑₜ (Fin 2) 2 :=
    “y x. (∀ w, w ∉ x) → (∀ w, w ∉ y) → x = y”
  let ψ : Semiformula ℒₛₑₜ (Fin 2) 1 := “x. ∀ w, w ∉ x”
  have hSeed : InternalSetTaitProvable (internalSetZFAxioms : V)
      ({SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
        SetSyntaxQuotation.setRelCode c (∀⁰* φ)} : V) :=
    internalSetZFProvable_emptyNameUniquenessSentence
  have hInst := InternalSetTaitProvable.allClosure_elim_quote c hc φ
    (![(&1 : Semiterm ℒₛₑₜ (Fin 2) 0),&0]) hSeed
  have hCode : SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
      SetSyntaxQuotation.setRelCode c (φ ⇜ ![(&1 : Semiterm ℒₛₑₜ (Fin 2) 0),&0]) =
      internalSetImp
        (internalSetSyntacticSubst (internalSetFvar i) (internalSetEmptyName : V))
        (internalSetImp
          (internalSetSyntacticSubst (internalSetFvar j) (internalSetEmptyName : V))
          (internalSetRel (0 : V) (internalSetFvar i) (internalSetFvar j))) := by
    change SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
      SetSyntaxQuotation.setRelCode c
        ((ψ/[(&0 : Semiterm ℒₛₑₜ (Fin 2) 0)]) ➝
          ((ψ/[(&1 : Semiterm ℒₛₑₜ (Fin 2) 0)]) ➝
            (“&0 = &1” : Semiformula ℒₛₑₜ (Fin 2) 0))) = _
    rw [← internalSetImp_quoteFormula,← internalSetImp_quoteFormula,
      ← internalSetSyntacticSubst_quoteFormulaWithCode c hc
        (&0 : Semiterm ℒₛₑₜ (Fin 2) 0) ψ,
      ← internalSetSyntacticSubst_quoteFormulaWithCode c hc
        (&1 : Semiterm ℒₛₑₜ (Fin 2) 0) ψ]
    rfl
  exact hCode ▸ hInst

/-- Native empty-name uniqueness for arbitrary native term labels,
including labels not represented by an external natural number. -/
theorem internalSetZFNameUnique_emptyName :
    InternalSetNameUnique (internalSetZFAxioms : V) (internalSetEmptyName : V) := by
  intro s t hs ht
  have ha := internalSetEmptyName_formula.mono_free (empty_subset (ω : V))
  have hS := ha.syntacticSubst hs
  have hT := ha.syntacticSubst ht
  have hInst := empty_unique_instance hs ht
  have hInst' : InternalSetTaitProvable (internalSetZFAxioms : V)
      (insert (internalSetImp (internalSetSyntacticSubst s internalSetEmptyName)
        (internalSetImp (internalSetSyntacticSubst t internalSetEmptyName)
          (internalSetRel (0 : V) s t))) ∅) := by
    simpa only [insert_empty_eq] using hInst
  have hFirst := hInst'.imp_expand_context hS
  have hSwap : insert (internalSetNeg (internalSetSyntacticSubst s internalSetEmptyName))
      (insert (internalSetImp (internalSetSyntacticSubst t internalSetEmptyName)
        (internalSetRel (0 : V) s t)) (∅ : V)) =
      insert (internalSetImp (internalSetSyntacticSubst t internalSetEmptyName)
        (internalSetRel (0 : V) s t))
        ({internalSetNeg (internalSetSyntacticSubst s internalSetEmptyName)} : V) := by
    ext q
    simp [or_comm]
  rw [hSwap] at hFirst
  have hSecond := hFirst.imp_expand_context hT
  have hPerm : insert (internalSetNeg (internalSetSyntacticSubst t internalSetEmptyName))
      (insert (internalSetRel (0 : V) s t)
        ({internalSetNeg (internalSetSyntacticSubst s internalSetEmptyName)} : V)) =
      insert (internalSetNeg (internalSetSyntacticSubst s internalSetEmptyName))
        (insert (internalSetNeg (internalSetSyntacticSubst t internalSetEmptyName))
          ({internalSetRel (0 : V) s t} : V)) := by
    ext q
    simp [or_comm,or_left_comm,or_assoc]
  exact hPerm ▸ hSecond

/-- Native theory extensions inherit the same empty-name uniqueness
derivations; no ambient choice assumption is needed. -/
theorem internalSetNameUnique_emptyName_of_zf_subset {T : V}
    (hT : (internalSetZFAxioms : V) ⊆ T) :
    InternalSetNameUnique T (internalSetEmptyName : V) :=
  internalSetZFNameUnique_emptyName.mono hT

end LO.FirstOrder.SetTheory
