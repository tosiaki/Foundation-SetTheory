module

public import Foundation.FirstOrder.SetTheory.InternalSetSubstitutionQuotation
public import Foundation.FirstOrder.SetTheory.InternalSetSubstitutionSemantics

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- Identity substitution for native natural-number free names. -/
noncomputable def internalSetFreeIdentityMap : V :=
  {p ∈ (ω : V) ×ˢ internalSetTerms (ω : V) (0 : V); kpair.π₂ p = internalSetFvar (kpair.π₁ p)}

/-- Free-name shift, distinct from the bound-index term shift. -/
noncomputable def internalSetFreeShiftMap : V :=
  {p ∈ (ω : V) ×ˢ internalSetTerms (ω : V) (0 : V);
    kpair.π₂ p = internalSetFvar (succ (kpair.π₁ p))}

instance internalSetFreeIdentityMap.definable :
    Language.DefinableFunction₀ ℒₛₑₜ (internalSetFreeIdentityMap : V) := by
  have hd : ℒₛₑₜ-predicate[V] (fun w ↦ ∀ p,
      p ∈ w ↔ p ∈ (ω : V) ×ˢ internalSetTerms (ω : V) (0 : V) ∧
        kpair.π₂ p = internalSetFvar (kpair.π₁ p)) := by definability
  change ℒₛₑₜ-predicate[V] (fun w ↦ w = (internalSetFreeIdentityMap : V))
  apply hd.of_iff
  intro w
  simp only [mem_ext_iff, internalSetFreeIdentityMap, mem_sep_iff]

instance internalSetFreeShiftMap.definable :
    Language.DefinableFunction₀ ℒₛₑₜ (internalSetFreeShiftMap : V) := by
  have hd : ℒₛₑₜ-predicate[V] (fun w ↦ ∀ p,
      p ∈ w ↔ p ∈ (ω : V) ×ˢ internalSetTerms (ω : V) (0 : V) ∧
        kpair.π₂ p = internalSetFvar (succ (kpair.π₁ p))) := by definability
  change ℒₛₑₜ-predicate[V] (fun w ↦ w = (internalSetFreeShiftMap : V))
  apply hd.of_iff
  intro w
  simp only [mem_ext_iff, internalSetFreeShiftMap, mem_sep_iff]

@[simp] theorem kpair_mem_internalSetFreeIdentityMap {i t : V} :
    ⟨i, t⟩ₖ ∈ (internalSetFreeIdentityMap : V) ↔
      (i ∈ (ω : V) ∧ t ∈ internalSetTerms (ω : V) (0 : V)) ∧ t = internalSetFvar i := by
  simp only [internalSetFreeIdentityMap, mem_sep_iff, kpair_mem_iff,
    kpair.π₁_kpair, kpair.π₂_kpair]

@[simp] theorem kpair_mem_internalSetFreeShiftMap {i t : V} :
    ⟨i, t⟩ₖ ∈ (internalSetFreeShiftMap : V) ↔
      (i ∈ (ω : V) ∧ t ∈ internalSetTerms (ω : V) (0 : V)) ∧ t = internalSetFvar (succ i) := by
  simp only [internalSetFreeShiftMap, mem_sep_iff, kpair_mem_iff,
    kpair.π₁_kpair, kpair.π₂_kpair]

theorem internalSetFreeIdentityMap_mem_function :
    (internalSetFreeIdentityMap : V) ∈ internalSetTerms (ω : V) (0 : V) ^ (ω : V) := by
  apply mem_function.intro sep_subset
  intro i hi
  refine ⟨internalSetFvar i, kpair_mem_internalSetFreeIdentityMap.mpr
    ⟨⟨hi, mem_internalSetTerms.mpr
      (isInternalSetTerm_fvar_iff.mpr ⟨zero_mem_ω, hi⟩)⟩, rfl⟩, ?_⟩
  intro t ht
  exact (kpair_mem_internalSetFreeIdentityMap.mp ht).2

theorem internalSetFreeShiftMap_mem_function :
    (internalSetFreeShiftMap : V) ∈ internalSetTerms (ω : V) (0 : V) ^ (ω : V) := by
  apply mem_function.intro sep_subset
  intro i hi
  refine ⟨internalSetFvar (succ i), kpair_mem_internalSetFreeShiftMap.mpr
    ⟨⟨hi, mem_internalSetTerms.mpr
      (isInternalSetTerm_fvar_iff.mpr ⟨zero_mem_ω, ω_succ_closed hi⟩)⟩, rfl⟩, ?_⟩
  intro t ht
  exact (kpair_mem_internalSetFreeShiftMap.mp ht).2

theorem internalSetFreeIdentityMap_value {i : V} (hi : i ∈ (ω : V)) :
    (internalSetFreeIdentityMap : V) ‘ i = internalSetFvar i :=
  value_eq_of_kpair_mem internalSetFreeIdentityMap_mem_function
    (kpair_mem_internalSetFreeIdentityMap.mpr
      ⟨⟨hi, mem_internalSetTerms.mpr
        (isInternalSetTerm_fvar_iff.mpr ⟨zero_mem_ω, hi⟩)⟩, rfl⟩)

theorem internalSetFreeShiftMap_value {i : V} (hi : i ∈ (ω : V)) :
    (internalSetFreeShiftMap : V) ‘ i = internalSetFvar (succ i) :=
  value_eq_of_kpair_mem internalSetFreeShiftMap_mem_function
    (kpair_mem_internalSetFreeShiftMap.mpr
      ⟨⟨hi, mem_internalSetTerms.mpr
        (isInternalSetTerm_fvar_iff.mpr ⟨zero_mem_ω, ω_succ_closed hi⟩)⟩, rfl⟩)

/-- The one-entry bound substitution, valid also for arbitrary native t. -/
noncomputable def internalSetBoundSingletonMap (t : V) : V := {⟨(0 : V), t⟩ₖ}

instance internalSetBoundSingletonMap.definable :
    ℒₛₑₜ-function₁[V] internalSetBoundSingletonMap := by
  unfold internalSetBoundSingletonMap
  definability

@[simp] theorem kpair_mem_internalSetBoundSingletonMap {t i u : V} :
    ⟨i, u⟩ₖ ∈ internalSetBoundSingletonMap t ↔ i = (0 : V) ∧ u = t := by
  simp only [internalSetBoundSingletonMap, mem_singleton_iff, kpair_iff]

theorem internalSetBoundSingletonMap_mem_function {t : V}
    (ht : IsInternalSetTerm (ω : V) (0 : V) t) :
    internalSetBoundSingletonMap t ∈ internalSetTerms (ω : V) (0 : V) ^ (1 : V) := by
  apply mem_function.intro
  · intro p hp
    have he : p = ⟨(0 : V), t⟩ₖ := mem_singleton_iff.mp hp
    subst p
    exact kpair_mem_iff.mpr ⟨by simp [one_def, zero_def], mem_internalSetTerms.mpr ht⟩
  · intro i hi
    have hi0 : i = (0 : V) := by simpa only [one_def, mem_singleton_iff] using hi
    subst i
    refine ⟨t, kpair_mem_internalSetBoundSingletonMap.mpr ⟨rfl, rfl⟩, ?_⟩
    intro u hu
    exact (kpair_mem_internalSetBoundSingletonMap.mp hu).2

theorem internalSetBoundSingletonMap_value (t : V) :
    (internalSetBoundSingletonMap t) ‘ (0 : V) = t := by
  letI : IsFunction (internalSetBoundSingletonMap t) := by
    unfold internalSetBoundSingletonMap
    infer_instance
  exact value_eq_of_kpair_mem (IsFunction.mem_function _)
    (kpair_mem_internalSetBoundSingletonMap.mpr ⟨rfl, rfl⟩)

variable [V ⊧ₘ* 𝗭𝗙]

/-- Shift every free natural-number name in an open, zero-bound-context code. -/
noncomputable def internalSetSyntacticShift (p : V) : V :=
  internalSetSubst ω 0 ∅ internalSetFreeShiftMap p

/-- Open the sole bound variable as free name zero, shifting old free names. -/
noncomputable def internalSetSyntacticFree (p : V) : V :=
  internalSetSubst ω 0 (internalSetBoundSingletonMap (internalSetFvar (0 : V)))
    internalSetFreeShiftMap p

/-- Substitute a native zero-context term for the sole bound variable. -/
noncomputable def internalSetSyntacticSubst (t p : V) : V :=
  internalSetSubst ω 0 (internalSetBoundSingletonMap t) internalSetFreeIdentityMap p

instance internalSetSyntacticShift.definable :
    ℒₛₑₜ-function₁[V] internalSetSyntacticShift := by
  unfold internalSetSyntacticShift
  exact Language.DefinableFunction₅.comp (F := internalSetSubst)
    (Language.DefinableFunction.const (ω : V)) (Language.DefinableFunction.const (0 : V))
    (Language.DefinableFunction.const (∅ : V))
    (Language.DefinableFunction.const (internalSetFreeShiftMap : V))
    (Language.DefinableFunction.projection 0)

instance internalSetSyntacticFree.definable :
    ℒₛₑₜ-function₁[V] internalSetSyntacticFree := by
  unfold internalSetSyntacticFree
  exact Language.DefinableFunction₅.comp (F := internalSetSubst)
    (Language.DefinableFunction.const (ω : V)) (Language.DefinableFunction.const (0 : V))
    (Language.DefinableFunction.const (internalSetBoundSingletonMap (internalSetFvar (0 : V))))
    (Language.DefinableFunction.const (internalSetFreeShiftMap : V))
    (Language.DefinableFunction.projection 0)

instance internalSetSyntacticSubst.definable :
    ℒₛₑₜ-function₂[V] internalSetSyntacticSubst := by
  unfold internalSetSyntacticSubst
  exact Language.DefinableFunction₅.comp (F := internalSetSubst)
    (Language.DefinableFunction.const (ω : V)) (Language.DefinableFunction.const (0 : V))
    (Language.DefinableFunction₁.comp (F := internalSetBoundSingletonMap)
      (Language.DefinableFunction.projection 0))
    (Language.DefinableFunction.const (internalSetFreeIdentityMap : V))
    (Language.DefinableFunction.projection 1)

theorem IsInternalSetFormula.syntacticShift {p : V}
    (hp : IsInternalSetFormula (ω : V) (0 : V) p) :
    IsInternalSetFormula (ω : V) (0 : V) (internalSetSyntacticShift p) :=
  hp.subst zero_mem_ω (IsInternalAssignment.empty (internalSetTerms (ω : V) (0 : V))).2
    internalSetFreeShiftMap_mem_function

theorem IsInternalSetFormula.syntacticFree {p : V}
    (hp : IsInternalSetFormula (ω : V) (1 : V) p) :
    IsInternalSetFormula (ω : V) (0 : V) (internalSetSyntacticFree p) :=
  hp.subst zero_mem_ω
    (internalSetBoundSingletonMap_mem_function
      (isInternalSetTerm_fvar_iff.mpr ⟨zero_mem_ω, zero_mem_ω⟩))
    internalSetFreeShiftMap_mem_function

theorem IsInternalSetFormula.syntacticSubst {p t : V}
    (hp : IsInternalSetFormula (ω : V) (1 : V) p)
    (ht : IsInternalSetTerm (ω : V) (0 : V) t) :
    IsInternalSetFormula (ω : V) (0 : V) (internalSetSyntacticSubst t p) :=
  hp.subst zero_mem_ω (internalSetBoundSingletonMap_mem_function ht)
    internalSetFreeIdentityMap_mem_function

/-- Exact agreement with external free-variable shift. -/
theorem internalSetSyntacticShift_quoteFormula (φ : SyntacticFormula ℒₛₑₜ) :
    internalSetSyntacticShift
      (SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
        SetSyntaxQuotation.setRelCode (fun i : ℕ ↦ (i : V)) φ) =
      SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
        SetSyntaxQuotation.setRelCode (fun i : ℕ ↦ (i : V)) (Rewriting.shift φ) := by
  have hR : IsInternalSetRewQuotation (ω : V) (ω : V) (0 : V)
      (fun i : ℕ ↦ (i : V)) (fun i : ℕ ↦ (i : V))
      (Rew.shift : SyntacticRew ℒₛₑₜ 0 0) (∅ : V) internalSetFreeShiftMap := by
    refine ⟨ofNat_mem_ω, (IsInternalAssignment.empty (internalSetTerms (ω : V) (0 : V))).2,
      internalSetFreeShiftMap_mem_function, ?_, ?_⟩
    · intro i
      exact Fin.elim0 i
    · intro i
      rw [internalSetFreeShiftMap_value (ofNat_mem_ω i), Rew.shift_fvar, quoteSetTerm_fvar]
      rfl
  exact internalSetSubst_quoteFormula _ _ Rew.shift zero_mem_ω hR φ

/-- Exact agreement with opening the sole bound variable. -/
theorem internalSetSyntacticFree_quoteFormula (φ : SyntacticSemiformula ℒₛₑₜ 1) :
    internalSetSyntacticFree
      (SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
        SetSyntaxQuotation.setRelCode (fun i : ℕ ↦ (i : V)) φ) =
      SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
        SetSyntaxQuotation.setRelCode (fun i : ℕ ↦ (i : V)) (Rewriting.free φ) := by
  have hR : IsInternalSetRewQuotation (ω : V) (ω : V) (0 : V)
      (fun i : ℕ ↦ (i : V)) (fun i : ℕ ↦ (i : V))
      (Rew.free : SyntacticRew ℒₛₑₜ 1 0)
      (internalSetBoundSingletonMap (internalSetFvar (0 : V))) internalSetFreeShiftMap := by
    refine ⟨ofNat_mem_ω, internalSetBoundSingletonMap_mem_function
      (isInternalSetTerm_fvar_iff.mpr ⟨zero_mem_ω, zero_mem_ω⟩),
      internalSetFreeShiftMap_mem_function, ?_, ?_⟩
    · intro i
      have hi : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.isLt)
      subst i
      simp only [Fin.val_zero, cast_zero_def, internalSetBoundSingletonMap_value,
        Rew.free_bvar_last_zero, quoteSetTerm_fvar]
    · intro i
      rw [internalSetFreeShiftMap_value (ofNat_mem_ω i), Rew.free_fvar, quoteSetTerm_fvar]
      rfl
  exact internalSetSubst_quoteFormula _ _ Rew.free zero_mem_ω hR φ

/-- Exact agreement with external one-bound-variable term substitution. -/
theorem internalSetSyntacticSubst_quoteFormula
    (t : SyntacticTerm ℒₛₑₜ) (φ : SyntacticSemiformula ℒₛₑₜ 1) :
    internalSetSyntacticSubst
      (SetSyntaxQuotation.quoteTerm SetSyntaxQuotation.setFuncCode (fun i : ℕ ↦ (i : V)) t)
      (SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
        SetSyntaxQuotation.setRelCode (fun i : ℕ ↦ (i : V)) φ) =
      SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
        SetSyntaxQuotation.setRelCode (fun i : ℕ ↦ (i : V)) (φ/[t]) := by
  have ht := IsInternalSetTerm.quoteTerm (fun i : ℕ ↦ (i : V)) ofNat_mem_ω t
  have hR : IsInternalSetRewQuotation (ω : V) (ω : V) (0 : V)
      (fun i : ℕ ↦ (i : V)) (fun i : ℕ ↦ (i : V))
      (Rew.subst ![t] : SyntacticRew ℒₛₑₜ 1 0)
      (internalSetBoundSingletonMap
        (SetSyntaxQuotation.quoteTerm SetSyntaxQuotation.setFuncCode (fun i : ℕ ↦ (i : V)) t))
      internalSetFreeIdentityMap := by
    refine ⟨ofNat_mem_ω, internalSetBoundSingletonMap_mem_function ht,
      internalSetFreeIdentityMap_mem_function, ?_, ?_⟩
    · intro i
      have hi : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.isLt)
      subst i
      simp only [Fin.val_zero, cast_zero_def, internalSetBoundSingletonMap_value,
        Rew.subst_bvar, Matrix.cons_val_zero]
    · intro i
      rw [internalSetFreeIdentityMap_value (ofNat_mem_ω i), Rew.subst_fvar, quoteSetTerm_fvar]
  exact internalSetSubst_quoteFormula _ _ (Rew.subst ![t]) zero_mem_ω hR φ

end LO.FirstOrder.SetTheory

