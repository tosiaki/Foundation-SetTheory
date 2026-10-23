module

public import Foundation.FirstOrder.SetTheory.InternalSetEvaluation
public import Foundation.FirstOrder.SetTheory.InternalSetFormulaInduction
public import Foundation.FirstOrder.SetTheory.InternalSetFreeBounds

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- Term values depend only on the free names permitted by their grammar.
The raw free graphs need not themselves be assignments. -/
theorem IsInternalSetTerm.value_eq_of_free_agree {X n t ε ζ v : V}
    (ht : IsInternalSetTerm X n t)
    (hAgree : ∀ i ∈ X, ε ‘ i = ζ ‘ i) :
    internalSetTermValue ε v t = internalSetTermValue ζ v t := by
  rcases ht.2 with ⟨i,_hi,rfl⟩ | ⟨i,hi,rfl⟩
  · simp only [internalSetTermValue_bvar]
  · simp only [internalSetTermValue_fvar,hAgree i hi]

variable [V ⊧ₘ* 𝗭𝗙]

/-- Enlarging the grammar's free-name context does not change truth when
the raw free graphs agree on the old context. Native definable formula
induction covers arbitrary internal codes and binder depths. -/
theorem internalSetEval_mono_free {A X Y ε ζ n v p : V}
    (hp : IsInternalSetFormula X n p) (hXY : X ⊆ Y)
    (hv : IsInternalAssignment A n v)
    (hAgree : ∀ i ∈ X, ε ‘ i = ζ ‘ i) :
    InternalSetEval A X ε v p ↔ InternalSetEval A Y ζ v p := by
  have hAll : ∀ v, IsInternalAssignment A n v →
      (InternalSetEval A X ε v p ↔ InternalSetEval A Y ζ v p) := by
    refine IsInternalSetFormula.induction
      (fun n p ↦ ∀ v, IsInternalAssignment A n v →
        (InternalSetEval A X ε v p ↔ InternalSetEval A Y ζ v p))
      (by
        apply Language.Definable.all
        apply Language.Definable.imp
        · definability
        · apply Language.Definable.biconditional
          · exact Language.DefinableRel₅.comp (P := InternalSetEval)
              (Language.DefinableFunction.const A) (Language.DefinableFunction.const X)
              (Language.DefinableFunction.const ε) (Language.DefinableFunction.projection 0)
              (Language.DefinableFunction.projection 2)
          · exact Language.DefinableRel₅.comp (P := InternalSetEval)
              (Language.DefinableFunction.const A) (Language.DefinableFunction.const Y)
              (Language.DefinableFunction.const ζ) (Language.DefinableFunction.projection 0)
              (Language.DefinableFunction.projection 2))
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hp
    · intro n r t u _hn hr ht hu v hv
      rw [internalSetEval_rel hv hr ht hu,
        internalSetEval_rel hv hr (ht.mono_free hXY) (hu.mono_free hXY)]
      unfold InternalSetAtomicTruth
      rw [ht.value_eq_of_free_agree hAgree,hu.value_eq_of_free_agree hAgree]
    · intro n r t u _hn hr ht hu v hv
      rw [internalSetEval_nrel hv hr ht hu,
        internalSetEval_nrel hv hr (ht.mono_free hXY) (hu.mono_free hXY)]
      unfold InternalSetAtomicTruth
      rw [ht.value_eq_of_free_agree hAgree,hu.value_eq_of_free_agree hAgree]
    · intro n _hn v hv
      exact iff_of_true (internalSetEval_verum hv) (internalSetEval_verum hv)
    · intro n _hn v _hv
      simp only [internalSetEval_falsum]
    · intro n p q hp hq ihp ihq v hv
      rw [internalSetEval_and hv hp hq,
        internalSetEval_and hv (hp.mono_free hXY) (hq.mono_free hXY),
        ihp v hv,ihq v hv]
    · intro n p q hp hq ihp ihq v hv
      rw [internalSetEval_or hv hp hq,
        internalSetEval_or hv (hp.mono_free hXY) (hq.mono_free hXY),
        ihp v hv,ihq v hv]
    · intro n p _hn hp ih v hv
      rw [internalSetEval_all hv hp,internalSetEval_all hv (hp.mono_free hXY)]
      exact forall_congr' (fun a ↦ forall_congr' (fun ha ↦ ih _ (hv.prepend ha)))
    · intro n p _hn hp ih v hv
      rw [internalSetEval_exs hv hp,internalSetEval_exs hv (hp.mono_free hXY)]
      exact exists_congr (fun a ↦ and_congr_right (fun ha ↦ ih _ (hv.prepend ha)))
  exact hAll v hv

end LO.FirstOrder.SetTheory
