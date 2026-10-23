module

public import Foundation.FirstOrder.SetTheory.InternalSetNegation
public import Foundation.FirstOrder.SetTheory.InternalSetFormulaInduction
public import Foundation.FirstOrder.SetTheory.InternalSetSatisfaction

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Native negation preserves the native grammar, including nonstandard
codes and internal finite contexts. The induction predicate is definable. -/
theorem IsInternalSetFormula.neg {X n p : V} (hp : IsInternalSetFormula X n p) :
    IsInternalSetFormula X n (internalSetNeg p) := by
  refine IsInternalSetFormula.induction
    (fun n p ↦ IsInternalSetFormula X n (internalSetNeg p)) (by definability)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hp
  · intro n r t u hn hr ht hu
    rw [internalSetNeg_rel, isInternalSetFormula_nrel_iff]
    exact ⟨hn, hr, ht, hu⟩
  · intro n r t u hn hr ht hu
    rw [internalSetNeg_nrel, isInternalSetFormula_rel_iff]
    exact ⟨hn, hr, ht, hu⟩
  · intro n hn
    rw [internalSetNeg_verum, isInternalSetFormula_falsum_iff]
    exact hn
  · intro n hn
    rw [internalSetNeg_falsum, isInternalSetFormula_verum_iff]
    exact hn
  · intro n p q _hp _hq ihp ihq
    rw [internalSetNeg_and, isInternalSetFormula_or_iff]
    exact ⟨ihp, ihq⟩
  · intro n p q _hp _hq ihp ihq
    rw [internalSetNeg_or, isInternalSetFormula_and_iff]
    exact ⟨ihp, ihq⟩
  · intro n p hn _hp ih
    rw [internalSetNeg_all, isInternalSetFormula_exs_iff]
    exact ⟨hn, ih⟩
  · intro n p hn _hp ih
    rw [internalSetNeg_exs, isInternalSetFormula_all_iff]
    exact ⟨hn, ih⟩

/-- Involution is asserted only on valid native codes, not on the
arbitrary totalized values at malformed objects. -/
theorem internalSetNeg_neg {X n p : V} (hp : IsInternalSetFormula X n p) :
    internalSetNeg (internalSetNeg p) = p := by
  refine IsInternalSetFormula.induction
    (fun _n p ↦ internalSetNeg (internalSetNeg p) = p) (by definability)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hp
  · intro _n r t u _hn _hr _ht _hu
    simp only [internalSetNeg_rel, internalSetNeg_nrel]
  · intro _n r t u _hn _hr _ht _hu
    simp only [internalSetNeg_nrel, internalSetNeg_rel]
  · intro _n _hn
    simp only [internalSetNeg_verum, internalSetNeg_falsum]
  · intro _n _hn
    simp only [internalSetNeg_falsum, internalSetNeg_verum]
  · intro _n p q _hp _hq ihp ihq
    simp only [internalSetNeg_and, internalSetNeg_or, ihp, ihq]
  · intro _n p q _hp _hq ihp ihq
    simp only [internalSetNeg_or, internalSetNeg_and, ihp, ihq]
  · intro _n p _hn _hp ih
    simp only [internalSetNeg_all, internalSetNeg_exs, ih]
  · intro _n p _hn _hp ih
    simp only [internalSetNeg_exs, internalSetNeg_all, ih]

/-- Negation complements native evaluation on every valid code and valid
bound-assignment graph. The free graph remains the evaluator's arbitrary
totalized parameter, so no extra free-assignment hypothesis is needed. -/
theorem internalSetEval_neg {A X ε n v p : V}
    (hv : IsInternalAssignment A n v) (hp : IsInternalSetFormula X n p) :
    InternalSetEval A X ε v (internalSetNeg p) ↔ ¬ InternalSetEval A X ε v p := by
  classical
  have hAll : ∀ v : V, IsInternalAssignment A n v →
      (InternalSetEval A X ε v (internalSetNeg p) ↔ ¬ InternalSetEval A X ε v p) := by
    refine IsInternalSetFormula.induction
      (fun n p ↦ ∀ v : V, IsInternalAssignment A n v →
        (InternalSetEval A X ε v (internalSetNeg p) ↔ ¬ InternalSetEval A X ε v p))
      (by
        apply Language.Definable.all
        apply Language.Definable.imp
        · definability
        · apply Language.Definable.biconditional
          · exact Language.DefinableRel₅.comp (P := InternalSetEval)
              (Language.DefinableFunction.const A)
              (Language.DefinableFunction.const X)
              (Language.DefinableFunction.const ε)
              (Language.DefinableFunction.projection 0)
              (Language.DefinableFunction₁.comp (F := internalSetNeg)
                (Language.DefinableFunction.projection 2))
          · apply Language.Definable.not
            exact Language.DefinableRel₅.comp (P := InternalSetEval)
              (Language.DefinableFunction.const A)
              (Language.DefinableFunction.const X)
              (Language.DefinableFunction.const ε)
              (Language.DefinableFunction.projection 0)
              (Language.DefinableFunction.projection 2))
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hp
    · intro n r t u _hn hr ht hu v hv
      rw [internalSetNeg_rel, internalSetEval_nrel hv hr ht hu,
        internalSetEval_rel hv hr ht hu]
    · intro n r t u _hn hr ht hu v hv
      rw [internalSetNeg_nrel, internalSetEval_rel hv hr ht hu,
        internalSetEval_nrel hv hr ht hu]
      exact not_not.symm
    · intro n _hn v hv
      simp only [internalSetNeg_verum, internalSetEval_falsum, internalSetEval_verum hv, not_true]
    · intro n _hn v hv
      simp only [internalSetNeg_falsum, internalSetEval_verum hv, internalSetEval_falsum, not_false_eq_true]
    · intro n p q hp hq ihp ihq v hv
      rw [internalSetNeg_and, internalSetEval_or hv hp.neg hq.neg,
        internalSetEval_and hv hp hq, ihp v hv, ihq v hv]
      tauto
    · intro n p q hp hq ihp ihq v hv
      rw [internalSetNeg_or, internalSetEval_and hv hp.neg hq.neg,
        internalSetEval_or hv hp hq, ihp v hv, ihq v hv]
      tauto
    · intro n p _hn hp ih v hv
      rw [internalSetNeg_all, internalSetEval_exs hv hp.neg, internalSetEval_all hv hp]
      constructor
      · rintro ⟨a, ha, hNeg⟩ hEvery
        exact ((ih _ (hv.prepend ha)).mp hNeg) (hEvery a ha)
      · intro hNot
        push_neg at hNot
        obtain ⟨a, ha, hFalse⟩ := hNot
        exact ⟨a, ha, (ih _ (hv.prepend ha)).mpr hFalse⟩
    · intro n p _hn hp ih v hv
      rw [internalSetNeg_exs, internalSetEval_all hv hp.neg, internalSetEval_exs hv hp]
      constructor
      · intro hEvery hSome
        obtain ⟨a, ha, hTrue⟩ := hSome
        exact ((ih _ (hv.prepend ha)).mp (hEvery a ha)) hTrue
      · intro hNot a ha
        apply (ih _ (hv.prepend ha)).mpr
        intro hTrue
        exact hNot ⟨a, ha, hTrue⟩
  exact hAll v hv

theorem IsInternalSetSentence.neg {p : V} (hp : IsInternalSetSentence p) :
    IsInternalSetSentence (internalSetNeg p) :=
  (show IsInternalSetFormula (∅ : V) (0 : V) p from hp).neg

/-- Sentence satisfaction is complemented even for an empty carrier. -/
theorem internalSetSatisfies_neg {A p : V} (hp : IsInternalSetSentence p) :
    internalSetSatisfies A (internalSetNeg p) ↔ ¬ internalSetSatisfies A p :=
  internalSetEval_neg (IsInternalAssignment.empty A) hp

end LO.FirstOrder.SetTheory

