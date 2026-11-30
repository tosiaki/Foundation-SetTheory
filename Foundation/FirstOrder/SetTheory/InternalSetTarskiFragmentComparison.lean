module

public import Foundation.FirstOrder.SetTheory.ConstructibleNativeOneQuantifierReflection
public import Foundation.FirstOrder.SetTheory.InternalSetFormulaInduction
public import Foundation.FirstOrder.SetTheory.TransitiveSetCardinality

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Local Tarski clauses, only for parents belonging to the fragment D.
The quantifier ranges over the class C. R takes a bound-variable tuple
and a formula code; the free environment ε is held fixed. -/
structure NativeFragmentClausesAt (C : V → Prop) (R : V → V → Prop) (D X ε n v : V) : Prop where
  rel : ∀ r ∈ (2 : V), ∀ t u, IsInternalSetTerm X n t → IsInternalSetTerm X n u →
    internalSetRel r t u ∈ D → (R v (internalSetRel r t u) ↔ InternalSetAtomicTruth ε v r t u)
  nrel : ∀ r ∈ (2 : V), ∀ t u, IsInternalSetTerm X n t → IsInternalSetTerm X n u →
    internalSetNRel r t u ∈ D → (R v (internalSetNRel r t u) ↔ ¬ InternalSetAtomicTruth ε v r t u)
  verum : internalSetVerum ∈ D → R v internalSetVerum
  falsum : internalSetFalsum ∈ D → ¬ R v internalSetFalsum
  conj : ∀ p q, IsInternalSetFormula X n p → IsInternalSetFormula X n q →
    internalSetAnd p q ∈ D → (R v (internalSetAnd p q) ↔ R v p ∧ R v q)
  disj : ∀ p q, IsInternalSetFormula X n p → IsInternalSetFormula X n q →
    internalSetOr p q ∈ D → (R v (internalSetOr p q) ↔ R v p ∨ R v q)
  all : ∀ p, IsInternalSetFormula X (succ n) p → internalSetAll p ∈ D →
    (R v (internalSetAll p) ↔ ∀ w : V, C w → R (internalSetIntrinsicPrepend w v) p)
  exs : ∀ p, IsInternalSetFormula X (succ n) p → internalSetExs p ∈ D →
    (R v (internalSetExs p) ↔ ∃ w : V, C w ∧ R (internalSetIntrinsicPrepend w v) p)

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem pair_parts {D a b : V} (hD : IsTransitive D) (h : ⟨a,b⟩ₖ ∈ D) : a ∈ D ∧ b ∈ D :=
  kpair_components_mem_of_mem_transitive (U := {x : V | x ∈ D}) (fun x hx y hy ↦ hD.transitive x hx y hy) h

/-- A trace on the small set of pairs (tuple,formula) suffices. In particular
the ambient candidate and class need not be definable in pure set theory.
The two closure requirements are for witnesses and for counterexamples. -/
theorem nativeFragment_agrees_of_witness_closure
    {A D X ε T : V} (hD : IsTransitive D) (C : V → Prop) (R : V → V → Prop)
    (hAC : ∀ w ∈ A, C w)
    (hTrace : ∀ p ∈ D, ∀ n v : V, IsInternalAssignment A n v → (⟨v,p⟩ₖ ∈ T ↔ R v p))
    (hLaw : ∀ n v, IsInternalAssignment A n v → NativeFragmentClausesAt C R D X ε n v)
    (hFind : ∀ p ∈ D, ∀ n v : V, IsInternalAssignment A n v →
      ((∃ w : V, C w ∧ R (internalSetIntrinsicPrepend w v) p) →
        ∃ w ∈ A, R (internalSetIntrinsicPrepend w v) p) ∧
      ((∃ w : V, C w ∧ ¬ R (internalSetIntrinsicPrepend w v) p) →
        ∃ w ∈ A, ¬ R (internalSetIntrinsicPrepend w v) p))
    {n p v : V} (hp : IsInternalSetFormula X n p) (hDp : p ∈ D) (hv : IsInternalAssignment A n v) :
    R v p ↔ InternalSetEval A X ε v p := by
  let Q (n p : V) := p ∈ D → ∀ v, IsInternalAssignment A n v →
    (⟨v,p⟩ₖ ∈ T ↔ InternalSetEval A X ε v p)
  have hQ : ℒₛₑₜ-relation[V] Q := by
    unfold Q
    apply Language.Definable.imp
    · definability
    apply Language.Definable.all
    apply Language.Definable.imp
    · definability
    apply Language.Definable.biconditional
    · definability
    · exact Language.DefinableRel₅.comp (P := InternalSetEval) (.const A) (.const X) (.const ε)
        (.projection 0) (.projection 2)
  have useIH {i q : V} (ih : Q i q) (hq : q ∈ D) (u : V) (hu : IsInternalAssignment A i u) :
      R u q ↔ InternalSetEval A X ε u q := (hTrace q hq i u hu).symm.trans (ih hq u hu)
  apply useIH (i := n) (q := p) _ hDp v hv
  refine IsInternalSetFormula.induction Q hQ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hp
  · intro n r t u _ hr ht hu hD' v hv
    exact (hTrace _ hD' _ v hv).trans (((hLaw _ v hv).rel r hr t u ht hu hD').trans (internalSetEval_rel hv hr ht hu).symm)
  · intro n r t u _ hr ht hu hD' v hv
    exact (hTrace _ hD' _ v hv).trans (((hLaw _ v hv).nrel r hr t u ht hu hD').trans (internalSetEval_nrel hv hr ht hu).symm)
  · intro n _ hD' v hv
    exact (hTrace _ hD' _ v hv).trans (iff_of_true ((hLaw _ v hv).verum hD') (internalSetEval_verum hv))
  · intro n _ hD' v hv
    exact (hTrace _ hD' _ v hv).trans (iff_of_false ((hLaw _ v hv).falsum hD') (internalSetEval_falsum A X ε v))
  · intro n p q hp hq ih jh hd v hv
    have h := pair_parts hD (pair_parts hD hd).2
    exact (hTrace _ hd _ v hv).trans (((hLaw _ v hv).conj p q hp hq hd).trans
      ((and_congr (useIH ih h.1 v hv) (useIH jh h.2 v hv)).trans (internalSetEval_and hv hp hq).symm))
  · intro n p q hp hq ih jh hd v hv
    have h := pair_parts hD (pair_parts hD hd).2
    exact (hTrace _ hd _ v hv).trans (((hLaw _ v hv).disj p q hp hq hd).trans
      ((or_congr (useIH ih h.1 v hv) (useIH jh h.2 v hv)).trans (internalSetEval_or hv hp hq).symm))
  · intro n p _ hp ih hd v hv
    have h := (pair_parts hD hd).2
    refine (hTrace _ hd _ v hv).trans (((hLaw _ v hv).all p hp hd).trans ?_)
    rw [internalSetEval_all hv hp]
    have he (w : V) (hw : w ∈ A) : R (internalSetIntrinsicPrepend w v) p ↔
        InternalSetEval A X ε (assignmentPrepend A n w v) p := by
      rw [internalSetIntrinsicPrepend_eq hv hw]
      exact useIH ih h _ (hv.prepend hw)
    constructor
    · exact fun H w hw ↦ (he w hw).mp (H w (hAC w hw))
    · intro H w hw
      by_contra hn
      obtain ⟨u,hu,hnot⟩ := (hFind p h n v hv).2 ⟨w,hw,hn⟩
      exact hnot ((he u hu).mpr (H u hu))
  · intro n p _ hp ih hd v hv
    have h := (pair_parts hD hd).2
    refine (hTrace _ hd _ v hv).trans (((hLaw _ v hv).exs p hp hd).trans ?_)
    rw [internalSetEval_exs hv hp]
    constructor
    · intro H
      obtain ⟨w,hw,hR⟩ := (hFind p h n v hv).1 H
      exact ⟨w,hw,(useIH ih h _ (hv.prepend hw)).mp ((internalSetIntrinsicPrepend_eq hv hw) ▸ hR)⟩
    · rintro ⟨w,hw,hv'⟩
      exact ⟨w,hAC w hw,(internalSetIntrinsicPrepend_eq hv hw).symm ▸ ((useIH ih h _ (hv.prepend hw)).mpr hv')⟩

end LO.FirstOrder.SetTheory
