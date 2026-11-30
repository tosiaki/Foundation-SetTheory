module

public import Foundation.FirstOrder.SetTheory.InternalSetEvaluationDefinitions
public import Foundation.FirstOrder.SetTheory.InternalSetFormulaInduction
public import Foundation.FirstOrder.SetTheory.InternalSetZFProofQuotation

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- Tarski clauses for a graph of truth assignments. The guard on assignments
is needed even for the truth constant when the carrier is empty. -/
def internalSetTarskiLaws (F : Semisentence ℒₛₑₜ 5) : Sentence ℒₛₑₜ := f“
  ∀ A X E n, n ∈ !isω → ∀ v ∈ !function.dfn A n,
    (∀ r ∈ !((SetCodeExpr.nat 2).name), ∀ t u,
      !IsInternalSetTerm.dfn X n t → !IsInternalSetTerm.dfn X n u →
      ((v ∈ !F A X E (!internalSetRel.dfn r t u) ↔ !InternalSetAtomicTruth.dfn E v r t u) ∧
       (v ∈ !F A X E (!internalSetNRel.dfn r t u) ↔ ¬ !InternalSetAtomicTruth.dfn E v r t u))) ∧
    (v ∈ !F A X E (!internalSetVerum.dfn) ∧ v ∉ !F A X E (!internalSetFalsum.dfn)) ∧
    (∀ p q, !IsInternalSetFormula.dfn X n p → !IsInternalSetFormula.dfn X n q →
      ((v ∈ !F A X E (!internalSetAnd.dfn p q) ↔ (v ∈ !F A X E p ∧ v ∈ !F A X E q)) ∧
       (v ∈ !F A X E (!internalSetOr.dfn p q) ↔ (v ∈ !F A X E p ∨ v ∈ !F A X E q)))) ∧
    (∀ p, !IsInternalSetFormula.dfn X (!succ.dfn n) p →
      ((v ∈ !F A X E (!internalSetAll.dfn p) ↔ ∀ x ∈ A, !assignmentPrepend.dfn A n x v ∈ !F A X E p) ∧
       (v ∈ !F A X E (!internalSetExs.dfn p) ↔ ∃ x ∈ A, !assignmentPrepend.dfn A n x v ∈ !F A X E p)))”

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Relativized to typed formulas and admissible assignments, so no condition
on unrelated sets returned by a candidate implementation is needed. -/
def IsInternalSetTarskiEvaluation (F : V → V → V → V → V) : Prop :=
  ∀ A X E n v : V, IsInternalAssignment A n v →
    (∀ r ∈ (2 : V), ∀ t u : V, IsInternalSetTerm X n t → IsInternalSetTerm X n u →
      ((v ∈ F A X E (internalSetRel r t u) ↔ InternalSetAtomicTruth E v r t u) ∧
       (v ∈ F A X E (internalSetNRel r t u) ↔ ¬ InternalSetAtomicTruth E v r t u))) ∧
    (v ∈ F A X E internalSetVerum ∧ v ∉ F A X E internalSetFalsum) ∧
    (∀ p q : V, IsInternalSetFormula X n p → IsInternalSetFormula X n q →
      ((v ∈ F A X E (internalSetAnd p q) ↔ v ∈ F A X E p ∧ v ∈ F A X E q) ∧
       (v ∈ F A X E (internalSetOr p q) ↔ v ∈ F A X E p ∨ v ∈ F A X E q))) ∧
    (∀ p : V, IsInternalSetFormula X (succ n) p →
      ((v ∈ F A X E (internalSetAll p) ↔ ∀ x ∈ A, assignmentPrepend A n x v ∈ F A X E p) ∧
       (v ∈ F A X E (internalSetExs p) ↔ ∃ x ∈ A, assignmentPrepend A n x v ∈ F A X E p)))

theorem models_internalSetTarskiLaws (Φ : Semisentence ℒₛₑₜ 5) (F : V → V → V → V → V)
    [ℒₛₑₜ-function₄[V] F via Φ] :
    V ⊧ₘ internalSetTarskiLaws Φ ↔ IsInternalSetTarskiEvaluation F := by
  have hAtom (e : Fin 10 → V) :
      V ⊧/e (InternalSetAtomicTruth.dfn.nestFormulae
        ![“#0 = #8”,“#0 = #5”,“#0 = #3”,“#0 = #2”,“#0 = #1”]) ↔
        InternalSetAtomicTruth (e 7) (e 4) (e 2) (e 1) (e 0) := by
    rw [Semiformula.eval_nestFormulae_of_eq ![e 7,e 4,e 2,e 1,e 0] (by simp [Fin.forall_fin_succ])]
    simp
  simp [internalSetTarskiLaws,models_iff,IsInternalSetTarskiEvaluation,IsInternalAssignment,hAtom]
  constructor
  · intro h A X E n v hn hv
    exact h A X E n hn v hv
  · intro h A X E n hn v hv
    exact h A X E n v hn hv

theorem isInternalSetTarskiEvaluation_truthAssignments :
    IsInternalSetTarskiEvaluation (internalSetTruthAssignments (V := V)) := by
  intro A X E n v hv
  exact ⟨fun _ hr _ _ ht hu ↦
      ⟨internalSetEval_rel hv hr ht hu,internalSetEval_nrel hv hr ht hu⟩,
    ⟨internalSetEval_verum hv,internalSetEval_falsum A X E v⟩,
    fun _ _ hp hq ↦ ⟨internalSetEval_and hv hp hq,internalSetEval_or hv hp hq⟩,
    fun _ hp ↦ ⟨internalSetEval_all hv hp,internalSetEval_exs hv hp⟩⟩

theorem zf_proves_internalSetEval_tarskiLaws :
    𝗭𝗙 ⊢ internalSetTarskiLaws internalSetTruthAssignments.dfn := by
  apply provable_of_models.{0} 𝗭𝗙
  intro M _ _ _
  letI : M ⊧ₘ* 𝗭 := models_of_subtheory (inferInstanceAs (M ⊧ₘ* 𝗭𝗙))
  exact (models_internalSetTarskiLaws _ internalSetTruthAssignments).mpr
    isInternalSetTarskiEvaluation_truthAssignments

/-- Characterization by the eight typed clauses. The induction runs on the
model's own syntax, not on an external list of standard formulas. -/
theorem IsInternalSetTarskiEvaluation.agrees {F : V → V → V → V → V}
    (h : IsInternalSetTarskiEvaluation F) (hF : ℒₛₑₜ-function₄[V] F)
    {A X E n v p : V} (hp : IsInternalSetFormula X n p) (hv : IsInternalAssignment A n v) :
    v ∈ F A X E p ↔ InternalSetEval A X E v p := by
  letI := hF
  let G := F A X E
  letI : ℒₛₑₜ-function₁[V] G := Language.DefinableFunction₄.comp (F := F)
    (.const A) (.const X) (.const E) (.projection 0)
  suffices ∀ v : V, IsInternalAssignment A n v → (v ∈ G p ↔ InternalSetEval A X E v p) from this v hv
  refine IsInternalSetFormula.induction (fun n p ↦ ∀ v : V, IsInternalAssignment A n v →
    (v ∈ G p ↔ InternalSetEval A X E v p))
    (by
      apply Language.Definable.all
      apply Language.Definable.imp
      · definability
      apply Language.Definable.biconditional
      · definability
      · exact Language.DefinableRel₅.comp (P := InternalSetEval) (.const A) (.const X) (.const E)
          (.projection 0) (.projection 2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hp
  · intro n r t u _ hr ht hu v hv
    exact ((h A X E n v hv).1 r hr t u ht hu).1.trans (internalSetEval_rel hv hr ht hu).symm
  · intro n r t u _ hr ht hu v hv
    exact ((h A X E n v hv).1 r hr t u ht hu).2.trans (internalSetEval_nrel hv hr ht hu).symm
  · intro n _ v hv
    exact iff_of_true (h A X E n v hv).2.1.1 (internalSetEval_verum hv)
  · intro n _ v hv
    exact iff_of_false (h A X E n v hv).2.1.2 (internalSetEval_falsum A X E v)
  · intro n p q hp hq ih jh v hv
    exact (((h A X E n v hv).2.2.1 p q hp hq).1.trans (and_congr (ih v hv) (jh v hv))).trans
      (internalSetEval_and hv hp hq).symm
  · intro n p q hp hq ih jh v hv
    exact (((h A X E n v hv).2.2.1 p q hp hq).2.trans (or_congr (ih v hv) (jh v hv))).trans
      (internalSetEval_or hv hp hq).symm
  · intro n p _ hp ih v hv
    apply ((h A X E n v hv).2.2.2 p hp).1.trans
    rw [internalSetEval_all hv hp]
    exact forall_congr' fun x ↦ forall_congr' fun hx ↦ ih _ (hv.prepend hx)
  · intro n p _ hp ih v hv
    apply ((h A X E n v hv).2.2.2 p hp).2.trans
    rw [internalSetEval_exs hv hp]
    exact exists_congr fun x ↦ and_congr_right fun hx ↦ ih _ (hv.prepend hx)

theorem nativeZFProvable_internalSetEval_tarskiLaws :
    InternalSetZFProvable (SetSyntaxQuotation.quoteSetSentence (V := V)
      (internalSetTarskiLaws internalSetTruthAssignments.dfn)) :=
  internalSetZFProvable_of_provable zf_proves_internalSetEval_tarskiLaws

end LO.FirstOrder.SetTheory
