module

public import Foundation.FirstOrder.SetTheory.InternalChoiceConsistencyReduction
public import Foundation.FirstOrder.SetTheory.InternalSetRelativizedUniversalElimination
public import Foundation.FirstOrder.SetTheory.InternalSetRelativizedSchemaTemplates

@[expose] public section
namespace LO.FirstOrder.SetTheory
open SetSyntaxQuotation

/-- The actual set of negative guard formulas for the native names below k.
The membership graph also defines the same set when k is empty. -/
def internalSetGuardPrefix.dfn : Semisentence ℒₛₑₜ 3 := f“D G k.
  ∀ q, q ∈ D ↔ ∃ i ∈ k,
    !internalSetNeg.dfn q (!internalSetSyntacticSubst.dfn (!internalSetFvar.dfn i) G)”

/-- For all native n-ary bodies, require a ZF proof of the translated
open matrix under exactly its parameter guards. There is no quantification
over truth in a proper class. -/
def constructibleOpenMatrixProofs (n : ℕ) (μ : Semisentence ℒₛₑₜ 2) : Sentence ℒₛₑₜ := f“
  ∀ T G, !internalSetZFAxioms.dfn T → !((setFormulaCodeExpr isConstructibleFormula).name) G →
  ∀ p m k, !IsInternalSetFormula.dfn (!isω) (!((SetCodeExpr.nat n).name)) p →
    !μ m p → !IsInternalSetLeastFreeBound.dfn (!isEmpty) m k →
      !InternalSetTaitProvable.dfn T
        (!insert.dfn (!internalSetRelativize.dfn G m) (!internalSetGuardPrefix.dfn G k))”

def constructibleOpenSchemaProofs : Sentence ℒₛₑₜ :=
  constructibleOpenMatrixProofs 1 internalSetSeparationMatrix.dfn ⋏
  constructibleOpenMatrixProofs 2 internalSetReplacementMatrix.dfn

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

instance internalSetGuardPrefix.defined :
    ℒₛₑₜ-function₂[V] internalSetGuardPrefix via internalSetGuardPrefix.dfn := by
  refine ⟨fun e ↦ ?_⟩
  simp [internalSetGuardPrefix.dfn]
  rw [mem_ext_iff]
  simp only [mem_internalSetGuardPrefix,internalSetGuardAt]

private theorem models_openMatrix (n : ℕ) (μ : Semisentence ℒₛₑₜ 2) (F : V → V)
    [ℒₛₑₜ-function₁[V] F via μ] :
    V ⊧ₘ constructibleOpenMatrixProofs n μ ↔
      ∀ p : V, IsInternalSetFormula (ω : V) (n : V) p →
        ∀ k : V, IsInternalSetLeastFreeBound 0 (F p) k →
          InternalSetTaitProvable (internalSetZFAxioms : V)
            (insert (internalSetRelativize (quoteSetSemisentence isConstructibleFormula) (F p))
              (internalSetGuardPrefix (quoteSetSemisentence isConstructibleFormula) k)) := by
  simp [constructibleOpenMatrixProofs,models_iff,zero_def]
  constructor
  · exact fun h p hp k hk ↦ h p (F p) k hp rfl hk
  · rintro h p _ k hp rfl hk
    exact h p hp k hk

/-- The native closure elimination and introduction prove an equivalence, not
just a sufficient-condition reduction. The same argument covers both schemas. -/
private theorem recognized_schema_iff_openMatrix (n : ℕ) (χ : Semisentence ℒₛₑₜ 1)
    (μ : Semisentence ℒₛₑₜ 2) (F : V → V) [ℒₛₑₜ-function₁[V] F via μ]
    (hχ : ∀ q : V, (V ⊧/![q] χ) ↔ ∃ p, IsInternalSetFormula (ω : V) (n : V) p ∧
      IsInternalSetUnivClosure q (F p))
    (hF : ∀ p : V, IsInternalSetFormula (ω : V) (n : V) p → IsInternalSetOpenFormula (F p)) :
    V ⊧ₘ constructibleAxiomTranslationSentence χ ↔ V ⊧ₘ constructibleOpenMatrixProofs n μ := by
  rw [models_constructibleAxiomTranslationSentence,models_openMatrix n μ F]
  have hG := isInternalSetFormula_quoteSetSemisentence (∅ : V) isConstructibleFormula
  constructor
  · intro h p hp k hk
    obtain ⟨q,hq,_⟩ := (hF p hp).existsUnique_univClosure
    exact (hq.provable_relativize_iff_matrix hk hG).mp (h q ((hχ q).mpr ⟨p,hp,hq⟩))
  · intro h q hq
    obtain ⟨p,hp,hcl⟩ := (hχ q).mp hq
    exact hcl.provable_relativize_of_matrix hG (h p hp)

theorem models_constructibleSchemaTranslations_iff_open :
    V ⊧ₘ constructibleSchemaTranslations ↔ V ⊧ₘ constructibleOpenSchemaProofs := by
  simp only [constructibleSchemaTranslations,constructibleOpenSchemaProofs,Semantics.And.models_and]
  apply and_congr
  · apply recognized_schema_iff_openMatrix 1 _ _ internalSetSeparationMatrix
    · intro q
      simp only [Defined.eval_iff,Matrix.cons_val_zero,IsInternalSetSeparationAxiom,
        num_succ_def,cast_zero_def]
      simp [succ, one_def, zero_def]
    · exact fun _ hp ↦ hp.separationMatrix
  · apply recognized_schema_iff_openMatrix 2 _ _ internalSetReplacementMatrix
    · intro q
      simp only [Defined.eval_iff,Matrix.cons_val_zero,IsInternalSetReplacementAxiom,
        num_succ_def,cast_zero_def]
      have htwo : (2 : V) = succ (succ 0) := by
        apply mem_ext
        intro x
        simp [succ, two_def, one_def, zero_def, or_comm]
      rw [htwo]
    · exact fun _ hp ↦ hp.replacementMatrix

theorem zf_proves_schemaTranslations_iff_open :
    𝗭𝗙 ⊢ constructibleSchemaTranslations ⭤ constructibleOpenSchemaProofs := by
  apply provable_of_models.{0} 𝗭𝗙
  intro M _ _ _
  letI : M ⊧ₘ* 𝗭 := models_of_subtheory (inferInstanceAs (M ⊧ₘ* 𝗭𝗙))
  exact (Semantics.models_iff ..).mpr models_constructibleSchemaTranslations_iff_open

theorem zf_proves_choiceConsistency_of_openSchemaProofs :
    𝗭𝗙 ⊢ constructibleOpenSchemaProofs ➝ (setZFConsistency ➝ setZFCConsistency) := by
  apply provable_of_models.{0} 𝗭𝗙
  intro M _ _ _
  letI : M ⊧ₘ* 𝗭 := models_of_subtheory (inferInstanceAs (M ⊧ₘ* 𝗭𝗙))
  have h := models_of_provable (inferInstanceAs (M ⊧ₘ* 𝗭𝗙)) zf_proves_choiceConsistencyReduction
  simp only [Semantics.Imp.models_imply] at h ⊢
  exact fun ho ↦ h (models_constructibleSchemaTranslations_iff_open.mpr ho)

end LO.FirstOrder.SetTheory
