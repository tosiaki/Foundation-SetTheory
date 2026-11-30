module

public import Foundation.FirstOrder.SetTheory.ConstructibleGuardedMatrixConsistency
public import Foundation.FirstOrder.SetTheory.ConstructibleRowSchemaMatrices

@[expose] public section
namespace LO.FirstOrder.SetTheory
open SetSyntaxQuotation

/-- The two uniform proof callbacks, at every native body code and its actual
free-name bound. `false` selects Separation, `true` selects Replacement. -/
def NativeGuardedSchemaMatrices (V : Type*) [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙] : Prop :=
  ∀ (repl : Bool) {q k : V}, IsInternalSetFormula (ω : V) (RankTaggedSchema.arity repl : V) q →
    let m := if repl then internalSetReplacementMatrix q else internalSetSeparationMatrix q
    IsInternalSetLeastFreeBound 0 m k →
      InternalSetTaitProvable (internalSetZFAxioms : V)
        (insert (internalSetRelativize (quoteSetSemisentence isConstructibleFormula) m)
          (internalSetGuardPrefix (quoteSetSemisentence isConstructibleFormula) k))

/-- Exact object-language meaning of the callbacks, including matrices of
nonstandard depth and arity of the outer parameter prefix. -/
theorem models_constructibleOpenSchemaProofs_iff_guarded {V : Type*}
    [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙] :
    V ⊧ₘ constructibleOpenSchemaProofs ↔ NativeGuardedSchemaMatrices V := by
  rw [← models_constructibleSchemaTranslations_iff_open,models_constructibleSchemaTranslations_iff]
  have hG := isInternalSetFormula_quoteSetSemisentence (∅ : V) isConstructibleFormula
  constructor
  · intro h repl p k hp
    cases repl
    · dsimp only []
      intro hk
      obtain ⟨q,hq,_⟩ := hp.separationMatrix.existsUnique_univClosure
      exact (hq.provable_relativize_iff_matrix hk hG).mp
        (h q (mem_internalSetZFCAxioms.mpr (.inr (.inl ⟨p,hp,hq⟩))))
    · dsimp only []
      intro hk
      obtain ⟨q,hq,_⟩ := hp.replacementMatrix.existsUnique_univClosure
      exact (hq.provable_relativize_iff_matrix hk hG).mp
        (h q (mem_internalSetZFCAxioms.mpr (.inr (.inr ⟨p,hp,hq⟩))))
  · intro h q hq
    rcases mem_internalSetZFCAxioms.mp hq with hf | ⟨p,hp,hcl⟩ | ⟨p,hp,hcl⟩
    · exact hf.provable_constructibleRelativization
    · exact hcl.provable_relativize_of_matrix hG (fun _ hk ↦ h false hp hk)
    · exact hcl.provable_relativize_of_matrix hG (fun _ hk ↦ h true hp hk)

/-- It suffices to construct the two native proof transformations in
every model of ZF. This produces a ZF proof, not just an implication about
external consistency, and neither consistency assumption is a premise. -/
theorem zf_proves_choiceConsistency_of_guardedMatrices
    (h : ∀ (V : Type) [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙],
      NativeGuardedSchemaMatrices V) :
    𝗭𝗙 ⊢ setZFConsistency ➝ setZFCConsistency := by
  apply zf_proves_choiceConsistency_of_openSchemaProofs ⨀ _
  apply provable_of_models.{0} 𝗭𝗙
  intro M _ _ _
  letI : M ⊧ₘ* 𝗭 := models_of_subtheory (inferInstanceAs (M ⊧ₘ* 𝗭𝗙))
  exact models_constructibleOpenSchemaProofs_iff_guarded.mpr (h M)

end LO.FirstOrder.SetTheory
