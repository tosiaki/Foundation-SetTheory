module

public import Foundation.FirstOrder.SetTheory.ConstructibleNativeFormulaCertificates
public import Foundation.FirstOrder.SetTheory.ConstructibleNamedNodeReplay
public import Foundation.FirstOrder.SetTheory.ConstructibleRankMarkerContext

@[expose] public section
namespace LO.FirstOrder.SetTheory.SetSatisfactionNode
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- At an actual iteration row, the eight local disquotation steps require
neither a separate coherence proof nor a rank-marker premise. The enclosing
formula and its descendants may share a single bound a. Only the ordinal
and the constructor fields (not the assignments) are named. -/
theorem constructibleTruthRow_signed (node : SetSatisfactionNode) {b Γ a ca : V}
    (ha : a ∈ (ω : V)) (hca : internalSetHFDecode ca = a)
    (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ ((7 : ℕ) : V))
    (hA : InternalSetTaitProvable (internalSetZFAxioms : V)
      (insert (internalSetSyntacticSubst (b ‘ (1 : V)) (internalSetHFName ca)) Γ))
    (c : Fin node.constructorArity → V)
    (hrank : rank (internalSetHFDecode (c node.rankTaggedParentField)) ∈ a)
    (he : V ⊧/(fun i ↦ internalSetHFDecode (c i)) node.constructorMatrix)
    (hn : ∀ i, InternalSetTaitProvable (internalSetZFAxioms : V)
      (insert (internalSetSyntacticSubst (b ‘ ((node.rankTaggedCtorSlots i).val : V)) (internalSetHFName (c i))) Γ)) :
    let I := nativeSetPredicateExpansion (constructibleTruthRow_typed ha)
    InternalSetSignedEquivalenceIn (internalSetZFAxioms : V) Γ
      (I.ruleInstance b rankTaggedSource) (I.ruleInstance b node.rankTaggedReduct) := by
  have hΓ : IsInternalSetSequent Γ := hA.sequent.subset (by intro x hx; simp [hx])
  have ht (i : Fin 7) : IsInternalSetTerm (ω : V) 0 (b ‘ (i.val : V)) :=
    mem_internalSetTerms.mp (range_subset_of_mem_function hb _ (value_mem_range hb
      ((mem_natCast_iff_exists_fin 7 _).mpr ⟨i,rfl⟩)))
  have hm := (constructibleTruthRow_exact ha).ruleInstance_context_hf (constructibleTruthRow_typed ha)
    ha hca (ht 0) (ht 1) hA
  have hg := (nativeZFProvable_constructibleRankIteration_certificates ha).1
  have hc := hg.weaken (hΓ.insert (isInternalSetSequent_singleton_iff.mp hg.sequent))
    (by intro x hx; exact mem_insert.mpr (.inl (mem_singleton_iff.mp hx)))
  exact node.rankTagged_signed_of_constructor_names (constructibleTruthRow_typed ha) hb hc hm ha hca hA c hrank he hn

end LO.FirstOrder.SetTheory.SetSatisfactionNode
