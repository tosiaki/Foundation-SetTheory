module

public import Foundation.FirstOrder.SetTheory.InternalSetNativeTupleInstantiation
public import Foundation.FirstOrder.SetTheory.InternalSetFiniteFreeActions
public import Foundation.FirstOrder.SetTheory.InternalSetZFProofQuotation

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- Recognize the open matrices of the two ZF schemas before taking their
universal closure. The body is an arbitrary internal formula code. -/
def IsInternalSetZFSchemaMatrix.dfn : Semisentence ℒₛₑₜ 1 := f“m.
  (∃ p, !IsInternalSetFormula.dfn (!isω) (!((SetCodeExpr.nat 1).name)) p ∧ !internalSetSeparationMatrix.dfn m p) ∨
  (∃ p, !IsInternalSetFormula.dfn (!isω) (!((SetCodeExpr.nat 2).name)) p ∧ !internalSetReplacementMatrix.dfn m p)”

/-- A single sentence covering both raw matrices and every native
simultaneous substitution for their finite tuple of free variables. -/
def internalSetZFOpenSchemaProofs : Sentence ℒₛₑₜ := f“
  ∀ m, !IsInternalSetZFSchemaMatrix.dfn m →
    !InternalSetZFProvable.dfn m ∧
    (∀ k, !IsInternalSetLeastFreeBound.dfn (!isEmpty) m k →
      ∀ b ∈ !function.dfn (!internalSetTerms.dfn (!isω) (!isEmpty)) k,
        !InternalSetZFProvable.dfn
          (!internalSetSubstPackedAt.dfn (!kpair.dfn (!isω) (!kpair.dfn (!isEmpty) (!kpair.dfn (!isEmpty) b))) (!isEmpty) m))”

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

def IsInternalSetZFSchemaMatrix (m : V) : Prop :=
  (∃ p, IsInternalSetFormula (ω : V) (1 : V) p ∧ m = internalSetSeparationMatrix p) ∨
  ∃ p, IsInternalSetFormula (ω : V) (2 : V) p ∧ m = internalSetReplacementMatrix p

instance IsInternalSetZFSchemaMatrix.defined :
    ℒₛₑₜ-predicate[V] IsInternalSetZFSchemaMatrix via IsInternalSetZFSchemaMatrix.dfn :=
  ⟨fun v ↦ by simp [IsInternalSetZFSchemaMatrix.dfn,IsInternalSetZFSchemaMatrix]⟩

theorem IsInternalSetZFSchemaMatrix.openFormula {m : V} (hm : IsInternalSetZFSchemaMatrix m) :
    IsInternalSetOpenFormula m := by
  rcases hm with ⟨p,hp,rfl⟩ | ⟨p,hp,rfl⟩
  · exact hp.separationMatrix
  · exact hp.replacementMatrix

/-- The theory contains the closed axiom, not the matrix with its free
variables. This distinction matters when interpreting it in the checker. -/
theorem IsInternalSetZFSchemaMatrix.closure_mem_zf {m q : V} (hm : IsInternalSetZFSchemaMatrix m)
    (hq : IsInternalSetUnivClosure q m) : q ∈ (internalSetZFAxioms : V) := by
  apply mem_internalSetZFAxioms.mpr
  rcases hm with ⟨p,hp,rfl⟩ | ⟨p,hp,rfl⟩
  · exact .inr (.inl ⟨p,hp,hq⟩)
  · exact .inr (.inr ⟨p,hp,hq⟩)

/-- Apply a native ambient schema axiom to arbitrary terms, including
nonstandard names and repetitions, by ordinary Tait universal elimination. -/
theorem IsInternalSetZFSchemaMatrix.zfProvable_subst {m k b : V} (hm : IsInternalSetZFSchemaMatrix m)
    (hk : IsInternalSetLeastFreeBound (0 : V) m k)
    (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ k) :
    InternalSetZFProvable (internalSetSubst (ω : V) 0 ∅ b m) := by
  obtain ⟨q,hq,_⟩ := hm.openFormula.existsUnique_univClosure
  have hAx : InternalSetTaitProvable (internalSetZFAxioms : V) ({q} : V) :=
    internalSetTaitProvable_axiom
      (isInternalSetSequent_singleton_iff.mpr (hq.sentence.mono_free (empty_subset _)))
      (by simp) (hm.closure_mem_zf hq)
  have hAx' : InternalSetTaitProvable (internalSetZFAxioms : V) (insert q ∅) := by
    simpa only [insert_empty_eq] using hAx
  simpa only [insert_empty_eq,InternalSetZFProvable] using hq.elim_terms hk hb hAx'

theorem IsInternalSetZFSchemaMatrix.zfProvable {m : V} (hm : IsInternalSetZFSchemaMatrix m) :
    InternalSetZFProvable m := by
  obtain ⟨k,hk,_⟩ := hm.openFormula.existsUnique_leastFreeBound
  let b := internalSetFiniteFreeIdentityMap k
  have hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ k :=
    internalSetFiniteFreeIdentityMap_mem_function zero_mem_ω (fun i hi ↦ IsOrdinal.ω.transitive k hk.1 i hi)
  have hId : internalSetSubst (ω : V) 0 ∅ b m = m := by
    apply internalSetSubst_eq_self hk.2.1 (D := k)
    exact ⟨zero_mem_ω,(IsInternalAssignment.empty _).2,hb,subset_refl _,
      fun _ hi ↦ (not_mem_empty hi).elim,fun _ hi ↦ internalSetFiniteFreeIdentityMap_value hi⟩
  exact hId ▸ hm.zfProvable_subst hk hb

/-- ZF proves this uniformly for its own native predicates and matrices.
No relativization to the proper class L is asserted here. -/
theorem zf_proves_internalSetZFOpenSchemaProofs : 𝗭𝗙 ⊢ internalSetZFOpenSchemaProofs := by
  apply provable_of_models.{0} 𝗭𝗙
  intro M _ _ _
  letI : M ⊧ₘ* 𝗭 := models_of_subtheory (inferInstanceAs (M ⊧ₘ* 𝗭𝗙))
  simp [internalSetZFOpenSchemaProofs,models_iff]
  intro m hm
  exact ⟨hm.zfProvable,fun k hk b hb ↦ hm.zfProvable_subst hk hb⟩

end LO.FirstOrder.SetTheory
