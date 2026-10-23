module

public import Foundation.FirstOrder.SetTheory.InternalSetSuccNameProofs
public import Foundation.FirstOrder.SetTheory.InternalSetPairNameExistence
public import Foundation.FirstOrder.SetTheory.InternalSetCodeNameGrammar
public import Foundation.FirstOrder.SetTheory.InternalSetHFNameExistence

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Actual native name existence for every native natural leaf, by
definable omega induction, including internally nonstandard naturals. -/
theorem internalSetZFProvable_codeName_exists_of_nat {n : V} (hn : n ∈ (ω : V)) :
    InternalSetZFProvable (internalSetExs (internalSetCodeName n)) := by
  have hAll : ∀ n ∈ (ω : V),
      InternalSetZFProvable (internalSetExs (internalSetCodeName n)) := by
    apply naturalNumber_induction
      (P := fun n ↦ InternalSetZFProvable (internalSetExs (internalSetCodeName n)))
      (by definability)
    · change InternalSetZFProvable (internalSetExs (internalSetCodeName (∅ : V)))
      rw [internalSetCodeName_empty]
      exact internalSetZFProvable_emptyName_exists
    · intro i hi ih
      rw [internalSetCodeName_succ hi]
      exact internalSetZFProvable_succName_exists (internalSetCodeName_formula i) ih
  exact hAll n hn

/-- The total code-name compiler always has an actual native witness,
including on malformed raw inputs, where its documented default names
the empty set. This does not assert that it names the raw input: that
denotation and its HF-name refinement still require the CodeTree guard. -/
theorem internalSetZFProvable_codeName_exists (p : V) :
    InternalSetZFProvable (internalSetExs (internalSetCodeName p)) := by
  have hAll : ∀ p : V, True →
      InternalSetZFProvable (internalSetExs (internalSetCodeName p)) := by
    apply classRelation_induction (fun _ : V ↦ True) rankPrecedes
      rankTrueClass_definable rankPrecedes.definable rankPrecedes_isWellFoundedClassRelation
      (fun p ↦ InternalSetZFProvable (internalSetExs (internalSetCodeName p))) (by definability)
    intro p _ ih
    by_cases hn : p ∈ (ω : V)
    · exact internalSetZFProvable_codeName_exists_of_nat hn
    · by_cases hp : IsKPair p
      · obtain ⟨x,y,rfl⟩ := hp
        rw [internalSetCodeName_kpair]
        exact internalSetZFProvable_pairName_exists
          (internalSetCodeName_formula x) (internalSetCodeName_formula y)
          (ih x trivial (rank_lt_kpair_left x y)) (ih y trivial (rank_lt_kpair_right x y))
      · have h0 : p ≠ ∅ := by
          intro he
          subst p
          exact hn empty_mem_ω
        rw [internalSetCodeName_of_invalid h0 hn hp]
        exact internalSetZFProvable_emptyName_exists
  exact hAll p trivial

theorem internalSetTaitProvable_codeName_exists {T : V}
    (hT : (internalSetZFAxioms : V) ⊆ T) (p : V) :
    InternalSetTaitProvable T ({internalSetExs (internalSetCodeName p)} : V) :=
  (internalSetZFProvable_codeName_exists p).mono hT

/-- Native formula codes are not decoded into external formulas. -/
theorem IsInternalSetFormula.codeName_exists {X n p : V}
    (_hp : IsInternalSetFormula X n p) :
    InternalSetZFProvable (internalSetExs (internalSetCodeName p)) :=
  internalSetZFProvable_codeName_exists p

theorem internalSetZFCProvable_codeName_exists (p : V) :
    InternalSetZFCProvable (internalSetExs (internalSetCodeName p)) :=
  (internalSetZFProvable_codeName_exists p).to_zfc

theorem internalSetZFIProvable_codeName_exists (p : V) :
    InternalSetZFIProvable (internalSetExs (internalSetCodeName p)) :=
  (internalSetZFProvable_codeName_exists p).to_zfi

theorem internalSetZFCIProvable_codeName_exists (p : V) :
    InternalSetZFCIProvable (internalSetExs (internalSetCodeName p)) :=
  (internalSetZFProvable_codeName_exists p).to_zfi.to_zfci

end LO.FirstOrder.SetTheory
