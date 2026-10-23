module

public import Foundation.FirstOrder.SetTheory.InternalSetInsertNameUniqueness
public import Foundation.FirstOrder.SetTheory.InternalSetHFNameExistence

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Every raw native HF presentation has an actual native uniqueness proof.
The induction is on native rank, not an external enumeration of codes.
Malformed nonpair presentations use the same empty-name branch as HFName. -/
theorem internalSetZFNameUnique_hfName (c : V) :
    InternalSetNameUnique (internalSetZFAxioms : V) (internalSetHFName c) := by
  have hAll : ∀ c : V, True →
      InternalSetNameUnique (internalSetZFAxioms : V) (internalSetHFName c) := by
    apply classRelation_induction (fun _ : V ↦ True) rankPrecedes
      rankTrueClass_definable rankPrecedes.definable rankPrecedes_isWellFoundedClassRelation
      (fun c ↦ InternalSetNameUnique (internalSetZFAxioms : V) (internalSetHFName c))
      (by definability)
    intro c _ ih
    by_cases hc : IsKPair c
    · obtain ⟨x,y,rfl⟩ := hc
      rw [internalSetHFName_kpair]
      exact internalSetZFNameUnique_insertName
        (internalSetHFName_formula x) (internalSetHFName_formula y)
        (ih x trivial (rank_lt_kpair_left x y)) (ih y trivial (rank_lt_kpair_right x y))
    · rw [internalSetHFName_of_not_pair hc]
      exact internalSetZFNameUnique_emptyName
  exact hAll c trivial

/-- Uniqueness survives every native theory extension of ZF. -/
theorem internalSetNameUnique_hfName_of_zf_subset {T : V}
    (hT : (internalSetZFAxioms : V) ⊆ T) (c : V) :
    InternalSetNameUnique T (internalSetHFName c) :=
  (internalSetZFNameUnique_hfName c).mono hT

/-- This extension uses monotonicity, not ambient choice. -/
theorem internalSetZFCNameUnique_hfName (c : V) :
    InternalSetNameUnique (internalSetZFCAxioms : V) (internalSetHFName c) :=
  (internalSetZFNameUnique_hfName c).mono internalSetZFAxioms_subset_internalSetZFCAxioms

/-- The inaccessible extension inherits the same actual uniqueness derivations. -/
theorem internalSetZFINameUnique_hfName (c : V) :
    InternalSetNameUnique (internalSetZFIAxioms : V) (internalSetHFName c) :=
  (internalSetZFNameUnique_hfName c).mono internalSetZFAxioms_subset_internalSetZFIAxioms

/-- No ambient choice or inaccessible-cardinal hypothesis is used. -/
theorem internalSetZFCINameUnique_hfName (c : V) :
    InternalSetNameUnique (internalSetZFCIAxioms : V) (internalSetHFName c) :=
  (internalSetZFINameUnique_hfName c).mono internalSetZFIAxioms_subset_internalSetZFCIAxioms

end LO.FirstOrder.SetTheory
