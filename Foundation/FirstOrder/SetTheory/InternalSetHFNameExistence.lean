module

public import Foundation.FirstOrder.SetTheory.InternalSetInsertNameExistence
public import Foundation.FirstOrder.SetTheory.InternalSetHFName
public import Foundation.FirstOrder.SetTheory.InternalSetInaccessibleProvability

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Native ZF proves existence of the value denoted by every native HF
name. Rank induction is internal and definable; the raw input, its name,
and the resulting derivation need not be externally standard or finite. -/
theorem internalSetZFProvable_hfName_exists (c : V) :
    InternalSetZFProvable (internalSetExs (internalSetHFName c)) := by
  have hAll : ∀ c : V, True →
      InternalSetZFProvable (internalSetExs (internalSetHFName c)) := by
    apply classRelation_induction (fun _ : V ↦ True) rankPrecedes
      rankTrueClass_definable rankPrecedes.definable rankPrecedes_isWellFoundedClassRelation
      (fun c ↦ InternalSetZFProvable (internalSetExs (internalSetHFName c))) (by definability)
    intro c _ ih
    by_cases hc : IsKPair c
    · obtain ⟨x,y,rfl⟩ := hc
      rw [internalSetHFName_kpair]
      exact internalSetZFProvable_insertName_exists
        (internalSetHFName_formula x) (internalSetHFName_formula y)
        (ih x trivial (rank_lt_kpair_left x y)) (ih y trivial (rank_lt_kpair_right x y))
    · rw [internalSetHFName_of_not_pair hc]
      exact internalSetZFProvable_emptyName_exists
  exact hAll c trivial

/-- The actual native name-existence derivation remains valid in any
native theory containing the concrete native ZF axiom set. -/
theorem internalSetTaitProvable_hfName_exists {T : V}
    (hT : (internalSetZFAxioms : V) ⊆ T) (c : V) :
    InternalSetTaitProvable T ({internalSetExs (internalSetHFName c)} : V) :=
  (internalSetZFProvable_hfName_exists c).mono hT

/-- Choice is not used in the construction; this is theory monotonicity. -/
theorem internalSetZFCProvable_hfName_exists (c : V) :
    InternalSetZFCProvable (internalSetExs (internalSetHFName c)) :=
  (internalSetZFProvable_hfName_exists c).to_zfc

/-- The inaccessible extension inherits the same concrete derivation. -/
theorem internalSetZFIProvable_hfName_exists (c : V) :
    InternalSetZFIProvable (internalSetExs (internalSetHFName c)) :=
  (internalSetZFProvable_hfName_exists c).to_zfi

/-- The combined extension inherits name existence without assuming
choice or an inaccessible cardinal in the ambient model. -/
theorem internalSetZFCIProvable_hfName_exists (c : V) :
    InternalSetZFCIProvable (internalSetExs (internalSetHFName c)) :=
  (internalSetZFProvable_hfName_exists c).to_zfi.to_zfci

end LO.FirstOrder.SetTheory
