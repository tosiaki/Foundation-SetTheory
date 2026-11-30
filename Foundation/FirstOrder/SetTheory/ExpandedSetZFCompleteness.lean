module

public import Foundation.FirstOrder.SetTheory.ExpandedSetZFEquality

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- Normalized equality and membership determine exactly the pure reduct.
No restriction is placed on the interpretations of the additional symbols. -/
theorem expandedSetZF_reduct_standard {E : ℕ → Type} {M : Type*}
    [SetStructure M] [s : Structure (Language.setWithRelations E) M]
    [Structure.Eq (Language.setWithRelations E) M] [Structure.Mem (Language.setWithRelations E) M] :
    s.lMap (Language.toSetWithRelations E) = standardStructure M := by
  apply Structure.ext
  · exact funext₃ fun _ f ↦ Empty.elim f
  · apply funext₃
    intro k r v
    cases r with
    | eq =>
      apply propext
      exact Structure.eq_lang (L := Language.setWithRelations E) M (v := v)
    | mem =>
      apply propext
      exact Structure.mem_lang (L := Language.setWithRelations E) M (v := v)

/-- Completeness for expanded ZF can be used with the library's usual
set-theoretic models. Equality is normalized for the *expanded* language,
and the pure reduct is the genuine membership structure supplied to H. -/
theorem expandedSetZF_provable_of_models (E : ℕ → Type)
    (σ : Sentence (Language.setWithRelations E))
    (H : ∀ (M : Type w) [Nonempty M] [SetStructure M] [s : Structure (Language.setWithRelations E) M]
      [Structure.Eq (Language.setWithRelations E) M] [Structure.Mem (Language.setWithRelations E) M]
      [M ⊧ₘ* (expandedSetZFAxioms E).toTheory] [M ⊧ₘ* 𝗭𝗙],
      s.lMap (Language.toSetWithRelations E) = standardStructure M → M ⊧ₘ σ) :
    (expandedSetZFAxioms E).toTheory ⊢ σ := by
  apply complete'.{0,w}
  apply consequence_iff_eq.mpr
  intro M hNonempty s hEq hMod
  letI : SetStructure M := ⟨fun y x ↦ s.rel (Sum.inl Language.Set.Rel.mem) ![x,y]⟩
  letI : Structure.Mem (Language.setWithRelations E) M := ⟨fun _ _ ↦ Iff.rfl⟩
  have hr := expandedSetZF_reduct_standard (E := E) (M := M)
  have hZ := expandedSetZF_models_reduct (E := E) (M := M)
  rw [hr] at hZ
  letI : M ⊧ₘ* 𝗭𝗙 := hZ
  exact H M hr

end LO.FirstOrder.SetTheory
