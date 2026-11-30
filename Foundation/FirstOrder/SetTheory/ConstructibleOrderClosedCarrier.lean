module

public import Foundation.FirstOrder.SetTheory.ConstructibleClosedCarrierHeight
public import Foundation.FirstOrder.SetTheory.ConstructibleOrderAtEveryLimit

@[expose] public section
namespace LO.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- The original stage order, not a copy on syntax, already belongs to
any transitive Gödel-closed carrier containing the successive L stages
at its own ordinals. The ambient carrier need not itself be an L stage. -/
theorem constructibleWellOrder_mem_of_stageClosed_carrier {M α : V} (hM : IsTransitive M)
    (hG : IsClosedUnderGodelOperations (fun x ↦ x ∈ M))
    (hL : ∀ γ ∈ M, IsOrdinal γ → constructibleHierarchy γ ∈ M)
    (hα : IsOrdinal α) (hαM : α ∈ M) : constructibleWellOrder α ∈ M := by
  have hθ := hM.ordinalPart_isLimit_of_godelClosed hG ⟨α,hαM⟩
  exact hM.constructibleHierarchy_ordinalPart_subset hθ hL _
    (constructibleWellOrder_mem_every_laterLimit hθ (mem_ordinalPart.mpr ⟨hαM,hα⟩))

/-- Every named ordinal in such a structure has its actual order as a
locally accepted output; no bounding-stage closure or supplied
order history is required. -/
theorem evalInSet_localConstructibleWellOrderFormula_actualValue_of_stageClosed {M α : V}
    (hM : IsTransitive M) (hG : IsClosedUnderGodelOperations (fun x ↦ x ∈ M))
    (hNext : ∀ X ∈ M, godelClosureStep X ∈ M)
    (hL : ∀ γ ∈ M, IsOrdinal γ → constructibleHierarchy γ ∈ M)
    (hα : IsOrdinal α) (hαM : α ∈ M) :
    constructibleWellOrder α ∈ M ∧
      evalInSet M ![constructibleWellOrder α,α] Empty.elim localConstructibleWellOrderFormula := by
  have hR := constructibleWellOrder_mem_of_stageClosed_carrier hM hG hL hα hαM
  exact ⟨hR,(evalInSet_localConstructibleWellOrderFormula_stageClosed hM hG hNext hL _
    (Fin.cases hR (Fin.cases hαM (fun i ↦ Fin.elim0 i)))).mpr ⟨hα,rfl⟩⟩

/-- The local graph is single-valued and has exactly the ordinals of M
as its domain. Existence is from genuine membership, not named-input
correctness alone. -/
theorem existsUnique_evalInSet_localConstructibleWellOrderFormula_iff_stageClosed {M α : V}
    (hM : IsTransitive M) (hG : IsClosedUnderGodelOperations (fun x ↦ x ∈ M))
    (hNext : ∀ X ∈ M, godelClosureStep X ∈ M)
    (hL : ∀ γ ∈ M, IsOrdinal γ → constructibleHierarchy γ ∈ M) (hαM : α ∈ M) :
    (∃! R : V, R ∈ M ∧ evalInSet M ![R,α] Empty.elim localConstructibleWellOrderFormula) ↔
      IsOrdinal α := by
  have hNamed (R : V) (hR : R ∈ M) :=
    evalInSet_localConstructibleWellOrderFormula_stageClosed hM hG hNext hL ![R,α]
      (Fin.cases hR (Fin.cases hαM (fun i ↦ Fin.elim0 i)))
  constructor
  · rintro ⟨R,⟨hR,hCheck⟩,_⟩
    exact ((hNamed R hR).mp hCheck).1
  · intro hα
    exact ⟨constructibleWellOrder α,
      evalInSet_localConstructibleWellOrderFormula_actualValue_of_stageClosed hM hG hNext hL hα hαM,
      fun R h ↦ ((hNamed R h.1).mp h.2).2⟩

end LO.FirstOrder.SetTheory
