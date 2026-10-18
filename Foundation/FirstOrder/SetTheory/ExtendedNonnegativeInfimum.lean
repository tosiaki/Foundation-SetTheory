module

public import Foundation.FirstOrder.SetTheory.ExtendedNonnegativeSupremum

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

def IsExtendedNonnegativeLowerBound (A l : V) : Prop :=
  l ∈ (extendedNonnegativeReals : V) ∧ ∀ x ∈ A, extendedNonnegativeRealLE l x

def IsExtendedNonnegativeInfimum (A s : V) : Prop :=
  IsExtendedNonnegativeLowerBound A s ∧
    ∀ l, IsExtendedNonnegativeLowerBound A l → extendedNonnegativeRealLE l s

instance IsExtendedNonnegativeLowerBound.definable :
    ℒₛₑₜ-relation[V] IsExtendedNonnegativeLowerBound := by
  unfold IsExtendedNonnegativeLowerBound
  definability

instance IsExtendedNonnegativeInfimum.definable : ℒₛₑₜ-relation[V] IsExtendedNonnegativeInfimum := by
  unfold IsExtendedNonnegativeInfimum
  definability

noncomputable def extendedNonnegativeLowerBounds (A : V) : V :=
  {l ∈ (extendedNonnegativeReals : V); ∀ x ∈ A, extendedNonnegativeRealLE l x}

noncomputable def extendedNonnegativeInfimum (A : V) : V :=
  extendedNonnegativeSupremum (extendedNonnegativeLowerBounds A)

theorem extendedNonnegativeInfimum_spec {A : V} (hA : A ⊆ (extendedNonnegativeReals : V)) :
    IsExtendedNonnegativeInfimum A (extendedNonnegativeInfimum A) := by
  have hL : extendedNonnegativeLowerBounds A ⊆ (extendedNonnegativeReals : V) :=
    fun l hl ↦ (mem_sep_iff.mp hl).1
  have hSup := extendedNonnegativeSupremum_spec hL
  refine ⟨⟨hSup.1.1, ?_⟩, ?_⟩
  · intro x hx
    exact hSup.2 x ⟨hA x hx, fun l hl ↦ (mem_sep_iff.mp hl).2 x hx⟩
  · intro l hl
    exact hSup.1.2 l (mem_sep_iff.mpr hl)

theorem IsExtendedNonnegativeInfimum.unique {A s t : V}
    (hs : IsExtendedNonnegativeInfimum A s) (ht : IsExtendedNonnegativeInfimum A t) : s = t :=
  extendedNonnegativeRealLE_antisymm (ht.2 s hs.1) (hs.2 t ht.1)

@[simp] theorem extendedNonnegativeInfimum_empty :
    extendedNonnegativeInfimum (∅ : V) = nonnegativeRealInfinity := by
  have hs := extendedNonnegativeInfimum_spec (empty_subset (extendedNonnegativeReals : V))
  apply hs.unique
  refine ⟨⟨infinity_mem_extendedNonnegativeReals, ?_⟩, ?_⟩
  · intro x hx
    exact (not_mem_empty hx).elim
  · intro l hl
    exact extendedNonnegativeRealLE_infinity hl.1

theorem extendedNonnegativeInfimum_antitone {A B : V}
    (hA : A ⊆ (extendedNonnegativeReals : V))
    (hB : B ⊆ (extendedNonnegativeReals : V)) (hAB : A ⊆ B) :
    extendedNonnegativeRealLE (extendedNonnegativeInfimum B) (extendedNonnegativeInfimum A) := by
  have hsA := extendedNonnegativeInfimum_spec hA
  have hsB := extendedNonnegativeInfimum_spec hB
  exact hsA.2 _ ⟨hsB.1.1, fun x hx ↦ hsB.1.2 x (hAB x hx)⟩

end LO.FirstOrder.SetTheory
