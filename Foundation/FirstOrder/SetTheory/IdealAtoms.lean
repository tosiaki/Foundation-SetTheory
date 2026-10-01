module

public import Foundation.FirstOrder.SetTheory.IdealPushforward

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Restriction keeps exactly the old null sets contained in the new carrier. -/
noncomputable def idealRestriction (I A : V) : V := I ∩ ℘ A

@[simp] theorem mem_idealRestriction {I A B : V} :
    B ∈ idealRestriction I A ↔ B ∈ I ∧ B ⊆ A := by
  simp only [idealRestriction, mem_inter_iff, mem_power_iff]

instance idealRestriction.definable : ℒₛₑₜ-function₂[V] idealRestriction := by
  unfold idealRestriction; definability

def IsPrimeIdealOn (I X : V) : Prop :=
  IsIdealOn I X ∧ ∀ B, B ⊆ X → B ∈ I ∨ X \ B ∈ I

/-- An ideal atom is positive and cannot split into two positive pieces. -/
def IsIdealAtom (I X A : V) : Prop :=
  A ⊆ X ∧ A ∉ I ∧ ∀ B, B ⊆ A → B ∈ I ∨ A \ B ∈ I

def IsAtomlessIdealOn (I X : V) : Prop :=
  IsIdealOn I X ∧ ∀ A, A ⊆ X → ¬ IsIdealAtom I X A

instance IsPrimeIdealOn.definable : ℒₛₑₜ-relation[V] IsPrimeIdealOn := by
  unfold IsPrimeIdealOn; definability
instance IsIdealAtom.definable : ℒₛₑₜ-relation₃[V] IsIdealAtom := by
  unfold IsIdealAtom; definability
instance IsAtomlessIdealOn.definable : ℒₛₑₜ-relation[V] IsAtomlessIdealOn := by
  unfold IsAtomlessIdealOn; definability

theorem IsIdealOn.restriction {I X A : V} (h : IsIdealOn I X)
    (hpos : A ∉ I) : IsIdealOn (idealRestriction I A) A := by
  constructor
  · intro B hB; exact (mem_idealRestriction.mp hB).2
  · exact mem_idealRestriction.mpr ⟨h.empty_mem, empty_subset _⟩
  · intro hh; exact hpos (mem_idealRestriction.mp hh).1
  · intro B hB C hC
    obtain ⟨hBI, hBA⟩ := mem_idealRestriction.mp hB
    obtain ⟨hCI, hCA⟩ := mem_idealRestriction.mp hC
    exact mem_idealRestriction.mpr ⟨h.union_mem _ hBI _ hCI,
      fun x hx ↦ (mem_union_iff.mp hx).elim (hBA x) (hCA x)⟩
  · intro B hB C hCB
    obtain ⟨hBI, hBA⟩ := mem_idealRestriction.mp hB
    exact mem_idealRestriction.mpr ⟨h.downward _ hBI _ hCB, subset_trans hCB hBA⟩

theorem IsSigmaCompleteIdealOn.restriction {I X A : V}
    (h : IsSigmaCompleteIdealOn I X) (hpos : A ∉ I) :
    IsSigmaCompleteIdealOn (idealRestriction I A) A := by
  refine ⟨h.1.restriction hpos, ?_⟩
  intro H hH hsmall
  refine mem_idealRestriction.mpr ⟨h.2 H (fun B hB ↦ (mem_idealRestriction.mp (hH B hB)).1) hsmall, ?_⟩
  intro x hx
  obtain ⟨B, hB, hxB⟩ := mem_sUnion_iff.mp hx
  exact (mem_idealRestriction.mp (hH B hB)).2 x hxB

theorem IsCardinalCompleteIdealOn.restriction {I X A κ : V}
    (h : IsCardinalCompleteIdealOn I X κ) (hpos : A ∉ I) :
    IsCardinalCompleteIdealOn (idealRestriction I A) A κ := by
  refine ⟨h.1.restriction hpos, ?_⟩
  intro H hH hsmall
  refine mem_idealRestriction.mpr ⟨h.2 H (fun B hB ↦ (mem_idealRestriction.mp (hH B hB)).1) hsmall, ?_⟩
  intro x hx
  obtain ⟨B, hB, hxB⟩ := mem_sUnion_iff.mp hx
  exact (mem_idealRestriction.mp (hH B hB)).2 x hxB

theorem HasCountableDisjointPositiveSets.restriction {I X A : V}
    (h : HasCountableDisjointPositiveSets I X) (hA : A ⊆ X) :
    HasCountableDisjointPositiveSets (idealRestriction I A) A := by
  intro H hH hp hd
  apply h H
  · intro B hB; exact mem_power_iff.mpr (subset_trans (mem_power_iff.mp (hH B hB)) hA)
  · intro B hB hBI
    exact hp B hB (mem_idealRestriction.mpr ⟨hBI, mem_power_iff.mp (hH B hB)⟩)
  · exact hd

theorem IsIdealOn.atom_iff_prime_restriction {I X A : V}
    (h : IsIdealOn I X) (hA : A ⊆ X) :
    IsIdealAtom I X A ↔ IsPrimeIdealOn (idealRestriction I A) A := by
  constructor
  · intro ha
    refine ⟨h.restriction ha.2.1, ?_⟩
    intro B hB
    rcases ha.2.2 B hB with hb | hb
    · exact Or.inl (mem_idealRestriction.mpr ⟨hb, hB⟩)
    · exact Or.inr (mem_idealRestriction.mpr ⟨hb, fun x hx ↦ (mem_sdiff_iff.mp hx).1⟩)
  · intro hp
    refine ⟨hA, ?_, ?_⟩
    · intro ha; exact hp.1.space_not_mem (mem_idealRestriction.mpr ⟨ha, subset_refl A⟩)
    · intro B hB
      exact (hp.2 B hB).imp (fun hh ↦ (mem_idealRestriction.mp hh).1)
        (fun hh ↦ (mem_idealRestriction.mp hh).1)

theorem IsIdealOn.split_of_not_atom {I X A : V}
    (h : IsIdealOn I X) (hA : A ⊆ X) (hpos : A ∉ I) (hna : ¬ IsIdealAtom I X A) :
    ∃ B, B ⊆ A ∧ B ∉ I ∧ A \ B ∉ I := by
  classical
  by_contra hn
  apply hna
  refine ⟨hA, hpos, ?_⟩
  intro B hB
  by_cases hb : B ∈ I
  · exact Or.inl hb
  · exact Or.inr (by by_contra hc; exact hn ⟨B, hB, hb, hc⟩)

theorem IsIdealOn.prime_restriction_or_atomless {I X : V} (h : IsIdealOn I X) :
    (∃ A, A ⊆ X ∧ IsPrimeIdealOn (idealRestriction I A) A) ∨ IsAtomlessIdealOn I X := by
  classical
  by_cases ha : ∃ A, IsIdealAtom I X A
  · obtain ⟨A, hA⟩ := ha
    exact Or.inl ⟨A, hA.1, (h.atom_iff_prime_restriction hA.1).mp hA⟩
  · exact Or.inr ⟨h, fun A _ hA ↦ ha ⟨A, hA⟩⟩

end LO.FirstOrder.SetTheory
