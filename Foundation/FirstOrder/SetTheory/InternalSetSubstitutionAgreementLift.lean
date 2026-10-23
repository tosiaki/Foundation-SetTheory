module

public import Foundation.FirstOrder.SetTheory.InternalSetSubstitutionLift

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- Substitution reads only the bound variables and free names appearing
in the source grammar. No typing or equality of target contexts is needed
for this local equality of raw term outputs. -/
theorem internalSetTermSubst_eq_of_agree {X n t b₁ b₂ f₁ f₂ : V}
    (ht : IsInternalSetTerm X n t)
    (hb : ∀ i ∈ n, b₁ ‘ i = b₂ ‘ i)
    (hf : ∀ x ∈ X, f₁ ‘ x = f₂ ‘ x) :
    internalSetTermSubst b₁ f₁ t = internalSetTermSubst b₂ f₂ t := by
  rcases ht.2 with ⟨i,hi,rfl⟩ | ⟨x,hx,rfl⟩
  · simpa only [internalSetTermSubst_bvar] using hb i hi
  · simpa only [internalSetTermSubst_fvar] using hf x hx

/-- Shifting two typed maps preserves agreement at each common source
point, even when their source sets and their target contexts differ. -/
theorem internalSetShiftMap_value_eq_of_agree {Y₁ Y₂ m₁ m₂ s₁ s₂ D₁ D₂ x : V}
    (hs₁ : s₁ ∈ internalSetTerms Y₁ m₁ ^ D₁)
    (hs₂ : s₂ ∈ internalSetTerms Y₂ m₂ ^ D₂)
    (hx₁ : x ∈ D₁) (hx₂ : x ∈ D₂) (hx : s₁ ‘ x = s₂ ‘ x) :
    (internalSetShiftMap Y₁ m₁ s₁) ‘ x = (internalSetShiftMap Y₂ m₂ s₂) ‘ x := by
  rw [internalSetShiftMap_value hs₁ hx₁, internalSetShiftMap_value hs₂ hx₂, hx]

/-- Agreement on a shared free-name support is stable under a binder.
The shifted maps keep their original, possibly different, source sets. -/
theorem internalSetShiftMap_agree_on {X Y₁ Y₂ m₁ m₂ s₁ s₂ D₁ D₂ : V}
    (hs₁ : s₁ ∈ internalSetTerms Y₁ m₁ ^ D₁)
    (hs₂ : s₂ ∈ internalSetTerms Y₂ m₂ ^ D₂)
    (hX₁ : X ⊆ D₁) (hX₂ : X ⊆ D₂)
    (h : ∀ x ∈ X, s₁ ‘ x = s₂ ‘ x) :
    internalSetShiftMap Y₁ m₁ s₁ ∈ internalSetTerms Y₁ (succ m₁) ^ D₁ ∧
      internalSetShiftMap Y₂ m₂ s₂ ∈ internalSetTerms Y₂ (succ m₂) ^ D₂ ∧
        ∀ x ∈ X, (internalSetShiftMap Y₁ m₁ s₁) ‘ x =
          (internalSetShiftMap Y₂ m₂ s₂) ‘ x := by
  refine ⟨internalSetShiftMap_mem_function hs₁, internalSetShiftMap_mem_function hs₂, ?_⟩
  intro x hx
  exact internalSetShiftMap_value_eq_of_agree hs₁ hs₂ (hX₁ x hx) (hX₂ x hx) (h x hx)

/-- The newly bound variable has the same code in both targets; old
indices have equal shifted images. Native index cases cover all of
`succ n`, including internally nonstandard natural contexts. -/
theorem internalSetBoundLift_value_eq_of_agree {Y₁ Y₂ m₁ m₂ b₁ b₂ n i : V}
    (hn : n ∈ (ω : V)) (hm₁ : m₁ ∈ (ω : V)) (hm₂ : m₂ ∈ (ω : V))
    (hb₁ : b₁ ∈ internalSetTerms Y₁ m₁ ^ n)
    (hb₂ : b₂ ∈ internalSetTerms Y₂ m₂ ^ n)
    (h : ∀ j ∈ n, b₁ ‘ j = b₂ ‘ j) (hi : i ∈ succ n) :
    (internalSetBoundLift Y₁ m₁ b₁) ‘ i = (internalSetBoundLift Y₂ m₂ b₂) ‘ i := by
  rcases internalAssignmentIndex_cases hn hi with rfl | ⟨j,hj,rfl⟩
  · rw [internalSetBoundLift_zero hn hm₁ hb₁, internalSetBoundLift_zero hn hm₂ hb₂]
  · rw [internalSetBoundLift_succ hn hm₁ hb₁ hj,
      internalSetBoundLift_succ hn hm₂ hb₂ hj, h j hj]

/-- One-binder lifting preserves typing and pointwise agreement without
identifying the two target carriers or their natural bound contexts. -/
theorem internalSetBoundLift_agree_on {Y₁ Y₂ m₁ m₂ b₁ b₂ n : V}
    (hn : n ∈ (ω : V)) (hm₁ : m₁ ∈ (ω : V)) (hm₂ : m₂ ∈ (ω : V))
    (hb₁ : b₁ ∈ internalSetTerms Y₁ m₁ ^ n)
    (hb₂ : b₂ ∈ internalSetTerms Y₂ m₂ ^ n)
    (h : ∀ j ∈ n, b₁ ‘ j = b₂ ‘ j) :
    internalSetBoundLift Y₁ m₁ b₁ ∈ internalSetTerms Y₁ (succ m₁) ^ succ n ∧
      internalSetBoundLift Y₂ m₂ b₂ ∈ internalSetTerms Y₂ (succ m₂) ^ succ n ∧
        ∀ i ∈ succ n, (internalSetBoundLift Y₁ m₁ b₁) ‘ i =
          (internalSetBoundLift Y₂ m₂ b₂) ‘ i := by
  exact ⟨internalSetBoundLift_mem_function hn hm₁ hb₁,
    internalSetBoundLift_mem_function hn hm₂ hb₂,
    fun i hi ↦ internalSetBoundLift_value_eq_of_agree hn hm₁ hm₂ hb₁ hb₂ h hi⟩

/-- The combined bound/free action agrees on every source term after one
binder. This is independent of unused free-map entries and target sizes. -/
theorem internalSetTermSubst_lift_eq_of_agree
    {X Y₁ Y₂ m₁ m₂ b₁ b₂ f₁ f₂ D₁ D₂ n t : V}
    (ht : IsInternalSetTerm X (succ n) t) (hn : n ∈ (ω : V))
    (hm₁ : m₁ ∈ (ω : V)) (hm₂ : m₂ ∈ (ω : V))
    (hb₁ : b₁ ∈ internalSetTerms Y₁ m₁ ^ n)
    (hb₂ : b₂ ∈ internalSetTerms Y₂ m₂ ^ n)
    (hf₁ : f₁ ∈ internalSetTerms Y₁ m₁ ^ D₁)
    (hf₂ : f₂ ∈ internalSetTerms Y₂ m₂ ^ D₂)
    (hX₁ : X ⊆ D₁) (hX₂ : X ⊆ D₂)
    (hb : ∀ i ∈ n, b₁ ‘ i = b₂ ‘ i)
    (hf : ∀ x ∈ X, f₁ ‘ x = f₂ ‘ x) :
    internalSetTermSubst (internalSetBoundLift Y₁ m₁ b₁)
        (internalSetShiftMap Y₁ m₁ f₁) t =
      internalSetTermSubst (internalSetBoundLift Y₂ m₂ b₂)
        (internalSetShiftMap Y₂ m₂ f₂) t := by
  apply internalSetTermSubst_eq_of_agree ht
  · exact (internalSetBoundLift_agree_on hn hm₁ hm₂ hb₁ hb₂ hb).2.2
  · exact (internalSetShiftMap_agree_on hf₁ hf₂ hX₁ hX₂ hf).2.2

end LO.FirstOrder.SetTheory
