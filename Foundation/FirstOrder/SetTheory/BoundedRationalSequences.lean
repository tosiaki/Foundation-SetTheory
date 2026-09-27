module

public import Foundation.FirstOrder.SetTheory.RationalOrderCopies
public import Foundation.FirstOrder.SetTheory.PowerBelowCofinality

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

def IsIncreasingRationalSequence (f α : V) : Prop :=
  IsOrdinal α ∧ f ∈ (rationals : V) ^ α ∧
    ∀ i ∈ α, ∀ j ∈ α, i ∈ j → rationalLT (f ‘ i) (f ‘ j)

instance IsIncreasingRationalSequence.definable : ℒₛₑₜ-relation[V] IsIncreasingRationalSequence := by
  unfold IsIncreasingRationalSequence
  definability

def IsRationalUpperBound (f q : V) : Prop :=
  q ∈ (rationals : V) ∧ ∀ x ∈ range f, rationalLT x q

instance IsRationalUpperBound.definable : ℒₛₑₜ-relation[V] IsRationalUpperBound := by
  unfold IsRationalUpperBound
  definability

/-- A uniform rational upper bound strictly below the requested bound.
This replaces references to the real supremum, including for the empty node. -/
def HasRationalHeadroom (f q : V) : Prop :=
  q ∈ (rationals : V) ∧ ∃ r, IsRationalUpperBound f r ∧ rationalLT r q

instance HasRationalHeadroom.definable : ℒₛₑₜ-relation[V] HasRationalHeadroom := by
  unfold HasRationalHeadroom
  definability

theorem IsRationalUpperBound.mono {f r q : V} (h : IsRationalUpperBound f r)
    (hrq : rationalLT r q) : IsRationalUpperBound f q :=
  ⟨rationalLT_mem_right hrq, fun x hx ↦ rationalLT_trans (h.2 x hx) hrq⟩

theorem HasRationalHeadroom.upperBound {f q : V} (h : HasRationalHeadroom f q) :
    IsRationalUpperBound f q := by
  obtain ⟨_, r, hr, hrq⟩ := h
  exact hr.mono hrq

theorem IsIncreasingRationalSequence.injective {f α : V} (h : IsIncreasingRationalSequence f α) :
    Injective f := by
  intro i j q hiq hjq
  have hi := (mem_of_mem_functions h.2.1 hiq).1
  have hj := (mem_of_mem_functions h.2.1 hjq).1
  have hvi := value_eq_of_kpair_mem h.2.1 hiq
  have hvj := value_eq_of_kpair_mem h.2.1 hjq
  rcases h.1.trichotomy i hi j hj with hij | he | hji
  · have hh := h.2.2 i hi j hj hij
    rw [hvi, hvj] at hh
    exact (rationalLT_asymm hh hh).elim
  · exact he
  · have hh := h.2.2 j hj i hi hji
    rw [hvi, hvj] at hh
    exact (rationalLT_asymm hh hh).elim

/-- No strictly increasing rational sequence has uncountable ordinal length. -/
theorem IsIncreasingRationalSequence.domain_countable {f α : V}
    (h : IsIncreasingRationalSequence f α) : α ≤# (ω : V) :=
  (show α ≤# (rationals : V) from ⟨f, h.2.1, h.injective⟩).trans rationals_cardEQ_omega.le

theorem IsIncreasingRationalSequence.restrict {f α β : V}
    (h : IsIncreasingRationalSequence f α) (hβ : IsOrdinal β) (hβα : β ⊆ α) :
    IsIncreasingRationalSequence (f ↾ β) β := by
  have hf := restrict_mem_function_of_subset h.2.1 hβα
  have hv i (hi : i ∈ β) : (f ↾ β) ‘ i = f ‘ i := by
    obtain ⟨q, _hq, hiq⟩ := exists_of_mem_function hf i hi
    exact (value_eq_of_kpair_mem hf hiq).trans
      (value_eq_of_kpair_mem h.2.1 (kpair_mem_restrict_iff.mp hiq).1).symm
  refine ⟨hβ, hf, ?_⟩
  intro i hi j hj hij
  rw [hv i hi, hv j hj]
  exact h.2.2 i (hβα _ hi) j (hβα _ hj) hij

theorem IsRationalUpperBound.of_subset {f g q : V} (h : IsRationalUpperBound g q)
    (hfg : f ⊆ g) : IsRationalUpperBound f q := by
  refine ⟨h.1, ?_⟩
  intro x hx
  obtain ⟨i, hix⟩ := mem_range_iff.mp hx
  exact h.2 x (mem_range_iff.mpr ⟨i, hfg _ hix⟩)

theorem HasRationalHeadroom.of_subset {f g q : V} (h : HasRationalHeadroom g q)
    (hfg : f ⊆ g) : HasRationalHeadroom f q := by
  obtain ⟨hq, r, hr, hrq⟩ := h
  exact ⟨hq, r, hr.of_subset hfg, hrq⟩

theorem empty_increasingRationalSequence : IsIncreasingRationalSequence (∅ : V) ∅ := by
  refine ⟨inferInstance, ?_, ?_⟩
  · simp [mem_function_iff]
  · intro i hi
    exact (not_mem_empty hi).elim

theorem empty_hasRationalHeadroom {q : V} (hq : q ∈ (rationals : V)) :
    HasRationalHeadroom (∅ : V) q := by
  obtain ⟨r, hr, hrq⟩ := exists_rational_lt hq
  exact ⟨hq, r, ⟨hr, by simp⟩, hrq⟩

end LO.FirstOrder.SetTheory
