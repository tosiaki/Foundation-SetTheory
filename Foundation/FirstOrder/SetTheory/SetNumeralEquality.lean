module

public import Foundation.FirstOrder.SetTheory.SetSyntaxQuotation

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- Equality of native numeral literals reflects equality of their external
indices. `no_index` lets the generic simplification rule match concrete
numerals, which Lean's discrimination tree otherwise indexes separately. -/
@[simp] theorem ofNat_eq_iff (n m : ℕ) :
    (no_index (OfNat.ofNat n) : V) = no_index (OfNat.ofNat m) ↔ n = m :=
  SetSyntaxQuotation.natCode_eq_iff n m

end LO.FirstOrder.SetTheory
