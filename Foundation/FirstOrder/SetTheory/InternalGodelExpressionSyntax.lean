module

public import Foundation.FirstOrder.SetTheory.GodelOperations
public import Foundation.FirstOrder.SetTheory.InternalSetSyntax

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- Native finite expressions have a variable constructor and five binary
and five unary operation labels. Labels and variable indices are native
sets, not external natural numbers or an enumeration of quoted trees. -/
noncomputable def internalGodelVar (i : V) : V := ⟨(0 : V),i⟩ₖ
noncomputable def internalGodelBinary (o p q : V) : V := ⟨(1 : V),⟨o,⟨p,q⟩ₖ⟩ₖ⟩ₖ
noncomputable def internalGodelUnary (o p : V) : V := ⟨(2 : V),⟨o,p⟩ₖ⟩ₖ

instance internalGodelVar.definable : ℒₛₑₜ-function₁[V] internalGodelVar := by
  unfold internalGodelVar; definability
instance internalGodelBinary.definable : ℒₛₑₜ-function₃[V] internalGodelBinary := by
  unfold internalGodelBinary; definability
instance internalGodelUnary.definable : ℒₛₑₜ-function₂[V] internalGodelUnary := by
  unfold internalGodelUnary; definability

@[simp] theorem internalGodelVar_inj {i j : V} :
    internalGodelVar i = internalGodelVar j ↔ i = j := by
  simp only [internalGodelVar,kpair_iff,true_and]
@[simp] theorem internalGodelBinary_inj {o p q o' p' q' : V} :
    internalGodelBinary o p q = internalGodelBinary o' p' q' ↔
      o = o' ∧ p = p' ∧ q = q' := by
  simp only [internalGodelBinary,kpair_iff,true_and]
@[simp] theorem internalGodelUnary_inj {o p o' p' : V} :
    internalGodelUnary o p = internalGodelUnary o' p' ↔ o = o' ∧ p = p' := by
  simp only [internalGodelUnary,kpair_iff,true_and]

/-- The five binary labels are, in order, doubleton, product,
membership-restricted product, difference, and intersection. The explicit
empty default gives a total definable operation on arbitrary raw labels. -/
noncomputable def internalGodelBinaryValue (o x y : V) : V := by
  classical
  exact if o = 0 then doubleton x y else if o = 1 then x ×ˢ y
    else if o = 2 then membershipRestriction x y else if o = 3 then x \ y
    else if o = 4 then x ∩ y else ∅

/-- The five unary labels are union, domain, inverse, left-nested triple
cycle, and left-nested triple swap, in that order. -/
noncomputable def internalGodelUnaryValue (o x : V) : V := by
  classical
  exact if o = 0 then ⋃ˢ x else if o = 1 then domain x
    else if o = 2 then inverse x else if o = 3 then tripleCycle x
    else if o = 4 then tripleSwap x else ∅

instance internalGodelBinaryValue.definable : ℒₛₑₜ-function₃[V] internalGodelBinaryValue := by
  have hd : ℒₛₑₜ-relation₄[V] (fun z o x y ↦
      (o = 0 ∧ z = doubleton x y) ∨
      (o ≠ 0 ∧ o = 1 ∧ z = x ×ˢ y) ∨
      (o ≠ 0 ∧ o ≠ 1 ∧ o = 2 ∧ z = membershipRestriction x y) ∨
      (o ≠ 0 ∧ o ≠ 1 ∧ o ≠ 2 ∧ o = 3 ∧ z = x \ y) ∨
      (o ≠ 0 ∧ o ≠ 1 ∧ o ≠ 2 ∧ o ≠ 3 ∧ o = 4 ∧ z = x ∩ y) ∨
      (o ≠ 0 ∧ o ≠ 1 ∧ o ≠ 2 ∧ o ≠ 3 ∧ o ≠ 4 ∧ z = ∅)) := by definability
  apply hd.of_iff
  intro v
  change v 0 = internalGodelBinaryValue (v 1) (v 2) (v 3) ↔ _
  unfold internalGodelBinaryValue
  split_ifs <;> simp_all
instance internalGodelUnaryValue.definable : ℒₛₑₜ-function₂[V] internalGodelUnaryValue := by
  have hd : ℒₛₑₜ-relation₃[V] (fun z o x ↦
      (o = 0 ∧ z = ⋃ˢ x) ∨
      (o ≠ 0 ∧ o = 1 ∧ z = domain x) ∨
      (o ≠ 0 ∧ o ≠ 1 ∧ o = 2 ∧ z = inverse x) ∨
      (o ≠ 0 ∧ o ≠ 1 ∧ o ≠ 2 ∧ o = 3 ∧ z = tripleCycle x) ∨
      (o ≠ 0 ∧ o ≠ 1 ∧ o ≠ 2 ∧ o ≠ 3 ∧ o = 4 ∧ z = tripleSwap x) ∨
      (o ≠ 0 ∧ o ≠ 1 ∧ o ≠ 2 ∧ o ≠ 3 ∧ o ≠ 4 ∧ z = ∅)) := by definability
  apply hd.of_iff
  intro v
  change v 0 = internalGodelUnaryValue (v 1) (v 2) ↔ _
  unfold internalGodelUnaryValue
  split_ifs <;> simp_all

private theorem nativeTag_eq (i j : ℕ) : ((i : V) = (j : V)) ↔ i = j :=
  SetSyntaxQuotation.natCode_eq_iff i j

private theorem nativeTag_ne (i j : ℕ) (h : i ≠ j) : (i : V) ≠ (j : V) :=
  (nativeTag_eq i j).not.mpr h

@[simp] theorem internalGodelBinaryValue_zero (x y : V) :
    internalGodelBinaryValue 0 x y = doubleton x y := by simp [internalGodelBinaryValue]
@[simp] theorem internalGodelBinaryValue_one (x y : V) :
    internalGodelBinaryValue 1 x y = x ×ˢ y := by simp [internalGodelBinaryValue]
@[simp] theorem internalGodelBinaryValue_two (x y : V) :
    internalGodelBinaryValue 2 x y = membershipRestriction x y := by
  have h0 : (2 : V) ≠ 0 := nativeTag_ne 2 0 (by decide)
  have h1 : (2 : V) ≠ 1 := nativeTag_ne 2 1 (by decide)
  simp [internalGodelBinaryValue,h0,h1]
@[simp] theorem internalGodelBinaryValue_three (x y : V) :
    internalGodelBinaryValue 3 x y = x \ y := by
  have h0 : (3 : V) ≠ 0 := nativeTag_ne 3 0 (by decide)
  have h1 : (3 : V) ≠ 1 := nativeTag_ne 3 1 (by decide)
  have h2 : (3 : V) ≠ 2 := nativeTag_ne 3 2 (by decide)
  simp [internalGodelBinaryValue,h0,h1,h2]
@[simp] theorem internalGodelBinaryValue_four (x y : V) :
    internalGodelBinaryValue 4 x y = x ∩ y := by
  have h0 : (4 : V) ≠ 0 := nativeTag_ne 4 0 (by decide)
  have h1 : (4 : V) ≠ 1 := nativeTag_ne 4 1 (by decide)
  have h2 : (4 : V) ≠ 2 := nativeTag_ne 4 2 (by decide)
  have h3 : (4 : V) ≠ 3 := nativeTag_ne 4 3 (by decide)
  simp [internalGodelBinaryValue,h0,h1,h2,h3]
@[simp] theorem internalGodelUnaryValue_zero (x : V) :
    internalGodelUnaryValue 0 x = ⋃ˢ x := by simp [internalGodelUnaryValue]
@[simp] theorem internalGodelUnaryValue_one (x : V) :
    internalGodelUnaryValue 1 x = domain x := by simp [internalGodelUnaryValue]
@[simp] theorem internalGodelUnaryValue_two (x : V) :
    internalGodelUnaryValue 2 x = inverse x := by
  have h0 : (2 : V) ≠ 0 := nativeTag_ne 2 0 (by decide)
  have h1 : (2 : V) ≠ 1 := nativeTag_ne 2 1 (by decide)
  simp [internalGodelUnaryValue,h0,h1]
@[simp] theorem internalGodelUnaryValue_three (x : V) :
    internalGodelUnaryValue 3 x = tripleCycle x := by
  have h0 : (3 : V) ≠ 0 := nativeTag_ne 3 0 (by decide)
  have h1 : (3 : V) ≠ 1 := nativeTag_ne 3 1 (by decide)
  have h2 : (3 : V) ≠ 2 := nativeTag_ne 3 2 (by decide)
  simp [internalGodelUnaryValue,h0,h1,h2]
@[simp] theorem internalGodelUnaryValue_four (x : V) :
    internalGodelUnaryValue 4 x = tripleSwap x := by
  have h0 : (4 : V) ≠ 0 := nativeTag_ne 4 0 (by decide)
  have h1 : (4 : V) ≠ 1 := nativeTag_ne 4 1 (by decide)
  have h2 : (4 : V) ≠ 2 := nativeTag_ne 4 2 (by decide)
  have h3 : (4 : V) ≠ 3 := nativeTag_ne 4 3 (by decide)
  simp [internalGodelUnaryValue,h0,h1,h2,h3]

variable [V ⊧ₘ* 𝗭𝗙]

theorem rank_lt_internalGodelBinary_left (o p q : V) :
    rank p ∈ rank (internalGodelBinary o p q) := by
  exact (rank_isOrdinal (internalGodelBinary o p q)).transitive _ (rank_lt_kpair_right _ _) _
    ((rank_isOrdinal (⟨o,⟨p,q⟩ₖ⟩ₖ : V)).transitive _ (rank_lt_kpair_right _ _) _
      (rank_lt_kpair_left p q))
theorem rank_lt_internalGodelBinary_right (o p q : V) :
    rank q ∈ rank (internalGodelBinary o p q) := by
  exact (rank_isOrdinal (internalGodelBinary o p q)).transitive _ (rank_lt_kpair_right _ _) _
    ((rank_isOrdinal (⟨o,⟨p,q⟩ₖ⟩ₖ : V)).transitive _ (rank_lt_kpair_right _ _) _
      (rank_lt_kpair_right p q))
theorem rank_lt_internalGodelUnary (o p : V) :
    rank p ∈ rank (internalGodelUnary o p) := by
  exact (rank_isOrdinal (internalGodelUnary o p)).transitive _ (rank_lt_kpair_right _ _) _
    (rank_lt_kpair_right o p)

end LO.FirstOrder.SetTheory
