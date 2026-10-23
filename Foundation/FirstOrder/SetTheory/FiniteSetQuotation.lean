module

public import Foundation.FirstOrder.SetTheory.FiniteSetInduction

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

private noncomputable def quoteListAsSet {α : Type*} (q : α → V) (s : List α) : V :=
  s.foldr (fun a S ↦ insert (q a) S) ∅

private theorem mem_quoteListAsSet {α : Type*} (q : α → V) (s : List α) (x : V) :
    x ∈ quoteListAsSet q s ↔ ∃ a ∈ s, x = q a := by
  induction s with
  | nil => simp [quoteListAsSet]
  | cons a s ih =>
    change x ∈ insert (q a) (quoteListAsSet q s) ↔ ∃ b ∈ a :: s, x = q b
    simp [ih]

/-- The image of a finite external set as a native finite set. This only
quotes the supplied finite domain; it does not internalize an arbitrary
external infinite function. Membership determines the result independently
of the chosen list representative. -/
noncomputable def quoteInternalFiniteSet {α : Type*} (q : α → V) (s : Finset α) : V :=
  s.toList.foldr (fun a S ↦ insert (q a) S) ∅

@[simp] theorem mem_quoteInternalFiniteSet {α : Type*} {q : α → V} {s : Finset α} {x : V} :
    x ∈ quoteInternalFiniteSet q s ↔ ∃ a ∈ s, x = q a := by
  classical
  change x ∈ quoteListAsSet q s.toList ↔ _
  simp only [mem_quoteListAsSet, Finset.mem_toList]

@[simp] theorem quoteInternalFiniteSet_empty {α : Type*} (q : α → V) :
    quoteInternalFiniteSet q (∅ : Finset α) = (∅ : V) := by
  ext x
  simp

@[simp] theorem quoteInternalFiniteSet_insert {α : Type*} [DecidableEq α]
    (q : α → V) (a : α) (s : Finset α) :
    quoteInternalFiniteSet q (insert a s) = insert (q a) (quoteInternalFiniteSet q s) := by
  ext x
  simp

theorem quoteInternalFiniteSet_union {α : Type*} [DecidableEq α]
    (q : α → V) (s t : Finset α) :
    quoteInternalFiniteSet q (s ∪ t) = quoteInternalFiniteSet q s ∪ quoteInternalFiniteSet q t := by
  ext x
  simp only [mem_quoteInternalFiniteSet, Finset.mem_union, mem_union_iff,
    or_and_right, exists_or]

variable [V ⊧ₘ* 𝗭𝗙]

private theorem quoteListAsSet_isFinite {α : Type*} (q : α → V) (s : List α) :
    IsFinite (quoteListAsSet q s) := by
  induction s with
  | nil => exact IsFinite.of_mem_ω zero_mem_ω
  | cons a s ih =>
    simpa only [quoteListAsSet, insert_def] using (IsFinite.singleton (q a)).union ih

theorem quoteInternalFiniteSet_isFinite {α : Type*} (q : α → V) (s : Finset α) :
    IsFinite (quoteInternalFiniteSet q s) :=
  quoteListAsSet_isFinite q s.toList

end LO.FirstOrder.SetTheory
