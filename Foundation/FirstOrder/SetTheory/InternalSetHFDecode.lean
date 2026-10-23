module

public import Foundation.FirstOrder.SetTheory.InternalSetCodeTree
public import Foundation.FirstOrder.SetTheory.InternalSetFiniteWitnessBounds
public import Foundation.FirstOrder.SetTheory.RankRecursionDefinitions

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- Fixed graph of one native adjunction-tree decoding step. An actual
Kuratowski pair encodes insertion; every other raw node decodes to empty. -/
def internalSetHFDecodeStep.dfn : Semisentence ℒₛₑₜ 3 := f“y c h.
  (!IsKPair.dfn c ∧ !insert.dfn y (!value.dfn h (!kpair.π₁.dfn c))
    (!value.dfn h (!kpair.π₂.dfn c))) ∨
  (¬!IsKPair.dfn c ∧ !isEmpty y)”

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

noncomputable def internalSetHFDecodeStep (c h : V) : V := by
  classical
  exact if IsKPair c then insert (h ‘ (kpair.π₁ c)) (h ‘ (kpair.π₂ c)) else ∅

instance internalSetHFDecodeStep.defined :
    ℒₛₑₜ-function₂[V] internalSetHFDecodeStep via internalSetHFDecodeStep.dfn := by
  refine ⟨fun v ↦ ?_⟩
  classical
  simp [internalSetHFDecodeStep.dfn, isEmpty_iff_eq_empty]
  unfold internalSetHFDecodeStep
  split_ifs <;> simp_all

instance internalSetHFDecodeStep.definable : ℒₛₑₜ-function₂[V] internalSetHFDecodeStep :=
  internalSetHFDecodeStep.defined.to_definable

/-- Decode a native insertion tree by internal rank recursion. Inputs are
not required to be externally standard, grammatical, or hereditarily finite.
The encoding is intentionally not injective. -/
noncomputable def internalSetHFDecode (c : V) : V :=
  rankRecursion internalSetHFDecodeStep internalSetHFDecodeStep.definable c

def internalSetHFDecode.dfn : Semisentence ℒₛₑₜ 2 :=
  rankRecursion.dfn internalSetHFDecodeStep.dfn

instance internalSetHFDecode.defined :
    ℒₛₑₜ-function₁[V] internalSetHFDecode via internalSetHFDecode.dfn := by
  unfold internalSetHFDecode internalSetHFDecode.dfn
  infer_instance

instance internalSetHFDecode.definable : ℒₛₑₜ-function₁[V] internalSetHFDecode :=
  internalSetHFDecode.defined.to_definable

theorem internalSetHFDecode_of_not_pair {c : V} (hc : ¬ IsKPair c) :
    internalSetHFDecode c = ∅ := by
  rw [internalSetHFDecode, rankRecursion_eq]
  simp [internalSetHFDecodeStep, hc]

@[simp] theorem internalSetHFDecode_empty : internalSetHFDecode (∅ : V) = ∅ :=
  internalSetHFDecode_of_not_pair (fun h ↦ h.ne_empty rfl)

@[simp] theorem internalSetHFDecode_kpair (x y : V) :
    internalSetHFDecode ⟨x,y⟩ₖ = insert (internalSetHFDecode x) (internalSetHFDecode y) := by
  rw [internalSetHFDecode, rankRecursion_eq]
  simp only [internalSetHFDecodeStep, isKPair_kpair, if_true, kpair.π₁_kpair, kpair.π₂_kpair]
  rw [rankRecursion_history_value _ _ (rank_lt_kpair_left x y),
    rankRecursion_history_value _ _ (rank_lt_kpair_right x y)]
  rfl

/-- The decoded value lies in any native set containing empty and closed
under insertion. This is native rank induction, not an external tree walk. -/
theorem internalSetHFDecode_mem_closed {A : V} (h0 : (∅ : V) ∈ A)
    (hInsert : ∀ x ∈ A, ∀ s ∈ A, insert x s ∈ A) (c : V) :
    internalSetHFDecode c ∈ A := by
  have hAll : ∀ c : V, True → internalSetHFDecode c ∈ A := by
    apply classRelation_induction (fun _ : V ↦ True) rankPrecedes
      rankTrueClass_definable rankPrecedes.definable rankPrecedes_isWellFoundedClassRelation
      (fun c ↦ internalSetHFDecode c ∈ A) (by definability)
    intro c _ ih
    by_cases hc : IsKPair c
    · obtain ⟨x,y,rfl⟩ := hc
      rw [internalSetHFDecode_kpair]
      exact hInsert _ (ih x trivial (rank_lt_kpair_left x y))
        _ (ih y trivial (rank_lt_kpair_right x y))
    · rw [internalSetHFDecode_of_not_pair hc]
      exact h0
  exact hAll c trivial

/-- Every raw code decodes to an internally hereditarily finite set.
Malformed leaves are explicit empty defaults, not purported names for
their original raw values. -/
theorem internalSetHFDecode_mem_cumulativeHierarchy_omega (c : V) :
    internalSetHFDecode c ∈ cumulativeHierarchy (ω : V) :=
  internalSetHFDecode_mem_closed isLimitOrdinal_omega.empty_mem_cumulativeHierarchy
    (fun _ hx _ hs ↦ isLimitOrdinal_omega.insert_mem_cumulativeHierarchy hx hs) c

end LO.FirstOrder.SetTheory

