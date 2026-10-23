module

public import Foundation.FirstOrder.SetTheory.InternalSetHFDecode
public import Foundation.FirstOrder.SetTheory.InternalSetInsertName

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- Compile insertion-tree nodes to native formula names. The decoder and
compiler have the same branches, including the explicit empty default. -/
def internalSetHFNameStep.dfn : Semisentence ℒₛₑₜ 3 := f“y c h.
  (!IsKPair.dfn c ∧ !internalSetInsertName.dfn y
    (!value.dfn h (!kpair.π₁.dfn c)) (!value.dfn h (!kpair.π₂.dfn c))) ∨
  (¬!IsKPair.dfn c ∧ !internalSetEmptyName.dfn y)”

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

noncomputable def internalSetHFNameStep (c h : V) : V := by
  classical
  exact if IsKPair c then internalSetInsertName (h ‘ (kpair.π₁ c)) (h ‘ (kpair.π₂ c))
    else internalSetEmptyName

instance internalSetHFNameStep.defined :
    ℒₛₑₜ-function₂[V] internalSetHFNameStep via internalSetHFNameStep.dfn := by
  refine ⟨fun v ↦ ?_⟩
  classical
  simp [internalSetHFNameStep.dfn]
  unfold internalSetHFNameStep
  split_ifs <;> simp_all

instance internalSetHFNameStep.definable : ℒₛₑₜ-function₂[V] internalSetHFNameStep :=
  internalSetHFNameStep.defined.to_definable

/-- A native formula naming the value decoded from c, not necessarily c
itself. Its source may be internally nonstandard or malformed; every
nonpair leaf is consistently interpreted as the empty set. -/
noncomputable def internalSetHFName (c : V) : V :=
  rankRecursion internalSetHFNameStep internalSetHFNameStep.definable c

def internalSetHFName.dfn : Semisentence ℒₛₑₜ 2 :=
  rankRecursion.dfn internalSetHFNameStep.dfn

instance internalSetHFName.defined :
    ℒₛₑₜ-function₁[V] internalSetHFName via internalSetHFName.dfn := by
  unfold internalSetHFName internalSetHFName.dfn
  infer_instance

instance internalSetHFName.definable : ℒₛₑₜ-function₁[V] internalSetHFName :=
  internalSetHFName.defined.to_definable

theorem internalSetHFName_of_not_pair {c : V} (hc : ¬ IsKPair c) :
    internalSetHFName c = internalSetEmptyName := by
  rw [internalSetHFName, rankRecursion_eq]
  simp [internalSetHFNameStep, hc]

@[simp] theorem internalSetHFName_empty :
    internalSetHFName (∅ : V) = internalSetEmptyName :=
  internalSetHFName_of_not_pair (fun h ↦ h.ne_empty rfl)

@[simp] theorem internalSetHFName_kpair (x y : V) :
    internalSetHFName ⟨x,y⟩ₖ = internalSetInsertName (internalSetHFName x) (internalSetHFName y) := by
  rw [internalSetHFName, rankRecursion_eq]
  simp only [internalSetHFNameStep, isKPair_kpair, if_true, kpair.π₁_kpair, kpair.π₂_kpair]
  rw [rankRecursion_history_value _ _ (rank_lt_kpair_left x y),
    rankRecursion_history_value _ _ (rank_lt_kpair_right x y)]
  rfl

/-- Every output is a genuine closed unary native formula, not just the
outputs from externally quoted finite codes. -/
theorem internalSetHFName_formula (c : V) :
    IsInternalSetFormula (∅ : V) (1 : V) (internalSetHFName c) := by
  have hAll : ∀ c : V, True →
      IsInternalSetFormula (∅ : V) (1 : V) (internalSetHFName c) := by
    apply classRelation_induction (fun _ : V ↦ True) rankPrecedes
      rankTrueClass_definable rankPrecedes.definable rankPrecedes_isWellFoundedClassRelation
      (fun c ↦ IsInternalSetFormula (∅ : V) (1 : V) (internalSetHFName c)) (by definability)
    intro c _ ih
    by_cases hc : IsKPair c
    · obtain ⟨x,y,rfl⟩ := hc
      rw [internalSetHFName_kpair]
      exact (ih x trivial (rank_lt_kpair_left x y)).insertName
        (ih y trivial (rank_lt_kpair_right x y))
    · rw [internalSetHFName_of_not_pair hc]
      exact internalSetEmptyName_formula
  exact hAll c trivial

end LO.FirstOrder.SetTheory

