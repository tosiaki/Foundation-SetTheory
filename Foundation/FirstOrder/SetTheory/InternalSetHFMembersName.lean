module

public import Foundation.FirstOrder.SetTheory.InternalSetHFName

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- A fixed graph for compiling the members of an insertion presentation.
The head is named by HFName; only the tail is read recursively. -/
def internalSetHFMembersNameStep.dfn : Semisentence ℒₛₑₜ 3 := f“y c h.
  (!IsKPair.dfn c ∧ !internalSetOr.dfn y
    (!internalSetHFName.dfn (!kpair.π₁.dfn c)) (!value.dfn h (!kpair.π₂.dfn c))) ∨
  (¬!IsKPair.dfn c ∧ !internalSetFalsum.dfn y)”

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

noncomputable def internalSetHFMembersNameStep (c h : V) : V := by
  classical
  exact if IsKPair c then
    internalSetOr (internalSetHFName (kpair.π₁ c)) (h ‘ (kpair.π₂ c))
  else internalSetFalsum

instance internalSetHFMembersNameStep.defined :
    ℒₛₑₜ-function₂[V] internalSetHFMembersNameStep via internalSetHFMembersNameStep.dfn := by
  refine ⟨fun v ↦ ?_⟩
  classical
  simp [internalSetHFMembersNameStep.dfn]
  unfold internalSetHFMembersNameStep
  split_ifs <;> simp_all

instance internalSetHFMembersNameStep.definable :
    ℒₛₑₜ-function₂[V] internalSetHFMembersNameStep :=
  internalSetHFMembersNameStep.defined.to_definable

/-- A closed unary disjunction of the names of decoded members. The
compiler is total on raw native presentations, including malformed and
internally nonstandard inputs. No external enumeration is constructed. -/
noncomputable def internalSetHFMembersName (c : V) : V :=
  rankRecursion internalSetHFMembersNameStep internalSetHFMembersNameStep.definable c

def internalSetHFMembersName.dfn : Semisentence ℒₛₑₜ 2 :=
  rankRecursion.dfn internalSetHFMembersNameStep.dfn

instance internalSetHFMembersName.defined :
    ℒₛₑₜ-function₁[V] internalSetHFMembersName via internalSetHFMembersName.dfn := by
  unfold internalSetHFMembersName internalSetHFMembersName.dfn
  infer_instance

instance internalSetHFMembersName.definable :
    ℒₛₑₜ-function₁[V] internalSetHFMembersName :=
  internalSetHFMembersName.defined.to_definable

/-- Every nonpair presentation has no decoded members. Its membership
name is literally falsum, rather than the name of the empty set. -/
theorem internalSetHFMembersName_of_not_pair {c : V} (hc : ¬ IsKPair c) :
    internalSetHFMembersName c = internalSetFalsum := by
  rw [internalSetHFMembersName,rankRecursion_eq]
  simp [internalSetHFMembersNameStep,hc]

@[simp] theorem internalSetHFMembersName_empty :
    internalSetHFMembersName (∅ : V) = internalSetFalsum :=
  internalSetHFMembersName_of_not_pair (fun h ↦ h.ne_empty rfl)

/-- Insertion contributes the head name or the recursive tail's
membership name. This is an exact native syntax equation. -/
@[simp] theorem internalSetHFMembersName_kpair (x y : V) :
    internalSetHFMembersName ⟨x,y⟩ₖ =
      internalSetOr (internalSetHFName x) (internalSetHFMembersName y) := by
  rw [internalSetHFMembersName,rankRecursion_eq]
  simp only [internalSetHFMembersNameStep,isKPair_kpair,if_true,kpair.π₁_kpair,kpair.π₂_kpair]
  rw [rankRecursion_history_value _ _ (rank_lt_kpair_right x y)]
  rfl

/-- Grammar holds for every raw source by definable native rank
induction. Neither source codes nor output formula trees are required
to be externally standard. -/
theorem internalSetHFMembersName_formula (c : V) :
    IsInternalSetFormula (∅ : V) (1 : V) (internalSetHFMembersName c) := by
  have hAll : ∀ c : V, True →
      IsInternalSetFormula (∅ : V) (1 : V) (internalSetHFMembersName c) := by
    apply classRelation_induction (fun _ : V ↦ True) rankPrecedes
      rankTrueClass_definable rankPrecedes.definable rankPrecedes_isWellFoundedClassRelation
      (fun c ↦ IsInternalSetFormula (∅ : V) (1 : V) (internalSetHFMembersName c)) (by definability)
    intro c _ ih
    by_cases hc : IsKPair c
    · obtain ⟨x,y,rfl⟩ := hc
      rw [internalSetHFMembersName_kpair]
      exact isInternalSetFormula_or_iff.mpr
        ⟨internalSetHFName_formula x,ih y trivial (rank_lt_kpair_right x y)⟩
    · rw [internalSetHFMembersName_of_not_pair hc]
      exact isInternalSetFormula_falsum_iff.mpr (ofNat_mem_ω 1)
  exact hAll c trivial

end LO.FirstOrder.SetTheory
