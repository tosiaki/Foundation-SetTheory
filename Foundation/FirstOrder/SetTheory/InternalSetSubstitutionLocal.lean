module

public import Foundation.FirstOrder.SetTheory.InternalSetSubstitutionDefinitions
public import Foundation.FirstOrder.SetTheory.InternalSetNegationLocal

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- The two-level recursive reads of native substitution. The formula
node and binder depth are separate: a quantifier decreases the former
but increases the latter. No grammar or finiteness guard is inserted. -/
def internalSetSubstRead.dfn : Semisentence ℒₛₑₜ 4 := f“q l p k.
  (((!kpair.π₁.dfn p = !((SetCodeExpr.nat 4).name) ∨
      !kpair.π₁.dfn p = !((SetCodeExpr.nat 5).name))) ∧
    (q = !kpair.π₁.dfn (!kpair.π₂.dfn p) ∨
      q = !kpair.π₂.dfn (!kpair.π₂.dfn p)) ∧ l = k) ∨
  (((!kpair.π₁.dfn p = !((SetCodeExpr.nat 6).name) ∨
      !kpair.π₁.dfn p = !((SetCodeExpr.nat 7).name))) ∧
    q = !kpair.π₂.dfn p ∧ l = !succ.dfn k)”

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

def internalSetSubstRead (q l p k : V) : Prop :=
  ((kpair.π₁ p = (4 : V) ∨ kpair.π₁ p = (5 : V)) ∧
    (q = kpair.π₁ (kpair.π₂ p) ∨ q = kpair.π₂ (kpair.π₂ p)) ∧ l = k) ∨
  ((kpair.π₁ p = (6 : V) ∨ kpair.π₁ p = (7 : V)) ∧
    q = kpair.π₂ p ∧ l = succ k)

instance internalSetSubstRead.defined :
    ℒₛₑₜ-relation₄[V] internalSetSubstRead via internalSetSubstRead.dfn :=
  ⟨fun v ↦ by simp [internalSetSubstRead.dfn, internalSetSubstRead]⟩

instance internalSetSubstRead.definable : ℒₛₑₜ-relation₄[V] internalSetSubstRead :=
  internalSetSubstRead.defined.to_definable

/-- Agreement is needed only at the actual child/depth pairs. Histories
may be arbitrary raw sets, not necessarily functions or depth tables. -/
theorem internalSetSubstStepAt_local {s p h₁ h₂ k : V}
    (hAgree : ∀ q l, internalSetSubstRead q l p k →
      (h₁ ‘ q) ‘ l = (h₂ ‘ q) ‘ l) :
    internalSetSubstStepAt s p h₁ k = internalSetSubstStepAt s p h₂ k := by
  classical
  unfold internalSetSubstStepAt
  split_ifs with h0 h1 h2 h3 h4 h5 h6 h7 <;> try rfl
  · rw [hAgree _ _ (Or.inl ⟨Or.inl h4,Or.inl rfl,rfl⟩),
      hAgree _ _ (Or.inl ⟨Or.inl h4,Or.inr rfl,rfl⟩)]
  · rw [hAgree _ _ (Or.inl ⟨Or.inr h5,Or.inl rfl,rfl⟩),
      hAgree _ _ (Or.inl ⟨Or.inr h5,Or.inr rfl,rfl⟩)]
  · rw [hAgree _ _ (Or.inr ⟨Or.inl h6,rfl,rfl⟩)]
  · rw [hAgree _ _ (Or.inr ⟨Or.inr h7,rfl,rfl⟩)]

variable [V ⊧ₘ* 𝗭𝗙]

/-- The underlying formula child decreases rank at native HF inputs.
There is deliberately no claim about the rank of the packed child/depth
pair, or about arbitrary infinite malformed formula inputs. -/
theorem internalSetSubstRead_rank_lt_of_hf {q l p k : V}
    (hp : p ∈ cumulativeHierarchy (ω : V))
    (hRead : internalSetSubstRead q l p k) : rank q ∈ rank p := by
  apply internalSetNegChild_rank_lt_of_hf hp
  rcases hRead with ⟨hTag,hChild,_hDepth⟩ | ⟨hTag,hChild,_hDepth⟩
  · exact Or.inl ⟨hTag,hChild⟩
  · exact Or.inr ⟨hTag,hChild⟩

/-- Every old substitution table is a genuine total native function on
omega, independently of its seed or the shape of its formula argument. -/
theorem internalSetSubstTable_isFunction (s p : V) :
    IsFunction (internalSetSubstTable s p) := by
  rw [internalSetSubstTable,rankRecursion_eq,internalSetSubstStep]
  infer_instance

theorem internalSetSubstTable_domain (s p : V) :
    domain (internalSetSubstTable s p) = (ω : V) := by
  rw [internalSetSubstTable,rankRecursion_eq,internalSetSubstStep,
    domain_classFunctionRestriction]

/-- In particular, even a closed HF seed does not make the full table
HF. Finite computation certificates must retain only requested depths. -/
theorem internalSetSubstTable_not_mem_cumulativeHierarchy_omega (s p : V) :
    internalSetSubstTable s p ∉ cumulativeHierarchy (ω : V) := by
  intro hTable
  have hDomain := IsOrdinal.ω.domain_mem_cumulativeHierarchy hTable
  rw [internalSetSubstTable_domain] at hDomain
  have hRank := rank_mem_omega_of_mem_cumulativeHierarchy_omega hDomain
  rw [rank_ordinal IsOrdinal.ω] at hRank
  exact mem_irrefl (ω : V) hRank

/-- Exact pointwise recurrence for the unchanged old substitution. A
sparse history is sufficient if it agrees at the actual reads. Only the
formula input is required HF and only the requested depth is required
native-natural; the substitution seed and history remain arbitrary. -/
theorem internalSetSubstPackedAt_eq_of_read_agreement {s p k h : V}
    (hp : p ∈ cumulativeHierarchy (ω : V)) (hk : k ∈ (ω : V))
    (hAgree : ∀ q l, internalSetSubstRead q l p k →
      (h ‘ q) ‘ l = internalSetSubstPackedAt s l q) :
    internalSetSubstPackedAt s k p = internalSetSubstStepAt s p h k := by
  let H := classFunctionRestriction (rankRecursion (internalSetSubstStep s) (by definability))
    (rankRecursion.definable (internalSetSubstStep s) (by definability))
    (cumulativeHierarchy (rank p))
  have hAt : internalSetSubstPackedAt s k p = internalSetSubstStepAt s p H k := by
    unfold internalSetSubstPackedAt internalSetSubstTable
    rw [rankRecursion_eq]
    unfold internalSetSubstStep
    exact value_eq_of_kpair_mem (IsFunction.mem_function _)
      (kpair_mem_classFunctionRestriction.mpr ⟨hk,rfl⟩)
  refine hAt.trans (internalSetSubstStepAt_local ?_)
  intro q l hRead
  have hValue : H ‘ q = internalSetSubstTable s q :=
    rankRecursion_history_value (internalSetSubstStep s) (by definability)
      (internalSetSubstRead_rank_lt_of_hf hp hRead)
  exact (congrArg (fun z : V ↦ z ‘ l) hValue).trans (hAgree q l hRead).symm

end LO.FirstOrder.SetTheory
