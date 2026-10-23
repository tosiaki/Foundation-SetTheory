module

public import Foundation.FirstOrder.SetTheory.InternalSetTaitProofs

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- Total raw end-adjoin operation on a native graph. No assertion that
the supplied graph is a proof or even a function is built into the graph. -/
def internalSetProofSnoc.dfn : Semisentence ℒₛₑₜ 3 := f“e d Γ.
  !insert.dfn e (!kpair.dfn (!domain.dfn d) Γ) d”

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

noncomputable def internalSetProofSnoc (d Γ : V) : V :=
  insert ⟨domain d, Γ⟩ₖ d

instance internalSetProofSnoc.defined :
    ℒₛₑₜ-function₂[V] internalSetProofSnoc via internalSetProofSnoc.dfn :=
  ⟨fun v ↦ by simp [internalSetProofSnoc.dfn, internalSetProofSnoc]⟩

instance internalSetProofSnoc.definable :
    ℒₛₑₜ-function₂[V] internalSetProofSnoc := internalSetProofSnoc.defined.to_definable

/-- Foundation makes the new index fresh for every native function;
the domain need not be a natural number for this conclusion. -/
instance internalSetProofSnoc.isFunction (d Γ : V) [IsFunction d] :
    IsFunction (internalSetProofSnoc d Γ) :=
  IsFunction.insert d (domain d) Γ (mem_irrefl (domain d))

@[simp] theorem internalSetProofSnoc_domain (d Γ : V) :
    domain (internalSetProofSnoc d Γ) = succ (domain d) := by
  simp only [internalSetProofSnoc, domain_insert, succ]

@[simp] theorem internalSetProofSnoc_range (d Γ : V) :
    range (internalSetProofSnoc d Γ) = insert Γ (range d) := by
  simp only [internalSetProofSnoc, range_insert]

theorem internalSetProofSnoc_range_eq_union (d Γ : V) :
    range (internalSetProofSnoc d Γ) = range d ∪ {Γ} := by
  rw [internalSetProofSnoc_range]
  ext p
  simp [or_comm]

theorem internalSetProofSnoc_range_subset (d Γ : V) :
    range d ⊆ range (internalSetProofSnoc d Γ) := by
  intro p hp
  simpa only [internalSetProofSnoc_range, mem_insert] using Or.inr hp

theorem internalSetProofSnoc_mem_range_last (d Γ : V) :
    Γ ∈ range (internalSetProofSnoc d Γ) := by
  simp

theorem internalSetProofSnoc_value_old {d Γ i : V} [IsFunction d]
    (hi : i ∈ domain d) :
    (internalSetProofSnoc d Γ) ‘ i = d ‘ i := by
  apply value_eq_of_kpair_mem (IsFunction.mem_function _)
  apply mem_insert.mpr
  exact Or.inr ((IsFunction.value_eq_iff_kpair_mem hi).mp rfl)

theorem internalSetProofSnoc_value_last {d : V} [IsFunction d] (Γ : V) :
    (internalSetProofSnoc d Γ) ‘ (domain d) = Γ := by
  apply value_eq_of_kpair_mem (IsFunction.mem_function _)
  simp [internalSetProofSnoc]

@[simp] theorem internalSetProofSnoc_empty (Γ : V) :
    internalSetProofSnoc (∅ : V) Γ = {⟨(0 : V), Γ⟩ₖ} := by
  simp [internalSetProofSnoc, zero_def]

/-- Restriction at an earlier internal natural index cannot see the new
last row. No external standardness of the proof length is used. -/
theorem internalSetProofSnoc_prefix_old {d Γ i : V}
    (hn : domain d ∈ (ω : V)) (hi : i ∈ domain d) :
    internalSetProofPrefix (internalSetProofSnoc d Γ) i = internalSetProofPrefix d i := by
  unfold internalSetProofPrefix internalSetProofSnoc
  rw [restrict_insert_kpair_eq_restrict_of_not_mem]
  intro hni
  exact mem_irrefl (domain d) ((IsOrdinal.nat hn).transitive i hi (domain d) hni)

/-- At the new last index the earlier premise set is the full old range.
This identity needs functionhood but not a finite-domain assumption. -/
theorem internalSetProofSnoc_prefix_last {d : V} [IsFunction d] (Γ : V) :
    internalSetProofPrefix (internalSetProofSnoc d Γ) (domain d) = range d := by
  unfold internalSetProofPrefix internalSetProofSnoc
  rw [restrict_insert_kpair_eq_restrict_of_not_mem (mem_irrefl (domain d)),
    IsFunction.restrict_eq_self d (domain d) (subset_refl _)]

variable [V ⊧ₘ* 𝗭𝗙]

/-- Adjoin a justified sequent to an arbitrary native finite derivation.
The premise set for the final rule is exactly the old range. -/
theorem IsInternalSetTaitDerivation.snoc {T d Γ : V}
    (hd : IsInternalSetTaitDerivation T d)
    (hΓ : IsInternalSetTaitRule T (range d) Γ) :
    IsInternalSetTaitDerivation T (internalSetProofSnoc d Γ) := by
  letI := hd.isFunction
  refine ⟨inferInstance, ?_, ?_⟩
  · rw [internalSetProofSnoc_domain]
    exact ω_succ_closed hd.domain_mem_omega
  · intro i hi
    rw [internalSetProofSnoc_domain] at hi
    rcases mem_succ_iff.mp hi with rfl | hi
    · simpa only [internalSetProofSnoc_prefix_last, internalSetProofSnoc_value_last] using hΓ
    · simpa only [internalSetProofSnoc_prefix_old hd.domain_mem_omega hi,
        internalSetProofSnoc_value_old hi] using hd.step hi

end LO.FirstOrder.SetTheory
