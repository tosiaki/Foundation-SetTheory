module

public import Foundation.FirstOrder.SetTheory.InternalSetHFNameAssignments

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Restrict total raw graph reads to the specified native domain. The
source need not be a function, and no source value is filtered by a
term grammar, HF bound, or externally standard presentation. -/
noncomputable def internalSetRawAssignmentRestriction (n c : V) : V :=
  classFunctionRestriction (fun i ↦ c ‘ i) (by definability) n

instance internalSetRawAssignmentRestriction.definable :
    ℒₛₑₜ-function₂[V] internalSetRawAssignmentRestriction := by
  have hd : ℒₛₑₜ-relation₃[V] (fun r n c ↦ ∀ p,
      p ∈ r ↔ ∃ i ∈ n, p = ⟨i,c ‘ i⟩ₖ) := by definability
  apply hd.of_iff
  intro e
  simp only [mem_ext_iff,internalSetRawAssignmentRestriction,mem_classFunctionRestriction]
  rfl

theorem mem_internalSetRawAssignmentRestriction {n c p : V} :
    p ∈ internalSetRawAssignmentRestriction n c ↔ ∃ i ∈ n, p = ⟨i,c ‘ i⟩ₖ :=
  mem_classFunctionRestriction

instance internalSetRawAssignmentRestriction.isFunction (n c : V) :
    IsFunction (internalSetRawAssignmentRestriction n c) :=
  classFunctionRestriction.isFunction _ _ _

@[simp] theorem internalSetRawAssignmentRestriction_domain (n c : V) :
    domain (internalSetRawAssignmentRestriction n c) = n :=
  domain_classFunctionRestriction _ _ _

theorem internalSetRawAssignmentRestriction_value {n c i : V} (hi : i ∈ n) :
    (internalSetRawAssignmentRestriction n c) ‘ i = c ‘ i :=
  value_eq_of_kpair_mem (IsFunction.mem_function _)
    (kpair_mem_classFunctionRestriction.mpr ⟨hi,rfl⟩)

theorem internalSetRawAssignmentRestriction_mem_function (n c : V) :
    internalSetRawAssignmentRestriction n c ∈
      range (internalSetRawAssignmentRestriction n c) ^ n := by
  simpa only [internalSetRawAssignmentRestriction_domain] using
    IsFunction.mem_function (internalSetRawAssignmentRestriction n c)

/-- Prepend a raw value using a carrier which contains every old raw
read. In contrast to a typed term tuple constructor, arbitrary values
cannot disappear through the carrier restriction of assignmentPrepend. -/
noncomputable def internalSetRawAssignmentPrepend (n d c : V) : V :=
  let r := internalSetRawAssignmentRestriction n c
  assignmentPrepend (insert d (range r)) n d r

instance internalSetRawAssignmentPrepend.definable :
    ℒₛₑₜ-function₃[V] internalSetRawAssignmentPrepend := by
  change ℒₛₑₜ-function₃[V] (fun n d c ↦
    assignmentPrepend (insert d (range (internalSetRawAssignmentRestriction n c))) n d
      (internalSetRawAssignmentRestriction n c))
  have hR : ℒₛₑₜ-function₃[V] (fun n _d c ↦ internalSetRawAssignmentRestriction n c) :=
    Language.DefinableFunction₂.comp (F := internalSetRawAssignmentRestriction)
      (Language.DefinableFunction.projection 0) (Language.DefinableFunction.projection 2)
  exact Language.DefinableFunction₄.comp (F := assignmentPrepend)
    (Language.DefinableFunction₂.comp (F := insert)
      (Language.DefinableFunction.projection 1)
      (Language.DefinableFunction₁.comp (F := range) hR))
    (Language.DefinableFunction.projection 0)
    (Language.DefinableFunction.projection 1) hR

private theorem raw_prepend_old_valid {n d c : V} (hn : n ∈ (ω : V)) :
    IsInternalAssignment (insert d (range (internalSetRawAssignmentRestriction n c))) n
      (internalSetRawAssignmentRestriction n c) := by
  refine ⟨hn,mem_function_of_mem_function_of_subset
    (internalSetRawAssignmentRestriction_mem_function n c) ?_⟩
  intro x hx
  exact mem_insert.mpr (Or.inr hx)

theorem internalSetRawAssignmentPrepend_valid {n d c : V} (hn : n ∈ (ω : V)) :
    IsInternalAssignment (insert d (range (internalSetRawAssignmentRestriction n c))) (succ n)
      (internalSetRawAssignmentPrepend n d c) :=
  (raw_prepend_old_valid hn).prepend (by simp)

theorem internalSetRawAssignmentPrepend_mem_function {n d c : V} (hn : n ∈ (ω : V)) :
    internalSetRawAssignmentPrepend n d c ∈
      (insert d (range (internalSetRawAssignmentRestriction n c))) ^ (succ n) :=
  (internalSetRawAssignmentPrepend_valid hn).2

theorem internalSetRawAssignmentPrepend_isFunction {n d c : V} (hn : n ∈ (ω : V)) :
    IsFunction (internalSetRawAssignmentPrepend n d c) :=
  (internalSetRawAssignmentPrepend_valid hn).isFunction

theorem internalSetRawAssignmentPrepend_domain {n d c : V} (hn : n ∈ (ω : V)) :
    domain (internalSetRawAssignmentPrepend n d c) = succ n :=
  (internalSetRawAssignmentPrepend_valid hn).domain_eq

theorem internalSetRawAssignmentPrepend_zero {n d c : V} (hn : n ∈ (ω : V)) :
    (internalSetRawAssignmentPrepend n d c) ‘ (0 : V) = d :=
  assignmentPrepend_zero (raw_prepend_old_valid hn) (by simp)

theorem internalSetRawAssignmentPrepend_succ {n d c i : V}
    (hn : n ∈ (ω : V)) (hi : i ∈ n) :
    (internalSetRawAssignmentPrepend n d c) ‘ (succ i) = c ‘ i := by
  change (assignmentPrepend (insert d (range (internalSetRawAssignmentRestriction n c))) n d
    (internalSetRawAssignmentRestriction n c)) ‘ (succ i) = _
  rw [assignmentPrepend_succ (raw_prepend_old_valid hn) (by simp) hi,
    internalSetRawAssignmentRestriction_value hi]

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem raw_zero_mem_succ {n : V} (hn : n ∈ (ω : V)) : (0 : V) ∈ succ n := by
  letI := IsOrdinal.nat hn
  have hZero : (∅ : V) ∈ succ n :=
    IsOrdinal.empty_mem_iff_nonempty.mpr ⟨n,mem_succ_self n⟩
  simpa only [zero_def] using hZero

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem raw_succ_mem_succ {n i : V} (hn : n ∈ (ω : V)) (hi : i ∈ n) :
    succ i ∈ succ n := by
  letI := IsOrdinal.nat hn
  letI := IsOrdinal.nat (IsOrdinal.ω.transitive _ hn _ hi)
  exact mem_succ_iff.mpr (IsOrdinal.subset_iff.mp (IsOrdinal.succ_subset_of_mem hi))

/-- Name assignments read the new presentation at zero. -/
theorem internalSetHFNameAssignment_rawPrepend_zero {n d c : V} (hn : n ∈ (ω : V)) :
    (internalSetHFNameAssignment (succ n) (internalSetRawAssignmentPrepend n d c)) ‘ (0 : V) =
      internalSetHFName d := by
  rw [internalSetHFNameAssignment_value (raw_zero_mem_succ hn),
    internalSetRawAssignmentPrepend_zero hn]

/-- Old raw presentations keep their names at successor positions. -/
theorem internalSetHFNameAssignment_rawPrepend_succ {n d c i : V}
    (hn : n ∈ (ω : V)) (hi : i ∈ n) :
    (internalSetHFNameAssignment (succ n) (internalSetRawAssignmentPrepend n d c)) ‘ (succ i) =
      internalSetHFName (c ‘ i) := by
  rw [internalSetHFNameAssignment_value (raw_succ_mem_succ hn hi),
    internalSetRawAssignmentPrepend_succ hn hi]

theorem internalSetHFDecodeAssignment_rawPrepend_zero {n d c : V} (hn : n ∈ (ω : V)) :
    (internalSetHFDecodeAssignment (succ n) (internalSetRawAssignmentPrepend n d c)) ‘ (0 : V) =
      internalSetHFDecode d := by
  rw [internalSetHFDecodeAssignment_value (raw_zero_mem_succ hn),
    internalSetRawAssignmentPrepend_zero hn]

theorem internalSetHFDecodeAssignment_rawPrepend_succ {n d c i : V}
    (hn : n ∈ (ω : V)) (hi : i ∈ n) :
    (internalSetHFDecodeAssignment (succ n) (internalSetRawAssignmentPrepend n d c)) ‘ (succ i) =
      internalSetHFDecode (c ‘ i) := by
  rw [internalSetHFDecodeAssignment_value (raw_succ_mem_succ hn hi),
    internalSetRawAssignmentPrepend_succ hn hi]

end LO.FirstOrder.SetTheory
