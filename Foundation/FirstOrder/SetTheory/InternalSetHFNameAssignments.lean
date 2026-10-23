module

public import Foundation.FirstOrder.SetTheory.InternalSetHFAtomicDiagrams
public import Foundation.FirstOrder.SetTheory.InternalAssignmentQuotation

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Name every raw read of a parameter graph on its specified native
domain. The graph itself need not be a function or a well-formed code:
the existing total raw read and HF decoder defaults are preserved. -/
noncomputable def internalSetHFNameAssignment (n c : V) : V :=
  classFunctionRestriction (fun i ↦ internalSetHFName (c ‘ i)) (by definability) n

instance internalSetHFNameAssignment.definable :
    ℒₛₑₜ-function₂[V] internalSetHFNameAssignment := by
  have hd : ℒₛₑₜ-relation₃[V] (fun a n c ↦ ∀ p,
      p ∈ a ↔ ∃ i ∈ n, p = ⟨i,internalSetHFName (c ‘ i)⟩ₖ) := by definability
  apply hd.of_iff
  intro e
  simp only [mem_ext_iff,internalSetHFNameAssignment,mem_classFunctionRestriction]
  rfl

theorem mem_internalSetHFNameAssignment {n c p : V} :
    p ∈ internalSetHFNameAssignment n c ↔
      ∃ i ∈ n, p = ⟨i,internalSetHFName (c ‘ i)⟩ₖ :=
  mem_classFunctionRestriction

instance internalSetHFNameAssignment.isFunction (n c : V) :
    IsFunction (internalSetHFNameAssignment n c) :=
  classFunctionRestriction.isFunction _ _ _

@[simp] theorem internalSetHFNameAssignment_domain (n c : V) :
    domain (internalSetHFNameAssignment n c) = n :=
  domain_classFunctionRestriction _ _ _

theorem internalSetHFNameAssignment_value {n c i : V} (hi : i ∈ n) :
    (internalSetHFNameAssignment n c) ‘ i = internalSetHFName (c ‘ i) :=
  value_eq_of_kpair_mem (IsFunction.mem_function _)
    (kpair_mem_classFunctionRestriction.mpr ⟨hi,rfl⟩)

theorem internalSetHFNameAssignment_formula {n c i : V} (hi : i ∈ n) :
    IsInternalSetFormula (∅ : V) (1 : V) ((internalSetHFNameAssignment n c) ‘ i) := by
  rw [internalSetHFNameAssignment_value hi]
  exact internalSetHFName_formula _

/-- The matching assignment of represented values, not of raw codes. -/
noncomputable def internalSetHFDecodeAssignment (n c : V) : V :=
  classFunctionRestriction (fun i ↦ internalSetHFDecode (c ‘ i)) (by definability) n

instance internalSetHFDecodeAssignment.definable :
    ℒₛₑₜ-function₂[V] internalSetHFDecodeAssignment := by
  have hd : ℒₛₑₜ-relation₃[V] (fun a n c ↦ ∀ p,
      p ∈ a ↔ ∃ i ∈ n, p = ⟨i,internalSetHFDecode (c ‘ i)⟩ₖ) := by definability
  apply hd.of_iff
  intro e
  simp only [mem_ext_iff,internalSetHFDecodeAssignment,mem_classFunctionRestriction]
  rfl

theorem mem_internalSetHFDecodeAssignment {n c p : V} :
    p ∈ internalSetHFDecodeAssignment n c ↔
      ∃ i ∈ n, p = ⟨i,internalSetHFDecode (c ‘ i)⟩ₖ :=
  mem_classFunctionRestriction

instance internalSetHFDecodeAssignment.isFunction (n c : V) :
    IsFunction (internalSetHFDecodeAssignment n c) :=
  classFunctionRestriction.isFunction _ _ _

@[simp] theorem internalSetHFDecodeAssignment_domain (n c : V) :
    domain (internalSetHFDecodeAssignment n c) = n :=
  domain_classFunctionRestriction _ _ _

theorem internalSetHFDecodeAssignment_value {n c i : V} (hi : i ∈ n) :
    (internalSetHFDecodeAssignment n c) ‘ i = internalSetHFDecode (c ‘ i) :=
  value_eq_of_kpair_mem (IsFunction.mem_function _)
    (kpair_mem_classFunctionRestriction.mpr ⟨hi,rfl⟩)

/-- All reads decode to HF, even for a malformed source graph. -/
theorem internalSetHFDecodeAssignment_mem_function (n c : V) :
    internalSetHFDecodeAssignment n c ∈ cumulativeHierarchy (ω : V) ^ n := by
  apply mem_function.intro
  · intro p hp
    obtain ⟨i,hi,rfl⟩ := mem_internalSetHFDecodeAssignment.mp hp
    exact kpair_mem_iff.mpr ⟨hi,internalSetHFDecode_mem_cumulativeHierarchy_omega _⟩
  · intro i hi
    refine ⟨internalSetHFDecode (c ‘ i),
      kpair_mem_classFunctionRestriction.mpr ⟨hi,rfl⟩,?_⟩
    intro t ht
    exact (kpair_mem_classFunctionRestriction.mp ht).2

/-- Agreeing raw reads suffice. No injectivity of HF presentations is
asserted by either of these graph congruence theorems. -/
theorem internalSetHFNameAssignment_congr {n c d : V}
    (h : ∀ i ∈ n, c ‘ i = d ‘ i) :
    internalSetHFNameAssignment n c = internalSetHFNameAssignment n d := by
  ext p
  simp only [mem_internalSetHFNameAssignment]
  constructor <;> rintro ⟨i,hi,rfl⟩
  · exact ⟨i,hi,by rw [h i hi]⟩
  · exact ⟨i,hi,by rw [h i hi]⟩

theorem internalSetHFDecodeAssignment_congr {n c d : V}
    (h : ∀ i ∈ n, c ‘ i = d ‘ i) :
    internalSetHFDecodeAssignment n c = internalSetHFDecodeAssignment n d := by
  ext p
  simp only [mem_internalSetHFDecodeAssignment]
  constructor <;> rintro ⟨i,hi,rfl⟩
  · exact ⟨i,hi,by rw [h i hi]⟩
  · exact ⟨i,hi,by rw [h i hi]⟩

end LO.FirstOrder.SetTheory
