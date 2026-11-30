module

public import Foundation.FirstOrder.SetTheory.InternalGodelParameterAmalgamation
public import Foundation.FirstOrder.SetTheory.InternalGodelReindexing

@[expose] public section
namespace LO.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem generation_opcode (i : Fin 5) : ((i : ℕ) : V) ∈ (5 : V) :=
  (SetSyntaxQuotation.natCode_mem_iff i 5).mpr i.isLt

/-- Native generated objects are closed under each binary opcode.
The two expressions are reindexed into a common native parameter context,
so no external bound on their arities or depths is assumed. -/
theorem IsInternalGodelGenerated.binary {A B C o : V}
    (hB : IsInternalGodelGenerated A B) (hC : IsInternalGodelGenerated A C)
    (ho : o ∈ (5 : V)) :
    IsInternalGodelGenerated A (internalGodelBinaryValue o B C) := by
  obtain ⟨n,v,c,hv,hc,rfl⟩ := hB
  obtain ⟨m,w,d,hw,hd,rfl⟩ := hC
  obtain ⟨k,u,ρ,χ,hu,hρ,hχ,hρValues,hχValues⟩ := hv.amalgamate_godelInputs hw
  refine ⟨k,u,internalGodelBinary o (internalGodelReindex ρ c) (internalGodelReindex χ d),
    hu,isInternalGodelExpression_binary_iff.mpr
      ⟨ho,hc.reindex (ω_succ_closed hu.1) hρ,hd.reindex (ω_succ_closed hu.1) hχ⟩,?_⟩
  rw [internalGodelEval_binary,
    hc.eval_reindex (fun i hi ↦ (hρValues i hi).symm),
    hd.eval_reindex (fun i hi ↦ (hχValues i hi).symm)]

/-- Unary operations retain the same native parameter context. -/
theorem IsInternalGodelGenerated.unary {A B o : V}
    (hB : IsInternalGodelGenerated A B) (ho : o ∈ (5 : V)) :
    IsInternalGodelGenerated A (internalGodelUnaryValue o B) := by
  obtain ⟨n,v,c,hv,hc,rfl⟩ := hB
  exact ⟨n,v,internalGodelUnary o c,hv,
    isInternalGodelExpression_unary_iff.mpr ⟨ho,hc⟩,
    (internalGodelEval_unary _ _ _).symm⟩

theorem IsInternalGodelGenerated.doubleton {A B C : V}
    (hB : IsInternalGodelGenerated A B) (hC : IsInternalGodelGenerated A C) :
    IsInternalGodelGenerated A (SetTheory.doubleton B C) := by
  simpa using hB.binary hC (generation_opcode 0)

theorem IsInternalGodelGenerated.prod {A B C : V}
    (hB : IsInternalGodelGenerated A B) (hC : IsInternalGodelGenerated A C) :
    IsInternalGodelGenerated A (B ×ˢ C) := by
  simpa using hB.binary hC (generation_opcode 1)

theorem IsInternalGodelGenerated.membershipRestriction {A B C : V}
    (hB : IsInternalGodelGenerated A B) (hC : IsInternalGodelGenerated A C) :
    IsInternalGodelGenerated A (SetTheory.membershipRestriction B C) := by
  simpa using hB.binary hC (generation_opcode 2)

theorem IsInternalGodelGenerated.diff {A B C : V}
    (hB : IsInternalGodelGenerated A B) (hC : IsInternalGodelGenerated A C) :
    IsInternalGodelGenerated A (B \ C) := by
  simpa using hB.binary hC (generation_opcode 3)

theorem IsInternalGodelGenerated.inter {A B C : V}
    (hB : IsInternalGodelGenerated A B) (hC : IsInternalGodelGenerated A C) :
    IsInternalGodelGenerated A (B ∩ C) := by
  simpa using hB.binary hC (generation_opcode 4)

theorem IsInternalGodelGenerated.sUnion {A B : V}
    (hB : IsInternalGodelGenerated A B) :
    IsInternalGodelGenerated A (⋃ˢ B) := by
  simpa using hB.unary (generation_opcode 0)

theorem IsInternalGodelGenerated.domain {A B : V}
    (hB : IsInternalGodelGenerated A B) :
    IsInternalGodelGenerated A (SetTheory.domain B) := by
  simpa using hB.unary (generation_opcode 1)

theorem IsInternalGodelGenerated.inverse {A B : V}
    (hB : IsInternalGodelGenerated A B) :
    IsInternalGodelGenerated A (SetTheory.inverse B) := by
  simpa using hB.unary (generation_opcode 2)

theorem IsInternalGodelGenerated.tripleCycle {A B : V}
    (hB : IsInternalGodelGenerated A B) :
    IsInternalGodelGenerated A (SetTheory.tripleCycle B) := by
  simpa using hB.unary (generation_opcode 3)

theorem IsInternalGodelGenerated.tripleSwap {A B : V}
    (hB : IsInternalGodelGenerated A B) :
    IsInternalGodelGenerated A (SetTheory.tripleSwap B) := by
  simpa using hB.unary (generation_opcode 4)

/-- The complete native generated class is closed under exactly the ten
Gödel operations. This is not merely closure of externally quoted terms. -/
theorem internallyGodelGenerated_closed (A : V) :
    IsClosedUnderGodelOperations (IsInternalGodelGenerated A) :=
  ⟨IsInternalGodelGenerated.doubleton,IsInternalGodelGenerated.prod,
    IsInternalGodelGenerated.membershipRestriction,IsInternalGodelGenerated.diff,
    IsInternalGodelGenerated.inter,IsInternalGodelGenerated.sUnion,
    IsInternalGodelGenerated.domain,IsInternalGodelGenerated.inverse,
    IsInternalGodelGenerated.tripleCycle,IsInternalGodelGenerated.tripleSwap⟩

/-- Each individual parameter is a native generated value. -/
theorem internallyGodelGenerated_of_mem {A a : V} (ha : a ∈ A) :
    IsInternalGodelGenerated A a :=
  (externallyGodelGenerated_of_mem ha).internallyGenerated

end LO.FirstOrder.SetTheory

