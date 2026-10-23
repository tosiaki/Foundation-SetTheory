module

public import Foundation.FirstOrder.SetTheory.InternalSetNamedApplication
public import Foundation.FirstOrder.SetTheory.InternalSetHFNameSemantics
public import Foundation.FirstOrder.SetTheory.BoundedSetEvaluation

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- Fixed graph for applying a closed predicate to the value represented
by an adjunction-tree code. The raw code itself need not be well formed. -/
def internalSetHFNamedApply.dfn (ψ : Semisentence ℒₛₑₜ 1) :
    Semisentence ℒₛₑₜ 2 := f“y c.
  !internalSetApply.dfn y (!internalSetHFName.dfn c)
    (!((setFormulaCodeExpr ψ).name))”

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- This is syntax construction on the presentation c, not an external
choice of a presentation for every HF value. -/
noncomputable def internalSetHFNamedApply (ψ : Semisentence ℒₛₑₜ 1) (c : V) : V :=
  internalSetApply (internalSetHFName c) (SetSyntaxQuotation.quoteSetSemisentence ψ)

instance internalSetHFNamedApply.defined (ψ : Semisentence ℒₛₑₜ 1) :
    ℒₛₑₜ-function₁[V] (internalSetHFNamedApply ψ) via internalSetHFNamedApply.dfn ψ :=
  ⟨fun v ↦ by simp [internalSetHFNamedApply.dfn, internalSetHFNamedApply]⟩

instance internalSetHFNamedApply.definable (ψ : Semisentence ℒₛₑₜ 1) :
    ℒₛₑₜ-function₁[V] (internalSetHFNamedApply ψ) :=
  (internalSetHFNamedApply.defined ψ).to_definable

/-- Even a malformed raw presentation produces an actual native sentence. -/
theorem internalSetHFNamedApply_sentence (ψ : Semisentence ℒₛₑₜ 1) (c : V) :
    IsInternalSetSentence (internalSetHFNamedApply ψ c) :=
  internalSetApply_sentence (internalSetHFName_formula c)
    (isInternalSetFormula_quoteSetSemisentence (∅ : V) ψ)

/-- Every raw presentation applies the predicate to its decoded value,
not to the presentation itself. The carrier need not be a model of ZF.
This theorem produces evaluation equivalence, not a native derivation. -/
theorem internalSetSatisfies_hfNamedApply {A : V} (hA : IsTransitive A)
    (h0 : (∅ : V) ∈ A) (hInsert : ∀ x ∈ A, ∀ s ∈ A, insert x s ∈ A)
    (ψ : Semisentence ℒₛₑₜ 1) (c : V) :
    internalSetSatisfies A (internalSetHFNamedApply ψ c) ↔
      evalInSet A ![internalSetHFDecode c] Empty.elim ψ := by
  have hDecA := internalSetHFDecode_mem_closed h0 hInsert c
  have he : ∀ i : Fin 1, (![internalSetHFDecode c] : Fin 1 → V) i ∈ A := by
    simp [hDecA]
  rw [internalSetHFNamedApply, internalSetSatisfies_apply (internalSetHFName_formula c)
    (isInternalSetFormula_quoteSetSemisentence (∅ : V) ψ)]
  constructor
  · rintro ⟨z, hz, hName, hEval⟩
    have hzDec : z = internalSetHFDecode c :=
      (internalSetEval_hfName hA h0 hInsert c hz).mp hName
    subst z
    exact (internalSetEval_quoteSetSemisentence_iff A ψ ![internalSetHFDecode c] he).mp hEval
  · intro hEval
    exact ⟨internalSetHFDecode c, hDecA,
      (internalSetEval_hfName hA h0 hInsert c hDecA).mpr rfl,
      (internalSetEval_quoteSetSemisentence_iff A ψ ![internalSetHFDecode c] he).mpr hEval⟩

/-- Ambient truth follows only under the explicit syntactic boundedness
hypothesis on the fixed predicate. No unrestricted truth reflection or
proof-producing completeness principle is asserted. -/
theorem internalSetSatisfies_hfNamedApply_iff_of_membershipBounded {A : V}
    (hA : IsTransitive A) (h0 : (∅ : V) ∈ A)
    (hInsert : ∀ x ∈ A, ∀ s ∈ A, insert x s ∈ A)
    {ψ : Semisentence ℒₛₑₜ 1} (hψ : IsMembershipBounded ψ) (c : V) :
    internalSetSatisfies A (internalSetHFNamedApply ψ c) ↔
      V ⊧/![internalSetHFDecode c] ψ := by
  rw [internalSetSatisfies_hfNamedApply hA h0 hInsert ψ c]
  exact hψ.evalInSet_iff (fun a ha b hb ↦ hA.transitive a ha b hb)
    ![internalSetHFDecode c] Empty.elim
    (by simp [internalSetHFDecode_mem_closed h0 hInsert c])
    (fun x ↦ Empty.elim x)

/-- The HF carrier suffices and is not treated as a model of ZF. -/
theorem internalSetSatisfies_hfNamedApply_hf (ψ : Semisentence ℒₛₑₜ 1) (c : V) :
    internalSetSatisfies (cumulativeHierarchy (ω : V)) (internalSetHFNamedApply ψ c) ↔
      evalInSet (cumulativeHierarchy (ω : V)) ![internalSetHFDecode c] Empty.elim ψ :=
  internalSetSatisfies_hfNamedApply (cumulativeHierarchy_isTransitive IsOrdinal.ω)
    isLimitOrdinal_omega.empty_mem_cumulativeHierarchy
    (fun _ hx _ hs ↦ isLimitOrdinal_omega.insert_mem_cumulativeHierarchy hx hs) ψ c

theorem internalSetSatisfies_hfNamedApply_hf_iff_of_membershipBounded
    {ψ : Semisentence ℒₛₑₜ 1} (hψ : IsMembershipBounded ψ) (c : V) :
    internalSetSatisfies (cumulativeHierarchy (ω : V)) (internalSetHFNamedApply ψ c) ↔
      V ⊧/![internalSetHFDecode c] ψ :=
  internalSetSatisfies_hfNamedApply_iff_of_membershipBounded
    (cumulativeHierarchy_isTransitive IsOrdinal.ω)
    isLimitOrdinal_omega.empty_mem_cumulativeHierarchy
    (fun _ hx _ hs ↦ isLimitOrdinal_omega.insert_mem_cumulativeHierarchy hx hs) hψ c

/-- Every internally HF value has a certified presentation whose sentence
applies the given predicate to that actual value. Codes are chosen only
existentially at this one value, not as a family or canonical enumeration. -/
theorem exists_internalSetHFNamedApply_code {p : V}
    (hp : p ∈ cumulativeHierarchy (ω : V)) (ψ : Semisentence ℒₛₑₜ 1) :
    ∃ c, IsInternalSetCodeTree c ∧ internalSetHFDecode c = p ∧
      (internalSetSatisfies (cumulativeHierarchy (ω : V)) (internalSetHFNamedApply ψ c) ↔
        evalInSet (cumulativeHierarchy (ω : V)) ![p] Empty.elim ψ) := by
  obtain ⟨c, hc, hDecode⟩ := exists_internalSetHFDecode_code_of_mem_cumulativeHierarchy_omega hp
  refine ⟨c, hc, hDecode, ?_⟩
  simpa only [hDecode] using internalSetSatisfies_hfNamedApply_hf (V := V) ψ c

theorem exists_internalSetHFNamedApply_code_iff_of_membershipBounded {p : V}
    (hp : p ∈ cumulativeHierarchy (ω : V))
    {ψ : Semisentence ℒₛₑₜ 1} (hψ : IsMembershipBounded ψ) :
    ∃ c, IsInternalSetCodeTree c ∧ internalSetHFDecode c = p ∧
      (internalSetSatisfies (cumulativeHierarchy (ω : V)) (internalSetHFNamedApply ψ c) ↔
        V ⊧/![p] ψ) := by
  obtain ⟨c, hc, hDecode⟩ := exists_internalSetHFDecode_code_of_mem_cumulativeHierarchy_omega hp
  refine ⟨c, hc, hDecode, ?_⟩
  simpa only [hDecode] using
    internalSetSatisfies_hfNamedApply_hf_iff_of_membershipBounded (V := V) hψ c

/-- Actual native proof graphs are legitimate HF predicate arguments,
even if their internally finite domains are nonstandard. -/
theorem IsInternalSetTaitDerivation.exists_hfNamedApply_code {T d : V}
    (hd : IsInternalSetTaitDerivation T d) (ψ : Semisentence ℒₛₑₜ 1) :
    ∃ c, IsInternalSetCodeTree c ∧ internalSetHFDecode c = d ∧
      (internalSetSatisfies (cumulativeHierarchy (ω : V)) (internalSetHFNamedApply ψ c) ↔
        evalInSet (cumulativeHierarchy (ω : V)) ![d] Empty.elim ψ) :=
  exists_internalSetHFNamedApply_code hd.mem_cumulativeHierarchy_omega ψ

end LO.FirstOrder.SetTheory

