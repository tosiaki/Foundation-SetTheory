module

public import Foundation.FirstOrder.SetTheory.InternalSetHFName
public import Foundation.FirstOrder.SetTheory.InternalSetHFEncoding
public import Foundation.FirstOrder.SetTheory.InternalSetCodeNameSemantics

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

private theorem hfName_correct_predicate_definable (A : V) :
    ℒₛₑₜ-predicate[V] (fun c ↦ ∀ z ∈ A,
      InternalSetUnaryTruth A ∅ ∅ (internalSetHFName c) z ↔ z = internalSetHFDecode c) := by
  apply Language.Definable.all
  apply Language.Definable.imp
  · definability
  · apply Language.Definable.biconditional
    · exact Language.DefinableRel₅.comp (P := InternalSetUnaryTruth)
        (Language.DefinableFunction.const A)
        (Language.DefinableFunction.const (∅ : V))
        (Language.DefinableFunction.const (∅ : V))
        (Language.DefinableFunction₁.comp (F := internalSetHFName)
          (Language.DefinableFunction.projection 1))
        (Language.DefinableFunction.projection 0)
    · definability

/-- Every raw adjunction-tree input compiles to a name of its decoded
value. Both functions have the same explicit empty default off pairs.
The induction is native definable rank induction, not external recursion
on a supposedly standard code or a choice of finite presentations. -/
theorem internalSetEval_hfName {A z : V} (hA : IsTransitive A) (h0 : (∅ : V) ∈ A)
    (hInsert : ∀ x ∈ A, ∀ s ∈ A, insert x s ∈ A) (c : V) (hz : z ∈ A) :
    InternalSetEval A ∅ ∅ (quoteInternalAssignment A ![z]) (internalSetHFName c) ↔
      z = internalSetHFDecode c := by
  have hAll : ∀ c : V, True → ∀ z ∈ A,
      InternalSetUnaryTruth A ∅ ∅ (internalSetHFName c) z ↔ z = internalSetHFDecode c := by
    apply classRelation_induction (fun _ : V ↦ True) rankPrecedes
      rankTrueClass_definable rankPrecedes.definable rankPrecedes_isWellFoundedClassRelation
      (fun c ↦ ∀ z ∈ A,
        InternalSetUnaryTruth A ∅ ∅ (internalSetHFName c) z ↔ z = internalSetHFDecode c)
      (hfName_correct_predicate_definable A)
    intro c _ ih z hz
    change InternalSetEval A ∅ ∅ (quoteInternalAssignment A ![z]) (internalSetHFName c) ↔
      z = internalSetHFDecode c
    by_cases hc : IsKPair c
    · obtain ⟨x, y, rfl⟩ := hc
      rw [internalSetHFName_kpair, internalSetHFDecode_kpair,
        internalSetEval_insertName hA (internalSetHFName_formula x) (internalSetHFName_formula y) hz]
      have ihx := ih x trivial (rank_lt_kpair_left x y)
      have ihy := ih y trivial (rank_lt_kpair_right x y)
      constructor
      · rintro ⟨u, hu, v, hv, hEu, hEv, hEq⟩
        have hux : u = internalSetHFDecode x := (ihx u hu).mp hEu
        have hvy : v = internalSetHFDecode y := (ihy v hv).mp hEv
        exact hvy ▸ hux ▸ hEq
      · intro hEq
        have hxA := internalSetHFDecode_mem_closed h0 hInsert x
        have hyA := internalSetHFDecode_mem_closed h0 hInsert y
        exact ⟨internalSetHFDecode x, hxA, internalSetHFDecode y, hyA,
          (ihx _ hxA).mpr rfl, (ihy _ hyA).mpr rfl, hEq⟩
    · rw [internalSetHFName_of_not_pair hc, internalSetHFDecode_of_not_pair hc]
      exact internalSetEval_quote_isEmpty hA ![z] (by simp [hz])
  exact hAll c trivial z hz

/-- The hereditary finite carrier is closed under adjunction. It is not
being asserted to be a model of ZF. Raw c need not itself be HF. -/
theorem internalSetEval_hfName_hf {z : V} (c : V)
    (hz : z ∈ cumulativeHierarchy (ω : V)) :
    InternalSetEval (cumulativeHierarchy (ω : V)) ∅ ∅
      (quoteInternalAssignment (cumulativeHierarchy (ω : V)) ![z]) (internalSetHFName c) ↔
      z = internalSetHFDecode c :=
  internalSetEval_hfName (cumulativeHierarchy_isTransitive IsOrdinal.ω)
    isLimitOrdinal_omega.empty_mem_cumulativeHierarchy
    (fun _ hx _ hs ↦ isLimitOrdinal_omega.insert_mem_cumulativeHierarchy hx hs) c hz

/-- Every internally HF set has a certified adjunction-tree code whose
compiled formula names that set, including sets of nonstandard internal
finite size. The witness is existential, not a chosen encoding function. -/
theorem exists_internalSetHFName_code {p : V} (hp : p ∈ cumulativeHierarchy (ω : V)) :
    ∃ c, IsInternalSetCodeTree c ∧ internalSetHFDecode c = p ∧
      ∀ z ∈ cumulativeHierarchy (ω : V),
        InternalSetEval (cumulativeHierarchy (ω : V)) ∅ ∅
          (quoteInternalAssignment (cumulativeHierarchy (ω : V)) ![z]) (internalSetHFName c) ↔ z = p := by
  obtain ⟨c, hc, hDecode⟩ := exists_internalSetHFDecode_code_of_mem_cumulativeHierarchy_omega hp
  refine ⟨c, hc, hDecode, ?_⟩
  intro z hz
  simpa only [hDecode] using internalSetEval_hfName_hf c hz

/-- Forgetting the presentation retains an actual closed unary native
formula name. This is evaluation correctness, not proof production. -/
theorem exists_internalSetHFName {p : V} (hp : p ∈ cumulativeHierarchy (ω : V)) :
    ∃ a, IsInternalSetFormula (∅ : V) (1 : V) a ∧
      ∀ z ∈ cumulativeHierarchy (ω : V),
        InternalSetEval (cumulativeHierarchy (ω : V)) ∅ ∅
          (quoteInternalAssignment (cumulativeHierarchy (ω : V)) ![z]) a ↔ z = p := by
  obtain ⟨c, _hc, _hDecode, hName⟩ := exists_internalSetHFName_code hp
  exact ⟨internalSetHFName c, internalSetHFName_formula c, hName⟩

theorem IsInternalSetSequent.exists_hfName_code {Γ : V} (hΓ : IsInternalSetSequent Γ) :
    ∃ c, IsInternalSetCodeTree c ∧ internalSetHFDecode c = Γ ∧
      ∀ z ∈ cumulativeHierarchy (ω : V),
        InternalSetEval (cumulativeHierarchy (ω : V)) ∅ ∅
          (quoteInternalAssignment (cumulativeHierarchy (ω : V)) ![z]) (internalSetHFName c) ↔ z = Γ :=
  exists_internalSetHFName_code hΓ.mem_cumulativeHierarchy_omega

theorem IsInternalSetSequent.exists_hfName {Γ : V} (hΓ : IsInternalSetSequent Γ) :
    ∃ a, IsInternalSetFormula (∅ : V) (1 : V) a ∧
      ∀ z ∈ cumulativeHierarchy (ω : V),
        InternalSetEval (cumulativeHierarchy (ω : V)) ∅ ∅
          (quoteInternalAssignment (cumulativeHierarchy (ω : V)) ![z]) a ↔ z = Γ :=
  exists_internalSetHFName hΓ.mem_cumulativeHierarchy_omega

/-- A name for the actual native proof graph, not merely for a quoted
external trace. No standardness of its internal length is assumed. -/
theorem IsInternalSetTaitDerivation.exists_hfName_code {T d : V}
    (hd : IsInternalSetTaitDerivation T d) :
    ∃ c, IsInternalSetCodeTree c ∧ internalSetHFDecode c = d ∧
      ∀ z ∈ cumulativeHierarchy (ω : V),
        InternalSetEval (cumulativeHierarchy (ω : V)) ∅ ∅
          (quoteInternalAssignment (cumulativeHierarchy (ω : V)) ![z]) (internalSetHFName c) ↔ z = d :=
  exists_internalSetHFName_code hd.mem_cumulativeHierarchy_omega

theorem IsInternalSetTaitDerivation.exists_hfName {T d : V}
    (hd : IsInternalSetTaitDerivation T d) :
    ∃ a, IsInternalSetFormula (∅ : V) (1 : V) a ∧
      ∀ z ∈ cumulativeHierarchy (ω : V),
        InternalSetEval (cumulativeHierarchy (ω : V)) ∅ ∅
          (quoteInternalAssignment (cumulativeHierarchy (ω : V)) ![z]) a ↔ z = d :=
  exists_internalSetHFName hd.mem_cumulativeHierarchy_omega

end LO.FirstOrder.SetTheory
