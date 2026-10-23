module

public import Foundation.FirstOrder.SetTheory.InternalSetTermShift

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- Shift every term in a native term-valued map. Separation on a fixed
product handles arbitrary source sets, including the empty source. -/
noncomputable def internalSetShiftMap (Y m s : V) : V :=
  {p ∈ domain s ×ˢ internalSetTerms Y (succ m);
    kpair.π₂ p = internalSetTermShift (s ‘ (kpair.π₁ p))}

instance internalSetShiftMap.definable : ℒₛₑₜ-function₃[V] internalSetShiftMap := by
  have hd : ℒₛₑₜ-relation₄[V] (fun w Y m s ↦ ∀ p,
      p ∈ w ↔ p ∈ domain s ×ˢ internalSetTerms Y (succ m) ∧
        kpair.π₂ p = internalSetTermShift (s ‘ (kpair.π₁ p))) := by
    definability
  apply hd.of_iff
  intro w
  simp only [mem_ext_iff, internalSetShiftMap, mem_sep_iff]
  rfl

@[simp] theorem kpair_mem_internalSetShiftMap {Y m s x t : V} :
    ⟨x, t⟩ₖ ∈ internalSetShiftMap Y m s ↔
      (x ∈ domain s ∧ t ∈ internalSetTerms Y (succ m)) ∧
        t = internalSetTermShift (s ‘ x) := by
  simp only [internalSetShiftMap, mem_sep_iff, kpair_mem_iff,
    kpair.π₁_kpair, kpair.π₂_kpair]

theorem internalSetShiftMap_mem_function {Y m s D : V}
    (hs : s ∈ internalSetTerms Y m ^ D) :
    internalSetShiftMap Y m s ∈ internalSetTerms Y (succ m) ^ D := by
  have hDom := domain_eq_of_mem_function hs
  have hValue (x : V) (hx : x ∈ D) :
      internalSetTermShift (s ‘ x) ∈ internalSetTerms Y (succ m) :=
    mem_internalSetTerms.mpr (mem_internalSetTerms.mp
      (range_subset_of_mem_function hs _ (value_mem_range hs hx))).shift
  apply mem_function.intro
  · intro p hp
    have hBound : internalSetShiftMap Y m s ⊆
        domain s ×ˢ internalSetTerms Y (succ m) := sep_subset
    simpa only [hDom] using hBound p hp
  · intro x hx
    refine ⟨internalSetTermShift (s ‘ x), kpair_mem_internalSetShiftMap.mpr
      ⟨⟨hDom.symm ▸ hx, hValue x hx⟩, rfl⟩, ?_⟩
    intro t ht
    exact (kpair_mem_internalSetShiftMap.mp ht).2

theorem internalSetShiftMap_value {Y m s D x : V}
    (hs : s ∈ internalSetTerms Y m ^ D) (hx : x ∈ D) :
    (internalSetShiftMap Y m s) ‘ x = internalSetTermShift (s ‘ x) := by
  apply value_eq_of_kpair_mem (internalSetShiftMap_mem_function hs)
  apply kpair_mem_internalSetShiftMap.mpr
  exact ⟨⟨(domain_eq_of_mem_function hs).symm ▸ hx,
    mem_internalSetTerms.mpr (mem_internalSetTerms.mp
      (range_subset_of_mem_function hs _ (value_mem_range hs hx))).shift⟩, rfl⟩

theorem internalSetShiftMap_term {Y m s D x : V}
    (hs : s ∈ internalSetTerms Y m ^ D) (hx : x ∈ D) :
    IsInternalSetTerm Y (succ m) ((internalSetShiftMap Y m s) ‘ x) :=
  mem_internalSetTerms.mp (range_subset_of_mem_function
    (internalSetShiftMap_mem_function hs) _ (value_mem_range
      (internalSetShiftMap_mem_function hs) hx))

/-- Lifting a bound substitution inserts the new bound variable at zero
and shifts the old substitution at every successor index. -/
noncomputable def internalSetBoundLift (Y m b : V) : V :=
  assignmentPrepend (internalSetTerms Y (succ m)) (domain b)
    (internalSetBvar (0 : V)) (internalSetShiftMap Y m b)

instance internalSetBoundLift.definable : ℒₛₑₜ-function₃[V] internalSetBoundLift := by
  unfold internalSetBoundLift
  exact Language.DefinableFunction₄.comp (F := assignmentPrepend)
    (Language.DefinableFunction₂.comp (F := internalSetTerms)
      (Language.DefinableFunction.projection 0)
      (Language.DefinableFunction₁.comp (F := succ)
        (Language.DefinableFunction.projection 1)))
    (Language.DefinableFunction₁.comp (F := domain)
      (Language.DefinableFunction.projection 2))
    (Language.DefinableFunction.const (internalSetBvar (0 : V)))
    (Language.DefinableFunction₃.comp (F := internalSetShiftMap)
      (Language.DefinableFunction.projection 0)
      (Language.DefinableFunction.projection 1)
      (Language.DefinableFunction.projection 2))

private theorem lift_bvar_zero_mem {Y m : V} (hm : m ∈ (ω : V)) :
    internalSetBvar (0 : V) ∈ internalSetTerms Y (succ m) := by
  apply mem_internalSetTerms.mpr
  apply isInternalSetTerm_bvar_iff.mpr
  refine ⟨ω_succ_closed hm, ?_⟩
  letI := IsOrdinal.nat hm
  have hZero : (∅ : V) ∈ succ m :=
    IsOrdinal.empty_mem_iff_nonempty.mpr ⟨m, mem_succ_self m⟩
  simpa only [zero_def] using hZero

/-- Both contexts are explicitly internal naturals: an empty map alone
cannot establish finiteness of its source or its target context. -/
theorem internalSetBoundLift_mem_function {Y m b n : V}
    (hn : n ∈ (ω : V)) (hm : m ∈ (ω : V))
    (hb : b ∈ internalSetTerms Y m ^ n) :
    internalSetBoundLift Y m b ∈ internalSetTerms Y (succ m) ^ succ n := by
  have hs : IsInternalAssignment (internalSetTerms Y (succ m)) n
      (internalSetShiftMap Y m b) := ⟨hn, internalSetShiftMap_mem_function hb⟩
  simpa only [internalSetBoundLift, domain_eq_of_mem_function hb] using
    (hs.prepend (lift_bvar_zero_mem hm)).2

theorem internalSetBoundLift_zero {Y m b n : V}
    (hn : n ∈ (ω : V)) (hm : m ∈ (ω : V))
    (hb : b ∈ internalSetTerms Y m ^ n) :
    (internalSetBoundLift Y m b) ‘ (0 : V) = internalSetBvar (0 : V) := by
  have hs : IsInternalAssignment (internalSetTerms Y (succ m)) n
      (internalSetShiftMap Y m b) := ⟨hn, internalSetShiftMap_mem_function hb⟩
  simpa only [internalSetBoundLift, domain_eq_of_mem_function hb] using
    assignmentPrepend_zero hs (lift_bvar_zero_mem hm)

theorem internalSetBoundLift_succ {Y m b n i : V}
    (hn : n ∈ (ω : V)) (hm : m ∈ (ω : V))
    (hb : b ∈ internalSetTerms Y m ^ n) (hi : i ∈ n) :
    (internalSetBoundLift Y m b) ‘ (succ i) = internalSetTermShift (b ‘ i) := by
  have hs : IsInternalAssignment (internalSetTerms Y (succ m)) n
      (internalSetShiftMap Y m b) := ⟨hn, internalSetShiftMap_mem_function hb⟩
  have he := assignmentPrepend_succ hs (lift_bvar_zero_mem hm) hi
  simpa only [internalSetBoundLift, domain_eq_of_mem_function hb,
    internalSetShiftMap_value hb hi] using he

theorem internalSetBoundLift_term {Y m b n i : V}
    (hn : n ∈ (ω : V)) (hm : m ∈ (ω : V))
    (hb : b ∈ internalSetTerms Y m ^ n) (hi : i ∈ succ n) :
    IsInternalSetTerm Y (succ m) ((internalSetBoundLift Y m b) ‘ i) :=
  mem_internalSetTerms.mp (range_subset_of_mem_function
    (internalSetBoundLift_mem_function hn hm hb) _ (value_mem_range
      (internalSetBoundLift_mem_function hn hm hb) hi))

private theorem lift_function_ext {D A f g : V}
    (hf : f ∈ A ^ D) (hg : g ∈ A ^ D)
    (h : ∀ x ∈ D, f ‘ x = g ‘ x) : f = g := by
  letI := IsFunction.of_mem hg
  apply function_ext hf hg
  intro x hx y _hy hxy
  apply (IsFunction.value_eq_iff_kpair_mem ((domain_eq_of_mem_function hg).symm ▸ hx)).mp
  exact (h x hx).symm.trans (value_eq_of_kpair_mem hf hxy)

/-- The shifted free map pulls back the extended bound assignment to
the same free assignment as before extending the context. -/
theorem internalSetSubstitutionValues_shiftMap {A Y m ε v a s D : V}
    (hs : s ∈ internalSetTerms Y m ^ D) (hε : ε ∈ A ^ Y)
    (hv : IsInternalAssignment A m v) (ha : a ∈ A) :
    internalSetSubstitutionValues A ε (assignmentPrepend A m a v)
        (internalSetShiftMap Y m s) =
      internalSetSubstitutionValues A ε v s := by
  apply lift_function_ext
    (internalSetSubstitutionValues_mem_function
      (internalSetShiftMap_mem_function hs) hε (hv.prepend ha))
    (internalSetSubstitutionValues_mem_function hs hε hv)
  intro x hx
  rw [internalSetSubstitutionValues_value
      (internalSetShiftMap_mem_function hs) hε (hv.prepend ha) hx,
    internalSetShiftMap_value hs hx, internalSetTermValue_shift
      (mem_internalSetTerms.mp (range_subset_of_mem_function hs _
        (value_mem_range hs hx))) hv ha,
    internalSetSubstitutionValues_value hs hε hv hx]

/-- The lifted bound map pulls back the extended assignment to the
prepend of the old pullback assignment. This includes the empty source
context, and uses no Replacement or choice. -/
theorem internalSetSubstitutionValues_boundLift {A Y m ε v a b n : V}
    (hn : n ∈ (ω : V)) (hb : b ∈ internalSetTerms Y m ^ n)
    (hε : ε ∈ A ^ Y) (hv : IsInternalAssignment A m v) (ha : a ∈ A) :
    internalSetSubstitutionValues A ε (assignmentPrepend A m a v)
        (internalSetBoundLift Y m b) =
      assignmentPrepend A n a (internalSetSubstitutionValues A ε v b) := by
  have hbLift := internalSetBoundLift_mem_function hn hv.1 hb
  have hw := internalSetSubstitutionValues_assignment hn hb hε hv
  apply lift_function_ext
    (internalSetSubstitutionValues_mem_function hbLift hε (hv.prepend ha))
    (hw.prepend ha).2
  intro i hi
  rw [internalSetSubstitutionValues_value hbLift hε (hv.prepend ha) hi]
  rcases internalAssignmentIndex_cases hn hi with rfl | ⟨j, hj, rfl⟩
  · rw [internalSetBoundLift_zero hn hv.1 hb, internalSetTermValue_bvar,
      assignmentPrepend_zero hv ha, assignmentPrepend_zero hw ha]
  · rw [internalSetBoundLift_succ hn hv.1 hb hj, internalSetTermValue_shift
      (mem_internalSetTerms.mp (range_subset_of_mem_function hb _
        (value_mem_range hb hj))) hv ha,
      assignmentPrepend_succ hw ha hj,
      internalSetSubstitutionValues_value hb hε hv hj]

end LO.FirstOrder.SetTheory

