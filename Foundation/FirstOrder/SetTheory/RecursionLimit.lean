module

public import Foundation.FirstOrder.SetTheory.Recursion

@[expose] public section

namespace LO.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- The limit clause of successor/limit recursion, expressed without choosing
an enumeration of the preceding values. -/
lemma IsOrdinal.mem_succLimitRecursionValue_limit
    (a : V) (F : V → V) (hF : ℒₛₑₜ-function₁[V] F)
    {α x : V} (hα : IsLimitOrdinal α) :
    x ∈ transfiniteRecursionValueFn (SuccLimitRecursionStep a F) α ↔
      ∃ β ∈ α, x ∈ transfiniteRecursionValueFn (SuccLimitRecursionStep a F) β := by
  let G := SuccLimitRecursionStep a F
  have hG := succLimitRecursionStep_definable a F hF
  let r := transfiniteRecursionValueFnReplacementGraph G hG α
  have hr := transfiniteRecursionValueFnReplacementGraph_spec G hG α
  have hn : domain r ≠ ∅ := by
    change domain (transfiniteRecursionValueFnReplacementGraph G hG α) ≠ ∅
    rw [hr.2.1]
    exact hα.2.1
  have hs : ¬ ∃ β, domain r = succ β := by simpa [r, hr.2.1] using hα.2.2
  have hv : transfiniteRecursionValueFn G α = ⋃ˢ range r := by
    rw [← transfiniteRecursionValueFn_eq_apply_replacementGraph_of_ordinal G hG hα.1]
    change G r = _
    simp [G, SuccLimitRecursionStep, hn, hs]
  change x ∈ transfiniteRecursionValueFn G α ↔ _
  rw [hv]
  constructor
  · intro hx
    obtain ⟨y, hy, hxy⟩ := mem_sUnion_iff.mp hx
    obtain ⟨β, hb⟩ := mem_range_iff.mp hy
    have hβα : β ∈ α := by simpa [r, hr.2.1] using mem_domain_of_kpair_mem hb
    exact ⟨β, hβα, (hr.2.2 β hβα y).mp hb ▸ hxy⟩
  · rintro ⟨β, hβα, hx⟩
    exact mem_sUnion_iff.mpr ⟨_, mem_range_iff.mpr
      ⟨β, (hr.2.2 β hβα _).mpr rfl⟩, hx⟩

end LO.FirstOrder.SetTheory

