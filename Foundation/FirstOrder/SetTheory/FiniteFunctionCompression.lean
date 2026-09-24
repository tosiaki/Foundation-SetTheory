module

public import Foundation.FirstOrder.SetTheory.CountableFiniteFunctionClubBasis
public import Foundation.FirstOrder.SetTheory.FiniteArityCode
public import Foundation.FirstOrder.SetTheory.FiniteOrdinalPadding

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- t encodes the initial finite subset s and output index n through its size. -/
def IsFiniteArityInput (t s n : V) : Prop :=
  ∃ k ∈ (ω : V), n ∈ (ω : V) ∧ s ⊆ t ∧ s ≋ k ∧ t ≋ finiteArityCode k n ∧
    ∀ x ∈ s, ∀ y ∈ t, y ∉ s → x ∈ y

instance IsFiniteArityInput.definable : ℒₛₑₜ-relation₃[V] IsFiniteArityInput := by
  unfold IsFiniteArityInput
  definability

theorem IsFiniteArityInput.unique {t s u n m : V}
    (h : IsFiniteArityInput t s n) (h' : IsFiniteArityInput t u m) : s = u ∧ n = m := by
  obtain ⟨k, hk, hn, hst, hsk, htk, hsInit⟩ := h
  obtain ⟨l, hl, hm, hut, hul, htl, huInit⟩ := h'
  have he := eq_of_isCardinal_of_cardEQ
    (isCardinal_of_mem_ω (finiteArityCode_mem_omega hk hn))
    (isCardinal_of_mem_ω (finiteArityCode_mem_omega hl hm)) (htk.symm.trans htl)
  obtain ⟨rfl, rfl⟩ := finiteArityCode_injective hk hn hl hm he
  exact ⟨finite_ordinal_initial_subset_unique hk hst hut hsk hul hsInit huInit, rfl⟩

theorem IsFiniteArityInput.not_singleton {t s n x : V} (h : IsFiniteArityInput t s n) :
    t ≠ {x} := by
  obtain ⟨k, hk, hn, _, _, htk, _⟩ := h
  intro he
  have hOne : ({x} : V) ≋ (1 : V) := by
    simpa [succ, one_def] using (CardEQ.refl (∅ : V)).insert_succ (not_mem_empty (x := x))
  have he1 := eq_of_isCardinal_of_cardEQ
    (isCardinal_of_mem_ω (finiteArityCode_mem_omega hk hn))
    (isCardinal_of_mem_ω one_mem_ω) (htk.symm.trans (he.symm ▸ hOne))
  have h21 : (2 : V) ⊆ (1 : V) := he1 ▸ two_subset_finiteArityCode hk hn
  exact mem_irrefl (1 : V) (h21 1 ((mem_two_iff 1).mpr (Or.inr rfl)))

/-- Constraints for the single operation: singletons generate larger points;
encoded larger finite sets return the indicated countable output. -/
def FiniteCompressionRule (q K t y : V) : Prop :=
  (∀ x ∈ K, t = {x} → y = succ x) ∧
  ∀ s ∈ finiteSubsets K, ∀ n ∈ (ω : V), IsFiniteArityInput t s n → y = (q ‘ s) ‘ n

instance FiniteCompressionRule.definable : ℒₛₑₜ-relation₄[V] FiniteCompressionRule := by
  unfold FiniteCompressionRule
  definability

/-- On an infinite cardinal, countably many finitary outputs can be forced
by closure under a single element-valued operation. -/
theorem exists_finiteElementFunction_compression_on_cardinal (hAC : HasChoice V) {q K : V}
    (hK : IsCardinal K) (hωK : (ω : V) ⊆ K)
    (hq : q ∈ ((K ^ (ω : V)) ^ (finiteSubsets K))) :
    ∃ f ∈ K ^ (finiteSubsets K), ∀ a ⊆ K,
      IsClosedUnderFiniteElementFunction f a → IsClosedUnderCountableFiniteFunctions q a := by
  have hLim := isLimitOrdinal_of_isCardinal_of_ω_subset hK hωK
  have hTotal : ∀ t ∈ finiteSubsets K, ∃ y ∈ K, FiniteCompressionRule q K t y := by
    intro t ht
    by_cases hCode : ∃ s ∈ finiteSubsets K, ∃ n ∈ (ω : V), IsFiniteArityInput t s n
    · obtain ⟨s, hs, n, hn, hInput⟩ := hCode
      have he := range_subset_of_mem_function hq _ (value_mem_range hq hs)
      refine ⟨(q ‘ s) ‘ n, range_subset_of_mem_function he _ (value_mem_range he hn), ?_, ?_⟩
      · intro x hx htx
        exact (hInput.not_singleton htx).elim
      · intro u hu m hm hInput'
        obtain ⟨rfl, rfl⟩ := hInput.unique hInput'
        rfl
    · by_cases hSingle : ∃ x ∈ K, t = {x}
      · obtain ⟨x, hx, htx⟩ := hSingle
        refine ⟨succ x, hLim.succ_mem hx, ?_, ?_⟩
        · intro z hz htz
          have hxz : x = z := mem_singleton_iff.mp
            ((htx.symm.trans htz) ▸ (by simp : x ∈ ({x} : V)))
          exact congrArg succ hxz
        · intro s hs n hn hInput
          exact (hCode ⟨s, hs, n, hn, hInput⟩).elim
      · exact ⟨0, hωK 0 zero_mem_ω,
          fun x hx htx ↦ (hSingle ⟨x,hx,htx⟩).elim,
          fun s hs n hn hInput ↦ (hCode ⟨s,hs,n,hn,hInput⟩).elim⟩
  obtain ⟨f, hf, hRule⟩ := hAC.select_definable_relation (finiteSubsets K) K
    (FiniteCompressionRule q K) (by definability) hTotal
  refine ⟨f, hf, fun a ha hClosed s hs n hn ↦ ?_⟩
  have hOrd : ∀ x ∈ a, IsOrdinal x := fun x hx ↦ hK.1.of_mem (ha x hx)
  have hNext : ∀ x ∈ a, ∃ y ∈ a, x ∈ y := by
    intro x hx
    have hsA : ({x} : V) ∈ finiteSubsets a := mem_finiteSubsets.mpr
      ⟨fun z hz ↦ (mem_singleton_iff.mp hz).symm ▸ hx, IsFinite.singleton x⟩
    have he := (hRule {x} (finiteSubsets_mono ha _ hsA)).1 x (ha x hx) rfl
    exact ⟨succ x, he ▸ hClosed {x} hsA, mem_succ_self x⟩
  obtain ⟨k, hk, hsk⟩ := (mem_finiteSubsets.mp hs).2
  obtain ⟨t, ht, hst, hSize, hInit⟩ := finite_ordinal_subset_padding hClosed.nonempty hOrd hNext
    (mem_finiteSubsets.mp hs).1 hk hsk (finiteArityCode_mem_omega hk hn)
    (finiteArityCode_input_subset hk hn)
  have hInput : IsFiniteArityInput t s n := ⟨k,hk,hn,hst,hsk,hSize,hInit⟩
  have he := (hRule t (finiteSubsets_mono ha t ht)).2 s (finiteSubsets_mono ha s hs) n hn hInput
  exact he ▸ hClosed t ht

/-- The single-operation club basis for an infinite cardinal ambient set. -/
theorem IsClubInSmallSubsets.exists_finite_element_function_subclub_on_cardinal
    (hAC : HasChoice V) {C K : V} (hC : IsClubInSmallSubsets C K (hartogs (ω : V)))
    (hK : IsCardinal K) (hωK : (ω : V) ⊆ K) :
    ∃ f ∈ K ^ (finiteSubsets K),
      finiteElementFunctionClosedSets f K (hartogs (ω : V)) ⊆ C ∧
      IsClubInSmallSubsets (finiteElementFunctionClosedSets f K (hartogs (ω : V)))
        K (hartogs (ω : V)) := by
  obtain ⟨q, hq, hsub, _⟩ := hC.exists_countable_finite_function_subclub hAC
    ⟨0, hωK 0 zero_mem_ω⟩
  obtain ⟨f, hf, hCompress⟩ := exists_finiteElementFunction_compression_on_cardinal hAC hK hωK hq
  refine ⟨f, hf, ?_, finiteElementFunctionClosedSets_club hAC (hartogs_isCardinal _)
    (hAC.hartogs_isRegular isCardinal_ω (subset_refl _))
    (hartogs_least_cardinal_above_of_isCardinal isCardinal_ω).2.1 hf⟩
  intro a ha
  obtain ⟨haP, haClosed⟩ := mem_finiteElementFunctionClosedSets.mp ha
  exact hsub a (mem_countableFiniteFunctionClosedSets.mpr
    ⟨haP, hCompress a (mem_subsetsBelowCardinality.mp haP).1 haClosed⟩)

end LO.FirstOrder.SetTheory
