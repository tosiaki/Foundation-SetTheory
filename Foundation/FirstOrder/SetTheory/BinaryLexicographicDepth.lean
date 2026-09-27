module

public import Foundation.FirstOrder.SetTheory.BinaryLexicographicOrder
public import Foundation.FirstOrder.SetTheory.RegularCardinalPower
public import Foundation.FirstOrder.SetTheory.StationaryCofinalMatrix

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

def BinaryCoordinateTailConstant (f μ α β : V) : Prop :=
  β ∈ μ ∧ ∀ i ∈ μ, ∀ j ∈ μ, β ⊆ i → β ⊆ j → (f ‘ i) ‘ α = (f ‘ j) ‘ α

instance BinaryCoordinateTailConstant.definable : ℒₛₑₜ-relation₄[V] BinaryCoordinateTailConstant := by
  unfold BinaryCoordinateTailConstant
  definability

def BinaryPrefixTailConstant (f μ α β : V) : Prop :=
  β ∈ μ ∧ ∀ i ∈ μ, ∀ j ∈ μ, β ⊆ i → β ⊆ j → ∀ ξ ∈ α, (f ‘ i) ‘ ξ = (f ‘ j) ‘ ξ

instance BinaryPrefixTailConstant.definable : ℒₛₑₜ-relation₄[V] BinaryPrefixTailConstant := by
  unfold BinaryPrefixTailConstant
  definability

/-- Regularity combines fewer than μ coordinate-stabilization bounds. -/
theorem combine_binaryCoordinateTailBounds (hAC : HasChoice V) {f μ α : V}
    (hμ : IsCardinal μ) (hr : IsRegular μ) (hωμ : (ω : V) ⊆ μ) (hα : α ∈ μ)
    (hEach : ∀ ξ ∈ α, ∃ β, BinaryCoordinateTailConstant f μ ξ β) :
    ∃ β, BinaryPrefixTailConstant f μ α β := by
  obtain ⟨b,hb,hbSpec⟩ := hAC.select_definable_relation α μ
    (fun ξ β ↦ BinaryCoordinateTailConstant f μ ξ β) (by definability)
    (fun ξ hξ ↦ by obtain ⟨β,hβ⟩ := hEach ξ hξ; exact ⟨β,hβ.1,hβ⟩)
  have hαcf : α ∈ cofinality μ := (show cofinality μ = μ from hr).symm ▸ hα
  obtain ⟨β,hβ,hBound⟩ := function_mem_smaller_base_of_lt_cofinality hμ hωμ hαcf hb
  refine ⟨β,hβ,fun i hi j hj hβi hβj ξ hξ ↦ ?_⟩
  have hbξ : b ‘ ξ ∈ β := range_subset_of_mem_function hBound _ (value_mem_range hBound hξ)
  have hbξβ : b ‘ ξ ⊆ β := (hμ.1.of_mem hβ).transitive _ hbξ
  exact (hbSpec ξ hξ).2 i hi j hj (subset_trans hbξβ hβi) (subset_trans hbξβ hβj)

private theorem binary_eq_of_ne_common {x y v : V}
    (hx : x ∈ (2 : V)) (hy : y ∈ (2 : V)) (hv : v ∈ (2 : V))
    (hxv : x ≠ v) (hyv : y ≠ v) : x = y := by
  rcases (mem_two_iff _).mp hx with h | h <;>
    rcases (mem_two_iff _).mp hy with h' | h' <;>
    rcases (mem_two_iff _).mp hv with h'' | h'' <;> simp_all

/-- Weakly monotone sequences suffice for stabilization. -/
def IsBinaryLexMonotoneSequence (f μ κ u v : V) : Prop :=
  f ∈ (((2 : V) ^ κ) ^ μ) ∧ ∀ i ∈ μ, ∀ j ∈ μ, i ∈ j →
    BinaryLexBefore κ u v (f ‘ i) (f ‘ j) ∨ f ‘ i = f ‘ j

instance IsBinaryLexMonotoneSequence.definable : ℒₛₑₜ-relation₅[V] IsBinaryLexMonotoneSequence := by
  unfold IsBinaryLexMonotoneSequence
  definability

/-- After an earlier prefix stabilizes, one more binary coordinate stabilizes. -/
theorem binaryCoordinateTailConstant_of_prefix {f μ κ u v α β : V}
    (hκ : IsOrdinal κ) (hμ : IsOrdinal μ) (huv : u ≠ v) (hv : v ∈ (2 : V))
    (hSeq : IsBinaryLexMonotoneSequence f μ κ u v) (hα : α ∈ κ)
    (hPrefix : BinaryPrefixTailConstant f μ α β) :
    ∃ γ, BinaryCoordinateTailConstant f μ α γ := by
  by_cases hUpper : ∃ i ∈ μ, β ⊆ i ∧ (f ‘ i) ‘ α = v
  · obtain ⟨i,hi,hβi,hiv⟩ := hUpper
    have hAfter (j : V) (hj : j ∈ μ) (hij : i ⊆ j) : (f ‘ j) ‘ α = v := by
      letI := hμ.of_mem hi
      letI := hμ.of_mem hj
      rcases IsOrdinal.subset_iff.mp hij with he | hlt
      · exact he ▸ hiv
      · rcases hSeq.2 i hi j hj hlt with hlt' | he
        · exact hlt'.upper_digit_persists hκ huv hα
            (hPrefix.2 i hi j hj hβi (subset_trans hβi hij)) hiv
        · exact congrArg (fun z : V ↦ z ‘ α) he ▸ hiv
    exact ⟨i,hi,fun j hj k hk hij hik ↦ (hAfter j hj hij).trans (hAfter k hk hik).symm⟩
  · refine ⟨β,hPrefix.1,fun i hi j hj hβi hβj ↦ ?_⟩
    have hiF := range_subset_of_mem_function hSeq.1 _ (value_mem_range hSeq.1 hi)
    have hjF := range_subset_of_mem_function hSeq.1 _ (value_mem_range hSeq.1 hj)
    exact binary_eq_of_ne_common
      (range_subset_of_mem_function hiF _ (value_mem_range hiF hα))
      (range_subset_of_mem_function hjF _ (value_mem_range hjF hα)) hv
      (fun he ↦ hUpper ⟨i,hi,hβi,he⟩) (fun he ↦ hUpper ⟨j,hj,hβj,he⟩)

/-- A lexicographically monotone sequence whose regular length exceeds the
number of coordinates is eventually constant. Both orientations are included. -/
theorem binaryLexMonotone_eventually_constant (hAC : HasChoice V) {f μ κ u v : V}
    (hκ : IsOrdinal κ) (hμ : IsCardinal μ) (hr : IsRegular μ) (hωμ : (ω : V) ⊆ μ)
    (hκμ : κ ∈ μ) (huv : u ≠ v) (hv : v ∈ (2 : V))
    (hSeq : IsBinaryLexMonotoneSequence f μ κ u v) :
    ∃ β ∈ μ, ∀ i ∈ μ, ∀ j ∈ μ, β ⊆ i → β ⊆ j → f ‘ i = f ‘ j := by
  have hAll : ∀ α : Ordinal V, α.val ∈ κ → ∃ β, BinaryCoordinateTailConstant f μ α.val β := by
    apply transfinite_induction
      (P := fun α : V ↦ α ∈ κ → ∃ β, BinaryCoordinateTailConstant f μ α β) (by definability)
    intro α ih hα
    have hEach : ∀ ξ ∈ α.val, ∃ β, BinaryCoordinateTailConstant f μ ξ β := by
      intro ξ hξ
      exact ih ⟨ξ,α.ordinal.of_mem hξ⟩ (Ordinal.lt_def.mpr hξ) (hκ.transitive _ hα _ hξ)
    obtain ⟨β,hβ⟩ := combine_binaryCoordinateTailBounds hAC hμ hr hωμ
      (hμ.1.transitive _ hκμ _ hα) hEach
    exact binaryCoordinateTailConstant_of_prefix hκ hμ.1 huv hv hSeq hα hβ
  obtain ⟨β,hβ⟩ := combine_binaryCoordinateTailBounds hAC hμ hr hωμ hκμ
    (fun α hα ↦ hAll ⟨α,hκ.of_mem hα⟩ hα)
  refine ⟨β,hβ.1,fun i hi j hj hβi hβj ↦ ?_⟩
  have hiF := range_subset_of_mem_function hSeq.1 _ (value_mem_range hSeq.1 hi)
  have hjF := range_subset_of_mem_function hSeq.1 _ (value_mem_range hSeq.1 hj)
  apply function_ext hiF hjF
  intro ξ hξ y hy hξy
  obtain ⟨z,_,hξz⟩ := exists_of_mem_function hjF ξ hξ
  have he := (value_eq_of_kpair_mem hiF hξy).symm.trans
    ((hβ.2 i hi j hj hβi hβj ξ hξ).trans (value_eq_of_kpair_mem hjF hξz))
  exact he.symm ▸ hξz

def IsBinaryLexIncreasingSequence (f μ κ : V) : Prop :=
  f ∈ (((2 : V) ^ κ) ^ μ) ∧ ∀ i ∈ μ, ∀ j ∈ μ, i ∈ j → BinaryLexLT κ (f ‘ i) (f ‘ j)

def IsBinaryLexDecreasingSequence (f μ κ : V) : Prop :=
  f ∈ (((2 : V) ^ κ) ^ μ) ∧ ∀ i ∈ μ, ∀ j ∈ μ, i ∈ j → BinaryLexLT κ (f ‘ j) (f ‘ i)

instance IsBinaryLexIncreasingSequence.definable : ℒₛₑₜ-relation₃[V] IsBinaryLexIncreasingSequence := by
  unfold IsBinaryLexIncreasingSequence
  definability

instance IsBinaryLexDecreasingSequence.definable : ℒₛₑₜ-relation₃[V] IsBinaryLexDecreasingSequence := by
  unfold IsBinaryLexDecreasingSequence
  definability

theorem not_binaryLex_strict_sequence_of_regular (hAC : HasChoice V) {f μ κ u v : V}
    (hκ : IsOrdinal κ) (hμ : IsCardinal μ) (hr : IsRegular μ) (hωμ : (ω : V) ⊆ μ)
    (hκμ : κ ∈ μ) (huv : u ≠ v) (hv : v ∈ (2 : V))
    (hf : f ∈ (((2 : V) ^ κ) ^ μ))
    (hStrict : ∀ i ∈ μ, ∀ j ∈ μ, i ∈ j → BinaryLexBefore κ u v (f ‘ i) (f ‘ j)) : False := by
  obtain ⟨β,hβ,hConstant⟩ := binaryLexMonotone_eventually_constant hAC hκ hμ hr hωμ hκμ huv hv
    ⟨hf,fun i hi j hj hij ↦ Or.inl (hStrict i hi j hj hij)⟩
  have hSucc := (isLimitOrdinal_of_isCardinal_of_ω_subset hμ hωμ).succ_mem hβ
  exact (hStrict β hβ (succ β) hSucc (mem_succ_self β)).ne huv
    (hConstant β hβ (succ β) hSucc (subset_refl β) (mem_subset_refl β))

/-- For infinite κ, the binary lexicographic order has neither an increasing
nor a decreasing sequence of length κ⁺. Finite κ must be excluded. -/
theorem no_binaryLex_successor_cardinal_sequence (hAC : HasChoice V) {κ : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) :
    ¬ ∃ f, IsBinaryLexIncreasingSequence f (hartogs κ) κ ∨
      IsBinaryLexDecreasingSequence f (hartogs κ) κ := by
  have hθ := hartogs_least_cardinal_above_of_isCardinal hκ
  have hωθ := subset_trans hωκ (hθ.1.1.transitive _ hθ.2.1)
  have hr := hAC.hartogs_isRegular hκ hωκ
  rintro ⟨f,hf | hf⟩
  · exact not_binaryLex_strict_sequence_of_regular hAC hκ.1 hθ.1 hr hωθ hθ.2.1 zero_ne_one
      (by simp) hf.1 hf.2
  · exact not_binaryLex_strict_sequence_of_regular hAC hκ.1 hθ.1 hr hωθ hθ.2.1 one_ne_zero
      (by simp) hf.1 (fun i hi j hj hij ↦ (hf.2 i hi j hj hij).reverse)

end LO.FirstOrder.SetTheory
