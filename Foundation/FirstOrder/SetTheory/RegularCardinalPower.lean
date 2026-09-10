module

public import Foundation.FirstOrder.SetTheory.PowerCofinality

@[expose] public section

namespace LO.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A function with domain below the cofinality has bounded range. -/
lemma function_mem_smaller_base_of_lt_cofinality {κ μ f : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) (hμ : μ ∈ cofinality κ) (hf : f ∈ κ ^ μ) :
    ∃ α ∈ κ, f ∈ α ^ μ := by
  have hLim := isLimitOrdinal_of_isCardinal_of_ω_subset hκ hωκ
  have hNo := not_isCofinal_range_of_mem_function_of_mem_cofinality hLim hμ hf
  let α : V := ⋃ˢ range f
  have hαOrd : IsOrdinal α := IsOrdinal.sUnion (fun x hx ↦
    hκ.1.of_mem (range_subset_of_mem_function hf x hx))
  have hSub : α ⊆ κ := by
    intro x hx
    rcases mem_sUnion_iff.mp hx with ⟨y, hy, hxy⟩
    exact hκ.1.transitive y (range_subset_of_mem_function hf y hy) x hxy
  have hακ : α ∈ κ := by
    letI : IsOrdinal α := hαOrd
    letI : IsOrdinal κ := hκ.1
    rcases IsOrdinal.subset_iff.mp hSub with hEq | hMem
    · exact (hNo ⟨range_subset_of_mem_function hf, hEq⟩).elim
    · exact hMem
  refine ⟨succ α, hLim.succ_mem hακ, ?_⟩
  apply mem_function_of_mem_function_of_subset (mem_function_range_of_mem_function hf)
  intro y hy
  letI : IsOrdinal y := hκ.1.of_mem (range_subset_of_mem_function hf y hy)
  letI : IsOrdinal α := hαOrd
  have hyα : y ⊆ α := subset_sUnion_of_mem hy
  rcases IsOrdinal.subset_iff.mp hyα with hEq | hMem
  · exact mem_succ_iff.mpr (Or.inl hEq)
  · exact mem_succ_iff.mpr (Or.inr hMem)

/-- The ordinal-indexed family α ↦ α ^ μ, for α < κ. -/
noncomputable def smallerBasePowerFamily (κ μ : V) : V :=
  {p ∈ κ ×ˢ ℘ (κ ^ μ) ; kpair.π₂ p = (kpair.π₁ p) ^ μ}

instance smallerBasePowerFamily.definable : ℒₛₑₜ-function₂[V] smallerBasePowerFamily := by
  show ℒₛₑₜ-relation₃[V] (fun F κ μ ↦ F = smallerBasePowerFamily κ μ)
  have he : (fun F κ μ : V ↦ F = smallerBasePowerFamily κ μ) =
      (fun F κ μ : V ↦ ∀ p : V, p ∈ F ↔ p ∈ (κ ×ˢ ℘ (κ ^ μ)) ∧ kpair.π₂ p = (kpair.π₁ p) ^ μ) := by
    funext F κ μ
    apply propext
    simp only [smallerBasePowerFamily, mem_ext_iff, mem_sep_iff]
  rw [he]
  definability

omit [V ⊧ₘ* 𝗭𝗙] in
lemma smallerBasePowerFamily_mem {κ μ : V} (hκ : IsOrdinal κ) :
    smallerBasePowerFamily κ μ ∈ (℘ (κ ^ μ)) ^ κ := by
  apply mem_function.intro sep_subset
  intro α hα
  refine ⟨α ^ μ, ?_, ?_⟩
  · have hp : α ^ μ ∈ ℘ (κ ^ μ) := mem_power_iff.mpr
      (function_subset_function_of_subset (hκ.transitive _ hα) μ)
    exact mem_sep_iff.mpr ⟨kpair_mem_iff.mpr ⟨hα, hp⟩, by simp⟩
  · intro Y hY
    simpa using (mem_sep_iff.mp hY).2

omit [V ⊧ₘ* 𝗭𝗙] in
lemma smallerBasePowerFamily_value {κ μ α : V} (hκ : IsOrdinal κ) (hα : α ∈ κ) :
    (smallerBasePowerFamily κ μ) ‘ α = α ^ μ := by
  apply value_eq_of_kpair_mem (smallerBasePowerFamily_mem hκ)
  have hp : α ^ μ ∈ ℘ (κ ^ μ) := mem_power_iff.mpr
    (function_subset_function_of_subset (hκ.transitive _ hα) μ)
  simp [smallerBasePowerFamily, hα, hp]

/-- Literal union equality, in ZF, including the zero exponent. -/
theorem power_eq_union_smaller_bases_of_lt_cofinality {κ μ : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) (hμ : μ ∈ cofinality κ) :
    κ ^ μ = ⋃ˢ range (smallerBasePowerFamily κ μ) := by
  have hf := smallerBasePowerFamily_mem (μ := μ) hκ.1
  ext f
  constructor
  · intro hfκ
    obtain ⟨α, hα, hfa⟩ := function_mem_smaller_base_of_lt_cofinality hκ hωκ hμ hfκ
    have hR := value_mem_range hf hα
    rw [smallerBasePowerFamily_value hκ.1 hα] at hR
    exact mem_sUnion_iff.mpr ⟨α ^ μ, hR, hfa⟩
  · intro hfU
    obtain ⟨A, hA, hfA⟩ := mem_sUnion_iff.mp hfU
    exact (mem_power_iff.mp (range_subset_of_mem_function hf A hA)) f hfA

theorem power_eq_union_smaller_bases_of_regular {κ μ : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) (hReg : IsRegular κ) (hμ : μ ∈ κ) :
    κ ^ μ = ⋃ˢ range (smallerBasePowerFamily κ μ) :=
  power_eq_union_smaller_bases_of_lt_cofinality hκ hωκ (hReg.symm ▸ hμ)

/-- Projection of a tagged union onto its untagged union. -/
lemma HasChoice.union_range_cardLE_disjointUnion (hAC : HasChoice V) {F I : V}
    (hF : IsFunction F) (hDom : domain F = I) :
    ⋃ˢ range F ≤# indexedDisjointUnion F I := by
  obtain ⟨p, hp, hg⟩ := graph_exists_mem_function_of_definableFunction
    (indexedDisjointUnion F I) (⋃ˢ range F) kpair.π₂ (by definability) (by
      intro q hq
      obtain ⟨i, _, x, hx, rfl⟩ := mem_prod_iff.mp (indexedDisjointUnion_subset_prod F I q hq)
      simpa using hx)
  apply hAC.cardLE_of_surjective hp
  apply subset_antisymm (range_subset_of_mem_function hp)
  intro x hx
  obtain ⟨A, hA, hxA⟩ := mem_sUnion_iff.mp hx
  obtain ⟨i, hiA⟩ := mem_range_iff.mp hA
  have hi : i ∈ I := hDom ▸ mem_domain_of_kpair_mem hiA
  have hv := value_eq_of_kpair_mem (family_mem_function hF hDom) hiA
  have hix : ⟨i, x⟩ₖ ∈ indexedDisjointUnion F I :=
    (mem_indexedDisjointUnion hF hDom).mpr ⟨hi, hv.symm ▸ hxA⟩
  exact mem_range_of_kpair_mem ((hg _ hix x).mpr (by simp))

omit [V ⊧ₘ* 𝗭𝗙] in
lemma base_cardLE_power_of_positive_ordinal {X μ : V}
    (hX : IsNonempty X) (hμ : IsOrdinal μ) (hPos : μ ≠ 0) : X ≤# X ^ μ := by
  letI : IsOrdinal μ := hμ
  have hz : (0 : V) ∈ μ := IsOrdinal.empty_mem_iff_nonempty.mpr
    (ne_empty_iff_isNonempty.mp hPos)
  have hOne : (1 : V) ⊆ μ := by
    change succ (0 : V) ⊆ μ
    exact IsOrdinal.succ_subset_of_mem hz
  exact (base_cardLE_function_one X).trans
    (function_cardLE_of_domain_subset hX hOne)

lemma HasChoice.prod_cardLE_power_of_bounds (hAC : HasChoice V) {κ μ A B : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) (hμ : IsOrdinal μ) (hPos : μ ≠ 0)
    (hA : A ≤# κ ^ μ) (hB : B ≤# κ ^ μ) : A ×ˢ B ≤# κ ^ μ := by
  have hP := hAC.card_spec (κ ^ μ)
  have hBase := base_cardLE_power_of_positive_ordinal ⟨0, hωκ _ zero_mem_ω⟩ hμ hPos
  have hωP := subset_trans hωκ
    ((cardLE_iff_subset_of_isCardinal hκ hP.1).mp (hBase.trans hP.2.ge))
  exact ((hA.trans hP.2.ge).prod (hB.trans hP.2.ge)).trans
    ((prod_cardEQ_self_of_isCardinal_of_ω_subset hP.1 hωP).le.trans hP.2.le)

/-- For a positive exponent below cf κ the tagged and untagged unions
have the same cardinality. The positive-exponent assumption is essential. -/
theorem HasChoice.power_cardEQ_sum_smaller_bases (hAC : HasChoice V) {κ μ : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) (hμ : μ ∈ cofinality κ) (hPos : μ ≠ 0) :
    κ ^ μ ≋ indexedDisjointUnion (smallerBasePowerFamily κ μ) κ := by
  have hf := smallerBasePowerFamily_mem (μ := μ) hκ.1
  have hUnion := power_eq_union_smaller_bases_of_lt_cofinality hκ hωκ hμ
  have hμord := (cofinality_isCardinal_of_isLimitOrdinal
    (isLimitOrdinal_of_isCardinal_of_ω_subset hκ hωκ)).1.of_mem hμ
  constructor
  · rw [hUnion]
    exact hAC.union_range_cardLE_disjointUnion (IsFunction.of_mem hf) (domain_eq_of_mem_function hf)
  · have hSub := indexedDisjointUnion_subset_prod (smallerBasePowerFamily κ μ) κ
    change indexedDisjointUnion (smallerBasePowerFamily κ μ) κ ⊆
      κ ×ˢ (⋃ˢ range (smallerBasePowerFamily κ μ)) at hSub
    rw [← hUnion] at hSub
    exact (cardLE_of_subset hSub).trans (hAC.prod_cardLE_power_of_bounds hκ hωκ hμord hPos
      (base_cardLE_power_of_positive_ordinal ⟨0, hωκ _ zero_mem_ω⟩ hμord hPos) (CardLE.refl _))

theorem HasChoice.card_power_eq_sum_smaller_bases (hAC : HasChoice V) {κ μ : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) (hμ : μ ∈ cofinality κ) (hPos : μ ≠ 0) :
    card (κ ^ μ) = indexedCardinalSum (smallerBasePowerFamily κ μ) κ := by
  have h := hAC.power_cardEQ_sum_smaller_bases hκ hωκ hμ hPos
  exact subset_antisymm (hAC.card_mono h.le) (hAC.card_mono h.ge)

/-- Successor-base formula for every positive ordinal exponent below κ⁺. -/
theorem HasChoice.hartogs_power_cardEQ_prod (hAC : HasChoice V) {κ μ : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) (hμ : μ ∈ hartogs κ) (hPos : μ ≠ 0) :
    (hartogs κ) ^ μ ≋ ((κ ^ μ) ×ˢ hartogs κ) := by
  have hH := hartogs_least_cardinal_above_of_isCardinal hκ
  have hωH := subset_trans hωκ (hH.1.1.transitive _ hH.2.1)
  have hReg := hAC.hartogs_isRegular hκ hωκ
  have hUnion := power_eq_union_smaller_bases_of_regular hH.1 hωH hReg hμ
  have hf := smallerBasePowerFamily_mem (μ := μ) hH.1.1
  constructor
  · rw [hUnion]
    apply (hAC.sUnion_cardLE_prod (K := κ ^ μ) ?_).trans
      (((hAC.range_cardLE hf).prod (CardLE.refl _)).trans prod_cardEQ_comm.le)
    intro A hA
    obtain ⟨α, hαA⟩ := mem_range_iff.mp hA
    have hα := (mem_of_mem_functions hf hαA).1
    have hv := value_eq_of_kpair_mem hf hαA
    rw [smallerBasePowerFamily_value hH.1.1 hα] at hv
    rw [← hv]
    exact (cardLE_of_mem_hartogs hα).function_base μ
  · exact hAC.prod_cardLE_power_of_bounds hH.1 hωH (hH.1.1.of_mem hμ) hPos
      ((cardLE_of_subset (hH.1.1.transitive _ hH.2.1)).function_base μ)
      (base_cardLE_power_of_positive_ordinal ⟨0, hωH _ zero_mem_ω⟩ (hH.1.1.of_mem hμ) hPos)

theorem HasChoice.card_hartogs_power_eq_cardMul (hAC : HasChoice V) {κ μ : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) (hμ : μ ∈ hartogs κ) (hPos : μ ≠ 0) :
    card ((hartogs κ) ^ μ) = cardMul (card (κ ^ μ)) (hartogs κ) := by
  have h := hAC.hartogs_power_cardEQ_prod hκ hωκ hμ hPos
  have hP := hAC.card_spec (κ ^ μ)
  have hM := cardMul_spec_of_isCardinal hP.1 (hartogs_isCardinal κ)
  apply eq_of_isCardinal_of_cardEQ (hAC.card_spec _).1 hM.1
  exact (hAC.card_spec _).2.trans (h.trans
    ⟨((hP.2.ge.prod (CardLE.refl _)).trans hM.2.ge),
      hM.2.le.trans (hP.2.le.prod (CardLE.refl _))⟩)

section ZFC
variable [V ⊧ₘ* 𝗔𝗖]

theorem card_power_eq_sum_smaller_bases_of_regular {κ μ : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) (hReg : IsRegular κ)
    (hμ : μ ∈ κ) (hPos : μ ≠ 0) :
    card (κ ^ μ) = indexedCardinalSum (smallerBasePowerFamily κ μ) κ :=
  (models_AC_iff.mp inferInstance).card_power_eq_sum_smaller_bases
    hκ hωκ (hReg.symm ▸ hμ) hPos

theorem hartogs_power_cardEQ_prod_of_choice {κ μ : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) (hμ : μ ∈ hartogs κ) (hPos : μ ≠ 0) :
    (hartogs κ) ^ μ ≋ ((κ ^ μ) ×ˢ hartogs κ) :=
  (models_AC_iff.mp inferInstance).hartogs_power_cardEQ_prod hκ hωκ hμ hPos

theorem card_hartogs_power_eq_cardMul_of_choice {κ μ : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) (hμ : μ ∈ hartogs κ) (hPos : μ ≠ 0) :
    card ((hartogs κ) ^ μ) = cardMul (card (κ ^ μ)) (hartogs κ) :=
  (models_AC_iff.mp inferInstance).card_hartogs_power_eq_cardMul hκ hωκ hμ hPos

end ZFC
end LO.FirstOrder.SetTheory
