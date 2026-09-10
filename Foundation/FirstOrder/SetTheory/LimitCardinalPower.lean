module

public import Foundation.FirstOrder.SetTheory.RegularCardinalPower
public import Foundation.FirstOrder.SetTheory.SingularPowerPlateau
public import Foundation.FirstOrder.SetTheory.IndexedProductPower

@[expose] public section

namespace LO.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Powers of cardinal bases strictly below κ, with fixed exponent μ. -/
noncomputable def cardinalBasePowerSpectrum (κ μ : V) : V :=
  repl {ν ∈ κ ; IsCardinal ν} (fun ν τ ↦ τ = card (ν ^ μ))
    (by definability) (fun ν ↦ ⟨card (ν ^ μ), rfl, fun _ h ↦ h⟩)

@[simp] lemma mem_cardinalBasePowerSpectrum {κ μ τ : V} :
    τ ∈ cardinalBasePowerSpectrum κ μ ↔ ∃ ν ∈ κ, IsCardinal ν ∧ τ = card (ν ^ μ) := by
  simp only [cardinalBasePowerSpectrum, mem_repl_iff, mem_sep_iff]
  aesop

instance cardinalBasePowerSpectrum.definable : ℒₛₑₜ-function₂[V] cardinalBasePowerSpectrum := by
  show ℒₛₑₜ-relation₃[V] (fun S κ μ ↦ S = cardinalBasePowerSpectrum κ μ)
  have he : (fun S κ μ : V ↦ S = cardinalBasePowerSpectrum κ μ) =
      (fun S κ μ : V ↦ ∀ τ : V, τ ∈ S ↔ ∃ ν ∈ κ, IsCardinal ν ∧ τ = card (ν ^ μ)) := by
    funext S κ μ
    apply propext
    simp only [mem_ext_iff, mem_cardinalBasePowerSpectrum]
  rw [he]
  definability

/-- The strict-base supremum, distinct from the strict-exponent supremum
`cardinalPowerBelow`. AC gives all its terms their intended cardinal meaning. -/
noncomputable def cardinalBasePowerSup (κ μ : V) : V := ⋃ˢ cardinalBasePowerSpectrum κ μ

instance cardinalBasePowerSup.definable : ℒₛₑₜ-function₂[V] cardinalBasePowerSup := by
  unfold cardinalBasePowerSup
  definability

lemma power_subset_cardinalBasePowerSup {κ μ ν : V} (hν : IsCardinal ν) (hνκ : ν ∈ κ) :
    card (ν ^ μ) ⊆ cardinalBasePowerSup κ μ :=
  subset_sUnion_of_mem (mem_cardinalBasePowerSpectrum.mpr ⟨ν, hνκ, hν, rfl⟩)

lemma HasChoice.cardinalBasePowerSup_isCardinal (hAC : HasChoice V) (κ μ : V) :
    IsCardinal (cardinalBasePowerSup κ μ) := by
  apply isCardinal_sUnion
  intro τ hτ
  obtain ⟨ν, _, _, rfl⟩ := mem_cardinalBasePowerSpectrum.mp hτ
  exact (hAC.card_spec _).1

lemma HasChoice.cardinalBasePowerSup_subset_power (hAC : HasChoice V) {κ μ : V}
    (hκ : IsOrdinal κ) : cardinalBasePowerSup κ μ ⊆ card (κ ^ μ) := by
  intro x hx
  obtain ⟨τ, hτ, hxτ⟩ := mem_sUnion_iff.mp hx
  obtain ⟨ν, hνκ, _, rfl⟩ := mem_cardinalBasePowerSpectrum.mp hτ
  exact hAC.card_mono ((cardLE_of_subset (hκ.transitive _ hνκ)).function_base μ) x hxτ

lemma ordinal_mem_hartogs {α : V} (hα : IsOrdinal α) : α ∈ hartogs α := by
  letI : IsOrdinal α := hα
  letI : IsOrdinal (hartogs α) := hartogs_isOrdinal α
  rcases IsOrdinal.mem_trichotomy (α := hartogs α) (β := α) with hm | he | hm
  · exact (hartogs_not_cardLE α (cardLE_of_subset (hα.transitive _ hm))).elim
  · have hle : hartogs α ≤# α := by rw [he]
    exact (hartogs_not_cardLE α hle).elim
  · exact hm

lemma hartogs_mono_of_cardLE {A B : V} (hAB : A ≤# B) : hartogs A ⊆ hartogs B :=
  hartogs_least A (hartogs B) (hartogs_isOrdinal B)
    (fun h ↦ hartogs_not_cardLE B (h.trans hAB))

lemma IsLimitCardinal.hartogs_mem {κ α : V} (hκ : IsLimitCardinal κ) (hα : α ∈ κ) :
    hartogs α ∈ κ := by
  have hNo : ¬ κ ≤# α := by
    intro h
    exact hκ.1.2 α hα ⟨cardLE_of_subset (hκ.1.1.transitive _ hα), h⟩
  have hs := hartogs_least α κ hκ.1.1 hNo
  letI : IsOrdinal κ := hκ.1.1
  letI : IsOrdinal (hartogs α) := hartogs_isOrdinal α
  rcases IsOrdinal.subset_iff.mp hs with he | hm
  · exact (hκ.2.2 ⟨α, he.symm⟩).elim
  · exact hm

/-- A nondecreasing cofinal family of nonzero cardinals, on cf κ, in ZF.
Rounding a cofinal ordinal sequence up by Hartogs stays below a limit cardinal. -/
theorem IsLimitCardinal.exists_cofinal_cardinal_family {κ : V} (hκ : IsLimitCardinal κ) :
    ∃ F : V, IsCardinalFamilyOn F (cofinality κ) ∧
      IsNondecreasingFamilyOn F (cofinality κ) ∧
      (∀ i ∈ cofinality κ, F ‘ i ∈ κ) ∧
      (∀ i ∈ cofinality κ, IsNonempty (F ‘ i)) ∧ indexedCardinalSup F = κ := by
  letI : IsOrdinal (cofinality κ) :=
    (cofinality_isCardinal_of_isLimitOrdinal
      (isLimitOrdinal_of_isCardinal_of_ω_subset hκ.1 hκ.2.1)).1
  obtain ⟨e, he⟩ := cofinality_hasFunction (hasCofinalFunction_of_isLimitOrdinal
    (isLimitOrdinal_of_isCardinal_of_ω_subset hκ.1 hκ.2.1))
  have hv : ∀ i ∈ cofinality κ, e ‘ i ∈ κ := by
    intro i hi
    exact range_subset_of_mem_function he.mem_function _ (value_mem_range he.mem_function hi)
  obtain ⟨F, hF, hg⟩ := graph_exists_mem_function_of_definableFunction (cofinality κ) κ
    (fun i ↦ hartogs (e ‘ i)) (by definability) (fun i hi ↦ hκ.hartogs_mem (hv i hi))
  have hVal : ∀ i ∈ cofinality κ, F ‘ i = hartogs (e ‘ i) := by
    intro i hi
    exact value_eq_of_kpair_mem hF ((hg i hi _).mpr rfl)
  have hFam : IsCardinalFamilyOn F (cofinality κ) := by
    refine ⟨IsFunction.of_mem hF, domain_eq_of_mem_function hF, ?_⟩
    intro i hi
    rw [hVal i hi]
    exact hartogs_isCardinal _
  have hBound : ∀ i ∈ cofinality κ, F ‘ i ∈ κ := by
    intro i hi
    rw [hVal i hi]
    exact hκ.hartogs_mem (hv i hi)
  refine ⟨F, hFam, ?_, hBound, ?_, ?_⟩
  · intro i hi j hj hij
    rw [hVal i hi, hVal j hj]
    letI : IsOrdinal i := IsOrdinal.of_mem hi
    letI : IsOrdinal j := IsOrdinal.of_mem hj
    have hSub : e ‘ i ⊆ e ‘ j := by
      rcases IsOrdinal.subset_iff.mp hij with heq | hm
      · rw [heq]
      · exact (hκ.1.1.of_mem (hv j hj)).transitive _ (he.1.2 i hi j hj hm)
    exact hartogs_mono_of_cardLE (cardLE_of_subset hSub)
  · intro i hi
    rw [hVal i hi]
    exact ⟨e ‘ i, ordinal_mem_hartogs (hκ.1.1.of_mem (hv i hi))⟩
  · apply subset_antisymm
    · exact hFam.sup_subset (fun i hi ↦ hκ.1.1.transitive _ (hBound i hi))
    · intro x hx
      rw [← he.isCofinal.2] at hx
      obtain ⟨α, hα, hxα⟩ := mem_sUnion_iff.mp hx
      obtain ⟨i, hiα⟩ := mem_range_iff.mp hα
      have hi := (mem_of_mem_functions he.mem_function hiα).1
      have hαeq := value_eq_of_kpair_mem he.mem_function hiα
      apply hFam.value_subset_sup hi
      rw [hVal i hi]
      exact (hartogs_isOrdinal _).transitive _
        (ordinal_mem_hartogs (hκ.1.1.of_mem (hv i hi))) x (hαeq.symm ▸ hxα)

/-- The cardinal sum of a cofinal nonzero cardinal family is the limit cardinal. -/
lemma IsLimitCardinal.cofinal_family_sum_eq {κ F : V} (hκ : IsLimitCardinal κ)
    (hF : IsCardinalFamilyOn F (cofinality κ))
    (hNe : ∀ i ∈ cofinality κ, IsNonempty (F ‘ i)) (hSup : indexedCardinalSup F = κ) :
    indexedCardinalSum F (cofinality κ) = κ := by
  have hLim := isLimitOrdinal_of_isCardinal_of_ω_subset hκ.1 hκ.2.1
  have hC := cofinality_isCardinal_of_isLimitOrdinal hLim
  have hCLim := cofinality_isLimitOrdinal_of_isLimitOrdinal hLim
  rw [hF.sum_eq_cardMul_sup hC (omega_subset_of_isLimitOrdinal hCLim) hNe, hSup,
    cardMul_comm_of_isCardinal hC hκ.1]
  exact cardMul_eq_self_of_isCardinal_of_ω_subset_of_subset_of_ne_zero
    hκ.1 hC hκ.2.1 (cofinality_subset_of_isLimitOrdinal hLim) hCLim.2.1

/-- For a limit cardinal and an exponent at least its cofinality, the
power is recovered from the strict-base supremum raised to that cofinality. -/
theorem HasChoice.limit_power_cardEQ_basePowerSup (hAC : HasChoice V) {κ μ : V}
    (hκ : IsLimitCardinal κ) (hμ : IsCardinal μ) (hCμ : cofinality κ ⊆ μ) :
    κ ^ μ ≋ (cardinalBasePowerSup κ μ) ^ cofinality κ := by
  have hLim := isLimitOrdinal_of_isCardinal_of_ω_subset hκ.1 hκ.2.1
  have hC := cofinality_isCardinal_of_isLimitOrdinal hLim
  have hCLim := cofinality_isLimitOrdinal_of_isLimitOrdinal hLim
  have hωC := omega_subset_of_isLimitOrdinal hCLim
  obtain ⟨F, hF, hMono, hBound, hNe, hSup⟩ := hκ.exists_cofinal_cardinal_family
  have hSum := hκ.cofinal_family_sum_eq hF hNe hSup
  have hProd : indexedProduct F (cofinality κ) ≋ κ ^ cofinality κ := by
    simpa [hSup] using hF.product_cardEQ_power hMono hC hωC hNe
  have hSumProd : indexedCardinalSum F (cofinality κ) ≤# indexedProduct F (cofinality κ) := by
    rw [hSum]
    exact (base_cardLE_power_of_positive_ordinal ⟨0, hκ.2.1 _ zero_mem_ω⟩ hC.1 hCLim.2.1).trans hProd.ge
  have hBaseProd : κ ≤# indexedProduct F (cofinality κ) := by simpa [hSum] using hSumProd
  constructor
  · apply (hBaseProd.function_base μ).trans
    apply hAC.indexedProduct_power_cardLE
    intro i hi
    exact (hAC.card_spec _).2.ge.trans (cardLE_of_subset
      (power_subset_cardinalBasePowerSup (hF.2.2 i hi) (hBound i hi)))
  · have hS : cardinalBasePowerSup κ μ ≤# κ ^ μ :=
      (cardLE_of_subset (hAC.cardinalBasePowerSup_subset_power hκ.1.1)).trans (hAC.card_spec _).2.le
    have hPne : IsNonempty (κ ^ μ) := by
      obtain ⟨f, hf, _⟩ := graph_exists_mem_function_of_definableFunction μ κ
        (fun _ ↦ (0 : V)) (by definability) (fun _ _ ↦ hκ.2.1 _ zero_mem_ω)
      exact ⟨f, hf⟩
    exact (hS.function_base (cofinality κ)).trans
      ((function_cardLE_of_domain_subset hPne hCμ).trans
        (iterated_power_cardLE_self hμ (subset_trans hωC hCμ) κ))

theorem HasChoice.card_limit_power_eq_basePowerSup_power (hAC : HasChoice V) {κ μ : V}
    (hκ : IsLimitCardinal κ) (hμ : IsCardinal μ) (hCμ : cofinality κ ⊆ μ) :
    card (κ ^ μ) = card ((cardinalBasePowerSup κ μ) ^ cofinality κ) := by
  have h := hAC.limit_power_cardEQ_basePowerSup hκ hμ hCμ
  exact subset_antisymm (hAC.card_mono h.le) (hAC.card_mono h.ge)

section ZFC
variable [V ⊧ₘ* 𝗔𝗖]

theorem limit_power_cardEQ_basePowerSup {κ μ : V}
    (hκ : IsLimitCardinal κ) (hμ : IsCardinal μ) (hCμ : cofinality κ ⊆ μ) :
    κ ^ μ ≋ (cardinalBasePowerSup κ μ) ^ cofinality κ :=
  (models_AC_iff.mp inferInstance).limit_power_cardEQ_basePowerSup hκ hμ hCμ

theorem card_limit_power_eq_basePowerSup_power {κ μ : V}
    (hκ : IsLimitCardinal κ) (hμ : IsCardinal μ) (hCμ : cofinality κ ⊆ μ) :
    card (κ ^ μ) = card ((cardinalBasePowerSup κ μ) ^ cofinality κ) :=
  (models_AC_iff.mp inferInstance).card_limit_power_eq_basePowerSup_power hκ hμ hCμ

end ZFC
end LO.FirstOrder.SetTheory
