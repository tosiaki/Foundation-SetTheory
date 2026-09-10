module

public import Foundation.FirstOrder.SetTheory.PowerCofinality

@[expose] public section

namespace LO.FirstOrder.SetTheory

/-!
# Recovering a power from its strict-bound supremum

Under AC, for every infinite cardinal κ (in particular, every infinite limit
cardinal), `2 ^ κ ≋ (2 ^ < κ) ^ cf κ`. No GCH assumption is used.
The upper bound codes functions by their restrictions to a cofinal cover;
AC selects injections of those restriction spaces into a common bound.
-/

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

lemma restrict_mem_function_of_subset {f X A B : V}
    (hf : f ∈ X ^ A) (hB : B ⊆ A) : f ↾ B ∈ X ^ B := by
  letI : IsFunction f := IsFunction.of_mem hf
  letI : IsFunction (f ↾ B) := IsFunction.restrict f B
  have hd : domain (f ↾ B) = B := by
    rw [domain_restrict_eq, domain_eq_of_mem_function hf]
    exact inter_eq_right_of_subset hB
  have hh : f ↾ B ∈ range (f ↾ B) ^ B := by
    simpa [hd] using IsFunction.mem_function (f ↾ B)
  exact mem_function_of_mem_function_of_subset hh
    (range_subset_of_subset_prod (subset_trans (restrict_subset f B) (subset_prod_of_mem_function hf)))

/-- Code each restriction using a previously selected injection. -/
noncomputable def restrictionFamilyCode (X K I e c f : V) : V :=
  {p ∈ I ×ˢ K ; kpair.π₂ p =
    (c ‘ (injectionCandidates K (X ^ (e ‘ (kpair.π₁ p))))) ‘ (f ↾ (e ‘ (kpair.π₁ p)))}

instance restrictionFamilyCode_definable (X K I e c : V) :
    ℒₛₑₜ-function₁[V] (restrictionFamilyCode X K I e c) := by
  show ℒₛₑₜ-relation[V] (fun C f ↦ C = restrictionFamilyCode X K I e c f)
  have hEq : (fun C f : V ↦ C = restrictionFamilyCode X K I e c f) =
      (fun C f ↦ ∀ p, p ∈ C ↔ p ∈ I ×ˢ K ∧ kpair.π₂ p =
        (c ‘ (injectionCandidates K (X ^ (e ‘ (kpair.π₁ p))))) ‘ (f ↾ (e ‘ (kpair.π₁ p)))) := by
    funext C f
    apply propext
    simp only [restrictionFamilyCode, mem_ext_iff, mem_sep_iff]
  rw [hEq]
  definability

@[simp] lemma kpair_mem_restrictionFamilyCode {X K I e c f i y : V} :
    ⟨i, y⟩ₖ ∈ restrictionFamilyCode X K I e c f ↔ i ∈ I ∧ y ∈ K ∧
      y = (c ‘ (injectionCandidates K (X ^ (e ‘ i)))) ‘ (f ↾ (e ‘ i)) := by
  simp [restrictionFamilyCode, and_assoc]

variable [V ⊧ₘ* 𝗭𝗙]

/-- A function is determined by its restrictions to a cover. This is the
uniform-bound version of exponentiating a sum into a product. -/
theorem HasChoice.function_cardLE_power_of_cover (hAC : HasChoice V)
    {X A I e K : V}
    (hSub : ∀ i ∈ I, e ‘ i ⊆ A)
    (hCover : ∀ a ∈ A, ∃ i ∈ I, a ∈ e ‘ i)
    (hBound : ∀ i ∈ I, X ^ (e ‘ i) ≤# K) : X ^ A ≤# K ^ I := by
  let H := repl I (fun i Y ↦ Y = X ^ (e ‘ i)) (by definability)
    (fun i ↦ ⟨X ^ (e ‘ i), rfl, fun _ h ↦ h⟩)
  have hH : ∀ Y, Y ∈ H ↔ ∃ i ∈ I, Y = X ^ (e ‘ i) := by
    intro Y
    simp [H, mem_repl_iff]
  obtain ⟨c, hc⟩ := hAC.exists_uniform_injections (H := H) (K := K) (by
    intro Y hY
    obtain ⟨i, hi, rfl⟩ := (hH Y).mp hY
    exact hBound i hi)
  have he : ∀ i ∈ I, c ‘ (injectionCandidates K (X ^ (e ‘ i))) ∈ K ^ (X ^ (e ‘ i)) ∧
      Injective (c ‘ (injectionCandidates K (X ^ (e ‘ i)))) := by
    intro i hi
    exact hc _ ((hH _).mpr ⟨i, hi, rfl⟩)
  have hCode : ∀ f ∈ X ^ A, restrictionFamilyCode X K I e c f ∈ K ^ I := by
    intro f hf
    apply mem_function.intro sep_subset
    intro i hi
    have hRes := restrict_mem_function_of_subset hf (hSub i hi)
    have hy := range_subset_of_mem_function (he i hi).1 _ (value_mem_range (he i hi).1 hRes)
    refine ⟨_, kpair_mem_restrictionFamilyCode.mpr ⟨hi, hy, rfl⟩, ?_⟩
    intro y hy
    exact (kpair_mem_restrictionFamilyCode.mp hy).2.2
  obtain ⟨C, hC, hGraph⟩ := graph_exists_mem_function_of_definableFunction
    (X ^ A) (K ^ I) (restrictionFamilyCode X K I e c) (by infer_instance) hCode
  refine ⟨C, hC, ?_⟩
  intro f g p hfp hgp
  have hf := (mem_of_mem_functions hC hfp).1
  have hg := (mem_of_mem_functions hC hgp).1
  have hEq := ((hGraph f hf p).mp hfp).symm.trans ((hGraph g hg p).mp hgp)
  apply function_ext hf hg
  intro a ha x _hx hax
  obtain ⟨i, hi, hai⟩ := hCover a ha
  have hrf := restrict_mem_function_of_subset hf (hSub i hi)
  have hrg := restrict_mem_function_of_subset hg (hSub i hi)
  obtain ⟨y, _hy, hiy⟩ := exists_of_mem_function (hCode f hf) i hi
  have hiyg : ⟨i, y⟩ₖ ∈ restrictionFamilyCode X K I e c g := hEq ▸ hiy
  have hvf := (kpair_mem_restrictionFamilyCode.mp hiy).2.2
  have hvg := (kpair_mem_restrictionFamilyCode.mp hiyg).2.2
  have hPairF : ⟨f ↾ (e ‘ i), y⟩ₖ ∈ c ‘ (injectionCandidates K (X ^ (e ‘ i))) := by
    obtain ⟨z, _, hz⟩ := exists_of_mem_function (he i hi).1 _ hrf
    rw [value_eq_of_kpair_mem (he i hi).1 hz] at hvf
    exact hvf.symm ▸ hz
  have hPairG : ⟨g ↾ (e ‘ i), y⟩ₖ ∈ c ‘ (injectionCandidates K (X ^ (e ‘ i))) := by
    obtain ⟨z, _, hz⟩ := exists_of_mem_function (he i hi).1 _ hrg
    rw [value_eq_of_kpair_mem (he i hi).1 hz] at hvg
    exact hvg.symm ▸ hz
  have hResEq := (he i hi).2 _ _ _ hPairF hPairG
  have hp : ⟨a, x⟩ₖ ∈ g ↾ (e ‘ i) := hResEq ▸ kpair_mem_restrict_iff.mpr ⟨hax, hai⟩
  exact (kpair_mem_restrict_iff.mp hp).1

/-- Every initial segment has cardinal size strictly below κ. -/
lemma HasChoice.power_initialSegment_cardLE_powerBelow (hAC : HasChoice V)
    {X κ α : V} (hκ : IsCardinal κ) (hα : α ∈ κ) :
    X ^ α ≤# cardinalPowerBelow X κ := by
  have ho := hκ.1.of_mem hα
  exact ((card_cardEQ_of_isOrdinal ho).symm.function_domain X).le.trans
    ((hAC.card_spec _).2.ge.trans (cardLE_of_subset
      (power_subset_cardinalPowerBelow (card_isCardinal_of_isOrdinal ho)
        (card_mem_of_mem_of_isCardinal hκ ho hα))))

theorem HasChoice.power_cardLE_powerBelow_cofinality (hAC : HasChoice V)
    {X κ : V} (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) :
    X ^ κ ≤# (cardinalPowerBelow X κ) ^ cofinality κ := by
  obtain ⟨e, he⟩ := cofinality_hasFunction
    (hasCofinalFunction_of_isLimitOrdinal (isLimitOrdinal_of_isCardinal_of_ω_subset hκ hωκ))
  have hm : ∀ i ∈ cofinality κ, e ‘ i ∈ κ := by
    intro i hi
    exact range_subset_of_mem_function he.mem_function _ (value_mem_range he.mem_function hi)
  apply hAC.function_cardLE_power_of_cover (e := e)
  · intro i hi
    exact hκ.1.transitive _ (hm i hi)
  · intro a ha
    rw [← he.isCofinal.2] at ha
    obtain ⟨B, hB, haB⟩ := mem_sUnion_iff.mp ha
    obtain ⟨i, hiB⟩ := mem_range_iff.mp hB
    exact ⟨i, (mem_of_mem_functions he.mem_function hiB).1,
      (value_eq_of_kpair_mem he.mem_function hiB).symm ▸ haB⟩
  · intro i hi
    exact hAC.power_initialSegment_cardLE_powerBelow hκ (hm i hi)

theorem HasChoice.power_cardEQ_powerBelow_cofinality (hAC : HasChoice V)
    {X κ : V} (hX : IsNonempty X) (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) :
    X ^ κ ≋ (cardinalPowerBelow X κ) ^ cofinality κ := by
  refine ⟨hAC.power_cardLE_powerBelow_cofinality hκ hωκ, ?_⟩
  have hBelow : cardinalPowerBelow X κ ≤# X ^ κ := by
    have hs : cardinalPowerBelow X κ ⊆ card (X ^ κ) := by
      apply cardinalPowerBelow_subset
      intro μ hμ _
      exact hAC.card_mono (function_cardLE_of_domain_subset hX (hκ.1.transitive _ hμ))
    exact (cardLE_of_subset hs).trans (hAC.card_spec _).2.le
  have hNe : IsNonempty (X ^ κ) := by
    obtain ⟨x, hx⟩ := hX
    obtain ⟨f, hf, _⟩ := graph_exists_mem_function_of_definableFunction κ X
      (fun _ ↦ x) (by definability) (fun _ _ ↦ hx)
    exact ⟨f, hf⟩
  exact (hBelow.function_base (cofinality κ)).trans
    ((function_cardLE_of_domain_subset hNe
      (cofinality_subset_of_isLimitOrdinal (isLimitOrdinal_of_isCardinal_of_ω_subset hκ hωκ))).trans
      (iterated_power_cardLE_self hκ hωκ X))

section ZFC
variable [V ⊧ₘ* 𝗔𝗖]

/-- In particular this holds for infinite limit cardinals; regular and
successor cardinals need no separate case. -/
theorem two_power_cardEQ_powerBelow_cofinality_of_choice {κ : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) :
    (2 : V) ^ κ ≋ (cardinalPowerBelow (2 : V) κ) ^ cofinality κ :=
  (models_AC_iff.mp inferInstance).power_cardEQ_powerBelow_cofinality
    ⟨0, by simp⟩ hκ hωκ

theorem card_two_power_eq_powerBelow_cofinality_of_choice {κ : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) :
    card ((2 : V) ^ κ) = card ((cardinalPowerBelow (2 : V) κ) ^ cofinality κ) := by
  have hAC : HasChoice V := models_AC_iff.mp inferInstance
  have h := two_power_cardEQ_powerBelow_cofinality_of_choice hκ hωκ
  exact subset_antisymm (hAC.card_mono h.le) (hAC.card_mono h.ge)

end ZFC
end LO.FirstOrder.SetTheory
