module

public import Foundation.FirstOrder.SetTheory.CardinalPowerReduction

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Total functions on μ whose range lies in some ordinal strictly below κ. -/
noncomputable def boundedOrdinalFunctions (κ μ : V) : V :=
  ⋃ˢ range (smallerBasePowerFamily κ μ)

instance boundedOrdinalFunctions.definable : ℒₛₑₜ-function₂[V] boundedOrdinalFunctions := by
  unfold boundedOrdinalFunctions
  definability

theorem mem_boundedOrdinalFunctions {κ μ g : V} (hκ : IsOrdinal κ) :
    g ∈ boundedOrdinalFunctions κ μ ↔ ∃ b ∈ κ, g ∈ b ^ μ := by
  have hf := smallerBasePowerFamily_mem (μ := μ) hκ
  constructor
  · intro hg
    obtain ⟨P, hP, hgP⟩ := mem_sUnion_iff.mp hg
    obtain ⟨b, hbP⟩ := mem_range_iff.mp hP
    have hb := (mem_of_mem_functions hf hbP).1
    have he := value_eq_of_kpair_mem hf hbP
    rw [smallerBasePowerFamily_value hκ hb] at he
    exact ⟨b, hb, he.symm ▸ hgP⟩
  · rintro ⟨b, hb, hg⟩
    have hP := value_mem_range hf hb
    rw [smallerBasePowerFamily_value hκ hb] at hP
    exact mem_sUnion_iff.mpr ⟨b ^ μ, hP, hg⟩

theorem HasChoice.boundedOrdinalFunctions_cardLE (hAC : HasChoice V) {κ μ : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) (hs : SmallBasePowers κ μ) :
    boundedOrdinalFunctions κ μ ≤# κ := by
  apply hAC.sUnion_cardLE_of_bound hκ hωκ
    (hAC.range_cardLE (smallerBasePowerFamily_mem hκ.1))
  intro P hP
  have hf := smallerBasePowerFamily_mem (μ := μ) hκ.1
  obtain ⟨b, hbP⟩ := mem_range_iff.mp hP
  have hb := (mem_of_mem_functions hf hbP).1
  have he := value_eq_of_kpair_mem hf hbP
  rw [smallerBasePowerFamily_value hκ.1 hb] at he
  rw [← he]
  have ho := hκ.1.of_mem hb
  exact ((card_cardEQ_of_isOrdinal ho).ge.function_base μ).trans
    (hs (card b) (card_mem_of_mem_of_isCardinal hκ ho hb) (card_isCardinal_of_isOrdinal ho)).1

/-- A bounded partial assignment can be extended by zero to a bounded total
function. There is no requirement on its values outside the given subset. -/
theorem exists_bounded_extension {f S μ κ b : V} (hκ : IsLimitOrdinal κ)
    (hS : S ⊆ μ) (hb : b ∈ κ) (hval : ∀ i ∈ S, f ‘ i ∈ b) :
    ∃ g ∈ boundedOrdinalFunctions κ μ, ∀ i ∈ S, g ‘ i = f ‘ i := by
  classical
  have hbOrd := hκ.1.of_mem hb
  have h0 : (0 : V) ∈ succ b := by
    letI := hbOrd
    rcases IsOrdinal.mem_trichotomy (α := (0 : V)) (β := b) with hm | he | hm
    · exact mem_succ_iff.mpr (Or.inr hm)
    · exact mem_succ_iff.mpr (Or.inl he)
    · simpa [zero_def] using hm
  let g := sep (μ ×ˢ succ b) (fun p ↦
    (kpair.π₁ p ∈ S ∧ kpair.π₂ p = f ‘ (kpair.π₁ p)) ∨
    (kpair.π₁ p ∉ S ∧ kpair.π₂ p = 0)) (by definability)
  have hspec (i y : V) : ⟨i, y⟩ₖ ∈ g ↔ i ∈ μ ∧ y ∈ succ b ∧
      ((i ∈ S ∧ y = f ‘ i) ∨ (i ∉ S ∧ y = 0)) := by
    simp [g, and_assoc]
  have hf : g ∈ (succ b) ^ μ := by
    apply mem_function.intro sep_subset
    intro i hi
    by_cases hiS : i ∈ S
    · refine ⟨f ‘ i, (hspec _ _).mpr ⟨hi, mem_succ_iff.mpr (Or.inr (hval i hiS)), Or.inl ⟨hiS, rfl⟩⟩, ?_⟩
      intro y hy
      rcases (hspec _ _).mp hy |>.2.2 with hy | hy
      · exact hy.2
      · exact (hy.1 hiS).elim
    · refine ⟨0, (hspec _ _).mpr ⟨hi, h0, Or.inr ⟨hiS, rfl⟩⟩, ?_⟩
      intro y hy
      rcases (hspec _ _).mp hy |>.2.2 with hy | hy
      · exact (hiS hy.1).elim
      · exact hy.2
  refine ⟨g, (mem_boundedOrdinalFunctions hκ.1).mpr ⟨succ b, hκ.succ_mem hb, hf⟩, ?_⟩
  intro i hi
  exact value_eq_of_kpair_mem hf ((hspec _ _).mpr
    ⟨hS i hi, mem_succ_iff.mpr (Or.inr (hval i hi)), Or.inl ⟨hi, rfl⟩⟩)

end LO.FirstOrder.SetTheory
