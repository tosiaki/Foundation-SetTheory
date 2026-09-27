module

public import Foundation.FirstOrder.SetTheory.RegularPairPartition
public import Foundation.FirstOrder.SetTheory.AsymmetricPairTransport
public import Foundation.FirstOrder.SetTheory.SingularBlockThinning
public import Foundation.FirstOrder.SetTheory.CardinalPowerReduction

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

omit [V ⊧ₘ* 𝗭𝗙] in
theorem IsTwoColorPairPartition.on_subset {X Y R B : V}
    (h : IsTwoColorPairPartition X R B) (hYX : Y ⊆ X) :
    IsTwoColorPairPartition Y (R ∩ subsetsOfCardinality Y 2) (B ∩ subsetsOfCardinality Y 2) := by
  have hp : subsetsOfCardinality Y 2 ⊆ subsetsOfCardinality X 2 := fun s hs ↦
    mem_subsetsOfCardinality.mpr ⟨subset_trans (mem_subsetsOfCardinality.mp hs).1 hYX,
      (mem_subsetsOfCardinality.mp hs).2⟩
  constructor
  · apply subset_antisymm
    · intro s hs
      exact (mem_union_iff.mp hs).elim (fun hs ↦ (mem_inter_iff.mp hs).2)
        (fun hs ↦ (mem_inter_iff.mp hs).2)
    · intro s hs
      have hh := hp s hs
      rw [← h.1] at hh
      exact (mem_union_iff.mp hh).elim
        (fun hr ↦ mem_union_iff.mpr (Or.inl (mem_inter_iff.mpr ⟨hr,hs⟩)))
        (fun hb ↦ mem_union_iff.mpr (Or.inr (mem_inter_iff.mpr ⟨hb,hs⟩)))
  · apply subset_antisymm _ (empty_subset _)
    intro s hs
    have hh := mem_inter_iff.mp hs
    exact False.elim (not_mem_empty (h.2 ▸ mem_inter_iff.mpr
      ⟨(mem_inter_iff.mp hh.1).1,(mem_inter_iff.mp hh.2).1⟩))

/-- Arbitrarily large first-color blocks with small total forbidden set can
be found outside any prescribed small set at a singular cardinal. -/
theorem exists_large_small_forbidden_pair_block (hAC : HasChoice V) {κ R B A g D β : V}
    (hκ : IsLimitCardinal κ) (hSing : cofinality κ ∈ κ)
    (hPart : IsTwoColorPairPartition κ R B) (hA : A ⊆ κ) (hSize : A ≋ κ)
    (hg : g ∈ (℘ κ) ^ A) (hSmall : ∀ x ∈ A, g ‘ x <# κ)
    (hNoBlue : ¬ ∃ H, H ⊆ κ ∧ H ≋ (ω : V) ∧ subsetsOfCardinality H 2 ⊆ B)
    (hD : D <# κ) (hβ : β ∈ κ) :
    ∃ H, H ⊆ A \ D ∧ β ≤# H ∧ subsetsOfCardinality H 2 ⊆ R ∧ ⋃ˢ (g “ H) <# κ := by
  have hl := isLimitOrdinal_of_isCardinal_of_ω_subset hκ.1 hκ.2.1
  have hc := cofinality_isCardinal_of_isLimitOrdinal hl
  have hωc := omega_subset_of_isLimitOrdinal (cofinality_isLimitOrdinal_of_isLimitOrdinal hl)
  have hmax {a b : V} (ha : a ∈ κ) (hb : b ∈ κ) : a ∪ b ∈ κ := by
    letI := hκ.1.1.of_mem ha
    letI := hκ.1.1.of_mem hb
    rcases IsOrdinal.subset_or_supset (α := a) (β := b) with h | h
    · exact (union_eq_iff_left.mpr h).symm ▸ hb
    · exact (union_eq_iff_right.mpr h).symm ▸ ha
  let γ := cofinality κ ∪ β
  have hγκ : γ ∈ κ := hmax hSing hβ
  have hcγ : cofinality κ ⊆ γ := subset_union_left _ _
  have hβγ : β ⊆ γ := subset_union_right _ _
  have hωγ : (ω : V) ⊆ γ := subset_trans hωc hcγ
  let μ := hartogs γ
  have hμ := hartogs_isCardinal γ
  have hμκ : μ ∈ κ := hκ.hartogs_mem hγκ
  have hγμ : γ ∈ μ := ordinal_mem_hartogs (hκ.1.1.of_mem hγκ)
  have hγμSub : γ ⊆ μ := hμ.1.transitive _ hγμ
  have hωμ : (ω : V) ∈ μ := by
    letI := hκ.1.1.of_mem hγκ
    rcases IsOrdinal.subset_iff.mp hωγ with he | hm
    · exact he.symm ▸ hγμ
    · exact hμ.1.transitive _ hγμ _ hm
  have hcμ : cofinality κ <# μ :=
    ⟨cardLE_of_subset (subset_trans hcγ hγμSub),fun h ↦ hartogs_not_cardLE γ
      (h.trans (cardLE_of_subset hcγ))⟩
  have hRest := hAC.sdiff_cardEQ_of_small hκ.2.1 hSize hD
  have hRestκ : A \ D ⊆ κ := fun x hx ↦ hA x (mem_sdiff_iff.mp hx).1
  have hRel := (hAC.asymmetric_pair_partition_of_regular hμ
    (hAC.hartogs_isRegular_of_omega_subset (subset_trans hωγ hγμSub))
    (subset_trans hωγ hγμSub)).of_cardLE
      ((cardLE_of_subset (hκ.1.1.transitive _ hμκ)).trans hRest.ge)
  have hRed : ∃ X, X ⊆ A \ D ∧ X ≋ μ ∧ subsetsOfCardinality X 2 ⊆ R := by
    rcases hRel _ _ (hPart.on_subset hRestκ) with ⟨X,hX,hXS,hHom⟩ | ⟨X,hX,hXS,hHom⟩
    · exact ⟨X,hX,hXS,fun s hs ↦ (mem_inter_iff.mp (hHom s hs)).1⟩
    · exact False.elim (hNoBlue ⟨X,subset_trans hX hRestκ,hXS,
        fun s hs ↦ (mem_inter_iff.mp (hHom s hs)).1⟩)
  obtain ⟨X,hX,hXS,hHom⟩ := hRed
  have hXA : X ⊆ A := fun x hx ↦ (mem_sdiff_iff.mp (hX x hx)).1
  obtain ⟨Y,hYX,hYS,hYU⟩ := hAC.thin_regular_block_small_union hκ hμ
    (hAC.hartogs_isRegular_of_omega_subset (subset_trans hωγ hγμSub)) hωμ hμκ hcμ
    hXA hXS hg (fun x hx ↦ hSmall x (hXA x hx))
  refine ⟨Y,subset_trans hYX hX,(cardLE_of_subset (subset_trans hβγ hγμSub)).trans hYS.ge,?_,hYU⟩
  intro s hs
  have hh := mem_subsetsOfCardinality.mp hs
  exact hHom s (mem_subsetsOfCardinality.mpr ⟨subset_trans hh.1 hYX,hh.2⟩)

end LO.FirstOrder.SetTheory
