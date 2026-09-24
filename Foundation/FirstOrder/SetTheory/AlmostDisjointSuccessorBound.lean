module

public import Foundation.FirstOrder.SetTheory.AlmostDisjointCompression
public import Foundation.FirstOrder.SetTheory.StationaryUltrafilterOrder
public import Foundation.FirstOrder.SetTheory.SmallPredecessorBound

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- S is fixed for the family; the normal cofinal sequence may vary with f.
For cardinal-valued sequences, Hartogs is precisely the successor cardinal. -/
def HasSuccessorNormalBoundOn (f S μ κ : V) : Prop :=
  ∃ c, IsNormalOrdinalFunction c μ κ ∧ IsCofinal (range c) κ ∧
    ∀ i ∈ S, f ‘ i ∈ hartogs (c ‘ i)

instance HasSuccessorNormalBoundOn.definable : ℒₛₑₜ-relation₄[V] HasSuccessorNormalBoundOn := by
  unfold HasSuccessorNormalBoundOn
  definability

/-- Uniform stationary domains allow successor bounds in the coordinates,
at the price of a successor bound on the cardinality of the family. -/
theorem almostDisjoint_cardLE_successor_of_uniform_stationary_bounds (hAC : HasChoice V)
    {F S κ μ : V} (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ)
    (hμ : IsCardinal μ) (hreg : IsRegular μ) (hωμ : (ω : V) ∈ μ)
    (hs : SmallBasePowers κ μ) (hF : IsAlmostDisjointFamilyOn F μ)
    (hS : IsStationaryInOrdinal S μ) (hb : ∀ f ∈ F, HasSuccessorNormalBoundOn f S μ κ) :
    F ≤# hartogs κ := by
  obtain ⟨U, hU, hClub, hSU, hStat⟩ := exists_stationary_ultrafilter hAC hμ hreg hωμ hS
  have ht : ContainsFinalSegments U μ := fun i hi ↦
    hClub _ (clubFilter_containsFinalSegments hμ hωμ i hi)
  have hOrd (f : V) (hf : f ∈ F) (i : V) (hi : i ∈ S) : IsOrdinal (f ‘ i) := by
    obtain ⟨c, _, _, hc⟩ := hb f hf
    exact (hartogs_isOrdinal _).of_mem (hc i hi)
  let R := sep (F ×ˢ F) (fun p ↦ ordinalComparisonSet (kpair.π₁ p) (kpair.π₂ p) S ∈ U) (by definability)
  have hR (g f : V) : ⟨g, f⟩ₖ ∈ R ↔ g ∈ F ∧ f ∈ F ∧ ordinalComparisonSet g f S ∈ U := by
    simp [R, and_assoc]
  apply hAC.cardLE_hartogs_of_small_predecessors hκ hωκ
  · intro g hg f hf hne
    exact (ordinalComparisonSet_total hU ht hSU (hOrd g hg) (hOrd f hf)
      (hF.2.2 g hg f hf hne)).elim
      (fun h ↦ Or.inl ((hR g f).mpr ⟨hg, hf, h⟩))
      (fun h ↦ Or.inr ((hR f g).mpr ⟨hf, hg, h⟩))
  · intro f hf
    obtain ⟨c, hc, hcof, hbound⟩ := hb f hf
    obtain ⟨E, hE⟩ := exists_coordinate_compressions hAC hκ.1 hS.2.1 (hF.2.1 f hf) hc.2.2.1.1 hbound
    have hEK (i : V) (hi : i ∈ S) : E ‘ i ∈ κ ^ (f ‘ i) ∧ Injective (E ‘ i) :=
      ⟨mem_function_of_mem_function_of_subset (hE i hi).1
        (hκ.1.transitive _ (range_subset_of_mem_function hc.2.2.1.1 _
          (value_mem_range hc.2.2.1.1 (hS.2.1 i hi)))), (hE i hi).2⟩
    let P := predecessorsWithin R F f
    have hPF : P ⊆ F := sep_subset
    have hPad : IsAlmostDisjointFamilyOn P μ :=
      ⟨hF.1, fun g hg ↦ hF.2.1 g (hPF g hg),
        fun g hg h hh hne ↦ hF.2.2 g (hPF g hg) h (hPF h hh) hne⟩
    obtain ⟨q, hq, hinj, hQad, hv⟩ := exists_compressed_family hκ.1
      (isLimitOrdinal_of_isCardinal_of_ω_subset hμ (hμ.1.transitive _ hωμ)) hPad hEK
    have hQ : range q ≤# κ := by
      apply almostDisjoint_cardLE_of_normal_bounds hAC hκ hωκ hμ hreg hωμ hs hQad
      intro a ha
      obtain ⟨g, hga⟩ := mem_range_iff.mp ha
      have hg := (mem_of_mem_functions hq hga).1
      have hcomp := ((hR g f).mp (mem_predecessorsWithin.mp hg).2).2.2
      refine ⟨c, ordinalComparisonSet g f S, hc, hcof, hStat _ hcomp, ?_⟩
      intro i hi
      obtain ⟨hiS, hgfi⟩ := mem_ordinalComparisonSet.mp hi
      rw [← value_eq_of_kpair_mem hq hga, hv g hg, compressedGraph_value (hS.2.1 i hiS)]
      simpa [compressedValue, hiS, hgfi] using
        (range_subset_of_mem_function (hE i hiS).1 _ (value_mem_range (hE i hiS).1 hgfi))
    exact (CardEQ.of_bijective ⟨hq, hinj, rfl⟩).le.trans hQ

theorem almostDisjoint_cardLE_successor_of_cofinality_bounds (hAC : HasChoice V)
    {F S κ : V} (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ)
    (hωcf : (ω : V) ∈ cofinality κ) (hs : SmallBasePowers κ (cofinality κ))
    (hF : IsAlmostDisjointFamilyOn F (cofinality κ))
    (hS : IsStationaryInOrdinal S (cofinality κ))
    (hb : ∀ f ∈ F, HasSuccessorNormalBoundOn f S (cofinality κ) κ) : F ≤# hartogs κ := by
  have hlim := isLimitOrdinal_of_isCardinal_of_ω_subset hκ hωκ
  exact almostDisjoint_cardLE_successor_of_uniform_stationary_bounds hAC hκ hωκ
    (cofinality_isCardinal_of_isLimitOrdinal hlim) (cofinality_isRegular_of_isLimitOrdinal hlim)
    hωcf hs hF hS hb

end LO.FirstOrder.SetTheory
