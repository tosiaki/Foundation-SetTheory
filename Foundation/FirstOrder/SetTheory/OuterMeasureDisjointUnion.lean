module

public import Foundation.FirstOrder.SetTheory.OuterMeasurePartialUnions
public import Foundation.FirstOrder.SetTheory.RealSupremumAddition

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

theorem IsFiniteOuterMeasureOn.disjointUnion_measurable {μ X f : V}
    (hμ : IsFiniteOuterMeasureOn μ X) (hf : f ∈ (℘ X) ^ (ω : V))
    (hM : ∀ n ∈ (ω : V), IsCaratheodoryMeasurable μ X (f ‘ n))
    (hD : ∀ i ∈ (ω : V), ∀ j ∈ (ω : V), i ≠ j → (f ‘ i) ∩ (f ‘ j) = ∅) :
    IsCaratheodoryMeasurable μ X (⋃ˢ (range f)) := by
  let W := ⋃ˢ (range f)
  have hWX : W ⊆ X := by
    intro x hx
    obtain ⟨C, hC, hxC⟩ := mem_sUnion_iff.mp hx
    exact mem_power_iff.mp (range_subset_of_mem_function hf C hC) x hxC
  apply hμ.measurable_of_split_le hWX
  intro E hE
  let I := μ ‘ (E ∩ W)
  let R := μ ‘ (E \ W)
  have hIR : I ∈ (reals : V) := hμ.value_real (fun x hx ↦ hE x (mem_inter_iff.mp hx).1)
  have hRR : R ∈ (reals : V) := hμ.value_real (fun x hx ↦ hE x (mem_sdiff_iff.mp hx).1)
  have hER := hμ.value_real hE
  have hWR := hμ.value_real hWX
  obtain ⟨p, hp, hVal, hSup⟩ := hμ.partialUnion_mass_supremum hf hM hD
  have hBound : ∀ n ∈ (ω : V),
      realLE (realAdd (realAdd I R) (p ‘ n)) (realAdd (μ ‘ E) (μ ‘ W)) := by
    intro n hn
    let U := subsetSequencePartialUnion X f n
    have hUX : U ⊆ X := fun x hx ↦ (mem_subsetSequencePartialUnion.mp hx).1
    have hUW : U ⊆ W := by
      intro x hx
      obtain ⟨_, i, hi, hxi⟩ := mem_subsetSequencePartialUnion.mp hx
      exact mem_sUnion_iff.mpr ⟨f ‘ i,
        value_mem_range hf (IsOrdinal.ω.transitive n hn i hi), hxi⟩
    let J := μ ‘ (E ∩ U)
    let Q := μ ‘ (W \ U)
    have hJR : J ∈ (reals : V) := hμ.value_real (fun x hx ↦ hE x (mem_inter_iff.mp hx).1)
    have hQR : Q ∈ (reals : V) := hμ.value_real (fun x hx ↦ hWX x (mem_sdiff_iff.mp hx).1)
    have hUR := hμ.value_real hUX
    have hCover : E ∩ W ⊆ (E ∩ U) ∪ (W \ U) := by
      intro x hx
      obtain ⟨hxE, hxW⟩ := mem_inter_iff.mp hx
      classical
      by_cases hxU : x ∈ U
      · exact mem_union_iff.mpr (Or.inl (mem_inter_iff.mpr ⟨hxE, hxU⟩))
      · exact mem_union_iff.mpr (Or.inr (mem_sdiff_iff.mpr ⟨hxW, hxU⟩))
    have hCX : (E ∩ U) ∪ (W \ U) ⊆ X := by
      intro x hx
      rcases mem_union_iff.mp hx with hx | hx
      · exact hE x (mem_inter_iff.mp hx).1
      · exact hWX x (mem_sdiff_iff.mp hx).1
    have hIJ : realLE I (realAdd J Q) := realLE_trans
      (hμ.2.2.1 _ (fun x hx ↦ hE x (mem_inter_iff.mp hx).1) _ hCX hCover)
      (hμ.2.2.2.1 _ (fun x hx ↦ hE x (mem_inter_iff.mp hx).1)
        _ (fun x hx ↦ hWX x (mem_sdiff_iff.mp hx).1))
    have hSplit : realLE (realAdd J R) (μ ‘ E) := hμ.partialUnion_split_bound hM hf hE hn
    have hKR : realLE (realAdd I R) (realAdd (μ ‘ E) Q) := by
      have hh := realLE_add_right hIJ hRR
      rw [realAdd_assoc hJR hQR hRR, realAdd_comm hQR hRR,
        ← realAdd_assoc hJR hRR hQR] at hh
      exact realLE_trans hh (realLE_add_right hSplit hQR)
    have hUn : μ ‘ W = realAdd (μ ‘ U) Q := by
      have hh := (hμ.partialUnion_measurable hM n hn).2 W hWX
      change μ ‘ W = realAdd (μ ‘ (W ∩ U)) Q at hh
      have he : W ∩ U = U := by
        ext x
        constructor
        · exact fun hx ↦ (mem_inter_iff.mp hx).2
        · exact fun hx ↦ mem_inter_iff.mpr ⟨hUW x hx, hx⟩
      rwa [he] at hh
    rw [hVal n hn]
    have hh := realLE_add_right hKR hUR
    rw [realAdd_assoc hER hQR hUR, realAdd_comm hQR hUR, ← hUn] at hh
    exact hh
  have hh := hSup.add_le_of_forall (realAdd_mem_reals hIR hRR)
    (realAdd_mem_reals hER hWR) (by
      intro v hv
      obtain ⟨n, hnv⟩ := mem_range_iff.mp hv
      have hn := (mem_of_mem_functions hp hnv).1
      rw [← value_eq_of_kpair_mem hp hnv,
        realAdd_comm (range_subset_of_mem_function hp _ (value_mem_range hp hn))
          (realAdd_mem_reals hIR hRR)]
      exact hBound n hn)
  rw [realAdd_comm hWR (realAdd_mem_reals hIR hRR)] at hh
  exact realLE_of_add_right_le (realAdd_mem_reals hIR hRR) hER hWR hh

end LO.FirstOrder.SetTheory
