module

public import Foundation.FirstOrder.SetTheory.BooleanStableSaturation
public import Foundation.FirstOrder.SetTheory.Zorn

@[expose] public section

namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- All antichains drawn from E, including the empty antichain. -/
noncomputable def booleanAntichainsWithin (E B m z : V) : V :=
  sep (℘ E) (fun H ↦ IsBooleanAntichainOn H B m z) (by definability)

@[simp] theorem mem_booleanAntichainsWithin {E B m z H : V} :
    H ∈ booleanAntichainsWithin E B m z ↔ H ⊆ E ∧ IsBooleanAntichainOn H B m z := by
  simp only [booleanAntichainsWithin, mem_sep_iff, mem_power_iff]

theorem IsBooleanAntichainOn.sUnion_of_chain {K B m z : V}
    (hK : ∀ H ∈ K, IsBooleanAntichainOn H B m z)
    (hChain : ∀ H ∈ K, ∀ G ∈ K, H ⊆ G ∨ G ⊆ H) :
    IsBooleanAntichainOn (⋃ˢ K) B m z := by
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨H, hH, haH⟩ := mem_sUnion_iff.mp ha
    exact (hK H hH).1 a haH
  · intro hz
    obtain ⟨H, hH, hzH⟩ := mem_sUnion_iff.mp hz
    exact (hK H hH).2.1 hzH
  · intro a ha b hb hab
    obtain ⟨H, hH, haH⟩ := mem_sUnion_iff.mp ha
    obtain ⟨G, hG, hbG⟩ := mem_sUnion_iff.mp hb
    rcases hChain H hH G hG with hHG | hGH
    · exact (hK G hG).2.2 a (hHG a haH) b hbG hab
    · exact (hK H hH).2.2 a haH b (hGH b hbG) hab

/-- A partition detects every nonzero element. This is the basic witness
used when comparing two partitions by their nonzero pairwise meets. -/
theorem IsBooleanAlgebraOn.partition_meets_nonzero {H B j m c z o b : V}
    (h : IsBooleanAlgebraOn B j m c z o) (hH : IsBooleanPartitionOf H B m c z o)
    (hb : b ∈ B) (hbz : b ≠ z) : ∃ a ∈ H, m ‘ ⟨a, b⟩ₖ ≠ z := by
  by_contra hn
  apply hbz
  apply (h.maximalAntichain_iff_no_disjoint hH.1).mp
    (h.maximalAntichain_iff_partition_one.mpr hH) b hb
  intro a ha
  by_contra hne
  exact hn ⟨a, ha, hne⟩

/-- Zorn yields a maximal antichain inside any dense collection of
nonzero elements. The ambient algebra need not be complete. -/
theorem IsBooleanAlgebraOn.exists_partition_subset_dense [V ⊧ₘ* 𝗭𝗙]
    {B j m c z o E : V} (h : IsBooleanAlgebraOn B j m c z o)
    (hAC : HasChoice V) (hE : E ⊆ B) (hzE : z ∉ E)
    (hDense : ∀ b ∈ B, b ≠ z → ∃ a ∈ E, ⟨a, b⟩ₖ ∈ booleanOrder B m c z) :
    ∃ H : V, IsBooleanPartitionOf H B m c z o ∧ H ⊆ E := by
  let P := booleanAntichainsWithin E B m z
  obtain ⟨H, hHP, hMax⟩ := hAC.hasZorn P (inclusionOrder P)
    (inclusionOrder_isPartialOrderOn P) (by
      intro K hK
      have hEach : ∀ A ∈ K, IsBooleanAntichainOn A B m z :=
        fun A hA ↦ (mem_booleanAntichainsWithin.mp (hK.1 A hA)).2
      have hChain : ∀ A ∈ K, ∀ D ∈ K, A ⊆ D ∨ D ⊆ A := by
        intro A hA D hD
        exact (hK.2 A hA D hD).elim
          (fun hh ↦ Or.inl (mem_inclusionOrder.mp hh).2.2)
          (fun hh ↦ Or.inr (mem_inclusionOrder.mp hh).2.2)
      have hUE : ⋃ˢ K ⊆ E := by
        intro a ha
        obtain ⟨A, hA, haA⟩ := mem_sUnion_iff.mp ha
        exact (mem_booleanAntichainsWithin.mp (hK.1 A hA)).1 a haA
      have hUP : ⋃ˢ K ∈ P := mem_booleanAntichainsWithin.mpr
        ⟨hUE, IsBooleanAntichainOn.sUnion_of_chain hEach hChain⟩
      exact ⟨⋃ˢ K, hUP, fun A hA ↦ mem_inclusionOrder.mpr
        ⟨hK.1 A hA, hUP, subset_sUnion_of_mem hA⟩⟩)
  obtain ⟨hHE, hH⟩ := mem_booleanAntichainsWithin.mp hHP
  refine ⟨H, h.maximalAntichain_iff_partition_one.mp
    ((h.maximalAntichain_iff_no_disjoint hH).mpr ?_), hHE⟩
  intro b hb hDis
  by_contra hbz
  obtain ⟨a, haE, hab⟩ := hDense b hb hbz
  have ha := hE a haE
  have haz : a ≠ z := fun he ↦ hzE (he ▸ haE)
  have hDisA : ∀ x ∈ H, m ‘ ⟨x, a⟩ₖ = z := by
    intro x hx
    letI := h.carrierAlgebra
    let xx : {v : V // v ∈ B} := ⟨x, hH.1 x hx⟩
    let aa : {v : V // v ∈ B} := ⟨a, ha⟩
    let bb : {v : V // v ∈ B} := ⟨b, hb⟩
    have he : xx ⊓ bb = ⊥ := Subtype.ext (hDis x hx)
    have hm : xx ⊓ aa = ⊥ := le_antisymm
      (he ▸ inf_le_inf_left xx (show aa ≤ bb from hab)) bot_le
    exact congrArg Subtype.val hm
  have hIns : insert a H ∈ P := mem_booleanAntichainsWithin.mpr ⟨by
    intro x hx
    rcases mem_insert.mp hx with rfl | hxH
    · exact haE
    · exact hHE x hxH,
    h.antichain_insert hH ha haz hDisA⟩
  have he := hMax (insert a H) hIns (mem_inclusionOrder.mpr
    ⟨hHP, hIns, fun x hx ↦ mem_insert.mpr (Or.inr hx)⟩)
  have haH : a ∈ H := he ▸ mem_insert.mpr (Or.inl rfl)
  exact haz ((h.meet_self ha).symm.trans (hDisA a haH))

variable [V ⊧ₘ* 𝗭𝗙]

noncomputable def booleanStableElements (B m c z : V) : V :=
  sep B (fun p ↦ IsSaturationStableBooleanElement B m c z p) (by definability)

@[simp] theorem mem_booleanStableElements {B m c z p : V} :
    p ∈ booleanStableElements B m c z ↔ IsSaturationStableBooleanElement B m c z p := by
  simp only [booleanStableElements, mem_sep_iff]
  exact ⟨And.right, fun h ↦ ⟨h.1, h⟩⟩

/-- A partition into stable elements, with choice isolated in the Zorn
step. Density of stable elements itself was proved in ZF. -/
theorem IsCompleteBooleanAlgebraOn.exists_partition_stable
    {B j m c z o : V} (h : IsCompleteBooleanAlgebraOn B j m c z o)
    (hAC : HasChoice V) :
    ∃ H : V, IsBooleanPartitionOf H B m c z o ∧
      ∀ p ∈ H, IsSaturationStableBooleanElement B m c z p := by
  obtain ⟨H, hH, hHE⟩ := h.1.exists_partition_subset_dense hAC
    (E := booleanStableElements B m c z)
    (fun p hp ↦ (mem_booleanStableElements.mp hp).1)
    (fun hz ↦ (mem_booleanStableElements.mp hz).2.1 rfl) (by
      intro b hb hbz
      obtain ⟨a, ha, hStable⟩ := h.exists_stable_below hb hbz
      exact ⟨a, mem_booleanStableElements.mpr hStable,
        ((h.1.mem_interval_iff_le hb).mp ha).2⟩)
  exact ⟨H, hH, fun p hp ↦ mem_booleanStableElements.mp (hHE p hp)⟩

end LO.FirstOrder.SetTheory
