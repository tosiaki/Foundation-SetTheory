module

public import Foundation.FirstOrder.SetTheory.InclusionDirected
public import Foundation.FirstOrder.SetTheory.BinarySubsetHull

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Chain closure implies closure under nonempty directed unions of size below κ.
Neither regularity nor uncountability of κ is needed: the closure hypothesis
provides the required unions. AC selects upper bounds and well-orders the family. -/
theorem IsClosedInSmallSubsets.sUnion_mem_of_directed (hAC : HasChoice V) {C X κ H : V}
    (hC : IsClosedInSmallSubsets C X κ) (hκ : IsCardinal κ)
    (hH : IsInclusionDirected H) (hHC : H ⊆ C) (hSmall : H <# κ) : ⋃ˢ H ∈ C := by
  let P : V → Prop := fun μ ↦ IsCardinal μ → μ ∈ κ →
    ∀ H, H ≋ μ → IsInclusionDirected H → H ⊆ C → ⋃ˢ H ∈ C
  have hP : ℒₛₑₜ-predicate[V] P := by unfold P; definability
  have hall : ∀ μ : Ordinal V, P μ.val := by
    apply transfinite_induction (P := P) hP
    intro μ ih hμ hμκ H heH hDir hHC
    letI := hμ.1
    have hcases : μ.val ∈ (ω : V) ∨ (ω : V) ⊆ μ.val := by
      rcases IsOrdinal.mem_trichotomy (α := μ.val) (β := (ω : V)) with hm | he | hm
      · exact Or.inl hm
      · exact Or.inr (he.symm ▸ subset_refl (ω : V))
      · exact Or.inr (hμ.1.transitive _ hm)
    rcases hcases with hfin | hωμ
    · exact hHC _ (hDir.sUnion_mem_of_finite ⟨μ.val, hfin, heH⟩)
    by_cases heω : μ.val = (ω : V)
    · obtain ⟨g, hg, hgU⟩ := hDir.exists_omega_chain hAC (heω ▸ heH)
      exact hgU ▸ hC.2 ω (heω ▸ hμκ) (by intro he; exact not_mem_empty (he ▸ zero_mem_ω)) g
        ⟨mem_function_of_mem_function_of_subset hg.1 hHC, hg.2⟩
    have hωμ' : (ω : V) ∈ μ.val := by
      rcases IsOrdinal.subset_iff.mp hωμ with he | hm
      · exact (heω he.symm).elim
      · exact hm
    have hlim := isLimitOrdinal_of_isCardinal_of_ω_subset hμ hωμ
    obtain ⟨e, he⟩ := heH.symm.exists_bijective
    obtain ⟨q, hq, hUpper⟩ := hDir.exists_upper_function hAC
    let K : V → V := fun α ↦ binarySubsetHull q H (image e (succ α))
    have hKd : ℒₛₑₜ-function₁[V] K := by unfold K; definability
    letI := hKd
    have hSeed (α : V) : image e (succ α) ⊆ H := image_subset_of_mem_function he.mem_function
    have hKH (α : V) : K α ⊆ H := binarySubsetHull_subset q H _
    have heK (α : V) (hα : α ∈ μ.val) : e ‘ α ∈ K α := by
      apply subset_binarySubsetHull (hSeed α)
      obtain ⟨b, _, hαb⟩ := exists_of_mem_function he.mem_function α hα
      exact (value_eq_of_kpair_mem he.mem_function hαb).symm ▸
        mem_image_iff.mpr ⟨α, mem_succ_self α, hαb⟩
    have hKdir (α : V) (hα : α ∈ μ.val) : IsInclusionDirected (K α) := by
      refine ⟨⟨e ‘ α, heK α hα⟩, fun a ha b hb ↦ ?_⟩
      exact ⟨q ‘ ⟨a,b⟩ₖ, binarySubsetHull_closed hq a ha b hb,
        hUpper a (hKH α a ha) b (hKH α b hb)⟩
    have hKsmall (α : V) (hα : α ∈ μ.val) : card (K α) ∈ μ.val := by
      have hsα := hlim.succ_mem hα
      have hρ := hAC.card_spec (succ α)
      have hρμ := card_mem_of_mem_of_isCardinal hμ (hμ.1.of_mem hsα) hsα
      letI := hρ.1.1
      let ν := (ω : V) ∪ card (succ α)
      have hν : IsCardinal ν ∧ ν ∈ μ.val ∧ (ω : V) ⊆ ν ∧ card (succ α) ⊆ ν := by
        rcases IsOrdinal.subset_or_supset (α := (ω : V)) (β := card (succ α)) with h | h
        · have heν : ν = card (succ α) := union_eq_iff_left.mpr h
          exact heν.symm ▸ ⟨hρ.1, hρμ, h, subset_refl _⟩
        · have heν : ν = (ω : V) := union_eq_iff_right.mpr h
          exact heν.symm ▸ ⟨isCardinal_ω, hωμ', subset_refl _, h⟩
      have hSeedSize : image e (succ α) ≤# ν :=
        (hAC.image_cardLE_of_subset he.mem_function (hμ.1.transitive _ hsα)).trans
          (hρ.2.ge.trans (cardLE_of_subset hν.2.2.2))
      have hSize := binarySubsetHull_cardLE hAC hq (hSeed α) hν.1 hν.2.2.1 hSeedSize
      have hc := hAC.card_spec (K α)
      have hlt := (cardLT_iff_mem_of_isCardinal hν.1 hμ).mpr hν.2.1
      exact (cardLT_iff_mem_of_isCardinal hc.1 hμ).mp
        ⟨hc.2.le.trans (hSize.trans hlt.1), fun h ↦ hlt.2 (h.trans (hc.2.le.trans hSize))⟩
    have hUC (α : V) (hα : α ∈ μ.val) : ⋃ˢ K α ∈ C := by
      have hc := hAC.card_spec (K α)
      exact ih ⟨card (K α), hc.1.1⟩ (Ordinal.lt_def.mpr (hKsmall α hα)) hc.1
        (hκ.1.transitive μ.val hμκ _ (hKsmall α hα)) (K α) hc.2.symm (hKdir α hα)
        (subset_trans (hKH α) hHC)
    have hKmono {α β : V} (hα : α ∈ μ.val) (hβ : β ∈ μ.val) (hαβ : α ∈ β) : K α ⊆ K β := by
      apply binarySubsetHull_mono
      apply image_mono
      intro z hz
      rcases mem_succ_iff.mp hz with he | hm
      · exact mem_succ_iff.mpr (Or.inr (he.symm ▸ hαβ))
      · exact mem_succ_iff.mpr (Or.inr ((hμ.1.of_mem hβ).transitive α hαβ z hm))
    obtain ⟨u, hu, hug⟩ := graph_exists_mem_function_of_definableFunction μ.val C
      (fun α ↦ ⋃ˢ K α) (by definability) hUC
    have huv (α : V) (hα : α ∈ μ.val) : u ‘ α = ⋃ˢ K α :=
      value_eq_of_kpair_mem hu ((hug α hα _).mpr rfl)
    have hInc : IsSubsetIncreasingFunction u μ.val C := by
      refine ⟨hu, fun α hα β hβ hαβ ↦ ?_⟩
      rw [huv α hα, huv β hβ]
      intro x hx
      obtain ⟨a, ha, hxa⟩ := mem_sUnion_iff.mp hx
      exact mem_sUnion_iff.mpr ⟨a, hKmono hα hβ hαβ a ha, hxa⟩
    have hEq : ⋃ˢ range u = ⋃ˢ H := by
      apply subset_antisymm
      · intro x hx
        obtain ⟨b, hb, hxb⟩ := mem_sUnion_iff.mp hx
        obtain ⟨α, hαb⟩ := mem_range_iff.mp hb
        have hα := (mem_of_mem_functions hu hαb).1
        have he := (value_eq_of_kpair_mem hu hαb).symm.trans (huv α hα)
        obtain ⟨a, ha, hxa⟩ := mem_sUnion_iff.mp (he ▸ hxb)
        exact mem_sUnion_iff.mpr ⟨a, hKH α a ha, hxa⟩
      · intro x hx
        obtain ⟨a, ha, hxa⟩ := mem_sUnion_iff.mp hx
        obtain ⟨α, hαa⟩ := mem_range_iff.mp (he.range_eq.symm ▸ ha)
        have hα := (mem_of_mem_functions he.mem_function hαa).1
        have hxE : x ∈ e ‘ α := (value_eq_of_kpair_mem he.mem_function hαa).symm ▸ hxa
        exact mem_sUnion_iff.mpr ⟨u ‘ α, value_mem_range hu hα,
          (huv α hα).symm ▸ mem_sUnion_iff.mpr ⟨e ‘ α, heK α hα, hxE⟩⟩
    exact hEq ▸ hC.2 μ.val hμκ
      (by intro he; exact not_mem_empty (he ▸ hωμ')) u hInc
  have hc := hAC.card_spec H
  have hcardκ := (cardLT_iff_mem_of_isCardinal hc.1 hκ).mp
    (show card H <# κ from ⟨hc.2.le.trans hSmall.1, fun h ↦ hSmall.2 (h.trans hc.2.le)⟩)
  exact hall ⟨card H, hc.1.1⟩ hc.1 hcardκ H hc.2.symm hH hHC

end LO.FirstOrder.SetTheory
