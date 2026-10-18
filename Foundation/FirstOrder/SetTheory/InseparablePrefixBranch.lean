module

public import Foundation.FirstOrder.SetTheory.InseparablePrefixIteration
public import Foundation.FirstOrder.SetTheory.BairePrefixAssembly

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Iteration from empty prefixes has the expected length at every stage. -/
theorem inseparablePrefixIteration_lengths {T f g r b : V}
    (hb : b ∈ (inseparablePrefixStates T f g) ^ (ω : V))
    (hb0 : b ‘ 0 = ⟨⟨0, ∅⟩ₖ, ⟨0, ∅⟩ₖ⟩ₖ)
    (hStep : ∀ n ∈ (ω : V), b ‘ (succ n) = inseparablePrefixNext (b ‘ n) (r ‘ (b ‘ n))) :
    ∀ n ∈ (ω : V), kpair.π₁ (kpair.π₁ (b ‘ n)) = n ∧
      kpair.π₁ (kpair.π₂ (b ‘ n)) = n := by
  let P : V → Prop := fun n ↦ kpair.π₁ (kpair.π₁ (b ‘ n)) = n ∧
    kpair.π₁ (kpair.π₂ (b ‘ n)) = n
  have hDef : ℒₛₑₜ-predicate[V] P := by dsimp [P]; definability
  apply naturalNumber_induction (P := P) hDef
  · simp [P, hb0]
  · intro n hn ih
    change _ = succ n ∧ _ = succ n
    rw [hStep n hn]
    simpa only [inseparablePrefixNext, kpair.π₁_kpair, kpair.π₂_kpair] using
      And.intro (congrArg succ ih.1) (congrArg succ ih.2)

/-- A sequence of inseparable states yields two Baire points whose
equal-length prefix images are inseparable at every stage. -/
theorem exists_bairePoints_of_inseparablePrefixIteration {T f g r b : V}
    (hb : b ∈ (inseparablePrefixStates T f g) ^ (ω : V))
    (hr : r ∈ ((ω : V) ×ˢ (ω : V)) ^ inseparablePrefixStates T f g)
    (hb0 : b ‘ 0 = ⟨⟨0, ∅⟩ₖ, ⟨0, ∅⟩ₖ⟩ₖ)
    (hStep : ∀ n ∈ (ω : V), b ‘ (succ n) = inseparablePrefixNext (b ‘ n) (r ‘ (b ‘ n))) :
    ∃ c ∈ (ω : V) ^ (ω : V), ∃ d ∈ (ω : V) ^ (ω : V),
      ∀ n ∈ (ω : V), ¬ BorelSeparated T (image f (bairePrefixNeighborhood c n))
        (image g (bairePrefixNeighborhood d n)) := by
  have hState : ∀ n ∈ (ω : V), b ‘ n ∈ inseparablePrefixStates T f g :=
    fun n hn ↦ range_subset_of_mem_function hb _ (value_mem_range hb hn)
  have hLen := inseparablePrefixIteration_lengths hb hb0 hStep
  have hPrefix : ∀ n ∈ (ω : V),
      kpair.π₂ (kpair.π₁ (b ‘ n)) ∈ (ω : V) ^ n ∧
      kpair.π₂ (kpair.π₂ (b ‘ n)) ∈ (ω : V) ^ n := by
    intro n hn
    obtain ⟨hPair, _, _⟩ := mem_sep_iff.mp (hState n hn)
    obtain ⟨s, hs, t, ht, he⟩ := mem_prod_iff.mp hPair
    have hsFun := (mem_denseSequencePrefixParameters_iff.mp hs).2
    have htFun := (mem_denseSequencePrefixParameters_iff.mp ht).2
    have hLengths := hLen n hn
    rw [he] at hLengths ⊢
    simp only [kpair.π₁_kpair, kpair.π₂_kpair] at hLengths ⊢
    rw [hLengths.1] at hsFun
    rw [hLengths.2] at htFun
    exact ⟨hsFun, htFun⟩
  obtain ⟨a, ha, hAGraph⟩ := graph_exists_mem_function_of_definableFunction
    (ω : V) (℘ ((ω : V) ×ˢ (ω : V)))
    (fun n ↦ kpair.π₂ (kpair.π₁ (b ‘ n))) (by definability) (by
      intro n hn
      apply mem_power_iff.mpr
      intro z hz
      obtain ⟨i, hi, v, hv, rfl⟩ := mem_prod_iff.mp (subset_prod_of_mem_function (hPrefix n hn).1 z hz)
      exact kpair_mem_iff.mpr ⟨IsOrdinal.ω.transitive _ hn _ hi, hv⟩)
  obtain ⟨e, he, hEGraph⟩ := graph_exists_mem_function_of_definableFunction
    (ω : V) (℘ ((ω : V) ×ˢ (ω : V)))
    (fun n ↦ kpair.π₂ (kpair.π₂ (b ‘ n))) (by definability) (by
      intro n hn
      apply mem_power_iff.mpr
      intro z hz
      obtain ⟨i, hi, v, hv, rfl⟩ := mem_prod_iff.mp (subset_prod_of_mem_function (hPrefix n hn).2 z hz)
      exact kpair_mem_iff.mpr ⟨IsOrdinal.ω.transitive _ hn _ hi, hv⟩)
  have hA : ∀ n ∈ (ω : V), a ‘ n = kpair.π₂ (kpair.π₁ (b ‘ n)) :=
    fun n hn ↦ value_eq_of_kpair_mem ha ((hAGraph n hn _).mpr rfl)
  have hE : ∀ n ∈ (ω : V), e ‘ n = kpair.π₂ (kpair.π₂ (b ‘ n)) :=
    fun n hn ↦ value_eq_of_kpair_mem he ((hEGraph n hn _).mpr rfl)
  have hDigits : ∀ n ∈ (ω : V),
      kpair.π₁ (r ‘ (b ‘ n)) ∈ (ω : V) ∧ kpair.π₂ (r ‘ (b ‘ n)) ∈ (ω : V) := by
    intro n hn
    obtain ⟨k, hk, l, hl, heq⟩ := mem_prod_iff.mp
      (range_subset_of_mem_function hr _ (value_mem_range hr (hState n hn)))
    simpa only [heq, kpair.π₁_kpair, kpair.π₂_kpair] using And.intro hk hl
  obtain ⟨c, hc, hC⟩ := exists_bairePoint_of_prefixes
    (fun n hn ↦ by rw [hA n hn]; exact (hPrefix n hn).1) (by
      intro n hn
      refine ⟨kpair.π₁ (r ‘ (b ‘ n)), (hDigits n hn).1, ?_⟩
      rw [hA _ (ω_succ_closed hn), hA n hn, hStep n hn]
      simp only [inseparablePrefixNext, kpair.π₁_kpair, kpair.π₂_kpair, (hLen n hn).1])
  obtain ⟨d, hd, hD⟩ := exists_bairePoint_of_prefixes
    (fun n hn ↦ by rw [hE n hn]; exact (hPrefix n hn).2) (by
      intro n hn
      refine ⟨kpair.π₂ (r ‘ (b ‘ n)), (hDigits n hn).2, ?_⟩
      rw [hE _ (ω_succ_closed hn), hE n hn, hStep n hn]
      simp only [inseparablePrefixNext, kpair.π₁_kpair, kpair.π₂_kpair, (hLen n hn).2])
  refine ⟨c, hc, d, hd, ?_⟩
  intro n hn
  have hNot := (mem_sep_iff.mp (hState n hn)).2.2
  rw [(hLen n hn).1, (hLen n hn).2, ← hA n hn, ← hE n hn] at hNot
  rwa [bairePrefixNeighborhood_eq_of_values (hC n hn),
    bairePrefixNeighborhood_eq_of_values (hD n hn)]

end LO.FirstOrder.SetTheory
