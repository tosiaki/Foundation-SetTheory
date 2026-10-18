module

public import Foundation.FirstOrder.SetTheory.InseparablePrefixSelector
public import Foundation.FirstOrder.SetTheory.BairePrefixAppend
public import Foundation.FirstOrder.SetTheory.BaireCategory

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Advance both prefixes using the selected pair of digits. -/
noncomputable def inseparablePrefixNext (p q : V) : V :=
  ⟨⟨succ (kpair.π₁ (kpair.π₁ p)),
      bairePrefixAppend (kpair.π₂ (kpair.π₁ p)) (kpair.π₁ (kpair.π₁ p)) (kpair.π₁ q)⟩ₖ,
    ⟨succ (kpair.π₁ (kpair.π₂ p)),
      bairePrefixAppend (kpair.π₂ (kpair.π₂ p)) (kpair.π₁ (kpair.π₂ p)) (kpair.π₂ q)⟩ₖ⟩ₖ

instance inseparablePrefixNext.definable : ℒₛₑₜ-function₂[V] inseparablePrefixNext := by
  unfold inseparablePrefixNext
  definability

theorem inseparablePrefixNext_mem {T f g p q : V}
    (hp : p ∈ inseparablePrefixStates T f g) (hq : q ∈ (ω : V) ×ˢ (ω : V))
    (hExt : IsInseparablePrefixExtension T f g p q) :
    inseparablePrefixNext p q ∈ inseparablePrefixStates T f g := by
  obtain ⟨hpPair, hLengths, _⟩ := mem_sep_iff.mp hp
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_prod_iff.mp hpPair
  obtain ⟨n, hn, c, hcPair, rfl⟩ := mem_prod_iff.mp (mem_sep_iff.mp ha).1
  obtain ⟨m, hm, d, hdPair, rfl⟩ := mem_prod_iff.mp (mem_sep_iff.mp hb).1
  have hc : c ∈ (ω : V) ^ n := by
    simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using (mem_sep_iff.mp ha).2
  have hd : d ∈ (ω : V) ^ m := by
    simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using (mem_sep_iff.mp hb).2
  simp only [kpair.π₁_kpair, kpair.π₂_kpair] at hLengths
  subst m
  obtain ⟨k, hk, l, hl, rfl⟩ := mem_prod_iff.mp hq
  simp only [IsInseparablePrefixExtension, kpair.π₁_kpair, kpair.π₂_kpair] at hExt
  have hcNext := bairePrefixAppend_mem hc hk
  have hdNext := bairePrefixAppend_mem hd hl
  have hParam : ∀ e ∈ (ω : V) ^ succ n,
      ⟨succ n, e⟩ₖ ∈ (denseSequencePrefixParameters : V) := by
    intro e he
    apply mem_sep_iff.mpr
    refine ⟨kpair_mem_iff.mpr ⟨ω_succ_closed hn, ?_⟩, ?_⟩
    · apply mem_power_iff.mpr
      intro z hz
      obtain ⟨i, hi, v, hv, rfl⟩ := mem_prod_iff.mp (subset_prod_of_mem_function he z hz)
      exact kpair_mem_iff.mpr ⟨IsOrdinal.ω.transitive _ (ω_succ_closed hn) _ hi, hv⟩
    · simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using he
  unfold inseparablePrefixNext inseparablePrefixStates
  simp only [kpair.π₁_kpair, kpair.π₂_kpair, mem_sep_iff]
  refine ⟨kpair_mem_iff.mpr ⟨hParam _ hcNext, hParam _ hdNext⟩, trivial, ?_⟩
  rwa [bairePrefixNeighborhood_append hc hk, bairePrefixNeighborhood_append hd hl]

/-- Iterate an admissible selector from any inseparable initial state.
The iteration is ordinary recursion in ZF, not dependent choice. -/
theorem exists_inseparablePrefixIteration {T f g r p : V}
    (hp : p ∈ inseparablePrefixStates T f g)
    (hr : r ∈ ((ω : V) ×ˢ (ω : V)) ^ inseparablePrefixStates T f g)
    (hSelect : ∀ s ∈ inseparablePrefixStates T f g,
      IsInseparablePrefixExtension T f g s (r ‘ s)) :
    ∃ b ∈ (inseparablePrefixStates T f g) ^ (ω : V), b ‘ 0 = p ∧
      ∀ n ∈ (ω : V), b ‘ (succ n) = inseparablePrefixNext (b ‘ n) (r ‘ (b ‘ n)) := by
  let H := inseparablePrefixStates T f g
  obtain ⟨j, hj, hGraph⟩ := graph_exists_mem_function_of_definableFunction
    ((ω : V) ×ˢ H) H
    (fun x ↦ inseparablePrefixNext (kpair.π₂ x) (r ‘ (kpair.π₂ x)))
    (by definability) (by
      intro x hx
      obtain ⟨n, hn, s, hs, rfl⟩ := mem_prod_iff.mp hx
      simp only [kpair.π₂_kpair]
      exact inseparablePrefixNext_mem hs
        (range_subset_of_mem_function hr _ (value_mem_range hr hs)) (hSelect s hs))
  have hVal : ∀ n ∈ (ω : V), ∀ s ∈ H,
      j ‘ ⟨n, s⟩ₖ = inseparablePrefixNext s (r ‘ s) := by
    intro n hn s hs
    exact value_eq_of_kpair_mem hj
      ((hGraph _ (kpair_mem_iff.mpr ⟨hn, hs⟩) _).mpr (by simp))
  obtain ⟨b, hb, hb0, hStep⟩ := exists_indexedIteration hp (fun n hn s hs ↦
    range_subset_of_mem_function hj _ (value_mem_range hj (kpair_mem_iff.mpr ⟨hn, hs⟩)))
  refine ⟨b, hb, hb0, ?_⟩
  intro n hn
  exact (hStep n hn).trans (hVal n hn _ (range_subset_of_mem_function hb _ (value_mem_range hb hn)))

end LO.FirstOrder.SetTheory
