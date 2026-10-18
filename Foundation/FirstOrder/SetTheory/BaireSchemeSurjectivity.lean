module

public import Foundation.FirstOrder.SetTheory.BaireSchemeLimit
public import Foundation.FirstOrder.SetTheory.CountableCoverSelector

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Covering children give a branch through any point of the root. Least
natural-number codes determine the branch, so dependent choice is not used. -/
theorem exists_baireSchemeBranch_through {f U H x : V} (hU : U ∈ H) (hxU : x ∈ U)
    (hMem : ∀ n ∈ (ω : V), ∀ W ∈ H, ∀ k ∈ (ω : V), f ‘ ⟨⟨n, W⟩ₖ, k⟩ₖ ∈ H)
    (hCover : ∀ n ∈ (ω : V), ∀ W ∈ H, x ∈ W →
      ∃ k ∈ (ω : V), x ∈ f ‘ ⟨⟨n, W⟩ₖ, k⟩ₖ) :
    ∃ c ∈ (ω : V) ^ (ω : V), ∀ n ∈ (ω : V), x ∈ baireSchemeNode f U c n := by
  let Hx := {W ∈ H; x ∈ W}
  have hUx : U ∈ Hx := mem_sep_iff.mpr ⟨hU, hxU⟩
  obtain ⟨r, hr, hDigits⟩ := exists_leastCodeSelector
    (I := (ω : V) ×ˢ Hx) (identity_mem_function (ω : V)) (identity_injective (ω : V))
    (R := fun p k ↦ x ∈ f ‘ ⟨p, k⟩ₖ) (by definability) (by
      intro p hp
      obtain ⟨n, hn, W, hW, rfl⟩ := mem_prod_iff.mp hp
      obtain ⟨hWH, hxW⟩ := mem_sep_iff.mp hW
      exact hCover n hn W hWH hxW)
  have hNext : ∀ p ∈ (ω : V) ×ˢ Hx, f ‘ ⟨p, r ‘ p⟩ₖ ∈ Hx := by
    intro p hp
    obtain ⟨n, hn, W, hW, rfl⟩ := mem_prod_iff.mp hp
    have hp' := kpair_mem_iff.mpr ⟨hn, hW⟩
    exact mem_sep_iff.mpr ⟨hMem n hn W (mem_sep_iff.mp hW).1 _
      (range_subset_of_mem_function hr _ (value_mem_range hr hp')), hDigits _ hp'⟩
  obtain ⟨j, hj, hjGraph⟩ := graph_exists_mem_function_of_definableFunction
    ((ω : V) ×ˢ Hx) Hx (fun p ↦ f ‘ ⟨p, r ‘ p⟩ₖ) (by definability) hNext
  have hjVal : ∀ n ∈ (ω : V), ∀ W ∈ Hx,
      j ‘ ⟨n, W⟩ₖ = f ‘ ⟨⟨n, W⟩ₖ, r ‘ ⟨n, W⟩ₖ⟩ₖ := by
    intro n hn W hW
    exact value_eq_of_kpair_mem hj ((hjGraph _ (kpair_mem_iff.mpr ⟨hn, hW⟩) _).mpr rfl)
  obtain ⟨b, hb, hb0, hbStep⟩ := exists_indexedIteration hUx
    (fun n hn W hW ↦ range_subset_of_mem_function hj _
      (value_mem_range hj (kpair_mem_iff.mpr ⟨hn, hW⟩)))
  have hbMem : ∀ n ∈ (ω : V), b ‘ n ∈ Hx := fun n hn ↦
    range_subset_of_mem_function hb _ (value_mem_range hb hn)
  obtain ⟨c, hc, hcGraph⟩ := graph_exists_mem_function_of_definableFunction
    (ω : V) (ω : V) (fun n ↦ r ‘ ⟨n, b ‘ n⟩ₖ) (by definability)
    (fun n hn ↦ range_subset_of_mem_function hr _
      (value_mem_range hr (kpair_mem_iff.mpr ⟨hn, hbMem n hn⟩)))
  have hcVal : ∀ n ∈ (ω : V), c ‘ n = r ‘ ⟨n, b ‘ n⟩ₖ :=
    fun n hn ↦ value_eq_of_kpair_mem hc ((hcGraph n hn _).mpr rfl)
  have hEq : ∀ n ∈ (ω : V), baireSchemeNode f U c n = b ‘ n := by
    letI := baireSchemeNode_definable (V := V) f U
    let P : V → Prop := fun n ↦ baireSchemeNode f U c n = b ‘ n
    have hP : ℒₛₑₜ-predicate[V] P := by dsimp [P]; definability
    apply naturalNumber_induction (P := P) hP
    · simpa [P] using hb0.symm
    · intro n hn ih
      change baireSchemeNode f U c (succ n) = b ‘ (succ n)
      rw [baireSchemeNode_succ f U c hn, ih, hcVal n hn, hbStep n hn,
        hjVal n hn _ (hbMem n hn)]
  exact ⟨c, hc, fun n hn ↦ by rw [hEq n hn]; exact (mem_sep_iff.mp (hbMem n hn)).2⟩

end LO.FirstOrder.SetTheory
