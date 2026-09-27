module

public import Foundation.FirstOrder.SetTheory.RationalSequenceUnions
public import Foundation.FirstOrder.SetTheory.FiniteSubsetCapture

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- The limit-stage extension engine. An enumeration of the target ordinal
drives bounded extensions; no increasing choice of that enumeration is needed. -/
theorem exists_bounded_rational_limit_extension (hAC : HasChoice V)
    {H α e f r q : V} (hα : IsOrdinal α)
    (he : e ∈ α ^ (ω : V)) (heRange : range e = α)
    (hseq : ∀ g ∈ H, IsIncreasingRationalSequence g (domain g))
    (hdom : ∀ g ∈ H, domain g ⊆ α)
    (hrestrict : ∀ g ∈ H, ∀ β ∈ domain g, (g ↾ β) ∈ H)
    (hext : ∀ g ∈ H, HasRationalHeadroom g r → ∀ i ∈ α,
      ∃ h ∈ H, g ⊆ h ∧ i ∈ domain h ∧ HasRationalHeadroom h r)
    (hf : f ∈ H) (hfr : HasRationalHeadroom f r) (hrq : rationalLT r q) :
    ∃ u, IsIncreasingRationalSequence u α ∧ f ⊆ u ∧
      HasRationalHeadroom u q ∧ ∀ β ∈ α, (u ↾ β) ∈ H := by
  let B := {g ∈ H; HasRationalHeadroom g r}
  have hfB : f ∈ B := mem_sep_iff.mpr ⟨hf, hfr⟩
  have hev n (hn : n ∈ (ω : V)) : e ‘ n ∈ α :=
    range_subset_of_mem_function he _ (value_mem_range he hn)
  obtain ⟨t, ht, hts⟩ := hAC.select_definable_relation ((ω : V) ×ˢ B) B
    (fun p h ↦ kpair.π₂ p ⊆ h ∧ e ‘ (kpair.π₁ p) ∈ domain h)
    (by definability) (by
      intro p hp
      obtain ⟨n, hn, g, hg, rfl⟩ := mem_prod_iff.mp hp
      obtain ⟨hgH, hgr⟩ := mem_sep_iff.mp hg
      obtain ⟨h, hh, hgh, hih, hhr⟩ := hext g hgH hgr _ (hev n hn)
      exact ⟨h, mem_sep_iff.mpr ⟨hh, hhr⟩, by
        simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using And.intro hgh hih⟩)
  let F : V → V := fun p ↦ ⟨succ (kpair.π₁ p), t ‘ p⟩ₖ
  have hFd : ℒₛₑₜ-function₁[V] F := by unfold F; definability
  have hF p (hp : p ∈ (ω : V) ×ˢ B) : F p ∈ (ω : V) ×ˢ B := by
    obtain ⟨n, hn, g, hg, rfl⟩ := mem_prod_iff.mp hp
    exact kpair_mem_iff.mpr ⟨by simpa [F] using ω_succ_closed hn,
      range_subset_of_mem_function ht _ (value_mem_range ht (kpair_mem_iff.mpr ⟨hn, hg⟩))⟩
  obtain ⟨s, hs, hs0, hss⟩ := exists_bounded_omega_iteration F hFd
    (kpair_mem_iff.mpr ⟨zero_mem_ω, hfB⟩) hF
  have hsv n (hn : n ∈ (ω : V)) : s ‘ n ∈ (ω : V) ×ˢ B :=
    range_subset_of_mem_function hs _ (value_mem_range hs hn)
  have hFirst : ∀ n ∈ (ω : V), kpair.π₁ (s ‘ n) = n := by
    apply naturalNumber_induction (P := fun n ↦ kpair.π₁ (s ‘ n) = n) (by definability)
    · rw [hs0, kpair.π₁_kpair]
    · intro n hn ih
      rw [hss n hn]
      simpa only [F, kpair.π₁_kpair, ih]
  have hSecond n (hn : n ∈ (ω : V)) : kpair.π₂ (s ‘ n) ∈ B := by
    obtain ⟨i, _, g, hg, hh⟩ := mem_prod_iff.mp (hsv n hn)
    simpa only [hh, kpair.π₂_kpair] using hg
  obtain ⟨g, hg, hgg⟩ := graph_exists_mem_function_of_definableFunction (ω : V) B
    (fun n ↦ kpair.π₂ (s ‘ n)) (by definability) hSecond
  have hgv n (hn : n ∈ (ω : V)) : g ‘ n = kpair.π₂ (s ‘ n) :=
    value_eq_of_kpair_mem hg ((hgg n hn _).mpr rfl)
  have hStep n (hn : n ∈ (ω : V)) :
      g ‘ n ⊆ g ‘ (succ n) ∧ e ‘ n ∈ domain (g ‘ (succ n)) := by
    have hh := hts _ (hsv n hn)
    rw [← hgv n hn, hFirst n hn] at hh
    have hv : g ‘ (succ n) = t ‘ (s ‘ n) := by
      rw [hgv _ (ω_succ_closed hn), hss n hn]
      simp only [F, kpair.π₂_kpair]
    rwa [hv]
  have hInc := subsetIncreasing_omega_of_successor hg (fun n hn ↦ (hStep n hn).1)
  have hDirected := hInc.range_directed IsOrdinal.ω
    (ne_empty_iff_isNonempty.mpr ⟨0, zero_mem_ω⟩)
  have hInH a (ha : a ∈ range g) : a ∈ H :=
    (mem_sep_iff.mp (range_subset_of_mem_function hg a ha)).1
  have hCoverage : ∀ i, i ∈ α ↔ ∃ a ∈ range g, i ∈ domain a := by
    intro i
    constructor
    · intro hi
      obtain ⟨n, hni⟩ := mem_range_iff.mp (heRange.symm ▸ hi)
      have hn := (mem_of_mem_functions he hni).1
      refine ⟨g ‘ (succ n), value_mem_range hg (ω_succ_closed hn), ?_⟩
      simpa only [value_eq_of_kpair_mem he hni] using (hStep n hn).2
    · rintro ⟨a, ha, hi⟩
      exact hdom a (hInH a ha) i hi
  have hu := increasingRationalSequence_sUnion hα
    (fun a ha ↦ hseq a (hInH a ha)) hDirected.2 hCoverage
  refine ⟨⋃ˢ range g, hu, ?_, ?_, ?_⟩
  · have h0 : g ‘ 0 = f := by rw [hgv _ zero_mem_ω, hs0, kpair.π₂_kpair]
    exact subset_sUnion_of_mem (h0 ▸ value_mem_range hg zero_mem_ω)
  · exact rationalHeadroom_sUnion hrq (fun a ha ↦
      (mem_sep_iff.mp (range_subset_of_mem_function hg a ha)).2.upperBound)
  · intro β hβ
    obtain ⟨a, ha, hβa⟩ := (hCoverage β).mp hβ
    have hEq := increasingRationalSequence_sUnion_restrict hu ha (hseq a (hInH a ha))
    have hsub : β ⊆ domain a := (hseq a (hInH a ha)).1.transitive _ hβa
    have hEq' := congrArg (fun v : V ↦ v ↾ β) hEq
    dsimp only at hEq'
    rw [restrict_restrict_of_subset hsub] at hEq'
    rw [hEq']
    exact hrestrict a (hInH a ha) β hβa

end LO.FirstOrder.SetTheory
