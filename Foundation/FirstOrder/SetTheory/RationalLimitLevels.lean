module

public import Foundation.FirstOrder.SetTheory.RationalLimitExtension
public import Foundation.FirstOrder.SetTheory.SingularPowerPlateau

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Choose one coherent limit node for each earlier node and rational bound.
The hypotheses describe the union of the already constructed levels. -/
theorem exists_countable_rational_limit_level (hAC : HasChoice V)
    {H α e : V} (hα : IsOrdinal α)
    (he : e ∈ α ^ (ω : V)) (heRange : range e = α)
    (hCount : H ≤# (ω : V))
    (hseq : ∀ g ∈ H, IsIncreasingRationalSequence g (domain g))
    (hdom : ∀ g ∈ H, domain g ⊆ α)
    (hrestrict : ∀ g ∈ H, ∀ β ∈ domain g, (g ↾ β) ∈ H)
    (hext : ∀ g ∈ H, ∀ q, HasRationalHeadroom g q → ∀ i ∈ α,
      ∃ h ∈ H, g ⊆ h ∧ i ∈ domain h ∧ HasRationalHeadroom h q) :
    ∃ A, A ≤# (ω : V) ∧
      (∀ u ∈ A, IsIncreasingRationalSequence u α ∧ (∃ q, HasRationalHeadroom u q) ∧
        ∀ β ∈ α, (u ↾ β) ∈ H) ∧
      ∀ f ∈ H, ∀ q, HasRationalHeadroom f q →
        ∃ u ∈ A, f ⊆ u ∧ HasRationalHeadroom u q := by
  let D := {p ∈ H ×ˢ (rationals : V);
    HasRationalHeadroom (kpair.π₁ p) (kpair.π₂ p)}
  let P : V → V → Prop := fun p u ↦
    IsIncreasingRationalSequence u α ∧ kpair.π₁ p ⊆ u ∧
      HasRationalHeadroom u (kpair.π₂ p) ∧ ∀ β ∈ α, (u ↾ β) ∈ H
  have hPd : ℒₛₑₜ-relation[V] P := by unfold P; definability
  have hTotal : ∀ p ∈ D, ∃ u ∈ (rationals : V) ^ α, P p u := by
    intro p hp
    obtain ⟨hpProd, hpHead⟩ := mem_sep_iff.mp hp
    obtain ⟨f, hf, q, hq, rfl⟩ := mem_prod_iff.mp hpProd
    simp only [kpair.π₁_kpair, kpair.π₂_kpair] at hpHead
    obtain ⟨_, s, hs, hsq⟩ := hpHead
    obtain ⟨r, hr, hsr, hrq⟩ := exists_rational_between hsq
    have hfr : HasRationalHeadroom f r := ⟨hr, s, hs, hsr⟩
    obtain ⟨u, hu, hfu, huq, hres⟩ := exists_bounded_rational_limit_extension hAC
      hα he heRange hseq hdom hrestrict
      (fun g hg hgr i hi ↦ hext g hg r hgr i hi) hf hfr hrq
    exact ⟨u, hu.2.1, by
      simpa only [P, kpair.π₁_kpair, kpair.π₂_kpair] using And.intro hu ⟨hfu, huq, hres⟩⟩
  obtain ⟨t, ht, hts⟩ := hAC.select_definable_relation D ((rationals : V) ^ α) P hPd hTotal
  have hD : D ≤# (ω : V) :=
    (cardLE_of_subset (fun p hp ↦ (mem_sep_iff.mp hp).1)).trans
      ((CardLE.prod hCount rationals_cardEQ_omega.le).trans
        (prod_cardEQ_self_of_isCardinal_of_ω_subset (isCardinal_ω (V := V))
          (fun x hx ↦ hx)).le)
  refine ⟨range t, range_cardLE_omega_of_mem_function_of_cardLE_omega hD ht, ?_, ?_⟩
  · intro u hu
    obtain ⟨p, hpu⟩ := mem_range_iff.mp hu
    have hp := (mem_of_mem_functions ht hpu).1
    have hs := hts p hp
    rw [value_eq_of_kpair_mem ht hpu] at hs
    exact ⟨hs.1, ⟨kpair.π₂ p, hs.2.2.1⟩, hs.2.2.2⟩
  · intro f hf q hq
    have hp : ⟨f,q⟩ₖ ∈ D := mem_sep_iff.mpr
      ⟨kpair_mem_iff.mpr ⟨hf, hq.1⟩, by simpa only [kpair.π₁_kpair, kpair.π₂_kpair]⟩
    refine ⟨t ‘ ⟨f,q⟩ₖ, value_mem_range ht hp, ?_⟩
    have hs := hts _ hp
    exact ⟨by simpa only [kpair.π₁_kpair] using hs.2.1,
      by simpa only [kpair.π₂_kpair] using hs.2.2.1⟩

/-- A countable nonzero limit ordinal supplies the enumeration required by
the extension engine. -/
theorem exists_countable_rational_limit_level_of_countable (hAC : HasChoice V)
    {H α : V} (hα : IsLimitOrdinal α) (hαCount : α ≤# (ω : V))
    (hCount : H ≤# (ω : V))
    (hseq : ∀ g ∈ H, IsIncreasingRationalSequence g (domain g))
    (hdom : ∀ g ∈ H, domain g ⊆ α)
    (hrestrict : ∀ g ∈ H, ∀ β ∈ domain g, (g ↾ β) ∈ H)
    (hext : ∀ g ∈ H, ∀ q, HasRationalHeadroom g q → ∀ i ∈ α,
      ∃ h ∈ H, g ⊆ h ∧ i ∈ domain h ∧ HasRationalHeadroom h q) :
    ∃ A, A ≤# (ω : V) ∧
      (∀ u ∈ A, IsIncreasingRationalSequence u α ∧ (∃ q, HasRationalHeadroom u q) ∧
        ∀ β ∈ α, (u ↾ β) ∈ H) ∧
      ∀ f ∈ H, ∀ q, HasRationalHeadroom f q →
        ∃ u ∈ A, f ⊆ u ∧ HasRationalHeadroom u q := by
  have hc : (ω : V) ≋ α :=
    ⟨cardLE_of_subset (omega_subset_of_isLimitOrdinal hα), hαCount⟩
  obtain ⟨e, he⟩ := hc.exists_bijective
  exact exists_countable_rational_limit_level hAC hα.1 he.mem_function he.range_eq
    hCount hseq hdom hrestrict hext

end LO.FirstOrder.SetTheory
