module

public import Foundation.FirstOrder.SetTheory.BaireImageLocalSeparation
public import Foundation.FirstOrder.SetTheory.CountableCoverSelector

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Valid equal-length pairs of inseparable finite prefixes. -/
noncomputable def inseparablePrefixStates (T f g : V) : V :=
  {p ∈ (denseSequencePrefixParameters : V) ×ˢ (denseSequencePrefixParameters : V);
    kpair.π₁ (kpair.π₁ p) = kpair.π₁ (kpair.π₂ p) ∧
    ¬ BorelSeparated T
      (image f (bairePrefixNeighborhood (kpair.π₂ (kpair.π₁ p)) (kpair.π₁ (kpair.π₁ p))))
      (image g (bairePrefixNeighborhood (kpair.π₂ (kpair.π₂ p)) (kpair.π₁ (kpair.π₂ p))))}

/-- A digit pair is admissible when the two child images remain inseparable. -/
def IsInseparablePrefixExtension (T f g p q : V) : Prop :=
  ¬ BorelSeparated T
    (image f (bairePrefixChild (kpair.π₂ (kpair.π₁ p))
      (kpair.π₁ (kpair.π₁ p)) (kpair.π₁ q)))
    (image g (bairePrefixChild (kpair.π₂ (kpair.π₂ p))
      (kpair.π₁ (kpair.π₂ p)) (kpair.π₂ q)))

/-- One set-function chooses admissible digit pairs for every valid prefix
state. Least natural-number codes, not dependent choice, make it unique. -/
theorem exists_inseparablePrefixSelector (hCC : HasCountableChoice V) {T f g : V}
    (hf : f ∈ (Topology.space T) ^ ((ω : V) ^ (ω : V)))
    (hg : g ∈ (Topology.space T) ^ ((ω : V) ^ (ω : V))) :
    ∃ r ∈ ((ω : V) ×ˢ (ω : V)) ^ (inseparablePrefixStates T f g),
      ∀ p ∈ inseparablePrefixStates T f g,
        IsInseparablePrefixExtension T f g p (r ‘ p) := by
  obtain ⟨e, he, hei⟩ := prod_cardLE_omega_of_cardLE_omega
    (CardLE.refl (ω : V)) (CardLE.refl (ω : V))
  apply exists_leastCodeSelector he hei
    (R := IsInseparablePrefixExtension T f g)
    (by unfold IsInseparablePrefixExtension; definability)
  intro p hp
  obtain ⟨hpPair, hLengths, hNot⟩ := mem_sep_iff.mp hp
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_prod_iff.mp hpPair
  obtain ⟨n, hn, c, hc, rfl⟩ := mem_prod_iff.mp (mem_sep_iff.mp ha).1
  obtain ⟨m, hm, d, hd, rfl⟩ := mem_prod_iff.mp (mem_sep_iff.mp hb).1
  simp only [kpair.π₁_kpair, kpair.π₂_kpair] at hLengths hNot
  subst m
  obtain ⟨k, hk, l, hl, hChild⟩ := exists_inseparable_bairePrefixChildren hCC hf hg hn hNot
  refine ⟨⟨k, l⟩ₖ, kpair_mem_iff.mpr ⟨hk, hl⟩, ?_⟩
  simpa only [IsInseparablePrefixExtension, kpair.π₁_kpair, kpair.π₂_kpair] using hChild

end LO.FirstOrder.SetTheory
