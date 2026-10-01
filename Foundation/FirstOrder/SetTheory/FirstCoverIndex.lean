module

public import Foundation.FirstOrder.SetTheory.UltrafilterPushforward
public import Foundation.FirstOrder.SetTheory.Konig

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Least-index disjointization of an ordinal-indexed cover. -/
theorem exists_first_cover_index {ν e B : V} (hν : IsOrdinal ν) (he : e ∈ B ^ ν) :
    ∃ f ∈ ν ^ (⋃ˢ (range e)),
      ∀ i ∈ ν, filterPreimage f (⋃ˢ (range e)) {i} ⊆ e ‘ i := by
  let A := ⋃ˢ (range e)
  let R : V → V → Prop := fun x i ↦ i ∈ ν ∧ x ∈ e ‘ i ∧ ∀ j ∈ i, x ∉ e ‘ j
  have hR : ℒₛₑₜ-relation[V] R := by dsimp [R]; definability
  have hfun : ∀ x ∈ A, ∃! i, R x i := by
    intro x hx
    obtain ⟨C, hC, hxC⟩ := mem_sUnion_iff.mp hx
    obtain ⟨k, hkC⟩ := mem_range_iff.mp hC
    have hk := (mem_of_mem_functions he hkC).1
    have hxk := (value_eq_of_kpair_mem he hkC).symm ▸ hxC
    obtain ⟨i, hiOrd, ⟨hi, hxi⟩, hleast⟩ := exists_least_ordinal_of_exists
      (fun i ↦ i ∈ ν ∧ x ∈ e ‘ i) (by definability)
      ⟨k, hν.of_mem hk, hk, hxk⟩
    have hprev : ∀ j ∈ i, x ∉ e ‘ j := by
      intro j hji hxj
      have hj := hν.transitive _ hi _ hji
      exact mem_irrefl j (hleast j (hν.of_mem hj) ⟨hj, hxj⟩ j hji)
    refine ⟨i, ⟨hi, hxi, hprev⟩, ?_⟩
    intro j hj
    letI := hiOrd
    letI := hν.of_mem hj.1
    rcases IsOrdinal.mem_trichotomy (α := i) (β := j) with hij | hij | hji
    · exact (hj.2.2 i hij hxi).elim
    · exact hij.symm
    · exact (hprev j hji hj.2.1).elim
  let f : V := {p ∈ A ×ˢ ν; R (kpair.π₁ p) (kpair.π₂ p)}
  have hpair (x i : V) : ⟨x, i⟩ₖ ∈ f ↔ x ∈ A ∧ R x i := by
    simp only [f, mem_sep_iff, kpair_mem_iff, kpair.π₁_kpair, kpair.π₂_kpair]
    exact ⟨fun hh ↦ ⟨hh.1.1, hh.2⟩, fun hh ↦ ⟨⟨hh.1, hh.2.1⟩, hh.2⟩⟩
  have hf : f ∈ ν ^ A := by
    apply mem_function.intro
    · intro p hp; exact (mem_sep_iff.mp hp).1
    · intro x hx
      obtain ⟨i, hi, hu⟩ := hfun x hx
      exact ⟨i, (hpair x i).mpr ⟨hx, hi⟩, fun j hj ↦ hu j ((hpair x j).mp hj).2⟩
  refine ⟨f, hf, ?_⟩
  intro i hi x hx
  obtain ⟨hxA, hval⟩ := mem_filterPreimage.mp hx
  obtain ⟨j, _, hxj⟩ := exists_of_mem_function hf x hxA
  have hji := (value_eq_of_kpair_mem hf hxj).symm.trans (mem_singleton_iff.mp hval)
  exact hji ▸ ((hpair x j).mp hxj).2.2.1

/-- A family smaller than a cardinal has a cardinal-sized enumeration below it,
without AC: the given injection already makes the family well-orderable. -/
theorem exists_smaller_cardinal_enumeration {H κ : V} (hκ : IsCardinal κ) (hsmall : H <# κ) :
    ∃ ν ∈ κ, IsCardinal ν ∧ ∃ e, Bijective e ν H := by
  obtain ⟨S, hS⟩ := isWellOrderable_of_cardLE_ordinal hκ.1 hsmall.1
  obtain ⟨ν, hν, hνH⟩ := exists_isCardinal_cardEQ_of_wellOrderOn hS
  have hνκ : ν ∈ κ := (cardLT_iff_mem_of_isCardinal hν hκ).mp
    ⟨hνH.le.trans hsmall.1, fun hh ↦ hsmall.2 (hh.trans hνH.le)⟩
  exact ⟨ν, hνκ, hν, hνH.exists_bijective⟩

end LO.FirstOrder.SetTheory
