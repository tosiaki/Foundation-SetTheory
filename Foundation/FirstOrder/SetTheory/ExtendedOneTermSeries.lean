module

public import Foundation.FirstOrder.SetTheory.ExtendedNonnegativeSeries

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A one-term series padded by zeros has exactly that term as its sum,
including when the term is infinity. -/
theorem hasExtendedNonnegativeSum_of_one_term {a x : V}
    (ha : a ∈ (extendedNonnegativeReals : V) ^ (ω : V))
    (hx : x ∈ (extendedNonnegativeReals : V)) (h0 : a ‘ (0 : V) = x)
    (hTail : ∀ n ∈ (ω : V), n ≠ 0 → a ‘ n = realZero) : HasExtendedNonnegativeSum a x := by
  classical
  obtain ⟨p, hp⟩ := exists_extendedNonnegativePartialSumSequence ha
  have hP : ∀ n ∈ (ω : V), p ‘ n = if n = 0 then realZero else x := by
    classical
    let P : V → Prop := fun n ↦ (n = 0 ∧ p ‘ n = realZero) ∨ (n ≠ 0 ∧ p ‘ n = x)
    have hDef : ℒₛₑₜ-predicate[V] P := by dsimp [P]; unfold realZero; definability
    have hAll : ∀ n ∈ (ω : V), P n := by
      apply naturalNumber_induction (P := P) hDef
      · exact Or.inl ⟨rfl, hp.2.2.1⟩
      · intro n hn ih
        apply Or.inr
        refine ⟨?_, ?_⟩
        · intro he
          have hh := mem_succ_self n
          rw [he, zero_def] at hh
          exact not_mem_empty hh
        · rw [hp.2.2.2 n hn]
          rcases ih with ⟨rfl, hpn⟩ | ⟨hn0, hpn⟩
          · rw [hpn, h0, extendedNonnegativeRealAdd_comm zero_mem_extendedNonnegativeReals hx,
              extendedNonnegativeRealAdd_zero_right hx]
          · rw [hpn, hTail n hn hn0, extendedNonnegativeRealAdd_zero_right hx]
    intro n hn
    rcases hAll n hn with ⟨hn0, hv⟩ | ⟨hn0, hv⟩
    · rw [if_pos hn0]
      exact hv
    · rw [if_neg hn0]
      exact hv
  have h1 : p ‘ (succ (0 : V)) = x := by
    rw [hp.2.2.2 0 zero_mem_ω, hp.2.2.1, h0,
      extendedNonnegativeRealAdd_comm zero_mem_extendedNonnegativeReals hx,
      extendedNonnegativeRealAdd_zero_right hx]
  refine ⟨p, hp, ⟨⟨hx, ?_⟩, ?_⟩⟩
  · intro v hv
    obtain ⟨n, hnv⟩ := mem_range_iff.mp hv
    have hn := (mem_of_mem_functions hp.2.1 hnv).1
    rw [← value_eq_of_kpair_mem hp.2.1 hnv, hP n hn]
    split_ifs
    · exact zero_extendedNonnegativeRealLE hx
    · exact extendedNonnegativeRealLE_refl hx
  · intro u hu
    exact hu.2 x (h1 ▸ value_mem_range hp.2.1 (ω_succ_closed zero_mem_ω))

end LO.FirstOrder.SetTheory
