module

public import Foundation.FirstOrder.SetTheory.Topology
public import Foundation.FirstOrder.SetTheory.PowerBelowCofinality
public import Foundation.FirstOrder.SetTheory.FiniteSetInduction

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Length-tagged finite initial segments, in the countable carrier of finite
natural-number sequences. Binary branches form a subfamily of these branches. -/
noncomputable def prefixBranch (f : V) : V :=
  {p ∈ (denseSequencePrefixParameters : V); ∃ n ∈ (ω : V), p = ⟨n, f ↾ n⟩ₖ}

theorem prefixBranch_subset (f : V) : prefixBranch f ⊆ (denseSequencePrefixParameters : V) := sep_subset

theorem prefixBranch_node {f n : V} (hf : f ∈ (ω : V) ^ (ω : V)) (hn : n ∈ (ω : V)) :
    ⟨n, f ↾ n⟩ₖ ∈ prefixBranch f := mem_sep_iff.mpr
  ⟨kpair_mem_denseSequencePrefixParameters_iff.mpr ⟨hn,
    restrict_mem_function_of_subset hf (IsOrdinal.ω.transitive _ hn)⟩, n, hn, rfl⟩

theorem mem_prefixBranch {f p : V} (hf : f ∈ (ω : V) ^ (ω : V)) :
    p ∈ prefixBranch f ↔ ∃ n ∈ (ω : V), p = ⟨n, f ↾ n⟩ₖ := by
  constructor
  · exact fun hp ↦ (mem_sep_iff.mp hp).2
  · rintro ⟨n, hn, rfl⟩
    exact prefixBranch_node hf hn

instance prefixBranch.definable : ℒₛₑₜ-function₁[V] prefixBranch := by
  have hd : ℒₛₑₜ-relation[V] (fun A f ↦ ∀ p, p ∈ A ↔
      p ∈ (denseSequencePrefixParameters : V) ∧ ∃ n ∈ (ω : V), p = ⟨n, f ↾ n⟩ₖ) := by
    definability
  apply hd.of_iff
  intro v
  change v 0 = prefixBranch (v 1) ↔ _
  simp only [mem_ext_iff, prefixBranch, mem_sep_iff]

theorem prefixBranch_cardEQ_omega {f : V} (hf : f ∈ (ω : V) ^ (ω : V)) :
    prefixBranch f ≋ (ω : V) := by
  obtain ⟨e, he, heg⟩ := graph_exists_mem_function_of_definableFunction (ω : V) (prefixBranch f)
    (fun n ↦ ⟨n, f ↾ n⟩ₖ) (by definability) (fun n hn ↦ prefixBranch_node hf hn)
  have hi : Injective e := by
    intro n m p hnp hmp
    have hn := (mem_of_mem_functions he hnp).1
    have hm := (mem_of_mem_functions he hmp).1
    have hh := congrArg kpair.π₁ (((heg n hn p).mp hnp).symm.trans ((heg m hm p).mp hmp))
    simpa only [kpair.π₁_kpair] using hh
  have hr : range e = prefixBranch f := by
    apply subset_antisymm (range_subset_of_mem_function he)
    intro p hp
    obtain ⟨n, hn, hp⟩ := (mem_prefixBranch hf).mp hp
    exact mem_range_of_kpair_mem ((heg n hn p).mpr hp)
  exact (CardEQ.of_bijective ⟨he, hi, hr⟩).symm

theorem denseSequencePrefixParameters_cardEQ_omega :
    (denseSequencePrefixParameters : V) ≋ (ω : V) :=
  ⟨denseSequencePrefixParameters_cardLE_omega,
    (prefixBranch_cardEQ_omega (identity_mem_function (ω : V))).ge.trans
      (cardLE_of_subset (prefixBranch_subset _))⟩

theorem restrict_value_eq_of_mem_function {f X Y A i : V}
    (hf : f ∈ Y ^ X) (hA : A ⊆ X) (hi : i ∈ A) : (f ↾ A) ‘ i = f ‘ i := by
  obtain ⟨y, _, hiy⟩ := exists_of_mem_function hf i (hA i hi)
  exact (value_eq_of_kpair_mem (restrict_mem_function_of_subset hf hA)
    (kpair_mem_restrict_iff.mpr ⟨hiy, hi⟩)).trans (value_eq_of_kpair_mem hf hiy).symm

theorem prefixBranch_injective {f g : V} (hf : f ∈ (ω : V) ^ (ω : V))
    (hg : g ∈ (ω : V) ^ (ω : V)) (he : prefixBranch f = prefixBranch g) : f = g := by
  apply function_ext hf hg
  intro i hi y _ hiy
  have hn := ω_succ_closed hi
  have hp := he ▸ prefixBranch_node hf hn
  obtain ⟨m, hm, hEq⟩ := (mem_prefixBranch hg).mp hp
  have hmEq := congrArg kpair.π₁ hEq
  simp only [kpair.π₁_kpair] at hmEq
  have hRest := congrArg kpair.π₂ hEq
  simp only [kpair.π₂_kpair, ← hmEq] at hRest
  have hy : ⟨i,y⟩ₖ ∈ g ↾ (succ i) := hRest ▸
    kpair_mem_restrict_iff.mpr ⟨hiy, mem_succ_self i⟩
  exact (kpair_mem_restrict_iff.mp hy).1

theorem prefixBranch_inter_finite {f g : V} (hf : f ∈ (ω : V) ^ (ω : V))
    (hg : g ∈ (ω : V) ^ (ω : V)) (hne : f ≠ g) :
    IsFinite (prefixBranch f ∩ prefixBranch g) := by
  have hDiff : ∃ i ∈ (ω : V), f ‘ i ≠ g ‘ i := by
    by_contra hh
    push_neg at hh
    apply hne
    apply function_ext hf hg
    intro i hi y _ hiy
    obtain ⟨z, _, hiz⟩ := exists_of_mem_function hg i hi
    have hyz := (value_eq_of_kpair_mem hf hiy).symm.trans
      ((hh i hi).trans (value_eq_of_kpair_mem hg hiz))
    exact hyz.symm ▸ hiz
  obtain ⟨i, hi, hDiff⟩ := hDiff
  have hBound p (hp : p ∈ prefixBranch f ∩ prefixBranch g) : kpair.π₁ p ∈ succ i := by
    obtain ⟨hpf, hpg⟩ := mem_inter_iff.mp hp
    obtain ⟨n, hn, rfl⟩ := (mem_prefixBranch hf).mp hpf
    obtain ⟨m, hm, he⟩ := (mem_prefixBranch hg).mp hpg
    have hnm := congrArg kpair.π₁ he
    simp only [kpair.π₁_kpair] at hnm
    have hRest := congrArg kpair.π₂ he
    simp only [kpair.π₂_kpair, ← hnm] at hRest
    simp only [kpair.π₁_kpair]
    rcases IsOrdinal.ω.trichotomy n hn i hi with hni | hni | hin
    · exact mem_succ_iff.mpr (Or.inr hni)
    · exact mem_succ_iff.mpr (Or.inl hni)
    · have hh := congrArg (fun v : V ↦ v ‘ i) hRest
      dsimp only at hh
      rw [restrict_value_eq_of_mem_function hf (IsOrdinal.ω.transitive _ hn) hin,
        restrict_value_eq_of_mem_function hg (IsOrdinal.ω.transitive _ hn) hin] at hh
      exact (hDiff hh).elim
  obtain ⟨e, he, heg⟩ := graph_exists_mem_function_of_definableFunction
    (prefixBranch f ∩ prefixBranch g) (succ i) kpair.π₁ (by definability) hBound
  have hInj : Injective e := by
    intro p q n hpn hqn
    have hp := (mem_of_mem_functions he hpn).1
    have hq := (mem_of_mem_functions he hqn).1
    have hh := ((heg p hp n).mp hpn).symm.trans ((heg q hq n).mp hqn)
    obtain ⟨j, _, rfl⟩ := (mem_prefixBranch hf).mp (mem_inter_iff.mp hp).1
    obtain ⟨k, _, rfl⟩ := (mem_prefixBranch hf).mp (mem_inter_iff.mp hq).1
    simp only [kpair.π₁_kpair] at hh
    rw [hh]
  exact IsFinite.of_cardLE_mem_ω ⟨e, he, hInj⟩ (ω_succ_closed hi)

end LO.FirstOrder.SetTheory
