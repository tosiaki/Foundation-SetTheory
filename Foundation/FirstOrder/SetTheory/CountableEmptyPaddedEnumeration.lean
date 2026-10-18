module

public import Foundation.FirstOrder.SetTheory.Cardinal

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

omit [V ⊧ₘ* 𝗭𝗙] in
/-- Enumerate a countable family by inverting one injection into omega.
Missing codes have the usual empty-set function value, so no nonempty member
is repeated. This works for the empty family and requires no choice. -/
theorem exists_countable_empty_padded_enumeration {H : V} (hCount : H ≤# (ω : V)) :
    ∃ f ∈ (insert (∅ : V) H) ^ (ω : V),
      (∀ n ∈ (ω : V), f ‘ n ∈ H ∨ f ‘ n = ∅) ∧
      ⋃ˢ range f = ⋃ˢ H ∧
      ∀ n ∈ (ω : V), ∀ m ∈ (ω : V),
        f ‘ n ≠ ∅ → f ‘ m ≠ ∅ → f ‘ n = f ‘ m → n = m := by
  classical
  obtain ⟨e, he, hInj⟩ := hCount
  have hInv := inverse_mem_function_of_mem_function_of_injective he hInj
  have hOff (n : V) (hn : n ∉ range e) : (inverse e) ‘ n = ∅ := by
    ext z
    constructor
    · intro hz
      obtain ⟨_, A, _, hnA⟩ := mem_sep_iff.mp hz
      exact (hn (mem_range_of_kpair_mem (kpair_mem_inverse_iff.mp hnA))).elim
    · intro hz
      exact (not_mem_empty hz).elim
  have hInside (n : V) : (inverse e) ‘ n ∈ H ∨ (inverse e) ‘ n = ∅ := by
    by_cases hn : n ∈ range e
    · exact Or.inl (range_subset_of_mem_function hInv _ (value_mem_range hInv hn))
    · exact Or.inr (hOff n hn)
  obtain ⟨f, hf, hGraph⟩ := graph_exists_mem_function_of_definableFunction
    (ω : V) (insert (∅ : V) H) (fun n ↦ (inverse e) ‘ n)
    (by definability) (by
      intro n _
      rcases hInside n with hn | hn
      · exact mem_insert.mpr (Or.inr hn)
      · exact mem_insert.mpr (Or.inl hn))
  have hValue : ∀ n ∈ (ω : V), f ‘ n = (inverse e) ‘ n :=
    fun n hn ↦ value_eq_of_kpair_mem hf ((hGraph n hn _).mpr rfl)
  refine ⟨f, hf, (fun n hn ↦ hValue n hn ▸ hInside n), ?_, ?_⟩
  · ext x
    constructor
    · intro hx
      obtain ⟨A, hA, hxA⟩ := mem_sUnion_iff.mp hx
      obtain ⟨n, hnA⟩ := mem_range_iff.mp hA
      have hn := (mem_of_mem_functions hf hnA).1
      have hAValue : A = (inverse e) ‘ n :=
        (value_eq_of_kpair_mem hf hnA).symm.trans (hValue n hn)
      rcases hInside n with hAH | hEmpty
      · exact mem_sUnion_iff.mpr ⟨A, hAValue.symm ▸ hAH, hxA⟩
      · exact (not_mem_empty ((hAValue.trans hEmpty) ▸ hxA)).elim
    · intro hx
      obtain ⟨A, hAH, hxA⟩ := mem_sUnion_iff.mp hx
      obtain ⟨n, hn, hAn⟩ := exists_of_mem_function he A hAH
      have hnR : n ∈ range e := mem_range_of_kpair_mem hAn
      have hCode : (inverse e) ‘ n = A :=
        value_eq_of_kpair_mem hInv (kpair_mem_inverse_iff.mpr hAn)
      exact mem_sUnion_iff.mpr ⟨f ‘ n, value_mem_range hf hn,
        ((hValue n hn).trans hCode).symm ▸ hxA⟩
  · intro n hn m hm hNNonempty hMNonempty hEqual
    have hnR : n ∈ range e := by
      by_contra hnNot
      exact hNNonempty ((hValue n hn).trans (hOff n hnNot))
    have hmR : m ∈ range e := by
      by_contra hmNot
      exact hMNonempty ((hValue m hm).trans (hOff m hmNot))
    have hSame : (inverse e) ‘ n = (inverse e) ‘ m :=
      (hValue n hn).symm.trans (hEqual.trans (hValue m hm))
    obtain ⟨A, _, hnA⟩ := exists_of_mem_function hInv n hnR
    obtain ⟨B, _, hmB⟩ := exists_of_mem_function hInv m hmR
    have hAB : A = B := (value_eq_of_kpair_mem hInv hnA).symm.trans
      (hSame.trans (value_eq_of_kpair_mem hInv hmB))
    subst B
    exact inverse_injective_of_mem_function he n m A hnA hmB

omit [V ⊧ₘ* 𝗭𝗙] in
/-- Pairwise disjoint countable families have genuinely disjoint sequence
terms when enumerated with empty padding. Only the empty set may repeat. -/
theorem exists_countable_disjoint_empty_padded_enumeration {H : V}
    (hCount : H ≤# (ω : V))
    (hDisjoint : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → A ∩ B = ∅) :
    ∃ f ∈ (insert (∅ : V) H) ^ (ω : V),
      ⋃ˢ range f = ⋃ˢ H ∧
      ∀ n ∈ (ω : V), ∀ m ∈ (ω : V), n ≠ m → (f ‘ n) ∩ (f ‘ m) = ∅ := by
  obtain ⟨f, hf, hMembers, hUnion, hNoRepeat⟩ := exists_countable_empty_padded_enumeration hCount
  refine ⟨f, hf, hUnion, ?_⟩
  intro n hn m hm hnm
  rcases hMembers n hn with hN | hN
  · rcases hMembers m hm with hM | hM
    · by_cases hnEmpty : f ‘ n = ∅
      · simp only [hnEmpty, empty_inter]
      by_cases hmEmpty : f ‘ m = ∅
      · simp only [hmEmpty, inter_empty]
      exact hDisjoint _ hN _ hM
        (fun he ↦ hnm (hNoRepeat n hn m hm hnEmpty hmEmpty he))
    · simp only [hM, inter_empty]
  · simp only [hN, empty_inter]

end LO.FirstOrder.SetTheory
