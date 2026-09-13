module

public import Foundation.FirstOrder.SetTheory.BooleanDenseAntichain
public import Foundation.FirstOrder.SetTheory.LimitCardinalPower

@[expose] public section

namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

namespace IsBooleanAlgebraOn
variable {B j m c z o : V} (h : IsBooleanAlgebraOn B j m c z o)
include h

theorem disjoint_of_le_disjoint {a b p q : V}
    (ha : a ∈ B) (hb : b ∈ B) (hp : p ∈ B) (hq : q ∈ B)
    (hap : ⟨a, p⟩ₖ ∈ booleanOrder B m c z)
    (hbq : ⟨b, q⟩ₖ ∈ booleanOrder B m c z) (hpq : m ‘ ⟨p, q⟩ₖ = z) :
    m ‘ ⟨a, b⟩ₖ = z := by
  letI := h.carrierAlgebra
  let aa : {x : V // x ∈ B} := ⟨a, ha⟩
  let bb : {x : V // x ∈ B} := ⟨b, hb⟩
  let pp : {x : V // x ∈ B} := ⟨p, hp⟩
  let qq : {x : V // x ∈ B} := ⟨q, hq⟩
  have he : pp ⊓ qq = ⊥ := Subtype.ext hpq
  have hab : aa ⊓ bb = ⊥ := le_antisymm
    (he ▸ inf_le_inf (show aa ≤ pp from hap) (show bb ≤ qq from hbq)) bot_le
  exact congrArg Subtype.val hab

/-- Antichains below distinct members of an antichain combine to an
antichain. No completeness or choice is needed for this union step. -/
theorem antichain_refinement_union {I f g : V}
    (hf : f ∈ B ^ I) (hi : Injective f) (hP : IsBooleanAntichainOn (range f) B m z)
    (hg : g ∈ (℘ B) ^ I)
    (hEach : ∀ i ∈ I, IsBooleanAntichainOn (g ‘ i) B m z ∧
      g ‘ i ⊆ booleanInterval B m (f ‘ i)) :
    IsBooleanAntichainOn (⋃ˢ range g) B m z := by
  have hOrigin : ∀ a ∈ ⋃ˢ range g, ∃ i ∈ I, a ∈ g ‘ i := by
    intro a ha
    obtain ⟨A, hA, haA⟩ := mem_sUnion_iff.mp ha
    obtain ⟨i, hiI, he⟩ := function_range_preimage hg hA
    exact ⟨i, hiI, he ▸ haA⟩
  have hv : ∀ i ∈ I, f ‘ i ∈ B := fun i hiI ↦
    range_subset_of_mem_function hf _ (value_mem_range hf hiI)
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨i, hiI, hai⟩ := hOrigin a ha
    exact (hEach i hiI).1.1 a hai
  · intro hz
    obtain ⟨i, hiI, hzi⟩ := hOrigin z hz
    exact (hEach i hiI).1.2.1 hzi
  · intro a ha b hb hab
    obtain ⟨i, hiI, hai⟩ := hOrigin a ha
    obtain ⟨k, hkI, hbk⟩ := hOrigin b hb
    by_cases hik : i = k
    · subst k
      exact (hEach i hiI).1.2.2 a hai b hbk hab
    · have hne : f ‘ i ≠ f ‘ k := fun he ↦ hik (function_injective_value hf hi hiI hkI he)
      exact h.disjoint_of_le_disjoint ((hEach i hiI).1.1 a hai) ((hEach k hkI).1.1 b hbk)
        (hv i hiI) (hv k hkI)
        ((h.mem_interval_iff_le (hv i hiI)).mp ((hEach i hiI).2 a hai)).2
        ((h.mem_interval_iff_le (hv k hkI)).mp ((hEach k hkI).2 b hbk)).2
        (hP.2.2 _ (value_mem_range hf hiI) _ (value_mem_range hf hkI) hne)

end IsBooleanAlgebraOn

variable [V ⊧ₘ* 𝗭𝗙]

/-- Simultaneous refinements of prescribed lower cardinal bounds.
The choice function acts on subsets of the power set of B, so all the
chosen antichains and their union are internal sets. -/
theorem IsBooleanAlgebraOn.exists_antichain_refinement
    {B j m c z o I f F : V} (h : IsBooleanAlgebraOn B j m c z o)
    (hAC : HasChoice V) (hf : f ∈ B ^ I) (hi : Injective f)
    (hP : IsBooleanAntichainOn (range f) B m z)
    (hEx : ∀ i ∈ I, ∃ A : V, IsBooleanAntichainOn A B m z ∧
      A ⊆ booleanInterval B m (f ‘ i) ∧ F ‘ i ≤# A) :
    ∃ A : V, IsBooleanAntichainOn A B m z ∧ (∀ i ∈ I, F ‘ i ≤# A) ∧
      ∀ a ∈ A, ∃ i ∈ I, a ∈ booleanInterval B m (f ‘ i) := by
  let C : V → V := fun i ↦ sep (℘ B) (fun A ↦ IsBooleanAntichainOn A B m z ∧
    A ⊆ booleanInterval B m (f ‘ i) ∧ F ‘ i ≤# A) (by definability)
  have hC : ℒₛₑₜ-function₁[V] C := by
    have hd : ℒₛₑₜ-relation[V] (fun S i : V ↦ ∀ A,
        A ∈ S ↔ A ∈ ℘ B ∧ IsBooleanAntichainOn A B m z ∧
          A ⊆ booleanInterval B m (f ‘ i) ∧ F ‘ i ≤# A) := by definability
    apply hd.of_iff
    intro v
    change v 0 = C (v 1) ↔ _
    simp only [C, mem_ext_iff, mem_sep_iff]
  letI := hC
  obtain ⟨s, _, hSelect⟩ := hAC.exists_power_choiceFunction (℘ B)
  let G : V → V := fun i ↦ s ‘ (C i)
  have hGood : ∀ i ∈ I, G i ∈ ℘ B ∧ IsBooleanAntichainOn (G i) B m z ∧
      G i ⊆ booleanInterval B m (f ‘ i) ∧ F ‘ i ≤# G i := by
    intro i hiI
    have hNe : IsNonempty (C i) := by
      obtain ⟨A, hA, hSub, hLE⟩ := hEx i hiI
      exact ⟨A, mem_sep_iff.mpr ⟨mem_power_iff.mpr hA.1, hA, hSub, hLE⟩⟩
    exact mem_sep_iff.mp (hSelect (C i) sep_subset hNe)
  obtain ⟨g, hg, hGraph⟩ := graph_exists_mem_function_of_definableFunction I (℘ B) G
    (by dsimp [G]; definability) (fun i hiI ↦ (hGood i hiI).1)
  have hv : ∀ i ∈ I, g ‘ i = G i := fun i hiI ↦
    value_eq_of_kpair_mem hg ((hGraph i hiI _).mpr rfl)
  have hEach : ∀ i ∈ I, IsBooleanAntichainOn (g ‘ i) B m z ∧
      g ‘ i ⊆ booleanInterval B m (f ‘ i) := by
    intro i hiI
    rw [hv i hiI]
    exact ⟨(hGood i hiI).2.1, (hGood i hiI).2.2.1⟩
  refine ⟨⋃ˢ range g, h.antichain_refinement_union hf hi hP hg hEach, ?_, ?_⟩
  · intro i hiI
    have hLE : F ‘ i ≤# g ‘ i := by simpa only [hv i hiI] using (hGood i hiI).2.2.2
    exact hLE.trans (cardLE_of_subset (subset_sUnion_of_mem (value_mem_range hg hiI)))
  · intro a ha
    obtain ⟨D, hD, haD⟩ := mem_sUnion_iff.mp ha
    obtain ⟨i, hiI, he⟩ := function_range_preimage hg hD
    exact ⟨i, hiI, (hEach i hiI).2 a (he ▸ haD)⟩

end LO.FirstOrder.SetTheory
