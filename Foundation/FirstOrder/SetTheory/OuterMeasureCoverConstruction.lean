module

public import Foundation.FirstOrder.SetTheory.OuterMeasureCountableSubadditivity
public import Foundation.FirstOrder.SetTheory.OuterMeasureCandidate
public import Foundation.FirstOrder.SetTheory.OuterMeasure
public import Foundation.FirstOrder.SetTheory.ExtendedTwoTermSeries

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Countable subadditivity and zero at the empty set imply binary
subadditivity; no choice assumption is needed for this reduction. -/
theorem IsExtendedSigmaSubadditiveOn.binary {ν X : V}
    (hν : ν ∈ (extendedNonnegativeReals : V) ^ (℘ X))
    (hZero : ν ‘ (∅ : V) = realZero)
    (hSigma : IsExtendedSigmaSubadditiveOn ν (℘ X))
    {A C : V} (hA : A ⊆ X) (hC : C ⊆ X) :
    extendedNonnegativeRealLE (ν ‘ (A ∪ C))
      (extendedNonnegativeRealAdd (ν ‘ A) (ν ‘ C)) := by
  classical
  let F : V → V := fun n ↦ if n = 0 then A else if n = 1 then C else ∅
  have hFd : ℒₛₑₜ-function₁[V] F := by
    have hd : ℒₛₑₜ-relation[V] (fun y n ↦
      (n = 0 ∧ y = A) ∨ (n ≠ 0 ∧ n = 1 ∧ y = C) ∨
        (n ≠ 0 ∧ n ≠ 1 ∧ y = ∅)) := by definability
    apply hd.of_iff
    intro v
    change v 0 = F (v 1) ↔ _
    dsimp [F]
    split_ifs <;> simp_all
  obtain ⟨f, hf, hfg⟩ := graph_exists_mem_function_of_definableFunction
    (ω : V) (℘ X) F hFd (by
      intro n _; apply mem_power_iff.mpr
      dsimp [F]; split_ifs <;> first | exact hA | exact hC | exact empty_subset X)
  have hfv n hn : f ‘ n = F n :=
    value_eq_of_kpair_mem hf ((hfg n hn _).mpr rfl)
  have hf0 : f ‘ (0 : V) = A := by simp [hfv _ zero_mem_ω, F]
  have hf1 : f ‘ (1 : V) = C := by simp [hfv _ one_mem_ω, F]
  have hUnion : ⋃ˢ (range f) = A ∪ C := by
    ext x
    constructor
    · intro hx
      obtain ⟨D, hD, hxD⟩ := mem_sUnion_iff.mp hx
      obtain ⟨n, hnD⟩ := mem_range_iff.mp hD
      have hn := (mem_of_mem_functions hf hnD).1
      rw [← value_eq_of_kpair_mem hf hnD, hfv n hn] at hxD
      dsimp [F] at hxD
      split_ifs at hxD
      · exact mem_union_iff.mpr (Or.inl hxD)
      · exact mem_union_iff.mpr (Or.inr hxD)
      · exact False.elim (not_mem_empty hxD)
    · intro hx
      rcases mem_union_iff.mp hx with hx | hx
      · exact mem_sUnion_iff.mpr ⟨A, hf0 ▸ value_mem_range hf zero_mem_ω, hx⟩
      · exact mem_sUnion_iff.mpr ⟨C, hf1 ▸ value_mem_range hf one_mem_ω, hx⟩
  obtain ⟨a, ha, hag⟩ := graph_exists_mem_function_of_definableFunction
    (ω : V) extendedNonnegativeReals (fun n ↦ ν ‘ (f ‘ n))
    (Language.DefinableFunction₂.comp (F := value) (.const ν)
      (Language.DefinableFunction₂.comp (F := value) (.const f) (.projection 0)))
    (fun n hn ↦ range_subset_of_mem_function hν _
      (value_mem_range hν (range_subset_of_mem_function hf _ (value_mem_range hf hn))))
  have hav n hn : a ‘ n = ν ‘ (f ‘ n) :=
    value_eq_of_kpair_mem ha ((hag n hn _).mpr rfl)
  obtain ⟨s, hs⟩ := exists_extendedNonnegativeSum ha
  have hsEq := hs.eq_add_of_two_terms
    ((hav _ zero_mem_ω).trans (congrArg (fun D ↦ ν ‘ D) hf0))
    ((hav _ one_mem_ω).trans (congrArg (fun D ↦ ν ‘ D) hf1)) (by
      intro n hn hn0 hn1
      rw [hav n hn, hfv n hn]
      simpa only [F, if_neg hn0, if_neg hn1] using hZero)
  simpa only [hUnion, hsEq] using hSigma f hf a s ha hav hs

/-- A function represented by countable cover infima is sigma-subadditive. -/
theorem coverOuterMeasureCandidate_sigmaSubadditive (hCC : HasCountableChoice V)
    {μ B ν X : V}
    (hVal : ∀ A ⊆ X, ν ‘ A = coverOuterMeasureValue μ B A) :
    IsExtendedSigmaSubadditiveOn ν (℘ X) := by
  intro f hf a s _ ha hs
  have hfX n hn : f ‘ n ⊆ X :=
    mem_power_iff.mp (range_subset_of_mem_function hf _ (value_mem_range hf hn))
  have hUnion : ⋃ˢ (range f) ⊆ X := by
    intro x hx
    obtain ⟨D, hD, hxD⟩ := mem_sUnion_iff.mp hx
    obtain ⟨n, hnD⟩ := mem_range_iff.mp hD
    have hn := (mem_of_mem_functions hf hnD).1
    rw [← value_eq_of_kpair_mem hf hnD] at hxD
    exact hfX n hn x hxD
  rw [hVal _ hUnion]
  exact coverOuterMeasureValue_union_le_sum hCC hf
    (fun n hn ↦ (ha n hn).trans (hVal _ (hfX n hn))) hs

/-- Countable cover infima define an outer measure under countable choice.
The source need only be nonnegative and vanish at the empty set. -/
theorem exists_coverOuterMeasure (hCC : HasCountableChoice V) {μ B X : V}
    (hμ : μ ∈ (extendedNonnegativeReals : V) ^ B)
    (hEmpty : (∅ : V) ∈ B) (hZero : μ ‘ (∅ : V) = realZero) :
    ∃ ν, IsOuterMeasureOn ν X ∧
      ∀ A ⊆ X, ν ‘ A = coverOuterMeasureValue μ B A := by
  obtain ⟨ν, hν, hVal, h0, hMono⟩ := exists_coverOuterMeasureCandidate
    (X := X) hμ hEmpty hZero
  have hSigma := coverOuterMeasureCandidate_sigmaSubadditive hCC hVal
  exact ⟨ν, ⟨hν, h0, hMono,
    fun _ hA _ hC ↦ hSigma.binary hν h0 hA hC, hSigma⟩, hVal⟩

end LO.FirstOrder.SetTheory
