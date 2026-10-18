module

public import Foundation.FirstOrder.SetTheory.FiniteOrdinalSections
public import Foundation.FirstOrder.SetTheory.FiniteFunctionTransport
public import Foundation.FirstOrder.SetTheory.FiniteSetInduction
public import Foundation.FirstOrder.SetTheory.IndexedExtendedSumInvariance

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A finite enumeration may repeat labels only at zero contributions. Its
partial sum is the indexed sum on its image, with repetitions removed. -/
theorem finite_zero_family_indexed_sum {b p D Y N μ : V}
    (hp : IsExtendedNonnegativePartialSumSequence b p)
    (hD : D ∈ Y ^ (ω : V)) (hN : N ∈ (ω : V))
    (hμ : μ ∈ (extendedNonnegativeReals : V) ^ (D “ N))
    (hTerms : ∀ i ∈ N, b ‘ i = μ ‘ (D ‘ i))
    (hColl : ∀ i ∈ N, ∀ j ∈ N, D ‘ i = D ‘ j →
      i = j ∨ b ‘ i = realZero ∨ b ‘ j = realZero) :
    HasIndexedExtendedSum μ (D “ N) (p ‘ N) := by
  classical
  have hFinite := (IsFinite.of_mem_ω hN).image_of_mem_function hD
    (fun i hi ↦ IsOrdinal.ω.transitive _ hN _ hi)
  obtain ⟨M, hM, hCard⟩ := hFinite
  obtain ⟨g, hg⟩ := hCard.symm.exists_bijective
  have hDI : ∀ i ∈ N, D ‘ i ∈ D “ N := by
    intro i hi
    obtain ⟨y, _, hiy⟩ := exists_of_mem_function hD i (IsOrdinal.ω.transitive _ hN _ hi)
    exact (value_eq_of_kpair_mem hD hiy).symm ▸ mem_image_iff.mpr ⟨i, hi, hiy⟩
  let T := fun j : V ↦ μ ‘ (g ‘ j)
  letI hT : ℒₛₑₜ-function₁[V] T := Language.DefinableFunction₂.comp (F := value) (.const μ)
    (Language.DefinableFunction₂.comp (F := value) (.const g) (.projection 0))
  have hInto : ∀ j ∈ M, T j ∈ (extendedNonnegativeReals : V) := fun j hj ↦
    range_subset_of_mem_function hμ _ (value_mem_range hμ
      (range_subset_of_mem_function hg.mem_function _ (value_mem_range hg.mem_function hj)))
  let A := fun j : V ↦ if j ∈ M then T j else realZero
  have hA : ℒₛₑₜ-function₁[V] A := by
    have hd : ℒₛₑₜ-relation[V] (fun z j ↦
      (j ∈ M ∧ z = T j) ∨ (j ∉ M ∧ z = realZero)) := by unfold realZero; definability
    apply hd.of_iff
    intro v
    change v 0 = A (v 1) ↔ _
    dsimp [A]
    split <;> simp_all
  obtain ⟨a, ha, hag⟩ := graph_exists_mem_function_of_definableFunction ω extendedNonnegativeReals A hA (by
    intro j _
    dsimp [A]
    split
    · next hj => exact hInto j hj
    · exact zero_mem_extendedNonnegativeReals)
  have hav : ∀ j ∈ M, a ‘ j = T j := by
    intro j hj
    have hv := value_eq_of_kpair_mem ha ((hag j (IsOrdinal.ω.transitive _ hM _ hj) _).mpr rfl)
    simpa only [A, if_pos hj] using hv
  obtain ⟨q, hq⟩ := exists_extendedNonnegativePartialSumSequence ha
  let E := fun i : V ↦ if i ∈ N then (inverse g) ‘ (D ‘ i) else 0
  have hE : ℒₛₑₜ-function₁[V] E := by
    letI hInv : ℒₛₑₜ-function₁[V] (fun i ↦ (inverse g) ‘ (D ‘ i)) :=
      Language.DefinableFunction₂.comp (F := value) (.const (inverse g))
        (Language.DefinableFunction₂.comp (F := value) (.const D) (.projection 0))
    have hd : ℒₛₑₜ-relation[V] (fun z i ↦
      (i ∈ N ∧ z = (inverse g) ‘ (D ‘ i)) ∨ (i ∉ N ∧ z = 0)) := by definability
    apply hd.of_iff
    intro v
    change v 0 = E (v 1) ↔ _
    dsimp [E]
    split <;> simp_all
  have hInvBound : ∀ i ∈ N, (inverse g) ‘ (D ‘ i) ∈ M := fun i hi ↦
    range_subset_of_mem_function hg.symm.mem_function _ (value_mem_range hg.symm.mem_function (hDI i hi))
  obtain ⟨e, he, heg⟩ := graph_exists_mem_function_of_definableFunction ω ω E hE (by
    intro i _
    dsimp [E]
    split
    · next hi => exact IsOrdinal.ω.transitive _ hM _ (hInvBound i hi)
    · exact zero_mem_ω)
  have hev : ∀ i ∈ N, e ‘ i = (inverse g) ‘ (D ‘ i) := by
    intro i hi
    have hv := value_eq_of_kpair_mem he ((heg i (IsOrdinal.ω.transitive _ hN _ hi) _).mpr rfl)
    simpa only [E, if_pos hi] using hv
  have hBound : ∀ i ∈ N, e ‘ i ∈ M := fun i hi ↦ hev i hi ▸ hInvBound i hi
  have hLabel : ∀ i ∈ N, g ‘ (e ‘ i) = D ‘ i := by
    intro i hi
    rw [hev i hi]
    exact hg.value_inverse_value (hDI i hi)
  have hOnto : ∀ j ∈ M, ∃ i ∈ N, e ‘ i = j := by
    intro j hj
    have hgj := range_subset_of_mem_function hg.mem_function _ (value_mem_range hg.mem_function hj)
    obtain ⟨i, hi, hig⟩ := mem_image_iff.mp hgj
    have hdi := value_eq_of_kpair_mem hD hig
    refine ⟨i, hi, ?_⟩
    rw [hev i hi, hdi]
    exact hg.inverse_value_value hj
  have hEq : p ‘ N = q ‘ M := by
    apply finite_zero_reindexedPartialSum_eq_of_surjective hp hq hN hM he hBound hOnto
    · intro i hi j hj hij
      apply hColl i hi j hj
      exact (hLabel i hi).symm.trans ((congrArg (fun z ↦ g ‘ z) hij).trans (hLabel j hj))
    · intro i hi
      rw [hav _ (hBound i hi)]
      change b ‘ i = μ ‘ (g ‘ (e ‘ i))
      rw [hLabel i hi, hTerms i hi]
  obtain ⟨f, hf, hfg⟩ := graph_exists_mem_function_of_definableFunction M extendedNonnegativeReals T hT hInto
  have hfv : ∀ j ∈ M, f ‘ j = T j := fun j hj ↦ value_eq_of_kpair_mem hf ((hfg j hj _).mpr rfl)
  have hSum := hq.prefix_to_indexed hM hf (fun j hj ↦ (hfv j hj).trans (hav j hj).symm)
  rw [hEq]
  refine ⟨hμ, ?_⟩
  have hSup := hSum.2
  rw [finiteExtendedSubsums_eq_of_bijective_relabelling hg hfv] at hSup
  exact hSup

end LO.FirstOrder.SetTheory
