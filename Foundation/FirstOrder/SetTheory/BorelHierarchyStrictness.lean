module

public import Foundation.FirstOrder.SetTheory.UniversalBorelCountable
public import Foundation.FirstOrder.SetTheory.BinaryDiagonal

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- The set of points whose diagonal pair is absent from R. -/
noncomputable def antiDiagonal (R X : V) : V := {x ∈ X; ⟨x, x⟩ₖ ∉ R}

omit [V ⊧ₘ* 𝗭𝗙] in
@[simp] theorem mem_antiDiagonal {R X x : V} :
    x ∈ antiDiagonal R X ↔ x ∈ X ∧ ⟨x, x⟩ₖ ∉ R := mem_sep_iff

instance antiDiagonal.definable : ℒₛₑₜ-function₂[V] antiDiagonal := by
  have hd : ℒₛₑₜ-relation₃[V] (fun A R X ↦ ∀ x,
      x ∈ A ↔ x ∈ X ∧ ⟨x, x⟩ₖ ∉ R) := by definability
  apply hd.of_iff
  intro v
  change v 0 = antiDiagonal (v 1) (v 2) ↔ _
  simp only [mem_ext_iff, mem_antiDiagonal]

/-- The antidiagonal cannot equal any section with a parameter in X. -/
theorem antiDiagonal_ne_relationSection {R X y : V} (hy : y ∈ X) :
    antiDiagonal R X ≠ relationSection R X y := by
  classical
  intro hEq
  by_cases hyy : ⟨y, y⟩ₖ ∈ R
  · have hySection := mem_relationSection.mpr ⟨hy, hyy⟩
    rw [← hEq] at hySection
    exact (mem_antiDiagonal.mp hySection).2 hyy
  · have hyAnti := mem_antiDiagonal.mpr ⟨hy, hyy⟩
    rw [hEq] at hyAnti
    exact hyy (mem_relationSection.mp hyAnti).2

theorem antiDiagonal_eq_complement_preimage (R X : V) :
    antiDiagonal R X = X \ filterPreimage (binaryDiagonalMap X) X R := by
  ext x
  simp only [mem_antiDiagonal, mem_sdiff_iff, mem_filterPreimage]
  constructor
  · intro hx
    refine ⟨hx.1, ?_⟩
    intro hp
    exact hx.2 (by simpa only [binaryDiagonalMap_value hx.1] using hp.2)
  · intro hx
    refine ⟨hx.1, ?_⟩
    intro hxx
    exact hx.2 ⟨hx.1, by simpa only [binaryDiagonalMap_value hx.1] using hxx⟩

/-- Complementing the continuous diagonal inverse image preserves the Pi
level. No choice is needed for this step. -/
theorem antiDiagonal_mem_borelPi {T R α : V} (hT : IsTopologicalSpace T)
    (hα : IsOrdinal α) (hR : R ∈ borelSigma (binaryProductSpace T T) α) :
    antiDiagonal R (Topology.space T) ∈ borelPi T α := by
  apply mem_borelPi.mpr
  refine ⟨sep_subset, ?_⟩
  rw [antiDiagonal_eq_complement_preimage,
    relativeComplement_involutive (fun x hx ↦ (mem_filterPreimage.mp hx).1)]
  exact hT.binaryDiagonalMap_continuous.borelSigma_preimage hα hR

/-- Universality alone rules out the antidiagonal from the Sigma level. -/
theorem IsUniversalBorelSigma.antiDiagonal_not_mem {R α : V}
    (hR : IsUniversalBorelSigma R (baireSpace : V) α) :
    antiDiagonal R (Topology.space (baireSpace : V)) ∉ borelSigma (baireSpace : V) α := by
  intro hA
  obtain ⟨y, hy, hSection⟩ := hR.2 _ hA
  exact antiDiagonal_ne_relationSection hy hSection.symm

/-- A universal Sigma relation yields a Pi set outside Sigma at that level,
already in ZF once the universal relation is supplied. -/
theorem IsUniversalBorelSigma.exists_pi_not_sigma {R α : V}
    (hR : IsUniversalBorelSigma R (baireSpace : V) α) (hα : IsOrdinal α) :
    ∃ A, A ∈ borelPi (baireSpace : V) α ∧ A ∉ borelSigma (baireSpace : V) α :=
  ⟨antiDiagonal R (Topology.space (baireSpace : V)),
    antiDiagonal_mem_borelPi baireSpace_isTopologicalSpace hα hR.1, hR.antiDiagonal_not_mem⟩

/-- Every countable Borel level on Baire space contains a Pi set which is
not Sigma. Countable choice supplies the universal relation. -/
theorem baireSpace_exists_borelPi_not_borelSigma (hCC : HasCountableChoice V)
    {α : V} (hα : α ∈ hartogs (ω : V)) :
    ∃ A, A ∈ borelPi (baireSpace : V) α ∧ A ∉ borelSigma (baireSpace : V) α := by
  obtain ⟨R, hR⟩ := baireSpace_exists_universal_borelSigma hCC hα
  exact hR.exists_pi_not_sigma ((hartogs_isOrdinal (ω : V)).of_mem hα)

/-- The complementary separation: a Sigma set which is not Pi. -/
theorem baireSpace_exists_borelSigma_not_borelPi (hCC : HasCountableChoice V)
    {α : V} (hα : α ∈ hartogs (ω : V)) :
    ∃ A, A ∈ borelSigma (baireSpace : V) α ∧ A ∉ borelPi (baireSpace : V) α := by
  obtain ⟨A, hAPi, hANot⟩ := baireSpace_exists_borelPi_not_borelSigma hCC hα
  obtain ⟨hAX, hComplement⟩ := mem_borelPi.mp hAPi
  refine ⟨Topology.space (baireSpace : V) \ A, hComplement, ?_⟩
  intro hPi
  have hA := (mem_borelPi.mp hPi).2
  rw [relativeComplement_involutive hAX] at hA
  exact hANot hA

/-- The additive and multiplicative levels are distinct at every countable
ordinal. -/
theorem baireSpace_borelSigma_ne_borelPi (hCC : HasCountableChoice V)
    {α : V} (hα : α ∈ hartogs (ω : V)) :
    borelSigma (baireSpace : V) α ≠ borelPi (baireSpace : V) α := by
  obtain ⟨A, hA, hNot⟩ := baireSpace_exists_borelPi_not_borelSigma hCC hα
  intro hEq
  exact hNot (hEq.symm ▸ hA)

/-- Every later countable additive level properly contains an earlier one. -/
theorem baireSpace_borelSigma_ssubset (hCC : HasCountableChoice V)
    {α β : V} (hβ : β ∈ hartogs (ω : V)) (hαβ : α ∈ β) :
    borelSigma (baireSpace : V) α ⊊ borelSigma (baireSpace : V) β := by
  have hβo := (hartogs_isOrdinal (ω : V)).of_mem hβ
  have hαo := hβo.of_mem hαβ
  obtain ⟨A, hAPi, hANot⟩ := baireSpace_exists_borelPi_not_borelSigma hCC
    ((hartogs_isOrdinal (ω : V)).transitive β hβ α hαβ)
  have hAβ := borelPi_subset_borelSigma_of_mem hβo hαβ A hAPi
  refine ⟨borelSigma_mono_of_open_subset_first baireSpace_open_subset_borelSigma_first
    hαo hβo (hβo.transitive α hαβ), ?_⟩
  intro hEq
  exact hANot (hEq.symm ▸ hAβ)

/-- Every later countable multiplicative level properly contains an earlier
one as well. -/
theorem baireSpace_borelPi_ssubset (hCC : HasCountableChoice V)
    {α β : V} (hβ : β ∈ hartogs (ω : V)) (hαβ : α ∈ β) :
    borelPi (baireSpace : V) α ⊊ borelPi (baireSpace : V) β := by
  have hβo := (hartogs_isOrdinal (ω : V)).of_mem hβ
  have hαo := hβo.of_mem hαβ
  obtain ⟨A, hASigma, hANot⟩ := baireSpace_exists_borelSigma_not_borelPi hCC
    ((hartogs_isOrdinal (ω : V)).transitive β hβ α hαβ)
  have hAβ := (baireSpace_isTopologicalSpace (V := V)).borelSigma_subset_borelPi_of_mem hβo hαβ A hASigma
  refine ⟨borelPi_mono_of_open_subset_first baireSpace_open_subset_borelSigma_first
    hαo hβo (hβo.transitive α hαβ), ?_⟩
  intro hEq
  exact hANot (hEq.symm ▸ hAβ)

/-- Even at level zero, separation follows in ZF from the universal open set. -/
theorem baireSpace_exists_borelPi_zero_not_borelSigma_zero :
    ∃ A : V, A ∈ borelPi (baireSpace : V) (∅ : V) ∧ A ∉ borelSigma (baireSpace : V) (∅ : V) := by
  obtain ⟨R, hR⟩ := baireSpace_exists_universal_borelSigma_zero (V := V)
  exact hR.exists_pi_not_sigma (by infer_instance)

/-- No countable additive level exhausts the Borel sets of Baire space. -/
theorem baireSpace_borelSigma_ssubset_borelSets (hCC : HasCountableChoice V)
    {α : V} (hα : α ∈ hartogs (ω : V)) :
    borelSigma (baireSpace : V) α ⊊ borelSets (baireSpace : V) := by
  have hαo := (hartogs_isOrdinal (ω : V)).of_mem hα
  obtain ⟨A, hAPi, hANot⟩ := baireSpace_exists_borelPi_not_borelSigma hCC hα
  have hT := baireSpace_isTopologicalSpace (V := V)
  refine ⟨hT.borelSigma_subset_borelSets hαo, ?_⟩
  intro hEq
  exact hANot (hEq.symm ▸ hT.borelPi_subset_borelSets hαo A hAPi)

/-- No countable multiplicative level exhausts the Borel sets either. -/
theorem baireSpace_borelPi_ssubset_borelSets (hCC : HasCountableChoice V)
    {α : V} (hα : α ∈ hartogs (ω : V)) :
    borelPi (baireSpace : V) α ⊊ borelSets (baireSpace : V) := by
  have hαo := (hartogs_isOrdinal (ω : V)).of_mem hα
  obtain ⟨A, hASigma, hANot⟩ := baireSpace_exists_borelSigma_not_borelPi hCC hα
  have hT := baireSpace_isTopologicalSpace (V := V)
  refine ⟨hT.borelPi_subset_borelSets hαo, ?_⟩
  intro hEq
  exact hANot (hEq.symm ▸ hT.borelSigma_subset_borelSets hαo A hASigma)

end LO.FirstOrder.SetTheory
