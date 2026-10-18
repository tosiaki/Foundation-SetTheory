module

public import Foundation.FirstOrder.SetTheory.BaireBasisRefinement
public import Foundation.FirstOrder.SetTheory.SetAlgebraBooleanQuotients
public import Foundation.FirstOrder.SetTheory.BooleanCountableDensity
public import Foundation.FirstOrder.SetTheory.BooleanSigmaQuotientCompleteness

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- The nonzero images of the members of a basis. Removing zero is necessary
for an order-dense subset in the Boolean-algebra sense. -/
noncomputable def nonzeroBasisQuotientClasses (π B z : V) : V :=
  {q ∈ range (π ↾ B); q ≠ z}

instance nonzeroBasisQuotientClasses.definable :
    ℒₛₑₜ-function₃[V] nonzeroBasisQuotientClasses := by
  have hd : ℒₛₑₜ-relation₄[V] (fun D π B z ↦
      ∀ q, q ∈ D ↔ q ∈ range (π ↾ B) ∧ q ≠ z) := by definability
  apply hd.of_iff
  intro v
  simp only [mem_ext_iff, nonzeroBasisQuotientClasses, mem_sep_iff]
  rfl

/-- Countable basis classes are order-dense modulo the meager ideal. The
refinement is asserted only for Baire-property representatives, not for
arbitrary nonmeager subsets of the space. -/
theorem IsSetBooleanAlgebraOn.baireQuotient_countable_dense
    {T B j m c Q J M C Z O π : V}
    (hSets : IsSetBooleanAlgebraOn (bairePropertySets T) (Topology.space T) j m c)
    (hT : IsTopologicalSpace T) (hCC : HasCountableChoice V)
    (hBasis : IsBasisFor T B) (hCount : B ≤# (ω : V))
    (hQ : IsBooleanAlgebraOn Q J M C Z O)
    (hπ : IsBooleanHomomorphism π (bairePropertySets T) Q j m c ∅ (Topology.space T) J M C Z O)
    (hOnto : range π = Q)
    (hKer : booleanKernel π (bairePropertySets T) Z = meagerSets T ∩ bairePropertySets T) :
    nonzeroBasisQuotientClasses π B Z ≤# (ω : V) ∧
      IsDenseBooleanSubset (nonzeroBasisQuotientClasses π B Z) Q M C Z := by
  have hBSource : B ⊆ bairePropertySets T := fun U hU ↦
    mem_bairePropertySets.mpr (hT.open_hasBaireProperty (hBasis.mem_topology hU))
  have hr : π ↾ B ∈ Q ^ B := restrict_mem_function_of_mapsTo hπ.mem_function
    hBSource (fun U hU ↦ hπ.value_mem (hBSource U hU))
  have hValue U hU : (π ↾ B) ‘ U = π ‘ U :=
    restrict_value_eq_on_domain hπ.mem_function hr hU
  refine ⟨(cardLE_of_subset (show nonzeroBasisQuotientClasses π B Z ⊆ range (π ↾ B)
      from sep_subset)).trans
      (range_cardLE_omega_of_mem_function_of_cardLE_omega hCount hr),
    ⟨?_, ?_, ?_⟩⟩
  · exact subset_trans sep_subset (range_subset_of_mem_function hr)
  · intro hz
    exact (mem_sep_iff.mp hz).2 rfl
  · intro q hq hqNe
    obtain ⟨A, hA, hAq⟩ := function_range_preimage hπ.mem_function (hOnto.symm ▸ hq)
    have hNotA : ¬ IsMeager T A := by
      intro hMeager
      have hAZ := (hSets.quotient_zero_iff_mem hKer hA).mpr (mem_meagerSets.mpr hMeager)
      exact hqNe (hAq.symm.trans hAZ)
    obtain ⟨U, hUB, hNotU, hUA⟩ :=
      (mem_bairePropertySets.mp hA).exists_nonmeager_basis_refinement hT hCC hBasis hCount hNotA
    have hUS := hBSource U hUB
    have hUZ : π ‘ U ≠ Z := by
      intro hZero
      exact hNotU (mem_meagerSets.mp ((hSets.quotient_zero_iff_mem hKer hUS).mp hZero))
    refine ⟨π ‘ U, mem_sep_iff.mpr ⟨?_, hUZ⟩, ?_⟩
    · exact hValue U hUB ▸ value_mem_range hr hUB
    · rw [← hAq]
      exact (hSets.quotient_order_iff_sdiff_mem hQ hπ hKer hUS hA).mpr
        (mem_meagerSets.mpr hUA)

/-- Sigma completeness and the countable dense basis upgrade this quotient
to a complete Boolean algebra, with countable antichains. Countable choice
is explicit; no full choice or maximal-antichain selection is needed.
The properness of the meager ideal is contained in hIdeal. -/
theorem IsSetBooleanAlgebraOn.baireQuotient_complete_of_secondCountable
    {T j m c Q J M C Z O π : V}
    (hSets : IsSetBooleanAlgebraOn (bairePropertySets T) (Topology.space T) j m c)
    (hT : IsTopologicalSpace T) (hSecond : IsSecondCountable T)
    (hCC : HasCountableChoice V)
    (hIdeal : IsSigmaCompleteIdealOn (meagerSets T) (Topology.space T))
    (hQ : IsBooleanAlgebraOn Q J M C Z O)
    (hπ : IsBooleanHomomorphism π (bairePropertySets T) Q j m c ∅ (Topology.space T) J M C Z O)
    (hOnto : range π = Q)
    (hKer : booleanKernel π (bairePropertySets T) Z = meagerSets T ∩ bairePropertySets T) :
    IsCompleteBooleanAlgebraOn Q J M C Z O ∧
      (∀ H, IsBooleanAntichainOn H Q M Z → H ≤# (ω : V)) ∧
      ∃ B, IsBasisFor T B ∧ B ≤# (ω : V) ∧
        nonzeroBasisQuotientClasses π B Z ≤# (ω : V) ∧
        IsDenseBooleanSubset (nonzeroBasisQuotientClasses π B Z) Q M C Z := by
  have hSigmaSets := hT.bairePropertySets_isSigmaAlgebra hCC
  have hSigmaSource := hSets.sigmaComplete hSigmaSets
  have hSigmaKernel : IsSigmaCompleteBooleanIdealOn
      (booleanKernel π (bairePropertySets T) Z) (bairePropertySets T) j m c ∅ (Topology.space T) := by
    rw [hKer]
    exact hSets.sigmaComplete_restricted_ideal hSigmaSets hIdeal
  have hSigmaQ := hπ.sigmaComplete_of_surjective hCC hSigmaSource hQ hOnto hSigmaKernel
  obtain ⟨B, hCount, hBasis⟩ := hSecond.exists_countable_basis
  obtain ⟨hECount, hDense⟩ := hSets.baireQuotient_countable_dense hT hCC hBasis hCount hQ hπ hOnto hKer
  exact ⟨hSigmaQ.complete_of_countable_dense hDense hECount,
    fun H hH ↦ hQ.antichain_countable_of_countable_dense hDense hECount hH,
    B, hBasis, hCount, hECount, hDense⟩

end LO.FirstOrder.SetTheory
