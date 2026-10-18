module

public import Foundation.FirstOrder.SetTheory.BorelHierarchyExhaustion
public import Foundation.FirstOrder.SetTheory.UltrafilterPushforward

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- An internal function between the underlying spaces which pulls open
sets back to open sets. Space axioms are supplied separately. -/
def IsContinuousMap (f S T : V) : Prop :=
  f ∈ (Topology.space T) ^ (Topology.space S) ∧
    ∀ U ∈ Topology.topology T, filterPreimage f (Topology.space S) U ∈ Topology.topology S

instance IsContinuousMap.definable : ℒₛₑₜ-relation₃[V] IsContinuousMap := by
  unfold IsContinuousMap
  definability

theorem filterPreimage_complement {f X Y A : V} (hf : f ∈ Y ^ X) :
    filterPreimage f X (Y \ A) = X \ filterPreimage f X A := by
  ext x
  simp only [mem_filterPreimage, mem_sdiff_iff]
  have hv : x ∈ X → f ‘ x ∈ Y :=
    fun hx ↦ range_subset_of_mem_function hf _ (value_mem_range hf hx)
  tauto

/-- Continuous inverse images preserve each additive level, without choice. -/
theorem IsContinuousMap.borelSigma_preimage {f S T α A : V}
    (hf : IsContinuousMap f S T) (hα : IsOrdinal α) (hA : A ∈ borelSigma T α) :
    filterPreimage f (Topology.space S) A ∈ borelSigma S α := by
  have hall : ∀ α : Ordinal V, ∀ A ∈ borelSigma T α.val,
      filterPreimage f (Topology.space S) A ∈ borelSigma S α.val := by
    apply transfinite_induction
      (P := fun α ↦ ∀ A ∈ borelSigma T α,
        filterPreimage f (Topology.space S) A ∈ borelSigma S α) (by definability)
    intro α ih A hA
    by_cases hz : α.val = ∅
    · rw [hz, borelSigma_zero] at hA ⊢
      exact hf.2 A hA
    obtain ⟨_, K, hc, he, hK⟩ := (mem_borelSigma_of_nonzero α.ordinal hz).mp hA
    obtain ⟨g, hg, hGraph⟩ := graph_exists_mem_function_of_definableFunction K
      (℘ (Topology.space S)) (fun B ↦ filterPreimage f (Topology.space S) B)
      (Language.DefinableFunction₃.comp (F := filterPreimage)
        (Language.DefinableFunction.const f) (Language.DefinableFunction.const (Topology.space S))
        (Language.DefinableFunction.projection 0))
      (fun _ _ ↦ mem_power_iff.mpr (fun x hx ↦ (mem_filterPreimage.mp hx).1))
    have hEq : filterPreimage f (Topology.space S) A = ⋃ˢ range g := by
      ext x
      constructor
      · intro hx
        obtain ⟨hxS, hxA⟩ := mem_filterPreimage.mp hx
        rw [he] at hxA
        obtain ⟨B, hB, hxB⟩ := mem_sUnion_iff.mp hxA
        exact mem_sUnion_iff.mpr ⟨filterPreimage f (Topology.space S) B,
          mem_range_of_kpair_mem ((hGraph B hB _).mpr rfl), mem_filterPreimage.mpr ⟨hxS, hxB⟩⟩
      · intro hx
        obtain ⟨C, hC, hxC⟩ := mem_sUnion_iff.mp hx
        obtain ⟨B, hBC⟩ := mem_range_iff.mp hC
        have hB := (mem_of_mem_functions hg hBC).1
        have hEqC := (hGraph B hB C).mp hBC
        obtain ⟨hxS, hxB⟩ := mem_filterPreimage.mp (hEqC ▸ hxC)
        apply mem_filterPreimage.mpr
        refine ⟨hxS, ?_⟩
        rw [he]
        exact mem_sUnion_iff.mpr ⟨B, hB, hxB⟩
    apply (mem_borelSigma_of_nonzero α.ordinal hz).mpr
    refine ⟨fun x hx ↦ (mem_filterPreimage.mp hx).1, range g,
      range_cardLE_omega_of_mem_function_of_cardLE_omega hc hg, hEq, ?_⟩
    intro C hC
    obtain ⟨B, hBC⟩ := mem_range_iff.mp hC
    have hB := (mem_of_mem_functions hg hBC).1
    obtain ⟨β, hβ, hBp⟩ := hK B hB
    have hEqC := (hGraph B hB C).mp hBC
    refine ⟨β, hβ, ?_⟩
    rw [hEqC, mem_borelPi]
    refine ⟨fun x hx ↦ (mem_filterPreimage.mp hx).1, ?_⟩
    rw [← filterPreimage_complement hf.1]
    exact ih ⟨β, α.ordinal.of_mem hβ⟩ (Ordinal.lt_def.mpr hβ) _ (mem_borelPi.mp hBp).2
  exact hall ⟨α, hα⟩ A hA

theorem IsContinuousMap.borelPi_preimage {f S T α A : V}
    (hf : IsContinuousMap f S T) (hα : IsOrdinal α) (hA : A ∈ borelPi T α) :
    filterPreimage f (Topology.space S) A ∈ borelPi S α := by
  apply mem_borelPi.mpr
  refine ⟨fun x hx ↦ (mem_filterPreimage.mp hx).1, ?_⟩
  rw [← filterPreimage_complement hf.1]
  exact hf.borelSigma_preimage hα (mem_borelPi.mp hA).2

/-- A direct consequence of the countable-rank exhaustion theorem. The
level-preservation theorems above themselves do not assume countable choice. -/
theorem IsContinuousMap.borel_preimage (hCC : HasCountableChoice V) {f S T A : V}
    (hf : IsContinuousMap f S T) (hS : IsTopologicalSpace S) (hT : IsTopologicalSpace T)
    (hA : A ∈ borelSets T) : filterPreimage f (Topology.space S) A ∈ borelSets S := by
  obtain ⟨α, hα, hAα⟩ := (hT.mem_borelSets_iff_exists_sigma hCC).mp hA
  have ho := (hartogs_isOrdinal (ω : V)).of_mem hα
  exact hS.borelSigma_subset_borelSets ho _ (hf.borelSigma_preimage ho hAα)

end LO.FirstOrder.SetTheory
