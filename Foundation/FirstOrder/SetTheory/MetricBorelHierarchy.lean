module

public import Foundation.FirstOrder.SetTheory.BorelHierarchyNesting

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- All closures of basis elements whose closures stay inside U form a
countable closed cover. Taking the entire suitable subfamily avoids choice. -/
theorem IsMetricOn.open_eq_countable_union_closed {d X U : V}
    (hd : IsMetricOn d X) (hSecond : IsSecondCountable (metricTopologicalSpace d X))
    (hU : U ∈ Topology.topology (metricTopologicalSpace d X)) :
    ∃ H, H ≤# (ω : V) ∧ U = ⋃ˢ H ∧
      ∀ A ∈ H, IsClosed (metricTopologicalSpace d X) A := by
  let T := metricTopologicalSpace d X
  have hT : IsTopologicalSpace T := metricTopologicalSpace_isTopologicalSpace hd
  obtain ⟨B, hBc, hB⟩ := hSecond.exists_countable_basis
  let S : V := {W ∈ B; closure T W ⊆ U}
  have hSc : S ≤# (ω : V) := (cardLE_of_subset (show S ⊆ B from sep_subset)).trans hBc
  obtain ⟨g, hg, hGraph⟩ := graph_exists_mem_function_of_definableFunction S
    (℘ (Topology.space T)) (fun W ↦ closure T W)
    (Language.DefinableFunction₂.comp (F := closure)
      (Language.DefinableFunction.const T) (Language.DefinableFunction.projection 0))
    (fun W _ ↦ mem_power_iff.mpr (hT.closure_isClosed (A := W)).1)
  refine ⟨range g, range_cardLE_omega_of_mem_function_of_cardLE_omega hSc hg, ?_, ?_⟩
  · apply subset_antisymm
    · intro x hx
      obtain ⟨W, hWB, hxW, hWU, _⟩ :=
        hd.exists_basis_refinement_closure_small hB hU hx (realHalf_pos (V := V))
      have hWS : W ∈ S := mem_sep_iff.mpr ⟨hWB, hWU⟩
      have hxX : x ∈ Topology.space T := hT.member_subset_space hU x hx
      exact mem_sUnion_iff.mpr ⟨closure T W,
        mem_range_of_kpair_mem ((hGraph W hWS _).mpr rfl),
        hT.subset_closure x (mem_inter_iff.mpr ⟨hxW, hxX⟩)⟩
    · intro x hx
      obtain ⟨A, hA, hxA⟩ := mem_sUnion_iff.mp hx
      obtain ⟨W, hWA⟩ := mem_range_iff.mp hA
      have hWS := (mem_of_mem_functions hg hWA).1
      have he := (hGraph W hWS A).mp hWA
      exact (mem_sep_iff.mp hWS).2 x (he ▸ hxA)
  · intro A hA
    obtain ⟨W, hWA⟩ := mem_range_iff.mp hA
    have hWS := (mem_of_mem_functions hg hWA).1
    have he := (hGraph W hWS A).mp hWA
    exact he.symm ▸ hT.closure_isClosed

theorem IsMetricOn.open_subset_borelSigma_first {d X : V}
    (hd : IsMetricOn d X) (hSecond : IsSecondCountable (metricTopologicalSpace d X)) :
    Topology.topology (metricTopologicalSpace d X) ⊆
      borelSigma (metricTopologicalSpace d X) (succ ∅) := by
  intro U hU
  obtain ⟨H, hc, he, hClosed⟩ := hd.open_eq_countable_union_closed hSecond hU
  have hn : succ (∅ : V) ≠ ∅ := by
    intro he
    have hh : (∅ : V) ∈ succ (∅ : V) := by simp
    exact not_mem_empty (he ▸ hh)
  apply (mem_borelSigma_of_nonzero (by infer_instance) hn).mpr
  exact ⟨(metricTopologicalSpace_isTopologicalSpace hd).member_subset_space hU,
    H, hc, he, fun A hA ↦ ⟨∅, by simp, mem_borelPi_zero.mpr (hClosed A hA)⟩⟩

theorem IsPolishMetricOn.open_eq_countable_union_closed {d X U : V}
    (hd : IsPolishMetricOn d X)
    (hU : U ∈ Topology.topology (metricTopologicalSpace d X)) :
    ∃ H, H ≤# (ω : V) ∧ U = ⋃ˢ H ∧
      ∀ A ∈ H, IsClosed (metricTopologicalSpace d X) A :=
  hd.isMetricOn.open_eq_countable_union_closed hd.secondCountable hU

theorem IsPolishMetricOn.borelSigma_mono {d X α β : V}
    (hd : IsPolishMetricOn d X) (hα : IsOrdinal α) (hβ : IsOrdinal β) (hle : α ⊆ β) :
    borelSigma (metricTopologicalSpace d X) α ⊆ borelSigma (metricTopologicalSpace d X) β :=
  borelSigma_mono_of_open_subset_first
    (hd.isMetricOn.open_subset_borelSigma_first hd.secondCountable) hα hβ hle

theorem IsPolishMetricOn.borelPi_mono {d X α β : V}
    (hd : IsPolishMetricOn d X) (hα : IsOrdinal α) (hβ : IsOrdinal β) (hle : α ⊆ β) :
    borelPi (metricTopologicalSpace d X) α ⊆ borelPi (metricTopologicalSpace d X) β :=
  borelPi_mono_of_open_subset_first
    (hd.isMetricOn.open_subset_borelSigma_first hd.secondCountable) hα hβ hle

theorem IsPolishMetricOn.borelSigma_succ {d X α : V}
    (hd : IsPolishMetricOn d X) (hα : IsOrdinal α) :
    borelSigma (metricTopologicalSpace d X) (succ α) =
      countableUnionFamily X (borelPi (metricTopologicalSpace d X) α) := by
  simpa only [space_metricTopologicalSpace] using borelSigma_succ_of_open_subset_first
    (hd.isMetricOn.open_subset_borelSigma_first hd.secondCountable) hα

end LO.FirstOrder.SetTheory
