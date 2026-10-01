module

public import Foundation.FirstOrder.SetTheory.CardinalChoice

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Inverting the uniformly chosen injections of initial segments gives Ulam's matrix. -/
noncomputable def ulamCell (c κ α ξ : V) : V :=
  {β ∈ hartogs κ; α ∈ β ∧ (c ‘ (injectionCandidates κ β)) ‘ α = ξ}

@[simp] theorem mem_ulamCell {c κ α ξ β : V} :
    β ∈ ulamCell c κ α ξ ↔ β ∈ hartogs κ ∧ α ∈ β ∧
      (c ‘ (injectionCandidates κ β)) ‘ α = ξ := by
  simp only [ulamCell, mem_sep_iff]

instance ulamCell.definable : ℒₛₑₜ-function₄[V] ulamCell := by
  have hd : ℒₛₑₜ-relation₅[V] (fun A c κ α ξ ↦ ∀ β, β ∈ A ↔
    β ∈ hartogs κ ∧ α ∈ β ∧ (c ‘ (injectionCandidates κ β)) ‘ α = ξ) := by definability
  apply hd.of_iff
  intro v
  change v 0 = ulamCell (v 1) (v 2) (v 3) (v 4) ↔ _
  simp only [mem_ext_iff, mem_ulamCell]

def IsUlamSelector (c κ : V) : Prop :=
  ∀ β ∈ hartogs κ, c ‘ (injectionCandidates κ β) ∈ κ ^ β ∧
    Injective (c ‘ (injectionCandidates κ β))

theorem HasChoice.exists_ulamSelector (hAC : HasChoice V) (κ : V) :
    ∃ c, IsUlamSelector c κ :=
  hAC.exists_uniform_injections (fun _ hβ ↦ cardLE_of_mem_hartogs hβ)

theorem IsUlamSelector.column_disjoint {c κ α γ ξ : V}
    (h : IsUlamSelector c κ) (hne : α ≠ γ) :
    ulamCell c κ α ξ ∩ ulamCell c κ γ ξ = ∅ := by
  apply mem_ext_iff.mpr
  intro β
  constructor
  · intro hβ
    obtain ⟨ha, hg⟩ := mem_inter_iff.mp hβ
    obtain ⟨hb, haβ, hvα⟩ := mem_ulamCell.mp ha
    obtain ⟨_, hgβ, hvγ⟩ := mem_ulamCell.mp hg
    have he := h β hb
    obtain ⟨u, _, hau⟩ := exists_of_mem_function he.1 α haβ
    obtain ⟨v, _, hgv⟩ := exists_of_mem_function he.1 γ hgβ
    have hu := (value_eq_of_kpair_mem he.1 hau).symm.trans hvα
    have hv := (value_eq_of_kpair_mem he.1 hgv).symm.trans hvγ
    exact (hne (he.2 α γ ξ (hu ▸ hau) (hv ▸ hgv))).elim
  · intro hβ; exact (not_mem_empty hβ).elim

theorem IsUlamSelector.row_covers_tail {c κ α β : V}
    (h : IsUlamSelector c κ) (hβ : β ∈ hartogs κ) (hαβ : α ∈ β) :
    ∃ ξ ∈ κ, β ∈ ulamCell c κ α ξ := by
  have he := (h β hβ).1
  exact ⟨(c ‘ (injectionCandidates κ β)) ‘ α,
    range_subset_of_mem_function he _ (value_mem_range he hαβ),
    mem_ulamCell.mpr ⟨hβ, hαβ, rfl⟩⟩

/-- An actual set function on the product of row and column indices. -/
theorem IsUlamSelector.exists_matrix {c κ : V} (_h : IsUlamSelector c κ) :
    ∃ M ∈ (℘ (hartogs κ)) ^ ((hartogs κ) ×ˢ κ),
      ∀ α ∈ hartogs κ, ∀ ξ ∈ κ, M ‘ ⟨α, ξ⟩ₖ = ulamCell c κ α ξ := by
  obtain ⟨M, hM, hg⟩ := graph_exists_mem_function_of_definableFunction
    ((hartogs κ) ×ˢ κ) (℘ (hartogs κ))
    (fun p ↦ ulamCell c κ (kpair.π₁ p) (kpair.π₂ p)) (by
      show ℒₛₑₜ-relation[V] (fun A p ↦ A = ulamCell c κ (kpair.π₁ p) (kpair.π₂ p))
      simp only [mem_ext_iff, mem_ulamCell]
      definability)
    (fun _ _ ↦ mem_power_iff.mpr (fun _ hx ↦ (mem_ulamCell.mp hx).1))
  refine ⟨M, hM, ?_⟩
  intro α hα ξ hξ
  have hv := value_eq_of_kpair_mem hM ((hg _ (kpair_mem_iff.mpr ⟨hα, hξ⟩) _).mpr rfl)
  simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using hv

end LO.FirstOrder.SetTheory
