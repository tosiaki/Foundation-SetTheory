module

public import Foundation.FirstOrder.SetTheory.StrongLimitSmallPowers
public import Foundation.FirstOrder.SetTheory.FinitePartitionRelation
public import Foundation.FirstOrder.SetTheory.PrefixBranches

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A node at alpha records colors to a single point beta at or above alpha. -/
noncomputable def pairColorLevel (c C κ α : V) : V :=
  {f ∈ C ^ α; ∃ β ∈ κ, α ⊆ β ∧ ∀ γ ∈ α, f ‘ γ = c ‘ (insert γ ({β} : V))}

@[simp] theorem mem_pairColorLevel {c C κ α f : V} :
    f ∈ pairColorLevel c C κ α ↔ f ∈ C ^ α ∧
      ∃ β ∈ κ, α ⊆ β ∧ ∀ γ ∈ α, f ‘ γ = c ‘ (insert γ ({β} : V)) := mem_sep_iff

instance pairColorLevel.definable : ℒₛₑₜ-function₄[V] pairColorLevel := by
  have hd : ℒₛₑₜ-relation₅[V] (fun L c C κ α ↦ ∀ f, f ∈ L ↔ f ∈ C ^ α ∧
    ∃ β ∈ κ, α ⊆ β ∧ ∀ γ ∈ α, f ‘ γ = c ‘ (insert γ ({β} : V))) := by definability
  apply hd.of_iff
  intro v
  change v 0 = pairColorLevel (v 1) (v 2) (v 3) (v 4) ↔ _
  simp only [mem_ext_iff, mem_pairColorLevel]

theorem pairColorLevel_nonempty {c C κ α : V} (hκ : IsOrdinal κ)
    (hc : c ∈ C ^ subsetsOfCardinality κ 2) (hα : α ∈ κ) :
    IsNonempty (pairColorLevel c C κ α) := by
  obtain ⟨f, hf, hg⟩ := graph_exists_mem_function_of_definableFunction α C
    (fun γ ↦ c ‘ (insert γ ({α} : V))) (by definability) (by
      intro γ hγ
      have hp := pair_mem_subsetsOfCardinality_two (hκ.transitive _ hα _ hγ) hα
        (fun hh ↦ mem_irrefl α (hh ▸ hγ))
      exact range_subset_of_mem_function hc _ (value_mem_range hc hp))
  exact ⟨f, mem_pairColorLevel.mpr ⟨hf, α, hα, subset_refl _,
    fun γ hγ ↦ value_eq_of_kpair_mem hf ((hg γ hγ _).mpr rfl)⟩⟩

theorem pairColorLevel_restrict {c C κ α β f : V}
    (hf : f ∈ pairColorLevel c C κ α) (hβ : β ⊆ α) :
    f ↾ β ∈ pairColorLevel c C κ β := by
  obtain ⟨hf, γ, hγκ, hαγ, hval⟩ := mem_pairColorLevel.mp hf
  refine mem_pairColorLevel.mpr ⟨restrict_mem_function_of_subset hf hβ,
    γ, hγκ, subset_trans hβ hαγ, ?_⟩
  intro i hi
  exact (restrict_value_eq_of_mem_function hf hβ hi).trans (hval i (hβ i hi))

theorem pairColorLevel_small {c C κ α : V} (hκ : IsStrongLimitCardinal κ)
    (hAC : HasChoice V) (hC : C <# κ) (hα : α ∈ κ) :
    pairColorLevel c C κ α <# κ := by
  have hp := hκ.small_power_ordinal hAC hC hα
  have hs : pairColorLevel c C κ α ⊆ C ^ α := sep_subset
  exact ⟨(cardLE_of_subset hs).trans hp.1, fun hh ↦ hp.2 (hh.trans (cardLE_of_subset hs))⟩

/-- All profiles, with domains below kappa, as a single set of functions. -/
noncomputable def pairColorNodes (c C κ : V) : V :=
  {f ∈ ℘ (κ ×ˢ C); ∃ α ∈ κ, f ∈ pairColorLevel c C κ α}

@[simp] theorem mem_pairColorNodes {c C κ f : V} (hκ : IsOrdinal κ) :
    f ∈ pairColorNodes c C κ ↔ ∃ α ∈ κ, f ∈ pairColorLevel c C κ α := by
  constructor
  · exact fun hh ↦ (mem_sep_iff.mp hh).2
  · rintro ⟨α, hα, hf⟩
    refine mem_sep_iff.mpr ⟨mem_power_iff.mpr ?_, α, hα, hf⟩
    intro p hp
    obtain ⟨i, hi, a, ha, rfl⟩ := mem_prod_iff.mp
      (subset_prod_of_mem_function (mem_pairColorLevel.mp hf).1 p hp)
    exact kpair_mem_iff.mpr ⟨hκ.transitive _ hα _ hi, ha⟩

instance pairColorNodes.definable : ℒₛₑₜ-function₃[V] pairColorNodes := by
  have hd : ℒₛₑₜ-relation₄[V] (fun T c C κ ↦ ∀ f, f ∈ T ↔
    f ∈ ℘ (κ ×ˢ C) ∧ ∃ α ∈ κ, f ∈ pairColorLevel c C κ α) := by definability
  apply hd.of_iff
  intro v
  change v 0 = pairColorNodes (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff, pairColorNodes, mem_sep_iff]

theorem pairColorNode_spec {c C κ f : V} (hκ : IsOrdinal κ)
    (hf : f ∈ pairColorNodes c C κ) :
    domain f ∈ κ ∧ f ∈ pairColorLevel c C κ (domain f) := by
  obtain ⟨α, hα, hf⟩ := (mem_pairColorNodes hκ).mp hf
  rw [domain_eq_of_mem_function (mem_pairColorLevel.mp hf).1]
  exact ⟨hα, hf⟩

theorem pairColorNode_restrict {c C κ f α : V} (hκ : IsOrdinal κ)
    (hf : f ∈ pairColorNodes c C κ) (hα : α ∈ domain f) :
    f ↾ α ∈ pairColorNodes c C κ := by
  have hn := pairColorNode_spec hκ hf
  exact (mem_pairColorNodes hκ).mpr ⟨α, hκ.transitive _ hn.1 _ hα,
    pairColorLevel_restrict hn.2 ((hκ.of_mem hn.1).transitive _ hα)⟩

end LO.FirstOrder.SetTheory
