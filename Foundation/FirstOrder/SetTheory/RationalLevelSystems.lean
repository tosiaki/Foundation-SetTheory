module

public import Foundation.FirstOrder.SetTheory.RationalLimitLevels
public import Foundation.FirstOrder.SetTheory.RationalSuccessorLevels

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

def IsBoundedRationalLevel (A α : V) : Prop :=
  A ≤# (ω : V) ∧ IsNonempty A ∧
    ∀ f ∈ A, IsIncreasingRationalSequence f α ∧ ∃ q, HasRationalHeadroom f q

instance IsBoundedRationalLevel.definable : ℒₛₑₜ-relation[V] IsBoundedRationalLevel := by
  unfold IsBoundedRationalLevel
  definability

/-- The invariant on a partial sequence of levels, before the next level is added. -/
def IsRationalLevelSystem (F θ : V) : Prop :=
  IsOrdinal θ ∧ IsFunction F ∧ domain F = θ ∧
    (∀ α ∈ θ, IsBoundedRationalLevel (F ‘ α) α) ∧
    (∀ α ∈ θ, ∀ β ∈ α, ∀ f ∈ F ‘ α, (f ↾ β) ∈ F ‘ β) ∧
    ∀ β ∈ θ, ∀ α ∈ β, ∀ f ∈ F ‘ α, ∀ q, HasRationalHeadroom f q →
      ∃ g ∈ F ‘ β, f ⊆ g ∧ HasRationalHeadroom g q

instance IsRationalLevelSystem.definable : ℒₛₑₜ-relation[V] IsRationalLevelSystem := by
  unfold IsRationalLevelSystem
  definability

theorem IsRationalLevelSystem.mem_function {F θ : V} (h : IsRationalLevelSystem F θ) :
    F ∈ (range F) ^ θ := family_mem_function h.2.1 h.2.2.1

theorem IsRationalLevelSystem.level {F θ α : V} (h : IsRationalLevelSystem F θ)
    (hα : α ∈ θ) : IsBoundedRationalLevel (F ‘ α) α := h.2.2.2.1 α hα

theorem IsRationalLevelSystem.mem_union_iff {F θ f : V} (h : IsRationalLevelSystem F θ) :
    f ∈ ⋃ˢ range F ↔ ∃ α ∈ θ, f ∈ F ‘ α := by
  constructor
  · intro hf
    obtain ⟨A, hA, hfA⟩ := mem_sUnion_iff.mp hf
    obtain ⟨α, hαA⟩ := mem_range_iff.mp hA
    exact ⟨α, (mem_of_mem_functions h.mem_function hαA).1,
      (value_eq_of_kpair_mem h.mem_function hαA).symm ▸ hfA⟩
  · rintro ⟨α, hα, hf⟩
    exact mem_sUnion_iff.mpr ⟨F ‘ α, value_mem_range h.mem_function hα, hf⟩

theorem IsRationalLevelSystem.union_node {F θ f : V} (h : IsRationalLevelSystem F θ)
    (hf : f ∈ ⋃ˢ range F) :
    IsIncreasingRationalSequence f (domain f) ∧ domain f ∈ θ ∧
      f ∈ F ‘ (domain f) ∧ ∃ q, HasRationalHeadroom f q := by
  obtain ⟨α, hα, hf⟩ := h.mem_union_iff.mp hf
  have hs := (h.level hα).2.2 f hf
  rw [domain_eq_of_mem_function hs.1.2.1]
  exact ⟨hs.1, hα, hf, hs.2⟩

theorem IsRationalLevelSystem.union_countable {F θ : V} (h : IsRationalLevelSystem F θ)
    (hAC : HasChoice V) (hc : θ ≤# (ω : V)) : ⋃ˢ range F ≤# (ω : V) := by
  apply hAC.sUnion_cardLE_of_bound isCardinal_ω (subset_refl _)
    (range_cardLE_omega_of_mem_function_of_cardLE_omega hc h.mem_function)
  intro A hA
  obtain ⟨α, hαA⟩ := mem_range_iff.mp hA
  have hα := (mem_of_mem_functions h.mem_function hαA).1
  exact (value_eq_of_kpair_mem h.mem_function hαA) ▸ (h.level hα).1

theorem IsRationalLevelSystem.union_restrict {F θ f β : V} (h : IsRationalLevelSystem F θ)
    (hf : f ∈ ⋃ˢ range F) (hβ : β ∈ domain f) : (f ↾ β) ∈ ⋃ˢ range F := by
  have hn := h.union_node hf
  exact h.mem_union_iff.mpr ⟨β, h.1.transitive _ hn.2.1 _ hβ,
    h.2.2.2.2.1 _ hn.2.1 β hβ f hn.2.2.1⟩

/-- At a limit, the old levels provide arbitrarily long bounded extensions. -/
theorem IsRationalLevelSystem.union_extends {F θ f q i : V}
    (h : IsRationalLevelSystem F θ) (hl : IsLimitOrdinal θ)
    (hf : f ∈ ⋃ˢ range F) (hq : HasRationalHeadroom f q) (hi : i ∈ θ) :
    ∃ g ∈ ⋃ˢ range F, f ⊆ g ∧ i ∈ domain g ∧ HasRationalHeadroom g q := by
  have hn := h.union_node hf
  rcases h.1.trichotomy i hi (domain f) hn.2.1 with hid | he | hdi
  · exact ⟨f, hf, subset_refl _, hid, hq⟩
  · have hs := hl.succ_mem hn.2.1
    obtain ⟨g, hg, hfg, hgq⟩ := h.2.2.2.2.2 _ hs _ (mem_succ_self _) f hn.2.2.1 q hq
    have hd := domain_eq_of_mem_function ((h.level hs).2.2 g hg).1.2.1
    exact ⟨g, h.mem_union_iff.mpr ⟨_, hs, hg⟩, hfg, by rw [hd, he]; exact mem_succ_self _, hgq⟩
  · have hs := hl.succ_mem hi
    obtain ⟨g, hg, hfg, hgq⟩ := h.2.2.2.2.2 _ hs _ (mem_succ_iff.mpr (Or.inr hdi))
      f hn.2.2.1 q hq
    have hd := domain_eq_of_mem_function ((h.level hs).2.2 g hg).1.2.1
    exact ⟨g, h.mem_union_iff.mpr ⟨_, hs, hg⟩, hfg, by rw [hd]; exact mem_succ_self _, hgq⟩

/-- The next limit level has exact restrictions in every earlier level. -/
theorem IsRationalLevelSystem.exists_limit_level {F θ : V} (h : IsRationalLevelSystem F θ)
    (hAC : HasChoice V) (hl : IsLimitOrdinal θ) (hc : θ ≤# (ω : V)) :
    ∃ A, IsBoundedRationalLevel A θ ∧
      (∀ f ∈ A, ∀ β ∈ θ, (f ↾ β) ∈ F ‘ β) ∧
      ∀ α ∈ θ, ∀ f ∈ F ‘ α, ∀ q, HasRationalHeadroom f q →
        ∃ g ∈ A, f ⊆ g ∧ HasRationalHeadroom g q := by
  obtain ⟨A, hA, hNodes, hExt⟩ := exists_countable_rational_limit_level_of_countable
    hAC hl hc (h.union_countable hAC hc)
    (fun f hf ↦ (h.union_node hf).1)
    (fun f hf ↦ h.1.transitive _ (h.union_node hf).2.1)
    (fun f hf β hβ ↦ h.union_restrict hf hβ)
    (fun f hf q hq i hi ↦ h.union_extends hl hf hq hi)
  have hNon : IsNonempty A := by
    obtain ⟨α, hα⟩ := ne_empty_iff_isNonempty.mp hl.2.1
    obtain ⟨f, hf⟩ := (h.level hα).2.1
    obtain ⟨q, hq⟩ := ((h.level hα).2.2 f hf).2
    obtain ⟨g, hg, _⟩ := hExt f (h.mem_union_iff.mpr ⟨α, hα, hf⟩) q hq
    exact ⟨g, hg⟩
  refine ⟨A, ⟨hA, hNon, fun f hf ↦ ⟨(hNodes f hf).1, (hNodes f hf).2.1⟩⟩, ?_, ?_⟩
  · intro f hf β hβ
    have hn := h.union_node ((hNodes f hf).2.2 β hβ)
    have hd := domain_eq_of_mem_function
      (restrict_mem_function_of_subset (hNodes f hf).1.2.1 (h.1.transitive _ hβ))
    simpa only [hd] using hn.2.2.1
  · intro α hα f hf q hq
    exact hExt f (h.mem_union_iff.mpr ⟨α, hα, hf⟩) q hq

end LO.FirstOrder.SetTheory
