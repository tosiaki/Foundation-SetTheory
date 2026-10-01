module

public import Foundation.FirstOrder.SetTheory.IdealSmallSets

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

def NatEventuallyLE (f g : V) : Prop :=
  ∃ m ∈ (ω : V), ∀ n ∈ (ω : V), m ⊆ n → f ‘ n ⊆ g ‘ n

def NatEventuallyLT (f g : V) : Prop :=
  ∃ m ∈ (ω : V), ∀ n ∈ (ω : V), m ⊆ n → f ‘ n ∈ g ‘ n

instance NatEventuallyLE.definable : ℒₛₑₜ-relation[V] NatEventuallyLE := by
  unfold NatEventuallyLE; definability
instance NatEventuallyLT.definable : ℒₛₑₜ-relation[V] NatEventuallyLT := by
  unfold NatEventuallyLT; definability

/-- Nondecreasing modulo finite error, and strictly eventually dominating every real. -/
def IsNatDominatingScale (F κ : V) : Prop :=
  F ∈ ((ω : V) ^ (ω : V)) ^ κ ∧
  (∀ α ∈ κ, ∀ β ∈ κ, α ∈ β → NatEventuallyLE (F ‘ α) (F ‘ β)) ∧
  ∀ g ∈ (ω : V) ^ (ω : V), ∃ α ∈ κ, NatEventuallyLT g (F ‘ α)

instance IsNatDominatingScale.definable : ℒₛₑₜ-relation[V] IsNatDominatingScale := by
  unfold IsNatDominatingScale; definability

noncomputable def scaleBoundedIndices (F κ g : V) : V :=
  {α ∈ κ; ∀ n ∈ (ω : V), (F ‘ α) ‘ n ⊆ g ‘ n}

@[simp] theorem mem_scaleBoundedIndices {F κ g α : V} :
    α ∈ scaleBoundedIndices F κ g ↔ α ∈ κ ∧ ∀ n ∈ (ω : V), (F ‘ α) ‘ n ⊆ g ‘ n := by
  simp only [scaleBoundedIndices, mem_sep_iff]

theorem IsNatDominatingScale.bounded_indices_subset_initial {F κ g : V}
    (h : IsNatDominatingScale F κ) (hκ : IsOrdinal κ) (hg : g ∈ (ω : V) ^ (ω : V)) :
    ∃ α ∈ κ, scaleBoundedIndices F κ g ⊆ succ α := by
  obtain ⟨α, hα, m, hm, hdom⟩ := h.2.2 g hg
  refine ⟨α, hα, ?_⟩
  intro β hβ
  obtain ⟨hβκ, hbound⟩ := mem_scaleBoundedIndices.mp hβ
  letI := hκ.of_mem hα
  letI := hκ.of_mem hβκ
  rcases IsOrdinal.mem_trichotomy (α := β) (β := α) with hlt | he | hgt
  · exact mem_succ_iff.mpr (Or.inr hlt)
  · exact mem_succ_iff.mpr (Or.inl he)
  · obtain ⟨k, hk, hinc⟩ := h.2.1 α hα β hβκ hgt
    have hbad (n : V) (hn : n ∈ (ω : V)) (hmn : m ⊆ n) (hkn : k ⊆ n) : False :=
      mem_irrefl (g ‘ n) (hbound n hn _ (hinc n hn hkn _ (hdom n hn hmn)))
    letI := IsOrdinal.ω.of_mem hm
    letI := IsOrdinal.ω.of_mem hk
    rcases IsOrdinal.subset_or_supset (α := m) (β := k) with hmk | hkm
    · exact (hbad k hk hmk (subset_refl k)).elim
    · exact (hbad m hm (subset_refl m) hkm).elim

theorem IsNatDominatingScale.bounded_indices_null {F κ g I : V}
    (h : IsNatDominatingScale F κ) (hκ : IsCardinal κ) (hω : (ω : V) ⊆ κ)
    (hg : g ∈ (ω : V) ^ (ω : V)) (hI : IsCardinalCompleteIdealOn I κ κ)
    (hs : ∀ x ∈ κ, ({x} : V) ∈ I) (hAC : HasChoice V) :
    scaleBoundedIndices F κ g ∈ I := by
  obtain ⟨α, hα, hsub⟩ := h.bounded_indices_subset_initial hκ.1 hg
  have hsa := (isLimitOrdinal_of_isCardinal_of_ω_subset hκ hω).succ_mem hα
  have hle := cardLE_of_subset (hκ.1.transitive _ hsa)
  have hsmall : succ α <# κ := ⟨hle, fun hh ↦ hκ.2 _ hsa ⟨hle, hh⟩⟩
  exact hI.1.downward _ (hI.small_set_mem hAC hs (hκ.1.transitive _ hsa) hsmall) _ hsub

end LO.FirstOrder.SetTheory
