module

public import Foundation.FirstOrder.SetTheory.RationalSequenceSuccessor

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

noncomputable def rationalSuccessorLevel (A α : V) : V :=
  {g ∈ (rationals : V) ^ succ α;
    ∃ f ∈ A, ∃ s ∈ (rationals : V), IsRationalUpperBound f s ∧
      g = rationalSequenceAppend f α s}

theorem mem_rationalSuccessorLevel {g A α : V} :
    g ∈ rationalSuccessorLevel A α ↔
      g ∈ (rationals : V) ^ succ α ∧
      ∃ f ∈ A, ∃ s ∈ (rationals : V), IsRationalUpperBound f s ∧
        g = rationalSequenceAppend f α s := mem_sep_iff

theorem rationalSuccessorLevel_increasing {A α g : V}
    (hA : ∀ f ∈ A, IsIncreasingRationalSequence f α)
    (hg : g ∈ rationalSuccessorLevel A α) :
    IsIncreasingRationalSequence g (succ α) := by
  obtain ⟨_, f, hf, s, _, hs, rfl⟩ := mem_rationalSuccessorLevel.mp hg
  exact (hA f hf).append hs

theorem rationalSuccessorLevel_restrict {A α g : V}
    (hA : ∀ f ∈ A, IsIncreasingRationalSequence f α)
    (hg : g ∈ rationalSuccessorLevel A α) : (g ↾ α) ∈ A := by
  obtain ⟨_, f, hf, s, _, _, rfl⟩ := mem_rationalSuccessorLevel.mp hg
  rw [rationalSequenceAppend_restrict (hA f hf).2.1]
  exact hf

theorem rationalSuccessorLevel_extends {A α f q : V}
    (hf : f ∈ A) (h : IsIncreasingRationalSequence f α)
    (hq : HasRationalHeadroom f q) :
    ∃ g ∈ rationalSuccessorLevel A α, f ⊆ g ∧ HasRationalHeadroom g q := by
  obtain ⟨s, hs, hfs, hg, hb⟩ := h.exists_append_with_headroom hq
  refine ⟨rationalSequenceAppend f α s,
    mem_rationalSuccessorLevel.mpr ⟨hg.2.1, f, hf, s, hs, hfs, rfl⟩, ?_, hb⟩
  exact fun x hx ↦ mem_insert.mpr (Or.inr hx)

/-- The entire successor level is countable without using object-level choice. -/
theorem rationalSuccessorLevel_countable {A α : V}
    (hA : ∀ f ∈ A, f ∈ (rationals : V) ^ α) (hc : A ≤# (ω : V)) :
    rationalSuccessorLevel A α ≤# (ω : V) := by
  let F : V → V := fun p ↦ rationalSequenceAppend (kpair.π₁ p) α (kpair.π₂ p)
  have hd : ℒₛₑₜ-function₁[V] F := by unfold F; definability
  have hm : ∀ p ∈ A ×ˢ (rationals : V), F p ∈ (rationals : V) ^ succ α := by
    intro p hp
    obtain ⟨f, hf, s, hs, rfl⟩ := mem_prod_iff.mp hp
    simpa [F] using rationalSequenceAppend_mem_function (hA f hf) hs
  obtain ⟨e, he, hGraph⟩ := graph_exists_mem_function_of_definableFunction
    (A ×ˢ (rationals : V)) ((rationals : V) ^ succ α) F hd hm
  have hsub : rationalSuccessorLevel A α ⊆ range e := by
    intro g hg
    obtain ⟨_, f, hf, s, hs, _, rfl⟩ := mem_rationalSuccessorLevel.mp hg
    refine mem_range_iff.mpr ⟨⟨f,s⟩ₖ, ?_⟩
    apply (hGraph _ (kpair_mem_iff.mpr ⟨hf, hs⟩) _).mpr
    simp [F]
  have hp : A ×ˢ (rationals : V) ≤# (ω : V) :=
    (CardLE.prod hc rationals_cardEQ_omega.le).trans
      (prod_cardEQ_self_of_isCardinal_of_ω_subset (isCardinal_ω (V := V))
        (fun x hx ↦ hx)).le
  exact (cardLE_of_subset hsub).trans
    (range_cardLE_omega_of_mem_function_of_cardLE_omega hp he)

end LO.FirstOrder.SetTheory
