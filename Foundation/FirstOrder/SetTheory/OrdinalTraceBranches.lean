module

public import Foundation.FirstOrder.SetTheory.OrdinalTraceOrder

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

noncomputable def ordinalTraceBranch (F θ A : V) : V :=
  {p ∈ ordinalTraceNodes F θ; kpair.π₂ p = A ∩ kpair.π₁ p}

instance ordinalTraceBranch.definable : ℒₛₑₜ-function₃[V] ordinalTraceBranch := by
  have hd : ℒₛₑₜ-relation₄[V] (fun B F θ A ↦ ∀ p, p ∈ B ↔
    p ∈ ordinalTraceNodes F θ ∧ kpair.π₂ p = A ∩ kpair.π₁ p) := by definability
  apply hd.of_iff
  intro v
  change v 0 = ordinalTraceBranch (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff, ordinalTraceBranch, mem_sep_iff]

theorem ordinalTraceBranch_node {F θ A α : V} (hθ : IsOrdinal θ) (hA : A ∈ F) (hα : α ∈ θ) :
    ⟨α,A ∩ α⟩ₖ ∈ ordinalTraceBranch F θ A := by
  exact mem_sep_iff.mpr ⟨(kpair_mem_ordinalTraceNodes hθ).mpr
    ⟨hα, mem_ordinalTraces.mpr ⟨A, hA, rfl⟩⟩, by simp⟩

theorem mem_ordinalTraceBranch {F θ A p : V} (hθ : IsOrdinal θ) (hA : A ∈ F) :
    p ∈ ordinalTraceBranch F θ A ↔ ∃ α ∈ θ, p = ⟨α,A ∩ α⟩ₖ := by
  constructor
  · intro hp
    obtain ⟨hp, he⟩ := mem_sep_iff.mp hp
    obtain ⟨α, hα, a, _, rfl⟩ := ordinalTraceNode_components hp
    simp only [kpair.π₁_kpair, kpair.π₂_kpair] at he
    exact ⟨α, hα, by rw [he]⟩
  · rintro ⟨α, hα, rfl⟩
    exact ordinalTraceBranch_node hθ hA hα

theorem ordinalTraceBranch_cardEQ {F θ A : V} (hθ : IsOrdinal θ) (hA : A ∈ F) :
    ordinalTraceBranch F θ A ≋ θ := by
  obtain ⟨e, he, heg⟩ := graph_exists_mem_function_of_definableFunction θ (ordinalTraceBranch F θ A)
    (fun α ↦ ⟨α,A ∩ α⟩ₖ) (by definability) (fun α hα ↦ ordinalTraceBranch_node hθ hA hα)
  have hi : Injective e := by
    intro α β p hαp hβp
    have hα := (mem_of_mem_functions he hαp).1
    have hβ := (mem_of_mem_functions he hβp).1
    have hh := congrArg kpair.π₁ (((heg α hα p).mp hαp).symm.trans ((heg β hβ p).mp hβp))
    simpa only [kpair.π₁_kpair] using hh
  have hr : range e = ordinalTraceBranch F θ A := by
    apply subset_antisymm (range_subset_of_mem_function he)
    intro p hp
    obtain ⟨α, hα, hp⟩ := (mem_ordinalTraceBranch hθ hA).mp hp
    exact mem_range_of_kpair_mem ((heg α hα p).mpr hp)
  exact (CardEQ.of_bijective ⟨he, hi, hr⟩).symm

theorem ordinalTraceBranch_isChain {F θ A : V} (hθ : IsOrdinal θ) (hA : A ∈ F) :
    IsChainOn (ordinalTraceOrder F θ) (ordinalTraceNodes F θ) (ordinalTraceBranch F θ A) := by
  refine ⟨sep_subset, ?_⟩
  intro p hp q hq
  have hpT := (mem_sep_iff.mp hp).1
  have hqT := (mem_sep_iff.mp hq).1
  obtain ⟨α, hα, rfl⟩ := (mem_ordinalTraceBranch hθ hA).mp hp
  obtain ⟨β, hβ, rfl⟩ := (mem_ordinalTraceBranch hθ hA).mp hq
  letI := hθ.of_mem hα
  letI := hθ.of_mem hβ
  rcases IsOrdinal.subset_or_supset (α := α) (β := β) with hh | hh
  · apply Or.inl
    apply kpair_mem_ordinalTraceOrder.mpr
    refine ⟨hpT, hqT, ?_⟩
    simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using
      And.intro hh (trace_inter_restrict (A := A) hh).symm
  · apply Or.inr
    apply kpair_mem_ordinalTraceOrder.mpr
    refine ⟨hqT, hpT, ?_⟩
    simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using
      And.intro hh (trace_inter_restrict (A := A) hh).symm

/-- A chain meeting every tagged level is already maximal. -/
theorem ordinalTraceBranch_isMaximalChain {F θ A : V} (hθ : IsOrdinal θ) (hA : A ∈ F) :
    IsMaximalChainOn (ordinalTraceOrder F θ) (ordinalTraceNodes F θ) (ordinalTraceBranch F θ A) := by
  refine ⟨ordinalTraceBranch_isChain hθ hA, ?_⟩
  intro D hD hsub
  apply subset_antisymm _ hsub
  intro p hp
  obtain ⟨α, hα, a, ha, he⟩ := ordinalTraceNode_components (hD.1 p hp)
  have hc := ordinalTraceBranch_node hθ hA hα
  have hpHeight : kpair.π₁ p = kpair.π₁ ⟨α,A ∩ α⟩ₖ := by rw [he]; simp
  rcases hD.2 p hp _ (hsub _ hc) with hr | hr
  · exact (ordinalTraceOrder_eq_of_same_height hr hpHeight).symm ▸ hc
  · exact (ordinalTraceOrder_eq_of_same_height hr hpHeight.symm) ▸ hc

/-- At a limit height, all membership information is recovered from the branch. -/
theorem ordinalTraceBranch_injective {F θ A B : V} (hθ : IsLimitOrdinal θ)
    (hA : A ∈ F) (hB : B ∈ F) (hAθ : A ⊆ θ) (hBθ : B ⊆ θ)
    (he : ordinalTraceBranch F θ A = ordinalTraceBranch F θ B) : A = B := by
  have hSub : ∀ C ∈ F, ∀ D ∈ F, C ⊆ θ →
      ordinalTraceBranch F θ C = ordinalTraceBranch F θ D → C ⊆ D := by
    intro C hC D hD hCθ hEq x hx
    have hs := hθ.succ_mem (hCθ x hx)
    have hp := hEq ▸ ordinalTraceBranch_node hθ.1 hC hs
    obtain ⟨α, hα, hh⟩ := (mem_ordinalTraceBranch hθ.1 hD).mp hp
    have hTag := congrArg kpair.π₁ hh
    have hTrace := congrArg kpair.π₂ hh
    simp only [kpair.π₁_kpair] at hTag
    simp only [kpair.π₂_kpair, ← hTag] at hTrace
    exact (mem_inter_iff.mp (hTrace ▸ mem_inter_iff.mpr ⟨hx, mem_succ_self x⟩)).1
  exact subset_antisymm (hSub A hA B hB hAθ he) (hSub B hB A hA hBθ he.symm)

end LO.FirstOrder.SetTheory
