module

public import Foundation.FirstOrder.SetTheory.Zorn

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

def IsMaximalChainOn (R T C : V) : Prop :=
  IsChainOn R T C ∧ ∀ D, IsChainOn R T D → C ⊆ D → D = C

instance IsMaximalChainOn.definable : ℒₛₑₜ-relation₃[V] IsMaximalChainOn := by
  unfold IsMaximalChainOn
  definability

theorem IsChainOn.insert_of_comparable {R T C x : V}
    (hC : IsChainOn R T C) (hR : IsPartialOrderOn R T) (hx : x ∈ T)
    (hComp : ∀ y ∈ C, ⟨x,y⟩ₖ ∈ R ∨ ⟨y,x⟩ₖ ∈ R) : IsChainOn R T (insert x C) := by
  refine ⟨fun y hy ↦ (mem_insert.mp hy).elim (fun he ↦ he ▸ hx) (hC.1 y), ?_⟩
  intro a haInsert b hbInsert
  rcases mem_insert.mp haInsert with rfl | haC
  · rcases mem_insert.mp hbInsert with rfl | hbC
    · exact Or.inl (hR.2.1 _ hx)
    · exact hComp b hbC
  · rcases mem_insert.mp hbInsert with rfl | hbC
    · exact (hComp a haC).symm
    · exact hC.2 a haC b hbC

theorem IsMaximalChainOn.mem_of_comparable {R T C x : V}
    (h : IsMaximalChainOn R T C) (hR : IsPartialOrderOn R T) (hx : x ∈ T)
    (hComp : ∀ y ∈ C, ⟨x,y⟩ₖ ∈ R ∨ ⟨y,x⟩ₖ ∈ R) : x ∈ C := by
  have he := h.2 (insert x C) (h.1.insert_of_comparable hR hx hComp)
    (fun y hy ↦ mem_insert.mpr (Or.inr hy))
  exact he ▸ (show x ∈ insert x C from mem_insert.mpr (Or.inl rfl))

theorem IsChainOn.sUnion_of_inclusion_chain {R T H : V}
    (hEach : ∀ C ∈ H, IsChainOn R T C)
    (hComp : ∀ C ∈ H, ∀ D ∈ H, C ⊆ D ∨ D ⊆ C) : IsChainOn R T (⋃ˢ H) := by
  refine ⟨?_, ?_⟩
  · intro x hx
    obtain ⟨C, hC, hxC⟩ := mem_sUnion_iff.mp hx
    exact (hEach C hC).1 x hxC
  · intro x hx y hy
    obtain ⟨C, hC, hxC⟩ := mem_sUnion_iff.mp hx
    obtain ⟨D, hD, hyD⟩ := mem_sUnion_iff.mp hy
    rcases hComp C hC D hD with hCD | hDC
    · exact (hEach D hD).2 x (hCD x hxC) y hyD
    · exact (hEach C hC).2 x hxC y (hDC y hyD)

/-- Zorn's lemma extends any chain, including the empty chain, to a maximal one. -/
theorem IsChainOn.exists_maximal_extension {R T C : V} (h : IsChainOn R T C)
    (hAC : HasChoice V) : ∃ B, IsMaximalChainOn R T B ∧ C ⊆ B := by
  let P := {D ∈ ℘ T; IsChainOn R T D ∧ C ⊆ D}
  have hC : C ∈ P := mem_sep_iff.mpr ⟨mem_power_iff.mpr h.1, h, subset_refl _⟩
  have hBound : ∀ H, IsChainOn (inclusionOrder P) P H →
      ∃ U ∈ P, ∀ D ∈ H, ⟨D,U⟩ₖ ∈ inclusionOrder P := by
    intro H hH
    have hIns := hH.insert_of_comparable (inclusionOrder_isPartialOrderOn P) hC (by
      intro D hD
      exact Or.inl (mem_inclusionOrder.mpr
        ⟨hC, hH.1 _ hD, (mem_sep_iff.mp (hH.1 _ hD)).2.2⟩))
    have hUnion : IsChainOn R T (⋃ˢ insert C H) :=
      IsChainOn.sUnion_of_inclusion_chain
        (fun D hD ↦ (mem_sep_iff.mp (hIns.1 _ hD)).2.1)
        (fun D hD E hE ↦ (hIns.2 D hD E hE).imp
          (fun hh ↦ (mem_inclusionOrder.mp hh).2.2)
          (fun hh ↦ (mem_inclusionOrder.mp hh).2.2))
    have hCU : C ⊆ ⋃ˢ insert C H := subset_sUnion_of_mem (mem_insert.mpr (Or.inl rfl))
    have hU : ⋃ˢ insert C H ∈ P := mem_sep_iff.mpr ⟨mem_power_iff.mpr hUnion.1, hUnion, hCU⟩
    exact ⟨_, hU, fun D hD ↦ mem_inclusionOrder.mpr ⟨hH.1 _ hD, hU,
      subset_sUnion_of_mem (mem_insert.mpr (Or.inr hD))⟩⟩
  obtain ⟨B, hB, hMax⟩ := hAC.hasZorn P (inclusionOrder P) (inclusionOrder_isPartialOrderOn P) hBound
  have hb := (mem_sep_iff.mp hB).2
  refine ⟨B, ⟨hb.1, ?_⟩, hb.2⟩
  intro D hD hBD
  have hd : D ∈ P := mem_sep_iff.mpr ⟨mem_power_iff.mpr hD.1, hD, subset_trans hb.2 hBD⟩
  exact hMax D hd (mem_inclusionOrder.mpr ⟨hB, hd, hBD⟩)

end LO.FirstOrder.SetTheory
