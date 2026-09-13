module

public import Foundation.FirstOrder.SetTheory.Pseudointersection

@[expose] public section

namespace LO.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

lemma finite_inter_sUnion {A H : V} (hH : IsFinite H) (hEach : ∀ B ∈ H, IsFinite (A ∩ B)) :
    IsFinite (A ∩ ⋃ˢ H) := by
  have h := finiteSet_induction (P := fun H : V ↦ (∀ B ∈ H, IsFinite (A ∩ B)) → IsFinite (A ∩ ⋃ˢ H))
    (by definability) (by intro _; simpa using (IsFinite.of_mem_ω (V := V) zero_mem_ω)) (by
      intro B H ih hEach
      have hb := hEach B (mem_insert.mpr (Or.inl rfl))
      have hu := ih (fun C hC ↦ hEach C (mem_insert.mpr (Or.inr hC)))
      have he : A ∩ ⋃ˢ insert B H = (A ∩ B) ∪ (A ∩ ⋃ˢ H) := by
        ext x; simp only [mem_inter_iff, mem_sUnion_iff, mem_insert, mem_union_iff]; grind
      rw [he]; exact hb.union hu) hH
  exact h hEach

/-- The successor-stage dichotomy: keep an infinite piece, or thin to
an infinite partial selector when all intersections are finite. -/
theorem exists_infinite_partition_thinning {P A : V} (hP : IsPartitionOn P ω)
    (hAω : A ⊆ (ω : V)) (hAInf : ¬ IsFinite A) :
    ∃ B : V, B ⊆ A ∧ ¬ IsFinite B ∧ ((∃ C ∈ P, B ⊆ C) ∨ IsPartialSelector B P) := by
  by_cases hLarge : ∃ C ∈ P, ¬ IsFinite (A ∩ C)
  · obtain ⟨C, hC, hInf⟩ := hLarge
    exact ⟨A ∩ C, fun x hx ↦ (mem_inter_iff.mp hx).1, hInf,
      Or.inl ⟨C, hC, fun x hx ↦ (mem_inter_iff.mp hx).2⟩⟩
  have hFinite : ∀ C ∈ P, IsFinite (A ∩ C) := by
    intro C hC
    by_contra h
    exact hLarge ⟨C, hC, h⟩
  let H : V := {C ∈ P ; IsNonempty (A ∩ C)}
  let D : V := {x ∈ A ; ∃ C ∈ H, x = ⋂ˢ (A ∩ C)}
  have hMin : ∀ C ∈ H, ⋂ˢ (A ∩ C) ∈ A ∩ C := by
    intro C hC
    letI := (mem_sep_iff.mp hC).2
    exact IsOrdinal.sInter_mem (fun n hn ↦ IsOrdinal.nat (hAω n (mem_inter_iff.mp hn).1))
  have hDA : D ⊆ A := sep_subset
  have hSel : IsPartialSelector D P := by
    intro B hB x hx y hy
    obtain ⟨hxD, hxB⟩ := mem_inter_iff.mp hx
    obtain ⟨hyD, hyB⟩ := mem_inter_iff.mp hy
    obtain ⟨_, C, hC, hx⟩ := mem_sep_iff.mp hxD
    obtain ⟨_, E, hE, hy⟩ := mem_sep_iff.mp hyD
    have hxC : x ∈ C := hx.symm ▸ (mem_inter_iff.mp (hMin C hC)).2
    have hyE : y ∈ E := hy.symm ▸ (mem_inter_iff.mp (hMin E hE)).2
    have hCB := hP.eq_of_common_mem (mem_sep_iff.mp hC).1 hB hxC hxB
    have hEB := hP.eq_of_common_mem (mem_sep_iff.mp hE).1 hB hyE hyB
    calc
      x = ⋂ˢ (A ∩ B) := hx.trans (congrArg (fun C ↦ ⋂ˢ (A ∩ C)) hCB)
      _ = y := (hy.trans (congrArg (fun E ↦ ⋂ˢ (A ∩ E)) hEB)).symm
  refine ⟨D, hDA, ?_, Or.inr hSel⟩
  intro hDFin
  have hHF : IsFinite H := by
    obtain ⟨g, hg, hGraph⟩ := graph_exists_mem_function_of_definableFunction H D
      (fun C ↦ ⋂ˢ (A ∩ C)) (by definability) (by
        intro C hC
        exact mem_sep_iff.mpr ⟨(mem_inter_iff.mp (hMin C hC)).1, C, hC, rfl⟩)
    apply hDFin.of_cardLE
    refine ⟨g, hg, ?_⟩
    intro C E x hxC hxE
    have hC := (mem_of_mem_functions hg hxC).1
    have hE := (mem_of_mem_functions hg hxE).1
    have hxCeq := (hGraph C hC x).mp hxC
    have hxEeq := (hGraph E hE x).mp hxE
    exact hP.eq_of_common_mem (mem_sep_iff.mp hC).1 (mem_sep_iff.mp hE).1
      (hxCeq.symm ▸ (mem_inter_iff.mp (hMin C hC)).2)
      (hxEeq.symm ▸ (mem_inter_iff.mp (hMin E hE)).2)
  have hFin := finite_inter_sUnion hHF (fun C hC ↦ hFinite C (mem_sep_iff.mp hC).1)
  apply hAInf (IsFinite.of_subset ?_ hFin)
  intro x hxA
  obtain ⟨C, hCP, hxC⟩ := mem_sUnion_iff.mp (hP.2.1.symm ▸ hAω x hxA)
  exact mem_inter_iff.mpr ⟨hxA, mem_sUnion_iff.mpr
    ⟨C, mem_sep_iff.mpr ⟨hCP, ⟨x, mem_inter_iff.mpr ⟨hxA, hxC⟩⟩⟩, hxC⟩⟩

end LO.FirstOrder.SetTheory
