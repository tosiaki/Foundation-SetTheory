module

public import Foundation.FirstOrder.SetTheory.IndependentFamily

@[expose] public section

namespace LO.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

noncomputable def setPullback (f X A : V) : V := {x ∈ X ; f ‘ x ∈ A}

@[simp] lemma mem_setPullback {f X A x : V} : x ∈ setPullback f X A ↔ x ∈ X ∧ f ‘ x ∈ A := by
  simp only [setPullback, mem_sep_iff]

instance setPullback.definable : ℒₛₑₜ-function₃[V] setPullback := by
  have hd : ℒₛₑₜ-relation₄[V] (fun B f X A ↦ ∀ x, x ∈ B ↔ x ∈ X ∧ f ‘ x ∈ A) := by definability
  apply hd.of_iff
  intro v
  change v 0 = setPullback (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff, mem_setPullback]

lemma setPullback_injective {f X Y A B : V} (hf : Bijective f X Y) (hA : A ⊆ Y) (hB : B ⊆ Y)
    (heq : setPullback f X A = setPullback f X B) : A = B := by
  have hSub : ∀ C D : V, C ⊆ Y → setPullback f X C = setPullback f X D → C ⊆ D := by
    intro C D hC hEq y hy
    have hyR : y ∈ range f := hf.range_eq.symm ▸ hC y hy
    obtain ⟨x, hxy⟩ := mem_range_iff.mp hyR
    have hxX := (mem_of_mem_functions hf.mem_function hxy).1
    have hv := value_eq_of_kpair_mem hf.mem_function hxy
    have hxC : x ∈ setPullback f X C := mem_setPullback.mpr ⟨hxX, hv.symm ▸ hy⟩
    exact hv ▸ (mem_setPullback.mp (hEq ▸ hxC)).2
  exact subset_antisymm (hSub A B hA heq) (hSub B A hB heq.symm)

lemma setPullback_cardEQ {f X Y A : V} (hf : Bijective f X Y) (hA : A ⊆ Y) :
    setPullback f X A ≋ A := by
  obtain ⟨g, hg, hGraph⟩ := graph_exists_mem_function_of_definableFunction
    (setPullback f X A) A (fun x ↦ f ‘ x) (by definability)
    (fun x hx ↦ (mem_setPullback.mp hx).2)
  have hInj : Injective g := by
    intro x y z hx hy
    have hxP := (mem_of_mem_functions hg hx).1
    have hyP := (mem_of_mem_functions hg hy).1
    obtain ⟨u, _, hxu⟩ := exists_of_mem_function hf.mem_function x (mem_setPullback.mp hxP).1
    obtain ⟨v, _, hyv⟩ := exists_of_mem_function hf.mem_function y (mem_setPullback.mp hyP).1
    have heq : u = v := by
      rw [← value_eq_of_kpair_mem hf.mem_function hxu, ← value_eq_of_kpair_mem hf.mem_function hyv]
      exact ((hGraph x hxP z).mp hx).symm.trans ((hGraph y hyP z).mp hy)
    exact hf.injective x y u hxu (heq.symm ▸ hyv)
  have hRange : range g = A := by
    apply subset_antisymm (range_subset_of_mem_function hg)
    intro y hy
    obtain ⟨x, hxy⟩ := mem_range_iff.mp (hf.range_eq.symm ▸ hA y hy)
    have hv := value_eq_of_kpair_mem hf.mem_function hxy
    have hx : x ∈ setPullback f X A := mem_setPullback.mpr
      ⟨(mem_of_mem_functions hf.mem_function hxy).1, hv.symm ▸ hy⟩
    exact mem_range_of_kpair_mem ((hGraph x hx y).mpr hv.symm)
  exact CardEQ.of_bijective ⟨hg, hInj, hRange⟩

noncomputable def pullbackFamily (f X S : V) : V :=
  {B ∈ ℘ X ; ∃ A ∈ S, B = setPullback f X A}

@[simp] lemma mem_pullbackFamily {f X S B : V} :
    B ∈ pullbackFamily f X S ↔ ∃ A ∈ S, B = setPullback f X A := by
  simp only [pullbackFamily, mem_sep_iff, mem_power_iff]
  exact ⟨And.right, fun ⟨A, hA, heq⟩ ↦ ⟨heq ▸ sep_subset, A, hA, heq⟩⟩

lemma pullbackFamily_cardEQ {f X Y S : V} (hf : Bijective f X Y) (hS : ∀ A ∈ S, A ⊆ Y) :
    pullbackFamily f X S ≋ S := by
  obtain ⟨g, hg, hGraph⟩ := graph_exists_mem_function_of_definableFunction S (pullbackFamily f X S)
    (setPullback f X) (by definability) (fun A hA ↦ mem_pullbackFamily.mpr ⟨A, hA, rfl⟩)
  have hInj : Injective g := by
    intro A B C hAC hBC
    have hA := (mem_of_mem_functions hg hAC).1
    have hB := (mem_of_mem_functions hg hBC).1
    exact setPullback_injective hf (hS A hA) (hS B hB)
      (((hGraph A hA C).mp hAC).symm.trans ((hGraph B hB C).mp hBC))
  have hRange : range g = pullbackFamily f X S := by
    apply subset_antisymm (range_subset_of_mem_function hg)
    intro B hB
    obtain ⟨A, hA, rfl⟩ := mem_pullbackFamily.mp hB
    exact mem_range_of_kpair_mem ((hGraph A hA _).mpr rfl)
  exact (CardEQ.of_bijective ⟨hg, hInj, hRange⟩).symm

variable [V ⊧ₘ* 𝗭𝗙]

/-- Independence and full cell size are preserved by a bijective change
of underlying set. This transport itself does not require AC. -/
theorem IsIndependentFamilyOn.pullback {f X Y S : V} (hS : IsIndependentFamilyOn S Y)
    (hf : Bijective f X Y) : IsIndependentFamilyOn (pullbackFamily f X S) X := by
  constructor
  · intro B hB
    obtain ⟨A, _, rfl⟩ := mem_pullbackFamily.mp hB
    exact sep_subset
  · intro P N hP hN hPF hNF hDisj
    let pre : V → V := fun H ↦ {A ∈ S ; setPullback f X A ∈ H}
    have hPre : ∀ A H : V, A ∈ pre H ↔ A ∈ S ∧ setPullback f X A ∈ H := by
      intro A H; simp only [pre, mem_sep_iff]
    have hPreLE : ∀ H : V, pre H ≤# H := by
      intro H
      obtain ⟨g, hg, hGraph⟩ := graph_exists_mem_function_of_definableFunction (pre H) H
        (setPullback f X) (by definability) (fun A hA ↦ ((hPre A H).mp hA).2)
      refine ⟨g, hg, ?_⟩
      intro A B C hAC hBC
      have hA := (mem_of_mem_functions hg hAC).1
      have hB := (mem_of_mem_functions hg hBC).1
      exact setPullback_injective hf (hS.1 A ((hPre A H).mp hA).1) (hS.1 B ((hPre B H).mp hB).1)
        (((hGraph A hA C).mp hAC).symm.trans ((hGraph B hB C).mp hBC))
    have hpreDisj : pre P ∩ pre N = ∅ := by
      apply subset_empty_iff_eq_empty.mp
      intro A hA
      obtain ⟨hAP, hAN⟩ := mem_inter_iff.mp hA
      have hm : setPullback f X A ∈ P ∩ N :=
        mem_inter_iff.mpr ⟨((hPre A P).mp hAP).2, ((hPre A N).mp hAN).2⟩
      exact (not_mem_empty (hDisj ▸ hm)).elim
    have hCell := hS.2 (pre P) (pre N) sep_subset sep_subset
      (hPF.of_cardLE (hPreLE P)) (hNF.of_cardLE (hPreLE N)) hpreDisj
    have heq : independentCell X P N = setPullback f X (independentCell Y (pre P) (pre N)) := by
      ext x
      simp only [mem_independentCell, mem_setPullback]
      constructor
      · rintro ⟨hxX, hpos, hneg⟩
        have hvY : f ‘ x ∈ Y := hf.range_eq ▸ SetTheory.value_mem_range hf.mem_function hxX
        refine ⟨hxX, hvY, ?_, ?_⟩
        · intro A hA
          exact (mem_setPullback.mp (hpos _ ((hPre A P).mp hA).2)).2
        · intro A hA hxA
          exact hneg _ ((hPre A N).mp hA).2 (mem_setPullback.mpr ⟨hxX, hxA⟩)
      · rintro ⟨hxX, _, hpos, hneg⟩
        refine ⟨hxX, ?_, ?_⟩
        · intro B hB
          obtain ⟨A, hA, rfl⟩ := mem_pullbackFamily.mp (hP B hB)
          exact mem_setPullback.mpr ⟨hxX, hpos A ((hPre A P).mpr ⟨hA, hB⟩)⟩
        · intro B hB hxB
          obtain ⟨A, hA, rfl⟩ := mem_pullbackFamily.mp (hN B hB)
          exact hneg A ((hPre A N).mpr ⟨hA, hB⟩) (mem_setPullback.mp hxB).2
    rw [heq]
    exact (setPullback_cardEQ hf (fun x hx ↦ (mem_independentCell.mp hx).1)).trans
      (hCell.trans (CardEQ.of_bijective hf).symm)

end LO.FirstOrder.SetTheory
