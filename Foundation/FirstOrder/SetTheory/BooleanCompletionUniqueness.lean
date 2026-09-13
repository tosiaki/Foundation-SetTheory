module

public import Foundation.FirstOrder.SetTheory.BooleanCompletion

@[expose] public section

namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

namespace IsBooleanCompletionOn
variable {A j m c z o B J M C D K N E : V}
variable (hB : IsBooleanCompletionOn A j m c z o B J M C)
variable (hD : IsBooleanCompletionOn A j m c z o D K N E)
include hB hD

/-- Taking the join in the other completion does not change the lower cut
on the common subalgebra. The complement of a hypothetical nonzero
difference would be an upper bound for the whole cut, a contradiction. -/
theorem join_lowerCut_same_cut {x y : V} (hx : x ∈ B)
    (hy : IsBooleanJoin D N E z (booleanLowerCut A (booleanOrder B M C z) x) y) :
    booleanLowerCut A (booleanOrder D N E z) y = booleanLowerCut A (booleanOrder B M C z) x := by
  ext a
  constructor
  · intro ha
    obtain ⟨haA, hay⟩ := mem_booleanLowerCut.mp ha
    refine mem_booleanLowerCut.mpr ⟨haA, ?_⟩
    have haB := hB.2.1.1.subset_carrier a haA
    by_contra hNot
    have hDiff : booleanDifference M C a x ≠ z :=
      fun he ↦ hNot (mem_booleanOrder.mpr ⟨haB, hx, he⟩)
    obtain ⟨d, hdA, hdz, hdDiff⟩ := hB.2.1.2 _ (hB.1.1.difference_mem haB hx) hDiff
    have hdB := hB.2.1.1.subset_carrier d hdA
    have hdD := hD.2.1.1.subset_carrier d hdA
    have hda : ⟨d, a⟩ₖ ∈ booleanOrder B M C z :=
      hB.1.1.order_trans hdB (hB.1.1.difference_mem haB hx) haB hdDiff
        (hB.1.1.meet_le_left haB (hB.1.1.compl_mem hx))
    have hxCd : ⟨x, C ‘ d⟩ₖ ∈ booleanOrder B M C z := by
      letI := hB.1.1.carrierAlgebra
      have hd : (⟨d, hdB⟩ : {t : V // t ∈ B}) ≤ (⟨x, hx⟩ : {t : V // t ∈ B})ᶜ :=
        hB.1.1.order_trans hdB (hB.1.1.difference_mem haB hx) (hB.1.1.compl_mem hx) hdDiff
          (hB.1.1.meet_le_right haB (hB.1.1.compl_mem hx))
      exact le_compl_comm.mp hd
    have hCdA := hB.2.1.1.compl_mem hdA
    have hComp : C ‘ d = E ‘ d := (hB.compl_on_source hdA).trans (hD.compl_on_source hdA).symm
    have hUpper : BooleanUpperBound D N E z (booleanLowerCut A (booleanOrder B M C z) x) (E ‘ d) := by
      refine ⟨hD.1.1.compl_mem hdD, ?_⟩
      intro b hb
      obtain ⟨hbA, hbx⟩ := mem_booleanLowerCut.mp hb
      have hbc := hB.1.1.order_trans (hB.2.1.1.subset_carrier b hbA) hx
        (hB.1.1.compl_mem hdB) hbx hxCd
      have hbcD := (hD.order_on_source hbA hCdA).mpr ((hB.order_on_source hbA hCdA).mp hbc)
      simpa only [hComp] using hbcD
    have hdaD := (hD.order_on_source hdA haA).mpr ((hB.order_on_source hdA haA).mp hda)
    have hdy := hD.1.1.order_trans hdD (hD.2.1.1.subset_carrier a haA) hy.1.1 hdaD hay
    have hdEd := hD.1.1.order_trans hdD hy.1.1 (hD.1.1.compl_mem hdD) hdy (hy.2 _ hUpper)
    have he := (hD.1.1.order_iff_meet_eq hdD (hD.1.1.compl_mem hdD)).mp hdEd
    exact hdz (he.symm.trans (hD.1.1.meet_compl hdD))
  · intro ha
    exact mem_booleanLowerCut.mpr ⟨(mem_booleanLowerCut.mp ha).1, hy.1.2 a ha⟩

/-- The canonical map is a bounded, definable graph of unique joins.
Separation suffices; no family of choices or representatives is selected. -/
theorem exists_lowerCut_map : ∃ f, f ∈ D ^ B ∧ ∀ x ∈ B,
    IsBooleanJoin D N E z (booleanLowerCut A (booleanOrder B M C z) x) (f ‘ x) := by
  let f : V := sep (B ×ˢ D) (fun p ↦ IsBooleanJoin D N E z
    (booleanLowerCut A (booleanOrder B M C z) (kpair.π₁ p)) (kpair.π₂ p))
      (by unfold IsBooleanJoin BooleanUpperBound booleanOrder booleanDifference; definability)
  have hPair : ∀ x y : V, ⟨x, y⟩ₖ ∈ f ↔ x ∈ B ∧ y ∈ D ∧
      IsBooleanJoin D N E z (booleanLowerCut A (booleanOrder B M C z) x) y := by
    intro x y
    simp [f, and_assoc]
  have hf : f ∈ D ^ B := by
    apply mem_function.intro sep_subset
    intro x hx
    obtain ⟨y, hy⟩ := (hD.1.2 (booleanLowerCut A (booleanOrder B M C z) x)
      (fun a ha ↦ hD.2.1.1.subset_carrier a (mem_booleanLowerCut.mp ha).1)).1
    refine ⟨y, (hPair x y).mpr ⟨hx, hy.1.1, hy⟩, ?_⟩
    intro w hw
    exact hD.1.1.booleanJoin_unique ((hPair x w).mp hw).2.2 hy
  refine ⟨f, hf, ?_⟩
  intro x hx
  obtain ⟨y, hy, _⟩ := exists_unique_of_mem_function hf x hx
  rw [value_eq_of_kpair_mem hf hy]
  exact ((hPair x y).mp hy).2.2

theorem lowerCut_map_order_iff {f x y : V} (hf : f ∈ D ^ B)
    (hCut : ∀ x ∈ B, booleanLowerCut A (booleanOrder D N E z) (f ‘ x) =
      booleanLowerCut A (booleanOrder B M C z) x) (hx : x ∈ B) (hy : y ∈ B) :
    ⟨x, y⟩ₖ ∈ booleanOrder B M C z ↔ ⟨f ‘ x, f ‘ y⟩ₖ ∈ booleanOrder D N E z := by
  have hfx := range_subset_of_mem_function hf _ (value_mem_range hf hx)
  have hfy := range_subset_of_mem_function hf _ (value_mem_range hf hy)
  constructor
  · intro hxy
    apply (hD.2.1.order_iff hD.1.1 hfx hfy).mpr
    intro a ha hafx
    have hax : a ∈ booleanLowerCut A (booleanOrder B M C z) x :=
      hCut x hx ▸ mem_booleanLowerCut.mpr ⟨ha, hafx⟩
    have hay := hB.1.1.order_trans (hB.2.1.1.subset_carrier a ha) hx hy (mem_booleanLowerCut.mp hax).2 hxy
    exact (mem_booleanLowerCut.mp ((hCut y hy).symm ▸ mem_booleanLowerCut.mpr ⟨ha, hay⟩)).2
  · intro hxy
    apply (hB.2.1.order_iff hB.1.1 hx hy).mpr
    intro a ha hax
    have hafx : a ∈ booleanLowerCut A (booleanOrder D N E z) (f ‘ x) :=
      (hCut x hx).symm ▸ mem_booleanLowerCut.mpr ⟨ha, hax⟩
    have hafy := hD.1.1.order_trans (hD.2.1.1.subset_carrier a ha) hfx hfy
      (mem_booleanLowerCut.mp hafx).2 hxy
    exact (mem_booleanLowerCut.mp (hCut y hy ▸ mem_booleanLowerCut.mpr ⟨ha, hafy⟩)).2

/-- Two completions are isomorphic by the lower-cut join map. The reverse
lower-cut join map is its inverse, and the isomorphism fixes A pointwise.
In fact, this construction already works in Zermelo set theory. -/
theorem exists_isomorphism : ∃ f g,
    IsBooleanIsomorphism f B D J M C z o K N E z o ∧
    IsBooleanIsomorphism g D B K N E z o J M C z o ∧
    (∀ a ∈ A, f ‘ a = a) ∧
    (∀ x ∈ B, g ‘ (f ‘ x) = x) ∧ (∀ y ∈ D, f ‘ (g ‘ y) = y) ∧
    (∀ x ∈ B, IsBooleanJoin D N E z (booleanLowerCut A (booleanOrder B M C z) x) (f ‘ x)) ∧
    (∀ y ∈ D, IsBooleanJoin B M C z (booleanLowerCut A (booleanOrder D N E z) y) (g ‘ y)) := by
  obtain ⟨f, hf, hJoinf⟩ := hB.exists_lowerCut_map hD
  obtain ⟨g, hg, hJoing⟩ := hD.exists_lowerCut_map hB
  have hfVal : ∀ x ∈ B, f ‘ x ∈ D := fun x hx ↦ range_subset_of_mem_function hf _ (value_mem_range hf hx)
  have hgVal : ∀ y ∈ D, g ‘ y ∈ B := fun y hy ↦ range_subset_of_mem_function hg _ (value_mem_range hg hy)
  have hCutf := fun x hx ↦ hB.join_lowerCut_same_cut hD hx (hJoinf x hx)
  have hCutg := fun y hy ↦ hD.join_lowerCut_same_cut hB hy (hJoing y hy)
  have hgf : ∀ x ∈ B, g ‘ (f ‘ x) = x := by
    intro x hx
    apply (hB.2.1.lowerCut_eq_iff hB.1.1 (hgVal _ (hfVal x hx)) hx).mp
    exact (hCutg _ (hfVal x hx)).trans (hCutf x hx)
  have hfg : ∀ y ∈ D, f ‘ (g ‘ y) = y := by
    intro y hy
    apply (hD.2.1.lowerCut_eq_iff hD.1.1 (hfVal _ (hgVal y hy)) hy).mp
    exact (hCutf _ (hgVal y hy)).trans (hCutg y hy)
  have hInjf : Injective f := by
    intro x y t hxt hyt
    have hx := (mem_of_mem_functions hf hxt).1
    have hy := (mem_of_mem_functions hf hyt).1
    have he : f ‘ x = f ‘ y := (value_eq_of_kpair_mem hf hxt).trans (value_eq_of_kpair_mem hf hyt).symm
    exact (hgf x hx).symm.trans ((congrArg (fun t ↦ g ‘ t) he).trans (hgf y hy))
  have hInjg : Injective g := by
    intro x y t hxt hyt
    have hx := (mem_of_mem_functions hg hxt).1
    have hy := (mem_of_mem_functions hg hyt).1
    have he : g ‘ x = g ‘ y := (value_eq_of_kpair_mem hg hxt).trans (value_eq_of_kpair_mem hg hyt).symm
    exact (hfg x hx).symm.trans ((congrArg (fun t ↦ f ‘ t) he).trans (hfg y hy))
  have hOntof : range f = D := by
    apply subset_antisymm (range_subset_of_mem_function hf)
    intro y hy
    rw [← hfg y hy]
    exact value_mem_range hf (hgVal y hy)
  have hOntog : range g = B := by
    apply subset_antisymm (range_subset_of_mem_function hg)
    intro x hx
    rw [← hgf x hx]
    exact value_mem_range hg (hfVal x hx)
  have hIsof : IsOrderIso (booleanOrder B M C z) B (booleanOrder D N E z) D f :=
    ⟨hf, hInjf, hOntof, fun x hx y hy ↦ hB.lowerCut_map_order_iff hD hf hCutf hx hy⟩
  have hIsog : IsOrderIso (booleanOrder D N E z) D (booleanOrder B M C z) B g :=
    ⟨hg, hInjg, hOntog, fun x hx y hy ↦ hD.lowerCut_map_order_iff hB hg hCutg hx hy⟩
  refine ⟨f, g, hIsof.isBooleanIsomorphism hB.1.1 hD.1.1,
    hIsog.isBooleanIsomorphism hD.1.1 hB.1.1, ?_, hgf, hfg, hJoinf, hJoing⟩
  intro a ha
  have haB := hB.2.1.1.subset_carrier a ha
  have haD := hD.2.1.1.subset_carrier a ha
  apply (hD.2.1.lowerCut_eq_iff hD.1.1 (hfVal a haB) haD).mp
  rw [hCutf a haB]
  ext b
  simp only [mem_booleanLowerCut]
  exact and_congr_right (fun hb ↦ (hB.order_on_source hb ha).trans (hD.order_on_source hb ha).symm)

/-- Every isomorphism fixing A must preserve the lower cuts on A. -/
theorem isomorphism_lowerCut {f x : V}
    (hf : IsBooleanIsomorphism f B D J M C z o K N E z o)
    (hFix : ∀ a ∈ A, f ‘ a = a) (hx : x ∈ B) :
    booleanLowerCut A (booleanOrder D N E z) (f ‘ x) = booleanLowerCut A (booleanOrder B M C z) x := by
  ext a
  simp only [mem_booleanLowerCut]
  apply and_congr_right
  intro ha
  have he := hf.1.1.order_iff_of_injective hB.1.1 hD.1.1 hf.1.2 (hB.2.1.1.subset_carrier a ha) hx
  simpa only [hFix a ha] using he

theorem isomorphism_unique {f g : V}
    (hf : IsBooleanIsomorphism f B D J M C z o K N E z o)
    (hg : IsBooleanIsomorphism g B D J M C z o K N E z o)
    (hFixf : ∀ a ∈ A, f ‘ a = a) (hFixg : ∀ a ∈ A, g ‘ a = a) : f = g := by
  have hVal : ∀ x ∈ B, f ‘ x = g ‘ x := by
    intro x hx
    apply (hD.2.1.lowerCut_eq_iff hD.1.1 (hf.1.1.value_mem hx) (hg.1.1.value_mem hx)).mp
    exact (hB.isomorphism_lowerCut hD hf hFixf hx).trans (hB.isomorphism_lowerCut hD hg hFixg hx).symm
  apply function_ext hf.1.1.mem_function hg.1.1.mem_function
  intro x hx y _ hxy
  obtain ⟨t, ht, _⟩ := exists_unique_of_mem_function hg.1.1.mem_function x hx
  have he : t = y := (value_eq_of_kpair_mem hg.1.1.mem_function ht).symm.trans
    ((hVal x hx).symm.trans (value_eq_of_kpair_mem hf.1.1.mem_function hxy))
  exact he ▸ ht

/-- Completions are uniquely isomorphic over the original algebra. -/
theorem existsUnique_isomorphism : ∃! f,
    IsBooleanIsomorphism f B D J M C z o K N E z o ∧ ∀ a ∈ A, f ‘ a = a := by
  obtain ⟨f, _, hf, _, hFix, _⟩ := hB.exists_isomorphism hD
  exact ⟨f, ⟨hf, hFix⟩, fun g hg ↦ hB.isomorphism_unique hD hg.1 hf hg.2 hFix⟩

end IsBooleanCompletionOn
end LO.FirstOrder.SetTheory
