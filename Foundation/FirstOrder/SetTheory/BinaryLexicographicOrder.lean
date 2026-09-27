module

public import Foundation.FirstOrder.SetTheory.BinaryFirstDifference

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Oriented first disagreement; u = 0, v = 1 is the usual binary lexicographic order. -/
def BinaryLexBefore (κ u v f g : V) : Prop :=
  ∃ i ∈ κ, f ‘ i = u ∧ g ‘ i = v ∧ ∀ j ∈ i, f ‘ j = g ‘ j

instance BinaryLexBefore.definable : ℒₛₑₜ-relation₅[V] BinaryLexBefore := by
  unfold BinaryLexBefore
  definability

def BinaryLexLT (κ f g : V) : Prop := BinaryLexBefore κ 0 1 f g

instance BinaryLexLT.definable : ℒₛₑₜ-relation₃[V] BinaryLexLT := by
  unfold BinaryLexLT
  definability

theorem BinaryLexBefore.ne {κ u v f g : V} (h : BinaryLexBefore κ u v f g) (huv : u ≠ v) : f ≠ g := by
  rintro rfl
  obtain ⟨i,hi,hfu,hfv,_⟩ := h
  exact huv (hfu.symm.trans hfv)

theorem BinaryLexBefore.reverse {κ u v f g : V} (h : BinaryLexBefore κ u v f g) :
    BinaryLexBefore κ v u g f := by
  obtain ⟨i,hi,hfu,hgv,hpre⟩ := h
  exact ⟨i,hi,hgv,hfu,fun j hj ↦ (hpre j hj).symm⟩

theorem BinaryLexBefore.trans {κ u v f g h : V} (hκ : IsOrdinal κ) (huv : u ≠ v)
    (hfg : BinaryLexBefore κ u v f g) (hgh : BinaryLexBefore κ u v g h) :
    BinaryLexBefore κ u v f h := by
  obtain ⟨i,hi,hfi,hgi,hpre⟩ := hfg
  obtain ⟨j,hj,hgj,hhj,hpre'⟩ := hgh
  letI := hκ.of_mem hi
  letI := hκ.of_mem hj
  rcases IsOrdinal.mem_trichotomy (α := i) (β := j) with hij | he | hji
  · exact ⟨i,hi,hfi,(hpre' i hij).symm.trans hgi,
      fun k hk ↦ (hpre k hk).trans (hpre' k ((hκ.of_mem hj).transitive _ hij _ hk))⟩
  · subst j
    exact (huv (hgj.symm.trans hgi)).elim
  · exact ⟨j,hj,(hpre j hji).trans hgj,hhj,
      fun k hk ↦ (hpre k ((hκ.of_mem hi).transitive _ hji _ hk)).trans (hpre' k hk)⟩

/-- Once the earlier coordinates agree, lexicographic increase cannot move
the current coordinate away from the upper digit. -/
theorem BinaryLexBefore.upper_digit_persists {κ u v f g α : V}
    (hκ : IsOrdinal κ) (huv : u ≠ v) (hα : α ∈ κ)
    (hfg : BinaryLexBefore κ u v f g) (hpre : ∀ ξ ∈ α, f ‘ ξ = g ‘ ξ)
    (hfα : f ‘ α = v) : g ‘ α = v := by
  obtain ⟨i,hi,hfi,hgi,hearlier⟩ := hfg
  letI := hκ.of_mem hi
  letI := hκ.of_mem hα
  rcases IsOrdinal.mem_trichotomy (α := i) (β := α) with hiα | he | hαi
  · exact (huv (hfi.symm.trans ((hpre i hiα).trans hgi))).elim
  · subst i
    exact (huv (hfi.symm.trans hfα)).elim
  · exact (hearlier α hαi).symm.trans hfα

theorem binaryLexLT_trichotomy {κ f g : V} (hκ : IsOrdinal κ)
    (hf : f ∈ (2 : V) ^ κ) (hg : g ∈ (2 : V) ^ κ) :
    BinaryLexLT κ f g ∨ f = g ∨ BinaryLexLT κ g f := by
  by_cases he : f = g
  · exact Or.inr (Or.inl he)
  obtain ⟨i,hDiff⟩ := exists_firstBinaryDifference hκ (pair_mem_subsetsOfCardinality_two hf hg he)
  have hneq := hDiff.pair_unequal
  have hpre : ∀ j ∈ i, f ‘ j = g ‘ j := fun j hj ↦ hDiff.2.1 f (by simp) g (by simp) j hj
  have hfv := range_subset_of_mem_function hf _ (value_mem_range hf hDiff.1)
  have hgv := range_subset_of_mem_function hg _ (value_mem_range hg hDiff.1)
  rcases (mem_two_iff _).mp hfv with hf0 | hf1 <;> rcases (mem_two_iff _).mp hgv with hg0 | hg1
  · exact (hneq (hf0.trans hg0.symm)).elim
  · exact Or.inl ⟨i,hDiff.1,hf0,hg1,hpre⟩
  · exact Or.inr (Or.inr ⟨i,hDiff.1,hg0,hf1,fun j hj ↦ (hpre j hj).symm⟩)
  · exact (hneq (hf1.trans hg1.symm)).elim

noncomputable def binaryLexRel (κ : V) : V :=
  sep (((2 : V) ^ κ) ×ˢ ((2 : V) ^ κ))
    (fun p ↦ BinaryLexLT κ (kpair.π₁ p) (kpair.π₂ p)) (by definability)

@[simp] theorem kpair_mem_binaryLexRel {κ f g : V} : ⟨f,g⟩ₖ ∈ binaryLexRel κ ↔
    f ∈ (2 : V) ^ κ ∧ g ∈ (2 : V) ^ κ ∧ BinaryLexLT κ f g := by
  simp only [binaryLexRel,mem_sep_iff,kpair_mem_iff,kpair.π₁_kpair,kpair.π₂_kpair]
  tauto

instance binaryLexRel.definable : ℒₛₑₜ-function₁[V] binaryLexRel := by
  have hd : ℒₛₑₜ-relation[V] (fun R κ ↦ ∀ p, p ∈ R ↔
      p ∈ (((2 : V) ^ κ) ×ˢ ((2 : V) ^ κ)) ∧ BinaryLexLT κ (kpair.π₁ p) (kpair.π₂ p)) := by definability
  apply hd.of_iff
  intro v
  change v 0 = binaryLexRel (v 1) ↔ _
  simp only [mem_ext_iff,binaryLexRel,mem_sep_iff]

theorem binaryLexRel_isStrictLinearOrder {κ : V} (hκ : IsOrdinal κ) :
    IsStrictLinearOrderOn (binaryLexRel κ) ((2 : V) ^ κ) := by
  refine ⟨sep_subset,?_,?_,?_⟩
  · intro f hf hff
    exact (kpair_mem_binaryLexRel.mp hff).2.2.ne zero_ne_one rfl
  · intro f hf g hg h hh hfg hgh
    exact kpair_mem_binaryLexRel.mpr ⟨hf,hh,
      (kpair_mem_binaryLexRel.mp hfg).2.2.trans hκ zero_ne_one (kpair_mem_binaryLexRel.mp hgh).2.2⟩
  · intro f hf g hg
    rcases binaryLexLT_trichotomy hκ hf hg with h | h | h
    · exact Or.inl (kpair_mem_binaryLexRel.mpr ⟨hf,hg,h⟩)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (kpair_mem_binaryLexRel.mpr ⟨hg,hf,h⟩))

end LO.FirstOrder.SetTheory
