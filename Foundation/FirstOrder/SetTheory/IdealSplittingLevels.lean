module

public import Foundation.FirstOrder.SetTheory.IdealAtoms

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

noncomputable def idealSplitCandidates (I A : V) : V :=
  {B ∈ ℘ A; B ∉ I ∧ A \ B ∉ I}

@[simp] theorem mem_idealSplitCandidates {I A B : V} :
    B ∈ idealSplitCandidates I A ↔ B ⊆ A ∧ B ∉ I ∧ A \ B ∉ I := by
  simp only [idealSplitCandidates, mem_sep_iff, mem_power_iff]

instance idealSplitCandidates.definable : ℒₛₑₜ-function₂[V] idealSplitCandidates := by
  have hd : ℒₛₑₜ-relation₃[V] (fun S I A ↦ ∀ B, B ∈ S ↔ B ⊆ A ∧ B ∉ I ∧ A \ B ∉ I) := by definability
  apply hd.of_iff
  intro v
  change v 0 = idealSplitCandidates (v 1) (v 2) ↔ _
  simp only [mem_ext_iff, mem_idealSplitCandidates]

def IsIdealSplitSelector (s I X : V) : Prop :=
  s ∈ (℘ X) ^ ((℘ X) \ I) ∧
    ∀ A ∈ (℘ X) \ I, s ‘ A ∈ idealSplitCandidates I A

instance IsIdealSplitSelector.definable : ℒₛₑₜ-relation₃[V] IsIdealSplitSelector := by
  unfold IsIdealSplitSelector; definability

/-- One object-level choice function supplies all splittings simultaneously. -/
theorem IsAtomlessIdealOn.exists_splitSelector {I X : V}
    (h : IsAtomlessIdealOn I X) (hAC : HasChoice V) : ∃ s, IsIdealSplitSelector s I X := by
  obtain ⟨c, _, hc⟩ := hAC.exists_power_choiceFunction (℘ X)
  have hsel (A : V) (hA : A ∈ (℘ X) \ I) : c ‘ (idealSplitCandidates I A) ∈ idealSplitCandidates I A := by
    obtain ⟨hAX, hpos⟩ := mem_sdiff_iff.mp hA
    have hsub := mem_power_iff.mp hAX
    apply hc
    · intro B hB
      exact mem_power_iff.mpr (subset_trans (mem_idealSplitCandidates.mp hB).1 hsub)
    · obtain ⟨B, hB, hBI, hAI⟩ := h.1.split_of_not_atom hsub hpos (h.2 A hsub)
      exact ⟨B, mem_idealSplitCandidates.mpr ⟨hB, hBI, hAI⟩⟩
  obtain ⟨s, hs, hg⟩ := graph_exists_mem_function_of_definableFunction ((℘ X) \ I) (℘ X)
    (fun A ↦ c ‘ (idealSplitCandidates I A)) (by definability) (by
      intro A hA
      exact mem_power_iff.mpr (subset_trans (mem_idealSplitCandidates.mp (hsel A hA)).1
        (mem_power_iff.mp (mem_sdiff_iff.mp hA).1)))
  refine ⟨s, hs, ?_⟩
  intro A hA
  rw [value_eq_of_kpair_mem hs ((hg A hA _).mpr rfl)]
  exact hsel A hA

def IsPositiveDisjointFamily (I X L : V) : Prop :=
  L ⊆ ℘ X ∧ (∀ A ∈ L, A ∉ I) ∧
    ∀ A ∈ L, ∀ B ∈ L, A ≠ B → A ∩ B = ∅

instance IsPositiveDisjointFamily.definable : ℒₛₑₜ-relation₃[V] IsPositiveDisjointFamily := by
  unfold IsPositiveDisjointFamily; definability

noncomputable def idealSplitLevel (s X L : V) : V :=
  {B ∈ ℘ X; ∃ A ∈ L, B = s ‘ A ∨ B = A \ s ‘ A}

@[simp] theorem mem_idealSplitLevel {s X L B : V} :
    B ∈ idealSplitLevel s X L ↔ B ⊆ X ∧ ∃ A ∈ L, B = s ‘ A ∨ B = A \ s ‘ A := by
  simp only [idealSplitLevel, mem_sep_iff, mem_power_iff]

instance idealSplitLevel.definable : ℒₛₑₜ-function₃[V] idealSplitLevel := by
  have hd : ℒₛₑₜ-relation₄[V] (fun K s X L ↦ ∀ B, B ∈ K ↔
    B ⊆ X ∧ ∃ A ∈ L, B = s ‘ A ∨ B = A \ s ‘ A) := by definability
  apply hd.of_iff
  intro v
  change v 0 = idealSplitLevel (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff, mem_idealSplitLevel]

theorem IsIdealSplitSelector.child_spec {s I X L A : V} (hs : IsIdealSplitSelector s I X)
    (hL : IsPositiveDisjointFamily I X L) (hA : A ∈ L) :
    s ‘ A ⊆ A ∧ s ‘ A ∉ I ∧ A \ s ‘ A ∉ I :=
  mem_idealSplitCandidates.mp (hs.2 A (mem_sdiff_iff.mpr ⟨hL.1 A hA, hL.2.1 A hA⟩))

theorem IsIdealSplitSelector.splitLevel_positiveDisjoint {s I X L : V}
    (hs : IsIdealSplitSelector s I X) (hL : IsPositiveDisjointFamily I X L) :
    IsPositiveDisjointFamily I X (idealSplitLevel s X L) := by
  refine ⟨fun B hB ↦ mem_power_iff.mpr (mem_idealSplitLevel.mp hB).1, ?_, ?_⟩
  · intro B hB
    obtain ⟨_, A, hA, hb⟩ := mem_idealSplitLevel.mp hB
    rcases hb with rfl | rfl
    · exact (hs.child_spec hL hA).2.1
    · exact (hs.child_spec hL hA).2.2
  · intro B hB C hC hne
    obtain ⟨_, A, hA, hb⟩ := mem_idealSplitLevel.mp hB
    obtain ⟨_, D, hD, hc⟩ := mem_idealSplitLevel.mp hC
    have hBA : B ⊆ A := by
      rcases hb with rfl | rfl
      · exact (hs.child_spec hL hA).1
      · exact fun x hx ↦ (mem_sdiff_iff.mp hx).1
    have hCD : C ⊆ D := by
      rcases hc with rfl | rfl
      · exact (hs.child_spec hL hD).1
      · exact fun x hx ↦ (mem_sdiff_iff.mp hx).1
    apply mem_ext_iff.mpr
    intro x
    constructor
    · intro hx
      obtain ⟨hxB, hxC⟩ := mem_inter_iff.mp hx
      by_cases hAD : A = D
      · subst D
        rcases hb with rfl | rfl <;> rcases hc with rfl | rfl
        · exact (hne rfl).elim
        · exact ((mem_sdiff_iff.mp hxC).2 hxB).elim
        · exact ((mem_sdiff_iff.mp hxB).2 hxC).elim
        · exact (hne rfl).elim
      · exact (not_mem_empty ((hL.2.2 A hA D hD hAD) ▸ mem_inter_iff.mpr ⟨hBA x hxB, hCD x hxC⟩)).elim
    · intro hx; exact (not_mem_empty hx).elim

theorem IsIdealSplitSelector.splitLevel_union {s I X L : V}
    (hs : IsIdealSplitSelector s I X) (hL : IsPositiveDisjointFamily I X L) :
    ⋃ˢ (idealSplitLevel s X L) = ⋃ˢ L := by
  apply mem_ext_iff.mpr
  intro x
  constructor
  · intro hx
    obtain ⟨B, hB, hxB⟩ := mem_sUnion_iff.mp hx
    obtain ⟨_, A, hA, hb⟩ := mem_idealSplitLevel.mp hB
    refine mem_sUnion_iff.mpr ⟨A, hA, ?_⟩
    rcases hb with rfl | rfl
    · exact (hs.child_spec hL hA).1 x hxB
    · exact (mem_sdiff_iff.mp hxB).1
  · intro hx
    obtain ⟨A, hA, hxA⟩ := mem_sUnion_iff.mp hx
    have hAX := mem_power_iff.mp (hL.1 A hA)
    by_cases hb : x ∈ s ‘ A
    · exact mem_sUnion_iff.mpr ⟨s ‘ A, mem_idealSplitLevel.mpr
        ⟨subset_trans (hs.child_spec hL hA).1 hAX, A, hA, Or.inl rfl⟩, hb⟩
    · exact mem_sUnion_iff.mpr ⟨A \ s ‘ A, mem_idealSplitLevel.mpr
        ⟨fun y hy ↦ hAX y (mem_sdiff_iff.mp hy).1, A, hA, Or.inr rfl⟩,
        mem_sdiff_iff.mpr ⟨hxA, hb⟩⟩

theorem IsIdealSplitSelector.splitLevel_countable {s I X L : V}
    (hs : IsIdealSplitSelector s I X) (hL : IsPositiveDisjointFamily I X L)
    (hcc : HasCountableDisjointPositiveSets I X) : idealSplitLevel s X L ≤# (ω : V) := by
  have hh := hs.splitLevel_positiveDisjoint hL
  exact hcc _ hh.1 hh.2.1 hh.2.2

end LO.FirstOrder.SetTheory
