module

public import Foundation.FirstOrder.SetTheory.Cardinal

@[expose] public section

namespace LO.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- A proper filter on X. Containing X rules out the empty family;
enlargement is always restricted to subsets of X. -/
structure IsFilterOn (F X : V) : Prop where
  subset_space : ∀ A ∈ F, A ⊆ X
  space_mem : X ∈ F
  empty_not_mem : ∅ ∉ F
  inter_mem : ∀ A ∈ F, ∀ B ∈ F, A ∩ B ∈ F
  upward : ∀ A ∈ F, ∀ B : V, A ⊆ B → B ⊆ X → B ∈ F

/-- A proper ideal on X. Containing ∅ rules out the empty family. -/
structure IsIdealOn (I X : V) : Prop where
  subset_space : ∀ A ∈ I, A ⊆ X
  empty_mem : ∅ ∈ I
  space_not_mem : X ∉ I
  union_mem : ∀ A ∈ I, ∀ B ∈ I, A ∪ B ∈ I
  downward : ∀ A ∈ I, ∀ B : V, B ⊆ A → B ∈ I

instance IsFilterOn.definable : ℒₛₑₜ-relation[V] IsFilterOn := by
  have hd : ℒₛₑₜ-relation[V] (fun F X : V ↦
      (∀ A ∈ F, A ⊆ X) ∧ X ∈ F ∧ ∅ ∉ F ∧
      (∀ A ∈ F, ∀ B ∈ F, A ∩ B ∈ F) ∧
      (∀ A ∈ F, ∀ B : V, A ⊆ B → B ⊆ X → B ∈ F)) := by definability
  apply hd.of_iff
  intro v
  exact ⟨fun h ↦ ⟨h.subset_space, h.space_mem, h.empty_not_mem, h.inter_mem, h.upward⟩,
    fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩⟩

instance IsIdealOn.definable : ℒₛₑₜ-relation[V] IsIdealOn := by
  have hd : ℒₛₑₜ-relation[V] (fun I X : V ↦
      (∀ A ∈ I, A ⊆ X) ∧ ∅ ∈ I ∧ X ∉ I ∧
      (∀ A ∈ I, ∀ B ∈ I, A ∪ B ∈ I) ∧
      (∀ A ∈ I, ∀ B : V, B ⊆ A → B ∈ I)) := by definability
  apply hd.of_iff
  intro v
  exact ⟨fun h ↦ ⟨h.subset_space, h.empty_mem, h.space_not_mem, h.union_mem, h.downward⟩,
    fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩⟩

/-- FIP tests only nonempty finite subfamilies. In particular, it is
vacuous for the empty family; no convention for an empty intersection
relative to an ambient set is needed. -/
def HasFiniteIntersectionProperty (F : V) : Prop :=
  ∀ H : V, H ⊆ F → IsFinite H → IsNonempty H → IsNonempty (⋂ˢ H)

instance HasFiniteIntersectionProperty.definable :
    ℒₛₑₜ-predicate[V] HasFiniteIntersectionProperty := by
  unfold HasFiniteIntersectionProperty
  definability

theorem IsFilterOn.nonempty {F X : V} (h : IsFilterOn F X) : IsNonempty F :=
  ⟨X, h.space_mem⟩

theorem IsIdealOn.nonempty {I X : V} (h : IsIdealOn I X) : IsNonempty I :=
  ⟨∅, h.empty_mem⟩

/-- Equivalent construction using a nonempty family instead of explicitly
requiring that the whole underlying set belongs to the filter. -/
theorem IsFilterOn.of_nonempty {F X : V}
    (hSub : ∀ A ∈ F, A ⊆ X) (hNe : IsNonempty F) (hEmpty : ∅ ∉ F)
    (hInter : ∀ A ∈ F, ∀ B ∈ F, A ∩ B ∈ F)
    (hUp : ∀ A ∈ F, ∀ B : V, A ⊆ B → B ⊆ X → B ∈ F) : IsFilterOn F X := by
  obtain ⟨A, hA⟩ := hNe
  exact ⟨hSub, hUp A hA X (hSub A hA) (subset_refl X), hEmpty, hInter, hUp⟩

theorem IsIdealOn.of_nonempty {I X : V}
    (hSub : ∀ A ∈ I, A ⊆ X) (hNe : IsNonempty I) (hSpace : X ∉ I)
    (hUnion : ∀ A ∈ I, ∀ B ∈ I, A ∪ B ∈ I)
    (hDown : ∀ A ∈ I, ∀ B : V, B ⊆ A → B ∈ I) : IsIdealOn I X := by
  obtain ⟨A, hA⟩ := hNe
  exact ⟨hSub, hDown A hA ∅ (by simp), hSpace, hUnion, hDown⟩

theorem IsFilterOn.member_nonempty {F X A : V} (h : IsFilterOn F X) (hA : A ∈ F) :
    IsNonempty A := by
  apply ne_empty_iff_isNonempty.mp
  intro he
  exact h.empty_not_mem (he ▸ hA)

theorem IsFilterOn.space_nonempty {F X : V} (h : IsFilterOn F X) : IsNonempty X :=
  h.member_nonempty h.space_mem

theorem IsIdealOn.space_nonempty {I X : V} (h : IsIdealOn I X) : IsNonempty X := by
  apply ne_empty_iff_isNonempty.mp
  intro he
  exact h.space_not_mem (he.symm ▸ h.empty_mem)

theorem HasFiniteIntersectionProperty.of_subset {F G : V}
    (h : HasFiniteIntersectionProperty F) (hGF : G ⊆ F) : HasFiniteIntersectionProperty G :=
  fun H hH hFin hNe ↦ h H (subset_trans hH hGF) hFin hNe

variable [V ⊧ₘ* 𝗭𝗙]

/-- A finite subfamily has a common lower bound belonging to the filter.
The empty subfamily is allowed here, with X as a lower bound. The proof
uses an internal finite enumeration and natural-number induction, not AC. -/
theorem IsFilterOn.finite_lower_bound {F X H : V} (h : IsFilterOn F X)
    (hHF : H ⊆ F) (hFin : IsFinite H) :
    ∃ U ∈ F, ∀ A ∈ H, U ⊆ A := by
  obtain ⟨n, hn, hHn⟩ := hFin
  obtain ⟨e, he⟩ := CardEQ.exists_bijective hHn
  let g := inverse e
  have hg : Bijective g n H := he.symm
  have hgFun := hg.mem_function
  have hAll : ∀ k ∈ (ω : V), k ⊆ n → ∃ U ∈ F, ∀ A ∈ image g k, U ⊆ A := by
    apply naturalNumber_induction
      (P := fun k ↦ k ⊆ n → ∃ U ∈ F, ∀ A ∈ image g k, U ⊆ A) (by definability)
    · intro _
      refine ⟨X, h.space_mem, ?_⟩
      intro A hA
      obtain ⟨j, hj, _⟩ := mem_image_iff.mp hA
      exact (not_mem_empty hj).elim
    · intro k _ ih hsn
      have hkn : k ⊆ n := fun j hj ↦ hsn j (mem_succ_iff.mpr (Or.inr hj))
      obtain ⟨U, hUF, hU⟩ := ih hkn
      have hk : k ∈ n := hsn k (mem_succ_self k)
      have hgkH : g ‘ k ∈ H := by
        simpa [hg.range_eq] using (SetTheory.value_mem_range hgFun hk)
      refine ⟨U ∩ (g ‘ k), h.inter_mem U hUF _ (hHF _ hgkH), ?_⟩
      intro A hA
      obtain ⟨j, hj, hjA⟩ := mem_image_iff.mp hA
      rcases mem_succ_iff.mp hj with heq | hjk
      · have hAg : A = g ‘ k := by
          simpa [heq] using (value_eq_of_kpair_mem hgFun hjA).symm
        intro z hz
        exact hAg.symm ▸ (mem_inter_iff.mp hz).2
      · intro z hz
        exact hU A (mem_image_iff.mpr ⟨j, hjk, hjA⟩) z (mem_inter_iff.mp hz).1
  obtain ⟨U, hUF, hU⟩ := hAll n hn (subset_refl n)
  refine ⟨U, hUF, ?_⟩
  intro A hAH
  have hAR : A ∈ range g := hg.range_eq.symm ▸ hAH
  obtain ⟨j, hj⟩ := mem_range_iff.mp hAR
  exact hU A (mem_image_iff.mpr ⟨j, (mem_of_mem_functions hgFun hj).1, hj⟩)

theorem IsFilterOn.sInter_mem_of_finite_nonempty {F X H : V} (h : IsFilterOn F X)
    (hHF : H ⊆ F) (hFin : IsFinite H) (hNe : IsNonempty H) : ⋂ˢ H ∈ F := by
  letI := hNe
  obtain ⟨U, hUF, hU⟩ := h.finite_lower_bound hHF hFin
  obtain ⟨A, hAH⟩ := hNe
  apply h.upward U hUF (⋂ˢ H)
  · exact subset_sInter_iff_of_nonempty.mpr hU
  · exact subset_trans (sInter_subset_of_mem_of_nonempty hAH) (h.subset_space A (hHF A hAH))

theorem IsFilterOn.finiteIntersectionProperty {F X : V} (h : IsFilterOn F X) :
    HasFiniteIntersectionProperty F :=
  fun _H hHF hFin hNe ↦ h.member_nonempty (h.sInter_mem_of_finite_nonempty hHF hFin hNe)

end LO.FirstOrder.SetTheory
