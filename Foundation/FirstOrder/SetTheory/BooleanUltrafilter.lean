module

public import Foundation.FirstOrder.SetTheory.BooleanGeneratedFilter

@[expose] public section

namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

def IsBooleanUltrafilterOn (F B j m c z o : V) : Prop :=
  IsBooleanFilterOn F B j m c z o ∧ ∀ a ∈ B, a ∈ F ∨ c ‘ a ∈ F
def IsPrimeBooleanIdealOn (I B j m c z o : V) : Prop :=
  IsBooleanIdealOn I B j m c z o ∧ ∀ a ∈ B, a ∈ I ∨ c ‘ a ∈ I
def IsMaximalBooleanFilterOn (F B j m c z o : V) : Prop :=
  IsBooleanFilterOn F B j m c z o ∧
    ∀ G : V, IsBooleanFilterOn G B j m c z o → F ⊆ G → G = F
def IsMaximalBooleanIdealOn (I B j m c z o : V) : Prop :=
  IsBooleanIdealOn I B j m c z o ∧
    ∀ K : V, IsBooleanIdealOn K B j m c z o → I ⊆ K → K = I

instance IsBooleanUltrafilterOn.definable : Language.Definable ℒₛₑₜ (fun v : Fin 7 → V ↦
    IsBooleanUltrafilterOn (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)) := by
  unfold IsBooleanUltrafilterOn IsBooleanFilterOn booleanOrder booleanDifference
  definability
instance IsPrimeBooleanIdealOn.definable : Language.Definable ℒₛₑₜ (fun v : Fin 7 → V ↦
    IsPrimeBooleanIdealOn (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)) := by
  unfold IsPrimeBooleanIdealOn IsBooleanIdealOn booleanOrder booleanDifference
  definability
instance IsMaximalBooleanFilterOn.definable : Language.Definable ℒₛₑₜ (fun v : Fin 7 → V ↦
    IsMaximalBooleanFilterOn (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)) := by
  unfold IsMaximalBooleanFilterOn IsBooleanFilterOn booleanOrder booleanDifference
  aesop (config := { maxRuleApplications := 1000, terminal := true }) (rule_sets := [Definability])
instance IsMaximalBooleanIdealOn.definable : Language.Definable ℒₛₑₜ (fun v : Fin 7 → V ↦
    IsMaximalBooleanIdealOn (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)) := by
  unfold IsMaximalBooleanIdealOn IsBooleanIdealOn booleanOrder booleanDifference
  aesop (config := { maxRuleApplications := 1000, terminal := true }) (rule_sets := [Definability])

namespace IsBooleanAlgebraOn
variable {B j m c z o : V} (h : IsBooleanAlgebraOn B j m c z o)
include h

/-- Duality interchanges filters and ideals while leaving complement unchanged. -/
theorem dual_order_iff {a b : V} (ha : a ∈ B) (hb : b ∈ B) :
    ⟨a, b⟩ₖ ∈ booleanOrder B j c o ↔ ⟨b, a⟩ₖ ∈ booleanOrder B m c z := by
  rw [h.dual.order_iff_meet_eq ha hb, h.order_iff_join_eq hb ha, h.join_comm ha hb]

theorem ideal_iff_dual_filter {I : V} :
    IsBooleanIdealOn I B j m c z o ↔ IsBooleanFilterOn I B m j c o z := by
  constructor
  · intro hI
    refine ⟨hI.1, hI.2.1, hI.2.2.1, hI.2.2.2.1, ?_⟩
    intro a ha b hb hab
    exact hI.2.2.2.2 a ha b hb ((h.dual_order_iff (hI.1 a ha) hb).mp hab)
  · intro hI
    refine ⟨hI.1, hI.2.1, hI.2.2.1, hI.2.2.2.1, ?_⟩
    intro a ha b hb hba
    exact hI.upward ha hb ((h.dual_order_iff (hI.1 a ha) hb).mpr hba)

theorem primeIdeal_iff_dual_ultrafilter {I : V} :
    IsPrimeBooleanIdealOn I B j m c z o ↔ IsBooleanUltrafilterOn I B m j c o z := by
  simp only [IsPrimeBooleanIdealOn, IsBooleanUltrafilterOn, h.ideal_iff_dual_filter]

theorem maximalIdeal_iff_dual_maximalFilter {I : V} :
    IsMaximalBooleanIdealOn I B j m c z o ↔ IsMaximalBooleanFilterOn I B m j c o z := by
  simp only [IsMaximalBooleanIdealOn, IsMaximalBooleanFilterOn, h.ideal_iff_dual_filter]

theorem filter_complement_not_mem {F a : V} (hF : IsBooleanFilterOn F B j m c z o)
    (ha : a ∈ F) : c ‘ a ∉ F := by
  intro hc
  have he := hF.meet_mem ha hc
  rw [h.meet_compl (hF.1 a ha)] at he
  exact hF.zero_not_mem he

theorem booleanUltrafilter_isMaximal {F : V} (hF : IsBooleanUltrafilterOn F B j m c z o) :
    IsMaximalBooleanFilterOn F B j m c z o := by
  refine ⟨hF.1, ?_⟩
  intro G hG hFG
  apply subset_antisymm _ hFG
  intro a ha
  by_contra haF
  have hc := (hF.2 a (hG.1 a ha)).resolve_left haF
  exact h.filter_complement_not_mem hG ha (hFG _ hc)

theorem primeBooleanIdeal_isMaximal {I : V} (hI : IsPrimeBooleanIdealOn I B j m c z o) :
    IsMaximalBooleanIdealOn I B j m c z o :=
  h.maximalIdeal_iff_dual_maximalFilter.mpr
    (h.dual.booleanUltrafilter_isMaximal (h.primeIdeal_iff_dual_ultrafilter.mp hI))

theorem filter_meet_ne_zero_of_complement_absent {F a b : V}
    (hF : IsBooleanFilterOn F B j m c z o) (ha : a ∈ B) (hb : b ∈ F)
    (hc : c ‘ a ∉ F) : m ‘ ⟨b, a⟩ₖ ≠ z := by
  intro he
  apply hc
  apply hF.upward hb (h.compl_mem ha)
  apply mem_booleanOrder.mpr
  refine ⟨hF.1 b hb, h.compl_mem ha, ?_⟩
  unfold booleanDifference
  rwa [h.compl_involutive ha]

variable [V ⊧ₘ* 𝗭𝗙]

/-- Adjoining an element whose complement is absent preserves FIP. The
finite remainder may be empty, so its lower-bound witness starts at one. -/
theorem filter_insert_hasBooleanFIP {F a : V} (hF : IsBooleanFilterOn F B j m c z o)
    (ha : a ∈ B) (hc : c ‘ a ∉ F) : HasBooleanFIP (insert a F) B m c z := by
  refine ⟨?_, ?_⟩
  · intro b hb
    rcases mem_insert.mp hb with rfl | hb
    · exact ha
    · exact hF.1 b hb
  · intro H hH hFin
    have hRest : H \ {a} ⊆ F := by
      intro b hb
      obtain ⟨hbH, hba⟩ := mem_sdiff_iff.mp hb
      rcases mem_insert.mp (hH b hbH) with he | hbF
      · exact (hba (by simp [he])).elim
      · exact hbF
    obtain ⟨b, hbF, hb⟩ := h.filter_finite_lower_bound hF hFin.sdiff hRest
    refine ⟨m ‘ ⟨b, a⟩ₖ, ⟨h.meet_mem hb.1 ha, ?_⟩,
      h.filter_meet_ne_zero_of_complement_absent hF ha hbF hc⟩
    intro d hd
    by_cases he : d = a
    · subst d
      exact h.meet_le_right hb.1 ha
    · have hdRest : d ∈ H \ {a} := mem_sdiff_iff.mpr ⟨hd, by simpa using he⟩
      exact h.order_trans (h.meet_mem hb.1 ha) hb.1 (hF.1 d (hRest d hdRest))
        (h.meet_le_left hb.1 ha) (hb.2 d hdRest)

theorem maximalBooleanFilter_isUltrafilter {F : V} (hF : IsMaximalBooleanFilterOn F B j m c z o) :
    IsBooleanUltrafilterOn F B j m c z o := by
  refine ⟨hF.1, ?_⟩
  intro a ha
  by_cases hc : c ‘ a ∈ F
  · exact Or.inr hc
  · have hFIP := h.filter_insert_hasBooleanFIP hF.1 ha hc
    have hGen := h.generatedBooleanFilter_isFilter hFIP
    have hSub := h.subset_generatedBooleanFilter hFIP.1
    have he := hF.2 _ hGen (fun b hb ↦ hSub b (mem_insert.mpr (Or.inr hb)))
    exact Or.inl (he ▸ hSub a (by simp))

theorem maximalBooleanIdeal_isPrime {I : V} (hI : IsMaximalBooleanIdealOn I B j m c z o) :
    IsPrimeBooleanIdealOn I B j m c z o :=
  h.primeIdeal_iff_dual_ultrafilter.mpr
    (h.dual.maximalBooleanFilter_isUltrafilter (h.maximalIdeal_iff_dual_maximalFilter.mp hI))

theorem booleanUltrafilter_iff_maximal {F : V} :
    IsBooleanUltrafilterOn F B j m c z o ↔ IsMaximalBooleanFilterOn F B j m c z o :=
  ⟨h.booleanUltrafilter_isMaximal, h.maximalBooleanFilter_isUltrafilter⟩
theorem primeBooleanIdeal_iff_maximal {I : V} :
    IsPrimeBooleanIdealOn I B j m c z o ↔ IsMaximalBooleanIdealOn I B j m c z o :=
  ⟨h.primeBooleanIdeal_isMaximal, h.maximalBooleanIdeal_isPrime⟩

end IsBooleanAlgebraOn
end LO.FirstOrder.SetTheory
