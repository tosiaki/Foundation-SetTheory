module

public import Foundation.FirstOrder.SetTheory.BooleanFilters
import Mathlib.Tactic.FinCases

@[expose] public section

namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

def BooleanLowerBound (B m c z H b : V) : Prop :=
  b ∈ B ∧ ∀ a ∈ H, ⟨b, a⟩ₖ ∈ booleanOrder B m c z

def IsBooleanMeet (B m c z H b : V) : Prop :=
  BooleanLowerBound B m c z H b ∧
    ∀ d : V, BooleanLowerBound B m c z H d → ⟨d, b⟩ₖ ∈ booleanOrder B m c z

/-- Every finite subfamily has a nonzero common lower bound. For finite
families this is equivalent to their meet being nonzero (proved below).
The empty subfamily is included and has meet one. -/
def HasBooleanFIP (S B m c z : V) : Prop :=
  S ⊆ B ∧ ∀ H : V, H ⊆ S → IsFinite H → ∃ b : V, BooleanLowerBound B m c z H b ∧ b ≠ z

instance BooleanLowerBound.definable : Language.DefinableRel₆ ℒₛₑₜ (BooleanLowerBound (V := V)) := by
  unfold BooleanLowerBound booleanOrder booleanDifference
  definability
instance IsBooleanMeet.definable : Language.DefinableRel₆ ℒₛₑₜ (IsBooleanMeet (V := V)) := by
  unfold IsBooleanMeet
  apply Language.Definable.and
  · exact BooleanLowerBound.definable
  · apply Language.Definable.all
    apply Language.Definable.imp
    · exact BooleanLowerBound.definable.retraction ![1, 2, 3, 4, 5, 0]
    · apply Language.DefinableRel.comp (P := Membership.mem)
      · exact Language.DefinableFunction₄.comp (F := booleanOrder)
          (by definability) (by definability) (by definability) (by definability)
      · definability
instance HasBooleanFIP.definable : ℒₛₑₜ-relation₅[V] HasBooleanFIP := by
  unfold HasBooleanFIP
  apply Language.Definable.and
  · definability
  · apply Language.Definable.all
    apply Language.Definable.imp
    · definability
    · apply Language.Definable.imp
      · definability
      · apply Language.Definable.exs
        apply Language.Definable.and
        · exact BooleanLowerBound.definable.retraction ![3, 4, 5, 6, 1, 0]
        · definability

/-- Elements above the meet of some finite subfamily. Expressing this as
being above every lower bound avoids choosing a meet or an enumeration. -/
noncomputable def generatedBooleanFilter (S B m c z : V) : V :=
  sep B (fun a ↦ ∃ H : V, H ⊆ S ∧ IsFinite H ∧
    ∀ b : V, BooleanLowerBound B m c z H b → ⟨b, a⟩ₖ ∈ booleanOrder B m c z)
    (by
      apply Language.Definable.exs
      apply Language.Definable.and
      · definability
      · apply Language.Definable.and
        · definability
        · apply Language.Definable.all
          apply Language.Definable.imp
          · exact Language.Definable.substitution
              (f := ![(fun _ : Fin 3 → V ↦ B), (fun _ ↦ m), (fun _ ↦ c), (fun _ ↦ z),
                (fun v ↦ v 1), (fun v ↦ v 0)])
              BooleanLowerBound.definable (by intro i; fin_cases i <;> definability)
          · apply Language.DefinableRel.comp (P := Membership.mem)
            · exact Language.DefinableFunction.const _
            · exact Language.DefinableFunction₂.comp (F := kpair)
                (Language.DefinableFunction.projection 0)
                (Language.DefinableFunction.projection 2))

@[simp] theorem mem_generatedBooleanFilter {S B m c z a : V} :
    a ∈ generatedBooleanFilter S B m c z ↔ a ∈ B ∧ ∃ H : V, H ⊆ S ∧ IsFinite H ∧
      ∀ b : V, BooleanLowerBound B m c z H b → ⟨b, a⟩ₖ ∈ booleanOrder B m c z := mem_sep_iff

instance generatedBooleanFilter.definable : Language.DefinableFunction₅ ℒₛₑₜ
    (generatedBooleanFilter (V := V)) := by
  have hd : Language.DefinableRel₆ ℒₛₑₜ (fun F S B m c z : V ↦ ∀ a,
      a ∈ F ↔ a ∈ B ∧ ∃ H : V, H ⊆ S ∧ IsFinite H ∧
        ∀ b : V, BooleanLowerBound B m c z H b → ⟨b, a⟩ₖ ∈ booleanOrder B m c z) := by
    apply Language.Definable.all
    apply Language.Definable.biconditional
    · definability
    · apply Language.Definable.and
      · definability
      · apply Language.Definable.exs
        apply Language.Definable.and
        · definability
        · apply Language.Definable.and
          · definability
          · apply Language.Definable.all
            apply Language.Definable.imp
            · exact BooleanLowerBound.definable.retraction ![5, 6, 7, 8, 1, 0]
            · apply Language.DefinableRel.comp (P := Membership.mem)
              · exact Language.DefinableFunction₄.comp (F := booleanOrder)
                  (by definability) (by definability) (by definability) (by definability)
              · definability
  apply hd.of_iff
  intro v
  change v 0 = generatedBooleanFilter (v 1) (v 2) (v 3) (v 4) (v 5) ↔ _
  simp only [mem_ext_iff, mem_generatedBooleanFilter]

variable [V ⊧ₘ* 𝗭𝗙]

namespace IsBooleanAlgebraOn
variable {B j m c z o : V} (h : IsBooleanAlgebraOn B j m c z o)
include h

theorem finite_meet_exists {H : V} (hFin : IsFinite H) (hHB : H ⊆ B) :
    ∃ b : V, IsBooleanMeet B m c z H b := by
  have hAll := finiteSet_induction (P := fun H : V ↦ H ⊆ B → ∃ b : V, IsBooleanMeet B m c z H b)
    (by
      apply Language.Definable.imp
      · definability
      · apply Language.Definable.exs
        exact Language.Definable.substitution
          (f := ![(fun _ : Fin 2 → V ↦ B), (fun _ ↦ m), (fun _ ↦ c), (fun _ ↦ z),
            (fun v ↦ v 1), (fun v ↦ v 0)])
          IsBooleanMeet.definable (by intro i; fin_cases i <;> definability)) (by
      intro _
      exact ⟨o, ⟨h.one_mem, by simp⟩, fun d hd ↦ h.le_one hd.1⟩) (by
      intro x H ih hIns
      have hx : x ∈ B := hIns x (by simp)
      have hHB : H ⊆ B := fun a ha ↦ hIns a (mem_insert.mpr (Or.inr ha))
      obtain ⟨b, hb⟩ := ih hHB
      refine ⟨m ‘ ⟨x, b⟩ₖ, ⟨h.meet_mem hx hb.1.1, ?_⟩, ?_⟩
      · intro a ha
        rcases mem_insert.mp ha with rfl | ha
        · exact h.meet_le_left hx hb.1.1
        · exact h.order_trans (h.meet_mem hx hb.1.1) hb.1.1 (hHB a ha)
            (h.meet_le_right hx hb.1.1) (hb.1.2 a ha)
      · intro d hd
        apply h.le_meet hx hb.1.1 hd.1
        · exact hd.2 x (by simp)
        · exact hb.2 d ⟨hd.1, fun a ha ↦ hd.2 a (mem_insert.mpr (Or.inr ha))⟩) hFin
  exact hAll hHB

theorem booleanFIP_iff_finite_meets_nonzero {S : V} : HasBooleanFIP S B m c z ↔
    S ⊆ B ∧ ∀ H : V, H ⊆ S → IsFinite H → ∀ b : V, IsBooleanMeet B m c z H b → b ≠ z := by
  constructor
  · intro hF
    refine ⟨hF.1, ?_⟩
    intro H hHS hFin b hb he
    obtain ⟨d, hd, hdz⟩ := hF.2 H hHS hFin
    have hdb := hb.2 d hd
    rw [he] at hdb
    exact hdz (h.order_antisymm hd.1 h.zero_mem hdb (h.zero_le hd.1))
  · intro hF
    refine ⟨hF.1, ?_⟩
    intro H hHS hFin
    obtain ⟨b, hb⟩ := h.finite_meet_exists hFin (subset_trans hHS hF.1)
    exact ⟨b, hb.1, hF.2 H hHS hFin b hb⟩

theorem filter_finite_lower_bound {F H : V} (hF : IsBooleanFilterOn F B j m c z o)
    (hFin : IsFinite H) (hHF : H ⊆ F) : ∃ b ∈ F, BooleanLowerBound B m c z H b := by
  have hAll := finiteSet_induction (P := fun H : V ↦ H ⊆ F → ∃ b ∈ F, BooleanLowerBound B m c z H b)
    (by
      apply Language.Definable.imp
      · definability
      · apply Language.Definable.exs
        apply Language.Definable.and
        · definability
        · exact Language.Definable.substitution
            (f := ![(fun _ : Fin 2 → V ↦ B), (fun _ ↦ m), (fun _ ↦ c), (fun _ ↦ z),
              (fun v ↦ v 1), (fun v ↦ v 0)])
            BooleanLowerBound.definable (by intro i; fin_cases i <;> definability)) (by
      intro _
      exact ⟨o, hF.one_mem, h.one_mem, by simp⟩) (by
      intro x H ih hIns
      have hx : x ∈ F := hIns x (by simp)
      obtain ⟨b, hbF, hb⟩ := ih (fun a ha ↦ hIns a (mem_insert.mpr (Or.inr ha)))
      refine ⟨m ‘ ⟨x, b⟩ₖ, hF.meet_mem hx hbF, h.meet_mem (hF.1 x hx) hb.1, ?_⟩
      intro a ha
      rcases mem_insert.mp ha with rfl | ha
      · exact h.meet_le_left (hF.1 _ hx) hb.1
      · exact h.order_trans (h.meet_mem (hF.1 x hx) hb.1) hb.1
          (hF.1 a (hIns a (mem_insert.mpr (Or.inr ha))))
          (h.meet_le_right (hF.1 x hx) hb.1) (hb.2 a ha)) hFin
  exact hAll hHF

theorem filter_hasBooleanFIP {F : V} (hF : IsBooleanFilterOn F B j m c z o) :
    HasBooleanFIP F B m c z := by
  refine ⟨hF.1, ?_⟩
  intro H hHF hFin
  obtain ⟨b, hbF, hb⟩ := h.filter_finite_lower_bound hF hFin hHF
  exact ⟨b, hb, fun he ↦ hF.zero_not_mem (he ▸ hbF)⟩

theorem generatedBooleanFilter_isFilter {S : V} (hS : HasBooleanFIP S B m c z) :
    IsBooleanFilterOn (generatedBooleanFilter S B m c z) B j m c z o := by
  refine ⟨sep_subset, ?_, ?_, ?_, ?_⟩
  · apply mem_generatedBooleanFilter.mpr
    refine ⟨h.one_mem, ∅, by simp, ?_, fun b hb ↦ h.le_one hb.1⟩
    simpa using (IsFinite.of_mem_ω (V := V) zero_mem_ω)
  · intro hz
    obtain ⟨_, H, hHS, hFin, hBound⟩ := mem_generatedBooleanFilter.mp hz
    obtain ⟨b, hb, hbz⟩ := hS.2 H hHS hFin
    exact hbz (h.order_antisymm hb.1 h.zero_mem (hBound b hb) (h.zero_le hb.1))
  · intro a ha d hd
    obtain ⟨haB, H, hHS, hHFin, hHa⟩ := mem_generatedBooleanFilter.mp ha
    obtain ⟨hdB, K, hKS, hKFin, hKd⟩ := mem_generatedBooleanFilter.mp hd
    apply mem_generatedBooleanFilter.mpr
    refine ⟨h.meet_mem haB hdB, H ∪ K, ?_, hHFin.union hKFin, ?_⟩
    · intro x hx
      rcases mem_union_iff.mp hx with hx | hx
      · exact hHS x hx
      · exact hKS x hx
    · intro b hb
      exact h.le_meet haB hdB hb.1
        (hHa b ⟨hb.1, fun x hx ↦ hb.2 x (mem_union_iff.mpr (Or.inl hx))⟩)
        (hKd b ⟨hb.1, fun x hx ↦ hb.2 x (mem_union_iff.mpr (Or.inr hx))⟩)
  · intro a ha d hd had
    obtain ⟨haB, H, hHS, hFin, hHa⟩ := mem_generatedBooleanFilter.mp ha
    exact mem_generatedBooleanFilter.mpr ⟨hd, H, hHS, hFin,
      fun b hb ↦ h.order_trans hb.1 haB hd (hHa b hb) had⟩

theorem subset_generatedBooleanFilter {S : V} (hSB : S ⊆ B) :
    S ⊆ generatedBooleanFilter S B m c z := by
  intro a ha
  apply mem_generatedBooleanFilter.mpr
  refine ⟨hSB a ha, {a}, ?_, IsFinite.singleton a, ?_⟩
  · intro x hx
    have he : x = a := by simpa using hx
    exact he.symm ▸ ha
  · exact fun b hb ↦ hb.2 a (by simp)

theorem generatedBooleanFilter_least {S F : V} (hF : IsBooleanFilterOn F B j m c z o)
    (hSF : S ⊆ F) : generatedBooleanFilter S B m c z ⊆ F := by
  intro a ha
  obtain ⟨haB, H, hHS, hFin, hHa⟩ := mem_generatedBooleanFilter.mp ha
  obtain ⟨b, hbF, hb⟩ := h.filter_finite_lower_bound hF hFin (subset_trans hHS hSF)
  exact hF.upward hbF haB (hHa b hb)

theorem generatedBooleanFilter_eq_of_filter {F : V} (hF : IsBooleanFilterOn F B j m c z o) :
    generatedBooleanFilter F B m c z = F :=
  subset_antisymm (h.generatedBooleanFilter_least hF (subset_refl F))
    (h.subset_generatedBooleanFilter hF.1)

theorem booleanFIP_zero_not_mem {S : V} (hS : HasBooleanFIP S B m c z) : z ∉ S :=
  fun hz ↦ (h.generatedBooleanFilter_isFilter hS).zero_not_mem (h.subset_generatedBooleanFilter hS.1 z hz)

theorem generatedBooleanFilter_unique {S F : V} (hS : HasBooleanFIP S B m c z)
    (hF : IsBooleanFilterOn F B j m c z o) (hSF : S ⊆ F)
    (hLeast : ∀ G : V, IsBooleanFilterOn G B j m c z o → S ⊆ G → F ⊆ G) :
    F = generatedBooleanFilter S B m c z :=
  subset_antisymm (hLeast _ (h.generatedBooleanFilter_isFilter hS) (h.subset_generatedBooleanFilter hS.1))
    (h.generatedBooleanFilter_least hF hSF)

end IsBooleanAlgebraOn
end LO.FirstOrder.SetTheory
