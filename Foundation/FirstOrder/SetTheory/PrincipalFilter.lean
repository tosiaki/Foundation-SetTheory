module

public import Foundation.FirstOrder.SetTheory.Ultrafilter

@[expose] public section

namespace LO.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- Supersets of A within the specified underlying set X. Properness
requires A to be a nonempty subset of X. -/
noncomputable def principalFilter (A X : V) : V := {B ∈ ℘ X ; A ⊆ B}

@[simp] lemma mem_principalFilter {A X B : V} : B ∈ principalFilter A X ↔ B ⊆ X ∧ A ⊆ B := by
  simp only [principalFilter, mem_sep_iff, mem_power_iff]

instance principalFilter.definable : ℒₛₑₜ-function₂[V] principalFilter := by
  have hd : ℒₛₑₜ-relation₃[V] (fun F A X ↦ ∀ B, B ∈ F ↔ B ⊆ X ∧ A ⊆ B) := by definability
  apply hd.of_iff
  intro v
  change v 0 = principalFilter (v 1) (v 2) ↔ _
  simp only [mem_ext_iff, mem_principalFilter]

def IsPrincipalFilterOn (F X : V) : Prop :=
  ∃ A : V, A ⊆ X ∧ IsNonempty A ∧ F = principalFilter A X

instance IsPrincipalFilterOn.definable : ℒₛₑₜ-relation[V] IsPrincipalFilterOn := by
  unfold IsPrincipalFilterOn
  definability

theorem principalFilter_isFilter {A X : V} (hAX : A ⊆ X) (hA : IsNonempty A) :
    IsFilterOn (principalFilter A X) X := by
  constructor
  · exact fun B hB ↦ (mem_principalFilter.mp hB).1
  · exact mem_principalFilter.mpr ⟨subset_refl _, hAX⟩
  · intro h
    obtain ⟨a, ha⟩ := hA
    exact not_mem_empty ((mem_principalFilter.mp h).2 a ha)
  · intro B hB C hC
    have hb := mem_principalFilter.mp hB
    have hc := mem_principalFilter.mp hC
    exact mem_principalFilter.mpr ⟨fun x hx ↦ hb.1 x (mem_inter_iff.mp hx).1,
      fun x hx ↦ mem_inter_iff.mpr ⟨hb.2 x hx, hc.2 x hx⟩⟩
  · intro B hB C hBC hCX
    exact mem_principalFilter.mpr ⟨hCX, subset_trans (mem_principalFilter.mp hB).2 hBC⟩

theorem IsPrincipalFilterOn.isFilter {F X : V} (h : IsPrincipalFilterOn F X) : IsFilterOn F X := by
  obtain ⟨A, hAX, hA, rfl⟩ := h
  exact principalFilter_isFilter hAX hA

theorem IsFilterOn.eq_principal_of_singleton_mem {F X x : V} (hF : IsFilterOn F X)
    (hx : ({x} : V) ∈ F) : F = principalFilter {x} X := by
  ext A
  constructor
  · intro hA
    refine mem_principalFilter.mpr ⟨hF.subset_space A hA, ?_⟩
    obtain ⟨y, hy⟩ := hF.member_nonempty (hF.inter_mem {x} hx A hA)
    obtain ⟨hyx, hyA⟩ := mem_inter_iff.mp hy
    have hxA : x ∈ A := (mem_singleton_iff.mp hyx) ▸ hyA
    intro z hz
    exact (mem_singleton_iff.mp hz) ▸ hxA
  · intro hA
    have ha := mem_principalFilter.mp hA
    exact hF.upward {x} hx A ha.2 ha.1

theorem IsUltrafilterOn.isPrincipal_iff_singleton_mem {F X : V} (hF : IsUltrafilterOn F X) :
    IsPrincipalFilterOn F X ↔ ∃ x ∈ X, ({x} : V) ∈ F := by
  constructor
  · rintro ⟨A, hAX, hA, hEq⟩
    obtain ⟨x, hx⟩ := hA
    have hxX := hAX x hx
    refine ⟨x, hxX, ?_⟩
    have hsX : ({x} : V) ⊆ X := by intro y hy; exact (mem_singleton_iff.mp hy) ▸ hxX
    rcases hF.2 {x} hsX with h | h
    · exact h
    · have hm := (mem_principalFilter.mp (hEq ▸ h)).2 x hx
      exact ((mem_sdiff_iff.mp hm).2 (by simp)).elim
  · rintro ⟨x, hx, hsing⟩
    exact ⟨{x}, by intro y hy; exact (mem_singleton_iff.mp hy) ▸ hx,
      ⟨x, by simp⟩, hF.1.eq_principal_of_singleton_mem hsing⟩

/-- A filter able to omit each individual point cannot be principal,
even when its possible generator was allowed to be infinite. -/
theorem not_isPrincipalFilterOn_of_omits_points {F X : V}
    (hOmit : ∀ x ∈ X, ∃ A ∈ F, x ∉ A) : ¬ IsPrincipalFilterOn F X := by
  rintro ⟨B, hBX, hB, heq⟩
  obtain ⟨x, hx⟩ := hB
  obtain ⟨A, hA, hxA⟩ := hOmit x (hBX x hx)
  exact hxA ((mem_principalFilter.mp (heq ▸ hA)).2 x hx)

end LO.FirstOrder.SetTheory
