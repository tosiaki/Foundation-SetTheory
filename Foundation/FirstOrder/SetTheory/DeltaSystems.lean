module

public import Foundation.FirstOrder.SetTheory.FiniteSubsetTransport
public import Foundation.FirstOrder.SetTheory.FreshOrdinalSequence

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A delta system (sunflower), with the pairwise intersections equal to its root.
Only distinct members are compared. -/
def IsDeltaSystem (H r : V) : Prop :=
  ∀ a ∈ H, ∀ b ∈ H, a ≠ b → a ∩ b = r

instance IsDeltaSystem.definable : ℒₛₑₜ-relation[V] IsDeltaSystem := by
  unfold IsDeltaSystem
  definability

theorem IsDeltaSystem.of_subset {H K r : V} (h : IsDeltaSystem H r) (hKH : K ⊆ H) :
    IsDeltaSystem K r := fun a ha b hb hn ↦ h a (hKH a ha) b (hKH b hb) hn

noncomputable def finiteSizeSlice (A n : V) : V := {a ∈ A; a ≋ n}

@[simp] theorem mem_finiteSizeSlice {a A n : V} :
    a ∈ finiteSizeSlice A n ↔ a ∈ A ∧ a ≋ n := mem_sep_iff

instance finiteSizeSlice.definable : ℒₛₑₜ-function₂[V] finiteSizeSlice := by
  have hd : ℒₛₑₜ-relation₃[V] (fun B A n ↦ ∀ a, a ∈ B ↔ a ∈ A ∧ a ≋ n) := by definability
  apply hd.of_iff
  intro v
  change v 0 = finiteSizeSlice (v 1) (v 2) ↔ _
  simp only [mem_ext_iff, mem_finiteSizeSlice]

noncomputable def pointFamily (A x : V) : V := {a ∈ A; x ∈ a}

@[simp] theorem mem_pointFamily {a A x : V} : a ∈ pointFamily A x ↔ a ∈ A ∧ x ∈ a := mem_sep_iff

instance pointFamily.definable : ℒₛₑₜ-function₂[V] pointFamily := by
  have hd : ℒₛₑₜ-relation₃[V] (fun B A x ↦ ∀ a, a ∈ B ↔ a ∈ A ∧ x ∈ a) := by definability
  apply hd.of_iff
  intro v
  change v 0 = pointFamily (v 1) (v 2) ↔ _
  simp only [mem_ext_iff, mem_pointFamily]

/-- A countable, set-coded cover by countable sets has countable union under AC. -/
theorem HasChoice.countable_of_indexed_cover (hAC : HasChoice V) {A I e Y : V}
    (hI : I ≤# (ω : V)) (he : e ∈ Y ^ I)
    (hEach : ∀ i ∈ I, e ‘ i ≤# (ω : V)) (hCover : A ⊆ ⋃ˢ range e) : A ≤# (ω : V) := by
  apply (cardLE_of_subset hCover).trans
  apply hAC.sUnion_cardLE_of_bound isCardinal_ω (subset_refl _)
    (range_cardLE_omega_of_mem_function_of_cardLE_omega hI he)
  intro B hB
  obtain ⟨i, hiB⟩ := mem_range_iff.mp hB
  have hi := (mem_of_mem_functions he hiB).1
  exact (value_eq_of_kpair_mem he hiB) ▸ hEach i hi

theorem exists_uncountable_finiteSizeSlice (hAC : HasChoice V) {A : V}
    (hA : ¬ A ≤# (ω : V)) (hFin : ∀ a ∈ A, IsFinite a) :
    ∃ n ∈ (ω : V), ¬ finiteSizeSlice A n ≤# (ω : V) := by
  by_contra hn
  push_neg at hn
  obtain ⟨e, he, heg⟩ := graph_exists_mem_function_of_definableFunction (ω : V) (℘ A)
    (finiteSizeSlice A) (by definability)
    (fun n _ ↦ mem_power_iff.mpr (fun a ha ↦ (mem_finiteSizeSlice.mp ha).1))
  have hv n (hn : n ∈ (ω : V)) : e ‘ n = finiteSizeSlice A n :=
    value_eq_of_kpair_mem he ((heg n hn _).mpr rfl)
  apply hA
  apply hAC.countable_of_indexed_cover (CardLE.refl _) he
    (fun n h ↦ by rw [hv n h]; exact hn n h)
  intro a ha
  obtain ⟨n, hn, han⟩ := hFin a ha
  exact mem_sUnion_iff.mpr ⟨finiteSizeSlice A n,
    mem_range_of_kpair_mem ((heg n hn _).mpr rfl), mem_finiteSizeSlice.mpr ⟨ha, han⟩⟩

/-- Only countably many members can meet a countable set when all point families are countable. -/
theorem countable_meeting_family (hAC : HasChoice V) {A U : V}
    (hU : U ≤# (ω : V)) (hPoints : ∀ x, pointFamily A x ≤# (ω : V)) :
    {a ∈ A; ∃ x ∈ U, x ∈ a} ≤# (ω : V) := by
  obtain ⟨e, he, heg⟩ := graph_exists_mem_function_of_definableFunction U (℘ A)
    (pointFamily A) (by definability)
    (fun x _ ↦ mem_power_iff.mpr (fun a ha ↦ (mem_pointFamily.mp ha).1))
  apply hAC.countable_of_indexed_cover hU he
    (fun x hx ↦ (value_eq_of_kpair_mem he ((heg x hx _).mpr rfl)).symm ▸ hPoints x)
  intro a ha
  obtain ⟨haA, x, hx, hxa⟩ := mem_sep_iff.mp ha
  exact mem_sUnion_iff.mpr ⟨pointFamily A x,
    mem_range_of_kpair_mem ((heg x hx _).mpr rfl), mem_pointFamily.mpr ⟨haA, hxa⟩⟩

end LO.FirstOrder.SetTheory
