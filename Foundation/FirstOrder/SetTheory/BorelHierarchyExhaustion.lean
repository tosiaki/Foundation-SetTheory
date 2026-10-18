module

public import Foundation.FirstOrder.SetTheory.BorelHierarchy
public import Foundation.FirstOrder.SetTheory.CountableUnion

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

noncomputable def borelSigmaBelow (T θ : V) : V :=
  {A ∈ ℘ (Topology.space T); ∃ α ∈ θ, A ∈ borelSigma T α}

@[simp] theorem mem_borelSigmaBelow {T θ A : V} :
    A ∈ borelSigmaBelow T θ ↔ A ⊆ Topology.space T ∧ ∃ α ∈ θ, A ∈ borelSigma T α := by
  simp only [borelSigmaBelow, mem_sep_iff, mem_power_iff]

instance borelSigmaBelow.definable : ℒₛₑₜ-function₂[V] borelSigmaBelow := by
  have hd : ℒₛₑₜ-relation₃[V] (fun B T θ ↦ ∀ A, A ∈ B ↔
      A ⊆ Topology.space T ∧ ∃ α ∈ θ, A ∈ borelSigma T α) := by definability
  apply hd.of_iff
  intro v
  change v 0 = borelSigmaBelow (v 1) (v 2) ↔ _
  simp only [mem_ext_iff, mem_borelSigmaBelow]

noncomputable def borelPiBelow (T θ : V) : V :=
  {A ∈ ℘ (Topology.space T); ∃ α ∈ θ, A ∈ borelPi T α}

@[simp] theorem mem_borelPiBelow {T θ A : V} :
    A ∈ borelPiBelow T θ ↔ A ⊆ Topology.space T ∧ ∃ α ∈ θ, A ∈ borelPi T α := by
  simp only [borelPiBelow, mem_sep_iff, mem_power_iff]

instance borelPiBelow.definable : ℒₛₑₜ-function₂[V] borelPiBelow := by
  have hd : ℒₛₑₜ-relation₃[V] (fun B T θ ↦ ∀ A, A ∈ B ↔
      A ⊆ Topology.space T ∧ ∃ α ∈ θ, A ∈ borelPi T α) := by definability
  apply hd.of_iff
  intro v
  change v 0 = borelPiBelow (v 1) (v 2) ↔ _
  simp only [mem_ext_iff, mem_borelPiBelow]

private theorem omegaOne_isLimitOrdinal : IsLimitOrdinal (hartogs (ω : V)) := by
  have hw := (hartogs_least_cardinal_above_of_isCardinal (isCardinal_ω (V := V))).2.1
  exact isLimitOrdinal_of_isCardinal_of_ω_subset (hartogs_isCardinal (ω : V))
    ((hartogs_isOrdinal (ω : V)).transitive _ hw)

private theorem zero_mem_omegaOne : (∅ : V) ∈ hartogs (ω : V) := by
  have hw := (hartogs_least_cardinal_above_of_isCardinal (isCardinal_ω (V := V))).2.1
  exact (hartogs_isOrdinal (ω : V)).transitive _ hw _ zero_mem_ω

theorem IsTopologicalSpace.borelSigmaBelow_eq_borelPiBelow {T : V}
    (hT : IsTopologicalSpace T) :
    borelSigmaBelow T (hartogs (ω : V)) = borelPiBelow T (hartogs (ω : V)) := by
  ext A
  constructor
  · intro hA
    obtain ⟨hAX, α, hα, hAs⟩ := mem_borelSigmaBelow.mp hA
    have hs := omegaOne_isLimitOrdinal.succ_mem hα
    exact mem_borelPiBelow.mpr ⟨hAX, succ α, hs,
      hT.borelSigma_subset_borelPi_of_mem ((hartogs_isOrdinal (ω : V)).of_mem hs)
        (by simp) A hAs⟩
  · intro hA
    obtain ⟨hAX, α, hα, hAp⟩ := mem_borelPiBelow.mp hA
    have hs := omegaOne_isLimitOrdinal.succ_mem hα
    exact mem_borelSigmaBelow.mpr ⟨hAX, succ α, hs,
      borelPi_subset_borelSigma_of_mem ((hartogs_isOrdinal (ω : V)).of_mem hs)
        (by simp) A hAp⟩

theorem IsTopologicalSpace.borelSigmaBelow_compl {T A : V} (hT : IsTopologicalSpace T)
    (hA : A ∈ borelSigmaBelow T (hartogs (ω : V))) :
    Topology.space T \ A ∈ borelSigmaBelow T (hartogs (ω : V)) := by
  rw [hT.borelSigmaBelow_eq_borelPiBelow]
  obtain ⟨hAX, α, hα, hAs⟩ := mem_borelSigmaBelow.mp hA
  refine mem_borelPiBelow.mpr ⟨fun x hx ↦ (mem_sdiff_iff.mp hx).1, α, hα, ?_⟩
  apply mem_borelPi.mpr
  refine ⟨fun x hx ↦ (mem_sdiff_iff.mp hx).1, ?_⟩
  rw [relativeComplement_involutive hAX]
  exact hAs

/-- Countable choice selects countably many ranks; their supremum is still
below omega-one. The argument does not require metrizability. -/
theorem IsTopologicalSpace.borelSigmaBelow_sUnion (hCC : HasCountableChoice V)
    {T H : V} (hT : IsTopologicalSpace T)
    (hH : H ⊆ borelSigmaBelow T (hartogs (ω : V))) (hc : H ≤# (ω : V)) :
    ⋃ˢ H ∈ borelSigmaBelow T (hartogs (ω : V)) := by
  have hPi : ∀ A ∈ H, ∃ α ∈ hartogs (ω : V), A ∈ borelPi T α := by
    intro A hA
    have hh := hH A hA
    rw [hT.borelSigmaBelow_eq_borelPiBelow] at hh
    exact (mem_borelPiBelow.mp hh).2
  obtain ⟨g, hg, hRanks⟩ := hCC.select_definable_relation hc
    (fun A α ↦ A ∈ borelPi T α) (by definability) hPi
  have hRg : range g ⊆ hartogs (ω : V) := range_subset_of_mem_function hg
  have hSup := hCC.sUnion_mem_omegaOne hRg
    (range_cardLE_omega_of_mem_function_of_cardLE_omega hc hg)
  have hθ := omegaOne_isLimitOrdinal.succ_mem hSup
  have ho := (hartogs_isOrdinal (ω : V)).of_mem hθ
  have hn : succ (⋃ˢ range g) ≠ ∅ := by
    intro he
    have hm : ⋃ˢ range g ∈ succ (⋃ˢ range g) := by simp
    exact not_mem_empty (he ▸ hm)
  have hX : ⋃ˢ H ⊆ Topology.space T := by
    intro x hx
    obtain ⟨A, hA, hxA⟩ := mem_sUnion_iff.mp hx
    exact (mem_borelSigmaBelow.mp (hH A hA)).1 x hxA
  refine mem_borelSigmaBelow.mpr ⟨hX, succ (⋃ˢ range g), hθ, ?_⟩
  apply (mem_borelSigma_of_nonzero ho hn).mpr
  refine ⟨hX, H, hc, rfl, ?_⟩
  intro A hA
  have hr := value_mem_range hg hA
  letI := (hartogs_isOrdinal (ω : V)).of_mem (hRg _ hr)
  letI := (hartogs_isOrdinal (ω : V)).of_mem hSup
  have hle : g ‘ A ⊆ ⋃ˢ range g := subset_sUnion_of_mem hr
  have hlt : g ‘ A ∈ succ (⋃ˢ range g) :=
    mem_succ_iff.mpr (IsOrdinal.subset_iff.mp hle)
  exact ⟨g ‘ A, hlt, hRanks A hA⟩

theorem IsTopologicalSpace.borelSigmaBelow_isSigmaAlgebra (hCC : HasCountableChoice V)
    {T : V} (hT : IsTopologicalSpace T) :
    IsSigmaAlgebraOfSubsetsOn (borelSigmaBelow T (hartogs (ω : V))) (Topology.space T) := by
  let B := borelSigmaBelow T (hartogs (ω : V))
  have hOpen : Topology.topology T ⊆ B := by
    intro A hA
    exact mem_borelSigmaBelow.mpr ⟨hT.member_subset_space hA, ∅, zero_mem_omegaOne,
      (borelSigma_zero T).symm ▸ hA⟩
  have hUnion (A : V) (hA : A ∈ B) (D : V) (hD : D ∈ B) : A ∪ D ∈ B := by
    have hh : {A} ∪ {D} ⊆ B := by
      intro Z hZ
      rcases mem_union_iff.mp hZ with ha | hd
      · exact (mem_singleton_iff.mp ha).symm ▸ hA
      · exact (mem_singleton_iff.mp hd).symm ▸ hD
    have hc : ({A} ∪ {D} : V) ≤# (ω : V) := by
      obtain ⟨n, hn, he⟩ := (IsFinite.singleton A).union (IsFinite.singleton D)
      exact he.le.trans (cardLE_of_subset ((inferInstance : IsOrdinal (ω : V)).transitive _ hn))
    have hu := hT.borelSigmaBelow_sUnion hCC hh hc
    have he : ⋃ˢ ({A} ∪ {D} : V) = A ∪ D := by
      ext x
      simp only [mem_sUnion_iff, mem_union_iff, mem_singleton_iff]
      constructor
      · rintro ⟨Z, rfl | rfl, hx⟩ <;> tauto
      · rintro (hx | hx)
        · exact ⟨A, Or.inl rfl, hx⟩
        · exact ⟨D, Or.inr rfl, hx⟩
    exact he ▸ hu
  refine ⟨⟨fun A hA ↦ (mem_borelSigmaBelow.mp hA).1,
    hOpen _ hT.empty_mem, hOpen _ hT.space_mem, hUnion, ?_,
    fun A hA ↦ hT.borelSigmaBelow_compl hA⟩,
    fun H hH hc ↦ hT.borelSigmaBelow_sUnion hCC hH hc⟩
  intro A hA D hD
  have hh := hT.borelSigmaBelow_compl
    (hUnion _ (hT.borelSigmaBelow_compl hA) _ (hT.borelSigmaBelow_compl hD))
  have hAX := (mem_borelSigmaBelow.mp hA).1
  have he : Topology.space T \ ((Topology.space T \ A) ∪ (Topology.space T \ D)) = A ∩ D := by
    ext x
    simp only [mem_sdiff_iff, mem_union_iff, mem_inter_iff]
    constructor
    · intro h
      exact ⟨by by_contra hn; exact h.2 (Or.inl ⟨h.1, hn⟩),
        by by_contra hn; exact h.2 (Or.inr ⟨h.1, hn⟩)⟩
    · intro h
      exact ⟨hAX x h.1, fun hn ↦ hn.elim (fun hn ↦ hn.2 h.1) (fun hn ↦ hn.2 h.2)⟩
  exact he ▸ hh

theorem IsTopologicalSpace.borelSigmaBelow_eq_borelSets (hCC : HasCountableChoice V)
    {T : V} (hT : IsTopologicalSpace T) :
    borelSigmaBelow T (hartogs (ω : V)) = borelSets T := by
  apply subset_antisymm
  · intro A hA
    obtain ⟨_, α, hα, hAs⟩ := mem_borelSigmaBelow.mp hA
    exact hT.borelSigma_subset_borelSets ((hartogs_isOrdinal (ω : V)).of_mem hα) A hAs
  · apply borelSets_least (hT.borelSigmaBelow_isSigmaAlgebra hCC)
    intro A hA
    exact mem_borelSigmaBelow.mpr ⟨hT.member_subset_space hA, ∅, zero_mem_omegaOne,
      (borelSigma_zero T).symm ▸ hA⟩

theorem IsTopologicalSpace.borelPiBelow_eq_borelSets (hCC : HasCountableChoice V)
    {T : V} (hT : IsTopologicalSpace T) :
    borelPiBelow T (hartogs (ω : V)) = borelSets T :=
  hT.borelSigmaBelow_eq_borelPiBelow.symm.trans (hT.borelSigmaBelow_eq_borelSets hCC)

theorem IsTopologicalSpace.mem_borelSets_iff_exists_sigma (hCC : HasCountableChoice V)
    {T A : V} (hT : IsTopologicalSpace T) :
    A ∈ borelSets T ↔ ∃ α ∈ hartogs (ω : V), A ∈ borelSigma T α := by
  constructor
  · intro hA
    rw [← hT.borelSigmaBelow_eq_borelSets hCC] at hA
    exact (mem_borelSigmaBelow.mp hA).2
  · rintro ⟨α, hα, hA⟩
    exact hT.borelSigma_subset_borelSets ((hartogs_isOrdinal (ω : V)).of_mem hα) A hA

theorem IsTopologicalSpace.mem_borelSets_iff_exists_pi (hCC : HasCountableChoice V)
    {T A : V} (hT : IsTopologicalSpace T) :
    A ∈ borelSets T ↔ ∃ α ∈ hartogs (ω : V), A ∈ borelPi T α := by
  constructor
  · intro hA
    rw [← hT.borelPiBelow_eq_borelSets hCC] at hA
    exact (mem_borelPiBelow.mp hA).2
  · rintro ⟨α, hα, hA⟩
    exact hT.borelPi_subset_borelSets ((hartogs_isOrdinal (ω : V)).of_mem hα) A hA

end LO.FirstOrder.SetTheory
