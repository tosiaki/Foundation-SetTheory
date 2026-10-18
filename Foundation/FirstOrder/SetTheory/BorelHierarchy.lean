module

public import Foundation.FirstOrder.SetTheory.GeneratedSigmaAlgebra
public import Foundation.FirstOrder.SetTheory.Recursion

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- Relative complements of members of a family of subsets of X. -/
noncomputable def complementFamily (X H : V) : V :=
  {A ∈ ℘ X; X \ A ∈ H}

@[simp] theorem mem_complementFamily {X H A : V} :
    A ∈ complementFamily X H ↔ A ⊆ X ∧ X \ A ∈ H := by
  simp only [complementFamily, mem_sep_iff, mem_power_iff]

instance complementFamily.definable : ℒₛₑₜ-function₂[V] complementFamily := by
  have hd : ℒₛₑₜ-relation₃[V] (fun C X H ↦ ∀ A,
      A ∈ C ↔ A ⊆ X ∧ X \ A ∈ H) := by definability
  apply hd.of_iff
  intro v
  change v 0 = complementFamily (v 1) (v 2) ↔ _
  simp only [mem_ext_iff, mem_complementFamily]

/-- Countable unions, including the empty union. The family H need not
itself be countable; only the subfamily witnessing a particular union is. -/
noncomputable def countableUnionFamily (X H : V) : V :=
  {A ∈ ℘ X; ∃ K, K ⊆ H ∧ K ≤# (ω : V) ∧ A = ⋃ˢ K}

@[simp] theorem mem_countableUnionFamily {X H A : V} :
    A ∈ countableUnionFamily X H ↔ A ⊆ X ∧
      ∃ K, K ⊆ H ∧ K ≤# (ω : V) ∧ A = ⋃ˢ K := by
  simp only [countableUnionFamily, mem_sep_iff, mem_power_iff]

instance countableUnionFamily.definable : ℒₛₑₜ-function₂[V] countableUnionFamily := by
  have hd : ℒₛₑₜ-relation₃[V] (fun C X H ↦ ∀ A,
      A ∈ C ↔ A ⊆ X ∧ ∃ K, K ⊆ H ∧ K ≤# (ω : V) ∧ A = ⋃ˢ K) := by definability
  apply hd.of_iff
  intro v
  change v 0 = countableUnionFamily (v 1) (v 2) ↔ _
  simp only [mem_ext_iff, mem_countableUnionFamily]

theorem relativeComplement_involutive {X A : V} (hA : A ⊆ X) : X \ (X \ A) = A := by
  ext x
  simp only [mem_sdiff_iff]
  constructor
  · intro h
    by_contra hn
    exact h.2 ⟨h.1, hn⟩
  · intro hx
    exact ⟨hA x hx, fun h ↦ h.2 hx⟩

/-- Zero-indexed hierarchy: the first level is the topology. Every later
level consists of countable unions from all earlier complementary levels.
In particular, a limit level is not merely the union of earlier levels. -/
noncomputable def borelHierarchyStep (T r : V) : V := by
  classical
  exact if domain r = ∅ then Topology.topology T else
    countableUnionFamily (Topology.space T)
      (complementFamily (Topology.space T) (⋃ˢ range r))

instance borelHierarchyStep.definable : ℒₛₑₜ-function₂[V] borelHierarchyStep := by
  classical
  have hd : ℒₛₑₜ-relation₃[V] (fun y T r ↦
      (domain r = ∅ ∧ y = Topology.topology T) ∨
      (domain r ≠ ∅ ∧ y = countableUnionFamily (Topology.space T)
        (complementFamily (Topology.space T) (⋃ˢ range r)))) := by definability
  apply hd.of_iff
  intro v
  change v 0 = borelHierarchyStep (v 1) (v 2) ↔ _
  dsimp [borelHierarchyStep]
  split <;> simp_all

private theorem borelHierarchyStep_fixed_definable (T : V) :
    ℒₛₑₜ-function₁[V] (borelHierarchyStep T) :=
  Language.DefinableFunction₂.comp (F := borelHierarchyStep)
    (Language.DefinableFunction.const T) (Language.DefinableFunction.projection 0)

variable [V ⊧ₘ* 𝗭𝗙]

noncomputable def borelSigma (T α : V) : V :=
  IsOrdinal.transfiniteRecursionValueFn (borelHierarchyStep T) α

instance borelSigma.definable : ℒₛₑₜ-function₂[V] borelSigma :=
  IsOrdinal.transfiniteRecursionValueFnVar_definable borelHierarchyStep
    borelHierarchyStep.definable

noncomputable def borelPi (T α : V) : V :=
  complementFamily (Topology.space T) (borelSigma T α)

instance borelPi.definable : ℒₛₑₜ-function₂[V] borelPi := by
  unfold borelPi
  exact Language.DefinableFunction₂.comp (F := complementFamily)
    (Language.DefinableFunction₁.comp (F := Topology.space)
      (Language.DefinableFunction.projection 0)) borelSigma.definable

@[simp] theorem mem_borelPi {T α A : V} :
    A ∈ borelPi T α ↔ A ⊆ Topology.space T ∧ Topology.space T \ A ∈ borelSigma T α :=
  mem_complementFamily

private noncomputable def borelHistory (T α : V) : V :=
  IsOrdinal.transfiniteRecursionValueFnReplacementGraph (borelHierarchyStep T)
    (borelHierarchyStep_fixed_definable T) α

private theorem borelHistory_spec (T α : V) :
    IsFunction (borelHistory T α) ∧ domain (borelHistory T α) = α ∧
      ∀ β ∈ α, ∀ y, ⟨β, y⟩ₖ ∈ borelHistory T α ↔ y = borelSigma T β :=
  IsOrdinal.transfiniteRecursionValueFnReplacementGraph_spec _ _ _

private theorem mem_borelHistory_union {T α A : V} :
    A ∈ ⋃ˢ range (borelHistory T α) ↔ ∃ β ∈ α, A ∈ borelSigma T β := by
  have hs := borelHistory_spec T α
  constructor
  · intro h
    obtain ⟨B, hB, hAB⟩ := mem_sUnion_iff.mp h
    obtain ⟨β, hβB⟩ := mem_range_iff.mp hB
    have hβ : β ∈ α := hs.2.1 ▸ mem_domain_of_kpair_mem hβB
    exact ⟨β, hβ, (hs.2.2 β hβ B).mp hβB ▸ hAB⟩
  · rintro ⟨β, hβ, hA⟩
    exact mem_sUnion_iff.mpr ⟨borelSigma T β,
      mem_range_of_kpair_mem ((hs.2.2 β hβ _).mpr rfl), hA⟩

private theorem borelSigma_eq_step {T α : V} (hα : IsOrdinal α) :
    borelSigma T α = borelHierarchyStep T (borelHistory T α) :=
  (IsOrdinal.transfiniteRecursionValueFn_eq_apply_replacementGraph_of_ordinal
    (borelHierarchyStep T) (borelHierarchyStep_fixed_definable T) hα).symm

@[simp] theorem borelSigma_zero (T : V) : borelSigma T ∅ = Topology.topology T := by
  rw [borelSigma_eq_step (show IsOrdinal (∅ : V) from inferInstance)]
  simp only [borelHierarchyStep, (borelHistory_spec T ∅).2.1, ite_true]

@[simp] theorem mem_borelPi_zero {T A : V} : A ∈ borelPi T ∅ ↔ IsClosed T A := by
  rw [mem_borelPi, borelSigma_zero]
  rfl

/-- A single formula covers both successor and nonzero limit levels. -/
theorem mem_borelSigma_of_nonzero {T α A : V} (hα : IsOrdinal α) (hne : α ≠ ∅) :
    A ∈ borelSigma T α ↔ A ⊆ Topology.space T ∧
      ∃ K, K ≤# (ω : V) ∧ A = ⋃ˢ K ∧
        ∀ B ∈ K, ∃ β ∈ α, B ∈ borelPi T β := by
  rw [borelSigma_eq_step hα]
  simp only [borelHierarchyStep, (borelHistory_spec T α).2.1, hne, ite_false,
    mem_countableUnionFamily]
  constructor
  · rintro ⟨hA, K, hK, hc, he⟩
    refine ⟨hA, K, hc, he, fun B hB ↦ ?_⟩
    obtain ⟨hBX, hBc⟩ := mem_complementFamily.mp (hK B hB)
    obtain ⟨β, hβ, hBcβ⟩ := mem_borelHistory_union.mp hBc
    exact ⟨β, hβ, mem_borelPi.mpr ⟨hBX, hBcβ⟩⟩
  · rintro ⟨hA, K, hc, he, hK⟩
    refine ⟨hA, K, ?_, hc, he⟩
    intro B hB
    obtain ⟨β, hβ, hBβ⟩ := hK B hB
    obtain ⟨hBX, hBcβ⟩ := mem_borelPi.mp hBβ
    exact mem_complementFamily.mpr ⟨hBX, mem_borelHistory_union.mpr ⟨β, hβ, hBcβ⟩⟩

/-- All levels are Borel. This inclusion is already a theorem of ZF;
countable choice is needed later for the converse exhaustion statement. -/
theorem IsTopologicalSpace.borelSigma_subset_borelSets {T α : V}
    (hT : IsTopologicalSpace T) (hα : IsOrdinal α) : borelSigma T α ⊆ borelSets T := by
  have hall : ∀ α : Ordinal V, borelSigma T α.val ⊆ borelSets T := by
    apply transfinite_induction (P := fun α ↦ borelSigma T α ⊆ borelSets T) (by definability)
    intro α ih
    by_cases hz : α.val = ∅
    · rw [hz, borelSigma_zero]
      exact fun U hU ↦ hT.open_mem_borelSets hU
    · intro A hA
      obtain ⟨_, K, hc, he, hK⟩ := (mem_borelSigma_of_nonzero α.ordinal hz).mp hA
      rw [he]
      apply (borelSets_isSigmaAlgebra T).2 K _ hc
      intro B hB
      obtain ⟨β, hβ, hBβ⟩ := hK B hB
      obtain ⟨hBX, hBc⟩ := mem_borelPi.mp hBβ
      have hb := ih ⟨β, α.ordinal.of_mem hβ⟩ (Ordinal.lt_def.mpr hβ) _ hBc
      have hh := (borelSets_isSigmaAlgebra T).1.compl_mem _ hb
      exact relativeComplement_involutive hBX ▸ hh
  exact hall ⟨α, hα⟩

theorem IsTopologicalSpace.borelPi_subset_borelSets {T α : V}
    (hT : IsTopologicalSpace T) (hα : IsOrdinal α) : borelPi T α ⊆ borelSets T := by
  intro A hA
  obtain ⟨hAX, hc⟩ := mem_borelPi.mp hA
  have hh := (borelSets_isSigmaAlgebra T).1.compl_mem _
    (hT.borelSigma_subset_borelSets hα _ hc)
  exact relativeComplement_involutive hAX ▸ hh

theorem borelPi_subset_borelSigma_of_mem {T α β : V}
    (hβ : IsOrdinal β) (hαβ : α ∈ β) : borelPi T α ⊆ borelSigma T β := by
  have hn : β ≠ ∅ := fun he ↦ not_mem_empty (he ▸ hαβ)
  intro A hA
  apply (mem_borelSigma_of_nonzero hβ hn).mpr
  have hc : ({A} : V) ≤# (ω : V) := by
    obtain ⟨n, hn, he⟩ := IsFinite.singleton A
    exact he.le.trans (cardLE_of_subset ((inferInstance : IsOrdinal (ω : V)).transitive _ hn))
  refine ⟨(mem_borelPi.mp hA).1, {A}, hc, by simp, ?_⟩
  intro B hB
  have he := mem_singleton_iff.mp hB
  exact ⟨α, hαβ, he.symm ▸ hA⟩

theorem IsTopologicalSpace.borelSigma_subset_borelPi_of_mem {T α β : V}
    (hT : IsTopologicalSpace T) (hβ : IsOrdinal β) (hαβ : α ∈ β) :
    borelSigma T α ⊆ borelPi T β := by
  intro A hA
  have hAX := (borelSets_isSigmaAlgebra T).1.subset_space A
    (hT.borelSigma_subset_borelSets (hβ.of_mem hαβ) A hA)
  apply mem_borelPi.mpr
  refine ⟨hAX, borelPi_subset_borelSigma_of_mem hβ hαβ _ ?_⟩
  apply mem_borelPi.mpr
  refine ⟨fun x hx ↦ (mem_sdiff_iff.mp hx).1, ?_⟩
  rw [relativeComplement_involutive hAX]
  exact hA

theorem borelSigma_mono_of_nonzero {T α β : V}
    (hα : IsOrdinal α) (hβ : IsOrdinal β) (hne : α ≠ ∅) (hαβ : α ⊆ β) :
    borelSigma T α ⊆ borelSigma T β := by
  have hβne : β ≠ ∅ := by
    intro he
    apply hne
    apply subset_antisymm
    · exact he ▸ hαβ
    · exact empty_subset α
  intro A hA
  obtain ⟨hAX, K, hK, he, hLevels⟩ := (mem_borelSigma_of_nonzero hα hne).mp hA
  exact (mem_borelSigma_of_nonzero hβ hβne).mpr
    ⟨hAX, K, hK, he, fun B hB ↦ by
      obtain ⟨γ, hγ, hBg⟩ := hLevels B hB
      exact ⟨γ, hαβ γ hγ, hBg⟩⟩

end LO.FirstOrder.SetTheory
