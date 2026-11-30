module

public import Foundation.FirstOrder.SetTheory.ConstructibleHierarchyOrdinals

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- An ambient structural criterion for being an initial limit stage of L.
The conversion of an internal hierarchy formula into these ambient
conditions is a separate absoluteness obligation. -/
def IsConstructibleStageClosed (M : V) : Prop :=
  (∀ α ∈ M, IsOrdinal α → constructibleHierarchy α ∈ M) ∧
  (∀ x ∈ M, ∃ α ∈ M, IsOrdinal α ∧ x ∈ constructibleHierarchy α)

instance IsConstructibleStageClosed.definable :
    ℒₛₑₜ-predicate[V] (IsConstructibleStageClosed (V := V)) := by
  unfold IsConstructibleStageClosed
  definability

theorem isConstructibleStageClosed_empty :
    IsConstructibleStageClosed (∅ : V) := by
  constructor
  · intro α hα; exact False.elim (not_mem_empty hα)
  · intro x hx; exact False.elim (not_mem_empty hx)

/-- An actual limit stage has both ambient stage closure and local
coverage by strictly earlier stages. -/
theorem isConstructibleStageClosed_limit {α : V} (hα : IsLimitOrdinal α) :
    IsConstructibleStageClosed (constructibleHierarchy α) := by
  constructor
  · intro β hβ hβOrd
    exact constructibleHierarchy_mem_of_mem hα.1
      ((ordinal_mem_constructibleHierarchy_iff hα.1 hβOrd).mp hβ)
  · intro x hx
    obtain ⟨β,hβα,hxβ⟩ := (mem_constructibleHierarchy_limit hα).mp hx
    exact ⟨β,ordinal_subset_constructibleHierarchy hα.1 β hβα,
      hα.1.of_mem hβα,hxβ⟩

/-- The ordinal height cannot be a successor: the stage at a maximal
ordinal would itself have to occur at a strictly later stage in M. -/
theorem IsConstructibleStageClosed.height_zero_or_limit {M : V}
    (h : IsConstructibleStageClosed M) (hM : IsTransitive M) :
    ordinalPart M = (0 : V) ∨ IsLimitOrdinal (ordinalPart M) := by
  have hβ := hM.ordinalPart_isOrdinal
  by_cases hz : ordinalPart M = (0 : V)
  · exact Or.inl hz
  · refine Or.inr ⟨hβ,hz,?_⟩
    rintro ⟨γ,hSucc⟩
    have hγβ : γ ∈ ordinalPart M := hSucc.symm ▸ mem_succ_self γ
    obtain ⟨hγM,hγ⟩ := mem_ordinalPart.mp hγβ
    have hLγ := h.1 γ hγM hγ
    obtain ⟨δ,hδM,hδ,hLγδ⟩ := h.2 _ hLγ
    have hγδ : γ ∈ δ := by
      have hr := rank_lt_of_mem hLγδ
      rwa [rank_constructibleHierarchy hγ,rank_constructibleHierarchy hδ] at hr
    have hδβ := mem_ordinalPart.mpr ⟨hδM,hδ⟩
    rw [hSucc] at hδβ
    rcases mem_succ_iff.mp hδβ with rfl | hδγ
    · exact mem_irrefl _ hγδ
    · exact mem_irrefl γ (hγ.transitive δ hδγ γ hγδ)

/-- A transitive set closed under its constructible stages and covered by
those stages is exactly L at its ordinal height. This does not assert that
arbitrary transitive sets or arbitrary elementary subsets have the
required absoluteness properties. -/
theorem IsConstructibleStageClosed.eq_constructibleHierarchy {M : V}
    (h : IsConstructibleStageClosed M) (hM : IsTransitive M) :
    M = constructibleHierarchy (ordinalPart M) := by
  have hβ := hM.ordinalPart_isOrdinal
  apply mem_ext
  intro x
  constructor
  · intro hx
    obtain ⟨α,hαM,hα,hxα⟩ := h.2 x hx
    exact constructibleHierarchy_subset_of_mem hβ
      (mem_ordinalPart.mpr ⟨hαM,hα⟩) x hxα
  · intro hx
    rcases h.height_zero_or_limit hM with hz | hLimit
    · rw [hz,constructibleHierarchy_zero] at hx
      exact False.elim (not_mem_empty hx)
    · obtain ⟨α,hαβ,hxα⟩ := (mem_constructibleHierarchy_limit hLimit).mp hx
      obtain ⟨hαM,hα⟩ := mem_ordinalPart.mp hαβ
      exact hM.transitive _ (h.1 α hαM hα) x hxα

theorem IsConstructibleStageClosed.exists_constructibleHierarchy {M : V}
    (h : IsConstructibleStageClosed M) (hM : IsTransitive M) :
    ∃ β, IsOrdinal β ∧ (β = 0 ∨ IsLimitOrdinal β) ∧ M = constructibleHierarchy β :=
  ⟨ordinalPart M,hM.ordinalPart_isOrdinal,h.height_zero_or_limit hM,
    h.eq_constructibleHierarchy hM⟩

/-- A stage-closed transitive subset of L_alpha has height at most alpha.
This is the final structural implication needed after a separate local
correctness argument establishes stage closure for a collapse target. -/
theorem IsConstructibleStageClosed.exists_constructibleHierarchy_below {M α : V}
    (h : IsConstructibleStageClosed M) (hM : IsTransitive M)
    (hα : IsOrdinal α) (hSub : M ⊆ constructibleHierarchy α) :
    ∃ β, IsOrdinal β ∧ β ⊆ α ∧ (β = 0 ∨ IsLimitOrdinal β) ∧
      M = constructibleHierarchy β := by
  refine ⟨ordinalPart M,hM.ordinalPart_isOrdinal,?_,h.height_zero_or_limit hM,
    h.eq_constructibleHierarchy hM⟩
  intro γ hγ
  obtain ⟨hγM,hγOrd⟩ := mem_ordinalPart.mp hγ
  exact (ordinal_mem_constructibleHierarchy_iff hα hγOrd).mp (hSub γ hγM)

end LO.FirstOrder.SetTheory
