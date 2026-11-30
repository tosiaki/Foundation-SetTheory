module

public import Foundation.FirstOrder.SetTheory.ConstructibleLocalOrder
public import Foundation.FirstOrder.SetTheory.OrdinalPart

@[expose] public section
namespace LO.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

omit [V ⊧ₘ* 𝗭𝗙] in
/-- The ordinal height of a nonempty transitive operation-closed carrier is
a nonzero limit. No assumption that the carrier consists of constructible
sets is needed: closure under Gödel operations supplies 0 and successor. -/
theorem IsTransitive.ordinalPart_isLimit_of_godelClosed {M : V} (hM : IsTransitive M)
    (hG : IsClosedUnderGodelOperations (fun x ↦ x ∈ M)) (hne : ∃ x : V, x ∈ M) :
    IsLimitOrdinal (ordinalPart M) := by
  have h0 : (0 : V) ∈ ordinalPart M := mem_ordinalPart.mpr ⟨hG.empty_of_nonempty hne,IsOrdinal.zero⟩
  refine ⟨hM.ordinalPart_isOrdinal,?_,?_⟩
  · intro hz
    rw [hz] at h0
    exact mem_irrefl _ h0
  · rintro ⟨γ,hγ⟩
    have hγθ : γ ∈ ordinalPart M := hγ.symm ▸ mem_succ_self γ
    obtain ⟨hγM,hγOrd⟩ := mem_ordinalPart.mp hγθ
    have hs : SetTheory.succ γ ∈ ordinalPart M := mem_ordinalPart.mpr ⟨hG.insert hγM hγM,hγOrd.succ⟩
    rw [hγ] at hs
    exact mem_irrefl _ hs

/-- If actual constructible stages at the internal ordinals belong to M,
all of L up to its height is contained in M. Only an inclusion is proved,
so M may have nonconstructible members. -/
theorem IsTransitive.constructibleHierarchy_ordinalPart_subset {M : V} (hM : IsTransitive M)
    (hLim : IsLimitOrdinal (ordinalPart M))
    (hL : ∀ γ ∈ M, IsOrdinal γ → constructibleHierarchy γ ∈ M) :
    constructibleHierarchy (ordinalPart M) ⊆ M := by
  intro x hx
  obtain ⟨γ,hγθ,hxγ⟩ := (mem_constructibleHierarchy_limit hLim).mp hx
  obtain ⟨hγM,hγ⟩ := mem_ordinalPart.mp hγθ
  exact hM.transitive _ (hL γ hγM hγ) x hxγ

theorem constructibleHistory_mem_of_stageClosed_carrier {M α : V} (hM : IsTransitive M)
    (hG : IsClosedUnderGodelOperations (fun x ↦ x ∈ M))
    (hL : ∀ γ ∈ M, IsOrdinal γ → constructibleHierarchy γ ∈ M)
    (hα : IsOrdinal α) (hαM : α ∈ M) : constructibleHistory α ∈ M := by
  have hθ := hM.ordinalPart_isLimit_of_godelClosed hG ⟨α,hαM⟩
  exact hM.constructibleHierarchy_ordinalPart_subset hθ hL _
    (constructibleHistory_mem_constructibleHierarchy_limit hθ (mem_ordinalPart.mpr ⟨hαM,hα⟩))

/-- A named relation is checked correctly with only the general carrier
closure hypotheses; the history of its ordinal is not an input. -/
theorem evalInSet_localConstructibleWellOrderFormula_stageClosed {M : V} (hM : IsTransitive M)
    (hG : IsClosedUnderGodelOperations (fun x ↦ x ∈ M))
    (hNext : ∀ X ∈ M, godelClosureStep X ∈ M)
    (hL : ∀ γ ∈ M, IsOrdinal γ → constructibleHierarchy γ ∈ M)
    (e : Fin 2 → V) (he : ∀ i, e i ∈ M) :
    evalInSet M e Empty.elim localConstructibleWellOrderFormula ↔
      IsOrdinal (e 1) ∧ e 0 = constructibleWellOrder (e 1) :=
  evalInSet_localConstructibleWellOrderFormula hM hG (hG.empty_of_nonempty ⟨_,he 1⟩) hNext e he
    (hL _ (he 1)) (fun hα ↦ constructibleHistory_mem_of_stageClosed_carrier hM hG hL hα (he 1))

end LO.FirstOrder.SetTheory
