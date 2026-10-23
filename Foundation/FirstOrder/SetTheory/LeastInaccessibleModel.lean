module

public import Foundation.FirstOrder.SetTheory.TransitiveSetInaccessible
public import Foundation.FirstOrder.SetTheory.InaccessibleRankModel

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

local instance leastRankElementStructure (A : V) : SetStructure {x : V // x ∈ A} :=
  submodel (fun x : V ↦ x ∈ A)

/-- The least inaccessible stage satisfies the literal parameter-free
sentence saying that there are no inaccessible cardinals. The ambient
ordinal of an internal inaccessible would be a smaller inaccessible. -/
theorem setModelsNoInaccessible_of_least_inaccessible {κ : V}
    (hκ : IsInaccessible κ) (hLeast : ∀ η ∈ κ, ¬ IsInaccessible η) :
    setModelsSentence (cumulativeHierarchy κ) Axiom.noInaccessible := by
  let U : Set V := fun x ↦ x ∈ cumulativeHierarchy κ
  letI : Nonempty {x : V // x ∈ cumulativeHierarchy κ} := by
    obtain ⟨x, hx⟩ := hκ.isLimitOrdinal.nonempty_cumulativeHierarchy
    exact ⟨⟨x, hx⟩⟩
  letI : Nonempty U := inferInstanceAs (Nonempty {x : V // x ∈ cumulativeHierarchy κ})
  letI : U ⊧ₘ* 𝗭𝗙 :=
    (setModelsTheory_iff_subtype (cumulativeHierarchy κ) 𝗭𝗙).mp
      hκ.setModelsZF_cumulativeHierarchy
  letI : U ⊧ₘ* 𝗭 := models_of_subtheory (inferInstanceAs (U ⊧ₘ* 𝗭𝗙))
  have hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U :=
    fun a ha b hb ↦ hκ.isLimitOrdinal.transitive_cumulativeHierarchy.transitive a ha b hb
  have hPow : ∀ a : U, ℘ a.val ∈ U :=
    fun a ↦ hκ.isLimitOrdinal.power_mem_cumulativeHierarchy a.property
  have hω : (ω : V) ∈ U :=
    hκ.isLimitOrdinal.omega_mem_cumulativeHierarchy hκ.omega_mem
  apply (setModelsSentence_iff_subtype (cumulativeHierarchy κ) Axiom.noInaccessible).mpr
  apply (models_noInaccessible_iff (V := U)).mpr
  intro η hη
  have hηV := (isInaccessible_subtype_iff hU hPow hω η).mp hη
  have hηκ : η.val ∈ κ := by
    have hr := rank_mem_of_mem_cumulativeHierarchy hκ.1.1.1 η.property
    simpa only [rank_ordinal hηV.1.1.1] using hr
  exact hLeast η.val hηκ hηV

/-- ZF plus no inaccessible cardinals has the least inaccessible rank
stage as a set model, without assuming ambient choice. -/
theorem setModelsZFNoInaccessible_of_least_inaccessible {κ : V}
    (hκ : IsInaccessible κ) (hLeast : ∀ η ∈ κ, ¬ IsInaccessible η) :
    setModelsTheory (cumulativeHierarchy κ) ZermeloFraenkelNoInaccessible := by
  intro σ hσ
  rcases hσ with hσ | hσ
  · exact hκ.setModelsZF_cumulativeHierarchy σ hσ
  · have he : σ = Axiom.noInaccessible := by simpa [NoInaccessibleCardinals] using hσ
    subst σ
    exact setModelsNoInaccessible_of_least_inaccessible hκ hLeast

/-- Ambient choice adds AC to the same least-stage model. -/
theorem setModelsZFCNoInaccessible_of_least_inaccessible {κ : V}
    (hκ : IsInaccessible κ) (hLeast : ∀ η ∈ κ, ¬ IsInaccessible η)
    (hAC : HasChoice V) :
    setModelsTheory (cumulativeHierarchy κ) ZermeloFraenkelChoiceNoInaccessible := by
  intro σ hσ
  rcases hσ with hσ | hσ
  · exact hκ.setModelsZFC_cumulativeHierarchy hAC σ hσ
  · have he : σ = Axiom.noInaccessible := by simpa [NoInaccessibleCardinals] using hσ
    subst σ
    exact setModelsNoInaccessible_of_least_inaccessible hκ hLeast

/-- The no-inaccessible sentence also has a native quoted code satisfied
by the least inaccessible stage. -/
theorem internalSetSatisfies_noInaccessible_of_least_inaccessible {κ : V}
    (hκ : IsInaccessible κ) (hLeast : ∀ η ∈ κ, ¬ IsInaccessible η) :
    internalSetSatisfies (cumulativeHierarchy κ)
      (SetSyntaxQuotation.quoteSetSentence (V := V) Axiom.noInaccessible) :=
  (internalSetSatisfies_quoteSetSentence_iff (cumulativeHierarchy κ)
    Axiom.noInaccessible).mpr (setModelsNoInaccessible_of_least_inaccessible hκ hLeast)

end LO.FirstOrder.SetTheory
