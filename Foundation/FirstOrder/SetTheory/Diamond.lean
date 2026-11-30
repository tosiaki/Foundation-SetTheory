module

public import Foundation.FirstOrder.SetTheory.BoundedClubFormulas
public import Foundation.FirstOrder.SetTheory.StationaryBasics

@[expose] public section
namespace LO.FirstOrder.SetTheory

namespace Axiom

/-- Pure membership-language assertion of Jensen's diamond principle ◇.
The quantified ordinal `θ` is characterized as `ω₁ = hartogs ω`. -/
def diamond : Sentence ℒₛₑₜ := f“∃ θ,
  (!IsOrdinal.dfn θ ∧ ¬ !CardLE.dfn θ !isω ∧
    ∀ ξ, !IsOrdinal.dfn ξ ∧ ¬ !CardLE.dfn ξ !isω → θ ⊆ ξ) ∧
  ∃ A, A ∈ !function.dfn (!power.dfn θ) θ ∧
    (∀ α ∈ θ, !value.dfn A α ⊆ α) ∧
    ∀ X, X ⊆ θ → ∀ C, !boundedClubInOrdinal C θ →
      ∃ α ∈ C, !inter.dfn X α = !value.dfn A α”

end Axiom

def DiamondPrinciple : Theory ℒₛₑₜ := {Axiom.diamond}
abbrev ZermeloFraenkelDiamond : Theory ℒₛₑₜ := 𝗭𝗙 + DiamondPrinciple
abbrev ZermeloFraenkelChoiceDiamond : Theory ℒₛₑₜ := 𝗭𝗙𝗖 + DiamondPrinciple

instance : 𝗭𝗙 ⪯ ZermeloFraenkelDiamond := inferInstance
instance : DiamondPrinciple ⪯ ZermeloFraenkelDiamond := inferInstance
instance : 𝗭𝗙𝗖 ⪯ ZermeloFraenkelChoiceDiamond := inferInstance
instance : DiamondPrinciple ⪯ ZermeloFraenkelChoiceDiamond := inferInstance

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- An `ω₁`-sequence `A` of subsets `A ‘ α ⊆ α` such that for every `X ⊆ ω₁`,
the set `{α ∈ ω₁ | X ∩ α = A ‘ α}` is stationary in `ω₁`. -/
def IsDiamondSequence (A : V) : Prop :=
  A ∈ (℘ (hartogs (ω : V))) ^ (hartogs (ω : V)) ∧
    (∀ α ∈ hartogs (ω : V), A ‘ α ⊆ α) ∧
    ∀ X : V, X ⊆ hartogs (ω : V) →
      IsStationaryInOrdinal {α ∈ hartogs (ω : V) ; X ∩ α = A ‘ α} (hartogs (ω : V))

/-- Jensen's diamond principle ◇. -/
def HasDiamond (V : Type*) [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙] : Prop :=
  ∃ A : V, IsDiamondSequence A

theorem isDiamondSequence_iff_clubs {A : V} :
    IsDiamondSequence A ↔
      A ∈ (℘ (hartogs (ω : V))) ^ (hartogs (ω : V)) ∧
        (∀ α ∈ hartogs (ω : V), A ‘ α ⊆ α) ∧
        ∀ X : V, X ⊆ hartogs (ω : V) →
          ∀ C : V, IsClubInOrdinal C (hartogs (ω : V)) →
            ∃ α ∈ C, X ∩ α = A ‘ α := by
  unfold IsDiamondSequence
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall_congr' fun X ↦ imp_congr_right fun _ ↦ ?_
  unfold IsStationaryInOrdinal
  constructor
  · rintro ⟨_, _, hStat⟩ C hC
    obtain ⟨α, hα⟩ := hStat C hC
    obtain ⟨hHit, hαC⟩ := mem_inter_iff.mp hα
    exact ⟨α, hαC, (mem_sep_iff.mp hHit).2⟩
  · intro hHit
    refine ⟨hartogs_isOrdinal (ω : V), sep_subset, fun C hC ↦ ?_⟩
    obtain ⟨α, hαC, hEq⟩ := hHit C hC
    exact ⟨α, mem_inter_iff.mpr ⟨mem_sep_iff.mpr ⟨hC.1.2.1 α hαC, hEq⟩, hαC⟩⟩

instance IsDiamondSequence.definable : ℒₛₑₜ-predicate[V] (IsDiamondSequence (V := V)) := by
  have hd : ℒₛₑₜ-predicate[V] (fun A : V ↦
      A ∈ (℘ (hartogs (ω : V))) ^ (hartogs (ω : V)) ∧
        (∀ α ∈ hartogs (ω : V), A ‘ α ⊆ α) ∧
        ∀ X : V, X ⊆ hartogs (ω : V) →
          ∀ C : V, IsClubInOrdinal C (hartogs (ω : V)) →
            ∃ α ∈ C, X ∩ α = A ‘ α) := by definability
  apply hd.of_iff
  intro v
  exact isDiamondSequence_iff_clubs (A := v)

@[simp] lemma models_diamond_iff :
    V ⊧ₘ Axiom.diamond ↔ HasDiamond V := by
  have hEval : V ⊧ₘ Axiom.diamond ↔
      ∃ θ : V, θ = hartogs (ω : V) ∧
        ∃ A : V, A ∈ (℘ θ) ^ θ ∧
          (∀ α ∈ θ, A ‘ α ⊆ α) ∧
          ∀ X : V, X ⊆ θ → ∀ C : V, IsClubInOrdinal C θ →
            ∃ α ∈ C, X ∩ α = A ‘ α := by
    simp [models_iff, Axiom.diamond, ← hartogs_eq_iff, and_imp]
  rw [hEval, HasDiamond]
  constructor
  · rintro ⟨_, rfl, A, hA⟩
    exact ⟨A, isDiamondSequence_iff_clubs.mpr hA⟩
  · rintro ⟨A, hA⟩
    exact ⟨hartogs (ω : V), rfl, A, isDiamondSequence_iff_clubs.mp hA⟩

@[simp] lemma models_diamondPrinciple_iff :
    V ⊧ₘ* DiamondPrinciple ↔ HasDiamond V := by
  simp [DiamondPrinciple]

lemma models_zfDiamond_iff :
    V ⊧ₘ* ZermeloFraenkelDiamond ↔ V ⊧ₘ* 𝗭𝗙 ∧ HasDiamond V := by
  simp only [ZermeloFraenkelDiamond, ModelsTheory.add_iff, models_diamondPrinciple_iff]

lemma models_zfcDiamond_iff :
    V ⊧ₘ* ZermeloFraenkelChoiceDiamond ↔ V ⊧ₘ* 𝗭𝗙𝗖 ∧ HasDiamond V := by
  simp only [ZermeloFraenkelChoiceDiamond, ModelsTheory.add_iff, models_diamondPrinciple_iff]

end LO.FirstOrder.SetTheory
