module

public import Foundation.FirstOrder.SetTheory.BaireCategoryKernel
public import Foundation.FirstOrder.SetTheory.BaireBasisRefinement

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- A Baire-property envelope contains A and has no nonmeager
Baire-property subset in its excess over A. The excess itself need not be
meager, and A is not required to have the Baire property. -/
def IsBaireEnvelope (T A H : V) : Prop :=
  A ⊆ H ∧ HasBaireProperty T H ∧
    ∀ D, D ⊆ H \ A → HasBaireProperty T D → IsMeager T D

instance IsBaireEnvelope.definable : ℒₛₑₜ-relation₃[V] IsBaireEnvelope := by
  unfold IsBaireEnvelope
  definability

/-- A canonical envelope relative to a basis: add the closed set of points
whose every basis neighborhood meets A in a nonmeager set. -/
noncomputable def baireEnvelope (T B A : V) : V := A ∪ baireCategoryKernel T B A

instance baireEnvelope.definable : ℒₛₑₜ-function₃[V] baireEnvelope := by
  unfold baireEnvelope
  exact Language.DefinableFunction₂.comp (F := union)
    (.projection 2) (Language.DefinableFunction₃.comp (F := baireCategoryKernel)
      (.projection 0) (.projection 1) (.projection 2))

theorem subset_baireEnvelope (T B A : V) : A ⊆ baireEnvelope T B A :=
  fun _x hx ↦ mem_union_iff.mpr (Or.inl hx)

variable [V ⊧ₘ* 𝗭𝗙]

/-- The canonical envelope has the Baire property because it is the union
of the closed kernel and the meager residual outside that kernel. -/
theorem baireEnvelope_hasBaireProperty {T B A : V}
    (hT : IsTopologicalSpace T) (hCC : HasCountableChoice V)
    (hBasis : IsBasisFor T B) (hCount : B ≤# (ω : V))
    (hAX : A ⊆ Topology.space T) : HasBaireProperty T (baireEnvelope T B A) := by
  have hClosed := baireCategoryKernel_isClosed (A := A) hT hBasis
  have hResidual := baireCategoryKernel_residual_meager hCC hBasis hCount hAX
  have hUnion := (hClosed.hasBaireProperty hT).union hT (hResidual.hasBaireProperty hT)
  have hEq : baireCategoryKernel T B A ∪ (A \ baireCategoryKernel T B A) =
      baireEnvelope T B A := by
    ext x
    simp only [baireEnvelope, mem_union_iff, mem_sdiff_iff]
    tauto
  exact hEq ▸ hUnion

/-- Any Baire-property subset of the excess is meager. A hypothetical
nonmeager subset yields a nonmeager basis element U with meager difference.
Its intersection with A is then meager, contradicting the kernel condition
at every point of the proposed subset in U. No Baire-space assumption or
whole-space nonmeagerness is required. -/
theorem baireEnvelope_isBaireEnvelope {T B A : V}
    (hT : IsTopologicalSpace T) (hCC : HasCountableChoice V)
    (hBasis : IsBasisFor T B) (hCount : B ≤# (ω : V))
    (hAX : A ⊆ Topology.space T) : IsBaireEnvelope T A (baireEnvelope T B A) := by
  classical
  refine ⟨subset_baireEnvelope T B A,
    baireEnvelope_hasBaireProperty hT hCC hBasis hCount hAX, ?_⟩
  intro D hD hDBP
  by_contra hNotD
  obtain ⟨U, hUB, hNotU, hUD⟩ :=
    hDBP.exists_nonmeager_basis_refinement hT hCC hBasis hCount hNotD
  have hDKernel : D ⊆ baireCategoryKernel T B A := by
    intro x hx
    obtain ⟨hxEnvelope, hxNotA⟩ := mem_sdiff_iff.mp (hD x hx)
    exact (mem_union_iff.mp hxEnvelope).resolve_left hxNotA
  have hAU : IsMeager T (A ∩ U) := hUD.of_subset (by
    intro x hx
    obtain ⟨hxA, hxU⟩ := mem_inter_iff.mp hx
    exact mem_sdiff_iff.mpr ⟨hxU, fun hxD ↦
      (mem_sdiff_iff.mp (hD x hxD)).2 hxA⟩)
  apply hNotU
  apply hUD.of_subset
  intro x hxU
  refine mem_sdiff_iff.mpr ⟨hxU, ?_⟩
  intro hxD
  exact (mem_baireCategoryKernel.mp (hDKernel x hxD)).2 U hUB hxU hAU

/-- Every subset of a second-countable space has a Baire-property envelope.
Countable choice is explicit; no full choice, Baire-space property, or
nonmeagerness of the carrier is assumed. -/
theorem IsSecondCountable.exists_baireEnvelope {T A : V}
    (hSecond : IsSecondCountable T) (hT : IsTopologicalSpace T)
    (hCC : HasCountableChoice V) (hAX : A ⊆ Topology.space T) :
    ∃ H, IsBaireEnvelope T A H := by
  obtain ⟨B, hCount, hBasis⟩ := hSecond.exists_countable_basis
  exact ⟨baireEnvelope T B A, baireEnvelope_isBaireEnvelope hT hCC hBasis hCount hAX⟩

/-- The envelope existence theorem with its excess-minimality condition
spelled out, so no original-set regularity is hidden in a definition. -/
theorem IsSecondCountable.exists_baireProperty_superset {T A : V}
    (hSecond : IsSecondCountable T) (hT : IsTopologicalSpace T)
    (hCC : HasCountableChoice V) (hAX : A ⊆ Topology.space T) :
    ∃ H, A ⊆ H ∧ HasBaireProperty T H ∧
      ∀ D, D ⊆ H \ A → HasBaireProperty T D → IsMeager T D :=
  hSecond.exists_baireEnvelope hT hCC hAX

end LO.FirstOrder.SetTheory
