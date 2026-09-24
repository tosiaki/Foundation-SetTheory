module

public import Foundation.FirstOrder.SetTheory.StationaryCofinalMatrix
public import Foundation.FirstOrder.SetTheory.NormalFunctionRange

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Functions on the same ordinal are almost disjoint if they disagree
at every index strictly above some index in their domain. -/
def AreAlmostDisjointOn (f g α : V) : Prop :=
  IsOrdinal α ∧ f ∈ (range f) ^ α ∧ g ∈ (range g) ^ α ∧
    ∃ β ∈ α, ∀ i ∈ α, β ∈ i → f ‘ i ≠ g ‘ i

def IsAlmostDisjointFamilyOn (F α : V) : Prop :=
  IsOrdinal α ∧ (∀ f ∈ F, f ∈ (range f) ^ α) ∧
    ∀ f ∈ F, ∀ g ∈ F, f ≠ g → AreAlmostDisjointOn f g α

instance AreAlmostDisjointOn.definable : ℒₛₑₜ-relation₃[V] AreAlmostDisjointOn := by
  unfold AreAlmostDisjointOn
  definability
instance IsAlmostDisjointFamilyOn.definable : ℒₛₑₜ-relation[V] IsAlmostDisjointFamilyOn := by
  unfold IsAlmostDisjointFamilyOn
  definability

theorem AreAlmostDisjointOn.symm {f g α : V} (h : AreAlmostDisjointOn f g α) :
    AreAlmostDisjointOn g f α := by
  obtain ⟨ho, hf, hg, β, hβ, hh⟩ := h
  exact ⟨ho, hg, hf, β, hβ, fun i hi hβi he ↦ hh i hi hβi he.symm⟩

/-- Agreement on an unbounded set contradicts eventual disagreement. -/
theorem AreAlmostDisjointOn.not_agree_on_unbounded {f g S α : V}
    (h : AreAlmostDisjointOn f g α) (hS : IsUnboundedInOrdinal S α) :
    ¬ ∀ i ∈ S, f ‘ i = g ‘ i := by
  intro he
  obtain ⟨β, hβ, hh⟩ := h.2.2.2
  obtain ⟨i, hi, hβi⟩ := mem_sUnion_iff.mp (hS.2.2.symm ▸ hβ)
  exact hh i (hS.2.1 i hi) hβi (he i hi)

/-- Stationary domination by a continuous increasing sequence yields
a stationary restriction with a single bound. Cofinality of the sequence
is not needed for this stronger local lemma. -/
theorem stationarily_bounded_of_normal_domination (hAC : HasChoice V)
    {f c S μ κ : V} (hμ : IsCardinal μ) (hreg : IsRegular μ) (hω : (ω : V) ∈ μ)
    (hc : IsNormalOrdinalFunction c μ κ) (hS : IsStationaryInOrdinal S μ)
    (hdom : ∀ i ∈ S, f ‘ i ∈ c ‘ i) :
    ∃ T, IsStationaryInOrdinal T μ ∧ T ⊆ S ∧ ∃ b ∈ κ, ∀ i ∈ T, f ‘ i ∈ b := by
  let T := S ∩ limitOrdinalsBelow μ
  have hT : IsStationaryInOrdinal T μ := hS.inter_club
    (limitOrdinalsBelow_club hμ hω) hμ hreg hω
  obtain ⟨r, hr, hrel⟩ := hAC.select_definable_relation T μ
    (fun i j ↦ j ∈ i ∧ f ‘ i ∈ c ‘ j) (by definability) (by
      intro i hi
      obtain ⟨hiS, hiL⟩ := mem_inter_iff.mp hi
      obtain ⟨hiμ, hiLim⟩ := mem_limitOrdinalsBelow.mp hiL
      have hb := hdom i hiS
      rw [hc.2.2.2 i hiμ hiLim] at hb
      obtain ⟨y, hy, hfy⟩ := mem_sUnion_iff.mp hb
      obtain ⟨j, hji, hjy⟩ := mem_image_iff.mp hy
      exact ⟨j, hμ.1.transitive i hiμ j hji, hji,
        (value_eq_of_kpair_mem hc.2.2.1.1 hjy).symm ▸ hfy⟩)
  obtain ⟨j, hj, U, hUT, hU, he⟩ := pressingDown hAC hμ hreg hω hT
    (show IsRegressiveOn r T μ from ⟨hr, fun i hi ↦ (hrel i hi).1⟩)
  refine ⟨U, hU, fun i hi ↦ (mem_inter_iff.mp (hUT i hi)).1,
    c ‘ j, range_subset_of_mem_function hc.2.2.1.1 _ (value_mem_range hc.2.2.1.1 hj), ?_⟩
  intro i hi
  have hh := (hrel i (hUT i hi)).2
  rwa [he i hi] at hh

end LO.FirstOrder.SetTheory
