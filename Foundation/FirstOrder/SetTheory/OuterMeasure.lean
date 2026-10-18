module

public import Foundation.FirstOrder.SetTheory.ExtendedNonnegativeSeries
public import Foundation.FirstOrder.SetTheory.SetMeasure

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Countable subadditivity, now including divergent sums and infinite values. -/
def IsExtendedSigmaSubadditiveOn (μ B : V) : Prop :=
  ∀ f, f ∈ B ^ (ω : V) → ∀ a s,
    a ∈ (extendedNonnegativeReals : V) ^ (ω : V) →
    (∀ n ∈ (ω : V), a ‘ n = μ ‘ (f ‘ n)) →
    HasExtendedNonnegativeSum a s → extendedNonnegativeRealLE (μ ‘ (⋃ˢ (range f))) s

instance IsExtendedSigmaSubadditiveOn.definable :
    ℒₛₑₜ-relation[V] IsExtendedSigmaSubadditiveOn := by
  unfold IsExtendedSigmaSubadditiveOn
  definability

/-- General outer measures with values in [0,infinity]. Binary subadditivity
is explicitly recorded, as in the finite-valued interface. -/
def IsOuterMeasureOn (μ X : V) : Prop :=
  μ ∈ (extendedNonnegativeReals : V) ^ (℘ X) ∧ μ ‘ (∅ : V) = realZero ∧
  (∀ A ⊆ X, ∀ C ⊆ X, A ⊆ C → extendedNonnegativeRealLE (μ ‘ A) (μ ‘ C)) ∧
  (∀ A ⊆ X, ∀ C ⊆ X,
    extendedNonnegativeRealLE (μ ‘ (A ∪ C)) (extendedNonnegativeRealAdd (μ ‘ A) (μ ‘ C))) ∧
  IsExtendedSigmaSubadditiveOn μ (℘ X)

instance IsOuterMeasureOn.definable : ℒₛₑₜ-relation[V] IsOuterMeasureOn := by
  unfold IsOuterMeasureOn realZero
  definability

def IsOuterMeasureMeasurable (μ X A : V) : Prop :=
  A ⊆ X ∧ ∀ E ⊆ X,
    μ ‘ E = extendedNonnegativeRealAdd (μ ‘ (E ∩ A)) (μ ‘ (E \ A))

instance IsOuterMeasureMeasurable.definable :
    ℒₛₑₜ-relation₃[V] IsOuterMeasureMeasurable := by
  unfold IsOuterMeasureMeasurable
  definability

noncomputable def outerMeasureMeasurableSets (μ X : V) : V :=
  {A ∈ ℘ X; IsOuterMeasureMeasurable μ X A}

@[simp] theorem mem_outerMeasureMeasurableSets {μ X A : V} :
    A ∈ outerMeasureMeasurableSets μ X ↔ IsOuterMeasureMeasurable μ X A := by
  simp only [outerMeasureMeasurableSets, mem_sep_iff, mem_power_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1, h⟩⟩

theorem IsOuterMeasureOn.value_mem {μ X A : V}
    (hμ : IsOuterMeasureOn μ X) (hA : A ⊆ X) :
    μ ‘ A ∈ (extendedNonnegativeReals : V) :=
  range_subset_of_mem_function hμ.1 _ (value_mem_range hμ.1 (mem_power_iff.mpr hA))

theorem IsOuterMeasureOn.empty_measurable {μ X : V}
    (hμ : IsOuterMeasureOn μ X) : IsOuterMeasureMeasurable μ X ∅ := by
  refine ⟨empty_subset X, ?_⟩
  intro E hE
  simp only [inter_empty, sdiff_empty, hμ.2.1]
  rw [extendedNonnegativeRealAdd_comm zero_mem_extendedNonnegativeReals (hμ.value_mem hE),
    extendedNonnegativeRealAdd_zero_right (hμ.value_mem hE)]

theorem IsOuterMeasureMeasurable.complement {μ X A : V}
    (hμ : IsOuterMeasureOn μ X) (hA : IsOuterMeasureMeasurable μ X A) :
    IsOuterMeasureMeasurable μ X (X \ A) := by
  refine ⟨fun x hx ↦ (mem_sdiff_iff.mp hx).1, ?_⟩
  intro E hE
  have hFirst : E ∩ (X \ A) = E \ A := by
    ext x
    simp only [mem_inter_iff, mem_sdiff_iff]
    constructor
    · exact fun h ↦ ⟨h.1, h.2.2⟩
    · exact fun h ↦ ⟨h.1, hE x h.1, h.2⟩
  have hSecond : E \ (X \ A) = E ∩ A := by
    ext x
    simp only [mem_inter_iff, mem_sdiff_iff]
    constructor
    · intro hx
      refine ⟨hx.1, ?_⟩
      classical
      by_contra hn
      exact hx.2 ⟨hE x hx.1, hn⟩
    · exact fun hx ↦ ⟨hx.1, fun hn ↦ hn.2 hx.2⟩
  rw [hFirst, hSecond, extendedNonnegativeRealAdd_comm
    (hμ.value_mem (fun x hx ↦ hE x (mem_sdiff_iff.mp hx).1))
    (hμ.value_mem (fun x hx ↦ hE x (mem_inter_iff.mp hx).1))]
  exact hA.2 E hE

theorem IsOuterMeasureOn.space_measurable {μ X : V} (hμ : IsOuterMeasureOn μ X) :
    IsOuterMeasureMeasurable μ X X := by
  simpa only [sdiff_empty] using hμ.empty_measurable.complement hμ

theorem IsOuterMeasureMeasurable.add_disjoint {μ X A C : V}
    (hA : IsOuterMeasureMeasurable μ X A) (hC : C ⊆ X) (hDisjoint : A ∩ C = ∅) :
    μ ‘ (A ∪ C) = extendedNonnegativeRealAdd (μ ‘ A) (μ ‘ C) := by
  have hUnion : A ∪ C ⊆ X := fun x hx ↦
    (mem_union_iff.mp hx).elim (hA.1 x) (hC x)
  have hInter : (A ∪ C) ∩ A = A := by ext x; simp
  have hDiff : (A ∪ C) \ A = C := by
    ext x
    simp only [mem_sdiff_iff, mem_union_iff]
    constructor
    · exact fun hx ↦ hx.1.resolve_left hx.2
    · intro hx
      refine ⟨Or.inr hx, ?_⟩
      intro hxA
      have hh : x ∈ A ∩ C := mem_inter_iff.mpr ⟨hxA, hx⟩
      rw [hDisjoint] at hh
      exact not_mem_empty hh
  simpa only [hInter, hDiff] using hA.2 (A ∪ C) hUnion

theorem IsOuterMeasureOn.measurable_of_split_le {μ X A : V}
    (hμ : IsOuterMeasureOn μ X) (hA : A ⊆ X)
    (hSplit : ∀ E ⊆ X,
      extendedNonnegativeRealLE (extendedNonnegativeRealAdd (μ ‘ (E ∩ A)) (μ ‘ (E \ A))) (μ ‘ E)) :
    IsOuterMeasureMeasurable μ X A := by
  refine ⟨hA, ?_⟩
  intro E hE
  have hUnion : (E ∩ A) ∪ (E \ A) = E := by
    ext x
    simp only [mem_union_iff, mem_inter_iff, mem_sdiff_iff]
    tauto
  apply extendedNonnegativeRealLE_antisymm _ (hSplit E hE)
  have hSub := hμ.2.2.2.1 (E ∩ A)
    (fun x hx ↦ hE x (mem_inter_iff.mp hx).1) (E \ A)
    (fun x hx ↦ hE x (mem_sdiff_iff.mp hx).1)
  simpa only [hUnion] using hSub

end LO.FirstOrder.SetTheory
