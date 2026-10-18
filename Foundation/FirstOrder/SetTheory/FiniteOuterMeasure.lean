module

public import Foundation.FirstOrder.SetTheory.SetMeasure

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Countable subadditivity for finite-valued set functions. Divergent
nonnegative series impose no finite upper bound. -/
def IsSigmaSubadditiveOn (μ B : V) : Prop :=
  ∀ f, f ∈ B ^ (ω : V) → ∀ a s,
    a ∈ (reals : V) ^ (ω : V) →
    (∀ n ∈ (ω : V), a ‘ n = μ ‘ (f ‘ n)) →
    HasNonnegativeRealSum a s → realLE (μ ‘ (⋃ˢ (range f))) s

instance IsSigmaSubadditiveOn.definable : ℒₛₑₜ-relation[V] IsSigmaSubadditiveOn := by
  unfold IsSigmaSubadditiveOn
  definability

/-- Finite-valued outer measures. Binary subadditivity is recorded explicitly
alongside countable subadditivity for use without constructing padded series.
This definition does not cover outer measures taking the value infinity. -/
def IsFiniteOuterMeasureOn (μ X : V) : Prop :=
  μ ∈ (reals : V) ^ (℘ X) ∧ μ ‘ (∅ : V) = realZero ∧
  (∀ A ⊆ X, ∀ C ⊆ X, A ⊆ C → realLE (μ ‘ A) (μ ‘ C)) ∧
  (∀ A ⊆ X, ∀ C ⊆ X,
    realLE (μ ‘ (A ∪ C)) (realAdd (μ ‘ A) (μ ‘ C))) ∧
  IsSigmaSubadditiveOn μ (℘ X)

instance IsFiniteOuterMeasureOn.definable : ℒₛₑₜ-relation[V] IsFiniteOuterMeasureOn := by
  unfold IsFiniteOuterMeasureOn realZero
  definability

/-- Carathéodory's condition tests every subset, not only measurable ones. -/
def IsCaratheodoryMeasurable (μ X A : V) : Prop :=
  A ⊆ X ∧ ∀ E ⊆ X,
    μ ‘ E = realAdd (μ ‘ (E ∩ A)) (μ ‘ (E \ A))

instance IsCaratheodoryMeasurable.definable :
    ℒₛₑₜ-relation₃[V] IsCaratheodoryMeasurable := by
  unfold IsCaratheodoryMeasurable
  definability

noncomputable def caratheodoryMeasurableSets (μ X : V) : V :=
  {A ∈ ℘ X; IsCaratheodoryMeasurable μ X A}

@[simp] theorem mem_caratheodoryMeasurableSets {μ X A : V} :
    A ∈ caratheodoryMeasurableSets μ X ↔ IsCaratheodoryMeasurable μ X A := by
  simp only [caratheodoryMeasurableSets, mem_sep_iff, mem_power_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1, h⟩⟩

theorem IsFiniteOuterMeasureOn.value_real {μ X A : V}
    (h : IsFiniteOuterMeasureOn μ X) (hA : A ⊆ X) : μ ‘ A ∈ (reals : V) :=
  range_subset_of_mem_function h.1 _ (value_mem_range h.1 (mem_power_iff.mpr hA))

theorem IsFiniteOuterMeasureOn.nonneg {μ X A : V}
    (h : IsFiniteOuterMeasureOn μ X) (hA : A ⊆ X) : realLE realZero (μ ‘ A) := by
  simpa only [h.2.1] using h.2.2.1 ∅ (empty_subset X) A hA (empty_subset A)

theorem IsFiniteOuterMeasureOn.empty_measurable {μ X : V}
    (h : IsFiniteOuterMeasureOn μ X) : IsCaratheodoryMeasurable μ X ∅ := by
  refine ⟨empty_subset X, ?_⟩
  intro E hE
  simp only [inter_empty, sdiff_empty, h.2.1, realAdd_zero_left (h.value_real hE)]

theorem IsCaratheodoryMeasurable.complement {μ X A : V}
    (hμ : IsFiniteOuterMeasureOn μ X) (hA : IsCaratheodoryMeasurable μ X A) :
    IsCaratheodoryMeasurable μ X (X \ A) := by
  have hSub : X \ A ⊆ X := fun x hx ↦ (mem_sdiff_iff.mp hx).1
  refine ⟨hSub, ?_⟩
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
  rw [hFirst, hSecond, realAdd_comm
    (hμ.value_real (fun x hx ↦ hE x (mem_sdiff_iff.mp hx).1))
    (hμ.value_real (fun x hx ↦ hE x (mem_inter_iff.mp hx).1))]
  exact hA.2 E hE

theorem IsCaratheodoryMeasurable.add_disjoint {μ X A C : V}
    (hA : IsCaratheodoryMeasurable μ X A) (hC : C ⊆ X)
    (hDisjoint : A ∩ C = ∅) :
    μ ‘ (A ∪ C) = realAdd (μ ‘ A) (μ ‘ C) := by
  have hUnion : A ∪ C ⊆ X := fun x hx ↦
    (mem_union_iff.mp hx).elim (hA.1 x) (hC x)
  have hInter : (A ∪ C) ∩ A = A := by ext x; simp
  have hDiff : (A ∪ C) \ A = C := by
    ext x
    simp only [mem_sdiff_iff, mem_union_iff]
    constructor
    · intro hx
      exact hx.1.resolve_left hx.2
    · intro hx
      refine ⟨Or.inr hx, ?_⟩
      intro hxA
      have hh : x ∈ A ∩ C := mem_inter_iff.mpr ⟨hxA, hx⟩
      rw [hDisjoint] at hh
      exact not_mem_empty hh
  simpa only [hInter, hDiff] using hA.2 (A ∪ C) hUnion

/-- The nontrivial direction of Carathéodory's test suffices: the other
inequality is always supplied by outer subadditivity. -/
theorem IsFiniteOuterMeasureOn.measurable_of_split_le {μ X A : V}
    (hμ : IsFiniteOuterMeasureOn μ X) (hA : A ⊆ X)
    (hSplit : ∀ E ⊆ X,
      realLE (realAdd (μ ‘ (E ∩ A)) (μ ‘ (E \ A))) (μ ‘ E)) :
    IsCaratheodoryMeasurable μ X A := by
  refine ⟨hA, ?_⟩
  intro E hE
  have hUnion : (E ∩ A) ∪ (E \ A) = E := by
    ext x
    simp only [mem_union_iff, mem_inter_iff, mem_sdiff_iff]
    tauto
  apply realLE_antisymm _ (hSplit E hE)
  have hSub := hμ.2.2.2.1 (E ∩ A)
    (fun x hx ↦ hE x (mem_inter_iff.mp hx).1) (E \ A)
    (fun x hx ↦ hE x (mem_sdiff_iff.mp hx).1)
  simpa only [hUnion] using hSub

theorem IsCaratheodoryMeasurable.inter {μ X A C : V}
    (hμ : IsFiniteOuterMeasureOn μ X)
    (hA : IsCaratheodoryMeasurable μ X A)
    (hC : IsCaratheodoryMeasurable μ X C) :
    IsCaratheodoryMeasurable μ X (A ∩ C) := by
  apply hμ.measurable_of_split_le (fun x hx ↦ hA.1 x (mem_inter_iff.mp hx).1)
  intro E hE
  have hEA : E ∩ A ⊆ X := fun x hx ↦ hE x (mem_inter_iff.mp hx).1
  have hD : (E ∩ A) \ C ⊆ X := fun x hx ↦ hEA x (mem_sdiff_iff.mp hx).1
  have hF : E \ A ⊆ X := fun x hx ↦ hE x (mem_sdiff_iff.mp hx).1
  have hI : (E ∩ A) ∩ C = E ∩ (A ∩ C) := by
    ext x
    simp only [mem_inter_iff]
    tauto
  have hUnion : ((E ∩ A) \ C) ∪ (E \ A) = E \ (A ∩ C) := by
    ext x
    simp only [mem_union_iff, mem_inter_iff, mem_sdiff_iff]
    tauto
  have hBound := hμ.2.2.2.1 ((E ∩ A) \ C) hD (E \ A) hF
  rw [hUnion] at hBound
  have hIR : μ ‘ (E ∩ (A ∩ C)) ∈ (reals : V) :=
    hμ.value_real (fun x hx ↦ hE x (mem_inter_iff.mp hx).1)
  have hTotal : μ ‘ E = realAdd (μ ‘ (E ∩ (A ∩ C)))
      (realAdd (μ ‘ ((E ∩ A) \ C)) (μ ‘ (E \ A))) := by
    rw [hA.2 E hE, hC.2 (E ∩ A) hEA, hI]
    exact realAdd_assoc hIR (hμ.value_real hD) (hμ.value_real hF)
  rw [hTotal]
  exact realLE_add_left hIR hBound

theorem IsFiniteOuterMeasureOn.space_measurable {μ X : V}
    (hμ : IsFiniteOuterMeasureOn μ X) : IsCaratheodoryMeasurable μ X X := by
  simpa only [sdiff_empty] using hμ.empty_measurable.complement hμ

theorem IsCaratheodoryMeasurable.union {μ X A C : V}
    (hμ : IsFiniteOuterMeasureOn μ X)
    (hA : IsCaratheodoryMeasurable μ X A)
    (hC : IsCaratheodoryMeasurable μ X C) :
    IsCaratheodoryMeasurable μ X (A ∪ C) := by
  have h := ((hA.complement hμ).inter hμ (hC.complement hμ)).complement hμ
  have he : X \ ((X \ A) ∩ (X \ C)) = A ∪ C := by
    ext x
    simp only [mem_sdiff_iff, mem_inter_iff, mem_union_iff]
    constructor
    · intro hx
      classical
      by_contra hn
      exact hx.2 ⟨⟨hx.1, fun ha ↦ hn (Or.inl ha)⟩,
        ⟨hx.1, fun hc ↦ hn (Or.inr hc)⟩⟩
    · intro hx
      rcases hx with hx | hx
      · exact ⟨hA.1 x hx, fun hh ↦ hh.1.2 hx⟩
      · exact ⟨hC.1 x hx, fun hh ↦ hh.2.2 hx⟩
  rwa [he] at h

theorem IsFiniteOuterMeasureOn.measurableSets_isAlgebra {μ X : V}
    (hμ : IsFiniteOuterMeasureOn μ X) :
    IsAlgebraOfSubsetsOn (caratheodoryMeasurableSets μ X) X where
  subset_space := fun A hA ↦ (mem_caratheodoryMeasurableSets.mp hA).1
  empty_mem := mem_caratheodoryMeasurableSets.mpr hμ.empty_measurable
  space_mem := mem_caratheodoryMeasurableSets.mpr hμ.space_measurable
  union_mem := fun A hA C hC ↦ mem_caratheodoryMeasurableSets.mpr
    ((mem_caratheodoryMeasurableSets.mp hA).union hμ (mem_caratheodoryMeasurableSets.mp hC))
  inter_mem := fun A hA C hC ↦ mem_caratheodoryMeasurableSets.mpr
    ((mem_caratheodoryMeasurableSets.mp hA).inter hμ (mem_caratheodoryMeasurableSets.mp hC))
  compl_mem := fun A hA ↦ mem_caratheodoryMeasurableSets.mpr
    ((mem_caratheodoryMeasurableSets.mp hA).complement hμ)

end LO.FirstOrder.SetTheory
