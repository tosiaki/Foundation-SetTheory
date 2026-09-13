module

public import Foundation.FirstOrder.SetTheory.UltrafilterExtension
public import Foundation.FirstOrder.SetTheory.CardinalSubsets
public import Foundation.FirstOrder.SetTheory.FiniteSubsets

@[expose] public section

namespace LO.FirstOrder.SetTheory

/-!
# Uniform families and finite-trace coding

The cardinal-counting applications are intended for infinite cardinals.
The coding map and finite-pattern realization below are proved in ZF.
The carrier-size theorem currently uses AC through finite-subset counting.

`IndependentFamilyExistence` proves the full-size pattern estimate and
transports the family to the original cardinal. `UniformUltrafilters`
uses it to prove the double-power count of uniform ultrafilters under AC.
-/

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- Uniformity is the equal-cardinality condition on all members of a
family. It is distinct from extensionality of a class relation. -/
def IsUniformFamilyOn (S X : V) : Prop := ∀ A ∈ S, A ⊆ X ∧ A ≋ X

def IsUniformUltrafilterOn (U X : V) : Prop := IsUltrafilterOn U X ∧ IsUniformFamilyOn U X

instance IsUniformFamilyOn.definable : ℒₛₑₜ-relation[V] IsUniformFamilyOn := by
  unfold IsUniformFamilyOn
  definability

instance IsUniformUltrafilterOn.definable : ℒₛₑₜ-relation[V] IsUniformUltrafilterOn := by
  unfold IsUniformUltrafilterOn
  definability

/-- Positive and negative requirements, with all intersections relative
to X. Empty lists of requirements are allowed. -/
noncomputable def independentCell (X P N : V) : V := intersectionWithin X P \ ⋃ˢ N

@[simp] lemma mem_independentCell {X P N x : V} :
    x ∈ independentCell X P N ↔ x ∈ X ∧ (∀ A ∈ P, x ∈ A) ∧ ∀ B ∈ N, x ∉ B := by
  simp only [independentCell, mem_sdiff_iff, mem_intersectionWithin, mem_sUnion_iff]
  grind

instance independentCell.definable : ℒₛₑₜ-function₃[V] independentCell := by
  unfold independentCell
  definability

/-- Full-size independence. Positive and negative subfamilies must be
disjoint: imposing both a set and its complement cannot be realized. -/
def IsIndependentFamilyOn (S X : V) : Prop :=
  (∀ A ∈ S, A ⊆ X) ∧ ∀ P N : V, P ⊆ S → N ⊆ S → IsFinite P → IsFinite N →
    P ∩ N = ∅ → independentCell X P N ≋ X

instance IsIndependentFamilyOn.definable : ℒₛₑₜ-relation[V] IsIndependentFamilyOn := by
  unfold IsIndependentFamilyOn
  definability

/-- The set whose cardinality will count uniform ultrafilters. -/
noncomputable def uniformUltrafilters (X : V) : V :=
  {U ∈ ℘ (℘ X) ; IsUniformUltrafilterOn U X}

lemma mem_uniformUltrafilters {X U : V} : U ∈ uniformUltrafilters X ↔ IsUniformUltrafilterOn U X := by
  simp only [uniformUltrafilters, mem_sep_iff, mem_power_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun A hA ↦ mem_power_iff.mpr (h.1.1.subset_space A hA), h⟩⟩

theorem uniformUltrafilters_cardLE_doublePower (X : V) : uniformUltrafilters X ≤# ℘ (℘ X) :=
  cardLE_of_subset sep_subset

instance uniformUltrafilters.definable : ℒₛₑₜ-function₁[V] uniformUltrafilters := by
  have hd : ℒₛₑₜ-relation[V] (fun Y X ↦ ∀ U, U ∈ Y ↔ IsUniformUltrafilterOn U X) := by definability
  apply hd.of_iff
  intro v
  change v 0 = uniformUltrafilters (v 1) ↔ _
  simp only [mem_ext_iff, mem_uniformUltrafilters]

/-- The finite-trace carrier. Since s is finite, every h ⊆ ℘ s is a
finite family of finite subsets; no enumeration or choice is built in. -/
noncomputable def independentCarrier (X : V) : V :=
  {p ∈ (℘ X) ×ˢ (℘ (℘ X)) ; IsFinite (kpair.π₁ p) ∧ kpair.π₂ p ⊆ ℘ (kpair.π₁ p)}

instance independentCarrier.definable : ℒₛₑₜ-function₁[V] independentCarrier := by
  have hd : ℒₛₑₜ-relation[V] (fun Y X ↦ ∀ p, p ∈ Y ↔
      p ∈ (℘ X) ×ˢ (℘ (℘ X)) ∧ IsFinite (kpair.π₁ p) ∧ kpair.π₂ p ⊆ ℘ (kpair.π₁ p)) := by
    definability
  apply hd.of_iff
  intro v
  change v 0 = independentCarrier (v 1) ↔ _
  simp only [mem_ext_iff, independentCarrier, mem_sep_iff]

@[simp] lemma kpair_mem_independentCarrier {X s h : V} :
    ⟨s, h⟩ₖ ∈ independentCarrier X ↔ s ⊆ X ∧ IsFinite s ∧ h ⊆ ℘ s := by
  simp only [independentCarrier, mem_sep_iff, kpair_mem_iff, mem_power_iff,
    kpair.π₁_kpair, kpair.π₂_kpair]
  constructor
  · exact fun h ↦ ⟨h.1.1, h.2⟩
  · rintro ⟨hs, hfin, hh⟩
    exact ⟨⟨hs, fun a ha ↦ mem_power_iff.mpr (subset_trans (mem_power_iff.mp (hh a ha)) hs)⟩,
      hfin, hh⟩

noncomputable def independentGenerator (X A : V) : V :=
  {p ∈ independentCarrier X ; kpair.π₁ p ∩ A ∈ kpair.π₂ p}

instance independentGenerator.definable : ℒₛₑₜ-function₂[V] independentGenerator := by
  have hd : ℒₛₑₜ-relation₃[V] (fun Y X A ↦ ∀ p, p ∈ Y ↔
      p ∈ independentCarrier X ∧ kpair.π₁ p ∩ A ∈ kpair.π₂ p) := by definability
  apply hd.of_iff
  intro v
  change v 0 = independentGenerator (v 1) (v 2) ↔ _
  simp only [mem_ext_iff, independentGenerator, mem_sep_iff]

@[simp] lemma kpair_mem_independentGenerator {X A s h : V} :
    ⟨s, h⟩ₖ ∈ independentGenerator X A ↔
      s ⊆ X ∧ IsFinite s ∧ h ⊆ ℘ s ∧ s ∩ A ∈ h := by
  simp only [independentGenerator, mem_sep_iff, kpair_mem_independentCarrier,
    kpair.π₁_kpair, kpair.π₂_kpair]
  tauto

lemma independentGenerator_subset (X A : V) : independentGenerator X A ⊆ independentCarrier X :=
  sep_subset

/-- A one-point trace recovers membership in the original subset. -/
lemma singleton_mem_independentGenerator [V ⊧ₘ* 𝗭𝗙] {X A x : V} (hx : x ∈ X) :
    ⟨{x}, {{x}}⟩ₖ ∈ independentGenerator X A ↔ x ∈ A := by
  rw [kpair_mem_independentGenerator]
  have hs : ({x} : V) ⊆ X := by intro y hy; simpa [mem_singleton_iff.mp hy] using hx
  have hh : ({{x}} : V) ⊆ ℘ ({x} : V) := by
    intro y hy
    rw [mem_singleton_iff.mp hy]
    exact mem_power_iff.mpr (subset_refl _)
  simp only [hs, IsFinite.singleton, hh, true_and, mem_singleton_iff]
  constructor
  · intro heq
    have hm : x ∈ ({x} : V) ∩ A := heq.symm ▸ (by simp : x ∈ ({x} : V))
    exact (mem_inter_iff.mp hm).2
  · intro hxA
    ext y
    simp only [mem_inter_iff, mem_singleton_iff]
    constructor
    · exact And.left
    · intro h; exact ⟨h, h ▸ hxA⟩

lemma independentGenerator_injective [V ⊧ₘ* 𝗭𝗙] {X A B : V} (hA : A ⊆ X) (hB : B ⊆ X)
    (h : independentGenerator X A = independentGenerator X B) : A = B := by
  apply subset_antisymm
  · intro x hx
    exact (singleton_mem_independentGenerator (hA x hx)).mp
      (h ▸ (singleton_mem_independentGenerator (hA x hx)).mpr hx)
  · intro x hx
    exact (singleton_mem_independentGenerator (hB x hx)).mp
      (h.symm ▸ (singleton_mem_independentGenerator (hB x hx)).mpr hx)

/-- All generators, as a set of subsets of the finite-trace carrier. -/
noncomputable def independentGenerators (X : V) : V :=
  {B ∈ ℘ (independentCarrier X) ; ∃ A ∈ ℘ X, B = independentGenerator X A}

@[simp] lemma mem_independentGenerators {X B : V} :
    B ∈ independentGenerators X ↔ ∃ A ∈ ℘ X, B = independentGenerator X A := by
  simp only [independentGenerators, mem_sep_iff, mem_power_iff]
  constructor
  · exact And.right
  · rintro ⟨A, hA, rfl⟩
    exact ⟨independentGenerator_subset X A, A, hA, rfl⟩

instance independentGenerators.definable : ℒₛₑₜ-function₁[V] independentGenerators := by
  have hd : ℒₛₑₜ-relation[V] (fun Y X ↦ ∀ B, B ∈ Y ↔
      ∃ A ∈ ℘ X, B = independentGenerator X A) := by definability
  apply hd.of_iff
  intro v
  change v 0 = independentGenerators (v 1) ↔ _
  simp only [mem_ext_iff, mem_independentGenerators]

/-- The coding map already has exactly power-set many distinct values,
without choice and without an infinitude assumption. -/
theorem independentGenerators_cardEQ_power [V ⊧ₘ* 𝗭𝗙] (X : V) : independentGenerators X ≋ ℘ X := by
  obtain ⟨f, hf, hGraph⟩ := graph_exists_mem_function_of_definableFunction (℘ X)
    (independentGenerators X) (independentGenerator X) (by definability)
    (fun A hA ↦ mem_independentGenerators.mpr ⟨A, hA, rfl⟩)
  have hInj : Injective f := by
    intro A B C hAC hBC
    have hA := (mem_of_mem_functions hf hAC).1
    have hB := (mem_of_mem_functions hf hBC).1
    exact independentGenerator_injective (mem_power_iff.mp hA) (mem_power_iff.mp hB)
      (((hGraph A hA C).mp hAC).symm.trans ((hGraph B hB C).mp hBC))
  have hRange : range f = independentGenerators X := by
    apply subset_antisymm (range_subset_of_mem_function hf)
    intro B hB
    obtain ⟨A, hA, rfl⟩ := mem_independentGenerators.mp hB
    exact mem_range_of_kpair_mem ((hGraph A hA _).mpr rfl)
  exact (CardEQ.of_bijective ⟨hf, hInj, hRange⟩).symm

/-- The positive traces on s. This is a subset of its power set even
when P is not finite. -/
noncomputable def positiveTraces (s P : V) : V :=
  {t ∈ ℘ s ; ∃ A ∈ P, t = s ∩ A}

instance positiveTraces.definable : ℒₛₑₜ-function₂[V] positiveTraces := by
  have hd : ℒₛₑₜ-relation₃[V] (fun Y s P ↦ ∀ t, t ∈ Y ↔
      t ∈ ℘ s ∧ ∃ A ∈ P, t = s ∩ A) := by definability
  apply hd.of_iff
  intro v
  change v 0 = positiveTraces (v 1) (v 2) ↔ _
  simp only [mem_ext_iff, positiveTraces, mem_sep_iff]

lemma mem_positiveTraces {s P t : V} :
    t ∈ positiveTraces s P ↔ ∃ A ∈ P, t = s ∩ A := by
  simp only [positiveTraces, mem_sep_iff, mem_power_iff]
  constructor
  · exact And.right
  · rintro ⟨A, hA, rfl⟩
    exact ⟨fun x hx ↦ (mem_inter_iff.mp hx).1, A, hA, rfl⟩

/-- Any finite support separating every positive set from every negative
set realizes the entire signed pattern. All larger finite supports do too. -/
theorem positiveTraces_realize_pattern {X s P N : V} (hs : s ⊆ X) (hFin : IsFinite s)
    (hSep : ∀ A ∈ P, ∀ B ∈ N, s ∩ A ≠ s ∩ B) :
    (∀ A ∈ P, ⟨s, positiveTraces s P⟩ₖ ∈ independentGenerator X A) ∧
    (∀ B ∈ N, ⟨s, positiveTraces s P⟩ₖ ∉ independentGenerator X B) := by
  constructor
  · intro A hA
    exact kpair_mem_independentGenerator.mpr
      ⟨hs, hFin, sep_subset, mem_positiveTraces.mpr ⟨A, hA, rfl⟩⟩
  · intro B hB hmem
    obtain ⟨A, hA, heq⟩ := mem_positiveTraces.mp (kpair_mem_independentGenerator.mp hmem).2.2.2
    exact hSep A hA B hB heq.symm

lemma traces_separated_of_subset {s t P N : V} (hst : s ⊆ t)
    (hSep : ∀ A ∈ P, ∀ B ∈ N, s ∩ A ≠ s ∩ B) :
    ∀ A ∈ P, ∀ B ∈ N, t ∩ A ≠ t ∩ B := by
  intro A hA B hB hEq
  apply hSep A hA B hB
  ext x
  simp only [mem_inter_iff]
  constructor
  · rintro ⟨hxs, hxA⟩
    exact ⟨hxs, (mem_inter_iff.mp (hEq ▸ mem_inter_iff.mpr ⟨hst x hxs, hxA⟩)).2⟩
  · rintro ⟨hxs, hxB⟩
    exact ⟨hxs, (mem_inter_iff.mp (hEq.symm ▸ mem_inter_iff.mpr ⟨hst x hxs, hxB⟩)).2⟩

/-- Finitely many disjoint positive and negative requirements admit a
finite separating support, already in ZF. -/
theorem exists_finite_separating_support [V ⊧ₘ* 𝗭𝗙] {X P N : V}
    (hPX : ∀ A ∈ P, A ⊆ X) (hNX : ∀ B ∈ N, B ⊆ X)
    (hP : IsFinite P) (hN : IsFinite N) (hDisjoint : P ∩ N = ∅) :
    ∃ s : V, s ⊆ X ∧ IsFinite s ∧ ∀ A ∈ P, ∀ B ∈ N, s ∩ A ≠ s ∩ B := by
  let R : V → V → Prop := fun p x ↦ ¬ (x ∈ kpair.π₁ p ↔ x ∈ kpair.π₂ p)
  have hR : ℒₛₑₜ-relation[V] R := by dsimp [R]; definability
  have hExists : ∀ p ∈ P ×ˢ N, ∃ x ∈ X, R p x := by
    intro p hp
    obtain ⟨A, hA, B, hB, rfl⟩ := mem_prod_iff.mp hp
    have hAB : A ≠ B := by
      intro heq
      have hm : A ∈ P ∩ N := mem_inter_iff.mpr ⟨hA, heq.symm ▸ hB⟩
      exact not_mem_empty (hDisjoint ▸ hm)
    have hDiff : ∃ x, ¬ (x ∈ A ↔ x ∈ B) := by
      by_contra h
      apply hAB
      ext x
      exact Classical.not_not.mp (fun hx ↦ h ⟨x, hx⟩)
    obtain ⟨x, hx⟩ := hDiff
    have hxX : x ∈ X := by
      by_cases hxA : x ∈ A
      · exact hPX A hA x hxA
      · have hxB : x ∈ B := by tauto
        exact hNX B hB x hxB
    exact ⟨x, hxX, by simpa [R] using hx⟩
  obtain ⟨s, hsX, hsFin, hs⟩ := exists_finite_witness_set hR (hP.prod hN) hExists
  refine ⟨s, hsX, hsFin, ?_⟩
  intro A hA B hB hEq
  obtain ⟨x, hxs, hx⟩ := hs ⟨A, B⟩ₖ (kpair_mem_iff.mpr ⟨hA, hB⟩)
  have hNot : ¬ (x ∈ A ↔ x ∈ B) := by simpa [R] using hx
  apply hNot
  have hm : x ∈ s ∩ A ↔ x ∈ s ∩ B := by rw [hEq]
  simpa only [mem_inter_iff, hxs, true_and] using hm

/-- Every finite consistent signing of the original subsets has a
witness in the coding carrier. The full-size strengthening is separate. -/
theorem exists_independent_pattern [V ⊧ₘ* 𝗭𝗙] {X P N : V}
    (hPX : ∀ A ∈ P, A ⊆ X) (hNX : ∀ B ∈ N, B ⊆ X)
    (hP : IsFinite P) (hN : IsFinite N) (hDisjoint : P ∩ N = ∅) :
    ∃ p ∈ independentCarrier X,
      (∀ A ∈ P, p ∈ independentGenerator X A) ∧
      (∀ B ∈ N, p ∉ independentGenerator X B) := by
  obtain ⟨s, hsX, hsFin, hs⟩ := exists_finite_separating_support hPX hNX hP hN hDisjoint
  exact ⟨⟨s, positiveTraces s P⟩ₖ,
    kpair_mem_independentCarrier.mpr ⟨hsX, hsFin, sep_subset⟩,
    positiveTraces_realize_pattern hsX hsFin hs⟩

lemma independentCarrier_subset_finiteSubsets [V ⊧ₘ* 𝗭𝗙] (X : V) :
    independentCarrier X ⊆ finiteSubsets X ×ˢ finiteSubsets (finiteSubsets X) := by
  intro p hp
  obtain ⟨s, _, h, _, rfl⟩ := mem_prod_iff.mp (sep_subset p hp)
  obtain ⟨hsX, hsFin, hh⟩ := kpair_mem_independentCarrier.mp hp
  refine kpair_mem_iff.mpr ⟨mem_finiteSubsets.mpr ⟨hsX, hsFin⟩,
    mem_finiteSubsets.mpr ⟨?_, IsFinite.of_subset hh hsFin.power⟩⟩
  intro t ht
  have hts := mem_power_iff.mp (hh t ht)
  exact mem_finiteSubsets.mpr ⟨subset_trans hts hsX, IsFinite.of_subset hts hsFin⟩

/-- The finite-trace carrier has the intended size on every infinite
cardinal. The present cardinal bound uses AC through finite-subset counting. -/
theorem HasChoice.independentCarrier_cardEQ [V ⊧ₘ* 𝗭𝗙] (hAC : HasChoice V) {κ : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) : independentCarrier κ ≋ κ := by
  have hOne := hAC.finiteSubsets_cardEQ hκ hωκ
  have hTwo := hAC.finiteSubsets_cardEQ_of_cardEQ hκ hωκ hOne
  refine ⟨(cardLE_of_subset (independentCarrier_subset_finiteSubsets κ)).trans
    ((hOne.le.prod hTwo.le).trans (prod_cardEQ_self_of_isCardinal_of_ω_subset hκ hωκ).le), ?_⟩
  obtain ⟨f, hf, hGraph⟩ := graph_exists_mem_function_of_definableFunction κ (independentCarrier κ)
    (fun x ↦ ⟨({x} : V), (∅ : V)⟩ₖ) (by definability) (by
      intro x hx
      exact kpair_mem_independentCarrier.mpr
        ⟨by intro y hy; exact (mem_singleton_iff.mp hy) ▸ hx, IsFinite.singleton x, by simp⟩)
  refine ⟨f, hf, ?_⟩
  intro x y z hx hy
  have hxκ := (mem_of_mem_functions hf hx).1
  have hyκ := (mem_of_mem_functions hf hy).1
  have hEq := (kpair_inj (((hGraph x hxκ z).mp hx).symm.trans ((hGraph y hyκ z).mp hy))).1
  exact mem_singleton_iff.mp (hEq ▸ (by simp : x ∈ ({x} : V)))

end LO.FirstOrder.SetTheory
