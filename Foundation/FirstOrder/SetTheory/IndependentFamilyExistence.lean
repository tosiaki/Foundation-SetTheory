module

public import Foundation.FirstOrder.SetTheory.IndependentFamily
public import Foundation.FirstOrder.SetTheory.SmallSubsets
public import Foundation.FirstOrder.SetTheory.IndependentFamilyTransport

@[expose] public section

namespace LO.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

noncomputable def codedPattern (X P N : V) : V :=
  {p ∈ independentCarrier X ; (∀ A ∈ P, p ∈ independentGenerator X A) ∧
    ∀ B ∈ N, p ∉ independentGenerator X B}

@[simp] lemma mem_codedPattern {X P N p : V} : p ∈ codedPattern X P N ↔
    p ∈ independentCarrier X ∧ (∀ A ∈ P, p ∈ independentGenerator X A) ∧
      ∀ B ∈ N, p ∉ independentGenerator X B := by
  simp only [codedPattern, mem_sep_iff]

noncomputable def generatorPreimage (X P : V) : V :=
  {A ∈ ℘ X ; independentGenerator X A ∈ P}

@[simp] lemma mem_generatorPreimage {X P A : V} :
    A ∈ generatorPreimage X P ↔ A ⊆ X ∧ independentGenerator X A ∈ P := by
  simp only [generatorPreimage, mem_sep_iff, mem_power_iff]

variable [V ⊧ₘ* 𝗭𝗙]

lemma generatorPreimage_cardLE (X P : V) : generatorPreimage X P ≤# P := by
  obtain ⟨f, hf, hGraph⟩ := graph_exists_mem_function_of_definableFunction
    (generatorPreimage X P) P (independentGenerator X) (by definability)
    (fun A hA ↦ (mem_generatorPreimage.mp hA).2)
  refine ⟨f, hf, ?_⟩
  intro A B C hAC hBC
  have hA := (mem_of_mem_functions hf hAC).1
  have hB := (mem_of_mem_functions hf hBC).1
  exact independentGenerator_injective (mem_generatorPreimage.mp hA).1 (mem_generatorPreimage.mp hB).1
    (((hGraph A hA C).mp hAC).symm.trans ((hGraph B hB C).mp hBC))

/-- Varying one extra point outside a separating support gives κ distinct
realizations, not merely a nonempty Boolean cell. -/
theorem HasChoice.codedPattern_cardEQ (hAC : HasChoice V) {κ P N : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ)
    (hPX : ∀ A ∈ P, A ⊆ κ) (hNX : ∀ B ∈ N, B ⊆ κ)
    (hP : IsFinite P) (hN : IsFinite N) (hDisjoint : P ∩ N = ∅) :
    codedPattern κ P N ≋ κ := by
  obtain ⟨s, hsκ, hsFin, hsSep⟩ := exists_finite_separating_support hPX hNX hP hN hDisjoint
  have hsSmall : s <# κ := ⟨hsFin.cardLE_of_omega_subset hωκ, hsFin.not_cardLE_of_omega_subset hωκ⟩
  have hRest := hAC.sdiff_cardEQ_of_small hωκ (CardEQ.refl κ) hsSmall
  let w : V → V := fun x ↦ ⟨s ∪ {x}, positiveTraces (s ∪ {x}) P⟩ₖ
  have hVal : ∀ x ∈ κ \ s, w x ∈ codedPattern κ P N := by
    intro x hx
    have htκ : s ∪ ({x} : V) ⊆ κ := by
      intro y hy
      rcases mem_union_iff.mp hy with hy | hy
      · exact hsκ y hy
      · exact (mem_singleton_iff.mp hy) ▸ (mem_sdiff_iff.mp hx).1
    have htFin : IsFinite (s ∪ ({x} : V)) := hsFin.union (IsFinite.singleton x)
    have hst : s ⊆ s ∪ ({x} : V) := fun y hy ↦ mem_union_iff.mpr (Or.inl hy)
    exact mem_codedPattern.mpr ⟨kpair_mem_independentCarrier.mpr ⟨htκ, htFin, sep_subset⟩,
      positiveTraces_realize_pattern htκ htFin (traces_separated_of_subset hst hsSep)⟩
  obtain ⟨f, hf, hGraph⟩ := graph_exists_mem_function_of_definableFunction
    (κ \ s) (codedPattern κ P N) w (by dsimp [w]; definability) hVal
  have hInj : Injective f := by
    intro x y z hx hy
    have hxR := (mem_of_mem_functions hf hx).1
    have hyR := (mem_of_mem_functions hf hy).1
    have he := (kpair_inj (((hGraph x hxR z).mp hx).symm.trans ((hGraph y hyR z).mp hy))).1
    have hxT : x ∈ s ∪ ({y} : V) := he ▸ (mem_union_iff.mpr (Or.inr (by simp)) : x ∈ s ∪ ({x} : V))
    rcases mem_union_iff.mp hxT with hxS | hxy
    · exact ((mem_sdiff_iff.mp hxR).2 hxS).elim
    · exact mem_singleton_iff.mp hxy
  exact ⟨(cardLE_of_subset sep_subset).trans (hAC.independentCarrier_cardEQ hκ hωκ).le,
    hRest.ge.trans ⟨f, hf, hInj⟩⟩

theorem HasChoice.independentGenerators_isIndependent (hAC : HasChoice V) {κ : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) :
    IsIndependentFamilyOn (independentGenerators κ) (independentCarrier κ) := by
  constructor
  · intro A hA
    obtain ⟨B, _, rfl⟩ := mem_independentGenerators.mp hA
    exact independentGenerator_subset κ B
  · intro P N hP hN hPFin hNFin hDisj
    let P' := generatorPreimage κ P
    let N' := generatorPreimage κ N
    have hP' : IsFinite P' := hPFin.of_cardLE (generatorPreimage_cardLE κ P)
    have hN' : IsFinite N' := hNFin.of_cardLE (generatorPreimage_cardLE κ N)
    have hDisj' : P' ∩ N' = ∅ := by
      apply subset_empty_iff_eq_empty.mp
      intro A hA
      have hm := mem_inter_iff.mp hA
      have hG : independentGenerator κ A ∈ P ∩ N := mem_inter_iff.mpr
        ⟨(mem_generatorPreimage.mp hm.1).2, (mem_generatorPreimage.mp hm.2).2⟩
      exact (not_mem_empty (hDisj ▸ hG)).elim
    have heq : independentCell (independentCarrier κ) P N = codedPattern κ P' N' := by
      ext p
      simp only [mem_independentCell, mem_codedPattern]
      constructor
      · rintro ⟨hp, hpos, hneg⟩
        exact ⟨hp, fun A hA ↦ hpos _ (mem_generatorPreimage.mp hA).2,
          fun B hB ↦ hneg _ (mem_generatorPreimage.mp hB).2⟩
      · rintro ⟨hp, hpos, hneg⟩
        refine ⟨hp, ?_, ?_⟩
        · intro A hA
          obtain ⟨B, hB, rfl⟩ := mem_independentGenerators.mp (hP A hA)
          exact hpos B (mem_generatorPreimage.mpr ⟨mem_power_iff.mp hB, hA⟩)
        · intro A hA
          obtain ⟨B, hB, rfl⟩ := mem_independentGenerators.mp (hN A hA)
          exact hneg B (mem_generatorPreimage.mpr ⟨mem_power_iff.mp hB, hA⟩)
    rw [heq]
    exact (hAC.codedPattern_cardEQ hκ hωκ
      (fun A hA ↦ (mem_generatorPreimage.mp hA).1)
      (fun A hA ↦ (mem_generatorPreimage.mp hA).1) hP' hN' hDisj').trans
      (hAC.independentCarrier_cardEQ hκ hωκ).symm

/-- Every infinite cardinal carries a full-size independent family of
power-set cardinality. AC is explicit in the carrier-size argument. -/
theorem exists_independentFamily_of_infinite_cardinal [V ⊧ₘ* 𝗔𝗖] {κ : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) :
    ∃ S : V, IsIndependentFamilyOn S κ ∧ S ≋ ℘ κ := by
  have hAC : HasChoice V := models_AC_iff.mp inferInstance
  obtain ⟨f, hf⟩ := (hAC.independentCarrier_cardEQ hκ hωκ).symm.exists_bijective
  have hS := hAC.independentGenerators_isIndependent hκ hωκ
  exact ⟨pullbackFamily f κ (independentGenerators κ), hS.pullback hf,
    (pullbackFamily_cardEQ hf hS.1).trans (independentGenerators_cardEQ_power κ)⟩

end LO.FirstOrder.SetTheory
