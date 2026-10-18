module

public import Foundation.FirstOrder.SetTheory.ChoicePrinciples
public import Foundation.FirstOrder.SetTheory.CardinalChoice

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Countable choice suffices to select a definable total relation on a
countable domain. Padding unused natural-number indices also handles the
empty domain; no choice is made in the metatheory. -/
theorem HasCountableChoice.select_definable_relation (hCC : HasCountableChoice V)
    {I Y : V} (hI : I ≤# (ω : V)) (R : V → V → Prop)
    (hR : ℒₛₑₜ-relation[V] R) (hTotal : ∀ i ∈ I, ∃ y ∈ Y, R i y) :
    ∃ f ∈ Y ^ I, ∀ i ∈ I, R i (f ‘ i) := by
  letI := hR
  obtain ⟨e, he, hei⟩ := hI
  let C : V → V := fun n ↦ {y ∈ Y ∪ {(∅ : V)};
    (∃ i ∈ I, e ‘ i = n ∧ y ∈ Y ∧ R i y) ∨ (n ∉ range e ∧ y = ∅)}
  have hCd : ℒₛₑₜ-function₁[V] C := by
    have hd : ℒₛₑₜ-relation[V] (fun z n ↦ ∀ y, y ∈ z ↔
      y ∈ Y ∪ {(∅ : V)} ∧
        ((∃ i ∈ I, e ‘ i = n ∧ y ∈ Y ∧ R i y) ∨ (n ∉ range e ∧ y = ∅))) := by definability
    apply hd.of_iff
    intro v
    change v 0 = C (v 1) ↔ _
    simp only [C, mem_ext_iff, mem_sep_iff]
  have hNe (n : V) (hn : n ∈ (ω : V)) : IsNonempty (C n) := by
    by_cases hnr : n ∈ range e
    · obtain ⟨i, hin⟩ := mem_range_iff.mp hnr
      have hi := (mem_of_mem_functions he hin).1
      obtain ⟨y, hy, hRy⟩ := hTotal i hi
      exact ⟨y, mem_sep_iff.mpr ⟨mem_union_iff.mpr (Or.inl hy),
        Or.inl ⟨i, hi, value_eq_of_kpair_mem he hin, hy, hRy⟩⟩⟩
    · exact ⟨∅, mem_sep_iff.mpr ⟨by simp, Or.inr ⟨hnr, rfl⟩⟩⟩
  obtain ⟨A, hA, hAg⟩ := graph_exists_mem_function_of_definableFunction
    (ω : V) (℘ (Y ∪ {(∅ : V)})) C hCd
    (fun _ _ ↦ mem_power_iff.mpr sep_subset)
  have hAv (n : V) (hn : n ∈ (ω : V)) : A ‘ n = C n :=
    value_eq_of_kpair_mem hA ((hAg n hn _).mpr rfl)
  obtain ⟨c, hc, hcChoice⟩ := hCC A
    ⟨IsFunction.of_mem hA, domain_eq_of_mem_function hA,
      fun n hn ↦ hAv n hn ▸ hNe n hn⟩
  have hSelected (i : V) (hi : i ∈ I) : c ‘ (e ‘ i) ∈ Y ∧ R i (c ‘ (e ‘ i)) := by
    have hni := range_subset_of_mem_function he _ (value_mem_range he hi)
    have hci := hcChoice (e ‘ i) hni
    rw [hAv _ hni] at hci
    obtain ⟨hy, hrel⟩ := mem_sep_iff.mp hci
    rcases hrel with ⟨j, hj, hji, hyY, hRj⟩ | ⟨hnot, _⟩
    · obtain ⟨u, hu, _⟩ := exists_unique_of_mem_function he j hj
      obtain ⟨v, hv, _⟩ := exists_unique_of_mem_function he i hi
      have huv : u = v := (value_eq_of_kpair_mem he hu).symm.trans
        (hji.trans (value_eq_of_kpair_mem he hv))
      subst v
      have hji' := hei j i u hu hv
      subst j
      exact ⟨hyY, hRj⟩
    · exact False.elim (hnot (value_mem_range he hi))
  obtain ⟨f, hf, hfg⟩ := graph_exists_mem_function_of_definableFunction I Y
    (fun i ↦ c ‘ (e ‘ i))
    (Language.DefinableFunction₂.comp (F := value)
      (Language.DefinableFunction.const c)
      (Language.DefinableFunction₂.comp (F := value)
        (Language.DefinableFunction.const e) (Language.DefinableFunction.projection 0)))
    (fun i hi ↦ (hSelected i hi).1)
  refine ⟨f, hf, fun i hi ↦ ?_⟩
  rw [value_eq_of_kpair_mem hf ((hfg i hi _).mpr rfl)]
  exact (hSelected i hi).2

end LO.FirstOrder.SetTheory
