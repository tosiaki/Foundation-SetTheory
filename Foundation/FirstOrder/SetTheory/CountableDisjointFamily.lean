module

public import Foundation.FirstOrder.SetTheory.Cardinal
public import Foundation.FirstOrder.SetTheory.BooleanHomomorphism

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A disjoint indexed family of nonempty subsets of a countable set has a
countable index set. Least natural-number codes avoid any choice axiom. -/
theorem countable_index_of_disjoint_nonempty {I Q g : V}
    (hQ : Q ≤# (ω : V)) (hg : g ∈ (℘ Q) ^ I)
    (hne : ∀ i ∈ I, IsNonempty (g ‘ i))
    (hd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → (g ‘ i) ∩ (g ‘ j) = ∅) :
    I ≤# (ω : V) := by
  obtain ⟨e, he, hei⟩ := hQ
  let C : V → V := fun i ↦ {n ∈ (ω : V); ∃ q ∈ g ‘ i, e ‘ q = n}
  have hCd : ℒₛₑₜ-function₁[V] C := by
    have hh : ℒₛₑₜ-relation[V] (fun z i ↦ ∀ n, n ∈ z ↔ n ∈ (ω : V) ∧ ∃ q ∈ g ‘ i, e ‘ q = n) := by definability
    apply hh.of_iff
    intro v
    change v 0 = C (v 1) ↔ _
    simp only [C, mem_ext_iff, mem_sep_iff]
  have hspec (i : V) (hi : i ∈ I) : ⋂ˢ (C i) ∈ C i := by
    obtain ⟨q, hq⟩ := hne i hi
    have hqQ := mem_power_iff.mp (range_subset_of_mem_function hg _ (value_mem_range hg hi)) q hq
    have hc : IsNonempty (C i) := ⟨e ‘ q, mem_sep_iff.mpr
      ⟨range_subset_of_mem_function he _ (value_mem_range he hqQ), q, hq, rfl⟩⟩
    letI := hc
    exact IsOrdinal.sInter_mem (fun n hn ↦ IsOrdinal.nat (mem_sep_iff.mp hn).1)
  obtain ⟨f, hf, hgraph⟩ := graph_exists_mem_function_of_definableFunction I (ω : V)
    (fun i ↦ ⋂ˢ (C i)) (by definability)
    (fun i hi ↦ (mem_sep_iff.mp (hspec i hi)).1)
  have hv (i : V) (hi : i ∈ I) : f ‘ i = ⋂ˢ (C i) :=
    value_eq_of_kpair_mem hf ((hgraph i hi _).mpr rfl)
  refine ⟨f, hf, ?_⟩
  intro i j n hin hjn
  have hi := (mem_of_mem_functions hf hin).1
  have hj := (mem_of_mem_functions hf hjn).1
  have hij : ⋂ˢ (C i) = ⋂ˢ (C j) := (hv i hi).symm.trans
    ((value_eq_of_kpair_mem hf hin).trans ((value_eq_of_kpair_mem hf hjn).symm.trans (hv j hj)))
  obtain ⟨q, hqi, hqv⟩ := (mem_sep_iff.mp (hspec i hi)).2
  obtain ⟨r, hrj, hrv⟩ := (mem_sep_iff.mp (hspec j hj)).2
  have hqQ := mem_power_iff.mp (range_subset_of_mem_function hg _ (value_mem_range hg hi)) q hqi
  have hrQ := mem_power_iff.mp (range_subset_of_mem_function hg _ (value_mem_range hg hj)) r hrj
  have hqr := function_injective_value he hei hqQ hrQ (hqv.trans (hij.trans hrv.symm))
  by_contra hneij
  have hx := mem_inter_iff.mpr ⟨hqi, hqr.symm ▸ hrj⟩
  rw [hd i hi j hj hneij] at hx
  exact not_mem_empty hx

end LO.FirstOrder.SetTheory
