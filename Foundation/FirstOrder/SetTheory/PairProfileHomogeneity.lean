module

public import Foundation.FirstOrder.SetTheory.PairColorBranch
public import Foundation.FirstOrder.SetTheory.FreshOrdinalSequence
public import Foundation.FirstOrder.SetTheory.FiniteSubsetTransport

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

theorem realized_pairProfile_extension {κ C c b A : V} (hκ : IsCardinal κ)
    (hAC : HasChoice V) (hr : IsRegular κ) (hω : (ω : V) ⊆ κ)
    (hReal : ∀ α ∈ κ, ∃ β ∈ κ, α ⊆ β ∧ ∀ γ ∈ α, b ‘ γ = c ‘ (insert γ ({β} : V)))
    (hA : A ⊆ κ) (hSmall : A <# κ) :
    ∃ β ∈ κ, β ∉ A ∧ ∀ γ ∈ A, c ‘ (insert γ ({β} : V)) = b ‘ γ := by
  obtain ⟨μ, hμ, e, he⟩ := exists_small_ordinal_enumeration hκ.1 hSmall
  have hf := mem_function_of_mem_function_of_subset he.mem_function hA
  obtain ⟨α, hα, hbound⟩ := function_mem_smaller_base_of_lt_cofinality hκ hω (hr.symm ▸ hμ) hf
  have hSub : A ⊆ α := he.range_eq ▸ range_subset_of_mem_function hbound
  obtain ⟨β, hβ, hab, hv⟩ := hReal α hα
  exact ⟨β, hβ, fun hb ↦ mem_irrefl β (hab _ (hSub _ hb)),
    fun γ hγ ↦ (hv γ (hSub _ hγ)).symm⟩

theorem realized_pairProfile_sequence {κ C c b : V} (hκ : IsCardinal κ)
    (hAC : HasChoice V) (hr : IsRegular κ) (hω : (ω : V) ⊆ κ)
    (hReal : ∀ α ∈ κ, ∃ β ∈ κ, α ⊆ β ∧ ∀ γ ∈ α, b ‘ γ = c ‘ (insert γ ({β} : V))) :
    ∃ F ∈ κ ^ κ, Injective F ∧ ∀ i ∈ κ, ∀ j ∈ κ, i ∈ j →
      c ‘ (insert (F ‘ i) ({F ‘ j} : V)) = b ‘ (F ‘ i) := by
  let D := subsetsBelowCardinality κ κ
  let Next : V → V → Prop := (fun A β ↦
    β ∉ A ∧ ∀ γ ∈ A, c ‘ (insert γ ({β} : V)) = (b ‘ γ))
  obtain ⟨g, hg, hgs⟩ := hAC.select_definable_relation D κ Next (by unfold Next; definability) (by
    intro A hA
    obtain ⟨hSub, hSmall⟩ := (hAC.mem_subsetsBelowCardinality_iff hκ).mp hA
    exact realized_pairProfile_extension (C := C) hκ hAC hr hω hReal hSub hSmall)
  obtain ⟨F, hF, hi, hstep⟩ := exists_fresh_cardinal_sequence hAC hκ hg (fun A hA ↦ (hgs A hA).1)
  refine ⟨F, hF, hi, ?_⟩
  intro i hiκ j hjκ hij
  have hh := (hgs (F “ j) (hstep j hjκ).1).2
  have hmem : F ‘ i ∈ F “ j := by
    obtain ⟨x, _, hix⟩ := exists_of_mem_function hF i hiκ
    exact (value_eq_of_kpair_mem hF hix).symm ▸ mem_image_of_kpair_mem hij hix
  rw [(hstep j hjκ).2]
  exact hh _ hmem

theorem realized_pairProfile_homogeneous {κ C c b : V} (hκ : IsCardinal κ)
    (hAC : HasChoice V) (hr : IsRegular κ) (hω : (ω : V) ∈ κ)
    (hC : C <# κ) (hb : b ∈ C ^ κ)
    (hReal : ∀ α ∈ κ, ∃ β ∈ κ, α ⊆ β ∧ ∀ γ ∈ α, b ‘ γ = c ‘ (insert γ ({β} : V))) :
    ∃ H, H ⊆ κ ∧ H ≋ κ ∧ IsHomogeneousFor c H 2 := by
  obtain ⟨F, hF, hi, hEdges⟩ := realized_pairProfile_sequence (C := C) hκ hAC hr
    (hκ.1.transitive _ hω) hReal
  obtain ⟨I, hI, hSize, a, _, hConst⟩ := hAC.exists_large_constant_subset hκ hr hω hC
    (compose_function hF hb)
  have hVal i (hi : i ∈ I) : b ‘ (F ‘ i) = a :=
    (value_compose_eq hF hb (hI i hi)).symm.trans (hConst i hi)
  refine ⟨F “ I, image_subset_of_mem_function hF,
    (image_cardEQ_of_injective hF hi hI).trans hSize, a, ?_⟩
  intro s hs
  obtain ⟨x, hx, y, hy, hxy, rfl⟩ := mem_subsetsOfCardinality_two_iff.mp hs
  obtain ⟨i, hiI, hix⟩ := mem_image_iff.mp hx
  obtain ⟨j, hjI, hjy⟩ := mem_image_iff.mp hy
  have hxi := value_eq_of_kpair_mem hF hix
  have hyj := value_eq_of_kpair_mem hF hjy
  letI := hκ.1.of_mem (hI i hiI)
  letI := hκ.1.of_mem (hI j hjI)
  rcases IsOrdinal.mem_trichotomy i j with hij | he | hji
  · rw [← hxi, ← hyj]
    exact (hEdges i (hI i hiI) j (hI j hjI) hij).trans (hVal i hiI)
  · have hxx : x = y := hxi.symm.trans ((congrArg (fun z : V ↦ F ‘ z) he).trans hyj)
    exact (hxy hxx).elim
  · rw [unordered_pair_comm, ← hxi, ← hyj]
    exact (hEdges j (hI j hjI) i (hI i hiI) hji).trans (hVal j hjI)

end LO.FirstOrder.SetTheory
