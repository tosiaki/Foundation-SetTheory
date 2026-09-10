module

public import Foundation.FirstOrder.SetTheory.PowerCofinality

@[expose] public section

namespace LO.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- The i-th coordinate of a function into an indexed product. -/
noncomputable def productPowerCoordinate (F μ f i : V) : V :=
  {p ∈ μ ×ˢ (F ‘ i) ; kpair.π₂ p = (f ‘ (kpair.π₁ p)) ‘ i}

instance productPowerCoordinate.definable : ℒₛₑₜ-function₄[V] productPowerCoordinate := by
  show ℒₛₑₜ-relation₅[V] (fun C F μ f i ↦ C = productPowerCoordinate F μ f i)
  have he : (fun C F μ f i : V ↦ C = productPowerCoordinate F μ f i) =
      (fun C F μ f i : V ↦ ∀ p : V, p ∈ C ↔ p ∈ (μ ×ˢ (F ‘ i)) ∧
        kpair.π₂ p = (f ‘ (kpair.π₁ p)) ‘ i) := by
    funext C F μ f i
    apply propext
    simp only [productPowerCoordinate, mem_ext_iff, mem_sep_iff]
  rw [he]
  definability

instance productPowerCoordinate_definable_fixed (F μ : V) :
    ℒₛₑₜ-function₂[V] (productPowerCoordinate F μ) := by
  apply Language.DefinableFunction₄.comp <;> infer_instance

@[simp] lemma kpair_mem_productPowerCoordinate {F μ f i a x : V} :
    ⟨a, x⟩ₖ ∈ productPowerCoordinate F μ f i ↔ a ∈ μ ∧ x ∈ F ‘ i ∧ x = (f ‘ a) ‘ i := by
  simp [productPowerCoordinate, and_assoc]

lemma productPowerCoordinate_mem {F I μ f i : V}
    (hf : f ∈ (indexedProduct F I) ^ μ) (hi : i ∈ I) :
    productPowerCoordinate F μ f i ∈ (F ‘ i) ^ μ := by
  apply mem_function.intro sep_subset
  intro a ha
  have hfa := mem_indexedProduct.mp (range_subset_of_mem_function hf _ (value_mem_range hf ha))
  refine ⟨(f ‘ a) ‘ i, kpair_mem_productPowerCoordinate.mpr ⟨ha, hfa.2 i hi, rfl⟩, ?_⟩
  intro x hx
  exact (kpair_mem_productPowerCoordinate.mp hx).2.2

noncomputable def productPowerCode (F I μ S c f : V) : V :=
  {p ∈ I ×ˢ S ; kpair.π₂ p = (c ‘ (injectionCandidates S ((F ‘ (kpair.π₁ p)) ^ μ))) ‘
    (productPowerCoordinate F μ f (kpair.π₁ p))}

instance productPowerCode_definable (F I μ S c : V) :
    ℒₛₑₜ-function₁[V] (productPowerCode F I μ S c) := by
  show ℒₛₑₜ-relation[V] (fun C f ↦ C = productPowerCode F I μ S c f)
  have he : (fun C f : V ↦ C = productPowerCode F I μ S c f) =
      (fun C f : V ↦ ∀ p : V, p ∈ C ↔ p ∈ (I ×ˢ S) ∧
        kpair.π₂ p = (c ‘ (injectionCandidates S ((F ‘ (kpair.π₁ p)) ^ μ))) ‘
          (productPowerCoordinate F μ f (kpair.π₁ p))) := by
    funext C f
    apply propext
    simp only [productPowerCode, mem_ext_iff, mem_sep_iff]
  rw [he]
  definability

@[simp] lemma kpair_mem_productPowerCode {F I μ S c f i y : V} :
    ⟨i, y⟩ₖ ∈ productPowerCode F I μ S c f ↔ i ∈ I ∧ y ∈ S ∧
      y = (c ‘ (injectionCandidates S ((F ‘ i) ^ μ))) ‘ (productPowerCoordinate F μ f i) := by
  simp [productPowerCode, and_assoc]

variable [V ⊧ₘ* 𝗭𝗙]

/-- Powering an indexed product can be bounded coordinatewise. AC chooses
one injection for each coordinate power; no cardinality of the product is assumed. -/
theorem HasChoice.indexedProduct_power_cardLE (hAC : HasChoice V) {F I μ S : V}
    (hBound : ∀ i ∈ I, (F ‘ i) ^ μ ≤# S) :
    (indexedProduct F I) ^ μ ≤# S ^ I := by
  let H := repl I (fun i Y ↦ Y = (F ‘ i) ^ μ) (by definability)
    (fun i ↦ ⟨(F ‘ i) ^ μ, rfl, fun _ h ↦ h⟩)
  have hH : ∀ Y, Y ∈ H ↔ ∃ i ∈ I, Y = (F ‘ i) ^ μ := by intro Y; simp [H, mem_repl_iff]
  obtain ⟨c, hc⟩ := hAC.exists_uniform_injections (H := H) (K := S) (by
    intro Y hY
    obtain ⟨i, hi, rfl⟩ := (hH Y).mp hY
    exact hBound i hi)
  have he : ∀ i ∈ I, c ‘ (injectionCandidates S ((F ‘ i) ^ μ)) ∈ S ^ ((F ‘ i) ^ μ) ∧
      Injective (c ‘ (injectionCandidates S ((F ‘ i) ^ μ))) := by
    intro i hi
    exact hc _ ((hH _).mpr ⟨i, hi, rfl⟩)
  have hCode : ∀ f ∈ (indexedProduct F I) ^ μ, productPowerCode F I μ S c f ∈ S ^ I := by
    intro f hf
    apply mem_function.intro sep_subset
    intro i hi
    have hCoord := productPowerCoordinate_mem hf hi
    have hy := range_subset_of_mem_function (he i hi).1 _ (value_mem_range (he i hi).1 hCoord)
    refine ⟨_, kpair_mem_productPowerCode.mpr ⟨hi, hy, rfl⟩, ?_⟩
    intro y hy
    exact (kpair_mem_productPowerCode.mp hy).2.2
  obtain ⟨C, hC, hGraph⟩ := graph_exists_mem_function_of_definableFunction
    ((indexedProduct F I) ^ μ) (S ^ I) (productPowerCode F I μ S c) (by infer_instance) hCode
  refine ⟨C, hC, ?_⟩
  intro f g p hfp hgp
  have hf := (mem_of_mem_functions hC hfp).1
  have hg := (mem_of_mem_functions hC hgp).1
  have hEq := ((hGraph f hf p).mp hfp).symm.trans ((hGraph g hg p).mp hgp)
  have hCoordEq : ∀ i ∈ I, productPowerCoordinate F μ f i = productPowerCoordinate F μ g i := by
    intro i hi
    obtain ⟨y, _, hiy⟩ := exists_of_mem_function (hCode f hf) i hi
    have hiyg : ⟨i, y⟩ₖ ∈ productPowerCode F I μ S c g := hEq ▸ hiy
    have hvf := (kpair_mem_productPowerCode.mp hiy).2.2
    have hvg := (kpair_mem_productPowerCode.mp hiyg).2.2
    have hpf : ⟨productPowerCoordinate F μ f i, y⟩ₖ ∈ c ‘ (injectionCandidates S ((F ‘ i) ^ μ)) := by
      obtain ⟨z, _, hz⟩ := exists_of_mem_function (he i hi).1 _ (productPowerCoordinate_mem hf hi)
      rw [value_eq_of_kpair_mem (he i hi).1 hz] at hvf
      exact hvf.symm ▸ hz
    have hpg : ⟨productPowerCoordinate F μ g i, y⟩ₖ ∈ c ‘ (injectionCandidates S ((F ‘ i) ^ μ)) := by
      obtain ⟨z, _, hz⟩ := exists_of_mem_function (he i hi).1 _ (productPowerCoordinate_mem hg hi)
      rw [value_eq_of_kpair_mem (he i hi).1 hz] at hvg
      exact hvg.symm ▸ hz
    exact (he i hi).2 _ _ _ hpf hpg
  apply function_ext hf hg
  intro a ha u hu hau
  obtain ⟨v, hv, hav⟩ := exists_of_mem_function hg a ha
  have huP := mem_indexedProduct.mp hu
  have hvP := mem_indexedProduct.mp hv
  have huv : u = v := by
    apply function_ext huP.1 hvP.1
    intro i hi x _hx hix
    have hxf : ⟨a, x⟩ₖ ∈ productPowerCoordinate F μ f i := by
      apply kpair_mem_productPowerCoordinate.mpr
      rw [value_eq_of_kpair_mem hf hau, value_eq_of_kpair_mem huP.1 hix]
      exact ⟨ha, by simpa [value_eq_of_kpair_mem huP.1 hix] using huP.2 i hi, rfl⟩
    have hxg := (kpair_mem_productPowerCoordinate.mp (hCoordEq i hi ▸ hxf)).2.2
    rw [value_eq_of_kpair_mem hg hav] at hxg
    obtain ⟨y, _, hiy⟩ := exists_of_mem_function hvP.1 i hi
    rw [value_eq_of_kpair_mem hvP.1 hiy] at hxg
    exact hxg.symm ▸ hiy
  exact huv.symm ▸ hav

end LO.FirstOrder.SetTheory
