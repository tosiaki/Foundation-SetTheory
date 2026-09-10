module

public import Foundation.FirstOrder.SetTheory.CardinalPowerBelow

@[expose] public section

namespace LO.FirstOrder.SetTheory

/-!
# Indexed products

The product is a set of internal choice functions. For a nondecreasing family
of nonzero cardinals on an infinite cardinal index, its equinumerosity with
`sup ^ index` is proved in ZF. A bijection of the index square with the index
provides cofinal rows; a value is encoded in a row by using that value wherever
it belongs to the corresponding factor, and zero elsewhere. No simultaneous
selection of injections into the row products is necessary.

As with `card`, the cardinal representative needs a well-orderability witness.
The final cardinal-valued equality explicitly assumes AC.
-/

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

noncomputable def indexedProduct (F I : V) : V :=
  {f ∈ (indexedCardinalSup F) ^ I ; ∀ i ∈ I, f ‘ i ∈ F ‘ i}

instance indexedProduct.definable : ℒₛₑₜ-function₂[V] indexedProduct := by
  show ℒₛₑₜ-relation₃[V] (fun P F I ↦ P = indexedProduct F I)
  have hEq : (fun P F I : V ↦ P = indexedProduct F I) =
      (fun P F I ↦ ∀ f, f ∈ P ↔ f ∈ (indexedCardinalSup F) ^ I ∧ ∀ i ∈ I, f ‘ i ∈ F ‘ i) := by
    funext P F I
    apply propext
    simp only [indexedProduct, mem_ext_iff, mem_sep_iff]
  rw [hEq]
  definability

@[simp] lemma mem_indexedProduct {F I f : V} :
    f ∈ indexedProduct F I ↔ f ∈ (indexedCardinalSup F) ^ I ∧ ∀ i ∈ I, f ‘ i ∈ F ‘ i := by
  simp [indexedProduct]

lemma indexedProduct_subset_power (F I : V) :
    indexedProduct F I ⊆ (indexedCardinalSup F) ^ I := sep_subset

lemma indexedProduct_cardLE_power (F I : V) :
    indexedProduct F I ≤# (indexedCardinalSup F) ^ I :=
  cardLE_of_subset (indexedProduct_subset_power F I)

noncomputable def indexedCardinalProduct (F I : V) : V := card (indexedProduct F I)

instance indexedCardinalProduct.definable : ℒₛₑₜ-function₂[V] indexedCardinalProduct := by
  unfold indexedCardinalProduct
  definability

lemma indexedCardinalProduct_spec {F I : V}
    (h : ∃ κ, IsCardinal κ ∧ κ ≋ indexedProduct F I) :
    IsCardinal (indexedCardinalProduct F I) ∧ indexedCardinalProduct F I ≋ indexedProduct F I :=
  card_spec h

/-- Inclusion is the order on ordinal indices and cardinal values. -/
def IsNondecreasingFamilyOn (F I : V) : Prop :=
  ∀ i ∈ I, ∀ j ∈ I, i ⊆ j → F ‘ i ⊆ F ‘ j

instance IsNondecreasingFamilyOn.definable : ℒₛₑₜ-relation[V] IsNondecreasingFamilyOn := by
  unfold IsNondecreasingFamilyOn
  definability

lemma indexedProduct_eq_power_of_constant {F I A : V}
    (hF : IsFunction F) (hDom : domain F = I) (hConst : ∀ i ∈ I, F ‘ i = A) :
    indexedProduct F I = A ^ I := by
  ext f
  constructor
  · intro hf
    have h := mem_indexedProduct.mp hf
    apply mem_function.intro
    · intro p hp
      rcases mem_prod_iff.mp (subset_prod_of_mem_function h.1 p hp) with ⟨i, hi, x, _hx, rfl⟩
      have hx := h.2 i hi
      rw [value_eq_of_kpair_mem h.1 hp, hConst i hi] at hx
      exact kpair_mem_iff.mpr ⟨hi, hx⟩
    · exact exists_unique_of_mem_function h.1
  · intro hf
    have hValues : ∀ i ∈ I, f ‘ i ∈ F ‘ i := by
      intro i hi
      rw [hConst i hi]
      exact range_subset_of_mem_function hf _ (value_mem_range hf hi)
    refine mem_indexedProduct.mpr ⟨?_, hValues⟩
    apply mem_function.intro
    · intro p hp
      rcases mem_prod_iff.mp (subset_prod_of_mem_function hf p hp) with ⟨i, hi, x, _hx, rfl⟩
      have hx := hValues i hi
      rw [value_eq_of_kpair_mem hf hp] at hx
      exact kpair_mem_iff.mpr ⟨hi, mem_sUnion_iff.mpr
        ⟨F ‘ i, family_value_mem_range hF hDom hi, hx⟩⟩
    · exact exists_unique_of_mem_function hf

@[simp] lemma indexedProduct_empty (F : V) : indexedProduct F ∅ = {∅} := by
  ext f
  simp [mem_indexedProduct, mem_function_iff, subset_empty_iff_eq_empty]

lemma indexedProduct_eq_empty_of_empty_factor {F I i : V} (hi : i ∈ I) (hEmpty : F ‘ i = ∅) :
    indexedProduct F I = ∅ := by
  ext f
  simp only [not_mem_empty, iff_false]
  intro hf
  have h := (mem_indexedProduct.mp hf).2 i hi
  rw [hEmpty] at h
  exact not_mem_empty h

/-- Canonical padding, available whenever every factor contains zero. -/
noncomputable def productClamp (A x : V) : V := by
  classical
  exact if x ∈ A then x else 0

instance productClamp.definable : ℒₛₑₜ-function₂[V] productClamp := by
  classical
  show ℒₛₑₜ-relation₃[V] (fun y A x ↦ y = productClamp A x)
  have hEq : (fun y A x : V ↦ y = productClamp A x) =
      (fun y A x ↦ (x ∈ A ∧ y = x) ∨ (x ∉ A ∧ y = 0)) := by
    funext y A x
    apply propext
    dsimp [productClamp]
    split <;> simp_all
  rw [hEq]
  definability

lemma productClamp_mem {A x : V} (hZero : (0 : V) ∈ A) : productClamp A x ∈ A := by
  classical
  unfold productClamp
  split <;> assumption

@[simp] lemma productClamp_of_mem {A x : V} (hx : x ∈ A) : productClamp A x = x := by
  simp [productClamp, hx]

noncomputable def indexedProductCode (F I b g : V) : V :=
  {p ∈ I ×ˢ indexedCardinalSup F ;
    kpair.π₂ p = productClamp (F ‘ (kpair.π₁ p)) (g ‘ (kpair.π₁ ((inverse b) ‘ (kpair.π₁ p))))}

instance indexedProductCode.definable : ℒₛₑₜ-function₄[V] indexedProductCode := by
  show ℒₛₑₜ-relation₅[V] (fun C F I b g ↦ C = indexedProductCode F I b g)
  have hEq : (fun C F I b g : V ↦ C = indexedProductCode F I b g) =
      (fun C F I b g : V ↦ ∀ p : V, p ∈ C ↔ p ∈ (I ×ˢ indexedCardinalSup F) ∧
        kpair.π₂ p = productClamp (F ‘ (kpair.π₁ p)) (g ‘ (kpair.π₁ ((inverse b) ‘ (kpair.π₁ p))))) := by
    funext C F I b g
    apply propext
    simp only [indexedProductCode, mem_ext_iff, mem_sep_iff]
  rw [hEq]
  definability

@[simp] lemma kpair_mem_indexedProductCode {F I b g i x : V} :
    ⟨i, x⟩ₖ ∈ indexedProductCode F I b g ↔ i ∈ I ∧ x ∈ indexedCardinalSup F ∧
      x = productClamp (F ‘ i) (g ‘ (kpair.π₁ ((inverse b) ‘ i))) := by
  simp [indexedProductCode, and_assoc]

lemma indexedProductCode_mem {F I b g : V} (hF : IsCardinalFamilyOn F I)
    (hZero : ∀ i ∈ I, (0 : V) ∈ F ‘ i) : indexedProductCode F I b g ∈ indexedProduct F I := by
  have hValues : ∀ i ∈ I,
      productClamp (F ‘ i) (g ‘ (kpair.π₁ ((inverse b) ‘ i))) ∈ F ‘ i :=
    fun i hi ↦ productClamp_mem (hZero i hi)
  have hf : indexedProductCode F I b g ∈ (indexedCardinalSup F) ^ I := by
    apply mem_function.intro sep_subset
    intro i hi
    refine ⟨productClamp (F ‘ i) (g ‘ (kpair.π₁ ((inverse b) ‘ i))),
      kpair_mem_indexedProductCode.mpr ⟨hi, hF.value_subset_sup hi _ (hValues i hi), rfl⟩, ?_⟩
    intro y hy
    exact (kpair_mem_indexedProductCode.mp hy).2.2
  refine mem_indexedProduct.mpr ⟨hf, ?_⟩
  intro i hi
  rcases exists_of_mem_function hf i hi with ⟨x, _hx, hix⟩
  rw [value_eq_of_kpair_mem hf hix, (kpair_mem_indexedProductCode.mp hix).2.2]
  exact hValues i hi

lemma IsCardinalFamilyOn.product_isNonempty {F I : V} (hF : IsCardinalFamilyOn F I)
    (hNe : ∀ i ∈ I, IsNonempty (F ‘ i)) : IsNonempty (indexedProduct F I) := by
  refine ⟨indexedProductCode F I ∅ ∅, indexedProductCode_mem hF ?_⟩
  intro i hi
  letI : IsOrdinal (F ‘ i) := (hF.2.2 i hi).1
  exact IsOrdinal.empty_mem_iff_nonempty.mpr (hNe i hi)

section ZF
variable [V ⊧ₘ* 𝗭𝗙]

omit [V ⊧ₘ* 𝗭𝗙] in
/-- Every row of an injective pairing on a cardinal index is cofinal.
Otherwise that row would inject the entire cardinal into a smaller ordinal. -/
lemma cardinal_pairing_row_cofinal {I b i a : V} (hI : IsCardinal I)
    (hb : b ∈ I ^ (I ×ˢ I)) (hInj : Injective b) (hi : i ∈ I) (ha : a ∈ I) :
    ∃ j ∈ I, a ⊆ b ‘ ⟨i, j⟩ₖ := by
  by_contra hNo
  have hSmall : ∀ j ∈ I, b ‘ ⟨i, j⟩ₖ ∈ a := by
    intro j hj
    have hp := kpair_mem_iff.mpr ⟨hi, hj⟩
    have hv := range_subset_of_mem_function hb _ (value_mem_range hb hp)
    letI : IsOrdinal a := hI.1.of_mem ha
    letI : IsOrdinal (b ‘ ⟨i, j⟩ₖ) := hI.1.of_mem hv
    rcases IsOrdinal.mem_trichotomy (α := a) (β := b ‘ ⟨i, j⟩ₖ) with hlt | heq | hgt
    · exact (hNo ⟨j, hj, (hI.1.of_mem hv).transitive _ hlt⟩).elim
    · exact (hNo ⟨j, hj, heq ▸ subset_refl a⟩).elim
    · exact hgt
  rcases graph_exists_mem_function_of_definableFunction I a (fun j ↦ b ‘ ⟨i, j⟩ₖ)
    (by definability) hSmall with ⟨e, he, hGraph⟩
  have hIa : I ≤# a := by
    refine ⟨e, he, ?_⟩
    intro j k x hjx hkx
    have hj := (mem_of_mem_functions he hjx).1
    have hk := (mem_of_mem_functions he hkx).1
    have hEq := ((hGraph j hj x).mp hjx).symm.trans ((hGraph k hk x).mp hkx)
    rcases exists_of_mem_function hb ⟨i, j⟩ₖ (kpair_mem_iff.mpr ⟨hi, hj⟩) with ⟨y, _hy, hjy⟩
    rcases exists_of_mem_function hb ⟨i, k⟩ₖ (kpair_mem_iff.mpr ⟨hi, hk⟩) with ⟨z, _hz, hkz⟩
    have hyz : y = z := (value_eq_of_kpair_mem hb hjy).symm.trans
      (hEq.trans (value_eq_of_kpair_mem hb hkz))
    exact (kpair_inj (hInj _ _ y hjy (hyz.symm ▸ hkz))).2
  exact hI.2 a ha ⟨cardLE_of_subset (hI.1.transitive _ ha), hIa⟩

omit [V ⊧ₘ* 𝗭𝗙] in
/-- Two values below the family supremum occur together in a sufficiently
large factor along any cofinal row. -/
lemma IsCardinalFamilyOn.exists_row_factor_containing {F I b i x y : V}
    (hF : IsCardinalFamilyOn F I) (hMono : IsNondecreasingFamilyOn F I) (hI : IsCardinal I)
    (hb : b ∈ I ^ (I ×ˢ I)) (hInj : Injective b) (hi : i ∈ I)
    (hx : x ∈ indexedCardinalSup F) (hy : y ∈ indexedCardinalSup F) :
    ∃ j ∈ I, x ∈ F ‘ (b ‘ ⟨i, j⟩ₖ) ∧ y ∈ F ‘ (b ‘ ⟨i, j⟩ₖ) := by
  have hSupport : ∀ z ∈ indexedCardinalSup F, ∃ a ∈ I, z ∈ F ‘ a := by
    intro z hz
    rcases mem_sUnion_iff.mp hz with ⟨A, hA, hzA⟩
    rcases mem_range_iff.mp hA with ⟨a, haA⟩
    have ha : a ∈ I := by simpa [hF.2.1] using mem_domain_of_kpair_mem haA
    exact ⟨a, ha, (value_eq_of_kpair_mem (family_mem_function hF.1 hF.2.1) haA).symm ▸ hzA⟩
  rcases hSupport x hx with ⟨a, ha, hxa⟩
  rcases hSupport y hy with ⟨c, hc, hyc⟩
  have hCommon : ∃ d ∈ I, x ∈ F ‘ d ∧ y ∈ F ‘ d := by
    letI : IsOrdinal a := hI.1.of_mem ha
    letI : IsOrdinal c := hI.1.of_mem hc
    rcases IsOrdinal.subset_or_supset (α := a) (β := c) with hac | hca
    · exact ⟨c, hc, hMono a ha c hc hac x hxa, hyc⟩
    · exact ⟨a, ha, hxa, hMono c hc a ha hca y hyc⟩
  rcases hCommon with ⟨d, hd, hxd, hyd⟩
  rcases cardinal_pairing_row_cofinal hI hb hInj hi hd with ⟨j, hj, hdj⟩
  have hp := range_subset_of_mem_function hb _ (value_mem_range hb (kpair_mem_iff.mpr ⟨hi, hj⟩))
  exact ⟨j, hj, hMono d hd _ hp hdj x hxd, hMono d hd _ hp hdj y hyd⟩

omit [V ⊧ₘ* 𝗭𝗙] in
/-- A bijection recovers the original argument after taking its value. -/
lemma Bijective.inverse_value_value {b X Y p : V} (hb : Bijective b X Y) (hp : p ∈ X) :
    (inverse b) ‘ (b ‘ p) = p := by
  rcases exists_of_mem_function hb.1 p hp with ⟨y, _hy, hpy⟩
  rw [value_eq_of_kpair_mem hb.1 hpy]
  exact value_eq_of_kpair_mem hb.symm.1 (kpair_mem_inverse_iff.mpr hpy)

omit [V ⊧ₘ* 𝗭𝗙] in
/-- The clamped row encoding is injective: any two candidate values occur
together in a factor of their row and are therefore distinguished there. -/
lemma indexedProductCode_injective {F I b g h : V}
    (hF : IsCardinalFamilyOn F I) (hMono : IsNondecreasingFamilyOn F I) (hI : IsCardinal I)
    (hb : Bijective b (I ×ˢ I) I)
    (hg : g ∈ (indexedCardinalSup F) ^ I) (hh : h ∈ (indexedCardinalSup F) ^ I)
    (hEq : indexedProductCode F I b g = indexedProductCode F I b h) : g = h := by
  apply function_ext hg hh
  intro i hi x hx hix
  rcases exists_of_mem_function hh i hi with ⟨y, hy, hiy⟩
  rcases hF.exists_row_factor_containing hMono hI hb.1 hb.injective hi hx hy with
    ⟨j, hj, hxF, hyF⟩
  have hp := range_subset_of_mem_function hb.1 _ (value_mem_range hb.1 (kpair_mem_iff.mpr ⟨hi, hj⟩))
  have hInv := hb.inverse_value_value (kpair_mem_iff.mpr ⟨hi, hj⟩)
  have hxCode : ⟨b ‘ ⟨i, j⟩ₖ, x⟩ₖ ∈ indexedProductCode F I b g := by
    apply kpair_mem_indexedProductCode.mpr
    refine ⟨hp, hx, ?_⟩
    rw [hInv, kpair.π₁_kpair, value_eq_of_kpair_mem hg hix, productClamp_of_mem hxF]
  have hxy := (kpair_mem_indexedProductCode.mp (hEq ▸ hxCode)).2.2
  rw [hInv, kpair.π₁_kpair, value_eq_of_kpair_mem hh hiy, productClamp_of_mem hyF] at hxy
  exact hxy.symm ▸ hiy

/-- Product formula as equinumerosity of sets, in ZF without AC. -/
theorem IsCardinalFamilyOn.product_cardEQ_power {F I : V}
    (hF : IsCardinalFamilyOn F I) (hMono : IsNondecreasingFamilyOn F I)
    (hI : IsCardinal I) (hωI : (ω : V) ⊆ I) (hNe : ∀ i ∈ I, IsNonempty (F ‘ i)) :
    indexedProduct F I ≋ (indexedCardinalSup F) ^ I := by
  refine ⟨indexedProduct_cardLE_power F I, ?_⟩
  rcases (prod_cardEQ_self_of_isCardinal_of_ω_subset hI hωI).exists_bijective with ⟨b, hb⟩
  have hZero : ∀ i ∈ I, (0 : V) ∈ F ‘ i := by
    intro i hi
    letI : IsOrdinal (F ‘ i) := (hF.2.2 i hi).1
    exact IsOrdinal.empty_mem_iff_nonempty.mpr (hNe i hi)
  rcases graph_exists_mem_function_of_definableFunction ((indexedCardinalSup F) ^ I)
    (indexedProduct F I) (indexedProductCode F I b) (by
      apply Language.DefinableFunction₄.comp <;> infer_instance)
    (fun _ _ ↦ indexedProductCode_mem hF hZero) with ⟨e, he, hGraph⟩
  refine ⟨e, he, ?_⟩
  intro g h p hgp hhp
  have hg := (mem_of_mem_functions he hgp).1
  have hh := (mem_of_mem_functions he hhp).1
  exact indexedProductCode_injective hF hMono hI hb hg hh
    (((hGraph g hg p).mp hgp).symm.trans ((hGraph h hh p).mp hhp))

lemma HasChoice.indexedCardinalProduct_subset_power_card (hAC : HasChoice V) (F I : V) :
    indexedCardinalProduct F I ⊆ card ((indexedCardinalSup F) ^ I) :=
  hAC.card_mono (indexedProduct_cardLE_power F I)

/-- AC supplies cardinal representatives for the product and the power.
The underlying equinumerosity above does not require it. -/
theorem HasChoice.indexedCardinalProduct_eq_power_card (hAC : HasChoice V) {F I : V}
    (hF : IsCardinalFamilyOn F I) (hMono : IsNondecreasingFamilyOn F I)
    (hI : IsCardinal I) (hωI : (ω : V) ⊆ I) (hNe : ∀ i ∈ I, IsNonempty (F ‘ i)) :
    indexedCardinalProduct F I = card ((indexedCardinalSup F) ^ I) := by
  have hEq := hF.product_cardEQ_power hMono hI hωI hNe
  exact subset_antisymm (hAC.card_mono hEq.le) (hAC.card_mono hEq.ge)

section ZFC
variable [V ⊧ₘ* 𝗔𝗖]

theorem indexedCardinalProduct_eq_power_card_of_choice {F I : V}
    (hF : IsCardinalFamilyOn F I) (hMono : IsNondecreasingFamilyOn F I)
    (hI : IsCardinal I) (hωI : (ω : V) ⊆ I) (hNe : ∀ i ∈ I, IsNonempty (F ‘ i)) :
    indexedCardinalProduct F I = card ((indexedCardinalSup F) ^ I) :=
  (models_AC_iff.mp inferInstance).indexedCardinalProduct_eq_power_card hF hMono hI hωI hNe

end ZFC
end ZF
end LO.FirstOrder.SetTheory
