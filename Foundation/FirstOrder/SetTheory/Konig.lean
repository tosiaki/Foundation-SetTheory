module

public import Foundation.FirstOrder.SetTheory.CardinalProduct

@[expose] public section

namespace LO.FirstOrder.SetTheory

/-!
# König's inequality in ZF

For cardinal-valued families `A, B` on any common set of indices, with
`A(i) < B(i)`, the tagged sum of `A` is strictly smaller than the product
of `B`. No well-ordering of the index, infinitude, monotonicity, or AC is
assumed. The diagonal chooses the least omitted ordinal in each factor.
The cardinal-representative corollary explicitly assumes AC.
-/

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- Encode one tagged summand element; the smaller cardinal itself is the
default value at every other coordinate and belongs to the larger factor. -/
noncomputable def konigSpike (A B I p : V) : V :=
  {q ∈ I ×ˢ indexedCardinalSup B ;
    (kpair.π₁ q = kpair.π₁ p ∧ kpair.π₂ q = kpair.π₂ p) ∨
    (kpair.π₁ q ≠ kpair.π₁ p ∧ kpair.π₂ q = A ‘ (kpair.π₁ q))}

instance konigSpike.definable : ℒₛₑₜ-function₄[V] konigSpike := by
  show ℒₛₑₜ-relation₅[V] (fun S A B I p ↦ S = konigSpike A B I p)
  have hEq : (fun S A B I p : V ↦ S = konigSpike A B I p) =
      (fun S A B I p : V ↦ ∀ q : V, q ∈ S ↔ q ∈ (I ×ˢ indexedCardinalSup B) ∧
        ((kpair.π₁ q = kpair.π₁ p ∧ kpair.π₂ q = kpair.π₂ p) ∨
        (kpair.π₁ q ≠ kpair.π₁ p ∧ kpair.π₂ q = A ‘ (kpair.π₁ q)))) := by
    funext S A B I p
    apply propext
    simp only [konigSpike, mem_ext_iff, mem_sep_iff]
  rw [hEq]
  definability

@[simp] lemma kpair_mem_konigSpike {A B I i x j y : V} :
    ⟨j, y⟩ₖ ∈ konigSpike A B I ⟨i, x⟩ₖ ↔ j ∈ I ∧ y ∈ indexedCardinalSup B ∧
      ((j = i ∧ y = x) ∨ (j ≠ i ∧ y = A ‘ j)) := by
  simp [konigSpike, and_assoc]

lemma konigSpike_mem_product {A B I p : V}
    (hA : IsCardinalFamilyOn A I) (hB : IsCardinalFamilyOn B I)
    (hAB : ∀ i ∈ I, A ‘ i ∈ B ‘ i) (hp : p ∈ indexedDisjointUnion A I) :
    konigSpike A B I p ∈ indexedProduct B I := by
  rcases mem_prod_iff.mp (indexedDisjointUnion_subset_prod A I p hp) with ⟨i, hi, x, _hx, rfl⟩
  have hx := ((mem_indexedDisjointUnion hA.1 hA.2.1).mp hp).2
  have hxB := (hB.2.2 i hi).1.transitive _ (hAB i hi) x hx
  have hFun : konigSpike A B I ⟨i, x⟩ₖ ∈ (indexedCardinalSup B) ^ I := by
    apply mem_function.intro sep_subset
    intro j hj
    by_cases hji : j = i
    · subst j
      refine ⟨x, kpair_mem_konigSpike.mpr ⟨hi, hB.value_subset_sup hi x hxB, Or.inl ⟨rfl, rfl⟩⟩, ?_⟩
      intro y hy
      rcases (kpair_mem_konigSpike.mp hy).2.2 with h | h
      · exact h.2
      · exact (h.1 rfl).elim
    · refine ⟨A ‘ j, kpair_mem_konigSpike.mpr
        ⟨hj, hB.value_subset_sup hj _ (hAB j hj), Or.inr ⟨hji, rfl⟩⟩, ?_⟩
      intro y hy
      rcases (kpair_mem_konigSpike.mp hy).2.2 with h | h
      · exact (hji h.1).elim
      · exact h.2
  refine mem_indexedProduct.mpr ⟨hFun, ?_⟩
  intro j hj
  rcases exists_of_mem_function hFun j hj with ⟨y, _hy, hjy⟩
  rw [value_eq_of_kpair_mem hFun hjy]
  rcases (kpair_mem_konigSpike.mp hjy).2.2 with ⟨rfl, rfl⟩ | ⟨_hji, rfl⟩
  · exact hxB
  · exact hAB j hj

/-- The non-strict comparison is also explicit and choice-free. Zero
summands and the empty index need no special treatment. -/
lemma indexedDisjointUnion_cardLE_indexedProduct {A B I : V}
    (hA : IsCardinalFamilyOn A I) (hB : IsCardinalFamilyOn B I)
    (hAB : ∀ i ∈ I, A ‘ i ∈ B ‘ i) :
    indexedDisjointUnion A I ≤# indexedProduct B I := by
  rcases graph_exists_mem_function_of_definableFunction (indexedDisjointUnion A I) (indexedProduct B I)
    (konigSpike A B I) (by apply Language.DefinableFunction₄.comp <;> infer_instance)
    (fun _ hp ↦ konigSpike_mem_product hA hB hAB hp) with ⟨e, he, hGraph⟩
  refine ⟨e, he, ?_⟩
  intro p q f hpf hqf
  have hp := (mem_of_mem_functions he hpf).1
  have hq := (mem_of_mem_functions he hqf).1
  have hEq := ((hGraph p hp f).mp hpf).symm.trans ((hGraph q hq f).mp hqf)
  rcases mem_prod_iff.mp (indexedDisjointUnion_subset_prod A I p hp) with ⟨i, hi, x, _hx, rfl⟩
  rcases mem_prod_iff.mp (indexedDisjointUnion_subset_prod A I q hq) with ⟨j, _hj, y, _hy, rfl⟩
  have hx := ((mem_indexedDisjointUnion hA.1 hA.2.1).mp hp).2
  have hxB := (hB.2.2 i hi).1.transitive _ (hAB i hi) x hx
  have hxCode : ⟨i, x⟩ₖ ∈ konigSpike A B I ⟨i, x⟩ₖ :=
    kpair_mem_konigSpike.mpr ⟨hi, hB.value_subset_sup hi x hxB, Or.inl ⟨rfl, rfl⟩⟩
  rcases (kpair_mem_konigSpike.mp (hEq ▸ hxCode)).2.2 with ⟨hij, hxy⟩ | ⟨_hij, hxEq⟩
  · simp [hij, hxy]
  · exact (mem_irrefl (A ‘ i) (hxEq ▸ hx)).elim

/-- Projection to coordinate `i` of the image of the `i`-th summand. -/
noncomputable def konigRowProjection (A B e i : V) : V :=
  {p ∈ (A ‘ i) ×ˢ (B ‘ i) ; kpair.π₂ p = (e ‘ ⟨i, kpair.π₁ p⟩ₖ) ‘ i}

instance konigRowProjection.definable : ℒₛₑₜ-function₄[V] konigRowProjection := by
  show ℒₛₑₜ-relation₅[V] (fun R A B e i ↦ R = konigRowProjection A B e i)
  have hEq : (fun R A B e i : V ↦ R = konigRowProjection A B e i) =
      (fun R A B e i : V ↦ ∀ p : V, p ∈ R ↔ p ∈ ((A ‘ i) ×ˢ (B ‘ i)) ∧
        kpair.π₂ p = (e ‘ ⟨i, kpair.π₁ p⟩ₖ) ‘ i) := by
    funext R A B e i
    apply propext
    simp only [konigRowProjection, mem_ext_iff, mem_sep_iff]
  rw [hEq]
  definability

@[simp] lemma kpair_mem_konigRowProjection {A B e i x y : V} :
    ⟨x, y⟩ₖ ∈ konigRowProjection A B e i ↔
      x ∈ A ‘ i ∧ y ∈ B ‘ i ∧ y = (e ‘ ⟨i, x⟩ₖ) ‘ i := by
  simp [konigRowProjection, and_assoc]

lemma konigRowProjection_mem_function {A B I e i : V}
    (hA : IsCardinalFamilyOn A I) (he : e ∈ (indexedProduct B I) ^ (indexedDisjointUnion A I))
    (hi : i ∈ I) : konigRowProjection A B e i ∈ (B ‘ i) ^ (A ‘ i) := by
  apply mem_function.intro sep_subset
  intro x hx
  have hp := (mem_indexedDisjointUnion hA.1 hA.2.1).mpr ⟨hi, hx⟩
  have hVal := range_subset_of_mem_function he _ (value_mem_range he hp)
  have hy := (mem_indexedProduct.mp hVal).2 i hi
  refine ⟨(e ‘ ⟨i, x⟩ₖ) ‘ i, kpair_mem_konigRowProjection.mpr ⟨hx, hy, rfl⟩, ?_⟩
  intro y hy
  exact (kpair_mem_konigRowProjection.mp hy).2.2

/-- The least ordinal omitted by the row projection. Its specification
below proves that the difference is nonempty before using the intersection. -/
noncomputable def konigDiagonalValue (A B e i : V) : V :=
  ⋂ˢ ((B ‘ i) \ range (konigRowProjection A B e i))

instance konigDiagonalValue.definable : ℒₛₑₜ-function₄[V] konigDiagonalValue := by
  unfold konigDiagonalValue
  apply Language.DefinableFunction₁.comp
  apply Language.DefinableFunction₂.comp
  · definability
  · apply Language.DefinableFunction₁.comp
    exact konigRowProjection.definable

lemma konigDiagonalValue_spec {A B I e i : V}
    (hA : IsCardinalFamilyOn A I) (hB : IsCardinalFamilyOn B I)
    (hAB : ∀ i ∈ I, A ‘ i ∈ B ‘ i)
    (he : e ∈ (indexedProduct B I) ^ (indexedDisjointUnion A I)) (hi : i ∈ I) :
    konigDiagonalValue A B e i ∈ B ‘ i ∧
      konigDiagonalValue A B e i ∉ range (konigRowProjection A B e i) := by
  have hRow := konigRowProjection_mem_function hA he hi
  have hNe : IsNonempty ((B ‘ i) \ range (konigRowProjection A B e i)) := by
    by_contra hNo
    have hOnto : range (konigRowProjection A B e i) = B ‘ i := by
      apply subset_antisymm (range_subset_of_mem_function hRow)
      intro y hy
      by_contra hyNo
      exact hNo ⟨y, mem_sdiff_iff.mpr ⟨hy, hyNo⟩⟩
    rcases isWellOrderable_of_cardLE_ordinal (hA.2.2 i hi).1 (CardLE.refl (A ‘ i)) with ⟨R, hR⟩
    have hBA := hR.cardLE_of_surjective hRow hOnto
    exact (hB.2.2 i hi).2 (A ‘ i) (hAB i hi)
      ⟨cardLE_of_subset ((hB.2.2 i hi).1.transitive _ (hAB i hi)), hBA⟩
  letI := hNe
  exact mem_sdiff_iff.mp (IsOrdinal.sInter_mem (fun x hx ↦
    (hB.2.2 i hi).1.of_mem (mem_sdiff_iff.mp hx).1))

/-- A diagonal point outside the entire image of any map from the tagged
sum to the product. The row images are precisely the small indexed pieces
whose union could otherwise cover the product. -/
theorem konig_diagonal_outside_range {A B I e : V}
    (hA : IsCardinalFamilyOn A I) (hB : IsCardinalFamilyOn B I)
    (hAB : ∀ i ∈ I, A ‘ i ∈ B ‘ i)
    (he : e ∈ (indexedProduct B I) ^ (indexedDisjointUnion A I)) :
    ∃ g ∈ indexedProduct B I, g ∉ range e := by
  have hVal := fun i hi ↦ konigDiagonalValue_spec hA hB hAB he (i := i) hi
  rcases graph_exists_mem_function_of_definableFunction I (indexedCardinalSup B)
    (konigDiagonalValue A B e) (by apply Language.DefinableFunction₄.comp <;> infer_instance)
    (fun i hi ↦ hB.value_subset_sup hi _ (hVal i hi).1) with ⟨g, hg, hGraph⟩
  have hValue : ∀ i ∈ I, g ‘ i = konigDiagonalValue A B e i := by
    intro i hi
    exact value_eq_of_kpair_mem hg ((hGraph i hi _).mpr rfl)
  have hgP : g ∈ indexedProduct B I := mem_indexedProduct.mpr
    ⟨hg, fun i hi ↦ (hValue i hi).symm ▸ (hVal i hi).1⟩
  refine ⟨g, hgP, ?_⟩
  intro hgR
  rcases mem_range_iff.mp hgR with ⟨p, hpg⟩
  have hp := (mem_of_mem_functions he hpg).1
  rcases mem_prod_iff.mp (indexedDisjointUnion_subset_prod A I p hp) with ⟨i, hi, x, _hx, rfl⟩
  have hx := ((mem_indexedDisjointUnion hA.1 hA.2.1).mp hp).2
  have hRowPair : ⟨x, g ‘ i⟩ₖ ∈ konigRowProjection A B e i :=
    kpair_mem_konigRowProjection.mpr ⟨hx, (mem_indexedProduct.mp hgP).2 i hi,
      by rw [value_eq_of_kpair_mem he hpg]⟩
  exact (hVal i hi).2 (hValue i hi ▸ mem_range_of_kpair_mem hRowPair)

lemma konig_not_surjective {A B I e : V}
    (hA : IsCardinalFamilyOn A I) (hB : IsCardinalFamilyOn B I)
    (hAB : ∀ i ∈ I, A ‘ i ∈ B ‘ i)
    (he : e ∈ (indexedProduct B I) ^ (indexedDisjointUnion A I)) :
    range e ≠ indexedProduct B I := by
  rcases konig_diagonal_outside_range hA hB hAB he with ⟨g, hg, hgNo⟩
  intro hEq
  exact hgNo (hEq.symm ▸ hg)

section ZF
variable [V ⊧ₘ* 𝗭𝗙]

/-- König's inequality in membership form for the cardinal factors. -/
theorem konig_inequality_of_mem {A B I : V}
    (hA : IsCardinalFamilyOn A I) (hB : IsCardinalFamilyOn B I)
    (hAB : ∀ i ∈ I, A ‘ i ∈ B ‘ i) :
    indexedDisjointUnion A I <# indexedProduct B I := by
  have hLE := indexedDisjointUnion_cardLE_indexedProduct hA hB hAB
  refine ⟨hLE, ?_⟩
  intro hBack
  rcases (show indexedDisjointUnion A I ≋ indexedProduct B I from ⟨hLE, hBack⟩).exists_bijective with ⟨e, he⟩
  exact konig_not_surjective hA hB hAB he.1 he.range_eq

lemma cardLT_iff_mem_of_isCardinal {κ μ : V} (hκ : IsCardinal κ) (hμ : IsCardinal μ) :
    κ <# μ ↔ κ ∈ μ := by
  constructor
  · intro h
    have hSub := (cardLE_iff_subset_of_isCardinal hκ hμ).mp h.1
    letI : IsOrdinal κ := hκ.1
    letI : IsOrdinal μ := hμ.1
    rcases IsOrdinal.subset_iff.mp hSub with hEq | hMem
    · exact (h.2 (hEq ▸ CardLE.refl κ)).elim
    · exact hMem
  · intro hMem
    have hSub := cardLE_of_subset (hμ.1.transitive _ hMem)
    exact ⟨hSub, fun hBack ↦ hμ.2 κ hMem ⟨hSub, hBack⟩⟩

/-- No AC and no restriction on the common index are needed for cardinal
factors: strict pairwise inequalities imply a strict sum/product inequality. -/
theorem konig_inequality {A B I : V}
    (hA : IsCardinalFamilyOn A I) (hB : IsCardinalFamilyOn B I)
    (hStrict : ∀ i ∈ I, A ‘ i <# B ‘ i) :
    indexedDisjointUnion A I <# indexedProduct B I :=
  konig_inequality_of_mem hA hB
    (fun i hi ↦ (cardLT_iff_mem_of_isCardinal (hA.2.2 i hi) (hB.2.2 i hi)).mp (hStrict i hi))

/-- AC turns the underlying sets into their cardinal representatives, also
when the arbitrary index itself was not supplied with a well-ordering. -/
theorem HasChoice.indexedCardinalSum_cardLT_product (hAC : HasChoice V) {A B I : V}
    (hA : IsCardinalFamilyOn A I) (hB : IsCardinalFamilyOn B I)
    (hStrict : ∀ i ∈ I, A ‘ i <# B ‘ i) :
    indexedCardinalSum A I <# indexedCardinalProduct B I := by
  have h := konig_inequality hA hB hStrict
  have hD := hAC.card_spec (indexedDisjointUnion A I)
  have hP := hAC.card_spec (indexedProduct B I)
  exact ⟨hD.2.le.trans (h.1.trans hP.2.ge),
    fun hBack ↦ h.2 (hP.2.ge.trans (hBack.trans hD.2.le))⟩

section ZFC
variable [V ⊧ₘ* 𝗔𝗖]

theorem indexedCardinalSum_cardLT_product_of_choice {A B I : V}
    (hA : IsCardinalFamilyOn A I) (hB : IsCardinalFamilyOn B I)
    (hStrict : ∀ i ∈ I, A ‘ i <# B ‘ i) :
    indexedCardinalSum A I <# indexedCardinalProduct B I :=
  (models_AC_iff.mp inferInstance).indexedCardinalSum_cardLT_product hA hB hStrict

end ZFC
end ZF
end LO.FirstOrder.SetTheory
