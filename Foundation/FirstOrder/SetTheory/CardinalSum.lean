module

public import Foundation.FirstOrder.SetTheory.WellOrdering

@[expose] public section

namespace LO.FirstOrder.SetTheory

/-!
# Indexed cardinal sums in ZF

The disjoint union consists of tagged pairs `⟨i, x⟩`, with `x ∈ F(i)`.
Its cardinal representative is the indexed cardinal sum. As with `card`,
the specification of that representative requires a well-orderability witness;
no arbitrary set or disjoint union is silently assumed well-orderable in ZF.

For a cardinal-valued family on an infinite cardinal index, nonempty values
give the formula `sum = index * sup`. Zero is a canonical point of every
nonempty cardinal, so this theorem uses no axiom of choice.
-/

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

noncomputable def indexedDisjointUnion (F I : V) : V :=
  {p ∈ I ×ˢ (⋃ˢ range F) ; kpair.π₂ p ∈ F ‘ (kpair.π₁ p)}

def indexedDisjointUnion.dfn : Semisentence ℒₛₑₜ 3 := f“D F I.
  ∀ p, p ∈ D ↔ p ∈ !prod.dfn I (!sUnion.dfn (!range.dfn F)) ∧
    !kpair.π₂.dfn p ∈ !value.dfn F (!kpair.π₁.dfn p)”

instance indexedDisjointUnion.defined : ℒₛₑₜ-function₂[V] indexedDisjointUnion via indexedDisjointUnion.dfn :=
  ⟨fun v ↦ by
    simp [indexedDisjointUnion.dfn, indexedDisjointUnion]; simp only [mem_ext_iff, mem_sep_iff]⟩
instance indexedDisjointUnion.definable : ℒₛₑₜ-function₂[V] indexedDisjointUnion :=
  indexedDisjointUnion.defined.to_definable

/-- The usual cardinal representative, with the same default convention as
`card`. Use `indexedCardinalSum_spec` to ensure it represents the union. -/
noncomputable def indexedCardinalSum (F I : V) : V := card (indexedDisjointUnion F I)

instance indexedCardinalSum.definable : ℒₛₑₜ-function₂[V] indexedCardinalSum := by
  unfold indexedCardinalSum
  definability

/-- For a family of cardinals this union is their supremum, whether or not
the supremum is attained by any value of the family. -/
noncomputable def indexedCardinalSup (F : V) : V := ⋃ˢ range F

instance indexedCardinalSup.definable : ℒₛₑₜ-function₁[V] indexedCardinalSup := by
  unfold indexedCardinalSup
  definability

def IsCardinalFamilyOn (F I : V) : Prop :=
  IsFunction F ∧ domain F = I ∧ ∀ i ∈ I, IsCardinal (F ‘ i)

instance IsCardinalFamilyOn.definable : ℒₛₑₜ-relation[V] IsCardinalFamilyOn := by
  unfold IsCardinalFamilyOn
  definability

lemma family_mem_function {F I : V} (hF : IsFunction F) (hDom : domain F = I) :
    F ∈ range F ^ I := by
  letI := hF
  simpa [hDom] using IsFunction.mem_function F

lemma family_value_mem_range {F I i : V} (hF : IsFunction F) (hDom : domain F = I)
    (hi : i ∈ I) : F ‘ i ∈ range F := value_mem_range (family_mem_function hF hDom) hi

lemma mem_indexedDisjointUnion {F I i x : V} (hF : IsFunction F) (hDom : domain F = I) :
    ⟨i, x⟩ₖ ∈ indexedDisjointUnion F I ↔ i ∈ I ∧ x ∈ F ‘ i := by
  simp only [indexedDisjointUnion, mem_sep_iff, kpair_mem_iff, kpair.π₁_kpair, kpair.π₂_kpair]
  constructor
  · rintro ⟨⟨hi, _hx⟩, hxF⟩
    exact ⟨hi, hxF⟩
  · rintro ⟨hi, hxF⟩
    exact ⟨⟨hi, mem_sUnion_iff.mpr ⟨F ‘ i, family_value_mem_range hF hDom hi, hxF⟩⟩, hxF⟩

lemma indexedDisjointUnion_subset_prod (F I : V) :
    indexedDisjointUnion F I ⊆ I ×ˢ indexedCardinalSup F := sep_subset

lemma indexedDisjointUnion_mono {F G I : V}
    (hF : IsFunction F) (hFd : domain F = I) (hG : IsFunction G) (hGd : domain G = I)
    (hSub : ∀ i ∈ I, F ‘ i ⊆ G ‘ i) : indexedDisjointUnion F I ⊆ indexedDisjointUnion G I := by
  intro p hp
  rcases mem_prod_iff.mp (indexedDisjointUnion_subset_prod F I p hp) with ⟨i, hi, x, _hx, rfl⟩
  exact (mem_indexedDisjointUnion hG hGd).mpr
    ⟨hi, hSub i hi x ((mem_indexedDisjointUnion hF hFd).mp hp).2⟩

/-- Summing a constant family gives exactly the Cartesian product. -/
lemma indexedDisjointUnion_eq_prod_of_constant {F I A : V}
    (hF : IsFunction F) (hDom : domain F = I) (hConst : ∀ i ∈ I, F ‘ i = A) :
    indexedDisjointUnion F I = I ×ˢ A := by
  apply subset_antisymm
  · intro p hp
    rcases mem_prod_iff.mp (indexedDisjointUnion_subset_prod F I p hp) with ⟨i, hi, x, _hx, rfl⟩
    exact kpair_mem_iff.mpr ⟨hi, hConst i hi ▸ ((mem_indexedDisjointUnion hF hDom).mp hp).2⟩
  · intro p hp
    rcases mem_prod_iff.mp hp with ⟨i, hi, x, hx, rfl⟩
    exact (mem_indexedDisjointUnion hF hDom).mpr ⟨hi, (hConst i hi).symm ▸ hx⟩

lemma indexedCardinalSum_eq_cardMul_of_constant {F I A : V}
    (hF : IsFunction F) (hDom : domain F = I) (hConst : ∀ i ∈ I, F ‘ i = A) :
    indexedCardinalSum F I = cardMul I A := by
  unfold indexedCardinalSum cardMul
  rw [indexedDisjointUnion_eq_prod_of_constant hF hDom hConst]

/-- Each summand injects into the disjoint union using its fixed tag. -/
lemma summand_cardLE_indexedDisjointUnion {F I i : V}
    (hF : IsFunction F) (hDom : domain F = I) (hi : i ∈ I) :
    F ‘ i ≤# indexedDisjointUnion F I := by
  rcases graph_exists_mem_function_of_definableFunction (F ‘ i) (indexedDisjointUnion F I)
    (fun x ↦ ⟨i, x⟩ₖ) (by definability)
    (fun x hx ↦ (mem_indexedDisjointUnion hF hDom).mpr ⟨hi, hx⟩) with ⟨e, he, hGraph⟩
  refine ⟨e, he, ?_⟩
  intro x y p hxp hyp
  have hx := (mem_of_mem_functions he hxp).1
  have hy := (mem_of_mem_functions he hyp).1
  exact (kpair_inj (((hGraph x hx p).mp hxp).symm.trans ((hGraph y hy p).mp hyp))).2

/-- A common point in every summand gives a canonical injection of indices.
Nonempty cardinals admit the common point zero, without AC. -/
lemma index_cardLE_indexedDisjointUnion {F I a : V}
    (hF : IsFunction F) (hDom : domain F = I) (ha : ∀ i ∈ I, a ∈ F ‘ i) :
    I ≤# indexedDisjointUnion F I := by
  rcases graph_exists_mem_function_of_definableFunction I (indexedDisjointUnion F I)
    (fun i ↦ ⟨i, a⟩ₖ) (by definability)
    (fun i hi ↦ (mem_indexedDisjointUnion hF hDom).mpr ⟨hi, ha i hi⟩) with ⟨e, he, hGraph⟩
  refine ⟨e, he, ?_⟩
  intro i j p hip hjp
  have hi := (mem_of_mem_functions he hip).1
  have hj := (mem_of_mem_functions he hjp).1
  exact (kpair_inj (((hGraph i hi p).mp hip).symm.trans ((hGraph j hj p).mp hjp))).1

section ZF
variable [V ⊧ₘ* 𝗭𝗙]

lemma exists_isCardinal_cardEQ_of_cardLE {X Y : V} (hXY : X ≤# Y)
    (hY : ∃ κ, IsCardinal κ ∧ κ ≋ Y) : ∃ κ, IsCardinal κ ∧ κ ≋ X := by
  rcases hY with ⟨κ, hκ, hκY⟩
  rcases isWellOrderable_of_cardLE_ordinal hκ.1 (hXY.trans hκY.ge) with ⟨R, hR⟩
  exact exists_isCardinal_cardEQ_of_wellOrderOn hR

omit [V ⊧ₘ* 𝗭𝗙] in
lemma indexedCardinalSum_spec {F I : V}
    (h : ∃ κ, IsCardinal κ ∧ κ ≋ indexedDisjointUnion F I) :
    IsCardinal (indexedCardinalSum F I) ∧ indexedCardinalSum F I ≋ indexedDisjointUnion F I :=
  card_spec h

omit [V ⊧ₘ* 𝗭𝗙] in
lemma IsCardinalFamilyOn.range_isCardinal {F I A : V} (hF : IsCardinalFamilyOn F I)
    (hA : A ∈ range F) : IsCardinal A := by
  rcases mem_range_iff.mp hA with ⟨i, hiA⟩
  have hi : i ∈ I := by simpa [hF.2.1] using mem_domain_of_kpair_mem hiA
  rw [← value_eq_of_kpair_mem (family_mem_function hF.1 hF.2.1) hiA]
  exact hF.2.2 i hi

lemma IsCardinalFamilyOn.sup_isCardinal {F I : V} (hF : IsCardinalFamilyOn F I) :
    IsCardinal (indexedCardinalSup F) := isCardinal_sUnion (fun _ hA ↦ hF.range_isCardinal hA)

omit [V ⊧ₘ* 𝗭𝗙] in
lemma IsCardinalFamilyOn.value_subset_sup {F I i : V} (hF : IsCardinalFamilyOn F I)
    (hi : i ∈ I) : F ‘ i ⊆ indexedCardinalSup F :=
  subset_sUnion_of_mem (family_value_mem_range hF.1 hF.2.1 hi)

omit [V ⊧ₘ* 𝗭𝗙] in
/-- The supremum has the expected least-upper-bound property, including
when there is no maximum summand. -/
lemma IsCardinalFamilyOn.sup_subset {F I B : V} (hF : IsCardinalFamilyOn F I)
    (hB : ∀ i ∈ I, F ‘ i ⊆ B) : indexedCardinalSup F ⊆ B := by
  intro x hx
  rcases mem_sUnion_iff.mp hx with ⟨A, hA, hxA⟩
  rcases mem_range_iff.mp hA with ⟨i, hiA⟩
  have hi : i ∈ I := by simpa [hF.2.1] using mem_domain_of_kpair_mem hiA
  exact hB i hi x ((value_eq_of_kpair_mem (family_mem_function hF.1 hF.2.1) hiA).symm ▸ hxA)

/-- The sum of a cardinal-valued family on an ordinal index is genuinely
well-orderable in ZF: it is a subset of a product of ordinals. -/
lemma IsCardinalFamilyOn.sum_spec {F I : V} (hF : IsCardinalFamilyOn F I) (hI : IsOrdinal I) :
    IsCardinal (indexedCardinalSum F I) ∧ indexedCardinalSum F I ≋ indexedDisjointUnion F I :=
  indexedCardinalSum_spec (exists_isCardinal_cardEQ_of_cardLE
    (cardLE_of_subset (indexedDisjointUnion_subset_prod F I))
    (exists_isCardinal_cardEQ_prod_of_isOrdinal hI hF.sup_isCardinal.1))

lemma IsCardinalFamilyOn.sum_cardLE_product {F I : V} (hF : IsCardinalFamilyOn F I)
    (hI : IsOrdinal I) : indexedCardinalSum F I ≤# I ×ˢ indexedCardinalSup F :=
  (hF.sum_spec hI).2.le.trans (cardLE_of_subset (indexedDisjointUnion_subset_prod F I))

lemma IsCardinalFamilyOn.sup_subset_sum {F I : V} (hF : IsCardinalFamilyOn F I)
    (hI : IsOrdinal I) : indexedCardinalSup F ⊆ indexedCardinalSum F I := by
  have hSum := hF.sum_spec hI
  apply hF.sup_subset
  intro i hi
  exact (cardLE_iff_subset_of_isCardinal (hF.2.2 i hi) hSum.1).mp
    ((summand_cardLE_indexedDisjointUnion hF.1 hF.2.1 hi).trans hSum.2.ge)

lemma IsCardinalFamilyOn.index_subset_sum {F I : V} (hF : IsCardinalFamilyOn F I)
    (hI : IsCardinal I) (hNe : ∀ i ∈ I, IsNonempty (F ‘ i)) : I ⊆ indexedCardinalSum F I := by
  have hSum := hF.sum_spec hI.1
  apply (cardLE_iff_subset_of_isCardinal hI hSum.1).mp
  apply (index_cardLE_indexedDisjointUnion hF.1 hF.2.1 (a := (0 : V)) ?_).trans hSum.2.ge
  intro i hi
  letI : IsOrdinal (F ‘ i) := hF.2.2 i hi |>.1
  exact IsOrdinal.empty_mem_iff_nonempty.mpr (hNe i hi)

/-- The infinite indexed-sum formula, in ZF without AC. -/
theorem IsCardinalFamilyOn.sum_eq_cardMul_sup {F I : V} (hF : IsCardinalFamilyOn F I)
    (hI : IsCardinal I) (hωI : (ω : V) ⊆ I) (hNe : ∀ i ∈ I, IsNonempty (F ‘ i)) :
    indexedCardinalSum F I = cardMul I (indexedCardinalSup F) := by
  have hSum := hF.sum_spec hI.1
  have hSup := hF.sup_isCardinal
  have hMul := cardMul_spec_of_isOrdinal hI.1 hSup.1
  have hIS := hF.index_subset_sum hI hNe
  have hUS := hF.sup_subset_sum hI.1
  have hωS := subset_trans hωI hIS
  apply eq_of_isCardinal_of_cardEQ hSum.1 hMul.1
  refine ⟨(hF.sum_cardLE_product hI.1).trans hMul.2.ge, ?_⟩
  exact hMul.2.le.trans ((cardLE_of_subset (prod_subset_prod_of_subset hIS hUS)).trans
    (prod_cardEQ_self_of_isCardinal_of_ω_subset hSum.1 hωS).le)

end ZF
end LO.FirstOrder.SetTheory
