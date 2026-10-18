module

public import Foundation.FirstOrder.SetTheory.FunctionSuccessorExtension
public import Foundation.FirstOrder.SetTheory.BooleanSubalgebra

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- A function-coded Cartesian product of coordinate subsets of a fixed
ambient set. The family graph need not satisfy any conditions to define it. -/
noncomputable def coordinateSubsetProduct (X I K : V) : V :=
  {f ∈ X ^ I; ∀ i ∈ I, f ‘ i ∈ K ‘ i}

@[simp] theorem mem_coordinateSubsetProduct {X I K f : V} :
    f ∈ coordinateSubsetProduct X I K ↔
      f ∈ X ^ I ∧ ∀ i ∈ I, f ‘ i ∈ K ‘ i := by
  simp only [coordinateSubsetProduct, mem_sep_iff]

instance coordinateSubsetProduct.definable :
    ℒₛₑₜ-function₃[V] coordinateSubsetProduct := by
  show ℒₛₑₜ-relation₄[V] (fun P X I K ↦ P = coordinateSubsetProduct X I K)
  have he : (fun P X I K : V ↦ P = coordinateSubsetProduct X I K) =
      (fun P X I K : V ↦ ∀ f, f ∈ P ↔ f ∈ X ^ I ∧ ∀ i ∈ I, f ‘ i ∈ K ‘ i) := by
    funext P X I K
    apply propext
    simp only [mem_ext_iff, mem_coordinateSubsetProduct]
  rw [he]
  definability

theorem coordinateSubsetProduct_subset (X I K : V) :
    coordinateSubsetProduct X I K ⊆ X ^ I := sep_subset

@[simp] theorem coordinateSubsetProduct_zero (X K : V) :
    coordinateSubsetProduct X (0 : V) K = {∅} := by
  ext f
  constructor
  · intro hf
    have hSub := subset_prod_of_mem_function (mem_coordinateSubsetProduct.mp hf).1
    have hEmpty : f = ∅ := by
      apply subset_antisymm
      · simpa only [zero_def, empty_prod] using hSub
      · exact empty_subset _
    exact mem_singleton_iff.mpr hEmpty
  · intro hf
    have he : f = ∅ := mem_singleton_iff.mp hf
    subst f
    refine mem_coordinateSubsetProduct.mpr ⟨?_, ?_⟩
    · apply mem_function.intro (empty_subset _)
      intro i hi
      exact False.elim (not_mem_empty (V := V) (by simpa only [zero_def] using hi))
    · intro i hi
      exact False.elim (not_mem_empty (V := V) (by simpa only [zero_def] using hi))

/-- Restriction of a coordinate-subset family stays in the same powerset. -/
theorem coordinateSubsetFamily_restrict_mem {X I J K : V}
    (hK : K ∈ (℘ X) ^ I) (hJI : J ⊆ I) : K ↾ J ∈ (℘ X) ^ J :=
  restrict_mem_function_of_mapsTo hK hJI (fun i hi ↦
    range_subset_of_mem_function hK _ (value_mem_range hK (hJI i hi)))

/-- Restricting a constrained function restricts its coordinate family too. -/
theorem coordinateSubsetProduct_restrict_mem {X I J K f : V}
    (hK : K ∈ (℘ X) ^ I) (hJI : J ⊆ I)
    (hf : f ∈ coordinateSubsetProduct X I K) :
    f ↾ J ∈ coordinateSubsetProduct X J (K ↾ J) := by
  obtain ⟨hf, hValues⟩ := mem_coordinateSubsetProduct.mp hf
  have hKr := coordinateSubsetFamily_restrict_mem hK hJI
  have hfr : f ↾ J ∈ X ^ J := restrict_mem_function_of_mapsTo hf hJI (fun i hi ↦
    range_subset_of_mem_function hf _ (value_mem_range hf (hJI i hi)))
  refine mem_coordinateSubsetProduct.mpr ⟨hfr, ?_⟩
  intro i hi
  rw [restrict_value_eq_on_domain hf hfr hi, restrict_value_eq_on_domain hK hKr hi]
  exact hValues i (hJI i hi)

/-- Appending a value and then restricting recovers the original function. -/
theorem functionAppend_restrict {X n f y : V} (hf : f ∈ X ^ n) :
    (functionAppend f n y) ↾ n = f := by
  letI : IsFunction f := IsFunction.of_mem hf
  rw [functionAppend, restrict_insert_kpair_eq_restrict_of_not_mem (mem_irrefl n)]
  exact IsFunction.restrict_eq_self f n (by rw [domain_eq_of_mem_function hf])

/-- A successor-domain function is reconstructed from its restriction and
last value. This works for every internal set n, not only finite ordinals. -/
theorem functionAppend_restrict_value {X n f : V} (hf : f ∈ X ^ succ n) :
    functionAppend (f ↾ n) n (f ‘ n) = f := by
  have hSub : n ⊆ succ n := fun i hi ↦ mem_succ_iff.mpr (Or.inr hi)
  have hr : f ↾ n ∈ X ^ n := restrict_mem_function_of_mapsTo hf hSub (fun i hi ↦
    range_subset_of_mem_function hf _ (value_mem_range hf (hSub i hi)))
  have hy : f ‘ n ∈ X :=
    range_subset_of_mem_function hf _ (value_mem_range hf (mem_succ_self n))
  have hApp := functionAppend_mem_function hr hy
  have hValues : ∀ i ∈ succ n, (functionAppend (f ↾ n) n (f ‘ n)) ‘ i = f ‘ i := by
    intro i hi
    rcases mem_succ_iff.mp hi with rfl | hi
    · exact functionAppend_value_last hr hy
    · rw [functionAppend_value_old hr hy hi, restrict_value_eq_on_domain hf hr hi]
  apply function_ext hApp hf
  intro i hi z _ hiz
  obtain ⟨w, _, hiw⟩ := exists_of_mem_function hf i hi
  have hwz : w = z := (value_eq_of_kpair_mem hf hiw).symm.trans
    ((hValues i hi).symm.trans (value_eq_of_kpair_mem hApp hiz))
  exact hwz ▸ hiw

theorem functionAppend_mem_coordinateSubsetProduct {X n K f y : V}
    (hK : K ∈ (℘ X) ^ succ n)
    (hf : f ∈ coordinateSubsetProduct X n (K ↾ n)) (hy : y ∈ K ‘ n) :
    functionAppend f n y ∈ coordinateSubsetProduct X (succ n) K := by
  obtain ⟨hf, hValues⟩ := mem_coordinateSubsetProduct.mp hf
  have hSub : n ⊆ succ n := fun i hi ↦ mem_succ_iff.mpr (Or.inr hi)
  have hKr := coordinateSubsetFamily_restrict_mem hK hSub
  have hLast : K ‘ n ⊆ X := mem_power_iff.mp
    (range_subset_of_mem_function hK _ (value_mem_range hK (mem_succ_self n)))
  have hyX := hLast y hy
  refine mem_coordinateSubsetProduct.mpr ⟨functionAppend_mem_function hf hyX, ?_⟩
  intro i hi
  rcases mem_succ_iff.mp hi with rfl | hi
  · rwa [functionAppend_value_last hf hyX]
  · rw [functionAppend_value_old hf hyX hi]
    have hv := hValues i hi
    rwa [restrict_value_eq_on_domain hK hKr hi] at hv

/-- The successor product decomposes into the preceding constrained function
and one constrained last coordinate, without any witness-choice principle. -/
theorem mem_coordinateSubsetProduct_successor_iff {X n K g : V}
    (hK : K ∈ (℘ X) ^ succ n) :
    g ∈ coordinateSubsetProduct X (succ n) K ↔
      ∃ f ∈ coordinateSubsetProduct X n (K ↾ n),
        ∃ y ∈ K ‘ n, g = functionAppend f n y := by
  constructor
  · intro hg
    have hSub : n ⊆ succ n := fun i hi ↦ mem_succ_iff.mpr (Or.inr hi)
    exact ⟨g ↾ n, coordinateSubsetProduct_restrict_mem hK hSub hg,
      g ‘ n, (mem_coordinateSubsetProduct.mp hg).2 n (mem_succ_self n),
      (functionAppend_restrict_value (mem_coordinateSubsetProduct.mp hg).1).symm⟩
  · rintro ⟨f, hf, y, hy, rfl⟩
    exact functionAppend_mem_coordinateSubsetProduct hK hf hy

/-- Any graph realizing append maps the binary product of the prefix and
last-coordinate subsets onto the constrained successor product. -/
theorem coordinateSubsetProduct_append_image {X n K A : V}
    (hK : K ∈ (℘ X) ^ succ n)
    (hA : A ∈ (X ^ succ n) ^ ((X ^ n) ×ˢ X))
    (hValues : ∀ f ∈ X ^ n, ∀ y ∈ X,
      A ‘ ⟨f, y⟩ₖ = functionAppend f n y) :
    A “ (coordinateSubsetProduct X n (K ↾ n) ×ˢ (K ‘ n)) =
      coordinateSubsetProduct X (succ n) K := by
  have hLast : K ‘ n ⊆ X := mem_power_iff.mp
    (range_subset_of_mem_function hK _ (value_mem_range hK (mem_succ_self n)))
  ext g
  constructor
  · intro hg
    obtain ⟨p, hp, hpg⟩ := mem_image_iff.mp hg
    obtain ⟨f, hf, y, hy, rfl⟩ := mem_prod_iff.mp hp
    have he := value_eq_of_kpair_mem hA hpg
    rw [hValues f (mem_coordinateSubsetProduct.mp hf).1 y (hLast y hy)] at he
    exact he ▸ functionAppend_mem_coordinateSubsetProduct hK hf hy
  · intro hg
    obtain ⟨f, hf, y, hy, rfl⟩ := (mem_coordinateSubsetProduct_successor_iff hK).mp hg
    have hp : ⟨f, y⟩ₖ ∈ (X ^ n) ×ˢ X :=
      kpair_mem_iff.mpr ⟨(mem_coordinateSubsetProduct.mp hf).1, hLast y hy⟩
    obtain ⟨z, _, hpz⟩ := exists_of_mem_function hA _ hp
    have he : z = functionAppend f n y := (value_eq_of_kpair_mem hA hpz).symm.trans
      (hValues f (mem_coordinateSubsetProduct.mp hf).1 y (hLast y hy))
    exact mem_image_iff.mpr ⟨⟨f, y⟩ₖ, kpair_mem_iff.mpr ⟨hf, hy⟩, he ▸ hpz⟩

end LO.FirstOrder.SetTheory
