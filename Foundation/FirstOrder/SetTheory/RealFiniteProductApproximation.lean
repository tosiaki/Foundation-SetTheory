module

public import Foundation.FirstOrder.SetTheory.RealPartialProducts
public import Foundation.FirstOrder.SetTheory.RealMultiplicationApproximation

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

omit [V ⊧ₘ* 𝗭𝗙] in
theorem HasRealFiniteProduct.sequence_mem_function {f n v : V}
    (hv : HasRealFiniteProduct f n v) : f ∈ (reals : V) ^ (ω : V) := by
  obtain ⟨_, p, hp, _⟩ := hv
  exact hp.1

omit [V ⊧ₘ* 𝗭𝗙] in
theorem HasRealFiniteProduct.mem_reals {f n v : V}
    (hv : HasRealFiniteProduct f n v) : v ∈ (reals : V) := by
  obtain ⟨hn, p, hp, rfl⟩ := hv
  exact range_subset_of_mem_function hp.2.1 _ (value_mem_range hp.2.1 hn)

theorem HasRealFiniteProduct.nonnegative {f n v : V}
    (hv : HasRealFiniteProduct f n v) (hTerms : ∀ i ∈ n, realLE realZero (f ‘ i)) :
    realLE realZero v := by
  obtain ⟨hn, p, hp, rfl⟩ := hv
  exact hp.prefix_nonnegative hn hTerms

/-- A product of finitely many positive factors is positive, including the
empty product. Only its prescribed prefix needs positive factors. -/
theorem IsRealPartialProductSequence.prefix_positive {f p N : V}
    (hp : IsRealPartialProductSequence f p) (hN : N ∈ (ω : V))
    (hTerms : ∀ i ∈ N, realLT realZero (f ‘ i)) : realLT realZero (p ‘ N) := by
  have h : ∀ n ∈ (ω : V), n ⊆ N → realLT realZero (p ‘ n) := by
    apply naturalNumber_induction
      (fun n ↦ n ⊆ N → realLT realZero (p ‘ n)) (by definability)
    · intro _
      rw [hp.2.2.1]
      exact realZero_lt_realOne
    · intro n hn ih hs
      have hnN := hs n (mem_succ_self n)
      have hsub : n ⊆ N := fun i hi ↦ hs i (mem_succ_iff.mpr (Or.inr hi))
      rw [hp.2.2.2 n hn]
      exact realMul_pos (ih hsub) (hTerms n hnN)
  exact h N hN (subset_refl N)

theorem HasRealFiniteProduct.positive {f n v : V}
    (hv : HasRealFiniteProduct f n v) (hTerms : ∀ i ∈ n, realLT realZero (f ‘ i)) :
    realLT realZero v := by
  obtain ⟨hn, p, hp, rfl⟩ := hv
  exact hp.prefix_positive hn hTerms

/-- Changing a sequence outside the finite product's prefix preserves its
value. The new internal product sequence is constructed by recursion. -/
theorem HasRealFiniteProduct.congr_terms {f g n v : V}
    (hv : HasRealFiniteProduct f n v) (hg : g ∈ (reals : V) ^ (ω : V))
    (hTerms : ∀ i ∈ n, f ‘ i = g ‘ i) : HasRealFiniteProduct g n v := by
  obtain ⟨hn, p, hp, hpv⟩ := hv
  obtain ⟨q, hq⟩ := exists_realPartialProductSequence hg
  exact ⟨hn, q, hq, (hp.prefix_congr hq hn hTerms).symm.trans hpv⟩

omit [V ⊧ₘ* 𝗭𝗙] in
theorem HasRealFiniteProduct.succ_product {f n v : V} (hv : HasRealFiniteProduct f n v) :
    HasRealFiniteProduct f (succ n) (realMul v (f ‘ n)) := by
  obtain ⟨hn, p, hp, hpv⟩ := hv
  refine ⟨ω_succ_closed hn, p, hp, ?_⟩
  rw [hp.2.2.2 n hn, hpv]

omit [V ⊧ₘ* 𝗭𝗙] in
/-- A deterministic single-coordinate update of an internal real sequence.
Definable replacement constructs the whole graph, including its padding. -/
theorem exists_realSequence_coordinate_update {f n y : V}
    (hf : f ∈ (reals : V) ^ (ω : V)) (hn : n ∈ (ω : V)) (hy : y ∈ (reals : V)) :
    ∃ g ∈ (reals : V) ^ (ω : V), g ‘ n = y ∧
      ∀ i ∈ (ω : V), i ≠ n → g ‘ i = f ‘ i := by
  classical
  let F := fun i : V ↦ if i = n then y else f ‘ i
  have hF : ℒₛₑₜ-function₁[V] F := by
    have hd : ℒₛₑₜ-relation[V] (fun z i ↦
      (i = n ∧ z = y) ∨ (i ≠ n ∧ z = f ‘ i)) := by definability
    apply hd.of_iff
    intro v
    change v 0 = F (v 1) ↔ _
    dsimp [F]
    split <;> simp_all
  obtain ⟨g, hg, hGraph⟩ := graph_exists_mem_function_of_definableFunction ω reals F hF (by
    intro i hi
    dsimp [F]
    split
    · exact hy
    · exact range_subset_of_mem_function hf _ (value_mem_range hf hi))
  have hValue (i : V) (hi : i ∈ (ω : V)) : g ‘ i = F i :=
    value_eq_of_kpair_mem hg ((hGraph i hi _).mpr rfl)
  refine ⟨g, hg, ?_, ?_⟩
  · simpa only [F, if_pos rfl] using hValue n hn
  · intro i hi hne
    simpa only [F, if_neg hne] using hValue i hi

/-- Every finite product of nonnegative real factors can be approximated
from above by strictly larger positive factors with arbitrarily small
product error. Only finitely many deterministic coordinate updates occur. -/
theorem HasRealFiniteProduct.exists_upper_approximation {f n v ε : V}
    (hv : HasRealFiniteProduct f n v)
    (hTerms : ∀ i ∈ n, realLE realZero (f ‘ i)) (hε : realLT realZero ε) :
    ∃ g ∈ (reals : V) ^ (ω : V), ∃ w,
      HasRealFiniteProduct g n w ∧
      (∀ i ∈ n, realLT realZero (g ‘ i) ∧ realLT (f ‘ i) (g ‘ i)) ∧
      realLT w (realAdd v ε) := by
  have hall : ∀ N ∈ (ω : V), ∀ f v ε : V,
      HasRealFiniteProduct f N v →
      (∀ i ∈ N, realLE realZero (f ‘ i)) → realLT realZero ε →
      ∃ g ∈ (reals : V) ^ (ω : V), ∃ w,
        HasRealFiniteProduct g N w ∧
        (∀ i ∈ N, realLT realZero (g ‘ i) ∧ realLT (f ‘ i) (g ‘ i)) ∧
        realLT w (realAdd v ε) := by
    apply naturalNumber_induction
      (P := fun N : V ↦ ∀ f v ε : V,
        HasRealFiniteProduct f N v →
        (∀ i ∈ N, realLE realZero (f ‘ i)) → realLT realZero ε →
        ∃ g ∈ (reals : V) ^ (ω : V), ∃ w,
          HasRealFiniteProduct g N w ∧
          (∀ i ∈ N, realLT realZero (g ‘ i) ∧ realLT (f ‘ i) (g ‘ i)) ∧
          realLT w (realAdd v ε)) (by definability)
    · intro f v ε hv _ hε
      refine ⟨f, hv.sequence_mem_function, v, hv, ?_, ?_⟩
      · intro i hi
        exact False.elim (not_mem_empty (V := V) (by simpa only [zero_def] using hi))
      · simpa only [realAdd_zero_right hv.mem_reals] using realLT_add_left hv.mem_reals hε
    · intro N hN ih f v ε hv hTerms hε
      obtain ⟨_, p, hp, hpv⟩ := hv
      have hSub : N ⊆ succ N := fun i hi ↦ mem_succ_iff.mpr (Or.inr hi)
      have hOld : HasRealFiniteProduct f N (p ‘ N) := ⟨hN, p, hp, rfl⟩
      have hOldTerms : ∀ i ∈ N, realLE realZero (f ‘ i) :=
        fun i hi ↦ hTerms i (hSub i hi)
      obtain ⟨z, δ, hz, hfz, hδ, hControl⟩ := realMul_upper_factor_approximation
        (hOld.nonnegative hOldTerms) (hTerms N (mem_succ_self N)) hε
      obtain ⟨g, hg, w, hw, hGreater, hBound⟩ :=
        ih f (p ‘ N) δ hOld hOldTerms hδ
      obtain ⟨a, ha, hLast, hOff⟩ := exists_realSequence_coordinate_update hg hN hz.2.1
      have hPrefix : HasRealFiniteProduct a N w := hw.congr_terms ha (by
        intro i hi
        exact (hOff i (IsOrdinal.ω.transitive _ hN _ hi)
          (fun he ↦ mem_irrefl N (he ▸ hi))).symm)
      have hProduct := hPrefix.succ_product
      rw [hLast] at hProduct
      have hResult := hControl w hBound
      have hV : realMul (p ‘ N) (f ‘ N) = v := (hp.2.2.2 N hN).symm.trans hpv
      rw [hV] at hResult
      refine ⟨a, ha, realMul w z, hProduct, ?_, hResult⟩
      intro i hi
      rcases mem_succ_iff.mp hi with rfl | hi
      · rw [hLast]
        exact ⟨hz, hfz⟩
      · rw [hOff i (IsOrdinal.ω.transitive _ hN _ hi)
          (fun he ↦ mem_irrefl N (he ▸ hi))]
        exact hGreater i hi
  exact hall n hv.1 f v ε hv hTerms hε

/-- A finite product of positive real factors can be approximated from
below by strictly smaller positive factors, with arbitrarily small product
error. Empty products are included uniformly. -/
theorem HasRealFiniteProduct.exists_lower_approximation {f n v ε : V}
    (hv : HasRealFiniteProduct f n v)
    (hTerms : ∀ i ∈ n, realLT realZero (f ‘ i)) (hε : realLT realZero ε) :
    ∃ g ∈ (reals : V) ^ (ω : V), ∃ w,
      HasRealFiniteProduct g n w ∧
      (∀ i ∈ n, realLT realZero (g ‘ i) ∧ realLT (g ‘ i) (f ‘ i)) ∧
      realLT v (realAdd w ε) := by
  have hall : ∀ N ∈ (ω : V), ∀ f v ε : V,
      HasRealFiniteProduct f N v →
      (∀ i ∈ N, realLT realZero (f ‘ i)) → realLT realZero ε →
      ∃ g ∈ (reals : V) ^ (ω : V), ∃ w,
        HasRealFiniteProduct g N w ∧
        (∀ i ∈ N, realLT realZero (g ‘ i) ∧ realLT (g ‘ i) (f ‘ i)) ∧
        realLT v (realAdd w ε) := by
    apply naturalNumber_induction
      (P := fun N : V ↦ ∀ f v ε : V,
        HasRealFiniteProduct f N v →
        (∀ i ∈ N, realLT realZero (f ‘ i)) → realLT realZero ε →
        ∃ g ∈ (reals : V) ^ (ω : V), ∃ w,
          HasRealFiniteProduct g N w ∧
          (∀ i ∈ N, realLT realZero (g ‘ i) ∧ realLT (g ‘ i) (f ‘ i)) ∧
          realLT v (realAdd w ε)) (by definability)
    · intro f v ε hv _ hε
      refine ⟨f, hv.sequence_mem_function, v, hv, ?_, ?_⟩
      · intro i hi
        exact False.elim (not_mem_empty (V := V) (by simpa only [zero_def] using hi))
      · simpa only [realAdd_zero_right hv.mem_reals] using realLT_add_left hv.mem_reals hε
    · intro N hN ih f v ε hv hTerms hε
      obtain ⟨_, p, hp, hpv⟩ := hv
      have hSub : N ⊆ succ N := fun i hi ↦ mem_succ_iff.mpr (Or.inr hi)
      have hOld : HasRealFiniteProduct f N (p ‘ N) := ⟨hN, p, hp, rfl⟩
      have hOldTerms : ∀ i ∈ N, realLT realZero (f ‘ i) :=
        fun i hi ↦ hTerms i (hSub i hi)
      obtain ⟨z, δ, hz, hzf, hδ, hControl⟩ := realMul_lower_factor_approximation
        (hOld.positive hOldTerms) (hTerms N (mem_succ_self N)) hε
      obtain ⟨g, hg, w, hw, hSmaller, hBound⟩ :=
        ih f (p ‘ N) δ hOld hOldTerms hδ
      obtain ⟨a, ha, hLast, hOff⟩ := exists_realSequence_coordinate_update hg hN hz.2.1
      have hPrefix : HasRealFiniteProduct a N w := hw.congr_terms ha (by
        intro i hi
        exact (hOff i (IsOrdinal.ω.transitive _ hN _ hi)
          (fun he ↦ mem_irrefl N (he ▸ hi))).symm)
      have hProduct := hPrefix.succ_product
      rw [hLast] at hProduct
      have hResult := hControl w hw.mem_reals hBound
      have hV : realMul (p ‘ N) (f ‘ N) = v := (hp.2.2.2 N hN).symm.trans hpv
      rw [hV] at hResult
      refine ⟨a, ha, realMul w z, hProduct, ?_, hResult⟩
      intro i hi
      rcases mem_succ_iff.mp hi with rfl | hi
      · rw [hLast]
        exact ⟨hz, hzf⟩
      · rw [hOff i (IsOrdinal.ω.transitive _ hN _ hi)
          (fun he ↦ mem_irrefl N (he ▸ hi))]
        exact hSmaller i hi
  exact hall n hv.1 f v ε hv hTerms hε

end LO.FirstOrder.SetTheory
