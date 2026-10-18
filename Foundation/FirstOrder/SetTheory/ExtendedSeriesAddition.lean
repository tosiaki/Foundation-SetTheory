module

public import Foundation.FirstOrder.SetTheory.ExtendedSeriesAdditionBounds
public import Foundation.FirstOrder.SetTheory.ExtendedSubseriesBounds

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A finite extended supremum of partial sums is also their real supremum. -/
theorem IsExtendedNonnegativePartialSumSequence.real_supremum {a p s : V}
    (hp : IsExtendedNonnegativePartialSumSequence a p)
    (hSup : IsExtendedNonnegativeSupremum (range p) s) (hs : s ∈ (reals : V)) :
    IsLeastUpperBound (range p) s := by
  refine ⟨⟨hs, fun x hx ↦ (hSup.1.2 x hx).to_realLE hs⟩, ?_⟩
  intro u hu
  have h0 : realLE realZero u := by
    have h := hu.2 _ (value_mem_range hp.2.1 zero_mem_ω)
    simpa only [hp.2.2.1] using h
  have huE := mem_extendedNonnegativeReals.mpr (Or.inr h0)
  exact (hSup.2 u ⟨huE, fun x hx ↦
    ⟨(hSup.1.2 x hx).1, huE, (hu.2 x hx).2.2⟩⟩).to_realLE hu.1

private theorem shift_real_add_bound {x y z : V}
    (h : realLE (realAdd x y) z) (hx : x ∈ (reals : V))
    (hy : y ∈ (reals : V)) : realLE x (realAdd z (realNeg y)) := by
  have hh := realLE_add_right h (realNeg_mem_reals hy)
  simpa only [realAdd_assoc hx hy (realNeg_mem_reals hy),
    realAdd_right_neg hy, realAdd_zero_right hx] using hh

private theorem unshift_real_add_bound {x y z : V}
    (h : realLE x (realAdd z (realNeg y)))
    (hy : y ∈ (reals : V)) (hz : z ∈ (reals : V)) :
    realLE (realAdd x y) z := by
  have hh := realLE_add_right h hy
  simpa only [realAdd_assoc hz (realNeg_mem_reals hy) hy,
    realAdd_left_neg hy, realAdd_zero_right hz] using hh

/-- Exact addition of nonnegative series, including divergent totals.
The finite case uses common upper indices for two partial sums; the
infinite case follows from the already established upper bound. -/
theorem HasExtendedNonnegativeSum.add_eq {a b c s t u : V}
    (hs : HasExtendedNonnegativeSum a s) (ht : HasExtendedNonnegativeSum b t)
    (hu : HasExtendedNonnegativeSum c u)
    (hTerms : ∀ n ∈ (ω : V), c ‘ n = extendedNonnegativeRealAdd (a ‘ n) (b ‘ n)) :
    u = extendedNonnegativeRealAdd s t := by
  have hUpper := hs.add_le ht hu hTerms
  apply extendedNonnegativeRealLE_antisymm hUpper
  rcases LO.FirstOrder.SetTheory.mem_extendedNonnegativeReals.mp
    hu.mem_extendedNonnegativeReals with hInf | hu0
  · rw [hInf]
    exact extendedNonnegativeRealLE_infinity
      (extendedNonnegativeRealAdd_mem hs.mem_extendedNonnegativeReals ht.mem_extendedNonnegativeReals)
  have huR := hu0.2.1
  obtain ⟨p, hp, hS⟩ := hs
  obtain ⟨q, hq, hT⟩ := ht
  obtain ⟨r, hr, hU⟩ := hu
  have hs' : HasExtendedNonnegativeSum a s := ⟨p, hp, hS⟩
  have ht' : HasExtendedNonnegativeSum b t := ⟨q, hq, hT⟩
  have hu' : HasExtendedNonnegativeSum c u := ⟨r, hr, hU⟩
  have hsu : extendedNonnegativeRealLE s u := hs'.mono hu' (by
    intro n hn
    rw [hTerms n hn]
    have ha := range_subset_of_mem_function hp.1 _ (value_mem_range hp.1 hn)
    have hb := range_subset_of_mem_function hq.1 _ (value_mem_range hq.1 hn)
    simpa only [extendedNonnegativeRealAdd_zero_right ha] using
      extendedNonnegativeRealLE_add_left ha (zero_extendedNonnegativeRealLE hb))
  have htu : extendedNonnegativeRealLE t u := ht'.mono hu' (by
    intro n hn
    rw [hTerms n hn]
    have ha := range_subset_of_mem_function hp.1 _ (value_mem_range hp.1 hn)
    have hb := range_subset_of_mem_function hq.1 _ (value_mem_range hq.1 hn)
    rw [extendedNonnegativeRealAdd_comm ha hb]
    simpa only [extendedNonnegativeRealAdd_zero_right hb] using
      extendedNonnegativeRealLE_add_left hb (zero_extendedNonnegativeRealLE ha))
  have hsR := hsu.finite_of_right_real huR
  have htR := htu.finite_of_right_real huR
  have hpR n hn : p ‘ n ∈ (reals : V) :=
    (hS.1.2 _ (value_mem_range hp.2.1 hn)).finite_of_right_real hsR
  have hqR n hn : q ‘ n ∈ (reals : V) :=
    (hT.1.2 _ (value_mem_range hq.2.1 hn)).finite_of_right_real htR
  have hDiag (n : V) (hn : n ∈ (ω : V)) : extendedNonnegativeRealLE
      (extendedNonnegativeRealAdd (p ‘ n) (q ‘ n)) u := by
    rw [← hp.prefix_add hq hr hn (fun i hi ↦
      hTerms i (IsOrdinal.ω.transitive _ hn _ hi))]
    exact hU.1.2 _ (value_mem_range hr.2.1 hn)
  have hMixed (i : V) (hi : i ∈ (ω : V)) (j : V) (hj : j ∈ (ω : V)) :
      realLE (realAdd (p ‘ i) (q ‘ j)) u := by
    letI : IsOrdinal i := IsOrdinal.nat hi
    letI : IsOrdinal j := IsOrdinal.nat hj
    have hBound : extendedNonnegativeRealLE
        (extendedNonnegativeRealAdd (p ‘ i) (q ‘ j)) u := by
      rcases IsOrdinal.subset_or_supset (α := i) (β := j) with hij | hji
      · exact extendedNonnegativeRealLE_trans
          (extendedNonnegativeRealLE_add_right (hp.index_mono i hi j hj hij)
            (range_subset_of_mem_function hq.2.1 _ (value_mem_range hq.2.1 hj)))
          (hDiag j hj)
      · exact extendedNonnegativeRealLE_trans
          (extendedNonnegativeRealLE_add_left
            (range_subset_of_mem_function hp.2.1 _ (value_mem_range hp.2.1 hi))
            (hq.index_mono j hj i hi hji)) (hDiag i hi)
    rw [extendedNonnegativeRealAdd_eq_realAdd (hpR i hi) (hqR j hj)] at hBound
    exact hBound.to_realLE huR
  have hSL := hp.real_supremum hS hsR
  have hTL := hq.real_supremum hT htR
  have hPt (i : V) (hi : i ∈ (ω : V)) : realLE (p ‘ i) (realAdd u (realNeg t)) := by
    have htB : realLE t (realAdd u (realNeg (p ‘ i))) := by
      apply hTL.2
      refine ⟨realAdd_mem_reals huR (realNeg_mem_reals (hpR i hi)), ?_⟩
      intro y hy
      obtain ⟨j, hjy⟩ := mem_range_iff.mp hy
      have hj := (mem_of_mem_functions hq.2.1 hjy).1
      rw [← value_eq_of_kpair_mem hq.2.1 hjy]
      apply shift_real_add_bound (hx := hqR j hj) (hy := hpR i hi)
      rw [realAdd_comm (hqR j hj) (hpR i hi)]
      exact hMixed i hi j hj
    have hAdd := unshift_real_add_bound htB (hpR i hi) huR
    rw [realAdd_comm htR (hpR i hi)] at hAdd
    exact shift_real_add_bound hAdd (hpR i hi) htR
  have hsB : realLE s (realAdd u (realNeg t)) := by
    apply hSL.2
    refine ⟨realAdd_mem_reals huR (realNeg_mem_reals htR), ?_⟩
    intro x hx
    obtain ⟨i, hix⟩ := mem_range_iff.mp hx
    have hi := (mem_of_mem_functions hp.2.1 hix).1
    rw [← value_eq_of_kpair_mem hp.2.1 hix]
    exact hPt i hi
  have hFinal := unshift_real_add_bound hsB htR huR
  rw [extendedNonnegativeRealAdd_eq_realAdd hsR htR]
  exact ⟨by simpa only [extendedNonnegativeRealAdd_eq_realAdd hsR htR] using
    extendedNonnegativeRealAdd_mem hS.1.1 hT.1.1, hU.1.1, hFinal.2.2⟩

/-- Construct the exact sum series internally, without countable choice. -/
theorem exists_exactExtendedSumSeries {a b s t : V}
    (hs : HasExtendedNonnegativeSum a s) (ht : HasExtendedNonnegativeSum b t) :
    ∃ c, HasExtendedNonnegativeSum c (extendedNonnegativeRealAdd s t) ∧
      ∀ n ∈ (ω : V), c ‘ n = extendedNonnegativeRealAdd (a ‘ n) (b ‘ n) := by
  obtain ⟨c, u, hu, hVal, _⟩ := exists_extendedSumSeries hs ht
  exact ⟨c, (hs.add_eq ht hu hVal) ▸ hu, hVal⟩

/-- Summing pointwise bounds on combined split costs preserves their
combined total. This is the direction needed for cover splitting. -/
theorem HasExtendedNonnegativeSum.add_le_of_terms_add_le {a b c s t u : V}
    (hs : HasExtendedNonnegativeSum a s) (ht : HasExtendedNonnegativeSum b t)
    (hu : HasExtendedNonnegativeSum c u)
    (hTerms : ∀ n ∈ (ω : V), extendedNonnegativeRealLE
      (extendedNonnegativeRealAdd (a ‘ n) (b ‘ n)) (c ‘ n)) :
    extendedNonnegativeRealLE (extendedNonnegativeRealAdd s t) u := by
  obtain ⟨d, hd, hVal⟩ := exists_exactExtendedSumSeries hs ht
  exact hd.mono hu (fun n hn ↦ by rw [hVal n hn]; exact hTerms n hn)

end LO.FirstOrder.SetTheory
