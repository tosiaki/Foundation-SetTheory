module

public import Foundation.FirstOrder.SetTheory.CantorPrefixNeighborhood
public import Foundation.FirstOrder.SetTheory.BaireSchemeBranches
public import Foundation.FirstOrder.SetTheory.CompactTopology

@[expose] public section
namespace LO.FirstOrder.SetTheory
open Classical
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem two_subset_omega : (2 : V) ⊆ (ω : V) := by
  intro k hk
  rcases (mem_two_iff k).mp hk with rfl | rfl
  · exact zero_mem_ω
  · exact one_mem_ω

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem bairePrefixAppend_mem_two {c n k : V} (hc : c ∈ (2 : V) ^ n)
    (hk : k ∈ (2 : V)) : bairePrefixAppend c n k ∈ (2 : V) ^ succ n := by
  have hEq : bairePrefixAppend c n k = functionAppend c n k := by
    ext z
    simp [bairePrefixAppend, functionAppend, or_comm]
  rw [hEq]
  exact functionAppend_mem_function hc hk

private theorem cantorPrefixNeighborhood_subset_append_union {c n : V}
    (hc : c ∈ (2 : V) ^ n) (hn : n ∈ (ω : V)) :
    cantorPrefixNeighborhood c n ⊆
      cantorPrefixNeighborhood (bairePrefixAppend c n 0) (succ n) ∪
      cantorPrefixNeighborhood (bairePrefixAppend c n 1) (succ n) := by
  have hcω := mem_function_of_mem_function_of_subset hc (two_subset_omega (V := V))
  have hChild {b k : V} (hb : b ∈ cantorPrefixNeighborhood c n)
      (hk : k ∈ (2 : V)) (hbk : b ‘ n = k) :
      b ∈ cantorPrefixNeighborhood (bairePrefixAppend c n k) (succ n) := by
    obtain ⟨hbFun, hValues⟩ := mem_cantorPrefixNeighborhood.mp hb
    have hkω := two_subset_omega k hk
    refine mem_cantorPrefixNeighborhood.mpr ⟨hbFun, ?_⟩
    intro i hi
    rcases mem_succ_iff.mp hi with rfl | hi
    · exact hbk.trans (bairePrefixAppend_value_new hcω hkω).symm
    · exact (hValues i hi).trans (bairePrefixAppend_value_old hcω hkω hi).symm
  intro b hb
  have hbn := range_subset_of_mem_function (mem_cantorPrefixNeighborhood.mp hb).1 _
    (value_mem_range (mem_cantorPrefixNeighborhood.mp hb).1 hn)
  rcases (mem_two_iff (b ‘ n)).mp hbn with h0 | h1
  · exact mem_union_iff.mpr (Or.inl (hChild hb (by simp) h0))
  · exact mem_union_iff.mpr (Or.inr (hChild hb (by simp) h1))

/-- Cantor space is compact in ZF. From a cover with no finite subcover,
the binary prefixes whose cylinders still have no finite subcover form a
pruned tree. The existing least-child recursion gives a branch, whose open
cover neighborhood contradicts the badness of one of its prefixes. -/
theorem cantorSpace_isCompact :
    IsCompactSubset (cantorSpace : V) (Topology.space (cantorSpace : V)) := by
  refine ⟨subset_refl _, ?_⟩
  intro C hC hCover
  by_contra hNo
  let Good : V → V → Prop := fun c n ↦ ∃ D, D ⊆ C ∧ IsFinite D ∧
    cantorPrefixNeighborhood c n ⊆ ⋃ˢ D
  let Bad : V → Prop := fun p ↦ kpair.π₂ p ∈ (2 : V) ^ (kpair.π₁ p) ∧
    ¬ Good (kpair.π₂ p) (kpair.π₁ p)
  have hBadDef : ℒₛₑₜ-predicate[V] Bad := by dsimp [Bad, Good]; definability
  letI : ℒₛₑₜ-predicate[V] Bad := hBadDef
  let F : V → V := fun p ↦ {z ∈ ({(0 : V)} : V); Bad p}
  have hFDef : ℒₛₑₜ-function₁[V] F := by
    have hd : ℒₛₑₜ-relation[V] (fun U p ↦ ∀ z,
        z ∈ U ↔ z ∈ ({(0 : V)} : V) ∧ Bad p) := by definability
    apply hd.of_iff
    intro v
    change v 0 = F (v 1) ↔ _
    simp only [F, mem_ext_iff, mem_sep_iff]
  obtain ⟨G, hG, hGraph⟩ := graph_exists_mem_function_of_definableFunction
    (denseSequencePrefixParameters : V) (℘ ({(0 : V)} : V))
    F hFDef
    (fun _ _ ↦ mem_power_iff.mpr sep_subset)
  have hValue (p : V) (hp : p ∈ (denseSequencePrefixParameters : V)) :
      G ‘ p = {z ∈ ({(0 : V)} : V); Bad p} :=
    value_eq_of_kpair_mem hG ((hGraph p hp _).mpr rfl)
  have hRoot : (0 : V) ∈ G ‘ (baireSchemeRoot : V) := by
    rw [hValue _ baireSchemeRoot_mem]
    refine mem_sep_iff.mpr ⟨by simp, ?_⟩
    simp only [Bad, baireSchemeRoot, kpair.π₁_kpair, kpair.π₂_kpair]
    constructor
    · apply mem_function.intro (empty_subset _)
      intro i hi
      exact (not_mem_empty (by simpa only [zero_def] using hi)).elim
    · intro hGood
      obtain ⟨D, hD, hDFin, hDCover⟩ := hGood
      apply hNo
      refine ⟨D, hD, hDFin, ?_⟩
      intro b hb
      apply hDCover b
      refine mem_cantorPrefixNeighborhood.mpr ⟨?_, ?_⟩
      · rwa [← cantorSpace_carrier_eq]
      · intro i hi
        exact (not_mem_empty (by simpa only [zero_def] using hi)).elim
  have hChild : ∀ p ∈ (denseSequencePrefixParameters : V), (0 : V) ∈ G ‘ p →
      ∃ k ∈ (ω : V), (0 : V) ∈ G ‘ (baireSchemeChild p k) := by
    intro p hp hLive
    rw [hValue p hp] at hLive
    obtain ⟨hc, hBad⟩ := (mem_sep_iff.mp hLive).2
    have hn : kpair.π₁ p ∈ (ω : V) := by
      obtain ⟨n, hn, c, _, he⟩ := mem_prod_iff.mp (mem_denseSequencePrefixParameters_iff.mp hp).1
      simpa only [he, kpair.π₁_kpair] using hn
    have hNext : ∃ k ∈ (2 : V),
        ¬ Good (bairePrefixAppend (kpair.π₂ p) (kpair.π₁ p) k) (succ (kpair.π₁ p)) := by
      by_cases h0 : Good (bairePrefixAppend (kpair.π₂ p) (kpair.π₁ p) 0) (succ (kpair.π₁ p))
      · by_cases h1 : Good (bairePrefixAppend (kpair.π₂ p) (kpair.π₁ p) 1) (succ (kpair.π₁ p))
        · exfalso
          apply hBad
          obtain ⟨D, hD, hDFin, hDcov⟩ := h0
          obtain ⟨E, hE, hEFin, hEcov⟩ := h1
          refine ⟨D ∪ E, fun U hU ↦ (mem_union_iff.mp hU).elim (hD U) (hE U),
            hDFin.union hEFin, ?_⟩
          intro b hb
          rcases mem_union_iff.mp (cantorPrefixNeighborhood_subset_append_union hc hn b hb) with hb | hb
          · obtain ⟨U, hUD, hbU⟩ := mem_sUnion_iff.mp (hDcov b hb)
            exact mem_sUnion_iff.mpr ⟨U, mem_union_iff.mpr (Or.inl hUD), hbU⟩
          · obtain ⟨U, hUE, hbU⟩ := mem_sUnion_iff.mp (hEcov b hb)
            exact mem_sUnion_iff.mpr ⟨U, mem_union_iff.mpr (Or.inr hUE), hbU⟩
        · exact ⟨1, by simp, h1⟩
      · exact ⟨0, by simp, h0⟩
    obtain ⟨k, hk, hBadK⟩ := hNext
    have hkω := two_subset_omega k hk
    refine ⟨k, hkω, ?_⟩
    rw [hValue _ (baireSchemeChild_mem hp hkω)]
    refine mem_sep_iff.mpr ⟨by simp, ?_⟩
    simp only [Bad, baireSchemeChild_fst, baireSchemeChild_snd]
    exact ⟨bairePrefixAppend_mem_two hc hk, hBadK⟩
  obtain ⟨b, hb, hAlong⟩ := exists_baireScheme_branch hG (by simp) hRoot hChild
  have hBadAlong (n : V) (hn : n ∈ (ω : V)) :
      b ↾ n ∈ (2 : V) ^ n ∧ ¬ Good (b ↾ n) n := by
    have hp := kpair_mem_denseSequencePrefixParameters_iff.mpr
      ⟨hn, restrict_mem_function_of_subset hb (IsOrdinal.ω.transitive _ hn)⟩
    have hLive := hAlong n hn
    rw [hValue _ hp] at hLive
    simpa only [Bad, kpair.π₁_kpair, kpair.π₂_kpair] using (mem_sep_iff.mp hLive).2
  have hbTwo : b ∈ (2 : V) ^ (ω : V) := by
    letI : IsFunction b := IsFunction.of_mem hb
    have hSelf := IsFunction.mem_function b
    rw [domain_eq_of_mem_function hb] at hSelf
    apply mem_function_of_mem_function_of_subset hSelf
    intro y hy
    obtain ⟨i, hiy⟩ := mem_range_iff.mp hy
    have hi := (mem_of_mem_functions hb hiy).1
    have hPrefix := (hBadAlong (succ i) (ω_succ_closed hi)).1
    have hbi := range_subset_of_mem_function hPrefix _ (value_mem_range hPrefix (mem_succ_self i))
    rw [restrict_value_eq_of_mem_function hb
      (IsOrdinal.ω.transitive _ (ω_succ_closed hi)) (mem_succ_self i),
      value_eq_of_kpair_mem hb hiy] at hbi
    exact hbi
  have hbSpace : b ∈ Topology.space (cantorSpace : V) := by
    rwa [cantorSpace_carrier_eq]
  obtain ⟨O, hOC, hbO⟩ := mem_sUnion_iff.mp (hCover b hbSpace)
  obtain ⟨n, hn, hPrefix⟩ := cantorPrefixNeighborhood_refines_open (hC O hOC) hbO
  apply (hBadAlong n hn).2
  refine ⟨{O}, fun U hU ↦ (mem_singleton_iff.mp hU).symm ▸ hOC,
    IsFinite.singleton O, ?_⟩
  intro c hc
  apply mem_sUnion_iff.mpr
  refine ⟨O, by simp, hPrefix c ?_⟩
  have hEq : cantorPrefixNeighborhood (b ↾ n) n = cantorPrefixNeighborhood b n :=
    cantorPrefixNeighborhood_eq_of_values
      (fun i hi ↦ restrict_value_eq_of_mem_function hb (IsOrdinal.ω.transitive _ hn) hi)
  exact hEq ▸ hc

/-- The binary-function carrier version of Cantor compactness. -/
theorem cantorSpace_pow_isCompact : IsCompactSubset (cantorSpace : V) ((2 : V) ^ (ω : V)) := by
  simpa only [cantorSpace_carrier_eq] using (cantorSpace_isCompact (V := V))

/-- Every Cantor point is a limit point of the whole carrier: change one
digit beyond the finite prefix of a prescribed neighborhood. -/
theorem cantorSpace_isLimitPoint {x : V} (hx : x ∈ Topology.space (cantorSpace : V)) :
    IsLimitPoint (cantorSpace : V) (Topology.space (cantorSpace : V)) x := by
  refine ⟨hx, ?_⟩
  intro U hU
  obtain ⟨O, hO, hxO, hOU⟩ := hU.2
  obtain ⟨n, hn, hPrefix⟩ := cantorPrefixNeighborhood_refines_open hO hxO
  have hxFun : x ∈ (2 : V) ^ (ω : V) := by rwa [← cantorSpace_carrier_eq]
  have hxN := range_subset_of_mem_function hxFun _ (value_mem_range hxFun hn)
  have hOther : ∃ k ∈ (2 : V), k ≠ x ‘ n := by
    rcases (mem_two_iff (x ‘ n)).mp hxN with h0 | h1
    · exact ⟨1, by simp, h0.symm ▸ one_ne_zero⟩
    · exact ⟨0, by simp, h1.symm ▸ zero_ne_one⟩
  obtain ⟨k, hk, hne⟩ := hOther
  let F : V → V := fun i ↦ if i = n then k else x ‘ i
  have hF : ℒₛₑₜ-function₁[V] F := by
    have hd : ℒₛₑₜ-relation[V] (fun y i ↦ (i = n ∧ y = k) ∨ (i ≠ n ∧ y = x ‘ i)) := by
      definability
    apply hd.of_iff
    intro v
    change v 0 = (if v 1 = n then k else x ‘ (v 1)) ↔ _
    split_ifs with h <;> simp [h]
  obtain ⟨y, hy, hGraph⟩ := graph_exists_mem_function_of_definableFunction
    (ω : V) (2 : V) F hF (by
      intro i hi
      dsimp [F]
      split_ifs
      · exact hk
      · exact range_subset_of_mem_function hxFun _ (value_mem_range hxFun hi))
  have hValue (i : V) (hi : i ∈ (ω : V)) : y ‘ i = F i :=
    value_eq_of_kpair_mem hy ((hGraph i hi _).mpr rfl)
  have hyPrefix : y ∈ cantorPrefixNeighborhood x n := by
    refine mem_cantorPrefixNeighborhood.mpr ⟨hy, ?_⟩
    intro i hi
    rw [hValue i (IsOrdinal.ω.transitive _ hn _ hi)]
    exact if_neg (ne_of_mem hi)
  have hyNe : y ≠ x := by
    intro he
    apply hne
    have hyN := hValue n hn
    simpa only [F, if_pos rfl, he] using hyN.symm
  refine ⟨y, mem_inter_iff.mpr ⟨hOU y (hPrefix y hyPrefix), mem_sdiff_iff.mpr ⟨?_, ?_⟩⟩⟩
  · rwa [cantorSpace_carrier_eq]
  · intro hySingleton
    exact hyNe (mem_singleton_iff.mp hySingleton)

theorem cantorSpace_isPerfect :
    IsPerfect (cantorSpace : V) (Topology.space (cantorSpace : V)) := by
  refine ⟨⟨subset_refl _, ?_⟩, fun _ hx ↦ cantorSpace_isLimitPoint hx⟩
  have hEq : Topology.space (cantorSpace : V) \ Topology.space (cantorSpace : V) = ∅ := by
    ext z
    simp only [mem_sdiff_iff, not_mem_empty]
    tauto
  rw [hEq]
  exact cantorSpace_isTopologicalSpace.empty_mem_topology

end LO.FirstOrder.SetTheory
