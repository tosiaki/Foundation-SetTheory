module

public import Foundation.FirstOrder.SetTheory.BairePrefixBasis

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

omit [V ⊧ₘ* 𝗭𝗙] in
/-- Extending a finite prefix is exactly enough to lie in its cylinder. -/
theorem mem_bairePrefixNeighborhood_of_prefix_subset {p c : V}
    (hp : p ∈ (denseSequencePrefixParameters : V))
    (hc : c ∈ (ω : V) ^ (ω : V)) (hSub : kpair.π₂ p ⊆ c) :
    c ∈ bairePrefixNeighborhood (kpair.π₂ p) (kpair.π₁ p) := by
  have hPrefix := (mem_denseSequencePrefixParameters_iff.mp hp).2
  apply mem_bairePrefixNeighborhood.mpr
  refine ⟨hc, ?_⟩
  intro i hi
  obtain ⟨y, _, hiy⟩ := exists_of_mem_function hPrefix i hi
  exact (value_eq_of_kpair_mem hc (hSub _ hiy)).trans (value_eq_of_kpair_mem hPrefix hiy).symm

omit [V ⊧ₘ* 𝗭𝗙] in
/-- Increasing finite prefixes of unbounded lengths have a unique Baire
extension. Stage n need only have length at least n; no exact-length or
one-digit-step assumption and no choice principle is required. -/
theorem exists_bairePoint_of_increasing_prefixes {b : V}
    (hb : b ∈ (denseSequencePrefixParameters : V) ^ (ω : V))
    (hStep : ∀ n ∈ (ω : V), kpair.π₂ (b ‘ n) ⊆ kpair.π₂ (b ‘ (succ n)))
    (hLong : ∀ n ∈ (ω : V), n ⊆ kpair.π₁ (b ‘ n)) :
    ∃ c ∈ (ω : V) ^ (ω : V),
      (∀ n ∈ (ω : V), kpair.π₂ (b ‘ n) ⊆ c) ∧
      ∀ d ∈ (ω : V) ^ (ω : V), (∀ n ∈ (ω : V), kpair.π₂ (b ‘ n) ⊆ d) → d = c := by
  have hParam (n : V) (hn : n ∈ (ω : V)) : b ‘ n ∈ (denseSequencePrefixParameters : V) :=
    range_subset_of_mem_function hb _ (value_mem_range hb hn)
  have hPrefix (n : V) (hn : n ∈ (ω : V)) :
      kpair.π₂ (b ‘ n) ∈ (ω : V) ^ (kpair.π₁ (b ‘ n)) :=
    (mem_denseSequencePrefixParameters_iff.mp (hParam n hn)).2
  have hLength (n : V) (hn : n ∈ (ω : V)) : kpair.π₁ (b ‘ n) ∈ (ω : V) := by
    obtain ⟨i, hi, a, _, he⟩ := mem_prod_iff.mp (mem_denseSequencePrefixParameters_iff.mp (hParam n hn)).1
    simpa only [he, kpair.π₁_kpair] using hi
  have hMono : ∀ n ∈ (ω : V), ∀ m ∈ (ω : V), m ⊆ n →
      kpair.π₂ (b ‘ m) ⊆ kpair.π₂ (b ‘ n) := by
    apply naturalNumber_induction (P := fun n ↦ ∀ m ∈ (ω : V), m ⊆ n →
      kpair.π₂ (b ‘ m) ⊆ kpair.π₂ (b ‘ n)) (by definability)
    · intro m _hm hm
      have he : m = 0 := subset_antisymm hm (empty_subset m)
      rw [he]
    · intro n hn ih m hm hmn
      rcases IsOrdinal.ω.trichotomy m hm n hn with hlt | he | hgt
      · exact subset_trans (ih m hm ((IsOrdinal.nat hn).transitive _ hlt)) (hStep n hn)
      · exact he ▸ hStep n hn
      · have he : m = succ n := subset_antisymm hmn (by
          letI := IsOrdinal.nat hm
          letI := IsOrdinal.nat hn
          exact IsOrdinal.succ_subset_of_mem hgt)
        rw [he]
  have hMonoValue (n : V) (hn : n ∈ (ω : V)) (m : V) (hm : m ∈ (ω : V))
      (hnm : n ⊆ m) (i : V) (hi : i ∈ kpair.π₁ (b ‘ n)) :
      (kpair.π₂ (b ‘ n)) ‘ i = (kpair.π₂ (b ‘ m)) ‘ i := by
    obtain ⟨y, _, hiy⟩ := exists_of_mem_function (hPrefix n hn) i hi
    exact (value_eq_of_kpair_mem (hPrefix n hn) hiy).trans
      (value_eq_of_kpair_mem (hPrefix m hm) (hMono m hm n hn hnm _ hiy)).symm
  obtain ⟨c, hc, hGraph⟩ := graph_exists_mem_function_of_definableFunction
    (ω : V) (ω : V) (fun i ↦ (kpair.π₂ (b ‘ (succ i))) ‘ i) (by definability) (by
      intro i hi
      exact range_subset_of_mem_function (hPrefix _ (ω_succ_closed hi)) _
        (value_mem_range (hPrefix _ (ω_succ_closed hi)) (hLong _ (ω_succ_closed hi) _ (mem_succ_self i))))
  have hExt : ∀ n ∈ (ω : V), kpair.π₂ (b ‘ n) ⊆ c := by
    intro n hn q hq
    obtain ⟨i, hi, k, _hk, rfl⟩ := mem_prod_iff.mp (subset_prod_of_mem_function (hPrefix n hn) _ hq)
    have hiω := IsOrdinal.ω.transitive _ (hLength n hn) _ hi
    have hsi := ω_succ_closed hiω
    have hiStage := hLong (succ i) hsi i (mem_succ_self i)
    have hEq : (kpair.π₂ (b ‘ n)) ‘ i = (kpair.π₂ (b ‘ (succ i))) ‘ i := by
      rcases IsOrdinal.ω.trichotomy n hn (succ i) hsi with hlt | he | hgt
      · exact hMonoValue n hn (succ i) hsi ((IsOrdinal.nat hsi).transitive _ hlt) i hi
      · rw [he]
      · exact (hMonoValue (succ i) hsi n hn ((IsOrdinal.nat hn).transitive _ hgt) i hiStage).symm
    exact (hGraph i hiω k).mpr ((value_eq_of_kpair_mem (hPrefix n hn) hq).symm.trans hEq)
  refine ⟨c, hc, hExt, ?_⟩
  intro d hd hD
  apply function_ext hd hc
  intro i hi y _hY hiy
  have hsi := ω_succ_closed hi
  obtain ⟨z, _, hiz⟩ := exists_of_mem_function (hPrefix (succ i) hsi) i
    (hLong (succ i) hsi i (mem_succ_self i))
  have hzy : z = y := (value_eq_of_kpair_mem hd (hD _ hsi _ hiz)).symm.trans
    (value_eq_of_kpair_mem hd hiy)
  exact hzy ▸ hExt _ hsi _ hiz

/-- A common extension of long enough prefixes lies in a closed Baire
set whenever every corresponding cylinder meets that set. No monotonicity
or choice is needed once the common extension is supplied. -/
theorem IsClosed.mem_of_bairePrefix_meets {K b c : V}
    (hK : IsClosed (baireSpace : V) K)
    (hb : b ∈ (denseSequencePrefixParameters : V) ^ (ω : V))
    (hLong : ∀ n ∈ (ω : V), n ⊆ kpair.π₁ (b ‘ n))
    (hc : c ∈ (ω : V) ^ (ω : V))
    (hExt : ∀ n ∈ (ω : V), kpair.π₂ (b ‘ n) ⊆ c)
    (hMeet : ∀ n ∈ (ω : V), IsNonempty
      (K ∩ bairePrefixNeighborhood (kpair.π₂ (b ‘ n)) (kpair.π₁ (b ‘ n)))) : c ∈ K := by
  classical
  by_contra hcNotK
  have hcS : c ∈ Topology.space (baireSpace : V) := by rwa [baireSpace_carrier_eq]
  obtain ⟨n, hn, hRefine⟩ := bairePrefixNeighborhood_refines_open hK.complement_mem
    (mem_sdiff_iff.mpr ⟨hcS, hcNotK⟩)
  obtain ⟨y, hy⟩ := hMeet n hn
  obtain ⟨hyK, hyCyl⟩ := mem_inter_iff.mp hy
  have hParam := range_subset_of_mem_function hb _ (value_mem_range hb hn)
  have hcCyl := mem_bairePrefixNeighborhood_of_prefix_subset hParam hc (hExt n hn)
  have hyPrefix : y ∈ bairePrefixNeighborhood c n := by
    obtain ⟨hyFun, hyValues⟩ := mem_bairePrefixNeighborhood.mp hyCyl
    refine mem_bairePrefixNeighborhood.mpr ⟨hyFun, ?_⟩
    intro i hi
    exact (hyValues i (hLong n hn i hi)).trans
      ((mem_bairePrefixNeighborhood.mp hcCyl).2 i (hLong n hn i hi)).symm
  exact (mem_sdiff_iff.mp (hRefine y hyPrefix)).2 hyK

/-- A carrier subset of Baire space is closed exactly when a point lies
in it whenever every finite prefix extends to one of its members. The
criterion is pointwise and requires no choice principle. -/
theorem isClosed_baire_iff_prefix_meets {K : V}
    (hK : K ⊆ Topology.space (baireSpace : V)) :
    IsClosed (baireSpace : V) K ↔ ∀ c ∈ (ω : V) ^ (ω : V),
      c ∈ K ↔ ∀ n ∈ (ω : V), IsNonempty (K ∩ bairePrefixNeighborhood c n) := by
  classical
  constructor
  · intro hClosed c hc
    constructor
    · intro hcK n _hn
      exact ⟨c, mem_inter_iff.mpr ⟨hcK,
        mem_bairePrefixNeighborhood.mpr ⟨hc, fun _ _ ↦ rfl⟩⟩⟩
    · intro hAll
      by_contra hcNotK
      have hcS : c ∈ Topology.space (baireSpace : V) := by rwa [baireSpace_carrier_eq]
      obtain ⟨n, hn, hRefine⟩ := bairePrefixNeighborhood_refines_open hClosed.complement_mem
        (mem_sdiff_iff.mpr ⟨hcS, hcNotK⟩)
      obtain ⟨y, hy⟩ := hAll n hn
      obtain ⟨hyK, hyPrefix⟩ := mem_inter_iff.mp hy
      exact (mem_sdiff_iff.mp (hRefine y hyPrefix)).2 hyK
  · intro hCriterion
    have hT := baireSpace_isTopologicalSpace (V := V)
    have hEq : closure (baireSpace : V) K = K := by
      apply subset_antisymm
      · intro c hcClosure
        have hcS := hT.closure_isClosed.subset_space c hcClosure
        have hc : c ∈ (ω : V) ^ (ω : V) := by rwa [← baireSpace_carrier_eq]
        apply (hCriterion c hc).mpr
        intro n hn
        have hOpen := bairePrefixNeighborhood_open hc hn
        have hcPrefix : c ∈ bairePrefixNeighborhood c n :=
          mem_bairePrefixNeighborhood.mpr ⟨hc, fun _ _ ↦ rfl⟩
        obtain ⟨y, hy⟩ := (hT.mem_closure_iff.mp hcClosure).2 _
          (IsNeighborhood.of_open hT hOpen hcPrefix)
        obtain ⟨hyPrefix, hyK⟩ := mem_inter_iff.mp hy
        exact ⟨y, mem_inter_iff.mpr ⟨hyK, hyPrefix⟩⟩
      · exact fun x hx ↦ hT.subset_closure x (mem_inter_iff.mpr ⟨hx, hK x hx⟩)
    exact hEq ▸ hT.closure_isClosed

end LO.FirstOrder.SetTheory
