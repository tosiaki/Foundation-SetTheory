module

public import Foundation.FirstOrder.SetTheory.UniversalOpenSet
public import Foundation.FirstOrder.SetTheory.UniversalBorelSets
public import Foundation.FirstOrder.SetTheory.ContinuousSubbasis
public import Foundation.FirstOrder.SetTheory.CardinalProduct

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- The nth row of a Baire parameter, using a pairing of natural numbers. -/
noncomputable def baireRow (b n y : V) : V :=
  {p ∈ (ω : V) ×ˢ (ω : V); kpair.π₂ p = y ‘ (b ‘ ⟨n, kpair.π₁ p⟩ₖ)}

instance baireRow.definable : ℒₛₑₜ-function₃[V] baireRow := by
  have hd : ℒₛₑₜ-relation₄[V] (fun R b n y ↦ ∀ p,
    p ∈ R ↔ p ∈ (ω : V) ×ˢ (ω : V) ∧ kpair.π₂ p = y ‘ (b ‘ ⟨n, kpair.π₁ p⟩ₖ)) := by
    definability
  apply hd.of_iff
  intro v
  change v 0 = baireRow (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff, baireRow, mem_sep_iff]

@[simp] theorem pair_mem_baireRow {b n y m k : V} :
    ⟨m, k⟩ₖ ∈ baireRow b n y ↔ m ∈ (ω : V) ∧ k ∈ (ω : V) ∧ k = y ‘ (b ‘ ⟨n, m⟩ₖ) := by
  simp only [baireRow, mem_sep_iff, kpair_mem_iff, kpair.π₁_kpair, kpair.π₂_kpair]
  tauto

theorem baireRow_mem {b n y : V} (hb : b ∈ (ω : V) ^ ((ω : V) ×ˢ (ω : V)))
    (hn : n ∈ (ω : V)) (hy : y ∈ (ω : V) ^ (ω : V)) :
    baireRow b n y ∈ (ω : V) ^ (ω : V) := by
  apply mem_function.intro sep_subset
  intro m hm
  have hbm := range_subset_of_mem_function hb _ (value_mem_range hb (kpair_mem_iff.mpr ⟨hn, hm⟩))
  have hv := range_subset_of_mem_function hy _ (value_mem_range hy hbm)
  exact ⟨_, pair_mem_baireRow.mpr ⟨hm, hv, rfl⟩,
    fun k hk ↦ (pair_mem_baireRow.mp hk).2.2⟩

theorem baireRow_value {b n y m : V} (hb : b ∈ (ω : V) ^ ((ω : V) ×ˢ (ω : V)))
    (hn : n ∈ (ω : V)) (hy : y ∈ (ω : V) ^ (ω : V)) (hm : m ∈ (ω : V)) :
    (baireRow b n y) ‘ m = y ‘ (b ‘ ⟨n, m⟩ₖ) := by
  have hbm := range_subset_of_mem_function hb _ (value_mem_range hb (kpair_mem_iff.mpr ⟨hn, hm⟩))
  exact value_eq_of_kpair_mem (baireRow_mem hb hn hy)
    (pair_mem_baireRow.mpr ⟨hm, range_subset_of_mem_function hy _ (value_mem_range hy hbm), rfl⟩)

/-- Every internal sequence of Baire points can be packed into one parameter.
No choice is needed once the sequence and the natural-number pairing are given. -/
theorem baireRow_simultaneously_surjective {b p : V}
    (hb : Bijective b ((ω : V) ×ˢ (ω : V)) (ω : V))
    (hp : p ∈ ((ω : V) ^ (ω : V)) ^ (ω : V)) :
    ∃ y ∈ (ω : V) ^ (ω : V), ∀ n ∈ (ω : V), baireRow b n y = p ‘ n := by
  let F := fun k ↦ (p ‘ (kpair.π₁ ((inverse b) ‘ k))) ‘ (kpair.π₂ ((inverse b) ‘ k))
  have hInto : ∀ k ∈ (ω : V), F k ∈ (ω : V) := by
    intro k hk
    have hPair := range_subset_of_mem_function hb.symm.mem_function _
      (value_mem_range hb.symm.mem_function hk)
    obtain ⟨n, hn, m, hm, he⟩ := mem_prod_iff.mp hPair
    dsimp [F]
    rw [he, kpair.π₁_kpair, kpair.π₂_kpair]
    have hpn := range_subset_of_mem_function hp _ (value_mem_range hp hn)
    exact range_subset_of_mem_function hpn _ (value_mem_range hpn hm)
  obtain ⟨y, hy, hg⟩ := graph_exists_mem_function_of_definableFunction (ω : V) (ω : V)
    F (by dsimp [F]; definability) hInto
  refine ⟨y, hy, ?_⟩
  intro n hn
  have hpn := range_subset_of_mem_function hp _ (value_mem_range hp hn)
  apply function_ext (baireRow_mem hb.mem_function hn hy) hpn
  intro m hm k hk hmk
  have hPair : ⟨n, m⟩ₖ ∈ (ω : V) ×ˢ (ω : V) := kpair_mem_iff.mpr ⟨hn, hm⟩
  have hbPair := range_subset_of_mem_function hb.mem_function _ (value_mem_range hb.mem_function hPair)
  have hVal : y ‘ (b ‘ ⟨n, m⟩ₖ) = (p ‘ n) ‘ m := by
    rw [value_eq_of_kpair_mem hy ((hg _ hbPair _).mpr rfl)]
    dsimp [F]
    rw [hb.inverse_value_value hPair, kpair.π₁_kpair, kpair.π₂_kpair]
  have hkVal : k = (p ‘ n) ‘ m := (pair_mem_baireRow.mp hmk).2.2.trans hVal
  obtain ⟨z, _, hmz⟩ := exists_of_mem_function hpn m hm
  exact (hkVal.trans (value_eq_of_kpair_mem hpn hmz)).symm ▸ hmz

/-- The internal function sending each Baire parameter to its nth row. -/
noncomputable def baireRowMap (b n : V) : V :=
  {p ∈ ((ω : V) ^ (ω : V)) ×ˢ ((ω : V) ^ (ω : V));
    kpair.π₂ p = baireRow b n (kpair.π₁ p)}

instance baireRowMap.definable : ℒₛₑₜ-function₂[V] baireRowMap := by
  have hd : ℒₛₑₜ-relation₃[V] (fun f b n ↦ ∀ p,
      p ∈ f ↔ p ∈ ((ω : V) ^ (ω : V)) ×ˢ ((ω : V) ^ (ω : V)) ∧
        kpair.π₂ p = baireRow b n (kpair.π₁ p)) := by definability
  apply hd.of_iff
  intro v
  change v 0 = baireRowMap (v 1) (v 2) ↔ _
  simp only [mem_ext_iff, baireRowMap, mem_sep_iff]

@[simp] theorem pair_mem_baireRowMap {b n y z : V} :
    ⟨y, z⟩ₖ ∈ baireRowMap b n ↔
      y ∈ (ω : V) ^ (ω : V) ∧ z ∈ (ω : V) ^ (ω : V) ∧ z = baireRow b n y := by
  simp only [baireRowMap, mem_sep_iff, kpair_mem_iff, kpair.π₁_kpair, kpair.π₂_kpair]
  tauto

theorem baireRowMap_mem {b n : V} (hb : b ∈ (ω : V) ^ ((ω : V) ×ˢ (ω : V)))
    (hn : n ∈ (ω : V)) :
    baireRowMap b n ∈ ((ω : V) ^ (ω : V)) ^ ((ω : V) ^ (ω : V)) := by
  apply mem_function.intro sep_subset
  intro y hy
  exact ⟨_, pair_mem_baireRowMap.mpr ⟨hy, baireRow_mem hb hn hy, rfl⟩,
    fun z hz ↦ (pair_mem_baireRowMap.mp hz).2.2⟩

theorem baireRowMap_value {b n y : V} (hb : b ∈ (ω : V) ^ ((ω : V) ×ˢ (ω : V)))
    (hn : n ∈ (ω : V)) (hy : y ∈ (ω : V) ^ (ω : V)) :
    (baireRowMap b n) ‘ y = baireRow b n y :=
  value_eq_of_kpair_mem (baireRowMap_mem hb hn)
    (pair_mem_baireRowMap.mpr ⟨hy, baireRow_mem hb hn hy, rfl⟩)

theorem baireRowMap_continuous {b n : V} (hb : b ∈ (ω : V) ^ ((ω : V) ×ˢ (ω : V)))
    (hn : n ∈ (ω : V)) :
    IsContinuousMap (baireRowMap b n) (baireSpace : V) baireSpace := by
  have hF := baireFamily_isTopologicalFamilyOn (V := V)
  have hSub := hF.productSubbasis_isSubbasis (inferInstance : IsNonempty (ω : V))
  apply isContinuousMap_of_subbasis (B := productSubbasis (baireFamily : V) (ω : V))
    baireSpace_isTopologicalSpace
  · simpa only [baireSpace_carrier_eq] using baireRowMap_mem hb hn
  · rw [topology_baireSpace, space_baireSpace, productTopology]
  · intro U hU
    exact mem_power_iff.mpr (by
      simpa only [space_baireSpace] using hSub.member_subset_space hU)
  · intro C hC
    obtain ⟨_, m, hm, U, hU, rfl⟩ := (mem_productSubbasis_iff hF).mp hC
    have hbm := range_subset_of_mem_function hb _ (value_mem_range hb (kpair_mem_iff.mpr ⟨hn, hm⟩))
    have hEq : filterPreimage (baireRowMap b n) (Topology.space (baireSpace : V))
        (productCylinder (baireFamily : V) (ω : V) m U) =
        productCylinder (baireFamily : V) (ω : V) (b ‘ ⟨n, m⟩ₖ) U := by
      ext y
      simp only [mem_filterPreimage, mem_productCylinder_iff]
      constructor
      · intro hy
        have hyFun : y ∈ (ω : V) ^ (ω : V) := by
          simpa only [baireSpace_carrier_eq] using hy.1
        refine ⟨by simpa only [space_baireSpace] using hy.1, ?_⟩
        simpa only [baireRowMap_value hb hn hyFun, baireRow_value hb hn hyFun hm] using hy.2.2
      · intro hy
        have hyFun : y ∈ (ω : V) ^ (ω : V) := by
          simpa only [← space_baireSpace, baireSpace_carrier_eq] using hy.1
        refine ⟨by simpa only [space_baireSpace] using hy.1, ?_, ?_⟩
        · rw [baireRowMap_value hb hn hyFun]
          simpa only [← space_baireSpace, baireSpace_carrier_eq] using baireRow_mem hb hn hyFun
        · simpa only [baireRowMap_value hb hn hyFun, baireRow_value hb hn hyFun hm] using hy.2
    rw [hEq, topology_baireSpace, productTopology]
    apply hSub.mem_subbasisTopology
    apply hF.productCylinder_mem_subbasis hbm
    simpa only [baireFamily, constantDiscreteFamily_value _ _ _ hbm,
      constantDiscreteFamily_value _ _ _ hm] using hU

/-- A single pairing supplies continuous row maps and simultaneous
surjectivity onto all sequences of parameters, already in ZF. -/
theorem exists_baire_sequence_coding :
    ∃ b : V, Bijective b ((ω : V) ×ˢ (ω : V)) (ω : V) ∧
      (∀ n ∈ (ω : V), IsContinuousMap (baireRowMap b n) (baireSpace : V) baireSpace) ∧
      ∀ p ∈ ((ω : V) ^ (ω : V)) ^ (ω : V),
        ∃ y ∈ (ω : V) ^ (ω : V), ∀ n ∈ (ω : V), baireRow b n y = p ‘ n := by
  obtain ⟨b, hb⟩ := (prod_cardEQ_self_of_isCardinal_of_ω_subset
    (V := V) isCardinal_ω (subset_refl (ω : V))).exists_bijective
  exact ⟨b, hb, fun _ hn ↦ baireRowMap_continuous hb.mem_function hn,
    fun _ hp ↦ baireRow_simultaneously_surjective hb hp⟩

/-- Choose and pack countably many section parameters in one Baire point.
The relations may vary by index, as needed at limit levels. -/
theorem HasCountableChoice.pack_relationSection_parameters
    (hCC : HasCountableChoice V) {b X A R : V}
    (hb : Bijective b ((ω : V) ×ˢ (ω : V)) (ω : V))
    (hCodes : ∀ n ∈ (ω : V), ∃ z ∈ (ω : V) ^ (ω : V),
      relationSection (R ‘ n) X z = A ‘ n) :
    ∃ y ∈ (ω : V) ^ (ω : V), ∀ n ∈ (ω : V),
      relationSection (R ‘ n) X (baireRow b n y) = A ‘ n := by
  obtain ⟨p, hp, hSections⟩ :=
    hCC.select_relationSection_parameters (CardLE.refl (ω : V)) hCodes
  obtain ⟨y, hy, hRows⟩ := baireRow_simultaneously_surjective hb hp
  exact ⟨y, hy, fun n hn ↦ by rw [hRows n hn]; exact hSections n hn⟩

end LO.FirstOrder.SetTheory
