module

public import Foundation.FirstOrder.SetTheory.UniversalBorelSuccessor

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A union of sections with a possibly different relation in each row. -/
noncomputable def varyingBaireRowUnion (X b Q : V) : V :=
  {p ∈ X ×ˢ ((ω : V) ^ (ω : V));
    ∃ n ∈ (ω : V), ⟨kpair.π₁ p, baireRow b n (kpair.π₂ p)⟩ₖ ∈ Q ‘ n}

@[simp] theorem pair_mem_varyingBaireRowUnion {X b Q x y : V} :
    ⟨x, y⟩ₖ ∈ varyingBaireRowUnion X b Q ↔
      x ∈ X ∧ y ∈ (ω : V) ^ (ω : V) ∧
        ∃ n ∈ (ω : V), ⟨x, baireRow b n y⟩ₖ ∈ Q ‘ n := by
  simp only [varyingBaireRowUnion, mem_sep_iff, kpair_mem_iff, kpair.π₁_kpair, kpair.π₂_kpair]
  tauto

theorem varyingBaireRowUnion_mem_borelSigma {T b Q α : V}
    (hb : b ∈ (ω : V) ^ ((ω : V) ×ˢ (ω : V))) (hα : IsOrdinal α) (hne : α ≠ ∅)
    (hT : IsTopologicalSpace T)
    (hQ : ∀ n ∈ (ω : V), ∃ β ∈ α, Q ‘ n ∈ borelPi (binaryProductSpace T (baireSpace : V)) β) :
    varyingBaireRowUnion (Topology.space T) b Q ∈
      borelSigma (binaryProductSpace T (baireSpace : V)) α := by
  let P := binaryProductSpace T (baireSpace : V)
  let F := fun n ↦ filterPreimage
    (binarySecondMap (Topology.space T) (Topology.space (baireSpace : V))
      (Topology.space (baireSpace : V)) (baireRowMap b n)) (Topology.space P) (Q ‘ n)
  have hFPi (n : V) (hn : n ∈ (ω : V)) : ∃ β ∈ α, F n ∈ borelPi P β := by
    obtain ⟨β, hβ, hQβ⟩ := hQ n hn
    exact ⟨β, hβ, ((baireRowMap_continuous hb hn).binarySecondMap hT
      baireSpace_isTopologicalSpace).borelPi_preimage (hα.of_mem hβ) hQβ⟩
  have hFSub (n : V) (hn : n ∈ (ω : V)) : F n ⊆ Topology.space P := by
    obtain ⟨β, _, hβ⟩ := hFPi n hn
    exact (mem_borelPi.mp hβ).1
  have hRowDef : ℒₛₑₜ-function₁[V] (fun n ↦ baireRowMap b n) :=
    Language.DefinableFunction₂.comp (F := baireRowMap)
      (Language.DefinableFunction.const b) (Language.DefinableFunction.projection 0)
  have hLiftDef : ℒₛₑₜ-function₁[V] (fun n ↦ binarySecondMap (Topology.space T)
      (Topology.space (baireSpace : V)) (Topology.space (baireSpace : V)) (baireRowMap b n)) :=
    Language.DefinableFunction₄.comp (F := binarySecondMap)
      (Language.DefinableFunction.const _) (Language.DefinableFunction.const _)
      (Language.DefinableFunction.const _) hRowDef
  have hFDef : ℒₛₑₜ-function₁[V] F :=
    Language.DefinableFunction₃.comp (F := filterPreimage) hLiftDef
      (Language.DefinableFunction.const _) (Language.DefinableFunction₂.comp (F := value)
        (Language.DefinableFunction.const Q) (Language.DefinableFunction.projection 0))
  obtain ⟨g, hg, hGraph⟩ := graph_exists_mem_function_of_definableFunction
    (ω : V) (℘ (Topology.space P)) F hFDef (fun n hn ↦ mem_power_iff.mpr (hFSub n hn))
  have hPair (x y n : V) (hx : x ∈ Topology.space T)
      (hy : y ∈ (ω : V) ^ (ω : V)) (hn : n ∈ (ω : V)) :
      ⟨x, y⟩ₖ ∈ F n ↔ ⟨x, baireRow b n y⟩ₖ ∈ Q ‘ n := by
    have hyB : y ∈ Topology.space (baireSpace : V) := by simpa only [baireSpace_carrier_eq] using hy
    have hf := (baireRowMap_continuous hb hn).1
    simp only [F, mem_filterPreimage, P, space_binaryProductSpace, kpair_mem_iff,
      binarySecondMap_value hf hx hyB, baireRowMap_value hb hn hy, hx, hyB, true_and]
  have hEq : varyingBaireRowUnion (Topology.space T) b Q = ⋃ˢ range g := by
    ext p
    constructor
    · intro hp
      obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod_iff.mp (mem_sep_iff.mp hp).1
      obtain ⟨_, _, n, hn, hxy⟩ := pair_mem_varyingBaireRowUnion.mp hp
      exact mem_sUnion_iff.mpr ⟨F n, mem_range_of_kpair_mem ((hGraph n hn _).mpr rfl),
        (hPair x y n hx hy hn).mpr hxy⟩
    · intro hp
      obtain ⟨O, hO, hpO⟩ := mem_sUnion_iff.mp hp
      obtain ⟨n, hnO⟩ := mem_range_iff.mp hO
      have hn := (mem_of_mem_functions hg hnO).1
      rw [(hGraph n hn O).mp hnO] at hpO
      have hpProd : p ∈ Topology.space T ×ˢ ((ω : V) ^ (ω : V)) := by
        simpa only [P, space_binaryProductSpace, baireSpace_carrier_eq] using hFSub n hn p hpO
      obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod_iff.mp hpProd
      exact pair_mem_varyingBaireRowUnion.mpr ⟨hx, hy, n, hn, (hPair x y n hx hy hn).mp hpO⟩
  apply (mem_borelSigma_of_nonzero hα hne).mpr
  refine ⟨?_, range g, range_cardLE_omega_of_mem_function_of_cardLE_omega (CardLE.refl _) hg, hEq, ?_⟩
  · simpa only [space_binaryProductSpace, baireSpace_carrier_eq] using
      (show varyingBaireRowUnion (Topology.space T) b Q ⊆ Topology.space T ×ˢ ((ω : V) ^ (ω : V)) from sep_subset)
  · intro O hO
    obtain ⟨n, hnO⟩ := mem_range_iff.mp hO
    have hn := (mem_of_mem_functions hg hnO).1
    obtain ⟨β, hβ, hPi⟩ := hFPi n hn
    exact ⟨β, hβ, (hGraph n hn O).mp hnO ▸ hPi⟩

theorem varyingBaireRowUnion_section_eq {X b Q a y : V}
    (hy : y ∈ (ω : V) ^ (ω : V)) (ha : a ∈ (℘ X) ^ (ω : V))
    (hSections : ∀ n ∈ (ω : V), relationSection (Q ‘ n) X (baireRow b n y) = a ‘ n) :
    relationSection (varyingBaireRowUnion X b Q) X y = ⋃ˢ range a := by
  ext x
  constructor
  · intro hx
    obtain ⟨hxX, _, n, hn, hxn⟩ := pair_mem_varyingBaireRowUnion.mp (mem_relationSection.mp hx).2
    have hxS := mem_relationSection.mpr ⟨hxX, hxn⟩
    rw [hSections n hn] at hxS
    exact mem_sUnion_iff.mpr ⟨a ‘ n, value_mem_range ha hn, hxS⟩
  · intro hx
    obtain ⟨U, hU, hxU⟩ := mem_sUnion_iff.mp hx
    obtain ⟨n, hnU⟩ := mem_range_iff.mp hU
    have hn := (mem_of_mem_functions ha hnU).1
    have hUeq := value_eq_of_kpair_mem ha hnU
    have hxS : x ∈ relationSection (Q ‘ n) X (baireRow b n y) := by
      rw [hSections n hn, hUeq]; exact hxU
    obtain ⟨hxX, hxQ⟩ := mem_relationSection.mp hxS
    exact mem_relationSection.mpr ⟨hxX, pair_mem_varyingBaireRowUnion.mpr ⟨hxX, hy, n, hn, hxQ⟩⟩

private theorem universalBorelPi_fixed_definable (T : V) :
    ℒₛₑₜ-relation[V] (fun β R ↦ IsUniversalBorelPi R T β) := by
  unfold IsUniversalBorelPi
  definability

private theorem empty_mem_borelPi_of_open_subset_first {T β : V}
    (hT : IsTopologicalSpace T) (hOpen : Topology.topology T ⊆ borelSigma T (succ ∅))
    (hβ : IsOrdinal β) : (∅ : V) ∈ borelPi T β := by
  apply mem_borelPi.mpr
  refine ⟨empty_subset _, ?_⟩
  simp only [sdiff_empty]
  exact borelSigma_mono_of_open_subset_first hOpen (by infer_instance) hβ (empty_subset _) _
    (by simpa only [borelSigma_zero] using hT.space_mem_topology)

open Classical in
private theorem conditionalBorelPiece_definable (K T : V) (d level : V → V)
    (hd : ℒₛₑₜ-function₁[V] d) (hl : ℒₛₑₜ-function₁[V] level) :
    ℒₛₑₜ-function₁[V] (fun n ↦ if d n ∈ K ∧ d n ∈ borelPi T (level n) then d n else ∅) := by
  classical
  letI := hd
  letI := hl
  have hh : ℒₛₑₜ-relation[V] (fun z n ↦
    ((d n ∈ K ∧ d n ∈ borelPi T (level n)) ∧ z = d n) ∨
    (¬ (d n ∈ K ∧ d n ∈ borelPi T (level n)) ∧ z = ∅)) := by definability
  apply hh.of_iff
  intro v
  change v 0 = (if d (v 1) ∈ K ∧ d (v 1) ∈ borelPi T (level (v 1)) then d (v 1) else ∅) ↔ _
  split <;> simp_all

/-- Enumerating all earlier levels with countably many slots per level
handles successors and limits uniformly. -/
theorem exists_universal_borelSigma_of_countable_predecessors {T α : V}
    (hCC : HasCountableChoice V) (hT : IsTopologicalSpace T)
    (hOpen : Topology.topology T ⊆ borelSigma T (succ ∅))
    (hα : IsOrdinal α) (hne : α ≠ ∅) (hc : α ≤# (ω : V))
    (hEarlier : ∀ β ∈ α, ∃ R, IsUniversalBorelPi R T β) :
    ∃ R, IsUniversalBorelSigma R T α := by
  classical
  let P := binaryProductSpace T (baireSpace : V)
  obtain ⟨q, hq, hqU⟩ := hCC.select_definable_relation hc
    (Y := ℘ (Topology.space P)) (fun β R ↦ IsUniversalBorelPi R T β)
    (universalBorelPi_fixed_definable T) (by
      intro β hβ
      obtain ⟨R, hR⟩ := hEarlier β hβ
      exact ⟨R, mem_power_iff.mpr (mem_borelPi.mp hR.1).1, hR⟩)
  have hProd : α ×ˢ (ω : V) ≤# (ω : V) :=
    (hc.prod (CardLE.refl _)).trans
      (prod_cardEQ_self_of_isCardinal_of_ω_subset isCardinal_ω (subset_refl _)).le
  have hαne : IsNonempty α := by
    by_contra hh
    apply hne
    apply subset_antisymm
    · intro x hx; exact False.elim (hh ⟨x, hx⟩)
    · exact empty_subset _
  obtain ⟨β₀, hβ₀⟩ := hαne
  obtain ⟨c, hcFun, hcRange⟩ := exists_surjection_of_cardLE
    (show IsNonempty (α ×ˢ (ω : V)) from ⟨⟨β₀, ∅⟩ₖ, kpair_mem_iff.mpr ⟨hβ₀, zero_mem_ω⟩⟩) hProd
  let level := fun n ↦ kpair.π₁ (c ‘ n)
  have hLevel (n : V) (hn : n ∈ (ω : V)) : level n ∈ α := by
    obtain ⟨β, hβ, k, _, he⟩ := mem_prod_iff.mp
      (range_subset_of_mem_function hcFun _ (value_mem_range hcFun hn))
    simp only [level, he, kpair.π₁_kpair]; exact hβ
  obtain ⟨Q, hQ, hQg⟩ := graph_exists_mem_function_of_definableFunction (ω : V)
    (℘ (Topology.space P)) (fun n ↦ q ‘ (level n))
    (Language.DefinableFunction₂.comp (F := value) (Language.DefinableFunction.const q)
      (Language.DefinableFunction₁.comp (F := kpair.π₁)
        (Language.DefinableFunction₂.comp (F := value) (Language.DefinableFunction.const c)
          (Language.DefinableFunction.projection 0))))
    (fun n hn ↦ range_subset_of_mem_function hq _ (value_mem_range hq (hLevel n hn)))
  have hQv (n : V) (hn : n ∈ (ω : V)) : Q ‘ n = q ‘ (level n) :=
    value_eq_of_kpair_mem hQ ((hQg n hn _).mpr rfl)
  have hQU (n : V) (hn : n ∈ (ω : V)) : IsUniversalBorelPi (Q ‘ n) T (level n) :=
    (hQv n hn).symm ▸ hqU _ (hLevel n hn)
  obtain ⟨b, hb, _, _⟩ := exists_baire_sequence_coding (V := V)
  refine ⟨varyingBaireRowUnion (Topology.space T) b Q,
    varyingBaireRowUnion_mem_borelSigma hb.mem_function hα hne hT
      (fun n hn ↦ ⟨level n, hLevel n hn, (hQU n hn).1⟩), ?_⟩
  intro A hA
  obtain ⟨hAX, K, hKc, hAK, hKlevels⟩ := (mem_borelSigma_of_nonzero hα hne).mp hA
  obtain ⟨e, he, hei⟩ := hKc
  have hInv := inverse_mem_function_of_mem_function_of_injective he hei
  have hInvVal (B : V) (hB : B ∈ K) : (inverse e) ‘ (e ‘ B) = B := by
    obtain ⟨k, _, hBk⟩ := exists_of_mem_function he B hB
    rw [value_eq_of_kpair_mem he hBk]
    exact value_eq_of_kpair_mem hInv (kpair_mem_inverse_iff.mpr hBk)
  let d := fun n ↦ (inverse e) ‘ (kpair.π₂ (c ‘ n))
  let D := fun n ↦ if d n ∈ K ∧ d n ∈ borelPi T (level n) then d n else ∅
  have hEmpty (n : V) (hn : n ∈ (ω : V)) : (∅ : V) ∈ borelPi T (level n) :=
    empty_mem_borelPi_of_open_subset_first hT hOpen (hα.of_mem (hLevel n hn))
  have hDPi (n : V) (hn : n ∈ (ω : V)) : D n ∈ borelPi T (level n) := by
    dsimp [D]; split
    · rename_i hh; exact hh.2
    · exact hEmpty n hn
  have hDDef : ℒₛₑₜ-function₁[V] D := by
    have hv : ℒₛₑₜ-function₁[V] (fun n ↦ c ‘ n) :=
      Language.DefinableFunction₂.comp (F := value)
        (Language.DefinableFunction.const c) (Language.DefinableFunction.projection 0)
    exact conditionalBorelPiece_definable K T d level
      (Language.DefinableFunction₂.comp (F := value) (Language.DefinableFunction.const (inverse e))
        (Language.DefinableFunction₁.comp (F := kpair.π₂) hv))
      (Language.DefinableFunction₁.comp (F := kpair.π₁) hv)
  obtain ⟨a, ha, hag⟩ := graph_exists_mem_function_of_definableFunction (ω : V)
    (℘ (Topology.space T)) D hDDef (fun n hn ↦ mem_power_iff.mpr (mem_borelPi.mp (hDPi n hn)).1)
  have hav (n : V) (hn : n ∈ (ω : V)) : a ‘ n = D n :=
    value_eq_of_kpair_mem ha ((hag n hn _).mpr rfl)
  have hUnion : ⋃ˢ range a = A := by
    ext x
    constructor
    · intro hx
      obtain ⟨B, hB, hxB⟩ := mem_sUnion_iff.mp hx
      obtain ⟨n, hnB⟩ := mem_range_iff.mp hB
      have hn := (mem_of_mem_functions ha hnB).1
      rw [(hag n hn B).mp hnB] at hxB
      dsimp [D] at hxB
      split at hxB
      · rename_i hh
        rw [hAK]
        exact mem_sUnion_iff.mpr ⟨d n, hh.1, hxB⟩
      · exact False.elim (not_mem_empty hxB)
    · intro hx
      rw [hAK] at hx
      obtain ⟨B, hB, hxB⟩ := mem_sUnion_iff.mp hx
      obtain ⟨β, hβ, hBβ⟩ := hKlevels B hB
      have hk := range_subset_of_mem_function he _ (value_mem_range he hB)
      have hPair : ⟨β, e ‘ B⟩ₖ ∈ range c := hcRange.symm ▸ kpair_mem_iff.mpr ⟨hβ, hk⟩
      obtain ⟨n, hnPair⟩ := mem_range_iff.mp hPair
      have hn := (mem_of_mem_functions hcFun hnPair).1
      have hcv := value_eq_of_kpair_mem hcFun hnPair
      have hdv : d n = B := by dsimp [d]; rw [hcv, kpair.π₂_kpair, hInvVal B hB]
      have hlv : level n = β := by dsimp [level]; rw [hcv, kpair.π₁_kpair]
      have hDv : D n = B := by simp only [D, hdv, hlv, hB, hBβ, and_self, ite_true]
      exact mem_sUnion_iff.mpr ⟨a ‘ n, value_mem_range ha hn, by rw [hav n hn, hDv]; exact hxB⟩
  obtain ⟨y, hy, hSections⟩ := hCC.pack_relationSection_parameters hb (X := Topology.space T)
    (A := a) (R := Q) (by
      intro n hn
      rw [hav n hn]
      simpa only [baireSpace_carrier_eq] using (hQU n hn).2 _ (hDPi n hn))
  exact ⟨y, by simpa only [baireSpace_carrier_eq] using hy,
    (varyingBaireRowUnion_section_eq hy ha hSections).trans hUnion⟩

private theorem universalBorelSigma_countable_definable (T : V) :
    ℒₛₑₜ-predicate[V] (fun α ↦ α ≤# (ω : V) → ∃ R, IsUniversalBorelSigma R T α) := by
  unfold IsUniversalBorelSigma
  definability

/-- Universal additive sets at every countable ordinal, for any
second-countable space whose opens are countable unions of closed sets. -/
theorem IsSecondCountable.exists_universal_borelSigma_countable {T α : V}
    (hSecond : IsSecondCountable T) (hT : IsTopologicalSpace T)
    (hOpen : Topology.topology T ⊆ borelSigma T (succ ∅))
    (hCC : HasCountableChoice V) (hα : IsOrdinal α) (hc : α ≤# (ω : V)) :
    ∃ R, IsUniversalBorelSigma R T α := by
  have hall : ∀ γ : Ordinal V, γ.val ≤# (ω : V) → ∃ R, IsUniversalBorelSigma R T γ.val := by
    apply transfinite_induction
      (P := fun γ ↦ γ ≤# (ω : V) → ∃ R, IsUniversalBorelSigma R T γ)
      (universalBorelSigma_countable_definable T)
    intro γ ih hγc
    by_cases hz : γ.val = ∅
    · rw [hz]
      exact hSecond.exists_universal_borelSigma_zero hT
    apply exists_universal_borelSigma_of_countable_predecessors hCC hT hOpen γ.ordinal hz hγc
    intro β hβ
    have hβo := γ.ordinal.of_mem hβ
    obtain ⟨R, hR⟩ := ih ⟨β, hβo⟩ (Ordinal.lt_def.mpr hβ)
      ((cardLE_of_subset (γ.ordinal.transitive β hβ)).trans hγc)
    have hP := binaryProductSpace_isTopologicalSpace hT (baireSpace_isTopologicalSpace (V := V))
    have hSub := (borelSets_isSigmaAlgebra (binaryProductSpace T (baireSpace : V))).1.subset_space R
      (hP.borelSigma_subset_borelSets hβo R hR.1)
    exact ⟨_, hR.complement (by simpa only [space_binaryProductSpace] using hSub)⟩
  exact hall ⟨α, hα⟩ hc

/-- The requested Baire-space theorem at every level below omega-one.
Our hierarchy starts with open sets at index zero. -/
theorem baireSpace_exists_universal_borelSigma (hCC : HasCountableChoice V)
    {α : V} (hα : α ∈ hartogs (ω : V)) :
    ∃ R, IsUniversalBorelSigma R (baireSpace : V) α := by
  have hSecond : IsSecondCountable (baireSpace : V) := by
    simpa only [baireMetricSpace_topologicalSpace_eq] using
      (baireMetricSpace_isPolishMetricSpace (V := V)).secondCountable
  exact hSecond.exists_universal_borelSigma_countable baireSpace_isTopologicalSpace
    baireSpace_open_subset_borelSigma_first hCC ((hartogs_isOrdinal (ω : V)).of_mem hα)
    (cardLE_of_mem_hartogs hα)

theorem baireSpace_exists_universal_borelPi (hCC : HasCountableChoice V)
    {α : V} (hα : α ∈ hartogs (ω : V)) :
    ∃ R, IsUniversalBorelPi R (baireSpace : V) α := by
  obtain ⟨R, hR⟩ := baireSpace_exists_universal_borelSigma hCC hα
  have hP := binaryProductSpace_isTopologicalSpace (baireSpace_isTopologicalSpace (V := V))
    (baireSpace_isTopologicalSpace (V := V))
  have hSub := (borelSets_isSigmaAlgebra (binaryProductSpace (baireSpace : V) baireSpace)).1.subset_space R
    (hP.borelSigma_subset_borelSets ((hartogs_isOrdinal (ω : V)).of_mem hα) R hR.1)
  exact ⟨_, hR.complement (by simpa only [space_binaryProductSpace] using hSub)⟩

end LO.FirstOrder.SetTheory
