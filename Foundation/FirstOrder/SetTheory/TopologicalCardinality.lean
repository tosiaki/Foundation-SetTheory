module

public import Foundation.FirstOrder.SetTheory.Topology
public import Foundation.FirstOrder.SetTheory.PerfectTree

@[expose] public section

namespace LO.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- Direct image under an injection gives an injection between power sets.
The graph is obtained by Separation, without any choice principle. -/
lemma CardLE.power {X Y : V} (h : X ≤# Y) : ℘ X ≤# ℘ Y := by
  rcases h with ⟨e, he, heInj⟩
  have hDef : ℒₛₑₜ-function₁[V] (fun A ↦ e “ A) := by definability
  have hMem : ∀ A ∈ ℘ X, (e “ A) ∈ ℘ Y := by
    intro A _hA
    apply mem_power_iff.mpr
    intro y hy
    rcases mem_image_iff.mp hy with ⟨x, _hx, hxy⟩
    exact (mem_of_mem_functions he hxy).2
  rcases graph_exists_mem_function_of_definableFunction
      (℘ X) (℘ Y) (fun A ↦ e “ A) hDef hMem with ⟨f, hf, hGraph⟩
  refine ⟨f, hf, ?_⟩
  intro A B C hAC hBC
  have hA := mem_power_iff.mp (mem_of_mem_functions hf hAC).1
  have hB := mem_power_iff.mp (mem_of_mem_functions hf hBC).1
  have hEq : (e “ A) = (e “ B) :=
    ((hGraph A (mem_of_mem_functions hf hAC).1 C).1 hAC).symm.trans
      ((hGraph B (mem_of_mem_functions hf hBC).1 C).1 hBC)
  have hSub : ∀ P Q : V, P ⊆ X → (e “ P) = (e “ Q) → P ⊆ Q := by
    intro P Q hPX hPQ x hx
    rcases exists_of_mem_function he x (hPX x hx) with ⟨y, _hy, hxy⟩
    have hyQ : y ∈ (e “ Q) := hPQ ▸ mem_image_iff.mpr ⟨x, hx, hxy⟩
    rcases mem_image_iff.mp hyQ with ⟨z, hz, hzy⟩
    exact (heInj x z y hxy hzy).symm ▸ hz
  ext x
  exact ⟨fun hx ↦ hSub A B hA hEq x hx, fun hx ↦ hSub B A hB hEq.symm x hx⟩

/-- The set of all members of a basis containing a given point. -/
noncomputable def basisMembership (B x : V) : V := {U ∈ B ; x ∈ U}

@[simp] lemma mem_basisMembership {B x U : V} :
    U ∈ basisMembership B x ↔ U ∈ B ∧ x ∈ U := by
  simp [basisMembership]

instance basisMembership.definable : ℒₛₑₜ-function₂[V] basisMembership := by
  have hR : ℒₛₑₜ-relation₃[V] (fun S B x ↦ ∀ U : V,
      U ∈ S ↔ U ∈ B ∧ x ∈ U) := by definability
  have hEq : (fun S B x : V ↦ S = basisMembership B x) =
      (fun S B x ↦ ∀ U : V, U ∈ S ↔ U ∈ B ∧ x ∈ U) := by
    funext S B x
    apply propext
    constructor
    · rintro rfl U
      exact mem_basisMembership
    · intro h
      ext U
      exact (h U).trans mem_basisMembership.symm
  change ℒₛₑₜ-relation₃[V] (fun S B x ↦ S = basisMembership B x)
  exact hEq ▸ hR

/-- Hausdorff separation ensures that distinct points have distinct sets of
basis neighborhoods. No choice of a neighborhood for each point is needed. -/
lemma IsBasisFor.eq_of_basisMembership_eq {T B x y : V}
    (hB : IsBasisFor T B) (hHaus : IsHausdorff T)
    (hx : x ∈ Topology.space T) (hy : y ∈ Topology.space T)
    (hEq : basisMembership B x = basisMembership B y) : x = y := by
  by_contra hne
  rcases hHaus.exists_disjoint_open hx hy hne with ⟨U, hU, hxU, W, _hW, hyW, hUW⟩
  rcases hB.exists_subset_of_open hU hxU with ⟨O, hOB, hxO, hOU⟩
  have hOy : O ∈ basisMembership B y := hEq ▸ mem_basisMembership.mpr ⟨hOB, hxO⟩
  have hyUW : y ∈ U ∩ W :=
    mem_inter_iff.mpr ⟨hOU y (mem_basisMembership.mp hOy).2, hyW⟩
  simp [hUW] at hyUW

/-- A Hausdorff space injects into the power set of any of its bases, by
mapping each point to the set of basis elements containing it. -/
lemma IsBasisFor.space_cardLE_power {T B : V}
    (hB : IsBasisFor T B) (hHaus : IsHausdorff T) :
    Topology.space T ≤# ℘ B := by
  have hDef : ℒₛₑₜ-function₁[V] (basisMembership B) := by definability
  have hMem : ∀ x ∈ Topology.space T, basisMembership B x ∈ ℘ B := by
    intro x _hx
    exact mem_power_iff.mpr (fun U hU ↦ (mem_basisMembership.mp hU).1)
  rcases graph_exists_mem_function_of_definableFunction
      (Topology.space T) (℘ B) (basisMembership B) hDef hMem with ⟨f, hf, hGraph⟩
  refine ⟨f, hf, ?_⟩
  intro x y S hxS hyS
  have hx := (mem_of_mem_functions hf hxS).1
  have hy := (mem_of_mem_functions hf hyS).1
  exact hB.eq_of_basisMembership_eq hHaus hx hy
    (((hGraph x hx S).1 hxS).symm.trans ((hGraph y hy S).1 hyS))

/-- In Zermelo set theory (and hence ZF), every second-countable Hausdorff
space has cardinality at most that of Cantor space. This includes the empty space. -/
lemma IsSecondCountable.space_cardLE_cantor {T : V}
    (hCount : IsSecondCountable T) (hHaus : IsHausdorff T) :
    Topology.space T ≤# ((2 : V) ^ (ω : V)) := by
  rcases hCount.exists_countable_basis with ⟨B, hCountB, hB⟩
  exact (hB.space_cardLE_power hHaus).trans
    (hCountB.power.trans (two_pow_cardEQ_power (ω : V)).2)

section PolishCardinality

variable [V ⊧ₘ* 𝗭𝗙]

/-- In ZF, every nonempty perfect subset of a Polish metric space has the
cardinality of Cantor space. -/
lemma IsPolishMetricOn.perfect_cardEQ_cantor {d X A : V}
    (hd : IsPolishMetricOn d X)
    (hA : IsPerfect (metricTopologicalSpace d X) A)
    (hNonempty : IsNonempty A) : A ≋ ((2 : V) ^ (ω : V)) := by
  refine ⟨?_, cantor_cardLE_of_nonempty_perfect_polish hd hA hNonempty⟩
  exact (cardLE_of_subset hA.subset_space).trans
    (hd.secondCountable.space_cardLE_cantor
      (metricTopologicalSpace_isHausdorff hd.isMetricOn))

/-- A nonempty Polish metric space which is perfect in itself has cardinality
`2^ω`. Nonemptiness is essential, since the empty space is perfect in itself. -/
lemma IsPolishMetricOn.space_cardEQ_cantor_of_nonempty_perfect {d X : V}
    (hd : IsPolishMetricOn d X)
    (hPerfect : IsPerfect (metricTopologicalSpace d X) X)
    (hNonempty : IsNonempty X) : X ≋ ((2 : V) ^ (ω : V)) :=
  hd.perfect_cardEQ_cantor hPerfect hNonempty

/-- The stored-metric-space form of the cardinality theorem for nonempty
Polish spaces which are perfect in themselves. -/
lemma IsPolishMetricSpace.space_cardEQ_cantor_of_nonempty_perfect {M : V}
    (hM : IsPolishMetricSpace M)
    (hPerfect : IsPerfect (Metric.topologicalSpace M) (Metric.space M))
    (hNonempty : IsNonempty (Metric.space M)) :
    Metric.space M ≋ ((2 : V) ^ (ω : V)) := by
  exact IsPolishMetricOn.space_cardEQ_cantor_of_nonempty_perfect hM hPerfect hNonempty

/-- A metric space is perfect in itself if every positive-radius ball has a
point different from its center. -/
lemma IsMetricOn.isPerfect_self_of_small_distinct_points {d X : V}
    (hd : IsMetricOn d X)
    (hOther : ∀ x ∈ X, ∀ ε : V, realLT realZero ε →
      ∃ y ∈ X, y ≠ x ∧ realLT (d ‘ ⟨x, y⟩ₖ) ε) :
    IsPerfect (metricTopologicalSpace d X) X := by
  have hT := metricTopologicalSpace_isTopologicalSpace hd
  refine ⟨⟨by simp, ?_⟩, ?_⟩
  · have hDiff : X \ X = (∅ : V) := by ext z; simp
    simpa [hDiff] using hT.empty_mem_topology
  · intro x hx
    refine ⟨by simpa using hx, ?_⟩
    intro U hU
    rcases hU.2 with ⟨O, hO, hxO, hOU⟩
    have hO' : O ∈ basisTopology (metricBasis d X) X := by
      simpa [metricTopology] using hO
    rcases (mem_basisTopology_iff.mp hO').2 x hxO with ⟨B, hB, hxB, hBO⟩
    rcases mem_metricBasis_iff.mp hB with ⟨_, a, ha, r, hr, rfl⟩
    have hax := (mem_metricBall_iff.mp hxB).2
    let ε := realAdd r (realNeg (d ‘ ⟨a, x⟩ₖ))
    have hε : realLT realZero ε :=
      (realLT_iff_realZero_LT_add_neg (hd.value_mem_reals ha hx) hr.2.1).1 hax
    rcases hOther x hx ε hε with ⟨y, hy, hne, hxy⟩
    have hyBall : y ∈ metricBall d X a r :=
      hd.metricBall_subset_of_radius_le_sub ha hx hax (realLE_refl hε.2.1) y
        (mem_metricBall_iff.mpr ⟨hy, hxy⟩)
    refine ⟨y, mem_inter_iff.mpr ⟨hOU y (hBO y hyBall), ?_⟩⟩
    exact mem_sdiff_iff.mpr ⟨hy, by simpa using hne⟩

/-- The real line is perfect in itself: `x + ε/2` is a distinct point in
the ball of radius `ε` centered at `x`. -/
lemma realMetricTopologicalSpace_isPerfect :
    IsPerfect (realMetricTopologicalSpace : V) (reals : V) := by
  suffices h : IsPerfect (metricTopologicalSpace (realDistance : V) (reals : V)) (reals : V) by
    simpa [realMetricTopologicalSpace, Metric.topologicalSpace] using h
  apply (realDistance_isMetricOn (V := V)).isPerfect_self_of_small_distinct_points
  intro x hx ε hε
  let t := realMul ε (realHalf : V)
  have ht : realLT realZero t := realMul_pos hε (realHalf_pos (V := V))
  have hy : realAdd x t ∈ (reals : V) := realAdd_mem_reals hx ht.2.1
  have hlt : realLT x (realAdd x t) := by
    simpa [realAdd_zero_right hx] using realLT_add_left hx ht
  refine ⟨realAdd x t, hy, ?_, ?_⟩
  · intro heq
    exact realLT_irrefl (heq ▸ hlt)
  · rw [(realDistance_isMetricOn (V := V)).symmetry x hx (realAdd x t) hy,
      realDistance_value hy hx, realAdd_add_left_neg hx ht.2.1,
      realAbs_eq_self_of_nonneg (realLE_of_realLT ht)]
    exact realMul_half_lt_self hε

/-- In ZF, the real numbers have the cardinality of Cantor space. -/
lemma reals_cardEQ_cantor : (reals : V) ≋ ((2 : V) ^ (ω : V)) := by
  have hPerfect : IsPerfect (Metric.topologicalSpace (realMetricSpace : V))
      (Metric.space (realMetricSpace : V)) := by
    simpa [realMetricTopologicalSpace] using realMetricTopologicalSpace_isPerfect (V := V)
  simpa using (realMetricSpace_isPolishMetricSpace (V := V)).space_cardEQ_cantor_of_nonempty_perfect
    hPerfect (by simpa using (show IsNonempty (reals : V) from ⟨realZero, realZero_mem_reals⟩))

/-- Coding a sequence by its graph avoids exponentiation identities:
`ω^ω` embeds in `P(ω × ω)`, and `2^ω` embeds in `ω^ω` by inclusion. -/
lemma omega_pow_omega_cardEQ_cantor :
    ((ω : V) ^ (ω : V)) ≋ ((2 : V) ^ (ω : V)) := by
  constructor
  · exact (cardLE_of_subset (function_subset_power_prod (ω : V) (ω : V))).trans
      ((omega_prod_cardLE_omega (V := V)).power.trans (two_pow_cardEQ_power (ω : V)).2)
  · apply cardLE_of_subset
    apply function_subset_function_of_subset
    intro n hn
    rcases (mem_two_iff n).mp hn with rfl | rfl <;> simp

omit [V ⊧ₘ* 𝗭𝗙] in
/-- A countable product of the constant discrete space on `X` has carrier `X^ω`. -/
lemma productSpace_constantDiscreteFamily_omega (X : V) :
    productSpace (constantDiscreteFamily X (ω : V)) (ω : V) = X ^ (ω : V) := by
  have hUnion : indexedSpaceUnion (constantDiscreteFamily X (ω : V)) (ω : V) = X := by
    ext x
    constructor
    · intro hx
      rcases (mem_indexedSpaceUnion_iff.mp hx).2 with ⟨i, hi, hxi⟩
      simpa [constantDiscreteFamily_value X (ω : V) i hi] using hxi
    · intro hx
      apply (constantDiscreteFamily_isTopologicalFamilyOn X (ω : V)).mem_indexedSpaceUnion
        (i := 0) zero_mem_ω
      simpa using hx
  ext f
  rw [mem_productSpace_iff, hUnion]
  constructor
  · exact And.left
  · intro hf
    refine ⟨hf, ?_⟩
    intro i hi
    have hfi := range_subset_of_mem_function hf _ (value_mem_range hf hi)
    simpa [constantDiscreteFamily_value X (ω : V) i hi] using hfi

/-- In ZF, the carrier of Baire space has the cardinality of Cantor space. -/
lemma baireSpace_cardEQ_cantor :
    Topology.space (baireSpace : V) ≋ ((2 : V) ^ (ω : V)) := by
  rw [space_baireSpace, baireFamily, productSpace_constantDiscreteFamily_omega]
  exact omega_pow_omega_cardEQ_cantor

end PolishCardinality

end LO.FirstOrder.SetTheory
