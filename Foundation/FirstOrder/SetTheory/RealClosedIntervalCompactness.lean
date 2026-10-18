module

public import Foundation.FirstOrder.SetTheory.CompactTopology

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A bounded closed real interval, including reversed and coincident
endpoints. Its points and endpoints are internal Dedekind reals. -/
noncomputable def realClosedInterval (a b : V) : V :=
  {x ∈ (reals : V); realLE a x ∧ realLE x b}

omit [V ⊧ₘ* 𝗭𝗙] in
@[simp] theorem mem_realClosedInterval {a b x : V} :
    x ∈ realClosedInterval a b ↔ x ∈ (reals : V) ∧ realLE a x ∧ realLE x b :=
  mem_sep_iff

instance realClosedInterval.definable : ℒₛₑₜ-function₂[V] realClosedInterval := by
  have hd : ℒₛₑₜ-relation₃[V] (fun I a b ↦ ∀ x,
    x ∈ I ↔ x ∈ (reals : V) ∧ realLE a x ∧ realLE x b) := by definability
  apply hd.of_iff
  intro v
  change v 0 = realClosedInterval (v 1) (v 2) ↔ _
  simp only [mem_ext_iff, mem_realClosedInterval]

omit [V ⊧ₘ* 𝗭𝗙] in
theorem realClosedInterval_subset_reals (a b : V) :
    realClosedInterval a b ⊆ (reals : V) :=
  fun _ hx ↦ (mem_realClosedInterval.mp hx).1

omit [V ⊧ₘ* 𝗭𝗙] in
theorem realClosedInterval_eq_empty_of_not_le {a b : V} (hab : ¬ realLE a b) :
    realClosedInterval a b = ∅ := by
  ext x
  constructor
  · intro hx
    have hh := mem_realClosedInterval.mp hx
    exact False.elim (hab (realLE_trans hh.2.1 hh.2.2))
  · intro hx
    exact False.elim (not_mem_empty hx)

omit [V ⊧ₘ* 𝗭𝗙] in
theorem realClosedInterval_self {a : V} (ha : a ∈ (reals : V)) :
    realClosedInterval a a = {a} := by
  ext x
  constructor
  · intro hx
    have hh := mem_realClosedInterval.mp hx
    exact mem_singleton_iff.mpr (realLE_antisymm hh.2.2 hh.2.1)
  · intro hx
    have he := mem_singleton_iff.mp hx
    subst x
    exact mem_realClosedInterval.mpr ⟨ha, realLE_refl ha, realLE_refl ha⟩

/-- Ordered intervals can be joined at any overlap point. -/
theorem realClosedInterval_subset_union_of_overlap {a c l r t : V}
    (hlt : realLE l t) (hcr : realLE c r) :
    realClosedInterval a c ⊆ realClosedInterval a t ∪ realClosedInterval l r := by
  intro x hx
  obtain ⟨hxR, hax, hxc⟩ := mem_realClosedInterval.mp hx
  rcases realLE_total hxR hlt.2.1 with hxt | htx
  · exact mem_union_iff.mpr (Or.inl (mem_realClosedInterval.mpr ⟨hxR, hax, hxt⟩))
  · exact mem_union_iff.mpr (Or.inr (mem_realClosedInterval.mpr
      ⟨hxR, realLE_trans hlt htx, realLE_trans hxc hcr⟩))

/-- Every open real neighborhood contains a nondegenerate closed interval
around its point. A half-radius interval fits inside a centered open ball. -/
theorem realMetricTopology_exists_closedInterval {U x : V}
    (hU : U ∈ Topology.topology (realMetricTopologicalSpace : V)) (hxU : x ∈ U) :
    ∃ l r : V, realLT l x ∧ realLT x r ∧ realClosedInterval l r ⊆ U := by
  have hMetric : IsMetricOn (realDistance : V) (reals : V) := realDistance_isMetricOn
  have hx : x ∈ (reals : V) := by
    simpa using realMetricTopologicalSpace_isTopologicalSpace.member_subset_space hU x hxU
  have hBasis : IsBasisFor (metricTopologicalSpace (realDistance : V) (reals : V))
      (metricBasis (realDistance : V) (reals : V)) := by
    refine ⟨by simpa using hMetric.metricBasis_isBasis, ?_⟩
    simp [metricTopology]
  have hU' : U ∈ Topology.topology (metricTopologicalSpace (realDistance : V) (reals : V)) := by
    simpa [realMetricTopologicalSpace, Metric.topologicalSpace] using hU
  obtain ⟨B, hB, hxB, hBU⟩ := hBasis.exists_subset_of_open hU' hxU
  obtain ⟨_, z, hz, ε, hε, hBeq⟩ := mem_metricBasis_iff.mp hB
  have hxBall : x ∈ metricBall (realDistance : V) (reals : V) z ε := hBeq ▸ hxB
  have hzx := (mem_metricBall_iff.mp hxBall).2
  let δ := realAdd ε (realNeg ((realDistance : V) ‘ ⟨z, x⟩ₖ))
  have hδ : realLT realZero δ :=
    (realLT_iff_realZero_LT_add_neg (hMetric.value_mem_reals hz hx) hε.2.1).mp hzx
  have hδBall : metricBall (realDistance : V) (reals : V) x δ ⊆ B := by
    rw [hBeq]
    exact hMetric.metricBall_subset_of_radius_le_sub hz hx hzx (realLE_refl hδ.2.1)
  let q := realMul δ (realHalf : V)
  have hqPos : realLT realZero q := realMul_pos hδ realHalf_pos
  have hq : q ∈ (reals : V) := hqPos.2.1
  have hqδ : realLT q δ := realMul_half_lt_self hδ
  let l := realAdd x (realNeg q)
  let r := realAdd x q
  have hnegq : realNeg q ∈ (reals : V) := realNeg_mem_reals hq
  have hnegq0 : realLT (realNeg q) realZero := by
    simpa [realAdd_zero_left hnegq, realAdd_right_neg hq] using
      realLT_add_right hqPos hnegq
  have hlx : realLT l x := by
    simpa only [realAdd_zero_right hx] using realLT_add_left hx hnegq0
  have hxr : realLT x r := by
    simpa only [realAdd_zero_right hx] using realLT_add_left hx hqPos
  refine ⟨l, r, hlx, hxr, ?_⟩
  intro y hy
  obtain ⟨hyR, hly, hyr⟩ := mem_realClosedInterval.mp hy
  have hyxq : realLE (realAdd y (realNeg x)) q := by
    simpa only [r, realAdd_add_left_neg hx hq] using
      realLE_add_right hyr (realNeg_mem_reals hx)
  have hxyplus : realLE x (realAdd y q) := by
    simpa only [l, realAdd_neg_add_right hx hq] using realLE_add_right hly hq
  have hxyq : realLE (realAdd x (realNeg y)) q := by
    simpa only [realAdd_add_left_neg hyR hq] using
      realLE_add_right hxyplus (realNeg_mem_reals hyR)
  have hAbs : realLT (realAbs (realAdd x (realNeg y))) δ :=
    realAbs_add_neg_lt_of_bounds hx hyR (realLT_of_realLE_of_realLT hxyq hqδ)
      (realLT_of_realLE_of_realLT hyxq hqδ)
  have hyBall : y ∈ metricBall (realDistance : V) (reals : V) x δ := by
    apply mem_metricBall_iff.mpr
    exact ⟨hyR, by simpa only [realDistance_value hx hyR] using hAbs⟩
  exact hBU y (hδBall y hyBall)

/-- A bounded closed interval of internal real numbers is compact. The
proof takes the supremum of endpoints reachable by a finite subcover and
extends coverage using one open neighborhood of that supremum. It uses ZF
and does not require any internal choice principle. -/
theorem realClosedInterval_isCompactSubset {a b : V}
    (ha : a ∈ (reals : V)) (hb : b ∈ (reals : V)) :
    IsCompactSubset (realMetricTopologicalSpace : V) (realClosedInterval a b) := by
  classical
  by_cases hab : realLE a b
  swap
  · rw [realClosedInterval_eq_empty_of_not_le hab]
    exact IsCompactSubset.empty _
  refine ⟨by simpa using realClosedInterval_subset_reals (V := V) a b, ?_⟩
  intro C hC hCover
  let S : V := {c ∈ realClosedInterval a b;
    ∃ D : V, D ⊆ C ∧ IsFinite D ∧ realClosedInterval a c ⊆ ⋃ˢ D}
  have haI : a ∈ realClosedInterval a b :=
    mem_realClosedInterval.mpr ⟨ha, realLE_refl ha, hab⟩
  obtain ⟨Oa, hOa, haOa⟩ := mem_sUnion_iff.mp (hCover a haI)
  have haS : a ∈ S := by
    refine mem_sep_iff.mpr ⟨haI, {Oa},
      fun U hU ↦ (mem_singleton_iff.mp hU).symm ▸ hOa, IsFinite.singleton Oa, ?_⟩
    intro x hx
    have hxa : x = a := by
      have hh := mem_realClosedInterval.mp hx
      exact realLE_antisymm hh.2.2 hh.2.1
    exact mem_sUnion_iff.mpr ⟨Oa, mem_singleton_iff.mpr rfl, hxa.symm ▸ haOa⟩
  have hUpperB : IsUpperBound S b := by
    refine ⟨hb, ?_⟩
    intro c hc
    exact (mem_realClosedInterval.mp (mem_sep_iff.mp hc).1).2.2
  obtain ⟨s, hSup⟩ := exists_isLeastUpperBound_of_exists_mem_of_boundedAbove
    (V := V) ⟨a, haS⟩ ⟨b, hUpperB⟩
  have hs : s ∈ (reals : V) := hSup.1.1
  have has : realLE a s := hSup.1.2 a haS
  have hsb : realLE s b := hSup.2 b hUpperB
  have hsI : s ∈ realClosedInterval a b := mem_realClosedInterval.mpr ⟨hs, has, hsb⟩
  obtain ⟨O, hOC, hsO⟩ := mem_sUnion_iff.mp (hCover s hsI)
  obtain ⟨l, r, hls, hsr, hIntervalO⟩ :=
    realMetricTopology_exists_closedInterval (hC O hOC) hsO
  have hExists : ∃ t ∈ S, realLT l t := by
    by_contra hNot
    have hUpperL : IsUpperBound S l := by
      refine ⟨hls.1, ?_⟩
      intro t ht
      have htR : t ∈ (reals : V) :=
        (mem_realClosedInterval.mp (mem_sep_iff.mp ht).1).1
      rcases realLT_trichotomy hls.1 htR with he | hlt | htl
      · subst t
        exact realLE_refl hls.1
      · exact False.elim (hNot ⟨t, ht, hlt⟩)
      · exact realLE_of_realLT htl
    have hsl : realLE s l := hSup.2 l hUpperL
    have he : l = s := realLE_antisymm (realLE_of_realLT hls) hsl
    exact ((ssubset_def).mp hls.2.2).2 he
  obtain ⟨t, htS, hlt⟩ := hExists
  obtain ⟨_, D, hDC, hD, hCoverD⟩ := mem_sep_iff.mp htS
  have hExtend (c : V) (hcr : realLE c r) :
      ∃ E : V, E ⊆ C ∧ IsFinite E ∧ realClosedInterval a c ⊆ ⋃ˢ E := by
    have hFin : IsFinite (insert O D) := by
      have he : insert O D = {O} ∪ D := by
        ext U
        simp
      rw [he]
      exact (IsFinite.singleton O).union hD
    refine ⟨insert O D,
      fun U hU ↦ (mem_insert.mp hU).elim (fun he ↦ he.symm ▸ hOC) (hDC U), hFin, ?_⟩
    intro x hx
    have hxUnion := realClosedInterval_subset_union_of_overlap (realLE_of_realLT hlt) hcr x hx
    rcases mem_union_iff.mp hxUnion with hxt | hxInterval
    · obtain ⟨U, hUD, hxU⟩ := mem_sUnion_iff.mp (hCoverD x hxt)
      exact mem_sUnion_iff.mpr ⟨U, mem_insert.mpr (Or.inr hUD), hxU⟩
    · exact mem_sUnion_iff.mpr ⟨O, mem_insert.mpr (Or.inl rfl), hIntervalO x hxInterval⟩
  rcases realLE_total hb hsr.2.1 with hbr | hrb
  · exact hExtend b hbr
  · have har : realLE a r := realLE_of_realLT (realLT_of_realLE_of_realLT has hsr)
    have hrS : r ∈ S := mem_sep_iff.mpr
      ⟨mem_realClosedInterval.mpr ⟨hsr.2.1, har, hrb⟩, hExtend r (realLE_refl hsr.2.1)⟩
    have hrs : realLE r s := hSup.1.2 r hrS
    have he : s = r := realLE_antisymm (realLE_of_realLT hsr) hrs
    exact False.elim (((ssubset_def).mp hsr.2.2).2 he)

end LO.FirstOrder.SetTheory
