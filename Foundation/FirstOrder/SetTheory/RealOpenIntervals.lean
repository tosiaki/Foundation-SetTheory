module

public import Foundation.FirstOrder.SetTheory.Topology
public import Foundation.FirstOrder.SetTheory.RealHalfOpenIntervals

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A bounded open interval of internal Dedekind real numbers. -/
noncomputable def realOpenInterval (a b : V) : V :=
  {x ∈ (reals : V); realLT a x ∧ realLT x b}

omit [V ⊧ₘ* 𝗭𝗙] in
@[simp] theorem mem_realOpenInterval {a b x : V} :
    x ∈ realOpenInterval a b ↔ x ∈ (reals : V) ∧ realLT a x ∧ realLT x b := mem_sep_iff

instance realOpenInterval.definable : ℒₛₑₜ-function₂[V] realOpenInterval := by
  have hd : ℒₛₑₜ-relation₃[V] (fun I a b ↦ ∀ x,
    x ∈ I ↔ x ∈ (reals : V) ∧ realLT a x ∧ realLT x b) := by definability
  apply hd.of_iff
  intro v
  change v 0 = realOpenInterval (v 1) (v 2) ↔ _
  simp only [mem_ext_iff, mem_realOpenInterval]

omit [V ⊧ₘ* 𝗭𝗙] in
theorem realOpenInterval_subset_reals (a b : V) : realOpenInterval a b ⊆ (reals : V) :=
  fun _ hx ↦ (mem_realOpenInterval.mp hx).1

theorem realOpenInterval_mem_topology (a b : V) :
    realOpenInterval a b ∈ Topology.topology (realMetricTopologicalSpace : V) := by
  simp only [realMetricTopologicalSpace, Metric.topologicalSpace,
    Metric.distance_realMetricSpace, Metric.space_realMetricSpace,
    topology_metricTopologicalSpace, metricTopology]
  refine mem_basisTopology_iff.mpr ⟨realOpenInterval_subset_reals a b, ?_⟩
  intro x hxI
  obtain ⟨hx, hax, hxb⟩ := mem_realOpenInterval.mp hxI
  have ha : a ∈ (reals : V) := hax.1
  have hb : b ∈ (reals : V) := hxb.2.1
  let δ := realMin (realAdd x (realNeg a)) (realAdd b (realNeg x))
  have hLowerPos : realLT realZero (realAdd x (realNeg a)) :=
    (realLT_iff_realZero_LT_add_neg ha hx).mp hax
  have hUpperPos : realLT realZero (realAdd b (realNeg x)) :=
    (realLT_iff_realZero_LT_add_neg hx hb).mp hxb
  have hδ : realLT realZero δ := realMin_pos hLowerPos hUpperPos
  have hδR : δ ∈ (reals : V) := hδ.2.1
  have hδLower : realLE δ (realAdd x (realNeg a)) :=
    realMin_le_left hLowerPos.2.1 hUpperPos.2.1
  have hδUpper : realLE δ (realAdd b (realNeg x)) :=
    realMin_le_right hLowerPos.2.1 hUpperPos.2.1
  have hLowerMargin : realLE (realAdd a δ) x := by
    simpa only [realAdd_comm hδR ha, realAdd_neg_add_right hx ha] using
      realLE_add_right hδLower ha
  have hUpperMargin : realLE (realAdd x δ) b := by
    simpa only [realAdd_comm hδR hx, realAdd_neg_add_right hb hx] using
      realLE_add_right hδUpper hx
  have hMetric : IsMetricOn (realDistance : V) (reals : V) := realDistance_isMetricOn
  refine ⟨metricBall (realDistance : V) (reals : V) x δ,
    metricBall_mem_basis hx hδ, hMetric.mem_metricBall_self hx hδ, ?_⟩
  intro y hyBall
  obtain ⟨hy, hDist⟩ := mem_metricBall_iff.mp hyBall
  have hAbs : realLT (realAbs (realAdd x (realNeg y))) δ := by
    simpa only [realDistance_value hx hy] using hDist
  have hAbsRev : realLT (realAbs (realAdd y (realNeg x))) δ := by
    have hDistRev : realLT ((realDistance : V) ‘ ⟨y, x⟩ₖ) δ := by
      simpa only [hMetric.symmetry y hy x hx] using hDist
    simpa only [realDistance_value hy hx] using hDistRev
  have hxy : realLT x (realAdd y δ) := realLT_of_realAbs_add_neg_lt_right hx hy hδR hAbs
  have hyx : realLT y (realAdd x δ) := realLT_of_realAbs_add_neg_lt_right hy hx hδR hAbsRev
  have hShift : realLT (realAdd a δ) (realAdd y δ) :=
    realLT_of_realLE_of_realLT hLowerMargin hxy
  have hay : realLT a y := by
    simpa only [realAdd_add_right_neg ha hδR, realAdd_add_right_neg hy hδR] using
      realLT_add_right hShift (realNeg_mem_reals hδR)
  exact mem_realOpenInterval.mpr ⟨hy, hay, realLT_of_realLT_of_realLE hyx hUpperMargin⟩

omit [V ⊧ₘ* 𝗭𝗙] in
theorem realOpenInterval_subset_realHalfOpenInterval (a b : V) :
    realOpenInterval a b ⊆ realHalfOpenInterval a b := by
  intro x hx
  obtain ⟨hxR, hax, hxb⟩ := mem_realOpenInterval.mp hx
  exact mem_realHalfOpenInterval.mpr ⟨hxR, realLE_of_realLT hax, hxb⟩

omit [V ⊧ₘ* 𝗭𝗙] in
theorem realHalfOpenInterval_subset_realOpenInterval {a b l u : V}
    (hla : realLT l a) (hbu : realLE b u) :
    realHalfOpenInterval a b ⊆ realOpenInterval l u := by
  intro x hx
  obtain ⟨hxR, hax, hxb⟩ := mem_realHalfOpenInterval.mp hx
  exact mem_realOpenInterval.mpr
    ⟨hxR, realLT_of_realLT_of_realLE hla hax, realLT_of_realLT_of_realLE hxb hbu⟩

/-- A positive uniform endpoint displacement gives an explicit open
enlargement of a half-open interval. Tuple-level endpoint construction is
handled separately by definable replacement. -/
theorem realHalfOpenInterval_subset_pos_expansion {a b ε : V}
    (ha : a ∈ (reals : V)) (hb : b ∈ (reals : V)) (hε : realLT realZero ε) :
    realHalfOpenInterval a b ⊆
      realOpenInterval (realAdd a (realNeg ε)) (realAdd b ε) := by
  have hεR : ε ∈ (reals : V) := hε.2.1
  have hNeg : realNeg ε ∈ (reals : V) := realNeg_mem_reals hεR
  have hNegLt : realLT (realNeg ε) realZero := by
    simpa only [realAdd_zero_left hNeg, realAdd_right_neg hεR] using
      realLT_add_right hε hNeg
  have hLower : realLT (realAdd a (realNeg ε)) a := by
    simpa only [realAdd_zero_right ha] using realLT_add_left ha hNegLt
  have hUpper : realLE b (realAdd b ε) := by
    apply realLE_of_realLT
    simpa only [realAdd_zero_right hb] using realLT_add_left hb hε
  exact realHalfOpenInterval_subset_realOpenInterval hLower hUpper

end LO.FirstOrder.SetTheory
