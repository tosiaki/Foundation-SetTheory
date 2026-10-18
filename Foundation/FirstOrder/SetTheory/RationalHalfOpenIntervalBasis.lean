module

public import Foundation.FirstOrder.SetTheory.RealHalfOpenIntervals
public import Foundation.FirstOrder.SetTheory.RealClosedIntervalCompactness

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Bounded half-open intervals with rational endpoints, represented as
internal Dedekind reals. Reversed and coincident endpoints are allowed. -/
noncomputable def rationalRealHalfOpenIntervals : V :=
  {U ∈ ℘ (reals : V); ∃ p ∈ (rationals : V), ∃ q ∈ (rationals : V),
    U = realHalfOpenInterval (realOfRational p) (realOfRational q)}

omit [V ⊧ₘ* 𝗭𝗙] in
@[simp] theorem mem_rationalRealHalfOpenIntervals {U : V} :
    U ∈ (rationalRealHalfOpenIntervals : V) ↔
      ∃ p ∈ (rationals : V), ∃ q ∈ (rationals : V),
        U = realHalfOpenInterval (realOfRational p) (realOfRational q) := by
  simp only [rationalRealHalfOpenIntervals, mem_sep_iff, mem_power_iff]
  constructor
  · exact fun h ↦ h.2
  · rintro ⟨p, hp, q, hq, rfl⟩
    exact ⟨fun x hx ↦ (mem_realHalfOpenInterval.mp hx).1, p, hp, q, hq, rfl⟩

instance rationalRealHalfOpenIntervals.definable :
    ℒₛₑₜ-predicate[V] (· = (rationalRealHalfOpenIntervals : V)) := by
  have hd : ℒₛₑₜ-predicate[V] (fun B ↦ ∀ U, U ∈ B ↔
    ∃ p ∈ (rationals : V), ∃ q ∈ (rationals : V),
      U = realHalfOpenInterval (realOfRational p) (realOfRational q)) := by definability
  apply hd.of_iff
  intro v
  change v = (rationalRealHalfOpenIntervals : V) ↔ _
  simp only [mem_ext_iff, mem_rationalRealHalfOpenIntervals]

/-- Every ordinary real-open neighborhood has a rational half-open interval
containing its point and lying inside it. Such intervals are used as a
countable network; they are not asserted to be ordinary real-open sets. -/
theorem realMetricTopology_refines_rationalRealHalfOpenIntervals {U x : V}
    (hU : U ∈ Topology.topology (realMetricTopologicalSpace : V)) (hxU : x ∈ U) :
    ∃ J ∈ (rationalRealHalfOpenIntervals : V), x ∈ J ∧ J ⊆ U := by
  obtain ⟨l, r, hlx, hxr, hClosed⟩ := realMetricTopology_exists_closedInterval hU hxU
  obtain ⟨p, hp, hlp, hpx⟩ := exists_rational_between_reals hlx
  obtain ⟨q, hq, hxq, hqr⟩ := exists_rational_between_reals hxr
  refine ⟨realHalfOpenInterval (realOfRational p) (realOfRational q),
    mem_rationalRealHalfOpenIntervals.mpr ⟨p, hp, q, hq, rfl⟩,
    mem_realHalfOpenInterval.mpr ⟨hpx.2.1, realLE_of_realLT hpx, hxq⟩, ?_⟩
  intro y hy
  obtain ⟨hyR, hpy, hyq⟩ := mem_realHalfOpenInterval.mp hy
  exact hClosed y (mem_realClosedInterval.mpr ⟨hyR,
    realLE_trans (realLE_of_realLT hlp) hpy,
    realLE_of_realLT (realLT_trans hyq hqr)⟩)

/-- Rational half-open intervals are closed under intersections. The
selected endpoints are simply the maximum lower and minimum upper endpoint,
so no endpoint-choice principle is involved. -/
theorem rationalRealHalfOpenIntervals_inter_mem {U W : V}
    (hU : U ∈ (rationalRealHalfOpenIntervals : V))
    (hW : W ∈ (rationalRealHalfOpenIntervals : V)) :
    U ∩ W ∈ (rationalRealHalfOpenIntervals : V) := by
  obtain ⟨p, hp, q, hq, rfl⟩ := mem_rationalRealHalfOpenIntervals.mp hU
  obtain ⟨r, hr, s, hs, rfl⟩ := mem_rationalRealHalfOpenIntervals.mp hW
  have hpR := realOfRational_mem_reals hp
  have hqR := realOfRational_mem_reals hq
  have hrR := realOfRational_mem_reals hr
  have hsR := realOfRational_mem_reals hs
  have hLower : ∃ t ∈ (rationals : V),
      realOfRational p ∪ realOfRational r = realOfRational t := by
    rcases realLE_total hpR hrR with hpr | hrp
    · refine ⟨r, hr, ?_⟩
      ext z
      simp only [mem_union_iff]
      exact ⟨fun hz ↦ hz.elim (hpr.2.2 z) id, Or.inr⟩
    · refine ⟨p, hp, ?_⟩
      ext z
      simp only [mem_union_iff]
      exact ⟨fun hz ↦ hz.elim id (hrp.2.2 z), Or.inl⟩
  have hUpper : ∃ t ∈ (rationals : V),
      realOfRational q ∩ realOfRational s = realOfRational t := by
    rcases realLE_total hqR hsR with hqs | hsq
    · refine ⟨q, hq, ?_⟩
      ext z
      simp only [mem_inter_iff]
      exact ⟨fun hz ↦ hz.1, fun hz ↦ ⟨hz, hqs.2.2 z hz⟩⟩
    · refine ⟨s, hs, ?_⟩
      ext z
      simp only [mem_inter_iff]
      exact ⟨fun hz ↦ hz.2, fun hz ↦ ⟨hsq.2.2 z hz, hz⟩⟩
  obtain ⟨t, ht, hLower⟩ := hLower
  obtain ⟨u, hu, hUpper⟩ := hUpper
  rw [realHalfOpenInterval_inter hpR hqR hrR hsR, hLower, hUpper]
  exact mem_rationalRealHalfOpenIntervals.mpr ⟨t, ht, u, hu, rfl⟩

/-- The rational half-open intervals form an internal basis on the real
carrier. Its combinatorial basis property is separate from openness in the
ordinary metric topology. -/
theorem rationalRealHalfOpenIntervals_isBasisOn :
    IsBasisOn (rationalRealHalfOpenIntervals : V) (reals : V) := by
  refine ⟨sep_subset, ?_, ?_⟩
  · intro x hx
    have hRealOpen : (reals : V) ∈ Topology.topology (realMetricTopologicalSpace : V) := by
      simpa only [space_realMetricTopologicalSpace] using
        (realMetricTopologicalSpace_isTopologicalSpace (V := V)).space_mem_topology
    obtain ⟨J, hJ, hxJ, _⟩ := realMetricTopology_refines_rationalRealHalfOpenIntervals hRealOpen hx
    exact ⟨J, hJ, hxJ⟩
  · intro U hU W hW x hx
    exact ⟨U ∩ W, rationalRealHalfOpenIntervals_inter_mem hU hW, hx, subset_refl _⟩

/-- A definable image of pairs of rationals makes the interval family
countable in ZF, without selecting endpoints for each interval. -/
theorem rationalRealHalfOpenIntervals_cardLE_omega :
    (rationalRealHalfOpenIntervals : V) ≤# (ω : V) := by
  obtain ⟨g, hg, hGraph⟩ := graph_exists_mem_function_of_definableFunction
    ((rationals : V) ×ˢ (rationals : V)) rationalRealHalfOpenIntervals
    (fun t ↦ realHalfOpenInterval (realOfRational (kpair.π₁ t))
      (realOfRational (kpair.π₂ t))) (by definability) (by
      intro t ht
      obtain ⟨p, hp, q, hq, rfl⟩ := mem_prod_iff.mp ht
      simp only [kpair.π₁_kpair, kpair.π₂_kpair]
      exact mem_rationalRealHalfOpenIntervals.mpr ⟨p, hp, q, hq, rfl⟩)
  have hRange : range g = (rationalRealHalfOpenIntervals : V) := by
    apply subset_antisymm (range_subset_of_mem_function hg)
    intro J hJ
    obtain ⟨p, hp, q, hq, rfl⟩ := mem_rationalRealHalfOpenIntervals.mp hJ
    apply mem_range_of_kpair_mem
    exact (hGraph ⟨p, q⟩ₖ (kpair_mem_iff.mpr ⟨hp, hq⟩) _).mpr (by
      simp only [kpair.π₁_kpair, kpair.π₂_kpair])
  rw [← hRange]
  exact range_cardLE_omega_of_mem_function_of_cardLE_omega
    (prod_cardLE_omega_of_cardLE_omega rationals_cardEQ_omega.le rationals_cardEQ_omega.le) hg

end LO.FirstOrder.SetTheory
