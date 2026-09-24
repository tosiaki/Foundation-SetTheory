module

public import Foundation.FirstOrder.SetTheory.SmallSubsetClubTails
public import Foundation.FirstOrder.SetTheory.StationaryCofinalMatrix
public import Foundation.FirstOrder.SetTheory.FiniteSetInduction

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Nonempty directedness for inclusion. Equivalently, a union of two members
is contained in a member of the family. -/
def IsInclusionDirected (H : V) : Prop :=
  IsNonempty H ∧ ∀ a ∈ H, ∀ b ∈ H, ∃ c ∈ H, a ⊆ c ∧ b ⊆ c

instance IsInclusionDirected.definable : ℒₛₑₜ-predicate[V] IsInclusionDirected := by
  unfold IsInclusionDirected
  definability

theorem IsInclusionDirected.finite_upper_bound {H A : V} (hH : IsInclusionDirected H)
    (hA : IsFinite A) (hAH : A ⊆ H) : ∃ b ∈ H, ⋃ˢ A ⊆ b := by
  have h := finiteSet_induction (P := fun A : V ↦ A ⊆ H → ∃ b ∈ H, ⋃ˢ A ⊆ b)
    (by definability) (by
      intro _
      obtain ⟨b, hb⟩ := hH.1
      exact ⟨b, hb, by simp⟩) (by
      intro a A ih hs
      obtain ⟨b, hb, hub⟩ := ih (fun x hx ↦ hs x (mem_insert.mpr (Or.inr hx)))
      obtain ⟨c, hc, hac, hbc⟩ := hH.2 a (hs a (mem_insert.mpr (Or.inl rfl))) b hb
      refine ⟨c, hc, fun x hx ↦ ?_⟩
      obtain ⟨y, hy, hxy⟩ := mem_sUnion_iff.mp hx
      rcases mem_insert.mp hy with he | hy
      · exact hac x (he ▸ hxy)
      · exact hbc x (hub x (mem_sUnion_iff.mpr ⟨y, hy, hxy⟩))) hA
  exact h hAH

theorem IsInclusionDirected.sUnion_mem_of_finite {H : V} (hH : IsInclusionDirected H)
    (hFin : IsFinite H) : ⋃ˢ H ∈ H := by
  obtain ⟨b, hb, hUb⟩ := hH.finite_upper_bound hFin (subset_refl H)
  exact (subset_antisymm hUb (subset_sUnion_of_mem hb)).symm ▸ hb

theorem IsInclusionDirected.exists_upper_function (hAC : HasChoice V) {H : V}
    (hH : IsInclusionDirected H) :
    ∃ q ∈ H ^ (H ×ˢ H), ∀ a ∈ H, ∀ b ∈ H, a ⊆ q ‘ ⟨a,b⟩ₖ ∧ b ⊆ q ‘ ⟨a,b⟩ₖ := by
  obtain ⟨q, hq, hs⟩ := hAC.select_definable_relation (H ×ˢ H) H
    (fun p c ↦ kpair.π₁ p ⊆ c ∧ kpair.π₂ p ⊆ c) (by definability) (by
      intro p hp
      obtain ⟨a, ha, b, hb, rfl⟩ := mem_prod_iff.mp hp
      simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using hH.2 a ha b hb)
  exact ⟨q, hq, fun a ha b hb ↦ by
    simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using hs _ (kpair_mem_iff.mpr ⟨ha,hb⟩)⟩

/-- A countably infinite directed family has a cofinal increasing omega sequence. -/
theorem IsInclusionDirected.exists_omega_chain (hAC : HasChoice V) {H : V}
    (hH : IsInclusionDirected H) (hCount : H ≋ (ω : V)) :
    ∃ g, IsSubsetIncreasingFunction g ω H ∧ ⋃ˢ range g = ⋃ˢ H := by
  obtain ⟨e, he⟩ := hCount.symm.exists_bijective
  have hev (n : V) (hn : n ∈ (ω : V)) : e ‘ n ∈ H :=
    range_subset_of_mem_function he.mem_function _ (value_mem_range he.mem_function hn)
  obtain ⟨q, hq, hUpper⟩ := hH.exists_upper_function hAC
  let F : V → V := fun p ↦ ⟨succ (kpair.π₁ p), q ‘ ⟨kpair.π₂ p, e ‘ (kpair.π₁ p)⟩ₖ⟩ₖ
  have hFd : ℒₛₑₜ-function₁[V] F := by unfold F; definability
  have hF (p : V) (hp : p ∈ (ω : V) ×ˢ H) : F p ∈ (ω : V) ×ˢ H := by
    obtain ⟨n, hn, b, hb, rfl⟩ := mem_prod_iff.mp hp
    simp only [F, kpair.π₁_kpair, kpair.π₂_kpair]
    exact kpair_mem_iff.mpr ⟨ω_succ_closed hn, range_subset_of_mem_function hq _
      (value_mem_range hq (kpair_mem_iff.mpr ⟨hb, hev n hn⟩))⟩
  obtain ⟨r, hr, hr0, hrs⟩ := exists_bounded_omega_iteration F hFd
    (kpair_mem_iff.mpr ⟨zero_mem_ω, hev 0 zero_mem_ω⟩) hF
  have hrv (n : V) (hn : n ∈ (ω : V)) : r ‘ n ∈ (ω : V) ×ˢ H :=
    range_subset_of_mem_function hr _ (value_mem_range hr hn)
  have hFirst : ∀ n ∈ (ω : V), kpair.π₁ (r ‘ n) = n := by
    apply naturalNumber_induction (P := fun n ↦ kpair.π₁ (r ‘ n) = n) (by definability)
    · rw [hr0, kpair.π₁_kpair]
    · intro n hn ih
      rw [hrs n hn]
      simpa only [F, kpair.π₁_kpair, ih]
  have hSecond (n : V) (hn : n ∈ (ω : V)) : kpair.π₂ (r ‘ n) ∈ H := by
    obtain ⟨i, hi, b, hb, hh⟩ := mem_prod_iff.mp (hrv n hn)
    rw [hh, kpair.π₂_kpair]
    exact hb
  obtain ⟨g, hg, hgg⟩ := graph_exists_mem_function_of_definableFunction (ω : V) H
    (fun n ↦ kpair.π₂ (r ‘ n)) (by definability) hSecond
  have hgv (n : V) (hn : n ∈ (ω : V)) : g ‘ n = kpair.π₂ (r ‘ n) :=
    value_eq_of_kpair_mem hg ((hgg n hn _).mpr rfl)
  have hgs (n : V) (hn : n ∈ (ω : V)) : g ‘ (succ n) = q ‘ ⟨g ‘ n, e ‘ n⟩ₖ := by
    rw [hgv (succ n) (ω_succ_closed hn), hrs n hn]
    simp only [F, kpair.π₂_kpair, hFirst n hn, hgv n hn]
  have hgvH (n : V) (hn : n ∈ (ω : V)) : g ‘ n ∈ H :=
    range_subset_of_mem_function hg _ (value_mem_range hg hn)
  refine ⟨g, subsetIncreasing_omega_of_successor hg (fun n hn ↦ ?_), subset_antisymm ?_ ?_⟩
  · rw [hgs n hn]
    exact (hUpper _ (hgvH n hn) _ (hev n hn)).1
  · intro x hx
    obtain ⟨b, hb, hxb⟩ := mem_sUnion_iff.mp hx
    exact mem_sUnion_iff.mpr ⟨b, range_subset_of_mem_function hg b hb, hxb⟩
  · intro x hx
    obtain ⟨b, hb, hxb⟩ := mem_sUnion_iff.mp hx
    obtain ⟨n, hnb⟩ := mem_range_iff.mp (he.range_eq.symm ▸ hb)
    have hn := (mem_of_mem_functions he.mem_function hnb).1
    have hxe : x ∈ e ‘ n := (value_eq_of_kpair_mem he.mem_function hnb).symm ▸ hxb
    refine mem_sUnion_iff.mpr ⟨g ‘ (succ n), value_mem_range hg (ω_succ_closed hn), ?_⟩
    rw [hgs n hn]
    exact (hUpper _ (hgvH n hn) _ (hev n hn)).2 x hxe

end LO.FirstOrder.SetTheory
