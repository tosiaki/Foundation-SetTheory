module

public import Foundation.FirstOrder.SetTheory.Topology
public import Foundation.FirstOrder.SetTheory.FiniteSetInduction

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- An internal subset is compact when every family of ambient open sets
covering it has an internally finite subfamily still covering it. No choice
principle is included in this definition. -/
def IsCompactSubset (T K : V) : Prop :=
  K ⊆ Topology.space T ∧
    ∀ C : V, C ⊆ Topology.topology T → K ⊆ ⋃ˢ C →
      ∃ D : V, D ⊆ C ∧ IsFinite D ∧ K ⊆ ⋃ˢ D

instance IsCompactSubset.definable : ℒₛₑₜ-relation[V] IsCompactSubset := by
  unfold IsCompactSubset
  definability

namespace IsCompactSubset

omit [V ⊧ₘ* 𝗭𝗙] in
theorem subset_space {T K : V} (hK : IsCompactSubset T K) :
    K ⊆ Topology.space T := hK.1

omit [V ⊧ₘ* 𝗭𝗙] in
theorem finite_subcover {T K C : V} (hK : IsCompactSubset T K)
    (hC : C ⊆ Topology.topology T) (hCover : K ⊆ ⋃ˢ C) :
    ∃ D : V, D ⊆ C ∧ IsFinite D ∧ K ⊆ ⋃ˢ D := hK.2 C hC hCover

omit [V ⊧ₘ* 𝗭𝗙] in
theorem empty (T : V) : IsCompactSubset T (∅ : V) := by
  refine ⟨empty_subset _, ?_⟩
  intro C _ _
  exact ⟨∅, empty_subset _, IsFinite.of_mem_ω zero_mem_ω, empty_subset _⟩

theorem singleton {T x : V} (hx : x ∈ Topology.space T) :
    IsCompactSubset T {x} := by
  refine ⟨fun y hy ↦ (mem_singleton_iff.mp hy).symm ▸ hx, ?_⟩
  intro C _ hCover
  obtain ⟨U, hU, hxU⟩ := mem_sUnion_iff.mp (hCover x (mem_singleton_iff.mpr rfl))
  refine ⟨{U}, fun W hW ↦ (mem_singleton_iff.mp hW).symm ▸ hU,
    IsFinite.singleton U, ?_⟩
  intro y hy
  have hyx : y = x := mem_singleton_iff.mp hy
  exact mem_sUnion_iff.mpr ⟨U, mem_singleton_iff.mpr rfl, hyx.symm ▸ hxU⟩

theorem union {T K L : V} (hK : IsCompactSubset T K) (hL : IsCompactSubset T L) :
    IsCompactSubset T (K ∪ L) := by
  refine ⟨fun x hx ↦ (mem_union_iff.mp hx).elim (hK.1 x) (hL.1 x), ?_⟩
  intro C hC hCover
  obtain ⟨D, hDC, hD, hKD⟩ := hK.finite_subcover hC
    (fun x hx ↦ hCover x (mem_union_iff.mpr (Or.inl hx)))
  obtain ⟨E, hEC, hE, hLE⟩ := hL.finite_subcover hC
    (fun x hx ↦ hCover x (mem_union_iff.mpr (Or.inr hx)))
  refine ⟨D ∪ E, fun U hU ↦ (mem_union_iff.mp hU).elim (hDC U) (hEC U), hD.union hE, ?_⟩
  intro x hx
  rcases mem_union_iff.mp hx with hx | hx
  · obtain ⟨U, hU, hxU⟩ := mem_sUnion_iff.mp (hKD x hx)
    exact mem_sUnion_iff.mpr ⟨U, mem_union_iff.mpr (Or.inl hU), hxU⟩
  · obtain ⟨U, hU, hxU⟩ := mem_sUnion_iff.mp (hLE x hx)
    exact mem_sUnion_iff.mpr ⟨U, mem_union_iff.mpr (Or.inr hU), hxU⟩

/-- A finite family of compact subsets has compact union. The induction is
over internally finite sets and uses no witness-choice principle. -/
theorem sUnion {T H : V} (hH : IsFinite H)
    (hEach : ∀ K ∈ H, IsCompactSubset T K) : IsCompactSubset T (⋃ˢ H) := by
  have h := finiteSet_induction
    (P := fun H : V ↦ (∀ K ∈ H, IsCompactSubset T K) → IsCompactSubset T (⋃ˢ H))
    (by definability) ?_ ?_ hH
  · exact h hEach
  · intro _
    simpa using empty (V := V) T
  · intro K H ih hEach
    have hK := hEach K (mem_insert.mpr (Or.inl rfl))
    have hU := ih (fun L hL ↦ hEach L (mem_insert.mpr (Or.inr hL)))
    have he : ⋃ˢ insert K H = K ∪ ⋃ˢ H := by
      ext x
      simp [mem_sUnion_iff]
    rw [he]
    exact hK.union hU

/-- Every internally finite subset of the ambient space is compact. -/
theorem of_finite {T K : V} (hK : IsFinite K) (hKS : K ⊆ Topology.space T) :
    IsCompactSubset T K := by
  have h := finiteSet_induction
    (P := fun K : V ↦ K ⊆ Topology.space T → IsCompactSubset T K)
    (by definability) ?_ ?_ hK
  · exact h hKS
  · intro _
    exact empty T
  · intro x K ih hSub
    have hx : x ∈ Topology.space T := hSub x (mem_insert.mpr (Or.inl rfl))
    have hKSub : K ⊆ Topology.space T := fun y hy ↦ hSub y (mem_insert.mpr (Or.inr hy))
    have he : insert x K = {x} ∪ K := by
      ext y
      simp
    rw [he]
    exact (singleton hx).union (ih hKSub)

/-- Intersecting a compact subset with an ambient closed set preserves
compactness. Enlarge the cover by its open complement, then discard that
complement from the finite subcover by intersection with the original cover. -/
theorem inter_closed {T K A : V} (hK : IsCompactSubset T K)
    (hA : IsClosed T A) : IsCompactSubset T (K ∩ A) := by
  classical
  refine ⟨fun x hx ↦ hK.subset_space x (mem_inter_iff.mp hx).1, ?_⟩
  intro C hC hCover
  let O := Topology.space T \ A
  have hO : O ∈ Topology.topology T := hA.complement_mem
  have hCoverK : K ⊆ ⋃ˢ insert O C := by
    intro x hx
    by_cases hxA : x ∈ A
    · obtain ⟨U, hU, hxU⟩ := mem_sUnion_iff.mp
        (hCover x (mem_inter_iff.mpr ⟨hx, hxA⟩))
      exact mem_sUnion_iff.mpr ⟨U, mem_insert.mpr (Or.inr hU), hxU⟩
    · exact mem_sUnion_iff.mpr ⟨O, mem_insert.mpr (Or.inl rfl),
        mem_sdiff_iff.mpr ⟨hK.subset_space x hx, hxA⟩⟩
  obtain ⟨D, hD, hFin, hKD⟩ := hK.finite_subcover
    (fun U hU ↦ (mem_insert.mp hU).elim (fun he ↦ he.symm ▸ hO) (hC U)) hCoverK
  refine ⟨D ∩ C, fun U hU ↦ (mem_inter_iff.mp hU).2,
    IsFinite.of_subset (fun U hU ↦ (mem_inter_iff.mp hU).1) hFin, ?_⟩
  intro x hx
  obtain ⟨hxK, hxA⟩ := mem_inter_iff.mp hx
  obtain ⟨U, hUD, hxU⟩ := mem_sUnion_iff.mp (hKD x hxK)
  have hUC : U ∈ C := by
    rcases mem_insert.mp (hD U hUD) with he | hUC
    · have hxO : x ∈ O := he ▸ hxU
      exact False.elim ((mem_sdiff_iff.mp hxO).2 hxA)
    · exact hUC
  exact mem_sUnion_iff.mpr ⟨U, mem_inter_iff.mpr ⟨hUD, hUC⟩, hxU⟩

/-- An ambient closed subset of a compact subset is compact. -/
theorem closed_subset {T K A : V} (hK : IsCompactSubset T K)
    (hA : IsClosed T A) (hAK : A ⊆ K) : IsCompactSubset T A := by
  have he : K ∩ A = A := by
    ext x
    exact ⟨fun hx ↦ (mem_inter_iff.mp hx).2,
      fun hx ↦ mem_inter_iff.mpr ⟨hAK x hx, hx⟩⟩
  simpa only [he] using hK.inter_closed hA

end IsCompactSubset
end LO.FirstOrder.SetTheory
