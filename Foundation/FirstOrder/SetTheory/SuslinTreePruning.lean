module

public import Foundation.FirstOrder.SetTheory.TreeRestrictions

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- The upper cone includes its base node. -/
noncomputable def treeUpperCone (R T x : V) : V := {y ∈ T ; ⟨x,y⟩ₖ ∈ R}

omit [V ⊧ₘ* 𝗭𝗙] in
@[simp] lemma mem_treeUpperCone {R T x y : V} :
    y ∈ treeUpperCone R T x ↔ y ∈ T ∧ ⟨x,y⟩ₖ ∈ R := mem_sep_iff

instance treeUpperCone.definable : ℒₛₑₜ-function₃[V] treeUpperCone := by
  have hd : ℒₛₑₜ-relation₄[V] (fun U R T x ↦ ∀ y,
    y ∈ U ↔ y ∈ T ∧ ⟨x,y⟩ₖ ∈ R) := by definability
  apply hd.of_iff
  intro v
  change v 0 = treeUpperCone (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff,mem_treeUpperCone]

/-- Nodes with uncountable upper cones, the first pruning in normalization. -/
noncomputable def treeUncountableCore (R T : V) : V :=
  {x ∈ T ; ¬ treeUpperCone R T x ≤# (ω : V)}

@[simp] lemma mem_treeUncountableCore {R T x : V} :
    x ∈ treeUncountableCore R T ↔ x ∈ T ∧ ¬ treeUpperCone R T x ≤# (ω : V) :=
  mem_sep_iff

instance treeUncountableCore.definable : ℒₛₑₜ-function₂[V] treeUncountableCore := by
  have hd : ℒₛₑₜ-relation₃[V] (fun U R T ↦ ∀ x,
    x ∈ U ↔ x ∈ T ∧ ¬ treeUpperCone R T x ≤# (ω : V)) := by definability
  apply hd.of_iff
  intro v
  change v 0 = treeUncountableCore (v 1) (v 2) ↔ _
  simp only [mem_ext_iff,mem_treeUncountableCore]

omit [V ⊧ₘ* 𝗭𝗙] in
theorem IsPartialOrderOn.upperCone_antitone {R T x y : V} (h : IsPartialOrderOn R T)
    (hx : x ∈ T) (hy : y ∈ T) (hxy : ⟨x,y⟩ₖ ∈ R) :
    treeUpperCone R T y ⊆ treeUpperCone R T x := by
  intro z hz
  have hz' := mem_treeUpperCone.mp hz
  exact mem_treeUpperCone.mpr ⟨hz'.1,h.2.2.2 x hx y hy z hz'.1 hxy hz'.2⟩

theorem IsSetTree.uncountableCore_downwardClosed {R T : V} (h : IsSetTree R T) :
    IsDownwardClosedTreeSubset R T (treeUncountableCore R T) := by
  refine ⟨fun _ hx ↦ (mem_treeUncountableCore.mp hx).1,?_⟩
  intro x hx y hy
  have hx' := mem_treeUncountableCore.mp hx
  have hy' := mem_treePredecessors.mp hy
  refine mem_treeUncountableCore.mpr ⟨hy'.1,fun hc ↦ hx'.2 ?_⟩
  exact (cardLE_of_subset (h.1.upperCone_antitone hy'.1 hx'.1 hy'.2.1)).trans hc

theorem IsSetTree.uncountableCore_isSetTree {R T : V} (h : IsSetTree R T) :
    IsSetTree (treeRestrictedOrder R (treeUncountableCore R T)) (treeUncountableCore R T) :=
  h.restriction h.uncountableCore_downwardClosed.1

theorem IsSetTree.uncountableCore_nodeHeight {R T x : V} (h : IsSetTree R T)
    (hx : x ∈ treeUncountableCore R T) :
    treeNodeHeight (treeRestrictedOrder R (treeUncountableCore R T))
      (treeUncountableCore R T) x = treeNodeHeight R T x :=
  h.uncountableCore_downwardClosed.nodeHeight_eq hx

theorem IsSuslinTree.uncountableCore_chain_countable {R T C : V} (h : IsSuslinTree R T)
    (hC : IsChainOn (treeRestrictedOrder R (treeUncountableCore R T))
      (treeUncountableCore R T) C) : C ≤# (ω : V) :=
  h.chain_countable (hC.of_treeRestriction h.1.uncountableCore_downwardClosed.1)

theorem IsSuslinTree.uncountableCore_antichain_countable {R T A : V} (h : IsSuslinTree R T)
    (hA : IsTreeAntichain (treeRestrictedOrder R (treeUncountableCore R T))
      (treeUncountableCore R T) A) : A ≤# (ω : V) :=
  h.antichain_countable (hA.of_treeRestriction h.1.uncountableCore_downwardClosed.1)

/-- Taking an upper cone, rather than deleting other roots, gives a rooted tree. -/
theorem IsSetTree.upperCone_uniqueRoot {R T r : V} (h : IsSetTree R T) (hr : r ∈ T) :
    HasUniqueTreeRoot (treeRestrictedOrder R (treeUpperCone R T r)) (treeUpperCone R T r) := by
  have hrU : r ∈ treeUpperCone R T r := mem_treeUpperCone.mpr ⟨hr,h.1.2.1 r hr⟩
  refine ⟨r,hrU,?_,?_⟩
  · apply mem_ext
    intro y
    constructor
    · intro hy
      have hh := mem_treePredecessors.mp hy
      have hyU := mem_treeUpperCone.mp hh.1
      have hyr := (kpair_mem_treeRestrictedOrder.mp hh.2.1).1
      exact False.elim (hh.2.2 (h.1.2.2.1 y hyU.1 r hr hyr hyU.2))
    · simp
  · intro s hs he
    by_contra hne
    have hsU := mem_treeUpperCone.mp hs
    have hp : r ∈ treePredecessors (treeRestrictedOrder R (treeUpperCone R T r))
        (treeUpperCone R T r) s := mem_treePredecessors.mpr
      ⟨hrU,kpair_mem_treeRestrictedOrder.mpr ⟨hsU.2,hrU,hs⟩,Ne.symm hne⟩
    rw [he] at hp
    simpa using hp

theorem IsSetTree.upperCone_isSetTree {R T r : V} (h : IsSetTree R T) :
    IsSetTree (treeRestrictedOrder R (treeUpperCone R T r)) (treeUpperCone R T r) :=
  h.restriction (fun _ hx ↦ (mem_treeUpperCone.mp hx).1)

end LO.FirstOrder.SetTheory
