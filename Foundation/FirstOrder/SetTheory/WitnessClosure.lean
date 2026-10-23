module

public import Foundation.FirstOrder.SetTheory.Collection
public import Foundation.FirstOrder.SetTheory.FiniteAssignmentCapture
public import Foundation.FirstOrder.SetTheory.OmegaClassIteration

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Simultaneous witness closure for a set-indexed family of relations.
The index need not be an element of the hull. Every parameter tuple is
an internally finite assignment over the hull. -/
def IsFamilyWitnessClosed (R : V → V → V → Prop) (I H : V) : Prop :=
  ∀ i ∈ I, ∀ t ∈ internalFiniteAssignments H,
    (∃ w : V, R i t w) → ∃ w ∈ H, R i t w

instance IsFamilyWitnessClosed.definable (R : V → V → V → Prop)
    (hR : ℒₛₑₜ-relation₃[V] R) :
    ℒₛₑₜ-relation[V] (IsFamilyWitnessClosed R) := by
  letI := hR
  unfold IsFamilyWitnessClosed
  definability

/-- Witness closure for one fixed definable relation on finite tuples. -/
def IsWitnessClosed (R : V → V → Prop) (H : V) : Prop :=
  ∀ t ∈ internalFiniteAssignments H,
    (∃ w : V, R t w) → ∃ w ∈ H, R t w

instance IsWitnessClosed.definable (R : V → V → Prop)
    (hR : ℒₛₑₜ-relation[V] R) : ℒₛₑₜ-predicate[V] (IsWitnessClosed R) := by
  letI := hR
  unfold IsWitnessClosed
  definability


/-- A rank stage contains a witness for each realized input in D. -/
def WitnessCoverage (R : V → V → Prop) (D γ : V) : Prop :=
  ∀ t ∈ D, (∃ w : V, R t w) → ∃ w ∈ cumulativeHierarchy γ, R t w

/-- The uniquely determined least ordinal collecting all those witnesses. -/
def IsLeastWitnessBound (R : V → V → Prop) (γ D : V) : Prop :=
  IsOrdinal γ ∧ WitnessCoverage R D γ ∧
    ∀ β : V, IsOrdinal β → WitnessCoverage R D β → γ ⊆ β

theorem existsUnique_leastWitnessBound (R : V → V → Prop)
    (hR : ℒₛₑₜ-relation[V] R) (D : V) : ∃! γ, IsLeastWitnessBound R γ D := by
  letI := hR
  obtain ⟨γ,hγ,hCover,hLeast⟩ := exists_least_ordinal_of_exists
    (fun γ ↦ WitnessCoverage R D γ) (by unfold WitnessCoverage; definability)
    (collection_rank_bound R hR D)
  refine ⟨γ,⟨hγ,hCover,hLeast⟩,?_⟩
  intro β hβ
  exact subset_antisymm (hβ.2.2 γ hγ hCover) (hLeast β hβ.1 hβ.2.1)

/-- The canonical collecting rank, obtained by ordinal minimization. -/
noncomputable def witnessCollectionRankBound (R : V → V → Prop)
    (hR : ℒₛₑₜ-relation[V] R) (D : V) : V :=
  Classical.choose (existsUnique_leastWitnessBound R hR D)

private theorem witnessBound_spec (R : V → V → Prop)
    (hR : ℒₛₑₜ-relation[V] R) (D : V) :
    IsLeastWitnessBound R (witnessCollectionRankBound R hR D) D :=
  (Classical.choose_spec (existsUnique_leastWitnessBound R hR D)).1

private instance witnessBound_definable (R : V → V → Prop)
    (hR : ℒₛₑₜ-relation[V] R) : ℒₛₑₜ-function₁[V] (witnessCollectionRankBound R hR) := by
  have hd : ℒₛₑₜ-relation[V] (IsLeastWitnessBound R) := by
    letI := hR
    unfold IsLeastWitnessBound WitnessCoverage
    definability
  apply hd.of_iff
  intro v
  change v 0 = witnessCollectionRankBound R hR (v 1) ↔ IsLeastWitnessBound R (v 0) (v 1)
  constructor
  · intro h
    rw [h]
    exact witnessBound_spec R hR (v 1)
  · intro h
    have hs := witnessBound_spec R hR (v 1)
    exact subset_antisymm (h.2.2 _ hs.1 hs.2.1) (hs.2.2 _ h.1 h.2.1)

/-- Pack an independent family index and a tuple into one collection input. -/
def familyWitnessRelation (R : V → V → V → Prop) (q w : V) : Prop :=
  R (kpair.π₁ q) (kpair.π₂ q) w

omit [V ⊧ₘ* 𝗭𝗙] in
theorem familyWitnessRelation_definable (R : V → V → V → Prop)
    (hR : ℒₛₑₜ-relation₃[V] R) : ℒₛₑₜ-relation[V] (familyWitnessRelation R) := by
  letI := hR
  unfold familyWitnessRelation
  definability

/-- Canonical choice-free witness enlargement. Collection bounds witnesses
for every indexed finite tuple, and ordinal minimization fixes that bound
uniquely. The entire rank stage is added, not one chosen witness per tuple. -/
noncomputable def familyWitnessClosureStep (R : V → V → V → Prop)
    (hR : ℒₛₑₜ-relation₃[V] R) (I X : V) : V :=
  X ∪ cumulativeHierarchy
    (witnessCollectionRankBound (familyWitnessRelation R) (familyWitnessRelation_definable R hR)
      (I ×ˢ internalFiniteAssignments X))

instance familyWitnessClosureStep.definable (R : V → V → V → Prop)
    (hR : ℒₛₑₜ-relation₃[V] R) (I : V) :
    ℒₛₑₜ-function₁[V] (familyWitnessClosureStep R hR I) := by
  unfold familyWitnessClosureStep
  definability

theorem subset_familyWitnessClosureStep (R : V → V → V → Prop)
    (hR : ℒₛₑₜ-relation₃[V] R) (I X : V) :
    X ⊆ familyWitnessClosureStep R hR I X := subset_union_left _ _

theorem familyWitnessClosureStep_collects (R : V → V → V → Prop)
    (hR : ℒₛₑₜ-relation₃[V] R) (I X : V) {i t : V}
    (hi : i ∈ I) (ht : t ∈ internalFiniteAssignments X) (hExists : ∃ w : V, R i t w) :
    ∃ w ∈ familyWitnessClosureStep R hR I X, R i t w := by
  have hSpec := witnessBound_spec (familyWitnessRelation R)
    (familyWitnessRelation_definable R hR) (I ×ˢ internalFiniteAssignments X)
  have hPair : ⟨i,t⟩ₖ ∈ I ×ˢ internalFiniteAssignments X := kpair_mem_iff.mpr ⟨hi,ht⟩
  have hReal : ∃ w : V, familyWitnessRelation R ⟨i,t⟩ₖ w := by
    simpa only [familyWitnessRelation,kpair.π₁_kpair,kpair.π₂_kpair] using hExists
  obtain ⟨w,hw,hRw⟩ := hSpec.2.1 _ hPair hReal
  exact ⟨w,mem_union_iff.mpr (.inr hw),
    by simpa only [familyWitnessRelation,kpair.π₁_kpair,kpair.π₂_kpair] using hRw⟩

/-- A canonical witness-closed hull, constructed through all native
natural stages. Its size is unrestricted; cardinal-small hulls require
a separate choice assumption and a different witness-selection bound. -/
noncomputable def familyWitnessHull (R : V → V → V → Prop)
    (hR : ℒₛₑₜ-relation₃[V] R) (I X : V) : V :=
  ⋃ˢ range (omegaClassIteration (familyWitnessClosureStep R hR I)
    (familyWitnessClosureStep.definable R hR I) X)

instance familyWitnessHull.definable (R : V → V → V → Prop)
    (hR : ℒₛₑₜ-relation₃[V] R) (I : V) :
    ℒₛₑₜ-function₁[V] (familyWitnessHull R hR I) := by
  unfold familyWitnessHull
  definability

theorem subset_familyWitnessHull (R : V → V → V → Prop)
    (hR : ℒₛₑₜ-relation₃[V] R) (I X : V) : X ⊆ familyWitnessHull R hR I X := by
  let F := familyWitnessClosureStep R hR I
  let f := omegaClassIteration F (familyWitnessClosureStep.definable R hR I) X
  have hf := omegaClassIteration_spec F (familyWitnessClosureStep.definable R hR I) X
  letI := hf.1
  have hff : f ∈ (range f) ^ (ω : V) := by
    rw [← (show domain f = (ω : V) from hf.2.1)]
    exact IsFunction.mem_function f
  have h0 : f ‘ (0 : V) ∈ range f := value_mem_range hff zero_mem_ω
  intro x hx
  apply subset_sUnion_of_mem h0
  exact hf.2.2.1.symm ▸ hx

theorem familyWitnessHull_closed (R : V → V → V → Prop)
    (hR : ℒₛₑₜ-relation₃[V] R) (I X : V) :
    IsFamilyWitnessClosed R I (familyWitnessHull R hR I X) := by
  let F := familyWitnessClosureStep R hR I
  let f := omegaClassIteration F (familyWitnessClosureStep.definable R hR I) X
  have hf := omegaClassIteration_spec F (familyWitnessClosureStep.definable R hR I) X
  letI : IsFunction f := hf.1
  have hDomain : domain f = (ω : V) := hf.2.1
  have hFun : f ∈ (range f) ^ (ω : V) := by
    rw [← hDomain]
    exact IsFunction.mem_function f
  have hSucc : ∀ n ∈ (ω : V), f ‘ (succ n) = F (f ‘ n) := hf.2.2.2
  have hStep : ∀ n ∈ (ω : V), f ‘ n ⊆ f ‘ (succ n) := by
    intro n hn
    rw [hSucc n hn]
    exact subset_familyWitnessClosureStep R hR I (f ‘ n)
  have hInc := subsetIncreasing_omega_of_successor hFun hStep
  have hNonempty : (ω : V) ≠ ∅ := by
    intro he
    exact not_mem_empty (he ▸ zero_mem_ω)
  have hDirected := hInc.range_directed IsOrdinal.ω hNonempty
  intro i hi t ht hExists
  change t ∈ internalFiniteAssignments (⋃ˢ range f) at ht
  obtain ⟨B,hB,htB⟩ := hDirected.captures_internalFiniteAssignment ht
  obtain ⟨n,hnB⟩ := mem_range_iff.mp hB
  have hn := (mem_of_mem_functions hFun hnB).1
  have hValue : f ‘ n = B := value_eq_of_kpair_mem hFun hnB
  have htN : t ∈ internalFiniteAssignments (f ‘ n) := hValue.symm ▸ htB
  obtain ⟨w,hw,hRw⟩ := familyWitnessClosureStep_collects R hR I (f ‘ n) hi htN hExists
  refine ⟨w,?_,hRw⟩
  change w ∈ ⋃ˢ range f
  apply subset_sUnion_of_mem (value_mem_range hFun (ω_succ_closed hn))
  rw [hSucc n hn]
  exact hw

/-- Choice-free simultaneous witness hulls for any native set of
indices. No index is required to belong to the resulting hull. -/
theorem exists_family_witness_closed_hull (R : V → V → V → Prop)
    (hR : ℒₛₑₜ-relation₃[V] R) (I X : V) :
    ∃ H : V, X ⊆ H ∧ IsFamilyWitnessClosed R I H :=
  ⟨familyWitnessHull R hR I X,subset_familyWitnessHull R hR I X,
    familyWitnessHull_closed R hR I X⟩

theorem exists_witnessClosed_superset (R : V → V → Prop)
    (hR : ℒₛₑₜ-relation[V] R) (X : V) :
    ∃ H : V, X ⊆ H ∧ IsWitnessClosed R H := by
  let S : V → V → V → Prop := fun _ t w ↦ R t w
  have hS : ℒₛₑₜ-relation₃[V] S := by
    letI := hR
    unfold S
    definability
  obtain ⟨H,hXH,hClosed⟩ := exists_family_witness_closed_hull S hS ({∅} : V) X
  exact ⟨H,hXH,fun t ht hExists ↦ hClosed ∅ (by simp) t ht hExists⟩

end LO.FirstOrder.SetTheory
