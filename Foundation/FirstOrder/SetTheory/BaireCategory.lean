module

public import Foundation.FirstOrder.SetTheory.PerfectTree

@[expose] public section

namespace LO.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- The intersection of an internally indexed sequence, relative to the carrier.
Using Separation also covers the empty space without an intersection convention. -/
noncomputable def countableIntersection (T G : V) : V :=
  {x ∈ Topology.space T ; ∀ n ∈ (ω : V), x ∈ G ‘ n}

@[simp] lemma mem_countableIntersection {T G x : V} :
    x ∈ countableIntersection T G ↔ x ∈ Topology.space T ∧ ∀ n ∈ (ω : V), x ∈ G ‘ n := by
  simp [countableIntersection]

instance countableIntersection.definable : ℒₛₑₜ-function₂[V] countableIntersection := by
  have hR : ℒₛₑₜ-relation₃[V] (fun S T G ↦ ∀ x : V,
      x ∈ S ↔ x ∈ Topology.space T ∧ ∀ n ∈ (ω : V), x ∈ G ‘ n) := by definability
  have hEq : (fun S T G : V ↦ S = countableIntersection T G) =
      (fun S T G ↦ ∀ x : V, x ∈ S ↔ x ∈ Topology.space T ∧ ∀ n ∈ (ω : V), x ∈ G ‘ n) := by
    funext S T G
    apply propext
    simp only [mem_ext_iff, countableIntersection, mem_sep_iff]
  change ℒₛₑₜ-relation₃[V] (fun S T G ↦ S = countableIntersection T G)
  exact hEq ▸ hR

/-- An internal sequence of dense open subsets of a topological space. -/
def IsDenseOpenSequence (T G : V) : Prop :=
  G ∈ Topology.topology T ^ (ω : V) ∧ ∀ n ∈ (ω : V), IsDense T (G ‘ n)

instance IsDenseOpenSequence.definable : ℒₛₑₜ-relation[V] IsDenseOpenSequence := by
  unfold IsDenseOpenSequence
  definability

/-- The Baire property, expressed without any object-level choice principle. -/
def IsBaireSpace (T : V) : Prop :=
  ∀ G : V, IsDenseOpenSequence T G → IsDense T (countableIntersection T G)

instance IsBaireSpace.definable : ℒₛₑₜ-predicate[V] IsBaireSpace := by
  unfold IsBaireSpace
  definability

/-- Empty basis elements cannot be used as steps of the shrinking construction. -/
noncomputable def nonemptyBasis (B : V) : V := {U ∈ B ; IsNonempty U}

@[simp] lemma mem_nonemptyBasis {B U : V} :
    U ∈ nonemptyBasis B ↔ U ∈ B ∧ IsNonempty U := by simp [nonemptyBasis]

section ChoiceFreeConstruction

variable [V ⊧ₘ* 𝗭𝗙]

/-- The least code selects a witness for each input of a definable relation.
Unique Replacement assembles these witnesses into one internal function. -/
lemma exists_leastCodeSelector {I B e : V} {R : V → V → Prop}
    (he : e ∈ (ω : V) ^ B) (heInj : Injective e) (hR : ℒₛₑₜ-relation[V] R)
    (hTotal : ∀ i ∈ I, ∃ U ∈ B, R i U) :
    ∃ f ∈ B ^ I, ∀ i ∈ I, R i (f ‘ i) := by
  letI : ℒₛₑₜ-relation[V] R := hR
  let Q : V → V → Prop := fun i U ↦ U ∈ B ∧ R i U ∧
    ∀ W ∈ B, R i W → e ‘ U ⊆ e ‘ W
  have hQ : ℒₛₑₜ-relation[V] Q := by dsimp [Q]; definability
  have hUnique : ∀ i ∈ I, ∃! U, Q i U := by
    intro i hi
    exact exists_unique_least_code_of_countable_pred he heInj (by definability) (hTotal i hi)
  rcases replacement_graph_exists_on_of_definableRelation I Q hQ hUnique with
    ⟨f, hF, hDom, hGraph⟩
  letI : IsFunction f := hF
  have hValue : ∀ i ∈ I, Q i (f ‘ i) := by
    intro i hi
    have hiDom : i ∈ domain f := by simpa [hDom] using hi
    exact (hGraph i hi (f ‘ i)).1 ((IsFunction.value_eq_iff_kpair_mem hiDom).mp rfl)
  refine ⟨f, ?_, fun i hi ↦ (hValue i hi).2.1⟩
  apply mem_function.intro
  · intro p hp
    rcases mem_prod_iff.mp (subset_prod_of_mem_function (IsFunction.mem_function f) p hp) with
      ⟨i, hiDom, U, _hU, rfl⟩
    have hi : i ∈ I := by simpa [hDom] using hiDom
    exact mem_prod_iff.mpr ⟨i, hi, U, ((hGraph i hi U).1 hp).1, rfl⟩
  · intro i hi
    rcases hUnique i hi with ⟨U, hU, hUniq⟩
    exact ⟨U, (hGraph i hi U).2 hU, fun W hW ↦ hUniq W ((hGraph i hi W).1 hW)⟩

/-- An iteration state records the natural index and the current value. -/
noncomputable def indexedIterationStep (f s : V) : V :=
  ⟨succ (kpair.π₁ s), f ‘ ⟨kpair.π₁ s, kpair.π₂ s⟩ₖ⟩ₖ

instance indexedIterationStep.definable : ℒₛₑₜ-function₂[V] indexedIterationStep := by
  unfold indexedIterationStep
  definability

/-- Ordinary functional recursion on `ω`, not dependent choice. -/
noncomputable def indexedIterationState (f U n : V) : V :=
  IsOrdinal.transfiniteRecursionValueFn
    (IsOrdinal.SuccLimitRecursionStep ⟨(0 : V), U⟩ₖ (indexedIterationStep f)) n

instance indexedIterationState_definable (f U : V) :
    ℒₛₑₜ-function₁[V] (indexedIterationState f U) := by
  apply IsOrdinal.transfiniteRecursionValueFn_definable
  exact IsOrdinal.succLimitRecursionStep_definable _ _ (by definability)

lemma indexedIterationState_zero (f U : V) : indexedIterationState f U 0 = ⟨(0 : V), U⟩ₖ := by
  unfold indexedIterationState
  exact IsOrdinal.succLimitRecursionStep_zero_transfiniteRecursionValueFn _ _ (by definability)

lemma indexedIterationState_succ (f U : V) {n : V} (hn : n ∈ (ω : V)) :
    indexedIterationState f U (succ n) = indexedIterationStep f (indexedIterationState f U n) := by
  unfold indexedIterationState
  exact IsOrdinal.succLimitRecursionStep_successor_transfiniteRecursionValueFn _ _
    (by definability) (IsOrdinal.nat hn)

lemma indexedIterationState_invariant {f U H n : V} (hU : U ∈ H)
    (hf : ∀ m ∈ (ω : V), ∀ W ∈ H, f ‘ ⟨m, W⟩ₖ ∈ H) (hn : n ∈ (ω : V)) :
    kpair.π₁ (indexedIterationState f U n) = n ∧ kpair.π₂ (indexedIterationState f U n) ∈ H := by
  let P : V → Prop := fun m ↦ kpair.π₁ (indexedIterationState f U m) = m ∧
    kpair.π₂ (indexedIterationState f U m) ∈ H
  have hP : ℒₛₑₜ-predicate[V] P := by dsimp [P]; definability
  apply naturalNumber_induction (P := P) hP ?_ ?_ n hn
  · simpa [P, indexedIterationState_zero] using hU
  · intro m hm ih
    change kpair.π₁ (indexedIterationState f U m) = m ∧
      kpair.π₂ (indexedIterationState f U m) ∈ H at ih
    simpa [P, indexedIterationState_succ f U hm, indexedIterationStep, ih.1] using
      hf m hm _ ih.2

/-- An internal map on index/value pairs has a set-coded trajectory in ZF. -/
lemma exists_indexedIteration {f U H : V} (hU : U ∈ H)
    (hf : ∀ n ∈ (ω : V), ∀ W ∈ H, f ‘ ⟨n, W⟩ₖ ∈ H) :
    ∃ b ∈ H ^ (ω : V), b ‘ 0 = U ∧
      ∀ n ∈ (ω : V), b ‘ (succ n) = f ‘ ⟨n, b ‘ n⟩ₖ := by
  let F : V → V := fun n ↦ kpair.π₂ (indexedIterationState f U n)
  have hDef : ℒₛₑₜ-function₁[V] F := by dsimp [F]; definability
  rcases graph_exists_mem_function_of_definableFunction (ω : V) H F hDef
      (fun n hn ↦ (indexedIterationState_invariant hU hf hn).2) with ⟨b, hb, hGraph⟩
  have hVal : ∀ n ∈ (ω : V), b ‘ n = F n := by
    intro n hn
    letI : IsFunction b := IsFunction.of_mem hb
    have hnDom : n ∈ domain b := by simpa [domain_eq_of_mem_function hb] using hn
    exact (hGraph n hn (b ‘ n)).1 ((IsFunction.value_eq_iff_kpair_mem hnDom).mp rfl)
  refine ⟨b, hb, ?_, ?_⟩
  · simpa [F, indexedIterationState_zero] using hVal 0 zero_mem_ω
  · intro n hn
    rw [hVal (succ n) (ω_succ_closed hn), hVal n hn]
    simp [F, indexedIterationState_succ f U hn, indexedIterationStep,
      (indexedIterationState_invariant hU hf hn).1]

/-- The canonical next neighborhood lies, with its closure, inside the current
neighborhood and the next dense open set, and has the prescribed small diameter. -/
lemma exists_baireRefinementSelector {d X B e G ε : V}
    (hd : IsMetricOn d X) (hB : IsBasisFor (metricTopologicalSpace d X) B)
    (he : e ∈ (ω : V) ^ B) (heInj : Injective e)
    (hG : IsDenseOpenSequence (metricTopologicalSpace d X) G)
    (hε : ∀ n ∈ (ω : V), realLT realZero (ε ‘ n)) :
    ∃ f ∈ B ^ ((ω : V) ×ˢ nonemptyBasis B), ∀ n ∈ (ω : V), ∀ U ∈ nonemptyBasis B,
      f ‘ ⟨n, U⟩ₖ ∈ nonemptyBasis B ∧
      closure (metricTopologicalSpace d X) (f ‘ ⟨n, U⟩ₖ) ⊆ U ∩ (G ‘ n) ∧
      HasSmallMetricDiameter d (ε ‘ n) (closure (metricTopologicalSpace d X) (f ‘ ⟨n, U⟩ₖ)) := by
  let R : V → V → Prop := fun p W ↦ IsNonempty W ∧
    closure (metricTopologicalSpace d X) W ⊆ kpair.π₂ p ∩ (G ‘ (kpair.π₁ p)) ∧
    HasSmallMetricDiameter d (ε ‘ (kpair.π₁ p)) (closure (metricTopologicalSpace d X) W)
  have hR : ℒₛₑₜ-relation[V] R := by dsimp [R]; definability
  have hTotal : ∀ p ∈ (ω : V) ×ˢ nonemptyBasis B, ∃ W ∈ B, R p W := by
    intro p hp
    rcases mem_prod_iff.mp hp with ⟨n, hn, U, hU, rfl⟩
    rcases mem_nonemptyBasis.mp hU with ⟨hUB, x, hxU⟩
    have hT := metricTopologicalSpace_isTopologicalSpace hd
    have hUopen := hB.mem_topology hUB
    rcases (hG.2 n hn).meets_neighborhood
        (hB.isBasisOn.member_subset_space hUB x hxU)
        (IsNeighborhood.of_open hT hUopen hxU) with ⟨y, hy⟩
    have hGopen := range_subset_of_mem_function hG.1 _ (value_mem_range hG.1 hn)
    rcases hd.exists_basis_refinement_closure_small hB
        (hT.isTopologyOn.inter_mem hUopen hGopen) hy (hε n hn) with
      ⟨W, hWB, hyW, hSub, hSmall⟩
    exact ⟨W, hWB, ⟨y, hyW⟩, by simpa using hSub, by simpa using hSmall⟩
  rcases exists_leastCodeSelector he heInj hR hTotal with ⟨f, hf, hSelect⟩
  refine ⟨f, hf, ?_⟩
  intro n hn U hU
  have hp : ⟨n, U⟩ₖ ∈ (ω : V) ×ˢ nonemptyBasis B := kpair_mem_iff.mpr ⟨hn, hU⟩
  have h := hSelect _ hp
  have hWB := range_subset_of_mem_function hf _ (value_mem_range hf hp)
  exact ⟨mem_nonemptyBasis.mpr ⟨hWB, h.1⟩, by simpa [R] using h.2⟩

/-- Baire category theorem in ZF. The least-code refinement function determines
the nested neighborhoods, and a least-code dense-point selector supplies an
internal Cauchy sequence. Completeness places its limit in every dense open set. -/
lemma IsPolishMetricOn.isBaireSpace {d X : V} (hd : IsPolishMetricOn d X) :
    IsBaireSpace (metricTopologicalSpace d X) := by
  intro G hG
  have hT := metricTopologicalSpace_isTopologicalSpace hd.isMetricOn
  rcases hd.secondCountable.exists_countable_basis with ⟨B, ⟨e, he, heInj⟩, hB⟩
  rcases hd.separable.exists_countable_dense with ⟨D, ⟨k, hk, hkInj⟩, hDense⟩
  have hH : ∀ U ∈ nonemptyBasis B,
      U ∈ Topology.topology (metricTopologicalSpace d X) ∧ IsNonempty U := by
    intro U hU
    exact ⟨hB.mem_topology (mem_nonemptyBasis.mp hU).1, (mem_nonemptyBasis.mp hU).2⟩
  rcases exists_densePointSelector hT hDense hk hkInj hH with ⟨g, hg, hSelect⟩
  rcases exists_positive_shrinking_scale (V := V) with ⟨ε, hPositive, hScale⟩
  rcases exists_baireRefinementSelector hd.isMetricOn hB he heInj hG hPositive with
    ⟨f, _hf, hRefine⟩
  refine ⟨fun x hx ↦ (mem_countableIntersection.mp hx).1, ?_⟩
  intro x _hx N hN
  rcases hN.2 with ⟨O, hO, hxO, hON⟩
  rcases hB.exists_subset_of_open hO hxO with ⟨U, hUB, hxU, hUO⟩
  have hU : U ∈ nonemptyBasis B := mem_nonemptyBasis.mpr ⟨hUB, ⟨x, hxU⟩⟩
  rcases exists_indexedIteration hU (fun n hn W hW ↦ (hRefine n hn W hW).1) with
    ⟨b, hb, hbZero, hbStep⟩
  have hbMem : ∀ n ∈ (ω : V), b ‘ n ∈ nonemptyBasis B :=
    fun n hn ↦ range_subset_of_mem_function hb _ (value_mem_range hb hn)
  have hControl : ∀ n ∈ (ω : V),
      closure (metricTopologicalSpace d X) (b ‘ (succ n)) ⊆ (b ‘ n) ∩ (G ‘ n) ∧
      HasSmallMetricDiameter d (ε ‘ n) (closure (metricTopologicalSpace d X) (b ‘ (succ n))) := by
    intro n hn
    rw [hbStep n hn]
    exact (hRefine n hn _ (hbMem n hn)).2
  have hStep : ∀ n ∈ (ω : V), b ‘ (succ n) ⊆ b ‘ n := by
    intro n hn y hy
    have hyX := hB.isBasisOn.member_subset_space
      (mem_nonemptyBasis.mp (hbMem (succ n) (ω_succ_closed hn))).1 y hy
    have hyC := hT.subset_closure y (mem_inter_iff.mpr ⟨hy, hyX⟩)
    exact (mem_inter_iff.mp ((hControl n hn).1 y hyC)).1
  have hSmall : ∀ δ : V, realLT realZero δ → ∃ n ∈ (ω : V),
      HasSmallMetricDiameter d δ (closure (metricTopologicalSpace d X) (b ‘ n)) := by
    intro δ hδ
    rcases hScale δ hδ with ⟨n, hn, hεδ⟩
    refine ⟨succ n, ω_succ_closed hn, ?_⟩
    intro y hy z hz
    exact realLT_trans ((hControl n hn).2 y hy z hz) hεδ
  rcases exists_points_in_neighborhoodSequence hDense.subset_space hg hSelect hb with
    ⟨s, hs, hPoints⟩
  rcases hd.complete.cauchy_has_limit
      (points_in_nestedSequence_isCauchy hd.isMetricOn hs hPoints hStep hSmall) with ⟨z, hzLimit⟩
  have hzC := hzLimit.mem_closures_of_nestedSequence hT hPoints hStep
  have hzU : z ∈ U := by
    rw [← hbZero]
    exact (mem_inter_iff.mp ((hControl 0 zero_mem_ω).1 z
      (hzC (succ 0) (ω_succ_closed zero_mem_ω)))).1
  refine ⟨z, mem_inter_iff.mpr ⟨hON z (hUO z hzU), ?_⟩⟩
  apply mem_countableIntersection.mpr
  refine ⟨hzLimit.point_mem_space, ?_⟩
  intro n hn
  exact (mem_inter_iff.mp ((hControl n hn).1 z (hzC (succ n) (ω_succ_closed hn)))).2

/-- The dense-intersection formulation of the Baire category theorem. -/
lemma IsPolishMetricOn.dense_countableIntersection {d X G : V}
    (hd : IsPolishMetricOn d X) (hG : IsDenseOpenSequence (metricTopologicalSpace d X) G) :
    IsDense (metricTopologicalSpace d X) (countableIntersection (metricTopologicalSpace d X) G) :=
  hd.isBaireSpace G hG

/-- Every stored Polish metric space is a Baire space, in ZF. -/
lemma IsPolishMetricSpace.isBaireSpace {M : V} (hM : IsPolishMetricSpace M) :
    IsBaireSpace (Metric.topologicalSpace M) :=
  IsPolishMetricOn.isBaireSpace hM

/-- A countable intersection of dense open subsets of a nonempty Polish
space is nonempty. The stronger density theorem above needs no nonemptiness. -/
lemma IsPolishMetricSpace.nonempty_countableIntersection {M G : V}
    (hM : IsPolishMetricSpace M) (hG : IsDenseOpenSequence (Metric.topologicalSpace M) G)
    (hNonempty : IsNonempty (Metric.space M)) :
    IsNonempty (countableIntersection (Metric.topologicalSpace M) G) := by
  have hT := Metric.topologicalSpace_isTopologicalSpace hM.isMetricSpace
  rcases hNonempty with ⟨x, hx⟩
  have hxSpace : x ∈ Topology.space (Metric.topologicalSpace M) := by
    simpa [Metric.topologicalSpace] using hx
  rcases (hM.isBaireSpace G hG).meets_neighborhood hxSpace
      (IsNeighborhood.of_open hT hT.space_mem_topology hxSpace) with ⟨y, hy⟩
  exact ⟨y, (mem_inter_iff.mp hy).2⟩

end ChoiceFreeConstruction

end LO.FirstOrder.SetTheory
