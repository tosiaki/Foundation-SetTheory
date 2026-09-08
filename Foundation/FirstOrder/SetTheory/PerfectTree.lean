module

public import Foundation.FirstOrder.SetTheory.Topology

@[expose] public section

namespace LO.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Read the left or right component of a splitting pair. -/
noncomputable def binaryPairChild (p i : V) : V :=
  open Classical in if i = 0 then kpair.π₁ p else kpair.π₂ p

instance binaryPairChild.definable : ℒₛₑₜ-function₂[V] binaryPairChild := by
  have hR : ℒₛₑₜ-relation₃[V] (fun y p i : V ↦
      (i = 0 ∧ y = kpair.π₁ p) ∨ (i ≠ 0 ∧ y = kpair.π₂ p)) := by
    definability
  have hEq : (fun y p i : V ↦ y = binaryPairChild p i) =
      (fun y p i : V ↦ (i = 0 ∧ y = kpair.π₁ p) ∨ (i ≠ 0 ∧ y = kpair.π₂ p)) := by
    funext y p i
    apply propext
    by_cases hi : i = 0 <;> simp [binaryPairChild, hi]
  change ℒₛₑₜ-relation₃[V] (fun y p i ↦ y = binaryPairChild p i)
  exact hEq ▸ hR

omit [V ⊧ₘ* 𝗭𝗙] in
@[simp] lemma binaryPairChild_zero (p : V) : binaryPairChild p 0 = kpair.π₁ p := by
  simp [binaryPairChild]

omit [V ⊧ₘ* 𝗭𝗙] in
@[simp] lemma binaryPairChild_one (p : V) : binaryPairChild p 1 = kpair.π₂ p := by
  simp [binaryPairChild]

/-- The state stores the depth and the neighborhood. `f` assigns a splitting
pair to each depth/neighborhood pair; `c` supplies the binary digits. -/
noncomputable def binarySchemeStep (f c s : V) : V :=
  ⟨succ (kpair.π₁ s), binaryPairChild
    (f ‘ ⟨kpair.π₁ s, kpair.π₂ s⟩ₖ) (c ‘ (kpair.π₁ s))⟩ₖ

instance binarySchemeStep.definable : ℒₛₑₜ-function₃[V] binarySchemeStep := by
  change ℒₛₑₜ-function₃[V] (fun f c s ↦
    ⟨succ (kpair.π₁ s), binaryPairChild
      (f ‘ ⟨kpair.π₁ s, kpair.π₂ s⟩ₖ) (c ‘ (kpair.π₁ s))⟩ₖ)
  definability

/-- Internal ZF recursion along a branch, starting at the root `U`. -/
noncomputable def binarySchemeState (f U c n : V) : V :=
  IsOrdinal.transfiniteRecursionValueFn
    (IsOrdinal.SuccLimitRecursionStep ⟨(0 : V), U⟩ₖ (binarySchemeStep f c)) n

omit [V ⊧ₘ* 𝗭𝗙] in
lemma binarySchemeState_definable (f U : V) :
    ℒₛₑₜ-function₂[V] (binarySchemeState f U) := by
  have hStep : ℒₛₑₜ-function₂[V] (binarySchemeStep f) := by definability
  let Φ : V → V → V := fun c r ↦
    IsOrdinal.SuccLimitRecursionStep ⟨(0 : V), U⟩ₖ (binarySchemeStep f c) r
  have hΦ : ℒₛₑₜ-function₂[V] Φ :=
    IsOrdinal.succLimitRecursionStep_definable_varF ⟨(0 : V), U⟩ₖ
      (binarySchemeStep f) hStep
  simpa [binarySchemeState, IsOrdinal.transfiniteRecursionValueFnVar, Φ] using
    (IsOrdinal.transfiniteRecursionValueFnVar_definable (Φ := Φ) hΦ)

lemma binarySchemeState_zero (f U c : V) :
    binarySchemeState f U c 0 = ⟨(0 : V), U⟩ₖ := by
  unfold binarySchemeState
  exact IsOrdinal.succLimitRecursionStep_zero_transfiniteRecursionValueFn
    ⟨(0 : V), U⟩ₖ (binarySchemeStep f c) (by definability)

lemma binarySchemeState_succ (f U c : V) {n : V} (hn : n ∈ (ω : V)) :
    binarySchemeState f U c (succ n) = binarySchemeStep f c (binarySchemeState f U c n) := by
  unfold binarySchemeState
  exact IsOrdinal.succLimitRecursionStep_successor_transfiniteRecursionValueFn
    ⟨(0 : V), U⟩ₖ (binarySchemeStep f c) (by definability) (IsOrdinal.nat hn)

lemma binarySchemeState_fst (f U c : V) {n : V} (hn : n ∈ (ω : V)) :
    kpair.π₁ (binarySchemeState f U c n) = n := by
  letI := binarySchemeState_definable (V := V) f U
  let P : V → Prop := fun n ↦ kpair.π₁ (binarySchemeState f U c n) = n
  have hP : ℒₛₑₜ-predicate[V] P := by dsimp [P]; definability
  apply naturalNumber_induction (P := P) hP ?_ ?_ n hn
  · simp [P, binarySchemeState_zero]
  · intro m hm ih
    simp [P, binarySchemeState_succ f U c hm, binarySchemeStep, ih]

/-- The neighborhood at a finite prefix; later digits of `c` are irrelevant. -/
noncomputable def binarySchemeNode (f U c n : V) : V :=
  kpair.π₂ (binarySchemeState f U c n)

omit [V ⊧ₘ* 𝗭𝗙] in
lemma binarySchemeNode_definable (f U : V) :
    ℒₛₑₜ-function₂[V] (binarySchemeNode f U) := by
  letI := binarySchemeState_definable (V := V) f U
  change ℒₛₑₜ-function₂[V] (fun c n ↦ kpair.π₂ (binarySchemeState f U c n))
  definability

@[simp] lemma binarySchemeNode_zero (f U c : V) : binarySchemeNode f U c 0 = U := by
  simp [binarySchemeNode, binarySchemeState_zero]

lemma binarySchemeNode_succ (f U c : V) {n : V} (hn : n ∈ (ω : V)) :
    binarySchemeNode f U c (succ n) =
      binaryPairChild (f ‘ ⟨n, binarySchemeNode f U c n⟩ₖ) (c ‘ n) := by
  simp [binarySchemeNode, binarySchemeState_succ f U c hn,
    binarySchemeStep, binarySchemeState_fst f U c hn]

/-- Prefix compatibility makes the branchwise recursion a single binary tree. -/
lemma binarySchemeNode_eq_of_prefix (f U : V) {c b n : V} (hn : n ∈ (ω : V))
    (hcb : ∀ i ∈ n, c ‘ i = b ‘ i) :
    binarySchemeNode f U c n = binarySchemeNode f U b n := by
  letI := binarySchemeNode_definable (V := V) f U
  let P : V → Prop := fun n ↦ ∀ c b : V,
    (∀ i ∈ n, c ‘ i = b ‘ i) → binarySchemeNode f U c n = binarySchemeNode f U b n
  have hP : ℒₛₑₜ-predicate[V] P := by
    letI : ℒₛₑₜ-function₂[V] value := value.definable
    change ℒₛₑₜ-predicate[V] (fun n ↦ ∀ c b : V,
      (∀ i ∈ n, c ‘ i = b ‘ i) → binarySchemeNode f U c n = binarySchemeNode f U b n)
    apply Language.Definable.all
    apply Language.Definable.all
    apply Language.Definable.imp
    · definability
    · apply Language.DefinableRel.comp (P := fun x y : V ↦ x = y)
      · exact Language.DefinableFunction₂.comp (F := binarySchemeNode f U)
          (by definability) (by definability)
      · exact Language.DefinableFunction₂.comp (F := binarySchemeNode f U)
          (by definability) (by definability)
  have hAll : ∀ n ∈ (ω : V), P n := by
    apply naturalNumber_induction (P := P) hP
    · intro c b _
      simp
    · intro m hm ih c b hcb
      rw [binarySchemeNode_succ f U c hm, binarySchemeNode_succ f U b hm,
        ih c b (fun i hi ↦ hcb i (mem_succ_iff.mpr (Or.inr hi))),
        hcb m (mem_succ_self m)]
  exact hAll n hn c b hcb

/-- The basis neighborhoods which meet the perfect set. -/
noncomputable def perfectActiveBasis (A B : V) : V :=
  {U ∈ B ; IsNonempty (U ∩ A)}

omit [V ⊧ₘ* 𝗭𝗙] in
@[simp] lemma mem_perfectActiveBasis {A B U : V} :
    U ∈ perfectActiveBasis A B ↔ U ∈ B ∧ IsNonempty (U ∩ A) := by
  simp [perfectActiveBasis]

/-- Replacement builds one selector for every depth and active neighborhood.
The supplied scale is an internal sequence of positive reals. -/
lemma exists_metricBinarySelector {d X A B e ε : V}
    (hd : IsMetricOn d X) (hA : IsPerfect (metricTopologicalSpace d X) A)
    (hB : IsBasisFor (metricTopologicalSpace d X) B)
    (he : e ∈ (ω : V) ^ B) (heInj : Injective e)
    (hε : ∀ n ∈ (ω : V), realLT realZero (ε ‘ n)) :
    ∃ f : V, IsFunction f ∧ domain f = (ω : V) ×ˢ perfectActiveBasis A B ∧
      ∀ n ∈ (ω : V), ∀ U ∈ perfectActiveBasis A B,
        (f ‘ ⟨n, U⟩ₖ) ∈ perfectActiveBasis A B ×ˢ perfectActiveBasis A B ∧
        IsSmallClosureSplit d X A (ε ‘ n) U
          (kpair.π₁ (f ‘ ⟨n, U⟩ₖ)) (kpair.π₂ (f ‘ ⟨n, U⟩ₖ)) := by
  let R : V → V → Prop := fun s p ↦ p ∈ B ×ˢ B ∧
    IsSmallClosureSplit d X A (ε ‘ (kpair.π₁ s)) (kpair.π₂ s) (kpair.π₁ p) (kpair.π₂ p) ∧
    ∀ q ∈ B ×ˢ B,
      IsSmallClosureSplit d X A (ε ‘ (kpair.π₁ s)) (kpair.π₂ s) (kpair.π₁ q) (kpair.π₂ q) →
      countableProductCode e e p ⊆ countableProductCode e e q
  have hR : ℒₛₑₜ-relation[V] R := by
    letI := isSmallClosureSplit_definable (V := V) d X A
    letI : ℒₛₑₜ-function₂[V] value := value.definable
    dsimp [R]
    definability
  have hfun : ∀ s ∈ (ω : V) ×ˢ perfectActiveBasis A B, ∃! p, R s p := by
    intro s hs
    rcases mem_prod_iff.mp hs with ⟨n, hn, U, hU, rfl⟩
    rcases mem_perfectActiveBasis.mp hU with ⟨hUB, hUA⟩
    simpa [R] using exists_unique_least_small_closure_basis_pair
      hd hA hB he heInj (hB.mem_topology hUB) hUA (hε n hn)
  rcases replacement_graph_exists_on_of_definableRelation
      ((ω : V) ×ˢ perfectActiveBasis A B) R hR hfun with ⟨f, hf, hDom, hGraph⟩
  letI : IsFunction f := hf
  refine ⟨f, hf, hDom, ?_⟩
  intro n hn U hU
  have hs : ⟨n, U⟩ₖ ∈ (ω : V) ×ˢ perfectActiveBasis A B :=
    mem_prod_iff.mpr ⟨n, hn, U, hU, rfl⟩
  have hsDom : ⟨n, U⟩ₖ ∈ domain f := by simpa [hDom] using hs
  have hp := (hGraph ⟨n, U⟩ₖ hs (f ‘ ⟨n, U⟩ₖ)).1
    ((IsFunction.value_eq_iff_kpair_mem hsDom).mp rfl)
  have hSplit : IsSmallClosureSplit d X A (ε ‘ n) U
      (kpair.π₁ (f ‘ ⟨n, U⟩ₖ)) (kpair.π₂ (f ‘ ⟨n, U⟩ₖ)) := by
    simpa [R] using hp.2.1
  refine ⟨?_, hSplit⟩
  rcases mem_prod_iff.mp hp.1 with ⟨P, hP, Q, hQ, hpEq⟩
  have hPA : IsNonempty (P ∩ A) := by simpa [hpEq] using hSplit.1
  have hQA : IsNonempty (Q ∩ A) := by simpa [hpEq] using hSplit.2.1
  rw [hpEq]
  exact mem_prod_iff.mpr ⟨P, mem_perfectActiveBasis.mpr ⟨hP, hPA⟩,
    Q, mem_perfectActiveBasis.mpr ⟨hQ, hQA⟩, rfl⟩

/-- Invariance of the domain under binary recursion. -/
lemma binarySchemeNode_mem (f U D : V)
    (hU : U ∈ D)
    (hf : ∀ n ∈ (ω : V), ∀ W ∈ D, (f ‘ ⟨n, W⟩ₖ) ∈ D ×ˢ D)
    {c n : V} (hn : n ∈ (ω : V)) : binarySchemeNode f U c n ∈ D := by
  letI := binarySchemeNode_definable (V := V) f U
  let P : V → Prop := fun n ↦ binarySchemeNode f U c n ∈ D
  have hP : ℒₛₑₜ-predicate[V] P := by dsimp [P]; definability
  apply naturalNumber_induction (P := P) hP ?_ ?_ n hn
  · simpa [P] using hU
  · intro m hm ih
    have hp := hf m hm (binarySchemeNode f U c m) ih
    rcases mem_prod_iff.mp hp with ⟨L, hL, R, hR, hpEq⟩
    dsimp [P]
    rw [binarySchemeNode_succ f U c hm, hpEq]
    classical
    by_cases hi : c ‘ m = 0 <;> simp [binaryPairChild, hi, hL, hR]

/-- Internal finite binary strings, paired with their lengths. -/
noncomputable def binaryPrefixes : V :=
  {p ∈ (ω : V) ×ˢ ℘ ((ω : V) ×ˢ (2 : V)) ;
    kpair.π₂ p ∈ (2 : V) ^ kpair.π₁ p}

omit [V ⊧ₘ* 𝗭𝗙] in
@[simp] lemma kpair_mem_binaryPrefixes {n c : V} :
    ⟨n, c⟩ₖ ∈ (binaryPrefixes : V) ↔ n ∈ (ω : V) ∧ c ∈ (2 : V) ^ n := by
  constructor
  · intro hp
    rcases mem_sep_iff.mp hp with ⟨hp, hc⟩
    exact ⟨(kpair_mem_iff.mp hp).1, by simpa using hc⟩
  · rintro ⟨hn, hc⟩
    apply mem_sep_iff.mpr
    refine ⟨kpair_mem_iff.mpr ⟨hn, mem_power_iff.mpr ?_⟩, by simpa using hc⟩
    intro p hp
    rcases mem_prod_iff.mp (subset_prod_of_mem_function hc p hp) with ⟨i, hi, b, hb, rfl⟩
    exact mem_prod_iff.mpr ⟨i, IsOrdinal.ω.transitive _ hn _ hi, b, hb, rfl⟩

/-- The entire binary tree is a single internal function on finite strings. -/
lemma exists_binarySchemeTree (f U D : V) (hU : U ∈ D)
    (hf : ∀ n ∈ (ω : V), ∀ W ∈ D, (f ‘ ⟨n, W⟩ₖ) ∈ D ×ˢ D) :
    ∃ t ∈ D ^ (binaryPrefixes : V),
      ∀ n ∈ (ω : V), ∀ c ∈ (2 : V) ^ n,
        t ‘ ⟨n, c⟩ₖ = binarySchemeNode f U c n := by
  letI := binarySchemeNode_definable (V := V) f U
  let F : V → V := fun p ↦ binarySchemeNode f U (kpair.π₂ p) (kpair.π₁ p)
  have hDef : ℒₛₑₜ-function₁[V] F := by
    change ℒₛₑₜ-function₁[V] (fun p ↦ binarySchemeNode f U (kpair.π₂ p) (kpair.π₁ p))
    exact Language.DefinableFunction₂.comp (F := binarySchemeNode f U) (by definability) (by definability)
  have hMem : ∀ p ∈ (binaryPrefixes : V), F p ∈ D := by
    intro p hp
    have hpProd := (mem_sep_iff.mp hp).1
    rcases mem_prod_iff.mp hpProd with ⟨n, hn, c, _, rfl⟩
    simpa [F] using binarySchemeNode_mem f U D hU hf (c := c) hn
  rcases graph_exists_mem_function_of_definableFunction
      (binaryPrefixes : V) D F hDef hMem with ⟨t, ht, hGraph⟩
  refine ⟨t, ht, ?_⟩
  intro n hn c hc
  have hp : ⟨n, c⟩ₖ ∈ (binaryPrefixes : V) := kpair_mem_binaryPrefixes.mpr ⟨hn, hc⟩
  letI : IsFunction t := IsFunction.of_mem ht
  have hpDom : ⟨n, c⟩ₖ ∈ domain t := by simpa [domain_eq_of_mem_function ht] using hp
  have hval := (hGraph ⟨n, c⟩ₖ hp (t ‘ ⟨n, c⟩ₖ)).1
    ((IsFunction.value_eq_iff_kpair_mem hpDom).mp rfl)
  simpa [F] using hval

/-- Each branch of neighborhoods is an internal set-theoretic sequence. -/
lemma exists_binarySchemeBranch (f U D c : V) (hU : U ∈ D)
    (hf : ∀ n ∈ (ω : V), ∀ W ∈ D, (f ‘ ⟨n, W⟩ₖ) ∈ D ×ˢ D) :
    ∃ b ∈ D ^ (ω : V), ∀ n ∈ (ω : V), b ‘ n = binarySchemeNode f U c n := by
  letI := binarySchemeNode_definable (V := V) f U
  have hDef : ℒₛₑₜ-function₁[V] (fun n ↦ binarySchemeNode f U c n) := by definability
  rcases graph_exists_mem_function_of_definableFunction (ω : V) D
      (fun n ↦ binarySchemeNode f U c n) hDef
      (fun n hn ↦ binarySchemeNode_mem f U D hU hf hn) with ⟨b, hb, hGraph⟩
  refine ⟨b, hb, ?_⟩
  intro n hn
  letI : IsFunction b := IsFunction.of_mem hb
  have hnDom : n ∈ domain b := by simpa [domain_eq_of_mem_function hb] using hn
  exact (hGraph n hn (b ‘ n)).1 ((IsFunction.value_eq_iff_kpair_mem hnDom).mp rfl)

/-- The recursively chosen children inherit the metric selector's bounds. -/
lemma binarySchemeNode_metric_control {d X A B ε f U c n : V}
    (hU : U ∈ perfectActiveBasis A B)
    (hf : ∀ n ∈ (ω : V), ∀ W ∈ perfectActiveBasis A B,
      (f ‘ ⟨n, W⟩ₖ) ∈ perfectActiveBasis A B ×ˢ perfectActiveBasis A B ∧
      IsSmallClosureSplit d X A (ε ‘ n) W
        (kpair.π₁ (f ‘ ⟨n, W⟩ₖ)) (kpair.π₂ (f ‘ ⟨n, W⟩ₖ)))
    (hn : n ∈ (ω : V)) :
    closure (metricTopologicalSpace d X) (binarySchemeNode f U c (succ n)) ⊆
      binarySchemeNode f U c n ∧
    HasSmallMetricDiameter d (ε ‘ n)
      (closure (metricTopologicalSpace d X) (binarySchemeNode f U c (succ n))) := by
  have hNode := binarySchemeNode_mem f U (perfectActiveBasis A B) hU
    (fun n hn W hW ↦ (hf n hn W hW).1) (c := c) hn
  have hSplit := (hf n hn (binarySchemeNode f U c n) hNode).2
  rw [binarySchemeNode_succ f U c hn]
  classical
  by_cases hi : c ‘ n = 0
  · simp only [binaryPairChild, if_pos hi]
    exact ⟨hSplit.2.2.1, hSplit.2.2.2.2.2.1⟩
  · simp only [binaryPairChild, if_neg hi]
    exact ⟨hSplit.2.2.2.1, hSplit.2.2.2.2.2.2⟩

/-- Different binary digits at the same prefix give disjoint successor
closures, the separation property used for the eventual injection. -/
lemma binarySchemeNode_disjoint_at_split {d X A B ε f U c b n : V}
    (hU : U ∈ perfectActiveBasis A B)
    (hf : ∀ n ∈ (ω : V), ∀ W ∈ perfectActiveBasis A B,
      (f ‘ ⟨n, W⟩ₖ) ∈ perfectActiveBasis A B ×ˢ perfectActiveBasis A B ∧
      IsSmallClosureSplit d X A (ε ‘ n) W
        (kpair.π₁ (f ‘ ⟨n, W⟩ₖ)) (kpair.π₂ (f ‘ ⟨n, W⟩ₖ)))
    (hn : n ∈ (ω : V)) (hPrefix : ∀ i ∈ n, c ‘ i = b ‘ i)
    (hc : c ‘ n ∈ (2 : V)) (hb : b ‘ n ∈ (2 : V)) (hne : c ‘ n ≠ b ‘ n) :
    closure (metricTopologicalSpace d X) (binarySchemeNode f U c (succ n)) ∩
      closure (metricTopologicalSpace d X) (binarySchemeNode f U b (succ n)) = ∅ := by
  have hNode := binarySchemeNode_mem f U (perfectActiveBasis A B) hU
    (fun n hn W hW ↦ (hf n hn W hW).1) (c := b) hn
  have hDisj := (hf n hn (binarySchemeNode f U b n) hNode).2.2.2.2.2.1
  rw [binarySchemeNode_succ f U c hn, binarySchemeNode_succ f U b hn,
    binarySchemeNode_eq_of_prefix f U hn hPrefix]
  rcases (mem_two_iff _).mp hc with hc | hc <;>
    rcases (mem_two_iff _).mp hb with hb | hb
  · exact (hne (hc.trans hb.symm)).elim
  · simpa [hc, hb] using hDisj
  · simpa [hc, hb, inter_comm] using hDisj
  · exact (hne (hc.trans hb.symm)).elim

/-- A countably coded dense set supplies canonical points in every nonempty
open set of an internal family. No enumeration or choice of a dense sequence
is required: the point with least code is unique. -/
lemma exists_densePointSelector {T D e H : V}
    (hT : IsTopologicalSpace T) (hD : IsDense T D)
    (he : e ∈ (ω : V) ^ D) (heInj : Injective e)
    (hH : ∀ U ∈ H, U ∈ Topology.topology T ∧ IsNonempty U) :
    ∃ g ∈ D ^ H, ∀ U ∈ H, g ‘ U ∈ U := by
  let R : V → V → Prop := fun U x ↦ x ∈ D ∧ x ∈ U ∧
    ∀ y ∈ D, y ∈ U → e ‘ x ⊆ e ‘ y
  have hR : ℒₛₑₜ-relation[V] R := by
    letI : ℒₛₑₜ-function₂[V] value := value.definable
    change ℒₛₑₜ-relation[V] (fun U x ↦ x ∈ D ∧ x ∈ U ∧
      ∀ y ∈ D, y ∈ U → e ‘ x ⊆ e ‘ y)
    definability
  have hfun : ∀ U ∈ H, ∃! x, R U x := by
    intro U hUH
    rcases (hH U hUH).2 with ⟨a, ha⟩
    have haX := hT.isTopologyOn.member_subset_space (hH U hUH).1 a ha
    rcases hD.meets_neighborhood haX
      (IsNeighborhood.of_open hT (hH U hUH).1 ha) with ⟨x, hx⟩
    exact exists_unique_least_code_of_countable_pred he heInj
      (by definability) ⟨x, (mem_inter_iff.mp hx).2, (mem_inter_iff.mp hx).1⟩
  rcases replacement_graph_exists_on_of_definableRelation H R hR hfun with
    ⟨g, hg, hDom, hGraph⟩
  letI : IsFunction g := hg
  have hValue : ∀ U ∈ H, R U (g ‘ U) := by
    intro U hUH
    have hUDom : U ∈ domain g := by simpa [hDom] using hUH
    exact (hGraph U hUH (g ‘ U)).1 ((IsFunction.value_eq_iff_kpair_mem hUDom).mp rfl)
  refine ⟨g, ?_, fun U hUH ↦ (hValue U hUH).2.1⟩
  apply mem_function.intro
  · intro p hp
    rcases mem_prod_iff.mp (subset_prod_of_mem_function (IsFunction.mem_function g) p hp) with
      ⟨U, hUDom, x, _, rfl⟩
    have hUH : U ∈ H := by simpa [hDom] using hUDom
    exact mem_prod_iff.mpr ⟨U, hUH, x, ((hGraph U hUH x).1 hp).1, rfl⟩
  · intro U hUH
    rcases hfun U hUH with ⟨x, hx, hUnique⟩
    exact ⟨x, (hGraph U hUH x).2 hx, fun y hy ↦ hUnique y ((hGraph U hUH y).1 hy)⟩

omit [V ⊧ₘ* 𝗭𝗙] in
/-- Consecutive nesting implies nesting between any two internal natural
indices. The induction predicate is first-order definable. -/
lemma nestedSequence_antitone {b : V}
    (hStep : ∀ n ∈ (ω : V), b ‘ (succ n) ⊆ b ‘ n)
    {m n : V} (hm : m ∈ (ω : V)) (hn : n ∈ (ω : V)) (hmn : m ⊆ n) :
    b ‘ n ⊆ b ‘ m := by
  let P : V → Prop := fun n ↦ ∀ m ∈ (ω : V), m ⊆ n → b ‘ n ⊆ b ‘ m
  have hP : ℒₛₑₜ-predicate[V] P := by
    letI : ℒₛₑₜ-function₂[V] value := value.definable
    change ℒₛₑₜ-predicate[V] (fun n ↦ ∀ m ∈ (ω : V), m ⊆ n → b ‘ n ⊆ b ‘ m)
    definability
  have hAll : ∀ n ∈ (ω : V), P n := by
    apply naturalNumber_induction (P := P) hP
    · intro m _ hm0
      have hmEq : m = 0 := subset_empty_iff_eq_empty.mp hm0
      rw [hmEq]
    · intro n hn ih m hm hmn
      letI : IsOrdinal n := IsOrdinal.nat hn
      letI : IsOrdinal m := IsOrdinal.nat hm
      rcases IsOrdinal.subset_iff.mp hmn with hEq | hMem
      · rw [hEq]
      · have hmn' : m ⊆ n := IsOrdinal.subset_iff.mpr (mem_succ_iff.mp hMem)
        exact subset_trans (hStep n hn) (ih m hm hmn')
  exact hAll n hn m hm hmn

omit [V ⊧ₘ* 𝗭𝗙] in
/-- Selecting one dense point in each nested neighborhood gives a sequence
of points, represented internally as a set. -/
lemma exists_points_in_neighborhoodSequence {T D H g b : V}
    (hD : D ⊆ Topology.space T) (hg : g ∈ D ^ H)
    (hSelect : ∀ U ∈ H, g ‘ U ∈ U) (hb : b ∈ H ^ (ω : V)) :
    ∃ s : V, IsSequenceIn T s ∧ ∀ n ∈ (ω : V), s ‘ n ∈ b ‘ n := by
  let F : V → V := fun n ↦ g ‘ (b ‘ n)
  have hF : ℒₛₑₜ-function₁[V] F := by
    letI : ℒₛₑₜ-function₂[V] value := value.definable
    change ℒₛₑₜ-function₁[V] (fun n ↦ g ‘ (b ‘ n))
    definability
  have hbVal : ∀ n ∈ (ω : V), b ‘ n ∈ H := fun n hn ↦
    range_subset_of_mem_function hb _ (SetTheory.value_mem_range hb hn)
  have hMem : ∀ n ∈ (ω : V), F n ∈ Topology.space T := by
    intro n hn
    exact hD _ (range_subset_of_mem_function hg _ (SetTheory.value_mem_range hg (hbVal n hn)))
  rcases graph_exists_mem_function_of_definableFunction (ω : V) (Topology.space T) F hF hMem with
    ⟨s, hs, hGraph⟩
  refine ⟨s, hs, ?_⟩
  intro n hn
  letI : IsFunction s := IsFunction.of_mem hs
  have hnDom : n ∈ domain s := by simpa [domain_eq_of_mem_function hs] using hn
  have hVal := (hGraph n hn (s ‘ n)).1 ((IsFunction.value_eq_iff_kpair_mem hnDom).mp rfl)
  rw [hVal]
  exact hSelect _ (hbVal n hn)

/-- Points in nested neighborhoods of vanishing diameter form a Cauchy
sequence. The diameter condition is imposed on closures for later use. -/
lemma points_in_nestedSequence_isCauchy {d X b s : V} (hd : IsMetricOn d X)
    (hs : IsSequenceIn (metricTopologicalSpace d X) s)
    (hPoint : ∀ n ∈ (ω : V), s ‘ n ∈ b ‘ n)
    (hStep : ∀ n ∈ (ω : V), b ‘ (succ n) ⊆ b ‘ n)
    (hSmall : ∀ δ : V, realLT realZero δ → ∃ N ∈ (ω : V),
      HasSmallMetricDiameter d δ (closure (metricTopologicalSpace d X) (b ‘ N))) :
    IsCauchySequence d X s := by
  refine ⟨hs, ?_⟩
  intro δ hδ
  rcases hSmall δ hδ with ⟨N, hN, hDiam⟩
  refine ⟨N, hN, ?_⟩
  intro m hm hNm n hn hNn
  have hT := metricTopologicalSpace_isTopologicalSpace hd
  have hmC := hT.subset_closure _
    (mem_inter_iff.mpr ⟨nestedSequence_antitone hStep hN hm hNm _ (hPoint m hm),
      hs.value_mem_space hm⟩)
  have hnC := hT.subset_closure _
    (mem_inter_iff.mpr ⟨nestedSequence_antitone hStep hN hn hNn _ (hPoint n hn),
      hs.value_mem_space hn⟩)
  exact hDiam _ hmC _ hnC

omit [V ⊧ₘ* 𝗭𝗙] in
lemma IsSequenceLimit.mem_closures_of_nestedSequence {T b s x : V}
    (hT : IsTopologicalSpace T) (hx : IsSequenceLimit T s x)
    (hPoint : ∀ n ∈ (ω : V), s ‘ n ∈ b ‘ n)
    (hStep : ∀ n ∈ (ω : V), b ‘ (succ n) ⊆ b ‘ n) :
    ∀ N ∈ (ω : V), x ∈ closure T (b ‘ N) := by
  intro N hN
  apply hx.mem_closed_of_eventually_mem hT.closure_isClosed
  refine ⟨N, hN, ?_⟩
  intro n hn hNn
  exact hT.subset_closure _ (mem_inter_iff.mpr
    ⟨nestedSequence_antitone hStep hN hn hNn _ (hPoint n hn), hx.value_mem_space hn⟩)

omit [V ⊧ₘ* 𝗭𝗙] in
/-- Vanishing closure diameters identify at most one common point. -/
lemma eq_of_mem_shrinking_closures {d X b x y : V} (hd : IsMetricOn d X)
    (hx : x ∈ X) (hy : y ∈ X)
    (hxC : ∀ n ∈ (ω : V), x ∈ closure (metricTopologicalSpace d X) (b ‘ n))
    (hyC : ∀ n ∈ (ω : V), y ∈ closure (metricTopologicalSpace d X) (b ‘ n))
    (hSmall : ∀ δ : V, realLT realZero δ → ∃ N ∈ (ω : V),
      HasSmallMetricDiameter d δ (closure (metricTopologicalSpace d X) (b ‘ N))) :
    x = y := by
  classical
  by_contra hne
  have hPos : realLT realZero (d ‘ ⟨x, y⟩ₖ) :=
    realLT_of_realLE_of_ne (hd.nonneg x hx y hy)
      (fun hzero ↦ hne (hd.eq_of_zero x hx y hy hzero.symm))
  rcases hSmall _ hPos with ⟨N, hN, hDiam⟩
  exact realLT_irrefl (hDiam x (hxC N hN) y (hyC N hN))

/-- A common point of shrinking closures lies in every closed set met by
the neighborhoods. Only a single finite witness from a neighborhood is used. -/
lemma mem_closed_of_mem_shrinking_closures {d X A b x : V}
    (hd : IsMetricOn d X) (hA : IsClosed (metricTopologicalSpace d X) A)
    (hx : x ∈ X) (hMeet : ∀ n ∈ (ω : V), IsNonempty ((b ‘ n) ∩ A))
    (hxC : ∀ n ∈ (ω : V), x ∈ closure (metricTopologicalSpace d X) (b ‘ n))
    (hSmall : ∀ δ : V, realLT realZero δ → ∃ N ∈ (ω : V),
      HasSmallMetricDiameter d δ (closure (metricTopologicalSpace d X) (b ‘ N))) :
    x ∈ A := by
  classical
  by_contra hxA
  have hOpen : X \ A ∈ basisTopology (metricBasis d X) X := by
    simpa [metricTopology] using hA.complement_mem
  rcases (mem_basisTopology_iff.mp hOpen).2 x (mem_sdiff_iff.mpr ⟨hx, hxA⟩) with
    ⟨O, hO, hxO, hOA⟩
  rcases mem_metricBasis_iff.mp hO with ⟨_, a, ha, r, hr, rfl⟩
  have hax := (mem_metricBall_iff.mp hxO).2
  let δ := realAdd r (realNeg (d ‘ ⟨a, x⟩ₖ))
  have hδ : realLT realZero δ :=
    (realLT_iff_realZero_LT_add_neg (hd.value_mem_reals ha hx) hr.2.1).1 hax
  rcases hSmall δ hδ with ⟨N, hN, hDiam⟩
  rcases hMeet N hN with ⟨y, hy⟩
  have hyA := (mem_inter_iff.mp hy).2
  have hyX : y ∈ X := by simpa using hA.subset_space y hyA
  have hyC := (metricTopologicalSpace_isTopologicalSpace hd).subset_closure _
    (mem_inter_iff.mpr ⟨(mem_inter_iff.mp hy).1, by simpa using hyX⟩)
  have hyBall : y ∈ metricBall d X x δ :=
    mem_metricBall_iff.mpr ⟨hyX, hDiam x (hxC N hN) y hyC⟩
  have hyParent := hd.metricBall_subset_of_radius_le_sub ha hx hax
    (realLE_refl hδ.2.1) y hyBall
  exact (mem_sdiff_iff.mp (hOA y hyParent)).2 hyA

/-- Completeness turns a supplied internal sequence of points into the
unique point of a shrinking nested system, lying in the closed set it meets. -/
lemma existsUnique_point_in_nested_closures {d X A b s : V}
    (hd : IsCompleteMetricOn d X) (hA : IsClosed (metricTopologicalSpace d X) A)
    (hs : IsSequenceIn (metricTopologicalSpace d X) s)
    (hPoint : ∀ n ∈ (ω : V), s ‘ n ∈ b ‘ n)
    (hStep : ∀ n ∈ (ω : V), b ‘ (succ n) ⊆ b ‘ n)
    (hMeet : ∀ n ∈ (ω : V), IsNonempty ((b ‘ n) ∩ A))
    (hSmall : ∀ δ : V, realLT realZero δ → ∃ N ∈ (ω : V),
      HasSmallMetricDiameter d δ (closure (metricTopologicalSpace d X) (b ‘ N))) :
    ∃! x : V, x ∈ A ∧ ∀ n ∈ (ω : V), x ∈ closure (metricTopologicalSpace d X) (b ‘ n) := by
  rcases hd.cauchy_has_limit (points_in_nestedSequence_isCauchy hd.isMetricOn hs hPoint hStep hSmall) with
    ⟨x, hx⟩
  have hxC := hx.mem_closures_of_nestedSequence (metricTopologicalSpace_isTopologicalSpace hd.isMetricOn)
    hPoint hStep
  have hxX : x ∈ X := by simpa using hx.point_mem_space
  have hxA := mem_closed_of_mem_shrinking_closures hd.isMetricOn hA hxX hMeet hxC hSmall
  refine ExistsUnique.intro x ⟨hxA, hxC⟩ ?_
  intro y hy
  exact eq_of_mem_shrinking_closures hd.isMetricOn
    (by simpa using hA.subset_space y hy.1) hxX hy.2 hxC hSmall

/-- Every branch of the metric binary scheme determines exactly one point
of the perfect set. The dense-point selector is shared by all branches. -/
lemma existsUnique_binarySchemePoint {d X A B ε f U D g c : V}
    (hd : IsCompleteMetricOn d X) (hA : IsPerfect (metricTopologicalSpace d X) A)
    (hB : IsBasisFor (metricTopologicalSpace d X) B)
    (hU : U ∈ perfectActiveBasis A B)
    (hD : D ⊆ Topology.space (metricTopologicalSpace d X))
    (hg : g ∈ D ^ perfectActiveBasis A B)
    (hSelect : ∀ W ∈ perfectActiveBasis A B, g ‘ W ∈ W)
    (hf : ∀ n ∈ (ω : V), ∀ W ∈ perfectActiveBasis A B,
      (f ‘ ⟨n, W⟩ₖ) ∈ perfectActiveBasis A B ×ˢ perfectActiveBasis A B ∧
      IsSmallClosureSplit d X A (ε ‘ n) W
        (kpair.π₁ (f ‘ ⟨n, W⟩ₖ)) (kpair.π₂ (f ‘ ⟨n, W⟩ₖ)))
    (hScale : ∀ δ : V, realLT realZero δ → ∃ n ∈ (ω : V), realLT (ε ‘ n) δ) :
    ∃! x : V, x ∈ A ∧ ∀ n ∈ (ω : V),
      x ∈ closure (metricTopologicalSpace d X) (binarySchemeNode f U c n) := by
  rcases exists_binarySchemeBranch f U (perfectActiveBasis A B) c hU
      (fun n hn W hW ↦ (hf n hn W hW).1) with ⟨b, hb, hVal⟩
  rcases exists_points_in_neighborhoodSequence hD hg hSelect hb with ⟨s, hs, hPoint⟩
  have hActive : ∀ n ∈ (ω : V), b ‘ n ∈ perfectActiveBasis A B := fun n hn ↦
    range_subset_of_mem_function hb _ (SetTheory.value_mem_range hb hn)
  have hControl : ∀ n ∈ (ω : V),
      closure (metricTopologicalSpace d X) (b ‘ (succ n)) ⊆ b ‘ n ∧
      HasSmallMetricDiameter d (ε ‘ n) (closure (metricTopologicalSpace d X) (b ‘ (succ n))) := by
    intro n hn
    have h := binarySchemeNode_metric_control hU hf (c := c) hn
    rw [← hVal (succ n) (ω_succ_closed hn), ← hVal n hn] at h
    exact h
  have hStep : ∀ n ∈ (ω : V), b ‘ (succ n) ⊆ b ‘ n := by
    intro n hn x hx
    have hWB := (mem_perfectActiveBasis.mp (hActive (succ n) (ω_succ_closed hn))).1
    have hxX := hB.isBasisOn.member_subset_space hWB x hx
    exact (hControl n hn).1 x
      ((metricTopologicalSpace_isTopologicalSpace hd.isMetricOn).subset_closure _
        (mem_inter_iff.mpr ⟨hx, hxX⟩))
  have hSmall : ∀ δ : V, realLT realZero δ → ∃ N ∈ (ω : V),
      HasSmallMetricDiameter d δ (closure (metricTopologicalSpace d X) (b ‘ N)) := by
    intro δ hδ
    rcases hScale δ hδ with ⟨n, hn, hlt⟩
    refine ⟨succ n, ω_succ_closed hn, ?_⟩
    intro x hx y hy
    exact realLT_trans ((hControl n hn).2 x hx y hy) hlt
  have hMeet : ∀ n ∈ (ω : V), IsNonempty ((b ‘ n) ∩ A) :=
    fun n hn ↦ (mem_perfectActiveBasis.mp (hActive n hn)).2
  rcases existsUnique_point_in_nested_closures hd hA.isClosed hs hPoint hStep hMeet hSmall with
    ⟨x, hx, hUnique⟩
  refine ExistsUnique.intro x ⟨hx.1, ?_⟩ ?_
  · intro n hn
    simpa [hVal n hn] using hx.2 n hn
  · intro y hy
    apply hUnique y
    exact ⟨hy.1, fun n hn ↦ by simpa [hVal n hn] using hy.2 n hn⟩

/-- A common branch point determines all binary digits. Induction replaces
an explicit least-disagreement construction. -/
lemma binaryBranches_eq_of_common_point {d X A B ε f U c b x : V}
    (hU : U ∈ perfectActiveBasis A B)
    (hf : ∀ n ∈ (ω : V), ∀ W ∈ perfectActiveBasis A B,
      (f ‘ ⟨n, W⟩ₖ) ∈ perfectActiveBasis A B ×ˢ perfectActiveBasis A B ∧
      IsSmallClosureSplit d X A (ε ‘ n) W
        (kpair.π₁ (f ‘ ⟨n, W⟩ₖ)) (kpair.π₂ (f ‘ ⟨n, W⟩ₖ)))
    (hc : c ∈ (2 : V) ^ (ω : V)) (hb : b ∈ (2 : V) ^ (ω : V))
    (hxc : ∀ n ∈ (ω : V), x ∈ closure (metricTopologicalSpace d X) (binarySchemeNode f U c n))
    (hxb : ∀ n ∈ (ω : V), x ∈ closure (metricTopologicalSpace d X) (binarySchemeNode f U b n)) :
    c = b := by
  classical
  let P : V → Prop := fun n ↦ ∀ i ∈ n, c ‘ i = b ‘ i
  have hP : ℒₛₑₜ-predicate[V] P := by
    letI : ℒₛₑₜ-function₂[V] value := value.definable
    change ℒₛₑₜ-predicate[V] (fun n ↦ ∀ i ∈ n, c ‘ i = b ‘ i)
    definability
  have hAll : ∀ n ∈ (ω : V), P n := by
    apply naturalNumber_induction (P := P) hP
    · intro i hi
      exact (not_mem_empty hi).elim
    · intro n hn ih
      have hnEq : c ‘ n = b ‘ n := by
        by_contra hne
        have hDisj := binarySchemeNode_disjoint_at_split hU hf hn ih
          (range_subset_of_mem_function hc _ (SetTheory.value_mem_range hc hn))
          (range_subset_of_mem_function hb _ (SetTheory.value_mem_range hb hn)) hne
        have hxBoth := mem_inter_iff.mpr
          ⟨hxc (succ n) (ω_succ_closed hn), hxb (succ n) (ω_succ_closed hn)⟩
        rw [hDisj] at hxBoth
        exact not_mem_empty hxBoth
      intro i hi
      rcases mem_succ_iff.mp hi with rfl | hi
      · exact hnEq
      · exact ih i hi
  have hVals : ∀ n ∈ (ω : V), c ‘ n = b ‘ n := fun n hn ↦
    hAll (succ n) (ω_succ_closed hn) n (mem_succ_self n)
  apply function_ext hc hb
  intro n hn y _ hny
  letI : IsFunction b := IsFunction.of_mem hb
  have hnDom : n ∈ domain b := by simpa [domain_eq_of_mem_function hb] using hn
  apply (IsFunction.value_eq_iff_kpair_mem hnDom).mp
  exact (hVals n hn).symm.trans (value_eq_of_kpair_mem hc hny)

/-- A fixed internal sequence of positive scales arbitrarily close to zero. -/
lemma exists_positive_shrinking_scale :
    ∃ ε : V, (∀ n ∈ (ω : V), realLT realZero (ε ‘ n)) ∧
      ∀ δ : V, realLT realZero δ → ∃ n ∈ (ω : V), realLT (ε ‘ n) δ := by
  rcases graph_exists_mem_function_of_definableFunction (ω : V) (reals : V)
      metricSequenceWeight metricSequenceWeight.definable
      (fun n hn ↦ metricSequenceWeight_mem_reals hn) with ⟨ε, hε, hGraph⟩
  have hVal : ∀ n ∈ (ω : V), ε ‘ n = metricSequenceWeight n := by
    intro n hn
    letI : IsFunction ε := IsFunction.of_mem hε
    have hnDom : n ∈ domain ε := by simpa [domain_eq_of_mem_function hε] using hn
    exact (hGraph n hn (ε ‘ n)).1 ((IsFunction.value_eq_iff_kpair_mem hnDom).mp rfl)
  refine ⟨ε, fun n hn ↦ by simpa [hVal n hn] using metricSequenceWeight_pos hn, ?_⟩
  intro δ hδ
  rcases exists_inv_nat_real_lt_of_pos hδ with ⟨N, hN, hN0, hInv⟩
  refine ⟨N, hN, ?_⟩
  rw [hVal N hN]
  exact metricSequenceWeight_lt_of_not_mem_prefix hN hN0 hInv hN (mem_irrefl N)

/-- In ZF, Cantor space injects into every nonempty perfect subset of a
complete separable metric space. All choices along the tree are least-code
selections; branch points are assembled by unique Replacement. -/
lemma cantor_cardLE_of_nonempty_perfect_polish {d X A : V}
    (hd : IsPolishMetricOn d X) (hA : IsPerfect (metricTopologicalSpace d X) A)
    (hNonempty : IsNonempty A) : ((2 : V) ^ (ω : V)) ≤# A := by
  have hT := metricTopologicalSpace_isTopologicalSpace hd.isMetricOn
  rcases hd.secondCountable.exists_countable_basis with ⟨B, ⟨e, he, heInj⟩, hB⟩
  rcases hd.separable.exists_countable_dense with ⟨D, ⟨k, hk, hkInj⟩, hDense⟩
  rcases hNonempty with ⟨a, ha⟩
  rcases hB.exists_subset_of_open hT.space_mem_topology (hA.subset_space a ha) with
    ⟨U, hUB, haU, _⟩
  have hU : U ∈ perfectActiveBasis A B :=
    mem_perfectActiveBasis.mpr ⟨hUB, ⟨a, mem_inter_iff.mpr ⟨haU, ha⟩⟩⟩
  have hActive : ∀ W ∈ perfectActiveBasis A B,
      W ∈ Topology.topology (metricTopologicalSpace d X) ∧ IsNonempty W := by
    intro W hW
    rcases mem_perfectActiveBasis.mp hW with ⟨hWB, x, hx⟩
    exact ⟨hB.mem_topology hWB, ⟨x, (mem_inter_iff.mp hx).1⟩⟩
  rcases exists_densePointSelector hT hDense hk hkInj hActive with ⟨g, hg, hSelect⟩
  rcases exists_positive_shrinking_scale (V := V) with ⟨ε, hPositive, hScale⟩
  rcases exists_metricBinarySelector hd.isMetricOn hA hB he heInj hPositive with
    ⟨f, _hfFunction, _hfDomain, hf⟩
  let R : V → V → Prop := fun c x ↦ x ∈ A ∧ ∀ n ∈ (ω : V),
    x ∈ closure (metricTopologicalSpace d X) (binarySchemeNode f U c n)
  have hR : ℒₛₑₜ-relation[V] R := by
    letI := binarySchemeNode_definable (V := V) f U
    letI : ℒₛₑₜ-relation[V] (fun x y : V ↦ x ∈ y) := by definability
    change ℒₛₑₜ-relation[V] (fun c x ↦ x ∈ A ∧ ∀ n ∈ (ω : V),
      x ∈ closure (metricTopologicalSpace d X) (binarySchemeNode f U c n))
    apply Language.Definable.and
    · definability
    · apply Language.Definable.all
      apply Language.Definable.imp
      · definability
      · apply Language.DefinableRel.comp (P := fun x y : V ↦ x ∈ y)
        · definability
        · exact Language.DefinableFunction₂.comp (F := closure) (by definability)
            (Language.DefinableFunction₂.comp (F := binarySchemeNode f U)
              (by definability) (by definability))
  have hUnique : ∀ c ∈ ((2 : V) ^ (ω : V)), ∃! x, R c x := by
    intro c _hc
    exact existsUnique_binarySchemePoint hd.complete hA hB hU
      hDense.subset_space hg hSelect hf hScale
  rcases replacement_graph_exists_on_of_definableRelation
      ((2 : V) ^ (ω : V)) R hR hUnique with ⟨F, hF, hDom, hGraph⟩
  have hFun : F ∈ A ^ ((2 : V) ^ (ω : V)) := by
    letI : IsFunction F := hF
    apply mem_function.intro
    · intro p hp
      rcases mem_prod_iff.mp (subset_prod_of_mem_function (IsFunction.mem_function F) p hp) with
        ⟨c, hcDom, x, _, rfl⟩
      have hc : c ∈ ((2 : V) ^ (ω : V)) := by simpa [hDom] using hcDom
      exact mem_prod_iff.mpr ⟨c, hc, x, ((hGraph c hc x).1 hp).1, rfl⟩
    · intro c hc
      rcases hUnique c hc with ⟨x, hx, hxUnique⟩
      exact ⟨x, (hGraph c hc x).2 hx, fun y hy ↦ hxUnique y ((hGraph c hc y).1 hy)⟩
  refine ⟨F, hFun, ?_⟩
  intro c b x hcx hbx
  have hc := (mem_of_mem_functions hFun hcx).1
  have hb := (mem_of_mem_functions hFun hbx).1
  exact binaryBranches_eq_of_common_point hU hf hc hb
    ((hGraph c hc x).1 hcx).2 ((hGraph b hb x).1 hbx).2

/-- The stored-metric-space form of the perfect-set injection theorem. -/
lemma IsPolishMetricSpace.cantor_cardLE_of_nonempty_perfect {M A : V}
    (hM : IsPolishMetricSpace M) (hA : IsPerfect (Metric.topologicalSpace M) A)
    (hNonempty : IsNonempty A) : ((2 : V) ^ (ω : V)) ≤# A := by
  exact cantor_cardLE_of_nonempty_perfect_polish hM hA hNonempty

end LO.FirstOrder.SetTheory
